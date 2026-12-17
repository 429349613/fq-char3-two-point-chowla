import ast
import hashlib
import json
import os
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from time import perf_counter_ns

# ==============================================================================
# S308 SCOUT 13 MASTER ZERO-FLOAT EXACT VERIFIER
# Covers:
#   1. Investigation 13A:
#      (a) Exact 178-variable rational LP proof (all 3,432 branch LPs over Q) of
#          Theorem K6 (6-Row Rough-Denominator Multiplicative Holder Bootstrap):
#            tau_boot^(6)(a,H,R,J) = min(6H, 6(a+H)/7, 5a/7 + 33H/28, 2(a+5H)/5,
#                                        3(a+H)-R, R+2H-2a+J)_+
#      (b) 4 exact sharpness witnesses for Theorem K6 + universal 2k-row witnesses.
#      (c) Exact 2k-row reflection window collapse on Delta_rem (k=3..20) &
#          exact Swapped K6/K8 failure on P_rem.
#      (d) Exact regimes where tau_boot^(6) strictly beats tau_boot^(4).
#   2. Investigation 13B:
#      (a) Exact rational polytope areas for relaxing 2(a+H)-R vs R+H-a.
#      (b) Exact F_3[T] Z[zeta_3] verification of Parseval L2 identity, pointwise
#          CS lower bound on K4(P1*P2, 0), and 100% phase alignment of gamma(X).
# Strict AST audit: ZERO float literals, ZERO complex literals, ZERO true-div `/`.
# ==============================================================================

SUBSETS6 = tuple(S for sz in range(2, 7) for S in combinations(range(6), sz))
PAIRS6 = tuple(combinations(range(6), 2))
Q_FIELD = 3
W_POW = ((1, 0), (0, 1), (-1, -1))


def fdiv(a, b):
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def simplex_max(c, A, b):
    m = len(A)
    n = len(c)
    rows = []
    art_cols = []
    basis = []
    for i in range(m):
        if b[i] >= 0:
            row = list(A[i]) + [F(0)] * m + [b[i]]
            row[n + i] = F(1)
            rows.append(row)
            basis.append(n + i)
        else:
            row = [-x for x in A[i]] + [F(0)] * m + [-b[i]]
            row[n + i] = F(-1)
            rows.append(row)
            art_cols.append(i)
            basis.append(-1)

    num_art = len(art_cols)
    if num_art > 0:
        for i in range(m):
            rhs = rows[i].pop()
            rows[i].extend([F(0)] * num_art)
            rows[i].append(rhs)
        for k, i in enumerate(art_cols):
            col = n + m + k
            rows[i][col] = F(1)
            basis[i] = col
        tot = n + m + num_art
        obj = [F(0)] * (tot + 1)
        for k in range(num_art):
            obj[n + m + k] = F(1)
        for i in art_cols:
            for j in range(tot + 1):
                obj[j] -= rows[i][j]

        while True:
            enter = -1
            for j in range(tot):
                if obj[j] < 0:
                    enter = j
                    break
            if enter == -1:
                break
            leave = -1
            min_ratio = None
            for i in range(m):
                aij = rows[i][enter]
                if aij > 0:
                    ratio = fdiv(rows[i][tot], aij)
                    if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                        min_ratio = ratio
                        leave = i
            if leave == -1:
                return ("UNBOUNDED", None, None)
            piv = rows[leave][enter]
            inv_piv = F(piv.denominator, piv.numerator)
            rows[leave] = [x * inv_piv for x in rows[leave]]
            for i in range(m):
                if i != leave and rows[i][enter] != 0:
                    fac = rows[i][enter]
                    rows[i] = [rows[i][j] - fac * rows[leave][j] for j in range(tot + 1)]
            if obj[enter] != 0:
                fac = obj[enter]
                obj = [obj[j] - fac * rows[leave][j] for j in range(tot + 1)]
            basis[leave] = enter

        if obj[tot] < 0:
            return ("INFEAS", None, None)
        for i in range(m):
            if basis[i] >= n + m:
                piv_c = -1
                for j in range(n + m):
                    if rows[i][j] != 0:
                        piv_c = j
                        break
                if piv_c != -1:
                    piv = rows[i][piv_c]
                    inv_piv = F(piv.denominator, piv.numerator)
                    rows[i] = [x * inv_piv for x in rows[i]]
                    for r2 in range(m):
                        if r2 != i and rows[r2][piv_c] != 0:
                            fac = rows[r2][piv_c]
                            rows[r2] = [rows[r2][j] - fac * rows[i][j] for j in range(tot + 1)]
                    basis[i] = piv_c
        new_rows, new_basis = [], []
        for i in range(m):
            if basis[i] < n + m:
                new_rows.append(rows[i][:n + m] + [rows[i][tot]])
                new_basis.append(basis[i])
        rows, basis = new_rows, new_basis
        m = len(rows)

    tot = n + len(A)
    obj = [-x for x in c] + [F(0)] * (tot - n + 1)
    for i in range(m):
        bi = basis[i]
        if obj[bi] != 0:
            fac = obj[bi]
            for j in range(tot + 1):
                obj[j] -= fac * rows[i][j]

    while True:
        enter = -1
        for j in range(tot):
            if obj[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for i in range(m):
            aij = rows[i][enter]
            if aij > 0:
                ratio = fdiv(rows[i][tot], aij)
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                    min_ratio = ratio
                    leave = i
        if leave == -1:
            return ("UNBOUNDED", None, None)
        piv = rows[leave][enter]
        inv_piv = F(piv.denominator, piv.numerator)
        rows[leave] = [x * inv_piv for x in rows[leave]]
        for i in range(m):
            if i != leave and rows[i][enter] != 0:
                fac = rows[i][enter]
                rows[i] = [rows[i][j] - fac * rows[leave][j] for j in range(tot + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[j] - fac * rows[leave][j] for j in range(tot + 1)]
        basis[leave] = enter

    x_sol = [F(0)] * n
    for i in range(m):
        if basis[i] < n:
            x_sol[basis[i]] = rows[i][tot]
    return ("OPT", obj[tot], x_sol)


def _k6_lp_worker(args):
    caps, bt_chunk, reverse_orders = args
    n_caps = len(caps)
    nS = len(SUBSETS6)
    NV = 7 + 3 * nS  # 178 nonnegative variables

    def vec(pairs_idx_val):
        v = [F(0)] * NV
        for idx, val in pairs_idx_val:
            v[idx] += val
        return v

    base_A, base_b = [], []
    for al, be in caps:
        base_A.append(vec([(0, -al), (4, F(1))]))
        base_b.append(al + be)
    base_A.append(vec([(0, F(-3)), (1, F(1)), (4, F(1))])); base_b.append(F(6))
    base_A.append(vec([(0, F(2)), (1, F(-1)), (2, F(-1)), (4, F(1))])); base_b.append(F(0))
    base_A.append(vec([(2, F(1)), (3, F(1)), (4, F(-1))])); base_b.append(F(0))
    row_g = vec([(5, F(1)), (4, F(-1))])
    for idx, S in enumerate(SUBSETS6):
        m = len(S)
        row_g[7 + idx] += F(m - 1)
        row_g[7 + nS + idx] += F(m - 1)
        row_g[7 + 2 * nS + idx] += F(m - 1)
    base_A.append(row_g); base_b.append(F(0))
    for nu in range(6):
        r = vec([(0, F(-1))])
        for idx, S in enumerate(SUBSETS6):
            if nu in S:
                r[7 + idx] += F(1)
                r[7 + nS + idx] += F(1)
                r[7 + 2 * nS + idx] += F(1)
        base_A.append(r); base_b.append(F(1))
    for u, v in PAIRS6:
        r = vec([(4, F(-1, 2))])
        for idx, S in enumerate(SUBSETS6):
            if u in S and v in S:
                r[7 + idx] += F(1)
                r[7 + nS + idx] += F(1)
                r[7 + 2 * nS + idx] += F(1)
        base_A.append(r); base_b.append(F(0))

    xm = vec([(0, F(2)), (4, F(1)), (2, F(-1)), (3, F(-1)), (5, F(-1)), (6, F(-1))])
    ym = vec([(0, F(2)), (4, F(1)), (2, F(-1)), (3, F(-1)), (5, F(1)), (6, F(-1))])
    for idx, S in enumerate(SUBSETS6):
        m = len(S)
        xm[7 + nS + idx] -= F(1)
        xm[7 + 2 * nS + idx] -= F(1)
        ym[7 + idx] -= F(m - 1)
        ym[7 + nS + idx] -= F(m - 1)
        ym[7 + 2 * nS + idx] -= F(m - 1)

    s_vecs, f_vecs = [], []
    for nu in range(6):
        sv = [F(0)] * NV
        fv = [F(0)] * NV
        for idx, S in enumerate(SUBSETS6):
            if nu in S:
                sv[7 + idx] = F(1)
                sv[7 + nS + idx] = F(1)
                sv[7 + 2 * nS + idx] = F(1)
                fv[7 + nS + idx] = F(1)
        s_vecs.append(sv)
        f_vecs.append(fv)

    def branch_info(nu, b):
        s_v = s_vecs[nu]
        f_v = f_vecs[nu]
        ex_A, ex_b = [], []
        if b < n_caps + 2:
            r = list(s_v); r[0] -= F(1)
            ex_A.append(r); ex_b.append(F(0))
            if b < n_caps:
                al, be = caps[b]
                c_nu = [al * x for x in s_v]; c_nu[0] -= al
                return c_nu, -(al + be), ex_A, ex_b
            elif b == n_caps:
                c_nu = [f_v[k] + 3 * s_v[k] for k in range(NV)]
                c_nu[6] += F(1); c_nu[0] -= F(3)
                return c_nu, F(-6), ex_A, ex_b
            else:
                c_nu = [-2 * s_v[k] - f_v[k] for k in range(NV)]
                c_nu[0] += F(2); c_nu[6] -= F(1); c_nu[2] -= F(1); c_nu[3] -= F(1)
                return c_nu, F(0), ex_A, ex_b
        else:
            r = [-x for x in s_v]; r[0] += F(1)
            ex_A.append(r); ex_b.append(F(0))
            if b == n_caps + 2:
                return [F(0)] * NV, F(-6), ex_A, ex_b
            else:
                c_nu = [f_v[k] + 5 * s_v[k] for k in range(NV)]
                c_nu[6] += F(1); c_nu[0] -= F(5)
                return c_nu, F(-6), ex_A, ex_b

    pre_c = vec([(4, F(1)), (5, F(-1))])
    for idx, S in enumerate(SUBSETS6):
        m = len(S)
        pre_c[7 + idx] += F(-(m - 1))
        pre_c[7 + nS + idx] += F(1) - F(7 * m, 6)
        pre_c[7 + 2 * nS + idx] += F(-m)

    orders = (1, 0) if reverse_orders else (0, 1)
    worst_val = F(-999)
    fails = 0
    ties = 0
    infeas = 0
    solved = 0
    for bt in bt_chunk:
        c = list(pre_c)
        const = F(0)
        ex_A, ex_b = [], []
        for nu, b in enumerate(bt):
            c_nu, cst_nu, eA, eb = branch_info(nu, b)
            for k in range(NV):
                c[k] += c_nu[k] * F(1, 6)
            const += cst_nu * F(1, 6)
            ex_A.extend(eA); ex_b.extend(eb)
        for order in orders:
            A_lp = list(base_A) + ex_A
            b_lp = list(base_b) + ex_b
            if order == 0:
                A_lp.append(xm); b_lp.append(F(0))
                A_lp.append([-v for v in ym]); b_lp.append(F(0))
            else:
                A_lp.append(ym); b_lp.append(F(0))
                A_lp.append([-v for v in xm]); b_lp.append(F(0))
            st, val, _ = simplex_max(c, A_lp, b_lp)
            solved += 1
            if st == "UNBOUNDED":
                return ("UNBOUNDED", 1, 0, 0, solved)
            if st == "INFEAS":
                infeas += 1
                continue
            tot = val + const
            if tot > worst_val:
                worst_val = tot
            if tot == 0:
                ties += 1
            elif tot > 0:
                fails += 1
    return (worst_val, fails, ties, infeas, solved)


def verify_k6_178var_lp(reverse=False):
    caps = (
        (F(0), F(6)),
        (F(6, 7), F(6, 7)),
        (F(5, 7), F(33, 28)),
        (F(2, 5), F(2)),
    )
    n_br = len(caps) + 4
    tuples = list(combinations_with_replacement(range(n_br), 6))
    if reverse:
        tuples.reverse()
    n_workers = min(12, os.cpu_count() or 4)
    chunks = [tuples[i::n_workers] for i in range(n_workers)]
    worst = F(-999)
    fails = 0
    ties = 0
    infeas = 0
    solved = 0
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for w, fl, t, inf, slv in ex.map(_k6_lp_worker, [(caps, ch, reverse) for ch in chunks]):
            assert w != "UNBOUNDED"
            if w > worst:
                worst = w
            fails += fl
            ties += t
            infeas += inf
            solved += slv
    assert worst == F(0) and fails == 0 and solved == 3432
    return {
        "n_vars": 178,
        "n_lps_solved": solved,
        "exact_global_max_excess": str(worst),
        "n_failures": fails,
        "n_boundary_ties": ties,
        "n_infeasible": infeas,
        "caps": [[str(a), str(b)] for a, b in caps],
    }


def verify_k6_sharpness_and_comparisons():
    # 1. Verify all 4 K6 sharpness witnesses to exact literal equality (H = 1)
    # Witness 1: SinglePair_Base at a = 2, tau = 18/7, d01 = 9/7, ell = 2*2 - 2 + 9/7 = 23/7
    a1, t1 = F(2), F(18, 7)
    ell1 = 2 * a1 - 2 + t1 * F(1, 2)
    a_nu1 = a1 - t1 * F(1, 2)
    assert a_nu1 <= 1 and a_nu1 >= 0
    lhs1 = -t1 * F(1, 2) + F(1, 6) * (2 * (ell1 - 5 * a_nu1 - 1) + 4 * (2 * a1 - 2 - ell1))
    assert lhs1 == -t1

    # Witness 2: TwoPairStar_Iterated at a = 5/2, tau = 83/28, d05 = tau/2, d15 = a - tau/2
    a2, t2 = F(5, 2), F(83, 28)
    ell2 = 2 * a2 - 2 + t2 - a2  # g = a2
    a0_2, a1_2, a5_2 = a2 - t2 * F(1, 2), t2 * F(1, 2), F(0)
    assert F(1) <= a0_2 <= F(9, 4) and F(1) <= a1_2 <= F(9, 4)
    lhs2 = -a2 + F(1, 6) * ((ell2 - 1) - F(6, 7) * (a0_2 + 1) - F(6, 7) * (a1_2 + 1) + 3 * (2 * a2 - 2 - ell2))
    assert lhs2 == -t2

    # Witness 3: SinglePair_Diag at a = 5, tau = 4, d01 = 2, ell = 2*5 - 2 + 2 = 10
    a3, t3 = F(5), F(4)
    ell3 = 2 * a3 - 2 + t3 * F(1, 2)
    a_nu3 = a3 - t3 * F(1, 2)
    assert a_nu3 >= 1
    lhs3 = -t3 * F(1, 2) + F(1, 6) * (2 * (ell3 - 3 * a_nu3 - 3) + 4 * (2 * a3 - 2 - ell3))
    assert lhs3 == -t3

    # Witness 4: Corner transitions (exact intersections of the 4 K6 caps at H=1)
    assert F(6, 7) * (F(9, 4) + 1) == F(5, 7) * F(9, 4) + F(33, 28)
    assert F(5, 7) * F(115, 44) + F(33, 28) == F(2, 5) * (F(115, 44) + 5)
    assert F(2, 5) * (F(10) + 5) == F(6)

    # 2. Universal 2k-row single-pair caps check for k = 2..10
    for k in range(2, 11):
        # Base case: tau = 2k/(2k+1) * (a + 1), test at a = 1
        ak = F(1)
        tk = F(2 * k, 2 * k + 1) * (ak + 1)
        ellk = (k - 1) * (ak - 1) + tk * F(1, 2)
        anuk = ak - tk * F(1, 2)
        assert anuk <= 1 and anuk >= 0
        lhsk = -tk * F(1, 2) + F(1, 2 * k) * (2 * (ellk - (2 * k - 1) * anuk - 1) + (2 * k - 2) * ((k - 1) * (ak - 1) - ellk))
        assert lhsk == -tk
        # Diag case: tau = 2/(k+2) * (a + 2k - 1), test at a = 2k + 1
        ad = F(2 * k + 1)
        td = F(2, k + 2) * (ad + 2 * k - 1)
        elld = (k - 1) * (ad - 1) + td * F(1, 2)
        anud = ad - td * F(1, 2)
        assert anud >= 1
        lhsd = -td * F(1, 2) + F(1, 2 * k) * (2 * (elld - k * anud - k) + (2 * k - 2) * ((k - 1) * (ad - 1) - elld))
        assert lhsd == -td

    # 3. Exact 2k-row reflection window collapse on Delta_rem for k = 3..20
    verts = [(F(1, 3), F(1, 3)), (F(4, 11), F(5, 11)), (F(3, 7), F(3, 7))]
    max_width_k3 = None
    for k in range(3, 21):
        for u, s in verts:
            R, m, H = 1 - s, 1 - u, 1 - s - u
            L_rand = fdiv(R + k * H - m, F(k - 1))
            U_refl = fdiv(R + m - (k + 1) * H, F(k))
            w = U_refl - L_rand
            assert w < 0
            if k == 3 and (max_width_k3 is None or w > max_width_k3):
                max_width_k3 = w
    assert max_width_k3 == F(-1, 42)

    # Check V2 at a = 3/11 explicitly
    u2, s2 = F(4, 11), F(5, 11)
    R2, m2, H2, a_v2 = 1 - s2, 1 - u2, 1 - s2 - u2, F(3, 11)
    assert a_v2 + 6 * H2 - m2 == F(8, 11)
    assert 3 * (a_v2 + H2) - R2 == F(9, 11)
    assert R2 + 2 * H2 - 2 * a_v2 == F(4, 11)
    assert min(F(9, 11), F(4, 11)) - F(8, 11) == F(-4, 11)

    # 4. Exact comparison tau_boot^(6) vs tau_boot^(4) at R = 2(a+H) (H=1)
    def tau4(a, H, R, J):
        return max(F(0), min(4 * H, F(3, 4) * (a + H), F(4, 7) * (a + 2 * H), 2 * (a + H) - R, R + H - a + J))

    def tau6(a, H, R, J):
        return max(F(0), min(6 * H, F(6, 7) * (a + H), F(5, 7) * a + F(33, 28) * H, F(2, 5) * (a + 5 * H), 3 * (a + H) - R, R + 2 * H - 2 * a + J))

    comparisons = {}
    for a_v in (F(1), F(2), F(5, 2), F(5), F(10)):
        R_v = 2 * (a_v + 1)
        t4_v = tau4(a_v, F(1), R_v, F(0))
        t6_v = tau6(a_v, F(1), R_v, F(0))
        assert t4_v == F(0) and t6_v > F(0)
        comparisons[str(a_v)] = {"R": str(R_v), "tau4": str(t4_v), "tau6": str(t6_v)}

    return {
        "k6_sharpness_witnesses_verified": 4,
        "universal_2k_witnesses_verified": 18,
        "k3_to_k20_reflection_collapse_max_width_k3": str(max_width_k3),
        "v2_a_3_11_k6_defect": str(F(-4, 11)),
        "tau6_beats_tau4_at_R_eq_2N": comparisons,
    }


def clip_polygon(poly, a, b, c):
    if not poly:
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        if v1 >= 0:
            out.append(p1)
            if v2 < 0:
                t = fdiv(v1, v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif v2 >= 0:
            t = fdiv(v1, v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    cleaned = []
    for p in out:
        if not cleaned or cleaned[-1] != p:
            cleaned.append(p)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned


def poly_area(poly):
    if len(poly) < 3:
        return F(0)
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) * F(1, 2)


def verify_13b_polytopes():
    delta_rem = [(F(1, 3), F(1, 3)), (F(4, 11), F(5, 11)), (F(3, 7), F(3, 7))]
    area_rem = poly_area(delta_rem)
    assert area_rem == F(1, 231)

    p_breach = clip_polygon(clip_polygon(delta_rem, F(31), F(40), F(30)), F(1), F(6), F(3))
    a_breach = poly_area(p_breach)
    assert a_breach == F(3, 51100)

    # Relax 2(a+H)-R (drop u+6s>3), keep 31u+40s>30, 14u+8s>9, and B* (5s+3u>3)
    p_relax_diag = clip_polygon(clip_polygon(clip_polygon(delta_rem, F(31), F(40), F(30)), F(14), F(8), F(9)), F(3), F(5), F(3))
    a_relax_diag = poly_area(p_relax_diag)
    assert a_relax_diag == F(3, 24850)
    assert a_relax_diag - a_breach == F(9, 145124)

    # Relax R+H-a (drop 14u+8s>9) inside Theorem 1 -> ZERO gain
    p_relax_refl_thm1 = clip_polygon(clip_polygon(delta_rem, F(31), F(40), F(30)), F(1), F(6), F(3))
    assert poly_area(p_relax_refl_thm1) == a_breach

    # Relax R+H-a inside S306 §B conditional (u+6s>3 only vs u+6s>3 & 14u+8s>9)
    p_s306_cond = clip_polygon(clip_polygon(delta_rem, F(1), F(6), F(3)), F(14), F(8), F(9))
    p_u6s_only = clip_polygon(delta_rem, F(1), F(6), F(3))
    assert poly_area(p_s306_cond) == F(1, 6384)
    assert poly_area(p_u6s_only) == F(1, 1925)

    # Check exact R - (m/2 + H) = (3u - 1)/2 >= 0 on Delta_rem (strictly > 0 off V1)
    for u, s in delta_rem:
        R, m, H = 1 - s, 1 - u, 1 - s - u
        diff = R - (m * F(1, 2) + H)
        assert diff == (3 * u - 1) * F(1, 2)
        assert diff >= 0

    return {
        "area_delta_rem": str(area_rem),
        "area_delta_breach": str(a_breach),
        "area_relax_2aH_minus_R": str(a_relax_diag),
        "extra_area_relax_2aH_minus_R": str(a_relax_diag - a_breach),
        "ratio_relax_2aH_minus_R_to_breach": str(fdiv(a_relax_diag, a_breach)),
        "extra_area_relax_RH_minus_a_in_Thm1": "0",
        "area_s306_cond": str(poly_area(p_s306_cond)),
        "area_s306_cond_relax_RH_minus_a": str(poly_area(p_u6s_only)),
    }


def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def poly_deg(p):
    return len(p) - 1


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % Q_FIELD for i in range(n)])


def poly_sub(a, b):
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % Q_FIELD for i in range(n)])


def poly_mul(a, b):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ca * cb) % Q_FIELD
    return poly_trim(res)


def poly_divmod(a, b):
    a = list(a)
    db = len(b) - 1
    inv_lc = 1 if b[-1] == 1 else 2
    q = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db:
        da = len(a) - 1
        coef = (a[-1] * inv_lc) % Q_FIELD
        q[da - db] = coef
        for i in range(db + 1):
            a[da - db + i] = (a[da - db + i] - coef * b[i]) % Q_FIELD
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)


def poly_gcd(a, b):
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a:
        inv_lc = 1 if a[-1] == 1 else 2
        a = tuple((c * inv_lc) % Q_FIELD for c in a)
    return a


def poly_modinv(a, m):
    r0, r1 = m, poly_divmod(a, m)[1]
    t0, t1 = (), (1,)
    while r1:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1))
    if len(r0) != 1:
        return None
    inv_lc = 1 if r0[0] == 1 else 2
    return tuple((c * inv_lc) % Q_FIELD for c in t0)


def all_monics(d):
    res = []
    for x in range(Q_FIELD ** d):
        c = []
        v = x
        for _ in range(d):
            c.append(v % Q_FIELD)
            v //= Q_FIELD
        c.append(1)
        res.append(tuple(c))
    return res


def all_polys_lt(d):
    res = []
    for x in range(Q_FIELD ** d):
        c = []
        v = x
        for _ in range(d):
            c.append(v % Q_FIELD)
            v //= Q_FIELD
        res.append(poly_trim(c))
    return res


def is_irred(p):
    d = poly_deg(p)
    if d <= 0:
        return False
    if d == 1:
        return True
    for k in range(1, d // 2 + 1):
        for g in all_monics(k):
            if not poly_divmod(p, g)[1]:
                return False
    return True


def e_M_exp(num, M):
    _, r = poly_divmod(num, M)
    dM = poly_deg(M)
    return r[dM - 1] if len(r) == dM else 0


def z3_norm2(z):
    u, v = z
    return u * u - u * v + v * v


def verify_13b_f3_exact():
    results = {}
    for a, H, R, z in ((2, 1, 3, 1), (2, 1, 4, 1), (2, 1, 4, 2)):
        P_a = [p for p in all_monics(a) if is_irred(p)]
        P_z = [p for p in all_monics(z) if is_irred(p)]
        P_Rz = [p for p in all_monics(R - z) if is_irred(p)]
        M_all = all_monics(R)
        M_p1p2 = sorted({poly_mul(p1, p2) for p1 in P_z for p2 in P_Rz if p1 != p2})
        p1p2_set = set(M_p1p2)
        T_nz = [t for t in all_polys_lt(H) if t]
        beta_exp = {t: (-(t[H - 1] if len(t) == H else 0)) % Q_FIELD for t in T_nz}

        tot_all = 0
        tot_p1p2 = 0
        tot_lb = F(0)
        l2_matches = 0
        for M in M_all:
            A_cop = [A for A in P_a if poly_gcd(A, M) == (1,)]
            A_inv = [poly_modinv(A, M) for A in A_cop]
            W_all = all_polys_lt(R)
            phi_M = sum(1 for w in W_all if w and poly_gcd(w, M) == (1,))
            s2_all = 0
            s2_u = 0
            s4_u = 0
            for w in W_all:
                is_u = (w != () and poly_gcd(w, M) == (1,))
                su, sv = 0, 0
                for Ainv in A_inv:
                    wA = poly_divmod(poly_mul(w, Ainv), M)[1]
                    for t in T_nz:
                        ex = (beta_exp[t] + e_M_exp(poly_mul(wA, t), M)) % Q_FIELD
                        du, dv = W_POW[ex]
                        su += du
                        sv += dv
                n2 = z3_norm2((su, sv))
                s2_all += n2
                if is_u:
                    s2_u += n2
                    s4_u += n2 * n2
            tot_all += s4_u
            if M in p1p2_set:
                tot_p1p2 += s4_u
                expected_l2 = (Q_FIELD ** R) * len(A_cop) * (Q_FIELD ** H - 1)
                assert s2_all == expected_l2
                l2_matches += 1
                cs_lb = F(s2_u * s2_u, phi_M)
                assert s4_u >= cs_lb
                tot_lb += cs_lb

        N = a + H
        den = F(Q_FIELD ** (4 * N + R))
        avg_all = fdiv(F(tot_all), den)
        avg_p1p2 = fdiv(fdiv(F(tot_p1p2), den), F(len(M_p1p2), Q_FIELD ** R))
        avg_lb = fdiv(fdiv(tot_lb, den), F(len(M_p1p2), Q_FIELD ** R))
        assert avg_p1p2 >= avg_lb
        results[f"a{a}_H{H}_R{R}_z{z}"] = {
            "p1p2_count": len(M_p1p2),
            "exact_l2_matches": l2_matches,
            "avg_K4_MR": str(avg_all),
            "avg_K4_P1P2": str(avg_p1p2),
            "avg_CS_LB_P1P2": str(avg_lb),
        }

    # Exact phase alignment of gamma(X) at a=3, H=1
    P3 = [p for p in all_monics(3) if is_irred(p)]
    T1 = [t for t in all_polys_lt(1) if t]
    gamma = defaultdict(lambda: [0, 0])
    counts = defaultdict(int)
    for A1 in P3:
        for A2 in P3:
            if A2 == A1:
                continue
            for A3 in P3:
                if A3 == A1 or A3 == A2:
                    continue
                for A4 in P3:
                    if A4 == A1 or A4 == A2 or A4 == A3:
                        continue
                    P234 = poly_mul(poly_mul(A2, A3), A4)
                    P134 = poly_mul(poly_mul(A1, A3), A4)
                    P124 = poly_mul(poly_mul(A1, A2), A4)
                    P123 = poly_mul(poly_mul(A1, A2), A3)
                    for t1 in T1:
                        for t2 in T1:
                            for t3 in T1:
                                for t4 in T1:
                                    X = poly_sub(poly_add(poly_mul(t1, P234), poly_mul(t2, P134)),
                                                 poly_add(poly_mul(t3, P124), poly_mul(t4, P123)))
                                    if not X:
                                        continue
                                    ex = (-(t1[0] + t2[0] - t3[0] - t4[0])) % Q_FIELD
                                    du, dv = W_POW[ex]
                                    gamma[X][0] += du
                                    gamma[X][1] += dv
                                    counts[X] += 1

    for X, zv in gamma.items():
        lead = X[9] if len(X) == 10 else 0
        pu, pv = W_POW[(-lead) % Q_FIELD]
        cnt = counts[X]
        assert zv[0] == cnt * pu and zv[1] == cnt * pv

    results["gamma_phase_alignment_a3_H1"] = {
        "distinct_nonzero_X": len(gamma),
        "total_tuples": sum(counts.values()),
        "all_100pct_phase_aligned": True,
    }
    return results


def ast_audit(path):
    src = Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lit = 0
    complex_lit = 0
    truediv = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_lit += 1
            elif isinstance(node.value, complex):
                complex_lit += 1
        elif isinstance(node, ast.Div):
            truediv += 1
    assert float_lit == 0 and complex_lit == 0 and truediv == 0
    return {
        "float_lit": float_lit,
        "complex_lit": complex_lit,
        "truediv": truediv,
        "script_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


def main():
    t0 = perf_counter_ns()
    reverse = ("--reverse" in sys.argv)
    audit = ast_audit(__file__)
    k6_lp = verify_k6_178var_lp(reverse=reverse)
    k6_checks = verify_k6_sharpness_and_comparisons()
    poly_13b = verify_13b_polytopes()
    f3_13b = verify_13b_f3_exact()
    payload = {
        "ast_audit": audit,
        "k6_178var_lp": k6_lp,
        "k6_sharpness_and_comparisons": k6_checks,
        "polytopes_13b": poly_13b,
        "f3_exact_13b": f3_13b,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    dt_ms = (perf_counter_ns() - t0) // 1000000
    print(json.dumps({
        "status": "PASS",
        "reverse": reverse,
        "elapsed_ms": dt_ms,
        "script_sha256": audit["script_sha256"],
        "payload_sha256": payload_sha256,
        "summary": {
            "k6_lps": k6_lp["n_lps_solved"],
            "k6_max_excess": k6_lp["exact_global_max_excess"],
            "k6_ties": k6_lp["n_boundary_ties"],
            "f3_gamma_X": f3_13b["gamma_phase_alignment_a3_H1"]["distinct_nonzero_X"],
        },
    }, indent=2))


if __name__ == "__main__":
    main()
