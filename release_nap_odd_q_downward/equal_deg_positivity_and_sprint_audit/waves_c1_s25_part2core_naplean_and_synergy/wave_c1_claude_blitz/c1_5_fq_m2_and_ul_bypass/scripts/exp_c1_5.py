#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Wave C1-5: orthogonal F_5/F_7 1+o(1) attack -- (A) H-averaged M_2 four-point Chowla
reduction and (B) U_L^p quotient theorem vs. Adm_{B^2} sparsity under bilinear splits.

Author: nap.  Pure Python 3 standard library, deterministic seeds.
Run:   py -3 -B -I scripts/exp_c1_5.py
Output: results/c1_5_results.json (deterministic: no timings inside; timings go to stdout).

Epistemic tags used in the companion report: [T] proved identity/inequality, [N] exact
finite-field computation, [X] obstruction / open gap / heuristic.
"""
import cmath
import hashlib
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Check bookkeeping
# ---------------------------------------------------------------------------


class Checker:
    def __init__(self, name):
        self.name = name
        self.n = 0
        self.viol = 0
        self.msgs = []

    def check(self, cond, msg):
        self.n += 1
        if not cond:
            self.viol += 1
            if len(self.msgs) < 40:
                self.msgs.append(str(msg))

    def summary(self):
        return {"checks": self.n, "violations": self.viol, "violation_msgs": self.msgs}


def rnd(x, sig=6):
    if isinstance(x, bool) or x is None or isinstance(x, str):
        return x
    if isinstance(x, int):
        return x
    if isinstance(x, float):
        if x != x:
            return "nan"
        if x in (float("inf"), float("-inf")):
            return "inf" if x > 0 else "-inf"
        if x == 0.0:
            return 0.0
        return float(f"{x:.{sig}g}")
    if isinstance(x, Fraction):
        return f"{x.numerator}/{x.denominator}"
    if isinstance(x, dict):
        return {str(k): rnd(v, sig) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [rnd(v, sig) for v in x]
    return str(x)


# ---------------------------------------------------------------------------
# F_p arithmetic and F_p[T] polynomials (lists, low -> high, trimmed)
# ---------------------------------------------------------------------------

_FT = {}


def field(p):
    if p not in _FT:
        leg = [0] * p
        for x in range(1, p):
            leg[(x * x) % p] = 1
        for x in range(1, p):
            if leg[x] == 0:
                leg[x] = -1
        inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        half_odd = ((p - 1) // 2) & 1
        _FT[p] = (leg, inv, half_odd)
    return _FT[p]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, x in enumerate(b):
        r[i] = (r[i] + x) % p
    return trim(r)


def psub(a, b, p):
    n = max(len(a), len(b))
    r = [0] * n
    for i, x in enumerate(a):
        r[i] = x
    for i, x in enumerate(b):
        r[i] = (r[i] - x) % p
    return trim(r)


def pscale(a, c, p):
    c %= p
    if c == 0:
        return []
    return trim([(x * c) % p for x in a])


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim([v % p for v in r])


def pmod(a, b, p):
    """a mod b for MONIC b."""
    db = len(b) - 1
    if len(a) <= db:
        return list(a)
    a = list(a)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            off = i - db
            for j in range(db):
                bj = b[j]
                if bj:
                    a[off + j] = (a[off + j] - c * bj) % p
    a = a[:db]
    return trim(a)


def pdivmod(a, b, p):
    """general divmod (b nonzero)."""
    _, inv, _ = field(p)
    a = list(a)
    db = len(b) - 1
    if len(a) - 1 < db:
        return [], trim(a)
    q = [0] * (len(a) - db)
    ib = inv[b[-1]]
    for i in range(len(a) - 1, db - 1, -1):
        c = (a[i] * ib) % p
        q[i - db] = c
        if c:
            for j in range(db + 1):
                a[i - db + j] = (a[i - db + j] - c * b[j]) % p
    return trim(q), trim(a[:db])


def pdiv_exact(a, b, p):
    q, r = pdivmod(a, b, p)
    assert not r, "inexact division"
    return q


def monic(a, p):
    _, inv, _ = field(p)
    if not a:
        return []
    c = inv[a[-1]]
    return [(x * c) % p for x in a]


def pgcd(a, b, p):
    a = trim(list(a))
    b = trim(list(b))
    while b:
        _, r = pdivmod(a, b, p)
        a, b = b, r
    return monic(a, p)


def pxgcd(a, b, p):
    """returns (g, s, t) with s a + t b = g monic."""
    _, inv, _ = field(p)
    r0, r1 = trim(list(a)), trim(list(b))
    s0, s1 = [1], []
    t0, t1 = [], [1]
    while r1:
        q, r = pdivmod(r0, r1, p)
        r0, r1 = r1, r
        s0, s1 = s1, psub(s0, pmul(q, s1, p), p)
        t0, t1 = t1, psub(t0, pmul(q, t1, p), p)
    c = inv[r0[-1]]
    return pscale(r0, c, p), pscale(s0, c, p), pscale(t0, c, p)


def pinvmod(a, m, p):
    g, s, _ = pxgcd(a, m, p)
    assert g == [1], "not invertible"
    return pmod(s, m, p) if m[-1] == 1 else pdivmod(s, m, p)[1]


def pderiv(a, p):
    return trim([(i * a[i]) % p for i in range(1, len(a))])


def ppowmod(a, e, m, p):
    r = [1]
    base = pmod(a, m, p)
    while e:
        if e & 1:
            r = pmod(pmul(r, base, p), m, p)
        e >>= 1
        if e:
            base = pmod(pmul(base, base, p), m, p)
    return r


def code_of(a, p):
    c = 0
    for x in reversed(a):
        c = c * p + x
    return c


def decode(c, length, p):
    out = []
    for _ in range(length):
        out.append(c % p)
        c //= p
    return out


def all_monic(d, p):
    res = []
    for c in range(p ** d):
        res.append(decode(c, d, p) + [1])
    return res


def jacobi(a, b, p):
    """Jacobi symbol (a/b) in F_p[T], b MONIC of degree >= 0 (value 0 iff gcd != 1)."""
    leg, inv, half_odd = field(p)
    res = 1
    while True:
        db = len(b) - 1
        if db == 0:
            return res
        a = pmod(a, b, p)
        if not a:
            return 0
        c = a[-1]
        if c != 1:
            if (db & 1) and leg[c] < 0:
                res = -res
            ic = inv[c]
            a = [(x * ic) % p for x in a]
        da = len(a) - 1
        if da == 0:
            return res
        if half_odd and (da & 1) and (db & 1):
            res = -res
        a, b = b, a


def mu_pellet(f, p):
    """mu(f) for monic f via Pellet/Stickelberger: mu = (-1)^n chi(Disc f)."""
    leg, inv, _ = field(p)
    n = len(f) - 1
    df = pderiv(f, p)
    if not df:
        return 0
    e = len(df) - 1
    lc = df[-1]
    qt = [(x * inv[lc]) % p for x in df]
    J = jacobi(f, qt, p)
    s = -1 if n & 1 else 1
    if ((n * (n - 1) // 2) & 1) and leg[p - 1] < 0:
        s = -s
    if ((n * e) & 1) and leg[p - 1] < 0:
        s = -s
    if (n & 1) and leg[lc] < 0:
        s = -s
    return s * J


# --- factorization degrees: square-free factorization + distinct-degree factorization ---


def sff(f, p):
    out = []

    def rec(g, mult):
        if len(g) <= 1:
            return
        dg = pderiv(g, p)
        if not dg:
            rec([g[i] for i in range(0, len(g), p)], mult * p)
            return
        c = pgcd(g, dg, p)
        w = pdiv_exact(g, c, p)
        i = 1
        while len(w) > 1:
            y = pgcd(w, c, p)
            fac = pdiv_exact(w, y, p)
            if len(fac) > 1:
                out.append((fac, i * mult))
            w = y
            c = pdiv_exact(c, y, p)
            i += 1
        if len(c) > 1:
            rec([c[i] for i in range(0, len(c), p)], mult * p)

    rec(monic(list(f), p), 1)
    return out


def ddf_degrees(g, p):
    out = []
    f = list(g)
    h = [0, 1]
    d = 0
    while len(f) - 1 >= 2 * (d + 1):
        d += 1
        h = ppowmod(h, p, f, p)
        gg = pgcd(f, psub(h, [0, 1], p), p)
        if len(gg) > 1:
            out.append((d, (len(gg) - 1) // d))
            f = pdiv_exact(f, gg, p)
            h = pmod(h, f, p)
    if len(f) > 1:
        out.append((len(f) - 1, 1))
    return out


def factor_degrees(f, p):
    """sorted list of (deg P, multiplicity e) over all prime factors P^e || f."""
    res = []
    for g, e in sff(f, p):
        for d, cnt in ddf_degrees(g, p):
            res.extend([(d, e)] * cnt)
    res.sort()
    return res


def mu_factor(f, p):
    fd = factor_degrees(f, p)
    if any(e > 1 for _, e in fd):
        return 0
    return -1 if len(fd) & 1 else 1


def is_irreducible(f, p):
    return factor_degrees(f, p) == [(len(f) - 1, 1)]


def radical(f, p):
    r = [1]
    for g, _ in sff(f, p):
        r = pmul(r, g, p)
    return r


def solve_mod_p(M, rhs, p):
    """solve M y = rhs over F_p, M square invertible (list of rows)."""
    _, inv, _ = field(p)
    n = len(M)
    A = [list(M[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r_ in range(col, n):
            if A[r_][col] % p:
                piv = r_
                break
        assert piv is not None, "singular"
        A[col], A[piv] = A[piv], A[col]
        ic = inv[A[col][col] % p]
        A[col] = [(x * ic) % p for x in A[col]]
        for r_ in range(n):
            if r_ != col and A[r_][col]:
                c = A[r_][col]
                A[r_] = [(x - c * y) % p for x, y in zip(A[r_], A[col])]
    return [A[i][n] for i in range(n)]


def frob_inverse(x, R, p):
    """y with y^p = x in F_p[T]/R, R monic squarefree."""
    D = len(R) - 1
    cols = []
    for j in range(D):
        tp = [0] * (p * j) + [1]
        v = pmod(tp, R, p)
        cols.append(v + [0] * (D - len(v)))
    M = [[cols[j][i] for j in range(D)] for i in range(D)]
    xv = pmod(x, R, p)
    xv = xv + [0] * (D - len(xv))
    return trim(solve_mod_p(M, xv, p))


def prime_factors_int(N):
    out = []
    d = 2
    while d * d <= N:
        if N % d == 0:
            out.append(d)
            while N % d == 0:
                N //= d
        d += 1
    if N > 1:
        out.append(N)
    return out


# ---------------------------------------------------------------------------
# Mixed-radix complex DFT (index = sum idx_i * stride_i, stride_0 = 1)
# ---------------------------------------------------------------------------

_ROOTS = {}


def _dft_matrix(o, inverse):
    key = (o, inverse)
    if key not in _ROOTS:
        sgn = 1.0 if inverse else -1.0
        w = [cmath.exp(sgn * 2j * math.pi * k / o) for k in range(o)]
        _ROOTS[key] = [[w[(kk * t) % o] for t in range(o)] for kk in range(o)]
    return _ROOTS[key]


def mixed_fft(arr, orders, inverse=False):
    n = len(arr)
    a = list(arr)
    stride = 1
    for o in orders:
        W = _dft_matrix(o, inverse)
        block = stride * o
        new = [0j] * n
        rng_o = range(o)
        for base in range(0, n, block):
            for off in range(stride):
                b0 = base + off
                vals = [a[b0 + t * stride] for t in rng_o]
                for kk in rng_o:
                    row = W[kk]
                    s = 0j
                    for t in rng_o:
                        s += vals[t] * row[t]
                    new[b0 + kk * stride] = s
        a = new
        stride = block
    if inverse:
        a = [x / n for x in a]
    return a


# ===========================================================================
# PART A: Frobenius-fiber cosets, M_2 = sum_H C(H), Fourier-on-H, coverage, white noise
# ===========================================================================


def coset_layout(p, n):
    m = n // p
    r = n % p
    assert r >= 1
    gpos = [p * j for j in range(m + 1)]
    cpos = [j for j in range(1, n) if j % p]
    assert len(cpos) == n - 1 - m
    return m, r, gpos, cpos


def base_poly(key, n, cpos, p):
    F = [0] * (n + 1)
    F[n] = 1
    dig = decode(key, len(cpos), p)
    for pos, dg in zip(cpos, dig):
        F[pos] = dg
    return F


def v_index_tables(p, m):
    V = p ** (m + 1)
    gdig = [decode(g, m + 1, p) for g in range(V)]
    gplus = []
    for g in range(V):
        c0 = g % p
        gplus.append(g - c0 + (c0 + 1) % p)
    return V, gdig, gplus


def coset_vectors(F, Qt, gdig, gplus, p, n):
    """J[g] = (F_G / Qt) for F_G = F + G^p and v[g] = J[g] J[g+1] = mu(F_G) mu(F_G + 1)."""
    V = len(gdig)
    J = [0] * V
    for g in range(V):
        FG = list(F)
        for j, gj in enumerate(gdig[g]):
            FG[p * j] = gj
        J[g] = jacobi(trim(FG), Qt, p)
    v = [J[g] * J[gplus[g]] for g in range(V)]
    return J, v


def shifted_vector(rpoly, Qt, gdig, gplus, p):
    V = len(gdig)
    J = [0] * V
    for g in range(V):
        x = padd(rpoly, trim(list(gdig[g])), p)
        J[g] = jacobi(x, Qt, p)
    return [J[g] * J[gplus[g]] for g in range(V)]


def deg_class(gd):
    d = -1
    for i, x in enumerate(gd):
        if x:
            d = i
    return d  # -1 for H = 0


def is_thm1_covered(fdeg, kv):
    rem = 0
    for d, e in fdeg:
        if (e & 1) and d >= kv:
            rem += d
    return rem < 2 * kv


def partA_case(p, n, nsample, seed, n_ctrl, n_cov, ck):
    t0 = time.time()
    leg, inv, _ = field(p)
    m, r, gpos, cpos = coset_layout(p, n)
    V, gdig, gplus = v_index_tables(p, m)
    NQ = p ** len(cpos)
    rng = random.Random(seed)
    exhaustive = nsample is None or nsample >= NQ
    if exhaustive:
        keys = list(range(NQ))
    else:
        keys = sorted(rng.sample(range(NQ), nsample))
    nk = len(keys)
    scale = NQ / nk
    S2 = 0
    M2 = 0
    C0 = 0
    Chat = [0.0] * V
    orders = [p] * (m + 1)
    ctrl = {"true": 0, "rand": 0, "zero": 0, "n": 0, "diag_true": 0, "diag_rand": 0, "diag_zero": 0}
    cov = {"n": 0, "covered": 0, "M2_cov": 0, "M2_all": 0, "prime": 0, "M2_prime": 0, "sqf": 0}
    d1_buckets = {}
    rng_ctrl = random.Random(seed + 7)
    sig_list = []
    parity_tested = 0
    parity_bad = 0
    for idx, key in enumerate(keys):
        F = base_poly(key, n, cpos, p)
        Q = pderiv(F, p)
        Qt = [(x * inv[r]) % p for x in Q]
        J, v = coset_vectors(F, Qt, gdig, gplus, p, n)
        sig = sum(v)
        nz = sum(1 for x in v if x)
        if nz == V:
            parity_tested += 1
            if (sig - V) % 4 != 0:
                parity_bad += 1
        S2 += sig
        M2 += sig * sig
        C0 += nz
        sig_list.append(sig)
        vh = mixed_fft([complex(x) for x in v], orders)
        for e in range(V):
            z = vh[e]
            Chat[e] += z.real * z.real + z.imag * z.imag
        if idx < n_ctrl:
            rr = trim([rng_ctrl.randrange(p) for _ in range(n - 1)])
            vr = shifted_vector(rr, Qt, gdig, gplus, p)
            v0 = shifted_vector([], Qt, gdig, gplus, p)
            sr = sum(vr)
            s0 = sum(v0)
            ctrl["true"] += sig * sig
            ctrl["rand"] += sr * sr
            ctrl["zero"] += s0 * s0
            ctrl["diag_true"] += nz
            ctrl["diag_rand"] += sum(1 for x in vr if x)
            ctrl["diag_zero"] += sum(1 for x in v0 if x)
            ctrl["n"] += 1
        if idx < n_cov:
            fd = factor_degrees(Qt, p)
            cv = is_thm1_covered(fd, m + 1)
            odd = [d for d, e in fd if e & 1]
            d1 = max(odd) if odd else 0
            isp = fd == [(n - 1, 1)]
            cov["n"] += 1
            cov["M2_all"] += sig * sig
            if cv:
                cov["covered"] += 1
                cov["M2_cov"] += sig * sig
            if isp:
                cov["prime"] += 1
                cov["M2_prime"] += sig * sig
            if all(e == 1 for _, e in fd):
                cov["sqf"] += 1
            bk = d1_buckets.setdefault(d1, [0, 0])
            bk[0] += 1
            bk[1] += sig * sig
    # C(H) from Fourier-on-H
    Cvals = mixed_fft([complex(x) for x in Chat], orders, inverse=True)
    CH = [x.real for x in Cvals]
    CH_int = [int(round(x)) for x in CH]
    ck.check(abs(CH[0] - C0) < 1e-6 * max(1, C0) + 1e-6, f"C(0) mismatch p={p} n={n}")
    ck.check(abs(sum(CH_int) - M2) == 0, f"sum_H C(H) != M2 p={p} n={n}: {sum(CH_int)} vs {M2}")
    ck.check(abs(Chat[0] - M2) < 1e-6 * max(1, M2) + 1e-6, f"Chat(0) != M2 p={p} n={n}")
    ck.check(min(Chat) > -1e-6, f"Chat negative p={p} n={n}")
    ck.check(abs(sum(Chat) - V * C0) < 1e-6 * V * max(1, C0), f"Parseval-on-H p={p} n={n}")
    ck.check(max(abs(x - y) for x, y in zip(CH, CH_int)) < 1e-6 * max(1, C0) + 0.01, f"C(H) not integral p={p} n={n}")
    ck.check(parity_bad == 0, f"mod-4 parity Sigma == |V| violated p={p} n={n}: {parity_bad}/{parity_tested}")
    pn = p ** n
    # H classes
    classes = {}
    for h in range(V):
        dc = deg_class(gdig[h])
        lst = classes.setdefault(dc, [])
        lst.append(CH_int[h])
    hstats = {}
    for dc in sorted(classes):
        lst = classes[dc]
        cnt = len(lst)
        s = sum(lst) * scale
        hstats[str(dc)] = {
            "count": cnt,
            "sum_C": s,
            "mean_C_over_pn_half": (sum(lst) * scale / cnt) / (pn ** 0.5),
            "rms_C_over_pn_half": (sum(x * x for x in lst) / cnt) ** 0.5 * scale / (pn ** 0.5),
            "max_abs_C_over_pn": max(abs(x) for x in lst) * scale / pn,
        }
    offH = [CH_int[h] for h in range(1, V)]
    gamma = abs(sum(offH)) / max(1, sum(abs(x) for x in offH))
    meanChat = sum(Chat) / V
    perc = sum(1 for x in Chat if x <= Chat[0] + 1e-9) / V
    M2s = M2 * scale
    C0s = C0 * scale
    target = p ** (n + m + 1) / n ** 4
    out = {
        "p": p,
        "n": n,
        "m": m,
        "V": V,
        "N_Q": NQ,
        "exhaustive": exhaustive,
        "cosets_used": nk,
        "S2_est": S2 * scale,
        "M2_est": M2s,
        "C0_est": C0s,
        "c2_hat": C0s / pn,
        "M2_over_C0": M2 / max(1, C0),
        "M2_over_NQV": M2s / (NQ * V),
        "M2_over_target_p_n_m_1_over_n4": M2s / target,
        "M2_over_trivial_NQ_V2": M2s / (NQ * V * V),
        "CS_bound_S2_over_pn": (NQ * M2s) ** 0.5 / pn,
        "S2_over_pn": S2 * scale / pn,
        "mod4_parity": {"cosets_without_zero_terms": parity_tested, "violations": parity_bad},
        "H_classes_by_degH": hstats,
        "H_avg_gain_Gamma": gamma,
        "fourier_on_H": {
            "Chat0_over_mean": Chat[0] / meanChat,
            "Chat0_percentile": perc,
            "max_over_mean": max(Chat) / meanChat,
            "min_over_mean": min(Chat) / meanChat,
        },
    }
    if ctrl["n"]:
        out["controls"] = {
            "n_cosets": ctrl["n"],
            "M2_true_over_nV": ctrl["true"] / (ctrl["n"] * V),
            "M2_rand_r_over_nV": ctrl["rand"] / (ctrl["n"] * V),
            "M2_zero_r_over_nV": ctrl["zero"] / (ctrl["n"] * V),
            "diag_true_over_nV": ctrl["diag_true"] / (ctrl["n"] * V),
            "diag_rand_over_nV": ctrl["diag_rand"] / (ctrl["n"] * V),
            "diag_zero_over_nV": ctrl["diag_zero"] / (ctrl["n"] * V),
        }
    if cov["n"]:
        out["coverage"] = {
            "n_cosets": cov["n"],
            "frac_thm1_covered": cov["covered"] / cov["n"],
            "share_M2_from_covered": cov["M2_cov"] / max(1, cov["M2_all"]),
            "frac_prime_Q": cov["prime"] / cov["n"],
            "share_M2_from_prime_Q": cov["M2_prime"] / max(1, cov["M2_all"]),
            "frac_squarefree_Q": cov["sqf"] / cov["n"],
            "mean_Sigma2_over_V_by_d1": {
                str(d1): {"count": bk[0], "mean_Sigma2_over_V": bk[1] / (bk[0] * V)}
                for d1, bk in sorted(d1_buckets.items())
            },
        }
    # distribution of Sigma(Q)/|V|
    sv = [abs(s) / V for s in sig_list]
    sv.sort()
    out["Sigma_over_V_quantiles"] = {
        "q50": sv[len(sv) // 2],
        "q90": sv[int(0.9 * (len(sv) - 1))],
        "q99": sv[int(0.99 * (len(sv) - 1))],
        "max": sv[-1],
    }
    print(f"  [A1] p={p} n={n} |V|={V} cosets={nk}/{NQ} M2/C0={M2 / max(1, C0):.4f} ({time.time() - t0:.1f}s)", flush=True)
    return out


# ---------------------------------------------------------------------------
# Suite 0 (Part A identities)
# ---------------------------------------------------------------------------


def suite0_partA(ck):
    res = {}
    # (0a) Pellet mu vs factorization mu
    rng = random.Random(101)
    bad = 0
    tot = 0
    for p in (3, 5, 7):
        for n in range(2, 12):
            if n % p == 0:
                continue
            for _ in range(60):
                f = trim([rng.randrange(p) for _ in range(n)] + [1])
                a = mu_pellet(f, p)
                b = mu_factor(f, p)
                tot += 1
                if a != b:
                    bad += 1
    ck.check(bad == 0, f"Pellet mu mismatches {bad}")
    res["pellet_mu_vs_factor_mu"] = {"tested": tot, "mismatches": bad}
    # (0b) Frobenius-fiber identity (F_G / Qt) == ((r_Q + G) / Qt), r_Q = Frob^{-1}(F mod rad Qt)
    frob = {}
    for (p, n, nkeys) in ((3, 7, None), (5, 6, None), (7, 8, 150), (3, 10, 300), (5, 11, 60)):
        m, r, gpos, cpos = coset_layout(p, n)
        V, gdig, gplus = v_index_tables(p, m)
        NQ = p ** len(cpos)
        _, inv, _ = field(p)
        rr = random.Random(202 + p + n)
        keys = list(range(NQ)) if nkeys is None else sorted(rr.sample(range(NQ), nkeys))
        mism = 0
        mism_mu = 0
        tested = 0
        for key in keys:
            F = base_poly(key, n, cpos, p)
            Qt = [(x * inv[r]) % p for x in pderiv(F, p)]
            R = radical(Qt, p)
            rQ = frob_inverse(trim(list(F)), R, p) if len(R) > 1 else []
            for g in range(V):
                FG = list(F)
                for j, gj in enumerate(gdig[g]):
                    FG[p * j] = gj
                FG = trim(FG)
                lhs = jacobi(FG, Qt, p)
                rhs = jacobi(padd(rQ, trim(list(gdig[g])), p), Qt, p)
                tested += 1
                if lhs != rhs:
                    mism += 1
                if n <= 8 or g < 3:
                    if mu_pellet(FG, p) != mu_factor(FG, p):
                        mism_mu += 1
        ck.check(mism == 0, f"Frobenius-fiber identity mismatches p={p} n={n}: {mism}")
        ck.check(mism_mu == 0, f"mu mismatches in fiber p={p} n={n}: {mism_mu}")
        frob[f"F{p}_n{n}"] = {"cosets": len(keys), "pairs_tested": tested, "mismatches": mism, "mu_mismatches": mism_mu}
    res["frobenius_fiber_identity"] = frob
    # (0c) M_2 three ways (direct C(H) over all F, coset sum of squares, Fourier-on-H)
    three = {}
    for (p, n) in ((3, 7), (3, 8), (5, 6), (5, 7)):
        m, r, gpos, cpos = coset_layout(p, n)
        V, gdig, gplus = v_index_tables(p, m)
        # mu table over all F in M_n by code of lower n coefficients
        N = p ** n
        mut = [0] * N
        for c in range(N):
            f = decode(c, n, p) + [1]
            mut[c] = mu_pellet(f, p)
        # g(F) = mu(F) mu(F+1)
        def plus_one(c):
            c0 = c % p
            return c - c0 + (c0 + 1) % p
        gt = [mut[c] * mut[plus_one(c)] for c in range(N)]
        # direct C(H)
        hp_codes = []
        for h in range(V):
            hp_codes.append(gdig[h])
        Cdir = []
        for h in range(V):
            s = 0
            hd = gdig[h]
            for c in range(N):
                if gt[c] == 0:
                    continue
                dig = decode(c, n, p)
                for j, hj in enumerate(hd):
                    if hj:
                        dig[p * j] = (dig[p * j] + hj) % p
                s += gt[c] * gt[code_of(dig, p)]
            Cdir.append(s)
        M2_dir = sum(Cdir)
        # coset way + Fourier on H
        ck_local = Checker("tmp")
        out = partA_case(p, n, None, 1, 0, 0, ck_local)
        M2_cos = out["M2_est"]
        ck.check(ck_local.viol == 0, f"partA internal checks failed p={p} n={n}")
        # recompute C(H) via cosets directly for exact comparison
        _, inv, _ = field(p)
        NQ = p ** len(cpos)
        Ccos = [0] * V
        addt = [[code_of([(a + b) % p for a, b in zip(gdig[g], gdig[h])], p) for h in range(V)] for g in range(V)]
        for key in range(NQ):
            F = base_poly(key, n, cpos, p)
            Qt = [(x * inv[r]) % p for x in pderiv(F, p)]
            _, v = coset_vectors(F, Qt, gdig, gplus, p, n)
            for h in range(V):
                s = 0
                for g in range(V):
                    if v[g]:
                        s += v[g] * v[addt[g][h]]
                Ccos[h] += s
        ck.check(Cdir == Ccos, f"direct C(H) != coset C(H) p={p} n={n}")
        ck.check(M2_dir == M2_cos == sum(Ccos), f"M2 three-way mismatch p={p} n={n}: {M2_dir} {M2_cos}")
        three[f"F{p}_n{n}"] = {"M2_direct_sum_H_C": M2_dir, "M2_coset_sum_squares": M2_cos, "C0": Cdir[0], "S2": out["S2_est"]}
    res["M2_three_ways"] = three
    # (0d) Euler-Frobenius graded identity: N_c = F - c T F' kills component c^{-1}; (F(F+1)/Qt) = (N_c(N_c+1)/Qt)
    eu_bad = 0
    eu_tot = 0
    for (p, n) in ((3, 7), (5, 6), (7, 8)):
        _, inv, _ = field(p)
        rr = random.Random(303 + p)
        for _ in range(400):
            F = trim([rr.randrange(p) for _ in range(n)] + [1])
            dF = pderiv(F, p)
            lc = dF[-1]
            Qt = [(x * inv[lc]) % p for x in dF]
            ref = jacobi(F, Qt, p) * jacobi(padd(F, [1], p), Qt, p)
            for c in range(1, p):
                Nc = psub(F, pscale(pmul([0, 1], dF, p), c, p), p)
                ok = all((Nc[j] if j < len(Nc) else 0) == 0 for j in range(len(F)) if (j * c) % p == 1)
                val = jacobi(Nc, Qt, p) * jacobi(padd(Nc, [1], p), Qt, p)
                eu_tot += 1
                if (not ok) or val != ref:
                    eu_bad += 1
    ck.check(eu_bad == 0, f"Euler-Frobenius graded identity failures {eu_bad}")
    res["euler_frobenius_graded"] = {"tested": eu_tot, "failures": eu_bad}
    return res


# ---------------------------------------------------------------------------
# Suite A3: white-noise landscape of S_Q(r) on A/V for prime Q
# ---------------------------------------------------------------------------


def white_noise_case(p, n, seed, n_delta, ck):
    t0 = time.time()
    _, inv, _ = field(p)
    m, r, gpos, cpos = coset_layout(p, n)
    V, gdig, gplus = v_index_tables(p, m)
    d = n - 1
    NQ = p ** len(cpos)
    rng = random.Random(seed)
    # find prime Qt
    for _ in range(100000):
        key = rng.randrange(NQ)
        F = base_poly(key, n, cpos, p)
        Qt = [(x * inv[r]) % p for x in pderiv(F, p)]
        if is_irreducible(Qt, p):
            break
    else:
        raise RuntimeError("no prime Q found")
    order = p ** d - 1
    pf = prime_factors_int(order)
    gen = None
    for c in range(p):
        g = trim([c, 1])
        if all(ppowmod(g, order // l, Qt, p) != [1] for l in pf):
            gen = g
            break
    leg_tab = bytearray(p ** d)  # 0 -> 0, 1 -> +1, 2 -> -1
    if gen is not None:
        y = [1] + [0] * (d - 1)
        cc = gen[0]
        for k in range(order):
            code = 0
            for x in reversed(y):
                code = code * p + x
            leg_tab[code] = 1 if (k & 1) == 0 else 2
            # y <- y * (T + cc) mod Qt
            top = y[d - 1]
            ny = [0] * d
            for i in range(d - 1, 0, -1):
                ny[i] = (y[i - 1] + cc * y[i]) % p
            ny[0] = (cc * y[0]) % p
            if top:
                for i in range(d):
                    ny[i] = (ny[i] - top * Qt[i]) % p
            y = ny
    else:
        for c in range(1, p ** d):
            x = decode(c, d, p)
            sq = pmod(pmul(trim(list(x)), trim(list(x)), p), Qt, p)
            leg_tab[code_of(sq, p)] = 1
        for c in range(1, p ** d):
            if leg_tab[c] == 0:
                leg_tab[c] = 2
    sgn = [0, 1, -1]
    L = [sgn[x] for x in leg_tab]
    nhigh = d - (m + 1)
    K = p ** nhigh
    S = [0] * K
    stride = p ** (m + 1)
    for k in range(K):
        base = k * stride
        s = 0
        for g in range(V):
            s += L[base + g] * L[base + gplus[g]]
        S[k] = s
    # direct Sigma(Q) and r_Q
    J, v = coset_vectors(F, Qt, gdig, gplus, p, n)
    sigQ = sum(v)
    xq = pmod(trim(list(F)), Qt, p)
    rQ = ppowmod(xq, p ** (d - 1), Qt, p)
    ck.check(pmod(ppowmod(rQ, p, Qt, p), Qt, p) == xq, "Frobenius root check")
    rq_dig = rQ + [0] * (d - len(rQ))
    kq = code_of(rq_dig[m + 1:], p)
    ck.check(S[kq] == sigQ, f"S(r_Q) != Sigma(Q) p={p} n={n}: {S[kq]} vs {sigQ}")
    mean = sum(S) / K
    m2 = sum(x * x for x in S) / K
    m4 = sum(x ** 4 for x in S) / K
    var = m2 - mean * mean
    kurt = (sum((x - mean) ** 4 for x in S) / K) / (var * var) if var > 0 else 0.0
    absS = sorted(abs(x) for x in S)
    rank = sum(1 for x in absS if x < abs(sigQ)) / K
    tails = {f"frac_absS_ge_{lam}V": sum(1 for x in absS if x >= lam * V) / K for lam in (0.25, 0.5)}
    # covariance for random delta outside V
    weil = 3.0 * V * V * p ** (-d / 2.0)
    covs = []
    for _ in range(n_delta):
        while True:
            dd = [rng.randrange(p) for _ in range(nhigh)]
            if any(dd):
                break
        acc = 0
        for k in range(K):
            kd = decode(k, nhigh, p)
            k2 = code_of([(a + b) % p for a, b in zip(kd, dd)], p)
            acc += S[k] * S[k2]
        cov = acc / K
        covs.append(cov)
        ck.check(abs(cov) <= weil + 1e-9, f"Weil covariance bound violated p={p} n={n}: {cov} > {weil}")
    out = {
        "p": p,
        "n": n,
        "deg_Q": d,
        "V": V,
        "cosets_A_over_V": K,
        "generator_T_plus_c": gen is not None,
        "Sigma_Q_direct": sigQ,
        "S_at_rQ": S[kq],
        "mean_S": mean,
        "E_S2_over_V": m2 / V,
        "kurtosis": kurt,
        "max_absS_over_V": absS[-1] / V,
        "percentile_of_abs_S_at_rQ": rank,
        "tails": tails,
        "weil_cov_bound": weil,
        "max_abs_cov_over_E_S2": max(abs(c) for c in covs) / m2 if covs else 0.0,
        "max_abs_cov_over_weil_bound": max(abs(c) for c in covs) / weil if covs else 0.0,
        "n_delta": n_delta,
    }
    print(f"  [A3] p={p} n={n} K={K} E S^2/V={m2 / V:.4f} rank(r_Q)={rank:.3f} ({time.time() - t0:.1f}s)", flush=True)
    return out


# ---------------------------------------------------------------------------
# Suite A4: exact exponent bookkeeping ([T] arithmetic)
# ---------------------------------------------------------------------------


def H2(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def suite_A4_exponents(ck):
    rows = []
    for p in (3, 5, 7, 11, 13):
        # asymptotic exponents (as multiples of n, base p)
        slack = Fraction(1, p)                    # |V| = p^{n/p}: slack of M_2 target over diagonal
        pv_gap_prime = Fraction(1, 2) - Fraction(1, p)  # PV deficit at d_1 = n-1
        thm1_limit = Fraction(2, p)               # Thm 1 handles deg(odd rem) < 2n/p
        # Betti budgets (necessary for Deligne-type bounds): pointwise B <= p^{n/(2p)}/n^2 ; family B <= p^{(1+1/p) n /2}/n^4
        bud_pt_bits = (1 / (2 * p)) * math.log2(p)
        bud_fam_bits = ((1 + 1 / p) / 2) * math.log2(p)
        binom_bits = H2(1 / p)
        rows.append({
            "p": p,
            "M2_slack_exponent_over_diag": slack,
            "PV_gap_at_prime_Q": pv_gap_prime,
            "thm1_odd_remainder_limit": thm1_limit,
            "betti_budget_pointwise_bits_per_n": bud_pt_bits,
            "betti_budget_family_bits_per_n": bud_fam_bits,
            "binom_n_n_over_p_bits_per_n": binom_bits,
            "pointwise_binom_minus_budget_bits": binom_bits - bud_pt_bits,
            "q_threshold_pointwise_Weil_RH": 2 ** (2 * p * binom_bits),
        })
    # c_2(p) = prod_P (1 - 2|P|^{-2}) and the effective threshold n_0(p): c_2 n^4 < p^{m+1}
    def n_irred(p_, d_):
        # Gauss: (1/d) sum_{e|d} mu(e) p^{d/e}
        tot = 0
        for e in range(1, d_ + 1):
            if d_ % e == 0:
                mu_e = 1
                x = e
                f_ = 2
                sq = False
                while f_ * f_ <= x:
                    if x % f_ == 0:
                        x //= f_
                        if x % f_ == 0:
                            sq = True
                            break
                        mu_e = -mu_e
                    f_ += 1
                if sq:
                    mu_e = 0
                elif x > 1:
                    mu_e = -mu_e
                tot += mu_e * p_ ** (d_ // e)
        return tot // d_
    c2_rows = []
    for p in (3, 5, 7, 11):
        lc2 = 0.0
        for d_ in range(1, 80):
            lc2 += n_irred(p, d_) * math.log1p(-2.0 * p ** (-2.0 * d_))
        c2 = math.exp(lc2)
        n0 = None
        for n in range(2, 2000):
            if n % p == 0:
                continue
            if c2 * n ** 4 < p ** (n // p + 1):
                n0 = n
                break
        c2_rows.append({"p": p, "c2": c2, "n0_diag_meets_target": n0})
    # modulus-family extension no-go: diag over all Q of degree n-1 = p^{n+m}; target p^{n+m+1}/n^4
    ext = []
    for p in (3, 5, 7):
        for n in (8, 11, 16, 21, 51, 101):
            if n % p == 0:
                continue
            m = n // p
            ratio = Fraction(p ** (n + m), 1) / (Fraction(p ** (n + m + 1), n ** 4))
            ext.append({"p": p, "n": n, "allQ_diag_over_target": float(ratio), "fails": ratio > 1})
            ck.check((ratio > 1) == (n ** 4 > p), f"extension no-go arithmetic p={p} n={n}")
    return {"exponent_table": rows, "modulus_extension_no_go": ext, "c2_and_threshold": c2_rows}


# ===========================================================================
# PART B: G_{B^2} = G_B x (F_p[T]/B, +), Adm_{B^2}, coset-typicality ratio, split audit
# ===========================================================================


class Bdata:
    """Group coordinates for units mod B^2 via u -> (dlog_{pi}(u mod pi) for pi | B, dlog_B(u) digits)."""

    def __init__(self, B, p):
        self.p = p
        self.B = B
        self.b = len(B) - 1
        self.B2 = pmul(B, B, p)
        self.Bp = pderiv(B, p)
        self.Bpp = pderiv(self.Bp, p)
        fd = sff(B, p)
        assert len(fd) == 1 and fd[0][1] == 1, "B must be squarefree"
        # split B into irreducible factors (small degrees: brute force)
        self.pis = []
        rem = list(B)
        for dd in range(1, self.b + 1):
            for P in all_monic(dd, p):
                if len(rem) - 1 < dd:
                    break
                if is_irreducible(P, p):
                    q_, r_ = pdivmod(rem, P, p)
                    if not r_:
                        self.pis.append(P)
                        rem = q_
        assert len(rem) == 1
        self.logt = []
        self.orders = []
        for P in self.pis:
            dP = len(P) - 1
            o = p ** dP - 1
            pf = prime_factors_int(o)
            gen = None
            for c in range(1, p ** dP):
                g = trim(decode(c, dP, p))
                if not g:
                    continue
                if all(ppowmod(g, o // l, P, p) != [1] for l in pf):
                    gen = g
                    break
            tab = {}
            y = [1]
            for k in range(o):
                tab[code_of(y + [0] * (dP - len(y)), p)] = k
                y = pmod(pmul(y, gen, p), P, p)
            self.logt.append((P, dP, tab))
            self.orders.append(o)
        self.orders_dlog = [p] * self.b
        self.all_orders = self.orders + self.orders_dlog
        self.size = 1
        for o in self.all_orders:
            self.size *= o
        self.Bp_inv = pinvmod(self.Bp, B, p)
        self.beta = pmod(pmul(self.Bpp, self.Bp_inv, p), B, p)

    def coords(self, u):
        """u: polynomial coprime to B. returns (list of logs, dlog digit list)."""
        p = self.p
        logs = []
        for (P, dP, tab) in self.logt:
            x = pmod(u, P, p)
            logs.append(tab[code_of(x + [0] * (dP - len(x)), p)])
        ub = pmod(u, self.B, p)
        dl = pmod(pmul(pderiv(u, p), pinvmod(ub, self.B, p), p), self.B, p)
        return logs, dl + [0] * (self.b - len(dl))

    def index(self, logs, dl):
        idx = 0
        stride = 1
        for x, o in zip(logs + dl, self.all_orders):
            idx += x * stride
            stride *= o
        return idx

    def coset_of_index(self, idx):
        # dlog digits are the last b mixed-radix axes
        s = 1
        for o in self.orders:
            s *= o
        return idx // s, idx % s, s


def car_fin_zero(K, B, p):
    Bp = pderiv(B, p)
    Bpp = pderiv(Bp, p)
    fin = psub(pmul(pderiv(K, p), Bp, p), pmul(K, Bpp, p), p)
    return not pmod(fin, B, p)


def suite0_partB(ck):
    res = {}
    rng = random.Random(404)
    rows = []
    for p in (3, 5, 7):
        for b in (2, 3):
            if p == 7 and b == 3:
                continue
            Bs = [B for B in all_monic(b, p) if len(sff(B, p)) == 1 and sff(B, p)[0][1] == 1]
            Bs = Bs[:: max(1, len(Bs) // 4)][:4]
            for B in Bs:
                bd = Bdata(B, p)
                B2 = bd.B2
                units = []
                for c in range(p ** (2 * b)):
                    u = trim(decode(c, 2 * b, p))
                    if u and len(pgcd(u, B, p)) == 1:
                        units.append(u)
                phiB2 = len(units)
                imgs = set()
                adm_dlog = set()
                carfin = set()
                for u in units:
                    logs, dl = bd.coords(u)
                    imgs.add(bd.index(logs, dl))
                    if trim(list(dl)) == bd.beta:
                        adm_dlog.add(code_of(u, p))
                    if car_fin_zero(u, B, p):
                        carfin.add(code_of(u, p))
                ck.check(len(imgs) == phiB2 == bd.size, f"dlog iso not bijective p={p} B={B}")
                # homomorphism on random pairs
                hom_bad = 0
                for _ in range(30):
                    u1 = units[rng.randrange(phiB2)]
                    u2 = units[rng.randrange(phiB2)]
                    w = pmod(pmul(u1, u2, p), B2, p)
                    l1, d1 = bd.coords(u1)
                    l2, d2 = bd.coords(u2)
                    lw, dw = bd.coords(w)
                    ok = all((a + b_) % o == c for a, b_, c, o in zip(l1, l2, lw, bd.orders))
                    ok = ok and all((a + b_) % p == c for a, b_, c in zip(d1, d2, dw))
                    if not ok:
                        hom_bad += 1
                ck.check(hom_bad == 0, f"dlog iso not homomorphic p={p} B={B}")
                # Adm via Frobenius: B' w^p mod B^2
                adm_frob = set()
                for c in range(p ** b):
                    w = trim(decode(c, b, p))
                    if w and len(pgcd(w, B, p)) == 1:
                        wp = [0] * (p * (len(w) - 1) + 1)
                        for i, x in enumerate(w):
                            wp[p * i] = x
                        adm_frob.add(code_of(pmod(pmul(bd.Bp, trim(wp), p), B2, p), p))
                ck.check(adm_frob == adm_dlog == carfin, f"Adm characterisations differ p={p} B={B}")
                # additive subspace {u : B | u'B' - uB''} = {R'B - RB'}
                addsp = set()
                for c in range(p ** (2 * b)):
                    u = trim(decode(c, 2 * b, p))
                    if car_fin_zero(u, B, p):
                        addsp.add(c)
                wr = set()
                for c in range(p ** b):
                    R = trim(decode(c, b, p))
                    wr.add(code_of(pmod(psub(pmul(pderiv(R, p), B, p), pmul(R, bd.Bp, p), p), B2, p), p))
                ck.check(addsp == wr and len(addsp) == p ** b, f"additive Adm subspace p={p} B={B}")
                rows.append({"p": p, "b": b, "B": B, "phi_B2": phiB2, "adm_size": len(adm_dlog),
                             "additive_subspace_size": len(addsp), "beta_is_zero": not bd.beta})
    res["dlog_iso_and_adm"] = rows
    # admissible affine subspace count: #{K in M_{2b+d} : Car(K/B^2)=0} = p^{b+d-a}
    cnt_rows = []
    for (p, b, d) in ((3, 2, 3), (3, 2, 1), (5, 2, 2), (3, 3, 3), (3, 2, 6)):
        # number of Cartier positions j = p*i + p - 1 strictly below deg Q = d (d mod p != p-1 here)
        assert d % p != p - 1
        a = sum(1 for j in range(d) if j % p == p - 1)
        B = None
        for cand in all_monic(b, p):
            if is_irreducible(cand, p):
                B = cand
                break
        B2 = pmul(B, B, p)
        tot = 0
        good = 0
        for c in range(p ** (2 * b + d)):
            K = decode(c, 2 * b + d, p) + [1]
            Qk, Rk = pdivmod(K, B2, p)
            okinf = all((Qk[i] if i < len(Qk) else 0) == 0 for i in range(p - 1, len(Qk), p))
            okfin = car_fin_zero(Rk, B, p) if Rk else True
            tot += 1
            if okinf and okfin:
                good += 1
        ck.check(good == p ** (b + d - a), f"admissible count p={p} b={b} d={d}: {good}")
        cnt_rows.append({"p": p, "b": b, "d": d, "a": a, "count": good, "expected_p_pow_b_plus_d_minus_a": p ** (b + d - a)})
    res["admissible_affine_subspace"] = cnt_rows
    return res


# ---------------------------------------------------------------------------
# Coset statistics and the coset-typicality identity Var_Adm = R_B * avg_gamma Var_gamma
# ---------------------------------------------------------------------------


def coset_stats(N, bd):
    """N: list over group index (len bd.size). returns stats dict."""
    s_log = 1
    for o in bd.orders:
        s_log *= o
    ncos = bd.size // s_log
    means = []
    vars_ = []
    for gi in range(ncos):
        blk = N[gi * s_log:(gi + 1) * s_log]
        mu_ = sum(blk) / s_log
        v_ = sum((x - mu_) ** 2 for x in blk) / s_log
        means.append(mu_)
        vars_.append(v_)
    beta_digits = bd.beta + [0] * (bd.b - len(bd.beta))
    gb = 0
    stride = 1
    for x in beta_digits:
        gb += x * stride
        stride *= bd.p
    allmean = sum(N) / bd.size
    varG = sum((x - allmean) ** 2 for x in N) / bd.size
    avg = sum(vars_) / ncos
    var_adm = vars_[gb]
    out = {
        "ncos": ncos,
        "varG": varG,
        "avg_within_coset_var": avg,
        "var_adm": var_adm,
        "R_B": var_adm / avg if avg > 0 else float("nan"),
        "percentile": (sum(1 for x in vars_ if x < var_adm) + 0.5 * sum(1 for x in vars_ if x == var_adm)) / ncos,
        "max_over_avg": max(vars_) / avg if avg > 0 else float("nan"),
        "M2_over_avg": (sum(x * x for x in vars_) / ncos) ** 0.5 / avg if avg > 0 else float("nan"),
        "M4_over_avg": (sum(x ** 4 for x in vars_) / ncos) ** 0.25 / avg if avg > 0 else float("nan"),
        "var_adm_over_varG": var_adm / varG if varG > 0 else float("nan"),
        "mean_all": allmean,
        "mean_adm": means[gb],
        "coset_mean_var_over_varG": (sum((x - allmean) ** 2 for x in means) / ncos) / varG if varG > 0 else float("nan"),
    }
    return out


def R_via_characters(N, bd):
    """compute R_B from the Psi_B phase sums: sum_{chi1!=1} |sum_lam c(chi1,lam) psibar_lam(beta)|^2 / sum |c|^2."""
    c = mixed_fft([complex(x) for x in N], bd.all_orders)
    s_log = 1
    for o in bd.orders:
        s_log *= o
    ncos = bd.size // s_log
    beta_digits = bd.beta + [0] * (bd.b - len(bd.beta))
    num = 0.0
    den = 0.0
    for chi in range(1, s_log):
        tot = 0j
        for lam in range(ncos):
            ld = decode(lam, bd.b, bd.p)
            ph = sum(a * b_ for a, b_ in zip(ld, beta_digits)) % bd.p
            # forward DFT used e(-<lam,gamma>/p); the coset evaluation multiplies by e(+<lam,beta>/p)
            z = c[lam * s_log + chi]
            tot += z * cmath.exp(2j * math.pi * ph / bd.p)
            den += z.real * z.real + z.imag * z.imag
        num += tot.real * tot.real + tot.imag * tot.imag
    return num / den if den > 0 else float("nan")


def is_1smooth(X, p):
    """True iff X splits into linear factors over F_p (multiplicities allowed)."""
    f = list(X)
    while len(f) > 1:
        hit = False
        for a in range(p):
            # synthetic division by (T - a)
            n_ = len(f) - 1
            q = [0] * n_
            acc = 0
            for i in range(n_, -1, -1):
                acc = (acc * a + f[i]) % p
                if i > 0:
                    q[i - 1] = acc
            if acc == 0:
                f = trim(q)
                hit = True
                break
        if not hit:
            return False
    return True


_POLY_CACHE = {}


def poly_catalogue(p, deg):
    key = (p, deg)
    if key not in _POLY_CACHE:
        cat = []
        for X in all_monic(deg, p):
            cat.append((X, mu_pellet(X, p), is_1smooth(X, p)))
        _POLY_CACHE[key] = cat
    return _POLY_CACHE[key]


def factor_table(bd, deg, wname, sm=1):
    """list of (index, weight, second_coeff) for monic X of degree deg coprime to B."""
    p = bd.p
    assert sm == 1
    out = []
    for X, muX, sm1 in poly_catalogue(p, deg):
        if len(pgcd(X, bd.B, p)) != 1:
            continue
        if wname == "const_1":
            w = 1.0
        elif wname == "smooth":
            w = 1.0 if sm1 else 0.0
        elif wname == "mu":
            w = float(muX)
        else:
            raise ValueError(wname)
        if w == 0.0:
            continue
        logs, dl = bd.coords(X)
        s2 = X[deg - 1] if deg >= 1 else 0
        out.append((bd.index(logs, dl), w, s2))
    return out


def pth_power_table(bd, deg0, wname):
    """factor Y0^p for Y0 monic of degree deg0 coprime to B (const_1 / mu weights)."""
    p = bd.p
    out = []
    for Y0 in all_monic(deg0, p):
        if len(pgcd(Y0, bd.B, p)) != 1:
            continue
        w = 1.0 if wname != "mu" else float(mu_pellet(Y0, p))
        if w == 0.0:
            continue
        Yp = [0] * (p * deg0 + 1)
        for i, x in enumerate(Y0):
            Yp[p * i] = x
        logs, dl = bd.coords(trim(Yp))
        out.append((bd.index(logs, dl), w, 0))
    return out


def convolve_tables(tables, bd, use_car):
    """exact count N over G_{B^2} (x Z/p car axis if use_car) via FFT product."""
    p = bd.p
    size = bd.size * (p if use_car else 1)
    orders = bd.all_orders + ([p] if use_car else [])
    prod = None
    for tab in tables:
        arr = [0j] * size
        for idx, w, s2 in tab:
            full = idx + (bd.size * (s2 % p) if use_car else 0)
            arr[full] += w
        fa = mixed_fft(arr, orders)
        prod = fa if prod is None else [x * y for x, y in zip(prod, fa)]
    res = mixed_fft(prod, orders, inverse=True)
    if use_car:
        target = (2 * (bd.B[bd.b - 1] if bd.b >= 1 else 0)) % p
        return [res[i + bd.size * target].real for i in range(bd.size)]
    return [x.real for x in res]


def pick_Bs(p, b, kmax):
    allB = [B for B in all_monic(b, p) if (lambda s: len(s) == 1 and s[0][1] == 1)(sff(B, p))]
    irr = [B for B in allB if is_irreducible(B, p)]
    red = [B for B in allB if not is_irreducible(B, p)]
    out = []
    i = j = 0
    while len(out) < kmax and (i < len(irr) or j < len(red)):
        if i < len(irr):
            out.append(irr[i])
            i += 1
        if len(out) < kmax and j < len(red):
            out.append(red[j])
            j += 1
    return out


def split_specs(p, b, d):
    tot = 2 * b + d
    x = (tot + 1) // 2
    h = tot - x
    specs = [("sym", [x, h])]
    if h - 1 >= 1:
        specs.append(("asym+1", [x + 1, h - 1]))
    if h - 2 >= 1:
        specs.append(("asym+2", [x + 2, h - 2]))
    if d >= 2:
        # Y strictly longer than the modulus B^2 (h = 2b + 1), X short
        specs.append(("longY_h=2b+1", [d - 1, 2 * b + 1]))
    # three factors
    t1 = tot // 3
    t2 = (tot - t1) // 2
    t3 = tot - t1 - t2
    if t1 >= 1:
        specs.append(("xyz", [t1, t2, t3]))
    seen = set()
    out = []
    for name, degs in specs:
        key = tuple(sorted(degs))
        if key in seen:
            continue
        seen.add(key)
        out.append((name, degs))
    return out


def suite_B3_split_audit(ck):
    configs = [
        # (p, b, d, nB)
        (3, 2, 2, 4), (3, 3, 2, 4), (3, 2, 3, 4), (3, 3, 3, 3), (3, 4, 2, 2),
        (5, 2, 2, 4), (5, 3, 2, 2), (7, 2, 2, 3),
    ]
    rows = []
    rcheck = []
    for (p, b, d, nB) in configs:
        a = d // p
        use_car = a >= 1
        # Car_inf via second coefficients is exact only for d = p (single condition [T^{p-1}] Q = 0)
        assert (not use_car) or d == p
        for B in pick_Bs(p, b, nB):
            t0 = time.time()
            bd = Bdata(B, p)
            qb = p ** b
            for sname, degs in split_specs(p, b, d):
                for wname in ("const_1", "smooth", "mu"):
                    if wname == "smooth" and min(degs) <= 1:
                        continue
                    if sname.startswith("longY") and wname == "const_1":
                        continue
                    tabs = [factor_table(bd, dg, wname, sm=1) for dg in degs]
                    if any(len(t) == 0 for t in tabs):
                        continue
                    N = convolve_tables(tabs, bd, use_car)
                    st = coset_stats(N, bd)
                    if st["avg_within_coset_var"] <= 1e-12:
                        continue
                    if len(rcheck) < 12:
                        Rc = R_via_characters(N, bd)
                        rcheck.append({"p": p, "b": b, "d": d, "B": B, "split": sname, "w": wname,
                                       "R_direct": st["R_B"], "R_characters": Rc})
                        ck.check(abs(Rc - st["R_B"]) <= 1e-6 * max(1.0, abs(Rc)), f"coset identity R mismatch {p} {B} {sname} {wname}: {Rc} vs {st['R_B']}")
                    ck.check(st["R_B"] <= qb * (1 + 1e-9), f"R_B > q^b ?! {p} {B} {sname} {wname}")
                    supp = sum(1 for x_ in N if abs(x_) > 1e-9) / len(N)
                    row = {"p": p, "b": b, "d": d, "a": a, "car_inf": use_car, "B": B,
                           "B_irreducible": is_irreducible(B, p), "split": sname, "degs": degs,
                           "weight": wname, "q_pow_b": qb, "support_frac": supp,
                           "dense": supp >= 0.9}
                    row.update(st)
                    if wname != "mu" and st["mean_adm"] != 0:
                        row["rel_var_adm"] = st["var_adm"] / st["mean_adm"] ** 2
                        row["rel_var_G"] = st["varG"] / st["mean_all"] ** 2 if st["mean_all"] else float("nan")
                    rows.append(row)
            print(f"  [B3] p={p} b={b} d={d} B={B} ({time.time() - t0:.1f}s)", flush=True)
    # aggregate per (p,b,d,split,weight)
    agg = {}
    for r_ in rows:
        key = f"F{r_['p']}_b{r_['b']}_d{r_['d']}|{r_['split']}|{r_['weight']}"
        g = agg.setdefault(key, {"nB": 0, "R_sum": 0.0, "R_max": 0.0, "perc_sum": 0.0, "maxavg_max": 0.0,
                                 "M4_max": 0.0, "q_pow_b": r_["q_pow_b"], "ratio_adm_G_sum": 0.0})
        g["nB"] += 1
        g["R_sum"] += r_["R_B"]
        g["R_max"] = max(g["R_max"], r_["R_B"])
        g["perc_sum"] += r_["percentile"]
        g["maxavg_max"] = max(g["maxavg_max"], r_["max_over_avg"])
        g["M4_max"] = max(g["M4_max"], r_["M4_over_avg"])
        g["ratio_adm_G_sum"] += r_["var_adm_over_varG"]
    agg_out = {}
    for k in sorted(agg):
        g = agg[k]
        agg_out[k] = {"nB": g["nB"], "R_mean": g["R_sum"] / g["nB"], "R_max": g["R_max"],
                      "percentile_mean": g["perc_sum"] / g["nB"], "max_over_avg_max": g["maxavg_max"],
                      "M4_over_avg_max": g["M4_max"], "q_pow_b_CS_loss": g["q_pow_b"],
                      "var_adm_over_varG_mean": g["ratio_adm_G_sum"] / g["nB"]}
    def summ(sel):
        if not sel:
            return {"n_rows": 0}
        allR = [r_["R_B"] for r_ in sel]
        return {
            "n_rows": len(sel),
            "R_B_min": min(allR),
            "R_B_max": max(allR),
            "R_B_mean": sum(allR) / len(allR),
            "max_R_over_qb": max(r_["R_B"] / r_["q_pow_b"] for r_ in sel),
            "max_log_qb_R": max((math.log(max(r_["R_B"], 1e-300)) / math.log(r_["q_pow_b"])) for r_ in sel),
            "percentile_mean": sum(r_["percentile"] for r_ in sel) / len(sel),
            "max_over_avg_max": max(r_["max_over_avg"] for r_ in sel),
        }
    dense = [r_ for r_ in rows if r_["dense"]]
    sparse = [r_ for r_ in rows if not r_["dense"]]
    summary = {"all": summ(rows), "dense_support": summ(dense), "sparse_support": summ(sparse)}
    by_w = {}
    for w in ("const_1", "mu", "smooth"):
        by_w[w] = summ([r_ for r_ in dense if r_["weight"] == w])
    summary["dense_by_weight"] = by_w
    by_split = {}
    for r_ in dense:
        by_split.setdefault(r_["split"], []).append(r_)
    summary["dense_by_split"] = {k: summ(v) for k, v in sorted(by_split.items())}
    return {"rows": rows, "aggregate": agg_out, "summary": summary, "R_identity_checks": rcheck}


def suite_B3b_cartier_toy(ck):
    """Cartier-shifted split K = X * Y0^p: exact annihilation when deg Y0 >= b (toy degrees only)."""
    rows = []
    for (p, b, x, y0) in ((3, 2, 1, 2), (3, 2, 2, 2), (3, 2, 1, 3), (5, 2, 1, 2), (3, 3, 1, 3)):
        for B in pick_Bs(p, b, 2):
            bd = Bdata(B, p)
            for wname in ("const_1", "mu"):
                tabs = [factor_table(bd, x, "const_1" if wname == "const_1" else "mu"), pth_power_table(bd, y0, "const_1")]
                N = convolve_tables(tabs, bd, False)
                st = coset_stats(N, bd)
                pred_zero = y0 >= b
                ok = (st["var_adm"] <= 1e-9 * max(1.0, abs(st["mean_adm"]) ** 2 + 1.0)) if pred_zero else True
                ck.check(ok, f"Cartier toy annihilation failed p={p} B={B} x={x} y0={y0} w={wname}")
                deg_K = x + p * y0
                rows.append({"p": p, "b": b, "B": B, "deg_X": x, "deg_Y0": y0, "deg_K": deg_K,
                             "weight_X": wname, "predicted_exact_zero": pred_zero,
                             "var_adm": st["var_adm"], "avg_within_coset_var": st["avg_within_coset_var"],
                             "varG": st["varG"],
                             "needs_pb_le_2b_plus_d": f"{p}*{b} <= {deg_K}"})
    return rows


def suite_B4_exponents(ck):
    """[T] arithmetic at the S22-1 / S23-1 corner parameters (b, d, tau/d)."""
    corners = [
        # (p, u, v, b, d, tau_over_d) from S22-1 Table 2.2 / S23-1 Suite 4
        (5, Fraction(24, 100), Fraction(49, 100), Fraction(49, 100), Fraction(3375, 10000), Fraction(541, 1000)),
        (5, Fraction(36, 100), Fraction(50, 100), Fraction(50, 100), Fraction(1750, 10000), Fraction(6, 10)),
        (5, Fraction(49, 100), Fraction(50, 100), Fraction(50, 100), Fraction(125, 10000), Fraction(6, 10)),
        (7, Fraction(36, 100), Fraction(50, 100), Fraction(50, 100), Fraction(1633, 10000), Fraction(714, 1000)),
        (7, Fraction(49, 100), Fraction(50, 100), Fraction(50, 100), Fraction(117, 10000), Fraction(714, 1000)),
        (3, Fraction(36, 100), Fraction(50, 100), Fraction(50, 100), Fraction(2100, 10000), Fraction(333, 1000)),
    ]
    rows = []
    for (p, u, v, b, d, tod) in corners:
        tau = d * tod
        # phase-blind (CS / pointwise) Adm bound: q^{b-d} relative; needed q^{-tau}
        cs_excess = b - d + tau
        # Cartier-shifted bypass needs a p-th power factor of degree >= p*b inside deg K = 2b + d
        cart_feasible = p * b <= 2 * b + d
        # higher-moment-over-cosets route: Var_Adm <= q^{b/k} avg ; need b/k <= d - tau
        kmin = math.ceil(b / (d - tau)) if d > tau else None
        # theta_max ~ 0.0006 d (L4706): minimal number of prime factors of a factor of degree b
        theta = Fraction(6, 10000) * d
        min_primes_deg_b = math.ceil(b / theta)
        rows.append({"p": p, "u": u, "v": v, "b": b, "d": d, "tau": tau,
                     "phase_blind_excess_exponent_b_minus_d_plus_tau": cs_excess,
                     "cartier_shift_feasible_pb_le_2b_plus_d": cart_feasible,
                     "k_min_coset_moment_route": kmin,
                     "theta_max_0p0006d": theta,
                     "min_prime_factors_in_degree_b_factor": min_primes_deg_b})
        ck.check(cs_excess > 0, f"phase-blind route unexpectedly closes at p={p} u={u}")
        ck.check(not cart_feasible, f"Cartier shift unexpectedly feasible p={p}")
    return rows


# ===========================================================================
# main
# ===========================================================================


def main():
    t_start = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.normpath(os.path.join(here, "..", "results", "c1_5_results.json"))
    results = {"meta": {"wave": "C1-5", "author": "nap", "python": "stdlib-only",
                        "seeds": "fixed (see source)", "note": "timings excluded for SHA-256 reproducibility"}}
    suites = {}

    print("[Suite 0A] Part A identities", flush=True)
    ck0a = Checker("suite_0A_partA_identities")
    t = time.time()
    results["suite_0A_partA_identities"] = suite0_partA(ck0a)
    suites[ck0a.name] = ck0a
    print(f"  done ({time.time() - t:.1f}s)", flush=True)

    print("[Suite 0B] Part B identities", flush=True)
    ck0b = Checker("suite_0B_partB_identities")
    t = time.time()
    results["suite_0B_partB_identities"] = suite0_partB(ck0b)
    suites[ck0b.name] = ck0b
    print(f"  done ({time.time() - t:.1f}s)", flush=True)

    print("[Suite A1/A2] H-landscape, Fourier-on-H, controls, coverage", flush=True)
    ckA = Checker("suite_A1_A2_H_landscape_and_coverage")
    cases = [
        # (p, n, nsample (None = exhaustive), seed, n_ctrl, n_cov)
        (3, 7, None, 11, 200, 400),
        (3, 8, None, 12, 400, 800),
        (3, 10, None, 13, 600, 2000),
        (3, 11, None, 14, 600, 2000),
        (3, 13, None, 15, 600, 2000),
        (3, 16, 700, 16, 300, 700),
        (5, 6, None, 21, 625, 625),
        (5, 7, None, 22, 800, 3125),
        (5, 8, None, 23, 800, 3000),
        (5, 9, None, 24, 800, 3000),
        (5, 11, 3000, 25, 600, 3000),
        (7, 8, 3000, 31, 600, 3000),
        (7, 9, 3000, 32, 600, 3000),
        (7, 15, 350, 33, 150, 350),
    ]
    A_out = []
    for (p, n, ns, sd, nc, ncv) in cases:
        A_out.append(partA_case(p, n, ns, sd, nc, ncv, ckA))
    results["suite_A1_A2_H_landscape_and_coverage"] = A_out
    suites[ckA.name] = ckA

    print("[Suite A3] white-noise landscape of S_Q(r) on A/V (prime Q)", flush=True)
    ckA3 = Checker("suite_A3_white_noise")
    wn = []
    for (p, n, sd) in ((3, 10, 41), (3, 13, 42), (5, 7, 43), (5, 8, 44), (7, 8, 45)):
        wn.append(white_noise_case(p, n, sd, 12, ckA3))
    results["suite_A3_white_noise"] = wn
    suites[ckA3.name] = ckA3

    print("[Suite A4] exponent bookkeeping", flush=True)
    ckA4 = Checker("suite_A4_exponents")
    results["suite_A4_exponents"] = suite_A4_exponents(ckA4)
    suites[ckA4.name] = ckA4

    print("[Suite B3] split audit (coset-typicality ratio R_B)", flush=True)
    ckB3 = Checker("suite_B3_split_audit")
    t = time.time()
    results["suite_B3_split_audit"] = suite_B3_split_audit(ckB3)
    suites[ckB3.name] = ckB3
    print(f"  done ({time.time() - t:.1f}s)", flush=True)

    print("[Suite B3b] Cartier-shifted toy annihilation", flush=True)
    ckB3b = Checker("suite_B3b_cartier_toy")
    results["suite_B3b_cartier_toy"] = suite_B3b_cartier_toy(ckB3b)
    suites[ckB3b.name] = ckB3b

    print("[Suite B4] exponent bookkeeping at hexagon corners", flush=True)
    ckB4 = Checker("suite_B4_exponents")
    results["suite_B4_exponents"] = suite_B4_exponents(ckB4)
    suites[ckB4.name] = ckB4

    total_checks = sum(c.n for c in suites.values())
    total_viol = sum(c.viol for c in suites.values())
    results["verification"] = {"suites": {k: v.summary() for k, v in suites.items()},
                               "total_checks": total_checks, "total_violations": total_viol}
    payload = json.dumps(rnd(results), indent=1, sort_keys=True, ensure_ascii=True) + "\n"
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(payload)
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"TOTAL checks={total_checks} violations={total_viol}")
    print(f"results sha256={sha}")
    print(f"runtime={time.time() - t_start:.1f}s")
    sys.exit(0 if total_viol == 0 else 1)


if __name__ == "__main__":
    main()
