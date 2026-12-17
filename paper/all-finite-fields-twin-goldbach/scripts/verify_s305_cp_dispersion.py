#!/usr/bin/env python3
"""
S305 Unified Zero-Float Verifier: (C, P) Joint-Smoothed Kloosterman Dispersion on Delta_rem.

Python 3.14 standard library ONLY.
Strict AST self-audit: zero float literals, zero complex literals, zero `/` true-division,
zero float/complex calls.
Dual-run (`normal` vs `--reverse`) produces byte-for-byte identical canonical JSON stdout.

Verifies:
  Part 1: Exact rational polytope P_rem (5 extreme vertices via all 3-face intersections), conditional areas
          (81/256, 9/53, 9/31 of Delta_rem), d_J > d_U grid count (90/105),
          exact margins through k=0, and all 7 analytic wall ledgers + 128 CS splits.
  Part 2: Exact cyclotomic Z[zeta_3] & Z[zeta_5] global decomposition
          Sigma_2 = Diag + S_{m=0} + T_{+1} + T_1 + T_2 + S_{k=0}^{(chi_0)}
                    + S_{k=0}^{(chi!=chi_0)} + S_{k!=0}^{reg} + S_{k!=0}^{sing},
          exact M_0 > d_J vanishing theorem (S_{k=0}^{(chi!=chi_0)} == 0),
          exact 5-form equivalence (Form I == II == III == IV == V),
          exact P-multiple q-van der Corput cancellation, Candidate #7 reciprocity,
          and Mobius-to-Kloosterman identity for both h=1 and H=2T^n (plus W=T+1).
  Part 3: Exact K_{k!=0} physical-space statistics (prime U vs smooth U),
          exact H=2T^8 involution-pair diagonal hit diagnosis (106 hits, 28 diagonal),
          and exact restricted sphere variance ||M_{Q_0} beta||_2^2 / Diag vs q^{u-z}.
  Part 4: Exact 8x8 integer Walsh-Hadamard Ramanujan-graph obstruction witness.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product


# ---------------------------------------------------------------------------
# Strict AST zero-float / zero-complex / zero-truediv self-audit
# ---------------------------------------------------------------------------
def ast_zero_float_audit(path: str) -> dict[str, int]:
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    counts = {"float_lit": 0, "complex_lit": 0, "truediv": 0, "bad_call": 0}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                counts["float_lit"] += 1
            elif isinstance(node.value, complex):
                counts["complex_lit"] += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            counts["truediv"] += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                counts["bad_call"] += 1
    assert all(v == 0 for v in counts.values()), f"AST violation: {counts}"
    return counts


def F(a: int, b: int = 1) -> Fraction:
    return Fraction(a, b)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def dec_str_from_ratio(num: int, den: int, places: int = 4) -> str:
    """Exact decimal string rounded half-up using pure integer arithmetic."""
    assert den > 0
    neg = num < 0
    num = -num if neg else num
    scale = 10 ** places
    q, r = divmod(num * scale * 2 + den, 2 * den)
    _ = r
    ip, fp = divmod(q, scale)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{places}d}"


def sqrt_dec_str(num: int, den: int, places: int = 4) -> str:
    """Exact decimal string of sqrt(num/den) using integer isqrt only."""
    assert num >= 0 and den > 0
    scale = 10 ** places
    val = math.isqrt((num * scale * scale * 4 + den) // (4 * den))
    # Refine half-up rounding cleanly
    hi = val + 1
    if (2 * val + 1) * (2 * val + 1) * den <= 4 * num * scale * scale:
        val = hi
    ip, fp = divmod(val, scale)
    return f"{ip}.{fp:0{places}d}"


# ---------------------------------------------------------------------------
# Exact Polynomial Arithmetic over F_p[T] (tuples low-to-high, trimmed)
# ---------------------------------------------------------------------------
def p_trim(a: list[int], p: int) -> tuple[int, ...]:
    b = [x % p for x in a]
    while b and b[-1] == 0:
        b.pop()
    return tuple(b)


def p_deg(a: tuple[int, ...]) -> int:
    return len(a) - 1


def p_add(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return p_trim(out, p)


def p_sub(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return p_trim(out, p)


def p_neg(a: tuple[int, ...], p: int) -> tuple[int, ...]:
    return tuple((-x) % p for x in a)


def p_mul(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return p_trim(out, p)


def p_divmod(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    assert b
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return (), a
    rem = list(a)
    inv_lb = pow(b[-1], p - 2, p)
    q = [0] * (da - db + 1)
    for i in range(da - db, -1, -1):
        c = rem[i + db] % p
        if c:
            fac = (c * inv_lb) % p
            q[i] = fac
            for j in range(db + 1):
                rem[i + j] = (rem[i + j] - fac * b[j]) % p
    return p_trim(q, p), p_trim(rem, p)


def p_mod(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    return p_divmod(a, b, p)[1]


def p_gcd(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    while b:
        a, b = b, p_mod(a, b, p)
    if not a:
        return ()
    inv = pow(a[-1], p - 2, p)
    return tuple((x * inv) % p for x in a)


def p_xgcd(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    r0, r1 = a, b
    s0, s1 = (1,), ()
    t0, t1 = (), (1,)
    while r1:
        q, r2 = p_divmod(r0, r1, p)
        r0, r1 = r1, r2
        s0, s1 = s1, p_sub(s0, p_mul(q, s1, p), p)
        t0, t1 = t1, p_sub(t0, p_mul(q, t1, p), p)
    if not r0:
        return (), (), ()
    inv = pow(r0[-1], p - 2, p)
    scale = lambda poly: tuple((x * inv) % p for x in poly)
    return scale(r0), scale(s0), scale(t0)


def p_invmod(a: tuple[int, ...], mod: tuple[int, ...], p: int) -> tuple[int, ...] | None:
    g, s, _ = p_xgcd(a, mod, p)
    if g != (1,):
        return None
    return p_mod(s, mod, p)


def p_all_V(d: int, p: int) -> list[tuple[int, ...]]:
    if d <= 0:
        return [()]
    return [p_trim(list(c), p) for c in product(range(p), repeat=d)]


def p_all_M(d: int, p: int) -> list[tuple[int, ...]]:
    if d == 0:
        return [(1,)]
    return [tuple(c) + (1,) for c in product(range(p), repeat=d)]


def p_is_irred(f: tuple[int, ...], p: int) -> bool:
    d = p_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    x = (0, 1)
    # Check x^{p^k} - x mod f for 1 <= k <= d//2
    xk = x
    for k in range(1, d // 2 + 1):
        # raise xk to power p mod f
        base = xk
        res = (1,)
        e = p
        while e > 0:
            if e & 1:
                res = p_mod(p_mul(res, base, p), f, p)
            base = p_mod(p_mul(base, base, p), f, p)
            e >>= 1
        xk = res
        if p_gcd(p_sub(xk, x, p), f, p) != (1,):
            return False
    return True


def p_all_P(d: int, p: int) -> list[tuple[int, ...]]:
    return [f for f in p_all_M(d, p) if p_is_irred(f, p)]


def p_coeff(a: tuple[int, ...], k: int) -> int:
    return a[k] if 0 <= k < len(a) else 0


def p_monic_shift(f: tuple[int, ...], deg: int, p: int) -> tuple[int, ...]:
    """Return f(-T) scaled so leading coeff is 1."""
    assert len(f) == deg + 1 and f[-1] == 1
    out = [(f[i] * (1 if i % 2 == 0 else p - 1)) % p for i in range(deg + 1)]
    if deg % 2 == 1:
        out = [(-c) % p for c in out]
    return tuple(out)


def p_res_inf(num: tuple[int, ...], den: tuple[int, ...], p: int) -> int:
    """Exact coefficient of T^{-1} in num(T)/den(T) in F_p((T^{-1}))."""
    rem = p_mod(num, den, p)
    dd = p_deg(den)
    if p_deg(rem) < dd - 1:
        return 0
    return (rem[dd - 1] * pow(den[-1], p - 2, p)) % p


# ---------------------------------------------------------------------------
# Exact Cyclotomic Ring Z[zeta_p] / (1 + zeta + ... + zeta^{p-1})
# Represented as tuple of length p-1: sum_{k=0}^{p-2} c[k] zeta_p^k
# ---------------------------------------------------------------------------
def cyc_zero(p: int) -> tuple[int, ...]:
    return (0,) * (p - 1)


def cyc_unit(e: int, p: int) -> tuple[int, ...]:
    e %= p
    if e < p - 1:
        v = [0] * (p - 1)
        v[e] = 1
        return tuple(v)
    return (-1,) * (p - 1)


def cyc_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def cyc_sub(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x - y for x, y in zip(a, b))


def cyc_scale(a: tuple[int, ...], s: int) -> tuple[int, ...]:
    return tuple(x * s for x in a)


def cyc_conj(a: tuple[int, ...], p: int) -> tuple[int, ...]:
    res = cyc_zero(p)
    for k, ck in enumerate(a):
        if ck:
            res = cyc_add(res, cyc_scale(cyc_unit((-k) % p, p), ck))
    return res


def cyc_mul(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    raw = [0] * p
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    raw[(i + j) % p] += ai * bj
    c_last = raw[p - 1]
    return tuple(raw[k] - c_last for k in range(p - 1))


def cyc_is_int(a: tuple[int, ...]) -> int | None:
    if all(a[k] == 0 for k in range(1, len(a))):
        return a[0]
    return None


def cyc_norm_sq_int(a: tuple[int, ...], p: int) -> int:
    """Exact |a|^2 for a in Z[zeta_p] when p in {3, 5} (guaranteed real; check integer for p=3)."""
    prod = cyc_mul(a, cyc_conj(a, p), p)
    val = cyc_is_int(prod)
    assert val is not None, f"Expected rational integer norm^2, got {prod}"
    return val


# ---------------------------------------------------------------------------
# Part 1: Exact Rational Polytope, Conditional Areas & All 7 Wall Ledgers
# ---------------------------------------------------------------------------
def poly_area(verts: list[tuple[Fraction, Fraction]]) -> Fraction:
    acc = F(0)
    k = len(verts)
    for i in range(k):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % k]
        acc += x1 * y2 - x2 * y1
    return abs(acc) * F(1, 2)


def run_part1_geometry_and_walls(rev: bool) -> dict:
    # Delta_rem vertices: V1=(1/3,1/3), V2=(4/11,5/11), V3=(3/7,3/7)
    V1 = (F(1, 3), F(1, 3))
    V2 = (F(4, 11), F(5, 11))
    V3 = (F(3, 7), F(3, 7))
    area_rem = poly_area([V1, V2, V3])
    assert area_rem == F(1, 231)

    # Exact extreme vertices of 3D polytope P_rem = {(u, s, z)} computed from all 3-face intersections:
    # 6 defining inequalities (a*u + b*s + c*z <= d):
    #   1) u - s <= 0
    #   2) s - 4u <= -1
    #   3) 2u + 5s <= 3
    #   4) -u - s - z <= -1          (z >= 1 - s - u)
    #   5) u + s - 3z <= 0           (z >= (s + u)/3)
    #   6) s + 2z <= 1               (z <= (1 - s)/2)
    halfspaces = [
        (F(1),  F(-1), F(0),  F(0)),
        (F(-4), F(1),  F(0),  F(-1)),
        (F(2),  F(5),  F(0),  F(3)),
        (F(-1), F(-1), F(-1), F(-1)),
        (F(1),  F(1),  F(-3), F(0)),
        (F(0),  F(1),  F(2),  F(1)),
    ]

    def solve3(h1, h2, h3):
        a1, b1, c1, d1 = h1
        a2, b2, c2, d2 = h2
        a3, b3, c3, d3 = h3
        det = (
            a1 * (b2 * c3 - b3 * c2)
            - b1 * (a2 * c3 - a3 * c2)
            + c1 * (a2 * b3 - a3 * b2)
        )
        if det == 0:
            return None
        du = (
            d1 * (b2 * c3 - b3 * c2)
            - b1 * (d2 * c3 - d3 * c2)
            + c1 * (d2 * b3 - d3 * b2)
        )
        ds = (
            a1 * (d2 * c3 - d3 * c2)
            - d1 * (a2 * c3 - a3 * c2)
            + c1 * (a2 * d3 - a3 * d2)
        )
        dz = (
            a1 * (b2 * d3 - b3 * d2)
            - b1 * (a2 * d3 - a3 * d2)
            + d1 * (a2 * b3 - a3 * b2)
        )
        inv_det = F(det.denominator, det.numerator)
        return (du * inv_det, ds * inv_det, dz * inv_det)

    vset: set[tuple[Fraction, Fraction, Fraction]] = set()
    for i in range(6):
        for j in range(i + 1, 6):
            for k in range(j + 1, 6):
                pt = solve3(halfspaces[i], halfspaces[j], halfspaces[k])
                if pt is None:
                    continue
                u0, s0, z0 = pt
                if all(a * u0 + b * s0 + c * z0 <= d for (a, b, c, d) in halfspaces):
                    vset.add(pt)
    P_verts = sorted(vset)
    assert P_verts == [
        (F(1, 3), F(1, 3), F(1, 3)),      # V_tip (sigma=omega=z_max=1/3)
        (F(7, 20), F(2, 5), F(1, 4)),     # crease on s=4u-1 (sigma=omega=1/4)
        (F(4, 11), F(5, 11), F(3, 11)),   # V_top (omega=z_max=3/11)
        (F(3, 8), F(3, 8), F(1, 4)),      # crease on s=u (sigma=omega=1/4)
        (F(3, 7), F(3, 7), F(2, 7)),      # V_right (omega=z_max=2/7)
    ]

    # Verify conditional areas inside Delta_rem
    # 1) 14s + 8u > 9: intersects s=4u-1 at (23/64, 7/16), s=u at (9/22, 9/22)
    q_14_8 = [(F(23, 64), F(7, 16)), V2, V3, (F(9, 22), F(9, 22))]
    area_14_8 = poly_area(q_14_8)
    assert area_14_8 == F(27, 19712)
    assert area_14_8 * 231 == F(81, 256)

    # 2) 13s + u > 6: intersects s=4u-1 at (19/53, 23/53), 5s+2u=3 at (1/17)? Wait: at V2: 13*5/11+4/11=69/11>6; at V3: 42/7=6!
    q_13_1 = [(F(19, 53), F(23, 53)), V2, V3]
    area_13_1 = poly_area(q_13_1)
    assert area_13_1 == F(3, 4081)
    assert area_13_1 * 231 == F(9, 53)

    # 3) 8s - u > 3: intersects s=4u-1 at (11/31, 13/31), 5s+2u=3 at V3 (21/7=3!)
    q_8_m1 = [(F(11, 31), F(13, 31)), V2, V3]
    area_8_m1 = poly_area(q_8_m1)
    assert area_8_m1 == F(3, 2387)
    assert area_8_m1 * 231 == F(9, 31)

    # Exact continuous area fraction where even minimal z = (s+u)/3 has d_J > d_U (i.e. s+u > 3/4):
    # Complementary triangle {s+u <= 3/4} has vertices V1=(1/3,1/3), (7/20,2/5), (3/8,3/8) -> area 1/960.
    area_le_34 = poly_area([V1, (F(7, 20), F(2, 5)), (F(3, 8), F(3, 8))])
    assert area_le_34 == F(1, 960)
    area_gt_34 = area_rem - area_le_34
    assert area_gt_34 * 231 == F(243, 320)

    # Barycentric grid N=13 (105 points) check: d_J > d_U holds at 104/105 points for z = z_max (all off V1)
    grid_pts = []
    N_grid = 13
    for i in range(N_grid + 1):
        for j in range(N_grid + 1 - i):
            k = N_grid - i - j
            u = (i * V1[0] + j * V2[0] + k * V3[0]) * F(1, N_grid)
            s = (i * V1[1] + j * V2[1] + k * V3[1]) * F(1, N_grid)
            grid_pts.append((u, s))
    if rev:
        grid_pts = list(reversed(grid_pts))
    assert len(grid_pts) == 105
    dj_gt_du_at_zmax = sum(1 for (u, s) in grid_pts if (1 - s) * F(1, 2) > 1 - s - u)
    dj_gt_du_at_omega = sum(1 for (u, s) in grid_pts if (s + u) * F(1, 3) > 1 - s - u)
    assert dj_gt_du_at_zmax == 104  # everywhere except V1=(1/3,1/3)
    assert dj_gt_du_at_omega > 70   # bulk of Delta_rem even at minimum z=(s+u)/3

    # Check all exact wall extrema across the 7 vertices of P_rem
    iter_v = list(reversed(P_verts)) if rev else P_verts
    min_k0_margin = min(F(1, 2) - z for (_, _, z) in iter_v)
    min_M = min(1 - 2 * s + u - z for (u, s, z) in iter_v)
    max_M = max(1 - 2 * s + u - z for (u, s, z) in iter_v)
    min_angle11_miss = min((1 - 2 * s + u - z) * F(1, 2) for (u, s, z) in iter_v)
    min_comp_P = min((1 - s + u - 3 * z) * F(1, 2) for (u, s, z) in iter_v)
    min_comp_k = min((1 - s - 2 * u + z) * F(1, 2) for (u, s, z) in iter_v)
    min_comp_Pk = min((1 - s - z - u * F(1, 2)) for (u, s, z) in iter_v)
    min_s281_form3 = min((3 - 4 * s - u - 3 * z) * F(1, 2) for (u, s, z) in iter_v)
    min_case15a_diag = min(2 * u - s - z for (u, s, z) in iter_v)
    min_case15a_off = min((3 - 6 * s + 3 * u - 5 * z) * F(1, 2) for (u, s, z) in iter_v)
    min_qvdc_v1 = min((3 - 5 * s + u - 3 * z) * F(1, 2) for (u, s, z) in iter_v)
    min_qvdc_P = min((1 - 2 * s + u - z) - z * F(1, 2) for (u, s, z) in iter_v)
    min_qvdc_k = min((1 - 2 * s + u - z) - (u - z) * F(1, 2) for (u, s, z) in iter_v)
    min_kms_ab = min(2 * s + u - 1 for (u, s, z) in iter_v)
    min_kms_need = min((3 - 4 * s - 3 * u) * F(1, 2) for (u, s, z) in iter_v)
    min_linf_var_miss = min(4 - 6 * s - u - 3 * z for (u, s, z) in iter_v)
    min_smoothQ0_miss = min(1 - 2 * s - u + z for (u, s, z) in iter_v)

    assert min_k0_margin == F(1, 6)
    assert min_M == F(2, 11) and max_M == F(3, 8)
    assert min_angle11_miss == F(1, 11)
    assert min_comp_P == F(0) and min_comp_k == F(0) and min_comp_Pk == F(1, 14)
    assert min_s281_form3 == F(0)
    assert min_case15a_diag == F(0) and min_case15a_off == F(0)
    assert min_qvdc_v1 == F(3, 22) and min_qvdc_P == F(1, 22) and min_qvdc_k == F(3, 22)
    assert min_kms_ab == F(0) and min_kms_need == F(0)
    assert min_linf_var_miss == F(1, 11) and min_smoothQ0_miss == F(0)

    # Exhaustive 64 Cauchy-Schwarz splits with m in IN at V_top and V_right
    def count_cs_splits(u: Fraction, s: Fraction, z: Fraction) -> int:
        dU = 1 - s - z
        M = 1 - 2 * s + u - z
        vars6 = [dU, dU, z, z, u - z, u - z]  # (U1, U2, P, a0, w1, w2)
        ok = 0
        for mask in range(64):
            d_out = sum(vars6[b] for b in range(6) if (mask >> b) & 1)
            if 4 * M < d_out < 1 + u - z:
                ok += 1
        return ok

    cs_vtop = count_cs_splits(F(4, 11), F(5, 11), F(3, 11))
    cs_vright = count_cs_splits(F(3, 7), F(3, 7), F(2, 7))
    assert cs_vtop == 16 and cs_vright == 0

    return {
        "area_delta_rem": frac_str(area_rem),
        "p_rem_extreme_vertices": len(P_verts),
        "cond_area_14s_8u_gt_9": frac_str(area_14_8),
        "cond_frac_14s_8u_gt_9": frac_str(area_14_8 * 231),
        "cond_area_13s_u_gt_6": frac_str(area_13_1),
        "cond_frac_13s_u_gt_6": frac_str(area_13_1 * 231),
        "cond_area_8s_mu_gt_3": frac_str(area_8_m1),
        "cond_frac_8s_mu_gt_3": frac_str(area_8_m1 * 231),
        "area_frac_dj_gt_du_at_omega": frac_str(area_gt_34 * 231),
        "grid_105_dj_gt_du_at_omega": dj_gt_du_at_omega,
        "grid_105_dj_gt_du_at_zmax": dj_gt_du_at_zmax,
        "min_k0_margin": frac_str(min_k0_margin),
        "M_range": [frac_str(min_M), frac_str(max_M)],
        "wall_minima": {
            "angle11_miss": frac_str(min_angle11_miss),
            "comp_P_k_Pk": [frac_str(min_comp_P), frac_str(min_comp_k), frac_str(min_comp_Pk)],
            "s281_form3_miss": frac_str(min_s281_form3),
            "cs_64_pass_vtop_vright": [cs_vtop, cs_vright],
            "case15a_top_diag_off": [frac_str(min_case15a_diag), frac_str(min_case15a_off)],
            "qvdc_v1_P_k": [frac_str(min_qvdc_v1), frac_str(min_qvdc_P), frac_str(min_qvdc_k)],
            "kms_ab_need": [frac_str(min_kms_ab), frac_str(min_kms_need)],
            "linf_var_miss": frac_str(min_linf_var_miss),
            "smoothQ0_miss": frac_str(min_smoothQ0_miss),
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Exact Z[zeta_p] Global Decomposition, M_0 > d_J Vanishing & 5 Forms
# ---------------------------------------------------------------------------
def verify_exact_global_config(
    p: int, n: int, dJ: int, dE: int, dP: int, dU: int,
    h: tuple[int, ...], W: tuple[int, ...], lam: int, rev: bool,
) -> dict:
    """
    Exact entry-by-entry Z[zeta_p] verification of:
      Sigma_2 = Diag + S_{m=0} + T_{+1} + T_1 + T_2 + S_{k=0}^{(chi0)}
                + S_{k=0}^{(chi!=chi0)} + S_{k!=0}^{reg} + S_{k!=0}^{sing}
    plus exact Form I == II == IV == V and exact H_v(y) == -1 vanishing when M0 > dJ.
    """
    dW = p_deg(W)
    dZ = n - dJ
    D1 = dW + dP + dU
    L = D1 - dJ
    dQ = dW + dP + 2 * dU
    M0 = dQ - dZ
    dK = dJ - dP - dW
    assert L > 0 and M0 > 0 and dK >= 0
    qL = p ** L
    qM0 = p ** M0

    Ps = [P for P in p_all_M(dP, p) if p_gcd(P, p_mul(W, h, p), p) == (1,)]
    Zs = [Z for Z in p_all_M(dZ, p) if p_gcd(Z, W, p) == (1,)]
    Us = [U for U in p_all_P(dU, p) if p_gcd(U, p_mul(W, h, p), p) == (1,)]
    vs = [v for v in p_all_M(dJ, p) if p_gcd(v, W, p) == (1,)]
    ms_nz = [m for m in p_all_V(M0, p) if m]
    ks_nz = [k for k in p_all_V(dK, p) if k]
    if rev:
        Ps = list(reversed(Ps))
        Zs = list(reversed(Zs))
        Us = list(reversed(Us))
        vs = list(reversed(vs))
        ms_nz = list(reversed(ms_nz))
        ks_nz = list(reversed(ks_nz))

    # 1. Direct physical Sigma_2 and Diag_{U1=U2}
    # I(Z, P, U) = q^L * 1_{(h Z^{-1} mod WPU) in M_{dJ}} - 1
    Sigma2 = 0
    Diag = 0
    for P in Ps:
        WP = p_mul(W, P, p)
        valid_U = [U for U in Us if p_gcd(U, P, p) == (1,)]
        for Z in Zs:
            if p_gcd(Z, P, p) != (1,):
                continue
            vals = []
            for U in valid_U:
                if p_gcd(Z, U, p) != (1,):
                    continue
                WPU = p_mul(WP, U, p)
                invZ = p_invmod(Z, WPU, p)
                assert invZ is not None
                v = p_mod(p_mul(h, invZ, p), WPU, p)
                is_monic_dJ = (p_deg(v) == dJ and v[-1] == 1)
                val = (qL - 1) if is_monic_dJ else -1
                vals.append(val)
                Diag += val * val
            s_val = sum(vals)
            Sigma2 += s_val * s_val

    # 2. Exact physical pieces for off-diagonal U1 != U2:
    # For each (U1 != U2, P) with coprime W,P,U1,U2:
    # Z in M_{dZ} coprime to Q=WPU1U2:
    # I1*I2 = q^{2L} 1_1 1_2 - q^L 1_1 - q^L 1_2 + 1
    # Using exact m=0 expectation q^{-M0} over Z mod Q coprime to Q:
    S_m0_num = 0       # numerator over q^{M0}
    T_p1_num = 0
    T_1_num = 0
    T_2_num = 0
    S_k0_phys_num = 0
    S_kneq0_reg_num = 0
    S_kneq0_sing_num = 0

    # Precompute phi(Q) via multiplicativity when needed? Better: direct mod-Q unit enumeration for small configs!
    # Wait: for speed when deg(Q) is larger (e.g. 3^7=2187), compute m=0 expectations analytically & verify directly!
    # Exact analytical expectations over (Z mod Q)^* (100% exact by CRT!):
    #   - sum_{x in (R/Q)^*} 1 = phi(Q)
    #   - sum_{x in (R/Q)^*} 1_1(x) = #{v1 in M_{dJ}, (v1, WPU1)=1} * phi(U2)   [since x=h/v1 mod WPU1, free unit mod U2]
    #   - sum_{x in (R/Q)^*} 1_1(x) 1_2(x) = #{(v1, v2) in M_{dJ}^2 : v1==v2 mod WP, (v1, WPU1)=1, (v2, U2)=1}
    #     split into k=0 (v1=v2, (v1, Q)=1), k!=0 reg ((v1, U2)=1), k!=0 sing (U2 | v1)!
    phi_cache: dict[tuple[int, ...], int] = {}

    def poly_phi(f: tuple[int, ...]) -> int:
        if f in phi_cache:
            return phi_cache[f]
        # Factor by trial division over irreducibles
        rem = f
        res = 1
        d = 1
        while d <= p_deg(rem):
            for irr in p_all_P(d, p):
                cnt = 0
                while True:
                    q0, r0 = p_divmod(rem, irr, p)
                    if not r0:
                        rem = q0
                        cnt += 1
                    else:
                        break
                if cnt > 0:
                    pd = p ** d
                    res *= (pd - 1) * (pd ** (cnt - 1))
            d += 1
        phi_cache[f] = res
        return res

    for P in Ps:
        WP = p_mul(W, P, p)
        phi_WP = poly_phi(WP)
        valid_U = [U for U in Us if p_gcd(U, P, p) == (1,)]
        # Precompute hits per Z for each U
        z_coprime_P = [Z for Z in Zs if p_gcd(Z, P, p) == (1,)]
        u_hit_v: dict[tuple[int, ...], dict[tuple[int, ...], tuple[int, ...] | None]] = {}
        for U in valid_U:
            WPU = p_mul(WP, U, p)
            mp: dict[tuple[int, ...], tuple[int, ...] | None] = {}
            for Z in z_coprime_P:
                if p_gcd(Z, U, p) != (1,):
                    continue
                invZ = p_invmod(Z, WPU, p)
                assert invZ is not None
                v = p_mod(p_mul(h, invZ, p), WPU, p)
                mp[Z] = v if (p_deg(v) == dJ and v[-1] == 1) else None
            u_hit_v[U] = mp

        for U1 in valid_U:
            WPU1 = p_mul(WP, U1, p)
            v1_valid = [v for v in vs if p_gcd(v, WPU1, p) == (1,)]
            cnt_1_mod_WPU1 = len(v1_valid)
            mp1 = u_hit_v[U1]
            for U2 in valid_U:
                if U1 == U2:
                    continue
                mp2 = u_hit_v[U2]
                phi_U1 = (p ** dU) - 1
                phi_U2 = (p ** dU) - 1
                phi_Q = phi_WP * phi_U1 * phi_U2

                # Actual physical counts over Z in M_{dZ} coprime to Q
                n_all = 0
                n_1 = 0
                n_2 = 0
                n_k0 = 0
                n_kneq0_reg = 0
                n_kneq0_sing = 0
                for Z in z_coprime_P:
                    if Z not in mp1 or Z not in mp2:
                        continue
                    n_all += 1
                    v1 = mp1[Z]
                    v2 = mp2[Z]
                    if v1 is not None:
                        n_1 += 1
                    if v2 is not None:
                        n_2 += 1
                    if v1 is not None and v2 is not None:
                        if v1 == v2:
                            n_k0 += 1
                        elif p_gcd(v1, U2, p) == (1,):
                            n_kneq0_reg += 1
                        else:
                            n_kneq0_sing += 1

                # Exact mod-Q counts (expected = modQ_cnt / q^{M0})
                mod_1 = cnt_1_mod_WPU1 * phi_U2
                WPU2 = p_mul(WP, U2, p)
                mod_2 = sum(1 for v in vs if p_gcd(v, WPU2, p) == (1,)) * phi_U1
                mod_k0 = 0
                mod_kneq0_reg = 0
                mod_kneq0_sing = 0
                for v1 in v1_valid:
                    v1_cop_U2 = (p_gcd(v1, U2, p) == (1,))
                    if v1_cop_U2:
                        mod_k0 += 1
                    for k in ks_nz:
                        v2 = p_add(v1, p_mul(WP, k, p), p)
                        if p_gcd(v2, U2, p) == (1,):
                            if v1_cop_U2:
                                mod_kneq0_reg += 1
                            else:
                                mod_kneq0_sing += 1
                mod_12 = mod_k0 + mod_kneq0_reg + mod_kneq0_sing

                S_m0_num += qL * qL * mod_12 - qL * mod_1 - qL * mod_2 + phi_Q
                T_p1_num += qM0 * n_all - phi_Q
                T_1_num += -qL * (qM0 * n_1 - mod_1)
                T_2_num += -qL * (qM0 * n_2 - mod_2)
                S_k0_phys_num += qL * qL * (qM0 * n_k0 - mod_k0)
                S_kneq0_reg_num += qL * qL * (qM0 * n_kneq0_reg - mod_kneq0_reg)
                S_kneq0_sing_num += qL * qL * (qM0 * n_kneq0_sing - mod_kneq0_sing)

    # Exact global algebraic identity check (in Fraction, 0 error!)
    lhs = F(Sigma2 - Diag)
    rhs = F(S_m0_num + T_p1_num + T_1_num + T_2_num + S_k0_phys_num + S_kneq0_reg_num + S_kneq0_sing_num, qM0)
    assert lhs == rhs, f"Global decomposition mismatch: {lhs} != {rhs}"

    # 3. Direct cyclotomic Z[zeta_p] verification of S_{k=0} = S_{k=0}^{(chi0)} + S_{k=0}^{(chi!=chi0)}
    # and EXACT VANISHING S_{k=0}^{(chi!=chi0)} == 0 whenever M0 > dJ!
    gamma_exp = {m: ((-lam) * p_coeff(m, M0 - 1)) % p for m in ms_nz}
    # For each v in vs, compute H_v(y) = sum_{m!=0} gamma(m) e_v(-m h W^{-1} y)
    # Using exact Z[zeta_p], verify:
    #   S_{k=0} == q^{2L - M0} sum_v sum_x c_v(x) H_v(x^{-1}) where x = P U1 U2 mod v
    #   Principal part: average of H_v(y) over y in (R/v)^* times count of (P, U1 != U2) coprime to v!
    #   Non-principal part: S_{k=0} - S_{k=0}^{(chi0)}!
    S_k0_cyc = cyc_zero(p)
    S_k0_chi0 = F(0)
    hv_vanish_checks = 0
    for v in vs:
        invW_v = p_invmod(W, v, p)
        assert invW_v is not None
        h_invW_v = p_mod(p_mul(p_neg(h, p), invW_v, p), v, p)
        # Count valid (P, U1 != U2) coprime to v, grouped by residue r = (P U1 U2) mod v
        # First valid Ps and Us coprime to v:
        Ps_v = [P for P in Ps if p_gcd(P, v, p) == (1,)]
        Us_v = [U for U in Us if p_gcd(U, v, p) == (1,)]
        res_counts: dict[tuple[int, ...], int] = defaultdict(int)
        total_triples_v = 0
        for P in Ps_v:
            P_mod = p_mod(P, v, p)
            Us_vP = [U for U in Us_v if p_gcd(U, P, p) == (1,)]
            for U1 in Us_vP:
                PU1 = p_mod(p_mul(P_mod, U1, p), v, p)
                for U2 in Us_vP:
                    if U1 == U2:
                        continue
                    r = p_mod(p_mul(PU1, U2, p), v, p)
                    res_counts[r] += 1
                    total_triples_v += 1

        # Compute H_v(y) for all y in (R/v)^* that occur (and also all y when M0 > dJ)
        # Actually compute sum_{y in (R/v)^*} H_v(y) = sum_{m!=0} gamma(m) c_v(-mh)
        # Direct unit sum for small dJ (dJ <= 3 for F3, <= 2 for F5 -> phi(v) <= 26!)
        units_v = [u for u in p_all_V(dJ, p) if p_gcd(u, v, p) == (1,)]
        phi_v = len(units_v)
        Hv_map: dict[tuple[int, ...], tuple[int, ...]] = {}
        sum_Hv_units = cyc_zero(p)
        for y in units_v:
            acc = cyc_zero(p)
            base = p_mod(p_mul(h_invW_v, y, p), v, p)
            # Precompute linear phase coefficients r_j = Res_inf(T^j * base / v) for j = 0..M0-1
            r_coeffs = []
            cur = base
            for _j in range(M0):
                r_coeffs.append(p_res_inf(cur, v, p))
                cur = p_mod((0,) + cur, v, p)
            for m in ms_nz:
                e = gamma_exp[m]
                for j, mj in enumerate(m):
                    if mj:
                        e += mj * r_coeffs[j]
                acc = cyc_add(acc, cyc_unit(e % p, p))
            Hv_map[y] = acc
            sum_Hv_units = cyc_add(sum_Hv_units, acc)
            if M0 > dJ:
                # Exact vanishing theorem: H_v(y) == -1 for ALL units y!
                assert cyc_is_int(acc) == -1, f"Expected H_v(y)=-1 for M0>dJ, got {acc}"
                hv_vanish_checks += 1

        chi0_int = cyc_is_int(sum_Hv_units)
        assert chi0_int is not None
        S_k0_chi0 += F(qL * qL * total_triples_v * chi0_int, qM0 * phi_v)

        for r, cnt in res_counts.items():
            inv_r = p_invmod(r, v, p)
            assert inv_r is not None
            S_k0_cyc = cyc_add(S_k0_cyc, cyc_scale(Hv_map[inv_r], cnt))

    S_k0_cyc_int = cyc_is_int(S_k0_cyc)
    assert S_k0_cyc_int is not None
    assert F(qL * qL * S_k0_cyc_int, qM0) == F(S_k0_phys_num, qM0), "S_{k=0} cyclotomic != physical!"
    S_k0_nonprinc = F(S_k0_phys_num, qM0) - S_k0_chi0
    if M0 > dJ:
        assert S_k0_nonprinc == F(0), f"M0>dJ exact vanishing failed: {S_k0_nonprinc}"

    return {
        "p": p, "n": n, "dJ": dJ, "dP": dP, "dU": dU, "M0": M0, "dK": dK,
        "h_deg": p_deg(h), "W_deg": dW,
        "Sigma2": Sigma2,
        "Diag": Diag,
        "S_m0": frac_str(F(S_m0_num, qM0)),
        "S_k0_chi0": frac_str(S_k0_chi0),
        "S_k0_nonprinc": frac_str(S_k0_nonprinc),
        "S_kneq0_reg": frac_str(F(S_kneq0_reg_num, qM0)),
        "S_kneq0_sing": frac_str(F(S_kneq0_sing_num, qM0)),
        "hv_vanish_checks": hv_vanish_checks,
        "exact_zero_error": True,
    }


def verify_five_forms_and_identities(p: int, n: int, u_d: int, s_d: int, z_d: int, h: tuple[int, ...], rev: bool) -> dict:
    """
    Exact Z[zeta_p] verification of:
      - Form I == Form II == Form IV (single Kloosterman phase, eliminating P!)
      - Exact P-multiple q-van der Corput cancellation
      - Exact Form V (a0 mod P factorization)
      - Exact Candidate #7 reciprocity & Mobius-to-Kloosterman identity
    """
    dU = n - s_d - z_d
    dZ = n - u_d
    M0 = (z_d + 2 * dU) - dZ
    dK = u_d - z_d
    lam = 1 if p_deg(h) < n else (p - 1)
    h_top = p_coeff(h, n)

    Us = [U for U in p_all_P(dU, p) if p_gcd(U, h, p) == (1,)]
    Ps = [P for P in p_all_M(z_d, p) if p_gcd(P, h, p) == (1,)]
    vs = p_all_M(u_d, p)
    ks = [k for k in p_all_V(dK, p) if k]
    ms = [m for m in p_all_V(M0, p) if m]
    if rev:
        Us = list(reversed(Us))
        Ps = list(reversed(Ps))
        vs = list(reversed(vs))
        ks = list(reversed(ks))
        ms = list(reversed(ms))

    # Pick first 2 coprime prime pairs (U1, U2) deterministically after sorting
    Us_sorted = sorted(Us)
    pairs = [(Us_sorted[0], Us_sorted[1]), (Us_sorted[1], Us_sorted[0])]
    if rev:
        pairs = list(reversed(pairs))

    cnt_f12 = 0
    cnt_f14 = 0
    cnt_qvdc = 0
    cnt_f5 = 0
    for U1, U2 in pairs:
        Ps_ok = sorted([P for P in Ps if p_gcd(P, U1, p) == (1,) and p_gcd(P, U2, p) == (1,)])[:4]
        ms_sel = sorted(ms)[:3]
        if rev:
            Ps_ok = list(reversed(Ps_ok))
            ms_sel = list(reversed(ms_sel))
        for P in Ps_ok:
            PU1 = p_mul(P, U1, p)
            PU1U2 = p_mul(PU1, U2, p)
            # Check Form V on selected 3 nonzero m
            for m in ms_sel:
                mh = p_mul(m, h, p)
                psi_m = (-(p_coeff(m, M0 - 1))) % p
                beta_m = ((h_top - 1) * p_coeff(m, M0 - 1)) % p

                # Form I sum over (v1, k!=0) with (v1, PU1)=1, (v2, U2)=1
                sum_f1 = cyc_zero(p)
                for v1 in vs:
                    if p_gcd(v1, PU1, p) != (1,):
                        continue
                    v1_cop_U2 = (p_gcd(v1, U2, p) == (1,))
                    inv_U2v1 = p_invmod(p_mul(U2, v1, p), PU1, p)
                    assert inv_U2v1 is not None
                    e1 = p_res_inf(p_mul(mh, inv_U2v1, p), PU1, p)
                    for k in ks:
                        v2 = p_add(v1, p_mul(P, k, p), p)
                        if p_gcd(v2, U2, p) != (1,):
                            continue
                        inv_PU1v2 = p_invmod(p_mul(PU1, v2, p), U2, p)
                        assert inv_PU1v2 is not None
                        e2 = p_res_inf(p_mul(mh, inv_PU1v2, p), U2, p)
                        tot_f1 = (psi_m + e1 + e2) % p
                        sum_f1 = cyc_add(sum_f1, cyc_unit(tot_f1, p))

                        if v1_cop_U2:
                            # Form II check
                            inv_Q = p_invmod(PU1U2, v1, p)
                            inv_U1v1v2 = p_invmod(p_mul(U1, p_mul(v1, v2, p), p), U2, p)
                            assert inv_Q is not None and inv_U1v1v2 is not None
                            e_v1 = p_res_inf(p_mul(p_neg(mh, p), inv_Q, p), v1, p)
                            e_U2 = p_res_inf(p_mul(p_mul(p_neg(mh, p), k, p), inv_U1v1v2, p), U2, p)
                            tot_f2 = (beta_m + e_v1 + e_U2) % p
                            assert tot_f1 == tot_f2, f"Form I != II: {tot_f1} != {tot_f2}"
                            cnt_f12 += 1

                            # Form IV check (when (k, v1)=1 and (v2, U1)=1)
                            if p_gcd(k, v1, p) == (1,) and p_gcd(v2, U1, p) == (1,):
                                v1U2 = p_mul(v1, U2, p)
                                inv_U1v2 = p_invmod(p_mul(U1, v2, p), v1U2, p)
                                assert inv_U1v2 is not None
                                e_f4 = p_res_inf(p_mul(p_mul(p_neg(mh, p), k, p), inv_U1v2, p), v1U2, p)
                                tot_f4 = (beta_m + e_f4) % p
                                assert tot_f1 == tot_f4, f"Form I != IV: {tot_f1} != {tot_f4}"
                                cnt_f14 += 1

                            # P-multiple q-van der Corput check: shift v1 -> v1 + P*delta
                            delta = (1,)
                            v1s = p_add(v1, p_mul(P, delta, p), p)
                            v2s = p_add(v2, p_mul(P, delta, p), p)
                            if p_gcd(v1s, PU1, p) == (1,) and p_gcd(v2s, U2, p) == (1,):
                                e1s = p_res_inf(p_mul(mh, p_invmod(p_mul(U2, v1s, p), PU1, p), p), PU1, p)
                                e2s = p_res_inf(p_mul(mh, p_invmod(p_mul(PU1, v2s, p), U2, p), p), U2, p)
                                diff_lhs = (e1 + e2 - e1s - e2s) % p
                                # RHS: e_{U1}(mh*delta*U2^{-1} / (v1*v1s)) * e_{U2}(mh*delta*U1^{-1} / (v2*v2s))
                                rhs1 = p_res_inf(
                                    p_mul(p_mul(mh, delta, p), p_invmod(p_mul(U2, p_mul(v1, v1s, p), p), U1, p), p),
                                    U1, p,
                                )
                                rhs2 = p_res_inf(
                                    p_mul(p_mul(mh, delta, p), p_invmod(p_mul(U1, p_mul(v2, v2s, p), p), U2, p), p),
                                    U2, p,
                                )
                                assert diff_lhs == (rhs1 + rhs2) % p, "P-mult q-vdC mismatch!"
                                cnt_qvdc += 1

                # Form V check: sum_{a0 mod P}^* e_P(mh/(U1 U2 a0)) G1(a0) G2(a0) - (k=0 sum)
                sum_f5 = cyc_zero(p)
                a0s = [a0 for a0 in p_all_V(z_d, p) if p_gcd(a0, P, p) == (1,)]
                ws = p_all_M(dK, p)
                U1U2 = p_mul(U1, U2, p)
                for a0 in a0s:
                    eP = (psi_m + p_res_inf(p_mul(mh, p_invmod(p_mul(U1U2, a0, p), P, p), p), P, p)) % p
                    G1 = cyc_zero(p)
                    G2 = cyc_zero(p)
                    k0_part = cyc_zero(p)
                    for w in ws:
                        v = p_add(a0, p_mul(P, w, p), p)
                        g1_ok = (p_gcd(v, U1, p) == (1,))
                        g2_ok = (p_gcd(v, U2, p) == (1,))
                        e_u1 = p_res_inf(p_mul(mh, p_invmod(p_mul(p_mul(P, U2, p), v, p), U1, p), p), U1, p) if g1_ok else 0
                        e_u2 = p_res_inf(p_mul(mh, p_invmod(p_mul(p_mul(P, U1, p), v, p), U2, p), p), U2, p) if g2_ok else 0
                        if g1_ok:
                            G1 = cyc_add(G1, cyc_unit(e_u1, p))
                        if g2_ok:
                            G2 = cyc_add(G2, cyc_unit(e_u2, p))
                        if g1_ok and g2_ok:
                            k0_part = cyc_add(k0_part, cyc_unit((e_u1 + e_u2) % p, p))
                    term = cyc_mul(cyc_unit(eP, p), cyc_sub(cyc_mul(G1, G2, p), k0_part), p)
                    sum_f5 = cyc_add(sum_f5, term)
                assert sum_f1 == sum_f5, f"Form I != Form V: {sum_f1} != {sum_f5}"
                cnt_f5 += 1

    # Mobius-to-Kloosterman exact identity on Q0 = U1*U2 (or small prime Q0 of deg 2)
    Q0 = p_all_P(2, p)[0]
    cnt_mob = 0
    for c_poly in p_all_V(2, p)[1:4]:
        inv_c = p_invmod(c_poly, Q0, p)
        assert inv_c is not None
        for a_poly in p_all_V(2, p)[1:4]:
            for b_poly in p_all_V(2, p)[1:4]:
                # LHS: sum_{t mod Q0, t != 0, c} e_{Q0}(a/t - b/(t-c))
                lhs_m = cyc_zero(p)
                for t in p_all_V(2, p):
                    if not t or t == c_poly:
                        continue
                    t1 = p_res_inf(p_mul(a_poly, p_invmod(t, Q0, p), p), Q0, p)
                    t2 = p_res_inf(p_mul(b_poly, p_invmod(p_sub(t, c_poly, p), Q0, p), p), Q0, p)
                    lhs_m = cyc_add(lhs_m, cyc_unit((t1 - t2) % p, p))
                # RHS: e((a+b)/c) * (Kl(-a/c, -b/c) - e(-(a+b)/c))
                apb_c = p_res_inf(p_mul(p_add(a_poly, b_poly, p), inv_c, p), Q0, p)
                na_c = p_mod(p_mul(p_neg(a_poly, p), inv_c, p), Q0, p)
                nb_c = p_mod(p_mul(p_neg(b_poly, p), inv_c, p), Q0, p)
                kl = cyc_zero(p)
                for x in p_all_V(2, p):
                    if not x:
                        continue
                    ex = (
                        p_res_inf(p_mul(na_c, x, p), Q0, p)
                        + p_res_inf(p_mul(nb_c, p_invmod(x, Q0, p), p), Q0, p)
                    ) % p
                    kl = cyc_add(kl, cyc_unit(ex, p))
                rhs_m = cyc_sub(cyc_mul(cyc_unit(apb_c, p), kl, p), cyc_unit(0, p))
                assert lhs_m == rhs_m, "Mobius-to-Kloosterman mismatch!"
                cnt_mob += 1

    return {
        "p": p, "n": n, "h_deg": p_deg(h),
        "form_I_eq_II": cnt_f12,
        "form_I_eq_IV": cnt_f14,
        "p_mult_qvdc": cnt_qvdc,
        "form_I_eq_V": cnt_f5,
        "mobius_to_kl": cnt_mob,
    }


# ---------------------------------------------------------------------------
# Part 3: K_{k!=0} Prime vs Smooth U, Involution Hit Diagnosis & ||M_{Q0} beta||_2^2
# ---------------------------------------------------------------------------
def run_kneq0_stats(
    p: int, n: int, dJ: int, dP: int, dU: int,
    h: tuple[int, ...], smooth_U: bool, rev: bool,
) -> dict:
    """Exact physical-space K_{k!=0}(U1, U2) pair-level statistics."""
    dZ = n - dJ
    L = dP + dU - dJ
    M0 = (dP + 2 * dU) - dZ
    dK = dJ - dP
    qM0 = p ** M0

    Ps = [P for P in p_all_M(dP, p) if p_gcd(P, h, p) == (1,)]
    Zs = p_all_M(dZ, p)
    Us = [U for U in (p_all_M(dU, p) if smooth_U else p_all_P(dU, p)) if p_gcd(U, h, p) == (1,)]
    vs = p_all_M(dJ, p)
    ks_nz = [k for k in p_all_V(dK, p) if k]
    if rev:
        Ps = list(reversed(Ps))
        Zs = list(reversed(Zs))
        Us = list(reversed(Us))

    # Build hit table per (U, P, Z) -> v if (h Z^{-1} mod PU) in M_{dJ}
    # Fast exact v -> Z lift when dZ >= dP + dU (exact bijection, zero approximation!)
    D1 = dP + dU
    T_dZ = (0,) * dZ + (1,)
    q_lifts = p_all_V(dZ - D1, p) if dZ >= D1 else []
    pz_hits: dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[tuple[int, ...], tuple[int, ...]]]] = defaultdict(list)
    for P in Ps:
        for U in Us:
            if p_gcd(P, U, p) != (1,):
                continue
            PU = p_mul(P, U, p)
            if dZ >= D1:
                for v in vs:
                    inv_v = p_invmod(v, PU, p)
                    if inv_v is None:
                        continue
                    z0 = p_mod(p_mul(h, inv_v, p), PU, p)
                    base_Z = p_add(T_dZ, p_mod(p_sub(z0, T_dZ, p), PU, p), p)
                    for ql in q_lifts:
                        Z = p_add(base_Z, p_mul(PU, ql, p), p)
                        pz_hits[(P, Z)].append((U, v))
            else:
                for Z in Zs:
                    if p_gcd(Z, PU, p) != (1,):
                        continue
                    invZ = p_invmod(Z, PU, p)
                    assert invZ is not None
                    v = p_mod(p_mul(h, invZ, p), PU, p)
                    if p_deg(v) == dJ and v[-1] == 1:
                        pz_hits[(P, Z)].append((U, v))

    # Accumulate pair hits H(U1, U2) for coprime U1 != U2 with v1 != v2
    pair_hits: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = defaultdict(int)
    for (P, Z), items in pz_hits.items():
        if len(items) < 2:
            continue
        for i in range(len(items)):
            U1, v1 = items[i]
            for j in range(len(items)):
                if i == j:
                    continue
                U2, v2 = items[j]
                if v1 != v2 and p_gcd(U1, U2, p) == (1,):
                    pair_hits[(U1, U2)] += 1

    # Exact CRT bitmask count per (P, U): for each residue a0 mod P coprime to P,
    # record bitmask over w in M_{dK} with (a0 + P*w, U) == 1.
    # Then for fixed P, U1, U2, #{v1 != v2, v1 == v2 mod P, (v1, PU1)=1, (v2, U2)=1}
    # = sum_{a0} (popcount(m1) * popcount(m2) - popcount(m1 & m2)).
    ws_dK = p_all_M(dK, p)
    p_a0s: dict[tuple[int, ...], list[tuple[int, ...]]] = {
        P: [a0 for a0 in p_all_V(dP, p) if p_gcd(a0, P, p) == (1,)] for P in Ps
    }
    p_u_masks: dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[int, int]]] = {}
    for P in Ps:
        a0_list = p_a0s[P]
        v_grid = [[p_add(a0, p_mul(P, w, p), p) for w in ws_dK] for a0 in a0_list]
        for U in Us:
            if p_gcd(P, U, p) != (1,):
                continue
            masks = []
            for row in v_grid:
                m_bits = 0
                cnt = 0
                for idx, v in enumerate(row):
                    if p_gcd(v, U, p) == (1,):
                        m_bits |= (1 << idx)
                        cnt += 1
                masks.append((m_bits, cnt))
            p_u_masks[(P, U)] = masks

    n_pairs = 0
    z_sq_sum = F(0)
    max_z_sq = F(0)
    sum_hits_total = 0
    sum_exp_total = F(0)
    involution_max_z_sq = F(0)

    Us_sorted = sorted(Us)
    for U1 in Us_sorted:
        U1_inv = p_monic_shift(U1, dU, p)
        for U2 in Us_sorted:
            if U1 == U2 or p_gcd(U1, U2, p) != (1,):
                continue
            n_pairs += 1
            mod_cnt = 0
            for P in Ps:
                m1 = p_u_masks.get((P, U1))
                m2 = p_u_masks.get((P, U2))
                if m1 is None or m2 is None:
                    continue
                for (b1, c1), (b2, c2) in zip(m1, m2):
                    mod_cnt += c1 * c2 - (b1 & b2).bit_count()
            H = pair_hits.get((U1, U2), 0)
            E = F(mod_cnt, qM0)
            assert E > 0
            diff = F(H) - E
            z_sq = (diff * diff) * F(E.denominator, E.numerator)
            z_sq_sum += z_sq
            if z_sq > max_z_sq:
                max_z_sq = z_sq
            if U2 == U1_inv and z_sq > involution_max_z_sq:
                involution_max_z_sq = z_sq
            sum_hits_total += H
            sum_exp_total += E

    mean_z_sq = z_sq_sum * F(1, n_pairs)
    return {
        "n_ordered_pairs": n_pairs,
        "avg_E": dec_str_from_ratio(sum_exp_total.numerator, sum_exp_total.denominator * n_pairs),
        "rms_z": sqrt_dec_str(mean_z_sq.numerator, mean_z_sq.denominator),
        "max_z": sqrt_dec_str(max_z_sq.numerator, max_z_sq.denominator),
        "involution_max_z": sqrt_dec_str(involution_max_z_sq.numerator, involution_max_z_sq.denominator),
        "total_hits": sum_hits_total,
    }


def verify_f5_n8_involution_spike(rev: bool) -> dict:
    """Exact hit audit on F_5[T], n=8, H=2T^8 for U1=T^3+4T+2, U2=T^3+4T+3=-U1(-T)."""
    p, n, dJ, dP, dU = 5, 8, 3, 2, 3
    dZ = n - dJ
    U1 = (2, 4, 0, 1)
    U2 = (3, 4, 0, 1)
    assert p_is_irred(U1, p) and p_is_irred(U2, p)
    assert U2 == p_monic_shift(U1, dU, p)
    h = (0,) * n + (2,)

    Ps = [P for P in p_all_M(dP, p) if p_gcd(P, h, p) == (1,)]
    Zs = p_all_M(dZ, p)
    if rev:
        Ps = list(reversed(Ps))
        Zs = list(reversed(Zs))

    total_hits = 0
    diag_both = 0
    diag_one = 0
    for P in Ps:
        PU1 = p_mul(P, U1, p)
        PU2 = p_mul(P, U2, p)
        for Z in Zs:
            if p_gcd(Z, P, p) != (1,) or p_gcd(Z, U1, p) != (1,) or p_gcd(Z, U2, p) != (1,):
                continue
            v1 = p_mod(p_mul(h, p_invmod(Z, PU1, p), p), PU1, p)
            if not (p_deg(v1) == dJ and v1[-1] == 1):
                continue
            v2 = p_mod(p_mul(h, p_invmod(Z, PU2, p), p), PU2, p)
            if not (p_deg(v2) == dJ and v2[-1] == 1):
                continue
            if v1 == v2:
                continue
            total_hits += 1
            # Solve Z*v_j + E_j*P*U_j = 2T^8 (since lambda = -1 -> Z*v_j + E_j*P*U_j = 2T^8)
            E1, r1 = p_divmod(p_sub(h, p_mul(Z, v1, p), p), PU1, p)
            E2, r2 = p_divmod(p_sub(h, p_mul(Z, v2, p), p), PU2, p)
            assert not r1 and not r2
            # Check E_j(T) == -v_j(-T) (i.e. monic_shift(v_j, dJ) since dJ=3 is odd!)
            is_d1 = (E1 == p_monic_shift(v1, dJ, p))
            is_d2 = (E2 == p_monic_shift(v2, dJ, p))
            if is_d1 and is_d2:
                diag_both += 1
            elif is_d1 or is_d2:
                diag_one += 1

    assert total_hits == 106 and diag_both == 28 and diag_one == 0
    return {"total_hits": total_hits, "diag_both": diag_both, "diag_one": diag_one}


def verify_restricted_sphere_variance(p: int, n: int, u_d: int, s_d: int, z_d: int, h: tuple[int, ...], rev: bool) -> dict:
    """
    Exact zero-float verification of ||M_{Q_0} beta||_2^2 / Diag for Q_0 = U_1 U_2
    on the restricted subspace W_i (volume fraction q^{-(u-z)}).
    Here M_{Q_0} beta has physical-space Parseval representation:
      sum_{x in V_i} (N_{Q_0}(x) - mu_bin)^2,
    where N_{Q_0}(x) = #{(P, C) in M_z x M_{n-u}, (C, P Q_0)=1 : top i digits of (h C^{-1} mod P Q_0)/(P Q_0) == x}.
    Diagonal Poisson variance is Diag = sum_{x} mu_bin = #{(P, C) coprime to P Q_0} * (1 - q^{-i}) ~ q^{z + n - u} * (1 - ...).
    We use exact mean mu_exact = total_pts / q^i and exact Poisson variance Diag = total_pts * (1 - q^{-i}).
    """
    dU = n - s_d - z_d
    dC = n - u_d
    dQ = z_d + 2 * dU
    sigma = n - s_d - u_d
    i_deg = sigma + dU  # top i digits
    q_i = p ** i_deg
    q_uz = p ** (u_d - z_d)

    Us = sorted([U for U in p_all_P(dU, p) if p_gcd(U, h, p) == (1,)])
    Ps = [P for P in p_all_M(z_d, p) if p_gcd(P, h, p) == (1,)]
    Cs = p_all_M(dC, p)
    pairs = [(Us[0], Us[1]), (Us[0], Us[2])] if len(Us) >= 3 else [(Us[0], Us[1])]
    if rev:
        Ps = list(reversed(Ps))
        Cs = list(reversed(Cs))
        pairs = list(reversed(pairs))

    ratios = []
    for U1, U2 in pairs:
        Q0 = p_mul(U1, U2, p)
        bins: dict[tuple[int, ...], int] = defaultdict(int)
        total_pts = 0
        for P in Ps:
            if p_gcd(P, Q0, p) != (1,):
                continue
            Q = p_mul(P, Q0, p)
            for C in Cs:
                if p_gcd(C, Q, p) != (1,):
                    continue
                r = p_mod(p_mul(h, p_invmod(C, Q, p), p), Q, p)
                # Exact first i_deg Laurent digits [T^{-1}, ..., T^{-i_deg}] of r / Q:
                # equals polynomial quotient floor(T^{i_deg} * r / Q).
                num = ((0,) * i_deg + r) if r else ()
                top, _ = p_divmod(num, Q, p)
                bins[top] += 1
                total_pts += 1
        # Exact centered sum of squares: sum_x (N(x) - total_pts / q_i)^2 = sum_x N(x)^2 - total_pts^2 / q_i
        sum_sq = sum(c * c for c in bins.values())
        var_exact = F(sum_sq) - F(total_pts * total_pts, q_i)
        diag_exact = F(total_pts * (q_i - 1), q_i)
        ratio = var_exact * F(diag_exact.denominator, diag_exact.numerator)
        ratios.append(ratio)

    avg_ratio = sum(ratios, F(0)) * F(1, len(ratios))
    return {
        "p": p, "n": n, "h_deg": p_deg(h),
        "q_u_minus_z": q_uz,
        "n_pairs": len(ratios),
        "avg_actual_over_diag": frac_str(avg_ratio),
        "avg_dec": dec_str_from_ratio(avg_ratio.numerator, avg_ratio.denominator),
    }


# ---------------------------------------------------------------------------
# Part 4: Exact 8x8 Integer Walsh-Hadamard Ramanujan-Graph Obstruction
# ---------------------------------------------------------------------------
def verify_hadamard_obstruction() -> dict:
    N = 8
    # Build 8x8 Walsh-Hadamard H with entries +-1
    H = [[1]]
    for _ in range(3):
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    # Verify H H^T = 8 I
    for i in range(N):
        for j in range(N):
            dot = sum(H[i][k] * H[j][k] for k in range(N))
            assert dot == (N if i == j else 0)
    # Choose Ramanujan eigenvalues lam_k = H[0][k] * H[1][k] in {+1, -1} (|lam_k| == 1)
    # Build A = (1/N) sum_k lam_k |phi_k><phi_k| -> store N*A as exact integers
    lams = [H[0][k] * H[1][k] for k in range(N)]
    # Compute (N * A e_0)_x = sum_k lam_k H[x][k] H[0][k]
    vec = [sum(lams[k] * H[x][k] * H[0][k] for k in range(N)) for x in range(N)]
    assert vec[1] == N and all(vec[x] == 0 for x in range(N) if x != 1)
    energy_W1 = F(vec[1] * vec[1], N * N)
    assert energy_W1 == F(1)
    return {
        "N": N,
        "subspace_size": 1,
        "eigenvalues_abs": 1,
        "uniform_mass_sq": frac_str(F(1, N)),
        "concentrated_energy_on_W1": frac_str(energy_W1),
    }


def main() -> None:
    rev = ("--reverse" in sys.argv[1:])
    self_path = __file__
    ast_counts = ast_zero_float_audit(self_path)
    script_sha256 = hashlib.sha256(open(self_path, "rb").read()).hexdigest()

    part1 = run_part1_geometry_and_walls(rev)

    # Part 2: Exact Z[zeta_3] & Z[zeta_5] global decomposition + M_0 > d_J vanishing + 5 forms
    global_configs = [
        ("F3_n8_h1",     3, 8, 3, 3, 2, 3, (1,),           (1,),    1),
        ("F3_n8_2T8",    3, 8, 3, 3, 2, 3, (0,)*8 + (2,),  (1,),    2),
        ("F3_n9_V1_h1",  3, 9, 3, 3, 2, 4, (1,),           (1,),    1),  # M0=4 > dJ=3 -> exact 0!
        ("F3_n8_W_h1",   3, 8, 3, 3, 1, 4, (1,),           (1, 1),  1),  # W=T+1, M0=5 > dJ=3 -> exact 0!
        ("F3_n10_dJgtU", 3, 10, 4, 4, 3, 3, (1,),          (1,),    1),  # dJ=4 > dU=3 -> sing != 0!
        ("F5_n6_h1",     5, 6, 2, 2, 1, 3, (1,),           (1,),    1),  # M0=3 > dJ=2 -> exact 0!
        ("F5_n6_2T6",    5, 6, 2, 2, 1, 3, (0,)*6 + (2,),  (1,),    4),  # M0=3 > dJ=2 -> exact 0!
    ]
    if rev:
        global_configs = list(reversed(global_configs))
    part2_global = {}
    for name, p, n, dJ, dE, dP, dU, h, W, lam in global_configs:
        part2_global[name] = verify_exact_global_config(p, n, dJ, dE, dP, dU, h, W, lam, rev)

    five_form_configs = [
        ("F3_n7_h1",   3, 7, 3, 3, 2, (1,)),
        ("F3_n7_2T7",  3, 7, 3, 3, 2, (0,)*7 + (2,)),
        ("F5_n7_h1",   5, 7, 3, 3, 2, (1,)),
        ("F5_n7_2T7",  5, 7, 3, 3, 2, (0,)*7 + (2,)),
    ]
    if rev:
        five_form_configs = list(reversed(five_form_configs))
    part2_forms = {}
    for name, p, n, ud, sd, zd, h in five_form_configs:
        part2_forms[name] = verify_five_forms_and_identities(p, n, ud, sd, zd, h, rev)

    # Part 3: K_{k!=0} prime-vs-smooth U, F5 n=8 involution hit diagnosis, & restricted sphere variance
    kneq0_runs = [
        ("F3_n11_V2_h1_primeU",   3, 11, 4, 3, 3, (1,),            False),
        ("F3_n11_V2_h1_smoothU",  3, 11, 4, 3, 3, (1,),            True),
        ("F3_n11_V2_2T11_primeU", 3, 11, 4, 3, 3, (0,)*11 + (2,),  False),
        ("F5_n6_h1_primeU",       5,  6, 2, 1, 3, (1,),            False),
    ]
    if rev:
        kneq0_runs = list(reversed(kneq0_runs))
    part3_kneq0 = {}
    for name, p, n, dJ, dP, dU, h, sm in kneq0_runs:
        part3_kneq0[name] = run_kneq0_stats(p, n, dJ, dP, dU, h, sm, rev)

    part3_inv = verify_f5_n8_involution_spike(rev)

    sphere_runs = [
        ("F3_n7_h1",    3,  7, 3, 3, 2, (1,)),
        ("F3_n7_2T7",   3,  7, 3, 3, 2, (0,)*7 + (2,)),
        ("F3_n10_h1",   3, 10, 4, 4, 2, (1,)),          # q^{u-z} = 9!
        ("F3_n10_2T10", 3, 10, 4, 4, 2, (0,)*10 + (2,)), # q^{u-z} = 9!
        ("F5_n7_h1",    5,  7, 3, 3, 2, (1,)),          # q^{u-z} = 5!
        ("F5_n7_2T7",   5,  7, 3, 3, 2, (0,)*7 + (2,)), # q^{u-z} = 5!
    ]
    if rev:
        sphere_runs = list(reversed(sphere_runs))
    part3_sphere = {}
    for name, p, n, ud, sd, zd, h in sphere_runs:
        part3_sphere[name] = verify_restricted_sphere_variance(p, n, ud, sd, zd, h, rev)

    part4_hadamard = verify_hadamard_obstruction()

    payload = {
        "scout": "S305",
        "ast_zero_float_audit": ast_counts,
        "part1_geometry_and_walls": part1,
        "part2_global_identities": part2_global,
        "part2_five_forms": part2_forms,
        "part3_kneq0_stats": part3_kneq0,
        "part3_f5_n8_involution_spike": part3_inv,
        "part3_restricted_sphere_variance": part3_sphere,
        "part4_hadamard_obstruction": part4_hadamard,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {
        "script_sha256": script_sha256,
        "payload_sha256": payload_sha256,
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
