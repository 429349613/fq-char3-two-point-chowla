"""Exact zero-float verification certificate for the merged all-odd-F_q prime-pairs preprint.

Python 3.14, standard library ONLY. Strictly zero floats, zero complex numbers,
and zero true-division (ast.Div) operators, enforced by an AST self-audit.
Run with:
    py -3.14 -I -B verify_merged_clean_bounds.py
    py -3.14 -I -B verify_merged_clean_bounds.py --reverse
Both runs exit 0 and produce byte-identical stdout.
"""
import ast
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path

if sys.version_info[:2] != (3, 14) or not __debug__:
    raise SystemExit("Run under Python 3.14 with assertions enabled (no -O)")

SOURCE = Path(__file__).read_bytes()
TREE = ast.parse(SOURCE)
for node in ast.walk(TREE):
    assert not (isinstance(node, ast.Constant) and type(node.value) in (float, complex))
    assert not isinstance(node, ast.Div)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
        assert not (isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        assert node.func.id not in {"float", "complex", "eval", "exec", "pow"}
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        mods = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
        assert all(m not in {"numpy", "scipy", "decimal", "mpmath"} for m in mods)

REVERSE = sys.argv[1:] == ["--reverse"]
assert REVERSE or not sys.argv[1:]

Z = F(0)
ONE = F(1)
HALF = F(1, 2)
K_BUCH = F(71, 125)
D_GRID = 10**9
UNIT = 10**22
LSCALE = 10**12
COEF = 10**9
PRICE = 10**44

out = {}


def order(seq):
    return reversed(seq) if REVERSE else iter(seq)


def ceil_div(num, den):
    assert den > 0
    return -((-num) // den)


def floor_D(x):
    return (x.numerator * D_GRID) // x.denominator


def ceil_D(x):
    return -((-x.numerator * D_GRID) // x.denominator)


def up_frac(x, unit):
    return -((-x.numerator * unit) // x.denominator)


def floor_text(x, n=12):
    z = (x.numerator * 10**n) // x.denominator
    assert z >= 0
    return str(z // 10**n) + "." + str(z % 10**n).zfill(n)


def ceil_text(x, n=12):
    z = up_frac(x, 10**n)
    assert z >= 0
    return str(z // 10**n) + "." + str(z % 10**n).zfill(n)


@cache
def _atanh_series(x):
    assert ONE <= x <= 2
    w = F(x - 1, x + 1)
    lo = 2 * sum(F(w**j, j) for j in order(range(1, 40, 2)))
    return lo, lo + F(2 * w**41, 41 * (1 - w * w))


@cache
def log_box(x):
    assert x > 0
    k = 0
    while x >= 2:
        x *= HALF
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    a, b = _atanh_series(x)
    l2, r2 = _atanh_series(F(2))
    a += k * (l2 if k >= 0 else r2)
    b += k * (r2 if k >= 0 else l2)
    assert a <= b and b - a < F(1, 10**18)
    d = 10**38
    return F(-up_frac(-a, d), d), F(up_frac(b, d), d)


def log_hi(x):
    return log_box(x)[1]


@cache
def log_hi_net_512(idx):
    _, b = log_box(F(idx, 512))
    return ceil_div(b.numerator * LSCALE, b.denominator)


def log_hi_ratio_1e12(num, den):
    assert num > den > 0
    idx = (num * 512) // den
    base = log_hi_net_512(idx)
    rem = ceil_div((512 * num - idx * den) * LSCALE, idx * den)
    return base + rem


def part1_foundations_and_audits():
    # 1. Buchstab elementary logarithmic inequalities: log(0.568) > -0.568 and log(2) < 0.704
    l568_lo, _ = log_box(K_BUCH)
    _, l2_hi = log_box(F(2))
    assert l568_lo > -K_BUCH
    assert l2_hi < F(704, 1000)

    # 2. Clean universal region O_0^clean vertices and Theorem 3.5 strict interior inequalities
    verts_clean = (
        (F(1, 3), F(1, 3)),
        (F(4, 11), F(5, 11)),
        (F(3, 7), F(3, 7)),
    )
    # Check closure inequalities on the 3 vertices (strict on interior)
    for u, v in verts_clean:
        d = 1 - 2 * u
        assert 3 * d >= u
        assert v <= 3 * d
        assert 4 * u + 3 * v <= 3
        assert 1 - 2 * v >= F(1 - v, 2) - d
        assert 4 * d >= 1 - v
        assert v - d < u
        assert u + F(2 * d, 5) < HALF
        assert 1 - v > F(2, 5)
        assert 1 - 3 * u + v >= d > F(1, 8)
    # Check strictness at the barycenter
    ub = F(sum(u for u, _ in verts_clean), 3)
    vb = F(sum(v for _, v in verts_clean), 3)
    db = 1 - 2 * ub
    assert 3 * db > ub and vb < 3 * db and 4 * ub + 3 * vb < 3 and 4 * db > 1 - vb

    # 3. Prop 2.11(b) dependency proof across ALL 16 rows of Shen's Table 1:
    # Prop 2.11(b) excises the triangle with vertices (7/18, 4/9), (15/38, 33/76), (3/7, 3/7).
    alphas = [
        F(0), F(3, 13), F(5, 21), F(4, 25), F(7, 43),
        F(11, 111), F(13, 157), F(17, 273), F(19, 343),
        F(23, 507), F(29, 813), F(43, 1807),
    ]
    for al in alphas:
        U_al = F(3 - 5 * al, 7 - 10 * al)
        g_at_7_18 = F(7, 18) + al * (1 - 2 * F(7, 18))
        assert U_al > F(7, 18) and g_at_7_18 < F(4, 9)

    # 4. Double-polydisc Euler product identity E_pi(z, w) (Prop 4.1 eq. (4.7))
    for Q in (5, 7, 25, 49):
        for a, b in ((F(0), F(0)), (ONE, F(2, 5)), (F(3, 7), ONE), (F(2, 5), F(3, 11))):
            lhs = F(1 - F(a + b - a * b, Q), F((1 - F(a, Q)) * (1 - F(b, Q)), 1 - F(a * b, Q)))
            rhs = 1 - F(a * b * (1 - a) * (1 - b), Q * Q * (1 - F(a, Q)) * (1 - F(b, Q)))
            assert lhs == rhs
            if a == ONE or b == ONE:
                assert lhs == ONE

    # 5. Prop 4.4 domain conditions on (3/8, 0.386] (covers 0.385 and 0.386)
    for L in (F(385, 1000), F(386, 1000)):
        dL = 1 - 2 * L
        thL = 2 * L - F(3, 4)
        deltaL = min(F(4, 5) - 2 * L, F(F(5, 4) - 3 * L, 4))
        assert dL - thL > F(1, 5) and thL < deltaL and 4 * dL + thL < 1

    # 6. Section 5 (Theorem 1.2, E(3^k) = 0) exact affine margins (zero Prop 2.11(b))
    # Low ranges
    assert (1 - 3 * F(61, 200), 1 - F(61, 200) - 2 * F(17, 50), 2 - 5 * F(17, 50)) == (
        F(17, 200), F(3, 200), F(3, 10)
    )
    assert (1 + F(17, 50) - 3 * F(41, 162), 1 - F(41, 162) - 2 * F(10, 27), 2 - 5 * F(10, 27)) == (
        F(392, 675), F(1, 162), F(4, 27)
    )
    # Low-rectangle reflection minima on [17/50, 10/27] x [1/2, 11/20]
    w0, v0, v1 = F(17, 50), HALF, F(11, 20)
    assert (2 * v0 + 3 * w0 - 2, 4 * v0 + 3 * w0 - 3, 9 * v0 + 2 * w0 - 5, 1 - 3 * v1 + 2 * w0) == (
        F(1, 50), F(1, 50), F(9, 50), F(3, 100)
    )
    # Main triangle split at 2 - 5v + w = 1/486
    vs_diag = F(971, 1944)
    assert (2 - 4 * vs_diag, 1 - 2 * vs_diag, HALF - vs_diag) == (F(1, 486), F(1, 972), F(1, 1944))
    w_m, v_m = F(10, 27), F(1151, 2430)
    assert 2 - 5 * v_m + w_m == F(1, 486)
    assert (2 * v_m + 3 * w_m - 2, 4 * v_m + 3 * w_m - 3, 9 * v_m + 2 * w_m - 5, 1 - 3 * v1 + 2 * w_m) == (
        F(71, 1215), F(7, 1215), F(1, 270), F(49, 540)
    )

    # 7. Section 6 (Theorem 1.3, Table 5 CERT AG46-DIAG709) outward rational interval verification
    q0 = F(709)
    l0 = F(53733, 250000)
    f_c = F(496189, 500000)
    U0 = F(10853, 100000)
    V = F(9389, 100000)
    H0 = F(33)
    W = F(9, 7)
    u_star = F(196267, 500000)
    assert f_c < F(708, 709) and 2 * u_star + l0 == ONE

    B = F(1, 1 - 2 * V)
    X = V * B
    R = F(1 - 2 * V, (1 - V) ** 2)
    Fv = F(V * (1 - 2 * V), 1 - 2 * V * V)
    Zv = 1 - V * V
    xS = F(2 * V * V, 1 - V * V)
    Sv = F(xS, X)
    uv = F(1, B)
    Kv = uv + Sv * (1 + X * uv)
    Av = F(xS * (1 + X * uv), 2)
    Jstar = F(Kv, (1 - Av) * Zv * Zv) * (F(uv, 1 - Av) + Sv * (1 + X * uv) ** 2 + 2 * uv * (Zv - 1))
    assert F(99779388778, 10**11) < Jstar < F(99779388779, 10**11)

    def llo(x):
        return log_box(x)[0]

    def lhi(x):
        return log_box(x)[1]

    s0_lo, s0_hi = HALF * llo(q0), HALF * lhi(q0)
    ln3_lo, ln3_hi = llo(F(3)), lhi(F(3))
    CG_hi = 2 * lhi(1 + U0)
    BG_lo = f_c * (s0_lo + llo(U0)) + llo(F(1 + U0, 1 + 2 * U0)) + (1 - f_c) * llo(1 - U0)
    BG_hi = f_c * (s0_hi + lhi(U0)) + lhi(F(1 + U0, 1 + 2 * U0)) + (1 - f_c) * lhi(1 - U0)
    m_high_lo = l0 * BG_lo - CG_hi
    gys_high_lo = s0_lo - ln3_hi - BG_hi

    Ct_hi = lhi(B * R)
    gam_lo = f_c * (s0_lo + llo(X)) - (1 - f_c) * lhi(Fv) - lhi(B) - HALF * lhi(Jstar)
    gam_hi = f_c * (s0_hi + lhi(X)) - (1 - f_c) * llo(Fv) - llo(B) - HALF * llo(Jstar)
    bet_lo = gam_lo + llo(R)
    m_hyp_lo = l0 * bet_lo - Ct_hi
    gys_hyp_lo = s0_lo - ln3_hi - gam_hi

    CI_hi = lhi(1 + F(1, H0)) + HALF * lhi(1 + F(1, H0 * W))
    BI_lo = llo(1 + F(1, H0)) + HALF * (s0_lo - HALF * lhi(H0) - lhi(W))
    BI_hi = lhi(1 + F(1, H0)) + HALF * (s0_hi - HALF * llo(H0) - llo(W))
    m_rowI_lo = l0 * BI_lo - CI_hi
    gys_rowI_lo = s0_lo - ln3_hi - BI_hi

    def H_hi(a, b):
        return a * lhi(a) - b * llo(b) - (a - b) * llo(a - b)

    FS1_lo = u_star * s0_lo - H_hi(1 - u_star, u_star) - H_hi(2 - u_star, u_star)

    def fl9(x):
        return (x.numerator * 10**9) // x.denominator

    t5 = {
        "high_deg_margin_1e9": fl9(m_high_lo),
        "high_deg_gysin_1e9": fl9(gys_high_lo),
        "hyp_margin_1e9": fl9(m_hyp_lo),
        "hyp_gysin_1e9": fl9(gys_hyp_lo),
        "rowI_margin_1e9": fl9(m_rowI_lo),
        "rowI_gysin_1e9": fl9(gys_rowI_lo),
        "FS1_margin_1e9": fl9(FS1_lo),
    }
    assert t5 == {
        "high_deg_margin_1e9": 13991,
        "high_deg_gysin_1e9": 1224483760,
        "hyp_margin_1e9": 14626,
        "hyp_gysin_1e9": 1255003579,
        "rowI_margin_1e9": 102725664,
        "rowI_gysin_1e9": 1512282734,
        "FS1_margin_1e9": 13759,
    }
    out["foundations_and_sec56"] = {
        "buchstab_log_ok": True,
        "clean_region_thm35_ok": True,
        "all_16_rows_use_prop211b": True,
        "euler_polydisc_ok": True,
        "sec5_char3_margins_ok": True,
        "sec6_table5_cert_709": t5,
    }


def eval_pwl_exact(alpha, a, b, knots_frac, phis_frac, use_211b=False, use_log=False, NX=384, NY=96):
    r = F(1 + alpha, 3 + 2 * alpha)
    U = F(3 - 5 * alpha, 7 - 10 * alpha)
    c38 = F(3, 8)
    c38_D = (3 * D_GRID) // 8
    assert 8 * c38_D == 3 * D_GRID
    assert knots_frac[-1] == c38 and knots_frac[0] <= r
    M = len(knots_frac) - 1
    pieces = []
    for m in range(M):
        u0, u1 = knots_frac[m], knots_frac[m + 1]
        p0, p1 = phis_frac[m], phis_frac[m + 1]
        sl = F(p1 - p0, u1 - u0)
        it = p0 - sl * u0
        pieces.append((u0, u1, sl, it))
    Q = lcm(3, a.denominator, b.denominator)
    for _, _, sl, it in pieces:
        Q = lcm(Q, sl.denominator, it.denominator)
    aQ = int(a * Q)
    bQ = int(b * Q)
    pieces_Q = [(floor_D(u0), ceil_D(u1), int(sl * Q), int(it * Q)) for u0, u1, sl, it in pieces]

    segs = []
    if M == 1:
        segs.append((r, c38, 0, NX))
    else:
        assert NX % M == 0
        per = NX // M
        for m in range(M):
            lo_m = max(r, knots_frac[m])
            hi_m = knots_frac[m + 1]
            if hi_m > lo_m:
                segs.append((lo_m, hi_m, m, per))
    segs.append((c38, U, -1, NX))

    Q3 = 3 * Q
    aQD3 = 3 * aQ * D_GRID
    bQD2_3 = 3 * bQ * D_GRID * D_GRID
    den_scale = 45 * Q
    total_U = 0

    for lo, hi, u_p, n_sl in order(segs):
        x0_i = floor_D(lo)
        x1_i = ceil_D(hi)
        if u_p >= 0:
            _, _, sl_u, it_u = pieces_Q[u_p]
            it_u_D = it_u * D_GRID
        for k in order(range(n_sl)):
            x_i = x0_i + ((x1_i - x0_i) * k) // n_sl
            X_i = x0_i + ((x1_i - x0_i) * (k + 1)) // n_sl
            if X_i <= x_i:
                continue
            x = F(x_i, D_GRID)
            X = F(X_i, D_GRID)
            ymin_i = floor_D(x + alpha * (1 - 2 * x))
            ymax_i = min(ceil_D(4 * X - 1), ceil_D(F(3 - 2 * x, 5)))
            if use_211b and x_i >= c38_D:
                ymax_i = min(ymax_i, max(ceil_D(F(9 - 14 * x, 8)), ceil_D(F(3 - x, 6))))
            if ymax_i <= ymin_i:
                continue
            d_lo = D_GRID - 2 * X_i
            dx = X_i - x_i
            assert d_lo > 0
            if u_p >= 0:
                pu_x = sl_u * x_i + it_u_D
                pu_X = sl_u * X_i + it_u_D
            if M == 1:
                pts_y = [ymin_i + ((ymax_i - ymin_i) * j) // NY for j in range(NY + 1)]
            else:
                pts_y = [ymin_i + ((ymax_i - ymin_i) * j) // NY for j in range(NY + 1)]
                if ymin_i < c38_D < ymax_i:
                    pts_y.append(c38_D)
                for m in range(M):
                    km0, km1 = pieces_Q[m][0], pieces_Q[m][1]
                    if ymin_i < km0 < ymax_i:
                        pts_y.append(km0)
                    if ymin_i < km1 < ymax_i:
                        pts_y.append(km1)
                pts_y = sorted(set(pts_y))
            den_base = den_scale * d_lo * d_lo * x_i
            num_base = 142 * dx * UNIT
            for j in order(range(len(pts_y) - 1)):
                y_i, Y_i = pts_y[j], pts_y[j + 1]
                if Y_i <= y_i:
                    continue
                v_branches = []
                if Y_i > c38_D:
                    v_branches.append(-1)
                if y_i < c38_D:
                    for m in range(M):
                        if y_i < pieces_Q[m][1] and Y_i > pieces_Q[m][0]:
                            v_branches.append(m)
                maxK = 0
                for vb in v_branches:
                    if vb >= 0:
                        _, _, sl_v, it_v = pieces_Q[vb]
                        pv_y = sl_v * y_i + it_v * D_GRID
                        pv_Y = sl_v * Y_i + it_v * D_GRID
                    for uu, pu in ((x_i, pu_x if u_p >= 0 else 0), (X_i, pu_X if u_p >= 0 else 0)):
                        u3_D = 3 * uu - D_GRID
                        for vv, pv in ((y_i, pv_y if vb >= 0 else 0), (Y_i, pv_Y if vb >= 0 else 0)):
                            val = Q3 * uu * vv - aQD3 * (uu + vv) + bQD2_3
                            if u_p >= 0:
                                val -= (3 * vv - D_GRID) * pu
                            if vb >= 0:
                                val -= u3_D * pv
                            if val < 0:
                                val = -val
                            if val > maxK:
                                maxK = val
                dd_lo = D_GRID - 3 * X_i + y_i
                assert dd_lo > 0
                if not use_log:
                    t1_n = Y_i - 2 * d_lo
                    if t1_n < 0:
                        t1_n = 0
                    t2_n = X_i - 2 * dd_lo
                    if t2_n < 0:
                        t2_n = 0
                    br_n = d_lo * dd_lo + t1_n * dd_lo + t2_n * d_lo
                    total_U += ceil_div(num_base * maxK * br_n * (Y_i - y_i), den_base * d_lo * dd_lo * y_i)
                else:
                    br_12 = LSCALE
                    if Y_i > 2 * d_lo:
                        br_12 += log_hi_ratio_1e12(Y_i - d_lo, d_lo)
                    if X_i > 2 * dd_lo:
                        br_12 += log_hi_ratio_1e12(X_i - dd_lo, dd_lo)
                    total_U += ceil_div(num_base * maxK * br_12 * (Y_i - y_i), den_base * LSCALE * y_i)
    return ceil_div(total_U, 10**13)


def eval_p57_exact(alpha, a, b, L, Amode, use_211b=False, use_log=False, NX=384, NY=96):
    r = F(1 + alpha, 3 + 2 * alpha)
    U = F(3 - 5 * alpha, 7 - 10 * alpha)
    assert r + alpha * (1 - 2 * r) > L
    dL = 1 - 2 * L
    thL = 2 * L - F(3, 4)
    deltaL = min(F(4, 5) - 2 * L, F(F(5, 4) - 3 * L, 4))
    assert dL - thL > F(1, 5) and thL < deltaL and 4 * dL + thL < 1

    c38 = F(3, 8)
    c38_D = (3 * D_GRID) // 8
    Q = lcm(3, a.denominator, b.denominator)
    aQ = int(a * Q)
    bQ = int(b * Q)
    c_u_Q = 3 * aQ - Q
    c_0_QD = (aQ - 3 * bQ) * D_GRID
    Q3 = 3 * Q
    aQD3 = 3 * aQ * D_GRID
    bQD2_3 = 3 * bQ * D_GRID * D_GRID
    parts_U = [0, 0, 0, 0]
    segs = [(r, c38, 0), (c38, L, 1), (L, U, 2)]

    for lo, hi, sidx in order(segs):
        if lo >= hi:
            continue
        x0_i = floor_D(lo)
        x1_i = ceil_D(hi)
        for k in order(range(NX)):
            x_i = x0_i + ((x1_i - x0_i) * k) // NX
            X_i = x0_i + ((x1_i - x0_i) * (k + 1)) // NX
            if X_i <= x_i:
                continue
            x = F(x_i, D_GRID)
            X = F(X_i, D_GRID)
            ymin_i = floor_D(x + alpha * (1 - 2 * x))
            ymax_i = min(ceil_D(4 * X - 1), ceil_D(F(3 - 2 * x, 5)))
            if use_211b and x_i >= c38_D:
                ymax_i = min(ymax_i, max(ceil_D(F(9 - 14 * x, 8)), ceil_D(F(3 - x, 6))))
            if ymax_i <= ymin_i:
                continue
            d_lo = D_GRID - 2 * X_i
            dx = X_i - x_i
            if sidx < 2:
                m_i = (ymin_i + ymax_i) // 2
                m_den = 3 * m_i - D_GRID
                max_u = max(abs(c_u_Q * x_i + c_0_QD), abs(c_u_Q * X_i + c_0_QD))
                if sidx == 1:
                    m = F(m_i, D_GRID)
                    phi_max = max(abs(F(uu * m - a * (uu + m) + b, m - F(1, 3))) for uu in (x, X))
                    dX = 1 - 2 * X
                    thX = 2 * X - F(3, 4)
                    if Amode == "A0":
                        k0 = dX - thX * HALF
                        AX = F(3 * thX * thX, k0**3 * (1 - 3 * k0))
                    else:
                        k1 = dX - thX
                        AX = thX * thX * (F(64, 144 * dX**3 * (1 - 3 * dX)) + F(1, 6 * k1**3 * (1 - 3 * k1)))
                    corr = F(8 * (X - x) * phi_max * AX, x)
                    parts_U[3] += ceil_div(corr.numerator * UNIT, corr.denominator)
                num_base = 142 * max_u * dx * D_GRID * UNIT
                den_base = 15 * Q * m_den * d_lo * d_lo * x_i
            else:
                num_base = 142 * dx * UNIT
                den_base = 45 * Q * d_lo * d_lo * x_i
            for j in order(range(NY)):
                y_i = ymin_i + ((ymax_i - ymin_i) * j) // NY
                Y_i = ymin_i + ((ymax_i - ymin_i) * (j + 1)) // NY
                if Y_i <= y_i:
                    continue
                if sidx < 2:
                    maxK = max(abs(y_i - m_i), abs(Y_i - m_i))
                else:
                    maxK = 0
                    for uu in (x_i, X_i):
                        for vv in (y_i, Y_i):
                            v_val = abs(Q3 * uu * vv - aQD3 * (uu + vv) + bQD2_3)
                            if v_val > maxK:
                                maxK = v_val
                dd_lo = D_GRID - 3 * X_i + y_i
                if not use_log:
                    t1_n = Y_i - 2 * d_lo
                    if t1_n < 0:
                        t1_n = 0
                    t2_n = X_i - 2 * dd_lo
                    if t2_n < 0:
                        t2_n = 0
                    br_n = d_lo * dd_lo + t1_n * dd_lo + t2_n * d_lo
                    parts_U[sidx] += ceil_div(num_base * maxK * br_n * (Y_i - y_i), den_base * d_lo * dd_lo * y_i)
                else:
                    br_12 = LSCALE
                    if Y_i > 2 * d_lo:
                        br_12 += log_hi_ratio_1e12(Y_i - d_lo, d_lo)
                    if X_i > 2 * dd_lo:
                        br_12 += log_hi_ratio_1e12(X_i - dd_lo, dd_lo)
                    parts_U[sidx] += ceil_div(num_base * maxK * br_12 * (Y_i - y_i), den_base * LSCALE * y_i)
    tot = sum(parts_U)
    return ceil_div(tot, 10**13), [ceil_div(v, 10**13) for v in parts_U]


def part2_shen_16_rows_audit():
    # Exact replication of ALL 16 rows of Shen's Table 1 (WITH Prop 2.11(b))
    # alongside the exact effect of excising Prop 2.11(b) keeping Shen's parameters.
    t4_spec = [
        ("all_p>=5", F(0), F(38221, 100000), F(145522, 1000000), F(-1398, 100000), F(614, 10000), 2153679),
        ("p=11", F(11, 111), F(38047, 100000), F(144445, 1000000), F(-1907, 100000), F(289, 1000), 530180),
        ("p=13", F(13, 157), F(38055, 100000), F(14445, 100000), F(-1891, 100000), F(271, 1000), 678899),
        ("p=17", F(17, 273), F(38107, 100000), F(144805, 1000000), F(-1799, 100000), F(231, 1000), 924225),
        ("p=19", F(19, 343), F(38111, 100000), F(144821, 1000000), F(-1783, 100000), F(221, 1000), 1021009),
        ("p=23", F(23, 507), F(38112, 100000), F(14479, 100000), F(-1782, 100000), F(211, 1000), 1175562),
        ("p=29", F(29, 813), F(38163, 100000), F(14517, 100000), F(-1606, 100000), F(154, 1000), 1350945),
        ("p=43", F(43, 1807), F(382, 1000), F(145426, 1000000), F(-1461, 100000), F(1, 10), 1589209),
    ]
    t3_spec = [
        ("p=5_A0_3/13", F(3, 13), F(3771, 10000), F(141812, 1000000), F(380, 1000), "A0", 23788),
        ("p=7_A0_4/25", F(4, 25), F(3782, 10000), F(142603, 1000000), F(380, 1000), "A0", 110440),
        ("p=5_A0_5/21", F(5, 21), F(3771, 10000), F(141812, 1000000), F(380, 1000), "A0", 19300),
        ("p=7_A0_7/43", F(7, 43), F(3782, 10000), F(142603, 1000000), F(380, 1000), "A0", 103812),
        ("p=5_A1_3/13", F(3, 13), F(37756, 100000), F(1421337, 10000000), F(383, 1000), "A1", 15258),
        ("p=7_A1_4/25", F(4, 25), F(37943, 100000), F(1434807, 10000000), F(385, 1000), "A1", 77392),
        ("p=5_A1_5/21", F(5, 21), F(37756, 100000), F(1421337, 10000000), F(383, 1000), "A1", 11893),
        ("p=7_A1_7/43", F(7, 43), F(37943, 100000), F(1434807, 10000000), F(385, 1000), "A1", 72285),
    ]
    res = {}
    for name, al, a, b, f, g1, exp in order(t4_spec):
        r = F(1 + al, 3 + 2 * al)
        knots = [r, F(3, 8)]
        phis = [f + g1 * (r - F(1, 3)), f + g1 * (F(3, 8) - F(1, 3))]
        w_val = eval_pwl_exact(al, a, b, knots, phis, use_211b=True)
        no_val = eval_pwl_exact(al, a, b, knots, phis, use_211b=False)
        assert w_val == exp and no_val > w_val
        res[name] = [w_val, no_val]
    for name, al, a, b, L, Am, exp in order(t3_spec):
        w_val, w_parts = eval_p57_exact(al, a, b, L, Am, use_211b=True)
        no_val, no_parts = eval_p57_exact(al, a, b, L, Am, use_211b=False)
        assert w_val == exp and no_val > w_val
        if name == "p=5_A1_5/21":
            assert w_parts == [2131, 1152, 4512, 4100]
        res[name] = [w_val, no_val]
    out["shen_16_rows_with_vs_no_211b_1e9"] = res


def part3_clean_universal_zero_211b():
    # Clean universal bounds for ALL fixed odd q >= 3 (p >= 5 via alpha=0, ZERO Prop 2.11(b), ZERO Prop 2.13-2.15)
    # 3a. Re-optimized linear phi on (1/3, 3/8), Shen's exact C(u,v)
    a_lin, b_lin = F(38370, 100000), F(146582, 1000000)
    f_lin, g1_lin = F(-1753, 100000), F(1247, 10000)
    k_lin = [F(1, 3), F(3, 8)]
    p_lin = [f_lin, f_lin + g1_lin * (F(3, 8) - F(1, 3))]
    lin_384 = eval_pwl_exact(Z, a_lin, b_lin, k_lin, p_lin, use_211b=False, use_log=False, NX=384, NY=96)
    assert lin_384 < 2370000

    # 3b. 12-knot bounded piecewise-linear phi on [1/3, 3/8], Shen's EXACT C(u,v) ([v/d-2]_+)
    knots12 = [F(1, 3) + F(m, 288) for m in range(13)]
    phis12_C = [
        F(x, 1000000)
        for x in (570880, 118350, 44124, 16143, 202, -10564, -13591, -15292, -15627, -14926, -13511, -12212, -10858)
    ]
    a12_C, b12_C = F(385053, 1000000), F(1476763, 10000000)
    pwl12_C_384 = eval_pwl_exact(Z, a12_C, b12_C, knots12, phis12_C, use_211b=False, use_log=False, NX=384, NY=96)
    pwl12_C_768 = eval_pwl_exact(Z, a12_C, b12_C, knots12, phis12_C, use_211b=False, use_log=False, NX=768, NY=192)
    # Strictly beats Shen's 2,153,679 WITH ZERO Prop 2.11(b)!
    assert pwl12_C_768 < 2153679 and pwl12_C_768 < 2153000

    # 3c. 12-knot bounded piecewise-linear phi on [1/3, 3/8], exact log(v/d - 1) mark density (Thm 3.5 line 1831)
    phis12_L = [
        F(x, 1000000)
        for x in (557405, 115149, 42607, 15256, -340, -10749, -13635, -15220, -15469, -14712, -13271, -11964, -10558)
    ]
    a12_L, b12_L = F(384491, 1000000), F(1472549, 10000000)
    pwl12_L_384 = eval_pwl_exact(Z, a12_L, b12_L, knots12, phis12_L, use_211b=False, use_log=True, NX=384, NY=96)
    pwl12_L_768 = eval_pwl_exact(Z, a12_L, b12_L, knots12, phis12_L, use_211b=False, use_log=True, NX=768, NY=192)
    assert pwl12_L_768 < 2075000

    out["clean_universal_zero_211b_1e9"] = {
        "linear_phi_ShenC_384x96": lin_384,
        "pwl12_phi_ShenC_384x96": pwl12_C_384,
        "pwl12_phi_ShenC_768x192": pwl12_C_768,
        "pwl12_phi_exactLog_384x96": pwl12_L_384,
        "pwl12_phi_exactLog_768x192": pwl12_L_768,
    }


def part4_clean_per_char_zero_211b():
    # Clean p=5 and p=7 (ZERO Prop 2.11(b)), including baseline Thm 2.3(a) alpha=1/p (ZERO Prop 2.13!)
    p57_clean = [
        ("p=5_base_1/5_A1", F(1, 5), F(38000, 100000), F(1439170, 10000000), F(385, 1000), "A1", False),
        ("p=5_3/13_A0", F(3, 13), F(3771, 10000), F(141812, 1000000), F(380, 1000), "A0", False),
        ("p=5_3/13_A1", F(3, 13), F(37814, 100000), F(1425562, 10000000), F(383, 1000), "A1", False),
        ("p=5_5/21_A0", F(5, 21), F(37674, 100000), F(1415691, 10000000), F(379, 1000), "A0", False),
        ("p=5_5/21_A1", F(5, 21), F(37756, 100000), F(1421337, 10000000), F(383, 1000), "A1", False),
        ("p=5_5/21_A1_log", F(5, 21), F(37756, 100000), F(1421337, 10000000), F(383, 1000), "A1", True),
        ("p=7_base_1/7_A1", F(1, 7), F(38237, 100000), F(1456469, 10000000), F(385, 1000), "A1", False),
        ("p=7_4/25_A0", F(4, 25), F(38066, 100000), F(1444373, 10000000), F(381, 1000), "A0", False),
        ("p=7_4/25_A1", F(4, 25), F(38167, 100000), F(1451277, 10000000), F(385, 1000), "A1", False),
        ("p=7_7/43_A0", F(7, 43), F(38066, 100000), F(1444373, 10000000), F(381, 1000), "A0", False),
        ("p=7_7/43_A1_L385", F(7, 43), F(38160, 100000), F(1450799, 10000000), F(385, 1000), "A1", False),
        ("p=7_7/43_A1_L386", F(7, 43), F(38185, 100000), F(1452650, 10000000), F(386, 1000), "A1", False),
        ("p=7_7/43_A1_L386_log", F(7, 43), F(38185, 100000), F(1452650, 10000000), F(386, 1000), "A1", True),
    ]
    res57 = {}
    for name, al, a, b, L, Am, ulog in order(p57_clean):
        val, parts = eval_p57_exact(al, a, b, L, Am, use_211b=False, use_log=ulog)
        res57[name] = [val, parts]
    assert res57["p=5_5/21_A1"][0] < 13000
    assert res57["p=7_7/43_A1_L385"][0] < 137000
    assert res57["p=7_7/43_A1_L386"][0] < 134000

    # Clean intermediate primes p in {11, 13, 17, 19, 23, 29, 43} (re-optimized linear phi, ZERO Prop 2.11(b))
    inter_clean = [
        ("p=11", F(11, 111), F(38126, 100000), F(144855, 1000000), F(-2382, 100000), F(3536, 10000)),
        ("p=13", F(13, 157), F(38167, 100000), F(145134, 1000000), F(-2302, 100000), F(3194, 10000)),
        ("p=17", F(17, 273), F(38212, 100000), F(145441, 1000000), F(-2234, 100000), F(2839, 10000)),
        ("p=19", F(19, 343), F(38236, 100000), F(145621, 1000000), F(-2178, 100000), F(2657, 10000)),
        ("p=23", F(23, 507), F(38254, 100000), F(145735, 1000000), F(-2130, 100000), F(2453, 10000)),
        ("p=29", F(29, 813), F(38272, 100000), F(145862, 1000000), F(-2083, 100000), F(2256, 10000)),
        ("p=43", F(43, 1807), F(38306, 100000), F(146110, 1000000), F(-1985, 100000), F(1936, 10000)),
    ]
    res_inter = {}
    for name, al, a, b, f, g1 in order(inter_clean):
        r = F(1 + al, 3 + 2 * al)
        knots = [r, F(3, 8)]
        phis = [f + g1 * (r - F(1, 3)), f + g1 * (F(3, 8) - F(1, 3))]
        res_inter[name] = eval_pwl_exact(al, a, b, knots, phis, use_211b=False)
    out["clean_p57_zero_211b_1e9"] = res57
    out["clean_intermediate_linear_zero_211b_1e9"] = res_inter


@cache
def s300_buch(i, d):
    assert i > 0 and d > 0
    if i + 1 <= 2 * d:
        return F(1, i)
    top = F(K_BUCH, d)
    if i >= 2 * d and i + 1 <= 3 * d:
        x = F(i + 1 - d, d)
        t = F((x * 256).__floor__(), 256)
        bound = log_hi(t) + F(x - t, t)
        return min(top, F(1 + bound, i))
    return max(F(1, i), top)


def part5_s300_and_s302_comparison():
    # 5a. S300 hand-checkable 8-box baseline (> 0.263842 > 1/6, ZERO automorphic, ZERO Prop 2.12)
    cuts = [F(x, 1000) for x in (240, 309, 400, 455, 475)]
    c_8 = F(425, 1000)
    tally = []
    for i in range(4):
        a, b = cuts[i : i + 2]
        row = []
        for j in range(i + 1):
            l, e = cuts[j : j + 2]
            dy = min(1 - 2 * b, F(1 + a, 4)) - F(1, 10000)
            if e <= dy or (50 * l >= 17 and min(2 * a + 3 * l - 2, 4 * a + 3 * l - 3, 9 * a + 2 * l - 5, 1 - 3 * b + 2 * l) > 0):
                row.append(0)
                continue
            r = F(1 - 2 * e, 6)
            dx = min(l, 1 - 2 * e - 2 * r) - F(1, 10000)
            assert 0 < dx < l and dx + 2 * (e + r) < 1 and 0 < r < 2 * dy
            fa = (a - c_8) * abs(a - c_8) * HALF
            fb = (b - c_8) * abs(b - c_8) * HALF
            fl = (l - c_8) * abs(l - c_8) * HALF
            fe = (e - c_8) * abs(e - c_8) * HALF
            val = (
                (fb - fa)
                * (fe - fl)
                * max(F(1, a), F(K_BUCH, dx))
                * max(F(1, 1 - b), F(K_BUCH, dx))
                * max(F(1, l), F(K_BUCH, dy))
                * F(2, r)
            )
            row.append(up_frac(val * (HALF if i == j else ONE), 10**6))
        tally.append(row)
    assert tally == [[0], [66817, 72627], [9303, 33704, 22021], [16653, 63708, 83246, 0]]
    sm8 = sum(map(sum, tally))
    assert sm8 == 368079 and 1 - F(2 * sm8, 10**6) == F(263842, 10**6) > F(1, 6)

    # 5b. S300 N=7200 zero-automorphic baseline (level 1: 0.016477), S300 full (level 3: 0.008657),
    # and S300 + S302 (level 4: adding 5*s + 2*u > 3, still ZERO Prop 2.12 and ZERO Prop 2.11(b))!
    n = 7200
    lo, hi = n // 3, (19 * n) // 40
    rows = []
    counts = [0] * 6
    for i in order(range(lo, hi)):
        b = i + 1
        y = n - 2 * b
        for j in order(range(lo, i + 1)):
            e = j + 1
            x = n - 2 * e
            if 50 * j >= 17 * n and min(2 * i + 3 * j - 2 * n, 4 * i + 3 * j - 3 * n, 9 * i + 2 * j - 5 * n, n - 3 * b + 2 * j) > 0:
                counts[0] += 1
                continue
            if 4 * x > n and i + 2 * x > n:
                counts[1] += 1
                continue
            tag = 2 if 7 * j > 3 * n else (3 if 2 * i + 5 * j > 3 * n else (4 if 5 * i + 2 * j > 3 * n else 5))
            counts[tag] += 1
            density = s300_buch(i, x) * s300_buch(j, y)
            factor = F(12 * K_BUCH, x * x) * density * F(1, 8 if i == j else 4)
            w = up_frac(factor, PRICE)
            rows.append((i, j, w, tag))
    assert sum(counts) == (hi - lo) * (hi - lo + 1) // 2
    assert counts[:4] == [59151, 129233, 21526, 11400] and counts[4] + counts[5] == 299400

    cut = n // 3
    s300_res = {}
    for label, lvl, cpermil, slope2 in order([
        ("S300_zero_automorphic", 1, 428, 6),
        ("S300_plus_H_and_2s5u", 3, 403, 6),
        ("S300_plus_S302_5s2u", 4, 391, 7),
    ]):
        c = F(n * cpermil, 1000)
        cnum = int(c * COEF)
        gs = {}
        for i in range(cut, hi):
            v = max(cut + 2, min(F(9 * n, 20), cut + F(slope2, 2) * (i + 1 - cut)))
            g = F((i + 1 - c) * (v - c), v - cut) if 8 * (i + 1) < 3 * n else Z
            gs[i] = (g * COEF).__floor__()
        atoms = Counter()
        for i, j, w, tag in rows:
            if tag <= lvl:
                continue
            gi, gj = gs[i], gs[j]
            for s, u in ((i, j), (i, j + 1), (i + 1, j), (i + 1, j + 1)):
                atoms[(s * COEF - cnum) * (u * COEF - cnum) - (gj * (s - cut) + gi * (u - cut)) * COEF] += w
        total = atoms.total()
        left = 0
        for pt in sorted(atoms):
            if 2 * (left + atoms[pt]) >= total:
                break
            left += atoms[pt]
        assert 2 * left <= total <= 2 * (left + atoms[pt])
        cost = sum(abs(v - pt) * w for v, w in atoms.items())
        if REVERSE:
            vals = sorted(atoms, reverse=True)
            mass = 0
            alt = 0
            for a_v, b_v in zip(vals, vals[1:]):
                mass += atoms[a_v]
                alt += (a_v - b_v) * min(mass, total - mass)
            assert cost == alt
        err = F(2 * cost, PRICE * COEF**2)
        s300_res[label] = {
            "2E_up": ceil_text(err, 12),
            "1_minus_2E_down": floor_text(1 - err, 15),
            "2E_1e9_up": up_frac(err, 10**9),
        }
    assert s300_res["S300_zero_automorphic"]["1_minus_2E_down"] == "0.983523782431997"
    assert s300_res["S300_plus_H_and_2s5u"]["1_minus_2E_down"] == "0.991343092237348"
    assert s300_res["S300_plus_S302_5s2u"]["2E_1e9_up"] < 3850000

    out["s300_and_s302_comparison"] = {
        "eight_boxes_sum_1e6": sm8,
        "eight_boxes_lower_bound": "0.263842",
        "N7200_counts": counts,
        "N7200_bounds": s300_res,
    }


def main():
    part1_foundations_and_audits()
    part2_shen_16_rows_audit()
    part3_clean_universal_zero_211b()
    part4_clean_per_char_zero_211b()
    part5_s300_and_s302_comparison()
    out["ast_audit"] = "zero float/complex literals, zero ast.Div, Python 3.14 stdlib only"
    payload = json.dumps(out, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
    print("source_sha256=" + hashlib.sha256(SOURCE).hexdigest())
    print(payload)
    print("payload_sha256=" + hashlib.sha256(payload.encode("ascii")).hexdigest())
    print("PASS: CLEAN MERGED BOUNDS VERIFIED")


if __name__ == "__main__":
    main()
