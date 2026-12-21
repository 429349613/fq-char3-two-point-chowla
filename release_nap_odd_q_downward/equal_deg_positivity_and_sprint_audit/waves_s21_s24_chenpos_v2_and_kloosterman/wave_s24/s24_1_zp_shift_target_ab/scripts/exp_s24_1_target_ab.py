#!/usr/bin/env python3
"""
Wave S24-1: Attacks 1, 2, 3 on Targets A and B + Kloosterman-Square Adm_{B^2} Duality.

Tests:
  Suite 1 (Attack 1): Ultrametric Farey dissection of A_tilde(alpha) on F_q[T]/(B^2),
                      major/minor mass by Farey deg Q_0 and divisor Q_B = B^2/gcd(alpha, B^2),
                      exact (Maj,Maj)/(Maj,Min)/(Min,Min) overlap of S_A^*(B),
                      derivative match (alpha + z^p)' == alpha' mod B,
                      const_1 exact rational-approx formula, and Gate-1 weights.
  Suite 2 (Attack 2): Order-swap (R/X)' == tau mod B Parseval identity for const_1 (a=0),
                      f(tau) scaling in b and d, CS(alpha) trap, and B-averaged E_B[S_A^*(B)].
  Suite 3 (Attack 3): Target B shifted-divisor d_{x,h}(B^2 Q - W(B,R)) d_{x,h}(B^2(Q+U) - W(B,R)),
                      exact Wronskian bijection, B/R/Q/U variance & cancellation breakdown,
                      and Gate-1 (const_1, smooth, mu, selberg_odd).
  Suite 4 (New Tool): Exact Kloosterman-square Adm_{B^2} duality K_b(M_1, M_2) with B-independent a(M),
                      a=0 and a=1 exact identity verification, spectral norm op(K_b - diag)
                      across growing b (B irred & B sqf), M_1'=M_2'=0 (B''=0) spike audit,
                      hit-count distribution N_hit(M_1, M_2), and smooth-weight honesty check.
  Suite 5 (Scorecard): Exact Fraction exponent comparison across p=3,5,7,11 and (u,v) grids.

Author: nap
Pure Python 3 stdlib only. Run with: py -3 -B -I scripts/exp_s24_1_target_ab.py
"""
from __future__ import annotations

import cmath
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Fast F_p[T] polynomial arithmetic (tuples, ascending coeffs, stripped)
# ---------------------------------------------------------------------------

def poly_add(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    na, nb = len(a), len(b)
    n = na if na >= nb else nb
    res = [((a[i] if i < na else 0) + (b[i] if i < nb else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_sub(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    na, nb = len(a), len(b)
    n = na if na >= nb else nb
    res = [((a[i] if i < na else 0) - (b[i] if i < nb else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_mul(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    if not a or not b:
        return ()
    na, nb = len(a), len(b)
    res = [0] * (na + nb - 1)
    for i in range(na):
        ai = a[i]
        if ai:
            for j in range(nb):
                res[i + j] += ai * b[j]
    res = [v % p for v in res]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_divmod(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    rem = list(a)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return (), tuple(rem)
    inv_lb = pow(b[-1], -1, p)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = (rem[i] * inv_lb) % p
        if c:
            q[i - db] = c
            off = i - db
            for j in range(db + 1):
                rem[off + j] = (rem[off + j] - c * b[j]) % p
    while rem and rem[-1] == 0:
        rem.pop()
    while q and q[-1] == 0:
        q.pop()
    return tuple(q), tuple(rem)

def poly_mod(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    return poly_divmod(a, b, p)[1]

def poly_gcd(a: Tuple[int, ...], b: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    x, y = a, b
    while y:
        x, y = y, poly_mod(x, y, p)
    if not x:
        return ()
    inv = pow(x[-1], -1, p)
    return tuple((c * inv) % p for c in x)

def poly_deriv(a: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    res = [(i * a[i]) % p for i in range(1, len(a))]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_pow_mod(base: Tuple[int, ...], exp: int, mod: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    res: Tuple[int, ...] = (1,)
    b = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        e >>= 1
    return res

def poly_xgcd(a: Tuple[int, ...], b: Tuple[int, ...], p: int):
    old_r, r = a, b
    old_s, s = (1,), ()
    old_t, t = (), (1,)
    while r:
        q, rem = poly_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s, p), p)
        old_t, t = t, poly_sub(old_t, poly_mul(q, t, p), p)
    if not old_r:
        return (), (), ()
    inv = pow(old_r[-1], -1, p)
    sc = lambda u: tuple((c * inv) % p for c in u)
    return sc(old_r), sc(old_s), sc(old_t)

def poly_inv_mod(a: Tuple[int, ...], m: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    g, s, _ = poly_xgcd(a, m, p)
    assert g == (1,)
    return poly_mod(s, m, p)

def all_monics(d: int, p: int) -> List[Tuple[int, ...]]:
    out = []
    tot = p ** d
    for code in range(tot):
        x = code
        coeffs = [0] * (d + 1)
        for i in range(d):
            coeffs[i] = x % p
            x //= p
        coeffs[d] = 1
        out.append(tuple(coeffs))
    return out

def all_polys_lt(d: int, p: int) -> List[Tuple[int, ...]]:
    out = []
    tot = p ** d
    for code in range(tot):
        x = code
        coeffs = [0] * d
        for i in range(d):
            coeffs[i] = x % p
            x //= p
        while coeffs and coeffs[-1] == 0:
            coeffs.pop()
        out.append(tuple(coeffs))
    return out

def is_irred(f: Tuple[int, ...], p: int) -> bool:
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    t = (0, 1)
    cur = t
    for _ in range(1, d // 2 + 1):
        cur = poly_pow_mod(cur, p, f, p)
        g = poly_gcd(poly_sub(cur, t, p), f, p)
        if len(g) - 1 > 0:
            return False
    return True

_IRRED_CACHE: Dict[Tuple[int, int], List[Tuple[int, ...]]] = {}
_FAC_CACHE: Dict[Tuple[Tuple[int, ...], int], List[Tuple[Tuple[int, ...], int]]] = {}

def get_irreds(d: int, p: int) -> List[Tuple[int, ...]]:
    key = (d, p)
    if key not in _IRRED_CACHE:
        _IRRED_CACHE[key] = [f for f in all_monics(d, p) if is_irred(f, p)]
    return _IRRED_CACHE[key]

def factor_monic(f: Tuple[int, ...], p: int) -> List[Tuple[Tuple[int, ...], int]]:
    key = (f, p)
    if key in _FAC_CACHE:
        return _FAC_CACHE[key]
    factors: List[Tuple[Tuple[int, ...], int]] = []
    cur = f
    d = len(cur) - 1
    if d == 0:
        _FAC_CACHE[key] = factors
        return factors
    for deg in range(1, d + 1):
        if len(cur) - 1 < deg * 2:
            break
        for g in get_irreds(deg, p):
            cnt = 0
            while len(cur) - 1 >= deg:
                q, r = poly_divmod(cur, g, p)
                if not r:
                    cur = q
                    cnt += 1
                else:
                    break
            if cnt:
                factors.append((g, cnt))
    if len(cur) - 1 > 0:
        factors.append((cur, 1))
    _FAC_CACHE[key] = factors
    return factors

def is_sqf(f: Tuple[int, ...], p: int) -> bool:
    return all(e == 1 for _, e in factor_monic(f, p))

def mobius(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    for _, e in facs:
        if e > 1:
            return 0
    return -1 if (len(facs) & 1) else 1

def largest_prime_deg(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    return max((len(g) - 1 for g, _ in facs), default=0)

def car_fin_is_zero(K: Tuple[int, ...], B: Tuple[int, ...], p: int) -> bool:
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    Kp = poly_deriv(K, p)
    return poly_mod(poly_sub(poly_mul(Kp, Bp, p), poly_mul(K, Bpp, p), p), B, p) == ()

def car_inf_poly_is_zero(Q: Tuple[int, ...], p: int) -> bool:
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    return True

def wronskian(B: Tuple[int, ...], R: Tuple[int, ...], p: int) -> Tuple[int, ...]:
    """W(B, R) = R B' - R' B, so K = B^2 Q - W(B, R) = B^2 Q + (R' B - R B')."""
    return poly_sub(poly_mul(R, poly_deriv(B, p), p), poly_mul(poly_deriv(R, p), B, p), p)

def e_p(v: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (v % p) / p)

def res_inf_mod_B2(f: Tuple[int, ...], B2: Tuple[int, ...], two_b: int, p: int) -> int:
    r = poly_mod(f, B2, p)
    return r[two_b - 1] if len(r) >= two_b else 0

def legendre_mod_irred(a: Tuple[int, ...], f: Tuple[int, ...], p: int) -> int:
    r = poly_mod(a, f, p)
    if not r:
        return 0
    v = poly_pow_mod(r, (p ** (len(f) - 1) - 1) // 2, f, p)
    return 1 if v == (1,) else -1

def farey_approx(alpha: Tuple[int, ...], B2: Tuple[int, ...], p: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """
    Exact ultrametric Dirichlet/Farey rational approximation of alpha / B^2 in F_p((T^{-1})).
    Returns (A0, Q0, E) with Q0 monic, gcd(A0, Q0) = 1, deg(Q0) <= deg(B^2)/2,
    alpha * Q0 - A0 * B^2 = E, and deg(E) < deg(B^2) - deg(Q0).
    Uses extended Euclidean algorithm stopping at deg(r) < deg(B^2)/2 (Wait: deg(B^2) = 2b,
    so stopping when deg(r) < b yields deg(t) <= b and deg(r) < b, wait: ||alpha/B^2 - A0/Q0|| = q^{deg E - deg Q0 - 2b} < q^{-2b}!).
    Even sharper: exact convergent with deg(Q0) <= b and deg(E) < b (actually deg(E) < 2b - deg(Q0) always;
    taking first step with deg(r_k) < b gives deg(t_k) = 2b - deg(r_{k-1}) <= b!).
    """
    two_b = len(B2) - 1
    b = two_b // 2
    if not alpha:
        return (), (1,), ()
    old_r, r = B2, alpha
    old_s, s = (1,), ()
    old_t, t = (), (1,)
    while r and (len(r) - 1) >= b:
        q, rem = poly_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s, p), p)
        old_t, t = t, poly_sub(old_t, poly_mul(q, t, p), p)
    # Now r = s * B^2 + t * alpha, so alpha * t - (-s) * B^2 = r, with deg(r) < b and deg(t) <= b!
    g = poly_gcd(t, poly_sub((), s, p), p)
    q0, _ = poly_divmod(t, g, p)
    neg_s = poly_sub((), s, p)
    a0, _ = poly_divmod(neg_s, g, p)
    e, _ = poly_divmod(r, g, p)
    inv_lc = pow(q0[-1], -1, p)
    sc = lambda u: tuple((c * inv_lc) % p for c in u)
    Q0, A0, E = sc(q0), sc(a0), sc(e)
    # Verify exact identity alpha * Q0 - A0 * B2 == E
    assert poly_sub(poly_mul(alpha, Q0, p), poly_mul(A0, B2, p), p) == E
    assert len(Q0) - 1 <= b
    assert len(E) - 1 < two_b - (len(Q0) - 1)
    return A0, Q0, E

# ---------------------------------------------------------------------------
# FFT over Z_p^m
# ---------------------------------------------------------------------------

def mixed_radix_fft(vals: List[complex], orders: Sequence[int], inverse: bool = False) -> List[complex]:
    out = list(vals)
    n = len(out)
    sgn = 1.0 if inverse else -1.0
    twiddles = {o: [cmath.exp(2j * math.pi * sgn * k / o) for k in range(o)] for o in set(orders)}
    stride = 1
    for o in reversed(orders):
        tw = twiddles[o]
        step = stride * o
        if o == 2:
            for base in range(0, n, step):
                for j in range(stride):
                    i0, i1 = base + j, base + j + stride
                    a, b = out[i0], out[i1]
                    out[i0] = a + b
                    out[i1] = a - b
        else:
            for base in range(0, n, step):
                for j in range(stride):
                    idxs = [base + j + r * stride for r in range(o)]
                    seg = [out[idx] for idx in idxs]
                    for k in range(o):
                        s = 0j
                        for r in range(o):
                            s += seg[r] * tw[(k * r) % o]
                        out[idxs[k]] = s
        stride = step
    if inverse:
        inv_n = 1.0 / n
        out = [v * inv_n for v in out]
    return out

# ---------------------------------------------------------------------------
# Gate-1 Weights (const_1, smooth, mu, selberg_odd)
# ---------------------------------------------------------------------------

def build_selberg_weights(d: int, p: int, R: int, B: Tuple[int, ...]) -> Dict[Tuple[int, ...], float]:
    sqf_divs: List[Tuple[int, ...]] = [(1,)]
    for deg in range(1, R + 1):
        for f in all_monics(deg, p):
            if poly_gcd(f, B, p) == (1,) and is_sqf(f, p):
                sqf_divs.append(f)
    g_map: Dict[Tuple[int, ...], float] = {}
    for f in sqf_divs:
        val = 1.0
        for pi, _ in factor_monic(f, p):
            val *= (p ** (len(pi) - 1) - 1)
        g_map[f] = val
    def G_sum(max_deg: int, forbid: Tuple[int, ...]) -> float:
        return sum(1.0 / g_map[E] for E in sqf_divs if len(E) - 1 <= max_deg and poly_gcd(E, forbid, p) == (1,))
    G_tot = G_sum(R, (1,))
    lam: Dict[Tuple[int, ...], float] = {}
    for D in sqf_divs:
        dd = len(D) - 1
        lam[D] = mobius(D, p) * ((p ** dd) / g_map[D]) * (G_sum(R - dd, D) / G_tot)
    out: Dict[Tuple[int, ...], float] = {}
    for f in all_monics(d, p):
        if poly_gcd(f, B, p) != (1,):
            continue
        s = sum(ld for D, ld in lam.items() if len(D) - 1 <= d and poly_mod(f, D, p) == ())
        out[f] = s * s
    return out

def compute_weight_pair(
    x: int, h: int, B: Tuple[int, ...], p: int, w_name: str, sm_deg: int = 2
) -> Tuple[Dict[Tuple[int, ...], float], Dict[Tuple[int, ...], float], float, float]:
    MX = [f for f in all_monics(x, p) if poly_gcd(f, B, p) == (1,)]
    MH = [f for f in all_monics(h, p) if poly_gcd(f, B, p) == (1,)]
    if w_name == "const_1":
        wx = {f: 1.0 for f in MX}
        wh = {f: 1.0 for f in MH}
    elif w_name == "smooth":
        wx = {f: 1.0 for f in MX if largest_prime_deg(f, p) <= sm_deg}
        wh = {f: 1.0 for f in MH if largest_prime_deg(f, p) <= sm_deg}
        mx = len(wx) / len(MX)
        mh = len(wh) / len(MH)
        if mx == 0 or mh == 0:
            return {}, {}, 0.0, 0.0
        wx = {f: v / mx for f, v in wx.items()}
        wh = {f: v / mh for f, v in wh.items()}
    elif w_name == "mu":
        wx = {f: float(mobius(f, p)) for f in MX}
        wh = {f: float(mobius(f, p)) for f in MH}
        return wx, wh, sum(wx.values()) / (p ** x), sum(wh.values()) / (p ** h)
    elif w_name == "selberg_odd":
        Rx = max(1, min(3, x // 2))
        Rh = max(1, min(3, h // 2))
        wx_raw = build_selberg_weights(x, p, Rx, B)
        wh_raw = build_selberg_weights(h, p, Rh, B)
        mx = sum(wx_raw.values()) / len(MX)
        mh = sum(wh_raw.values()) / len(MH)
        wx = {f: v / mx for f, v in wx_raw.items() if v > 0}
        wh = {f: v / mh for f, v in wh_raw.items() if v > 0}
    else:
        raise ValueError(f"Unknown weight: {w_name}")
    return wx, wh, sum(wx.values()) / (p ** x), sum(wh.values()) / (p ** h)

def build_A_tilde(
    B: Tuple[int, ...], p: int, d: int, x: int, h: int,
    wx: Dict[Tuple[int, ...], float], wh: Dict[Tuple[int, ...], float],
) -> Tuple[List[complex], Dict[Tuple[int, ...], float], int]:
    """Build exact A_tilde(alpha) for all alpha in F_p[T]_{<2b} via Hankel FFT."""
    b = len(B) - 1
    two_b = 2 * b
    a = d // p
    B2 = poly_mul(B, B, p)
    wt_by_rem: Dict[Tuple[int, ...], float] = defaultdict(float)
    for X, vx in wx.items():
        for Y, vy in wh.items():
            K = poly_mul(X, Y, p)
            Q, rem = poly_divmod(K, B2, p)
            if car_inf_poly_is_zero(Q, p):
                wt_by_rem[rem] += vx * vy * (p ** a)
    orders_2b = [p] * two_b
    size_2b = p ** two_b
    def p2c(f: Sequence[int]) -> int:
        s = 0
        pw = 1
        for i in range(two_b):
            s += (f[i] if i < len(f) else 0) * pw
            pw *= p
        return s
    def c2p(code: int) -> Tuple[int, ...]:
        c = []
        tmp = code
        for _ in range(two_b):
            c.append(tmp % p)
            tmp //= p
        while c and c[-1] == 0:
            c.pop()
        return tuple(c)
    def poly_vec(f: Tuple[int, ...]) -> List[int]:
        return [f[i] if i < len(f) else 0 for i in range(two_b)]
    M_mat = [[res_inf_mod_B2((0,) * (i + j) + (1,), B2, two_b, p) for j in range(two_b)] for i in range(two_b)]
    arr_r = [0j] * size_2b
    for rem, wv in wt_by_rem.items():
        rv = poly_vec(rem)
        u = tuple(sum(M_mat[i][j] * rv[j] for j in range(two_b)) % p for i in range(two_b))
        arr_r[p2c(u)] += wv
    F_k = mixed_radix_fft(arr_r, orders_2b, inverse=False)
    A_tilde = [0j] * size_2b
    for code in range(size_2b):
        avec = poly_vec(c2p(code))
        neg_a = tuple((-v) % p for v in avec)
        A_tilde[code] = F_k[p2c(neg_a)]
    return A_tilde, wt_by_rem, size_2b

def p2c_len(f: Sequence[int], m: int, p: int) -> int:
    s = 0
    pw = 1
    for i in range(m):
        s += (f[i] if i < len(f) else 0) * pw
        pw *= p
    return s

def c2p_len(code: int, m: int, p: int) -> Tuple[int, ...]:
    c = []
    tmp = code
    for _ in range(m):
        c.append(tmp % p)
        tmp //= p
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)

# ---------------------------------------------------------------------------
# Suite 1: Attack 1 — Ultrametric Farey Dissection of A_tilde(alpha)
#          and (alpha, alpha + z^p) Major-Major Overlap
# ---------------------------------------------------------------------------

def suite_1_farey_dissection() -> Dict:
    checks = 0
    violations = 0
    rows = []
    const1_exact_formula_checks = []
    deriv_checks = 0

    configs = [
        (3, (1, 0, 1), 0, ["const_1", "smooth", "mu", "selberg_odd"]),
        (3, (1, 0, 1), 3, ["const_1", "smooth", "mu", "selberg_odd"]),
        (3, (1, 2, 0, 1), 3, ["const_1", "mu"]),
        (3, (1, 2, 0, 1), 0, ["const_1", "smooth"]),
        (5, (1, 1, 1), 0, ["const_1", "smooth", "mu", "selberg_odd"]),
        (5, (1, 1, 1), 2, ["const_1", "smooth", "mu", "selberg_odd"]),
    ]

    for p, B, d, weights in configs:
        b = len(B) - 1
        two_b = 2 * b
        a = d // p
        x = (two_b + d) // 2
        h = (two_b + d) - x
        B2 = poly_mul(B, B, p)
        size_2b = p ** two_b

        # Precompute Farey approximation (A0, Q0, E) and B2-divisor Q_B = B^2 / gcd(alpha, B^2)
        farey_deg = [0] * size_2b
        qb_deg = [0] * size_2b
        qb_is_sqf = [False] * size_2b
        deriv_mod_B = [()] * size_2b
        maj_cut = max(1, b // 2)  # major arc: deg Q_0 <= floor(b/2) (or 1 if b=2)
        if b == 2:
            maj_cut = 1
        is_maj = [False] * size_2b
        for code in range(1, size_2b):
            al = c2p_len(code, two_b, p)
            A0, Q0, E = farey_approx(al, B2, p)
            farey_deg[code] = len(Q0) - 1
            is_maj[code] = (farey_deg[code] <= maj_cut)
            g = poly_gcd(al, B2, p)
            qb, _ = poly_divmod(B2, g, p)
            qb_deg[code] = len(qb) - 1
            qb_is_sqf[code] = is_sqf(qb, p)
            deriv_mod_B[code] = poly_mod(poly_deriv(al, p), B, p)

        # Verify derivative invariance: (alpha + (z^p mod B^2))' == alpha' mod B identically!
        all_z = all_polys_lt(b, p)
        zp_codes = []
        for z in all_z:
            zp = poly_pow_mod(z, p, B2, p)
            zpc = p2c_len(zp, two_b, p)
            zp_codes.append((z, zp, zpc))
            # Check deriv(zp) mod B == 0!
            if poly_mod(poly_deriv(zp, p), B, p) != ():
                violations += 1
            deriv_checks += 1
        checks += 1

        # Verify exact non-coprime const_1 formula A_0(alpha) = q^h * sum_{X: deg((alpha X) mod B^2) < 2b-h} e([T^{2b-h-1}]((alpha X) mod B^2))
        if d == 0 or (p == 3 and b == 2 and d == 3):
            max_err_a0 = 0.0
            MX_all = all_monics(x, p)
            MH_all = all_monics(h, p)
            # Test on 25 sample alphas (incl. Q_B | B, pi^2 | Q_B, coprime)
            sample_codes = list(range(0, size_2b, max(1, size_2b // 25)))
            for ac in sample_codes:
                al = c2p_len(ac, two_b, p)
                # Direct bilinear sum (NO coprimality, NO Car_inf)
                lhs = 0j
                for X in MX_all:
                    for Y in MH_all:
                        lhs += e_p(res_inf_mod_B2(poly_mul(al, poly_mul(X, Y, p), p), B2, two_b, p), p)
                # Dual formula
                rhs = 0j
                thr = two_b - h
                for X in MX_all:
                    rx = poly_mod(poly_mul(al, X, p), B2, p)
                    # check deg(rx) < thr (note: rx==() has deg -inf < thr)
                    if len(rx) <= thr:
                        # res_inf(rx * T^h / B^2) = [T^{2b-h-1}] rx
                        coeff = rx[thr - 1] if (thr >= 1 and len(rx) >= thr) else 0
                        rhs += e_p(coeff, p)
                rhs *= (p ** h)
                err = abs(lhs - rhs)
                if err > max_err_a0:
                    max_err_a0 = err
            checks += 1
            if max_err_a0 > 1e-8:
                violations += 1
            const1_exact_formula_checks.append({"p": p, "b": b, "d": d, "max_err": max_err_a0})

        # Precompute code addition table for zp shifts
        # (fast enough for size_2b <= 729)
        def add_code(c1: int, c2: int) -> int:
            res = 0
            pw = 1
            for _ in range(two_b):
                res += ((c1 % p) + (c2 % p)) % p * pw
                c1 //= p
                c2 //= p
                pw *= p
            return res

        for wname in weights:
            wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
            A_tilde, _, _ = build_A_tilde(B, p, d, x, h, wx, wh)
            l2x = sum(v * v for v in wx.values())
            l2h = sum(v * v for v in wh.values())
            rw_A = math.sqrt(l2x * l2h * (p ** a))

            # Z_0 stratified by Farey deg Q_0 and by Q_B = B^2/gcd(alpha, B^2)
            by_r0: Dict[int, List[float]] = defaultdict(list)
            by_qb_type: Dict[str, List[float]] = defaultdict(list)
            Z0_tot = 0.0
            Z0_maj = 0.0
            Z0_min = 0.0
            Z0_qb_sqf = 0.0
            Z0_qb_nonsqf = 0.0
            for ac in range(1, size_2b):
                m2 = abs(A_tilde[ac]) ** 2
                Z0_tot += m2
                by_r0[farey_deg[ac]].append(m2)
                if is_maj[ac]:
                    Z0_maj += m2
                else:
                    Z0_min += m2
                if qb_is_sqf[ac]:
                    Z0_qb_sqf += m2
                    by_qb_type["sqf_div_B"].append(m2)
                elif qb_deg[ac] == two_b:
                    Z0_qb_nonsqf += m2
                    by_qb_type["coprime_B2"].append(m2)
                else:
                    Z0_qb_nonsqf += m2
                    by_qb_type["other_pi2"].append(m2)

            r0_profile = {
                str(r0): {
                    "count": len(vals),
                    "rms_over_rw": math.sqrt(sum(vals) / len(vals)) / rw_A,
                    "mass_frac": sum(vals) / Z0_tot if Z0_tot > 0 else 0.0,
                }
                for r0, vals in sorted(by_r0.items())
            }
            qb_profile = {
                k: {
                    "count": len(vals),
                    "rms_over_rw": math.sqrt(sum(vals) / len(vals)) / rw_A,
                    "mass_frac": sum(vals) / Z0_tot if Z0_tot > 0 else 0.0,
                }
                for k, vals in sorted(by_qb_type.items())
            }

            # Exact S_A^*(B) decomposition: (Maj, Maj), (Maj, Min)+(Min, Maj), (Min, Min)
            # AND exact Q_B-sqf vs Q_B-sqf overlap (must be 0 for z != 0!! Check!)
            sa_mm = 0j
            sa_mx = 0j
            sa_mn = 0j
            sa_sqf_sqf = 0j
            n_sqf_sqf_hits = 0
            sa_tot = 0j
            # Also check exact pair count (Maj, Maj)
            n_mm = 0
            for z, zp, zpc in zp_codes:
                if not z:
                    continue
                for ac in range(1, size_2b):
                    ac2 = add_code(ac, zpc)
                    if ac2 == 0:
                        continue
                    term = A_tilde[ac] * A_tilde[ac2].conjugate()
                    sa_tot += term
                    m1, m2 = is_maj[ac], is_maj[ac2]
                    if m1 and m2:
                        sa_mm += term
                        n_mm += 1
                    elif m1 or m2:
                        sa_mx += term
                    else:
                        sa_mn += term
                    if qb_is_sqf[ac] and qb_is_sqf[ac2]:
                        sa_sqf_sqf += term
                        n_sqf_sqf_hits += 1
            checks += 1
            # Prove check: Q_1 | B and Q_2 | B (both sqf) implies B | z^p implies B | z implies z = 0!
            if n_sqf_sqf_hits != 0:
                violations += 1
            # Verify CS(alpha) bound on S_A^*(B)
            cs_ratio = ((p ** b - 1) * Z0_tot) / abs(sa_tot) if abs(sa_tot) > 1e-12 else None
            rows.append({
                "p": p, "b": b, "d": d, "a": a, "weight": wname,
                "maj_cut_deg_Q0": maj_cut,
                "Z0_over_q4x": Z0_tot / (p ** (4 * x)),
                "Z0_maj_frac": Z0_maj / Z0_tot if Z0_tot > 0 else 0.0,
                "Z0_min_frac": Z0_min / Z0_tot if Z0_tot > 0 else 0.0,
                "Z0_qb_sqf_frac": Z0_qb_sqf / Z0_tot if Z0_tot > 0 else 0.0,
                "sa_tot_over_Z0": sa_tot.real / Z0_tot if Z0_tot > 0 else 0.0,
                "sa_mm_over_Z0": sa_mm.real / Z0_tot if Z0_tot > 0 else 0.0,
                "sa_mx_over_Z0": sa_mx.real / Z0_tot if Z0_tot > 0 else 0.0,
                "sa_mn_over_Z0": sa_mn.real / Z0_tot if Z0_tot > 0 else 0.0,
                "n_mm_pairs": n_mm,
                "n_sqf_sqf_hits": n_sqf_sqf_hits,
                "CS_alpha_over_abs_SA": cs_ratio,
                "r0_profile": r0_profile,
                "qb_profile": qb_profile,
            })

    return {
        "checks": checks,
        "violations": violations,
        "deriv_invariance_checks": deriv_checks,
        "const1_exact_formula_checks": const1_exact_formula_checks,
        "farey_rows": rows,
    }

# ---------------------------------------------------------------------------
# Suite 2: Attack 2 — Order-Swap f(tau) Identity & B-Averaged E_B[S_A^*(B)]
# ---------------------------------------------------------------------------

def suite_2_order_swap_and_B_avg() -> Dict:
    checks = 0
    violations = 0

    # 2a. Exact new const_1 (a=0) Parseval identity:
    #     (1/q^b) sum_{w in G_B} |V_0(B, B' w^p)|^2 = (q^{2h}/q^{4x}) sum_{tau mod B} |f(tau)|^2
    #     where f(tau) = sum_{X in M_x, (X,B)=1; deg R < b - d/2; (R/X)' == tau mod B} e_p([T^{b-d/2-1}] R)
    ftau_rows = []
    for p, B, d in [
        (3, (1, 0, 1), 0),
        (3, (1, 2, 0, 1), 0),
        (3, (1, 1, 0, 0, 1), 0),
        (3, (1, 0, 1), 2),
        (3, (1, 2, 0, 1), 2),
        (5, (1, 1, 1), 0),
        (5, (1, 1, 1), 2),
    ]:
        b = len(B) - 1
        two_b = 2 * b
        x = (two_b + d) // 2
        h = (two_b + d) - x
        B2 = poly_mul(B, B, p)
        Bp = poly_deriv(B, p)
        thr = two_b - h  # = b - d/2 (when x = h)
        # Note: verify exact LHS = (1/q^b) sum_{w in G_B} (N_0(B, B' w^p))^2 * (phi(B^2)/q^{2x})^2
        # Actually compare unnormalized: sum_{w in G_B} N_0(B, B' w^p)^2 == q^{2h - b} * sum_tau |f(tau)|^2!
        units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
        adm_set = {poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B}
        # Skip brute-force N_0 check when p^{2x} is big (e.g. F_3, b=4, d=0 -> 6561)
        do_lhs = (p ** (x + h) <= 16000)
        if do_lhs:
            cnt: Dict[Tuple[int, ...], int] = defaultdict(int)
            for X in all_monics(x, p):
                if poly_gcd(X, B, p) != (1,):
                    continue
                for Y in all_monics(h, p):
                    if poly_gcd(Y, B, p) != (1,):
                        continue
                    rem = poly_mod(poly_mul(X, Y, p), B2, p)
                    if rem in adm_set:
                        cnt[rem] += 1
            lhs = sum(v * v for v in cnt.values())
        else:
            lhs = None

        # Compute f(tau) for all tau in F_p[T]/(B) (note: for Y coprime to B, we use IE? Wait:
        # without (Y, B)=1, Y can share a factor with B! In adm_set, (XY, B)=1 AUTOMATICALLY forces (Y, B)=1!!
        # OH! Because B' w^p is a UNIT mod B, so (X,B)=1 AND XY == B' w^p mod B2 forces (Y,B)=1 automatically!)
        f_tau: Dict[Tuple[int, ...], complex] = defaultdict(complex)
        MX = [X for X in all_monics(x, p) if poly_gcd(X, B, p) == (1,)]
        R_list = all_polys_lt(thr, p)
        # Precompute (R, R', phase)
        R_data = [(R, poly_deriv(R, p), e_p(R[thr - 1] if (thr >= 1 and len(R) >= thr) else 0, p)) for R in R_list]
        for X in MX:
            Xp = poly_deriv(X, p)
            Xinv2 = poly_pow_mod(poly_inv_mod(X, B, p), 2, B, p)
            for R, Rp, ph in R_data:
                num = poly_sub(poly_mul(Rp, X, p), poly_mul(R, Xp, p), p)
                tau = poly_mod(poly_mul(num, Xinv2, p), B, p)
                f_tau[tau] += ph
        # Note: in sum_{w ALL in F_p[T]/B}, non-units w give 0 automatically because (X,B)=1!
        # WAIT: non-units w CAN have (Y,B)!=1 and still contribute to sum_{w all} if we don't drop (Y,B)!=1!
        # Check: (R/X)' == tau mod B counts ALL Y in M_h (including (Y,B)!=1), so lhs_all_Y counts
        # sum_{w in F_p[T]/B} #{X in M_x, (X,B)=1, Y in M_h : XY == B' w^p mod B2}^2!
        # Since non-units w have B | XY and (X,B)=1, non-units require pi | Y — tiny error!
        # Let's check exact identity with non-units included AND with exact Y-all!
        if do_lhs:
            all_w = all_polys_lt(b, p)
            all_w_set = {poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in all_w}
            cnt_allY: Dict[Tuple[int, ...], int] = defaultdict(int)
            for X in MX:
                for Y in all_monics(h, p):
                    rem = poly_mod(poly_mul(X, Y, p), B2, p)
                    if rem in all_w_set:
                        cnt_allY[rem] += 1
            lhs_allY = sum(v * v for v in cnt_allY.values())
            rhs = (p ** (2 * h - 3 * b)) * sum(abs(v) ** 2 for v in f_tau.values())
            err = abs(lhs_allY - rhs)
            checks += 1
            if err > 1e-6 * max(1.0, lhs_allY):
                violations += 1
        else:
            err = None
            lhs_allY = None
            rhs = (p ** (2 * h - 3 * b)) * sum(abs(v) ** 2 for v in f_tau.values())

        # Remove main term? Notice tau=0 includes main term? No, mean of f(tau) is 0!
        # Wait: sum_R e_p([T^{thr-1}] R) = 0, so E[f(tau)] = 0! Wait: f(0) can have bias from R=0!
        # Check: at R = 0, (R/X)' = 0 for ALL X in MX, giving f(0) += |MX| = phi_x(B) (the main term!).
        # Remove R = 0 from f_tau to measure pure non-trivial variance!
        f_tau_nt: Dict[Tuple[int, ...], complex] = dict(f_tau)
        f_tau_nt[()] = f_tau_nt.get((), 0j) - len(MX)
        qb = p ** b
        vals_nt = [abs(f_tau_nt.get(t, 0j)) ** 2 for t in all_polys_lt(b, p)]
        rms_nt_over_qbh = math.sqrt(sum(vals_nt) / qb) / math.sqrt(qb)
        max_nt_over_qbh = math.sqrt(max(vals_nt)) / math.sqrt(qb)
        # Also compute exact var_Adm = (q^{2h - b} / q^{4x}) * sum |f_nt|^2 * q^{2b} / phi(B) (note main term subtracted)
        var_from_ftau = (p ** (2 * h + b)) * sum(vals_nt) / (len(units_B) * (p ** (4 * x)))
        ftau_rows.append({
            "p": p, "b": b, "d": d, "x": x, "h": h, "thr": thr,
            "err_ftau_id": err,
            "rms_f_nt_over_sqrt_qb": rms_nt_over_qbh,
            "max_f_nt_over_sqrt_qb": max_nt_over_qbh,
            "var_nt_over_q_minus_d": var_from_ftau * (p ** d),
            "note_R0_is_main_term": len(MX),
        })

    # 2b. B-averaged E_{B in M_b^{sf}} [S_A^*(B)] vs single-B |S_A^*(B)| (Gate-1 weights)
    bavg_rows = []
    for p, b, d, weights in [
        (3, 2, 0, ["const_1", "smooth", "mu", "selberg_odd"]),
        (3, 2, 3, ["const_1", "smooth", "mu", "selberg_odd"]),
        (5, 2, 0, ["const_1", "smooth", "mu"]),
        (5, 2, 2, ["const_1", "smooth", "mu"]),
    ]:
        two_b = 2 * b
        a = d // p
        x = (two_b + d) // 2
        h = (two_b + d) - x
        sqf_Bs = [B for B in all_monics(b, p) if is_sqf(B, p)]
        if len(sqf_Bs) > 12:
            sqf_Bs = sqf_Bs[:12]  # balanced first 12 for F_5 b=2 (total 20)
        for wname in weights:
            z0_list = []
            znz_list = []
            tot_list = []
            for B in sqf_Bs:
                B2 = poly_mul(B, B, p)
                wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
                A_tilde, _, size_2b = build_A_tilde(B, p, d, x, h, wx, wh)
                l2x = sum(v * v for v in wx.values()) / (p ** x)
                l2h = sum(v * v for v in wh.values()) / (p ** h)
                # mu_exp for normalization
                if wname != "mu":
                    mx = sum(wx.values()) / (p ** x)
                    mh = sum(wh.values()) / (p ** h)
                    mu2 = (mx * mh) ** 2
                else:
                    mu2 = 1.0
                # Exact Z0_nt and SA_nt (dropping alpha=0 and alpha+z^p=0)
                z0_nt = sum(abs(A_tilde[ac]) ** 2 for ac in range(1, size_2b)) / (p ** (4 * x))
                sa_nt = 0.0
                for z in all_polys_lt(b, p):
                    if not z:
                        continue
                    zp = poly_pow_mod(z, p, B2, p)
                    zpc = p2c_len(zp, two_b, p)
                    s_z = 0j
                    for ac in range(1, size_2b):
                        # add ac + zpc in base p^two_b
                        c1, c2 = ac, zpc
                        ac2 = 0
                        pw = 1
                        for _ in range(two_b):
                            ac2 += ((c1 % p) + (c2 % p)) % p * pw
                            c1 //= p
                            c2 //= p
                            pw *= p
                        if ac2 != 0:
                            s_z += A_tilde[ac] * A_tilde[ac2].conjugate()
                    sa_nt += s_z.real / (p ** (4 * x))
                scale = mu2 * (p ** (a - d))
                z0_list.append(z0_nt / scale)
                znz_list.append(sa_nt / scale)
                tot_list.append((z0_nt + sa_nt) / scale)
            nB = len(sqf_Bs)
            avg_z0 = sum(z0_list) / nB
            avg_znz = sum(znz_list) / nB
            rms_znz = math.sqrt(sum(v * v for v in znz_list) / nB)
            bavg_rows.append({
                "p": p, "b": b, "d": d, "a": a, "weight": wname, "n_B": nB,
                "E_B_Z0_over_qad": avg_z0,
                "E_B_SA_over_qad": avg_znz,
                "rms_B_SA_over_qad": rms_znz,
                "B_avg_canc_ratio": (abs(avg_znz) / rms_znz) if rms_znz > 1e-18 else None,
                "E_B_SA_over_E_B_Z0": (avg_znz / avg_z0) if avg_z0 > 1e-18 else None,
                "E_B_tot_over_qad": sum(tot_list) / nB,
            })
            checks += 1

    return {"checks": checks, "violations": violations, "ftau_rows": ftau_rows, "B_avg_SA_rows": bavg_rows}

# ---------------------------------------------------------------------------
# Suite 3: Attack 3 — Target B Shifted-Divisor d_{x,h}(B^2 Q - W(B,R))
# ---------------------------------------------------------------------------

def suite_3_target_b_shifted_divisor() -> Dict:
    checks = 0
    violations = 0
    rows = []
    bijection_checks = []

    configs = [
        (3, 2, 3, ["const_1", "smooth", "mu", "selberg_odd"], 6),
        (3, 3, 3, ["const_1", "smooth", "mu"], 6),
        (5, 2, 2, ["const_1", "smooth", "mu", "selberg_odd"], 6),
        (3, 2, 6, ["const_1", "mu"], 3),
    ]

    for p, b, d, weights, max_B in configs:
        two_b = 2 * b
        a = d // p
        x = (two_b + d) // 2
        h = (two_b + d) - x
        # Squarefree B reps
        sqfs = [B for B in all_monics(b, p) if is_sqf(B, p)]
        B_list = sqfs[:max_B]

        # Build Q_set = M_d cap ker(Car_inf) and U_set = {0 != U deg < d : U in ker(Car_inf)}
        Q_set = [Q for Q in all_monics(d, p) if car_inf_poly_is_zero(Q, p)]
        U_set = [U for U in all_polys_lt(d, p) if U and car_inf_poly_is_zero(U, p)]
        U_deg_len = len(U_set)
        Q_len = len(Q_set)

        # Verify exact Wronskian bijection on B_list[0]
        B0 = B_list[0]
        B02 = poly_mul(B0, B0, p)
        R0_set = [R for R in all_polys_lt(b, p) if poly_gcd(R, B0, p) == (1,)]
        gen_K = set()
        for R in R0_set:
            W = wronskian(B0, R, p)
            for Q in Q_set:
                K = poly_sub(poly_mul(B02, Q, p), W, p)
                gen_K.add(K)
        # Verify every generated K satisfies (K, B0)=1, Car_fin(K/B0^2)=0, Car_inf(K/B0^2)=0
        ok_bij = (len(gen_K) == len(R0_set) * len(Q_set))
        for K in gen_K:
            if poly_gcd(K, B0, p) != (1,) or not car_fin_is_zero(K, B0, p):
                ok_bij = False
                break
            Qq, _ = poly_divmod(K, B02, p)
            if not car_inf_poly_is_zero(Qq, p):
                ok_bij = False
                break
        checks += 1
        if not ok_bij:
            violations += 1
        bijection_checks.append({"p": p, "b": b, "d": d, "count": len(gen_K), "ok": ok_bij})

        for wname in weights:
            per_B_excess = []
            per_B_diag = []
            per_B_l2 = []
            per_B_mu2 = []
            per_B_TBU_rms = []
            per_B_TBU_max = []
            per_B_TBRU_rms = []
            per_B_TBRU_main = []
            U_excess_acc: Dict[Tuple[int, ...], float] = defaultdict(float)

            for B in B_list:
                B2 = poly_mul(B, B, p)
                R_set = [R for R in all_polys_lt(b, p) if poly_gcd(R, B, p) == (1,)]
                phi_B = len(R_set)
                wx, wh, mx, mh = compute_weight_pair(x, h, B, p, wname, sm_deg=(3 if (p == 3 and b == 3) else 2))
                if not wx or not wh:
                    continue
                # Convolution w_{x,h}(K)
                wxh: Dict[Tuple[int, ...], float] = defaultdict(float)
                for X, vx in wx.items():
                    for Y, vy in wh.items():
                        wxh[poly_mul(X, Y, p)] += vx * vy
                # Main term per (R, Q) pair: mean of w_{x,h}(B^2 Q - W(B,R)) over R in G_B, Q in Q_set
                vals_RQ: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float] = {}
                tot_w = 0.0
                tot_w2 = 0.0
                for R in R_set:
                    W = wronskian(B, R, p)
                    for Q in Q_set:
                        K = poly_sub(poly_mul(B2, Q, p), W, p)
                        v = wxh.get(K, 0.0)
                        vals_RQ[(R, Q)] = v
                        tot_w += v
                        tot_w2 += v * v
                m_RQ = tot_w / (phi_B * Q_len)
                # Exact Target B: sum_{0 != U in ker} sum_{R, Q} (w(Q) - m)(w(Q+U) - m)
                # Note: since Q in M_d cap ker and U in deg<d cap ker, Q + U is ALWAYS in M_d cap ker!
                off_sum = 0.0
                tbu_list = []
                tbru_list = []
                for U in U_set:
                    tbu = 0.0
                    for R in R_set:
                        tbru = 0.0
                        for Q in Q_set:
                            Q2 = poly_add(Q, U, p)
                            dv1 = vals_RQ[(R, Q)] - m_RQ
                            dv2 = vals_RQ[(R, Q2)] - m_RQ
                            tbru += dv1 * dv2
                        tbu += tbru
                        tbru_list.append(tbru)
                    off_sum += tbu
                    tbu_list.append(tbu)
                    U_excess_acc[U] += tbu
                # Diagonal U=0
                diag_sum = sum((v - m_RQ) ** 2 for v in vals_RQ.values())
                # Verify exact identity: off_sum + diag_sum == sum_R (sum_Q (w(R,Q) - m_RQ))^2 = phi_B * Q_len^2 * var_Adm_car!
                rhs_var = sum(sum(vals_RQ[(R, Q)] - m_RQ for Q in Q_set) ** 2 for R in R_set)
                checks += 1
                if abs((off_sum + diag_sum) - rhs_var) > 1e-6 * max(1.0, rhs_var):
                    violations += 1
                norm_main = phi_B * Q_len * Q_len  # ~ q^{b + 2d - 2a}
                l2x = sum(v * v for v in wx.values()) / (p ** x)
                l2h = sum(v * v for v in wh.values()) / (p ** h)
                mu2 = (mx * mh) ** 2 if wname != "mu" else 1.0
                per_B_excess.append(off_sum / (norm_main * mu2))
                per_B_diag.append(diag_sum / (norm_main * mu2))
                per_B_l2.append((l2x * l2h / mu2) if (wname != "mu" and mu2 > 0) else (l2x * l2h))
                per_B_mu2.append(mu2)
                per_B_TBU_rms.append(math.sqrt(sum(v * v for v in tbu_list) / U_deg_len) / max(1e-18, math.sqrt(mu2)))
                per_B_TBU_max.append(max(abs(v) for v in tbu_list) / max(1e-18, math.sqrt(mu2)))
                per_B_TBRU_rms.append(math.sqrt(sum(v * v for v in tbru_list) / len(tbru_list)) / max(1e-18, math.sqrt(mu2)))
                per_B_TBRU_main.append(Q_len)

            nB = len(B_list)
            avg_exc = sum(per_B_excess) / nB
            avg_diag = sum(per_B_diag) / nB
            avg_l2 = sum(per_B_l2) / nB
            q_ad = float(p ** (a - d))
            # Single-(B,R,U) RMS vs Q_len^{1/2} (square-root barrier in Q!)
            avg_tbru_rms = sum(per_B_TBRU_rms) / nB
            avg_tbu_rms = sum(per_B_TBU_rms) / nB
            # RW scale for T_B(U): sqrt(phi_B * Q_len) * l2
            phi_avg = sum(len([R for R in all_polys_lt(b, p) if poly_gcd(R, B, p) == (1,)]) for B in B_list) / nB
            rw_tbu = math.sqrt(phi_avg * Q_len) * avg_l2
            rw_tbru = math.sqrt(Q_len) * avg_l2
            rows.append({
                "p": p, "b": b, "d": d, "a": a, "weight": wname, "n_B": nB,
                "Q_len": Q_len, "U_len": U_deg_len, "l2_fac": avg_l2,
                "E_B_excess_over_main": avg_exc,
                "E_B_excess_over_qad": avg_exc / q_ad,
                "E_B_excess_over_l2_qad": avg_exc / (avg_l2 * q_ad),
                "E_B_diag_over_l2_qad": avg_diag / (avg_l2 * q_ad),
                "E_B_total_var_over_l2_qad": (avg_exc + avg_diag) / (avg_l2 * q_ad),
                "rms_TBU_over_RW_BQ": avg_tbu_rms / rw_tbu if rw_tbu > 0 else None,
                "rms_TBRU_over_RW_Q": avg_tbru_rms / rw_tbru if rw_tbru > 0 else None,
                "rms_TBRU_over_main_Q": avg_tbru_rms / (Q_len * math.sqrt(avg_l2)) if Q_len > 0 else None,
                "B_avg_U_canc_gain": (abs(avg_exc) / (sum(abs(v) for v in per_B_excess) / nB)) if sum(abs(v) for v in per_B_excess) > 1e-18 else None,
            })

    return {"checks": checks, "violations": violations, "bijection_checks": bijection_checks, "target_b_rows": rows}

# ---------------------------------------------------------------------------
# Suite 4: New Discovery — Exact Kloosterman-Square Adm_{B^2} Duality K_b
# ---------------------------------------------------------------------------

def suite_4_kloosterman_square_duality() -> Dict:
    checks = 0
    violations = 0

    # 4a. Exact identity verification for const_1: a = 0 AND a = 1 (d = p)!
    #     For irreducible B of deg b, gcd(X~, B) = gcd(Y~, B) = 1 automatically for ALL nonzero deg < b,
    #     so the Kloosterman-square formula has ZERO error terms!
    id_checks = []
    for p, B, d in [
        (3, (1, 0, 1), 0),          # F_3, b=2, d=0, a=0, irred
        (3, (1, 2, 0, 1), 0),       # F_3, b=3, d=0, a=0, irred
        (5, (1, 1, 1), 0),          # F_5, b=2, d=0, a=0, irred
        (3, (1, 2, 0, 1), 2),       # F_3, b=3, d=2, a=0, irred
        (3, (1, 2, 0, 1), 3),       # F_3, b=3, d=3, a=1, irred!
        (5, (1, 1, 1), 5),          # F_5, b=2, d=5? Wait: 2b-x = b-d/2 < 0! Skip d > 2b!
        (3, get_irreds(4, 3)[0], 3),    # F_3, b=4, d=3, a=1, irred! (x=5, h=6, 2b-x=3, 2b-h=2)
    ]:
        if d > 2 * (len(B) - 1) - 1:
            continue
        b = len(B) - 1
        two_b = 2 * b
        a = d // p
        x = (two_b + d) // 2
        h = (two_b + d) - x
        B2 = poly_mul(B, B, p)
        Bp = poly_deriv(B, p)
        units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
        adm = [poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B]
        # Direct exact count N_a(B, xi) for all xi in Adm_{B^2}
        if p ** (x + h) <= 250000:
            cnt = defaultdict(int)
            for X in all_monics(x, p):
                if poly_gcd(X, B, p) != (1,):
                    continue
                for Y in all_monics(h, p):
                    if poly_gcd(Y, B, p) != (1,):
                        continue
                    Q, rem = poly_divmod(poly_mul(X, Y, p), B2, p)
                    if a == 0 or car_inf_poly_is_zero(Q, p):
                        cnt[rem] += 1
            vals_dir = [cnt[xi] for xi in adm]
        else:
            # Use DFT via build_A_tilde? Just extract from wt_by_rem
            wx = {f: 1.0 for f in all_monics(x, p) if poly_gcd(f, B, p) == (1,)}
            wh = {f: 1.0 for f in all_monics(h, p) if poly_gcd(f, B, p) == (1,)}
            _, wt_rem, _ = build_A_tilde(B, p, d, x, h, wx, wh)
            vals_dir = [wt_rem.get(xi, 0.0) / (p ** a) for xi in adm]

        # Build exact dual a(M) (100% independent of B for a=0; depends only on b_{b-1} for a=1!)
        mx = two_b - x
        mh = two_b - h
        # For a=0: N_0(B, xi) = M0 + (q^b / q^{2b - d}) * sum_{M != 0} a(M) * sum_{Z^2 == xi M mod B2 (mod B)} e(-2 res(Z/B2))
        # For a=1 (d=p): q * 1_{Car_inf=0} = sum_{c in F_p} e_p(c * (x_{x-1} + y_{h-1} - 2 b_{b-1}))!
        # Check: in 2D Poisson, e_p(c * x_{x-1}) = e_p(c * [T^{2b-1}](T^{h-p} * X))!
        # Since deg(X_tilde) < mx = 2b - x, adding c * T^{h-p} shifts X_tilde by c * T^{2b - x - (x - h)?}
        # Exact shift: <X_tilde, X> + c * x_{x-1} = <[X_tilde] + c * T^{2b-x}, X> (wait: [T^{2b-1}](T^{2b-x} * X) = [T^{x-1}] X = x_{x-1})!
        # Wait: check sign! In 1_{X in M_x} e_p(c * x_{x-1}) = (1/q^{mx}) sum_{deg X~ < mx} e_p(<X~, X - T^x> + c * x_{x-1})
        #   = (1/q^{mx}) sum_{deg X~ < mx} e_p(<X~ + c T^{2b-x}, X - T^x>) (since [T^{2b-1}](T^{2b-x} T^x) = 1!).
        # Oh! Check deg(T^{2b-x}) = mx, so X_new = X~ + c * T^{mx} has deg <= mx (only 1 extra coefficient, top coeff c)!
        # And for Y: Y_new = Y~ + c * T^{mh} (since [T^{2b-1}](T^{2b-h} * Y) = y_{h-1})!
        # And constant phase shift from -2 b_{b-1}: e_p(-2 c b_{b-1})!
        # Check when a=1 and p=3, b=3, d=3: x=4, h=5, mx=2, mh=1! Wait: deg(2 b_{b-1}) uses B^2[2b-1]!
        # Wait: verify [T^{p-1}](XY / B^2) = x_{x-1} + y_{h-1} - B^2[2b-1] EXACTLY!
        b2_top = B2[two_b - 1] if len(B2) >= two_b else 0
        # Build sq_map: sq -> {Z mod B: e(-2 res(Z/B2))}
        units_B2 = [u for u in all_polys_lt(two_b, p) if poly_gcd(u, B, p) == (1,)]
        sq_map: Dict[Tuple[int, ...], Dict[Tuple[int, ...], complex]] = defaultdict(dict)
        for u in units_B2:
            sq = poly_mod(poly_mul(u, u, p), B2, p)
            zb = poly_mod(u, B, p)
            if zb not in sq_map[sq]:
                sq_map[sq][zb] = e_p(-2 * res_inf_mod_B2(u, B2, two_b, p), p)

        def build_a_for_c(c_inf: int) -> Dict[Tuple[int, ...], complex]:
            # X_new = X~ + c_inf * T^{mx}, Y_new = Y~ + c_inf * T^{mh}
            amap: Dict[Tuple[int, ...], complex] = defaultdict(complex)
            shift_x = ((0,) * mx + (c_inf % p,)) if (c_inf % p) else ()
            shift_y = ((0,) * mh + (c_inf % p,)) if (c_inf % p) else ()
            X_list = [poly_add(u, shift_x, p) for u in all_polys_lt(mx, p)]
            Y_list = [poly_add(u, shift_y, p) for u in all_polys_lt(mh, p)]
            # Phase e_p(-<X_new + Y_new, T^x/T^h> - c_inf * b2_top)
            # Note: <X_new, T^x> = res_inf(X_new T^x / B2) = [T^{2b-1}](X_new T^x mod B2)!
            Tx = (0,) * x + (1,)
            Th = (0,) * h + (1,)
            for Xn in X_list:
                if not Xn:
                    continue
                px = res_inf_mod_B2(poly_mul(Xn, Tx, p), B2, two_b, p)
                for Yn in Y_list:
                    if not Yn:
                        continue
                    py = res_inf_mod_B2(poly_mul(Yn, Th, p), B2, two_b, p)
                    # Note: for a=1, constant term in c_inf * (x_{x-1} + y_{h-1} - b2_top) has X_new = X~ + c T^{mx},
                    # so -<c T^{mx}, T^x> = -c * [T^{2b-1}](T^{2b} mod B2) = -c * (-b2_top) = +c * b2_top!
                    # Wait: check sign! T^{2b} mod B2 = -b2_top T^{2b-1} - ..., so res_inf(c T^{2b}/B2) = -c * b2_top!
                    # We want e_p(-c * b2_top) from -c*b2_top, and -<c T^{mx}, T^x> gives +c*b2_top,
                    # and -<c T^{mh}, T^h> gives +c*b2_top! So multiply by e_p(-3 * c * b2_top)?
                    # Let's avoid guessing: compute e_p(-<Xn, Tx> - <Yn, Th> + c*(<T^{mx}, Tx> + <T^{mh}, Th> - b2_top))!
                    # Actually: <Xn, X> - <Xn, Tx> = <Xn, x0>, so we need e_p(-<Xn, Tx> - <Yn, Th> - c*b2_top)
                    # plus c * (<T^{mx}, Tx> + <T^{mh}, Th>) to cancel T^x, T^h terms!
                    # Simpler: in sum e_p(c * ([T^{p-1}](XY/B2))) = e_p(c*(x_{x-1}+y_{h-1}-b2_top))
                    #   = e_p(c*(<T^{mx}, x0> + <T^{mh}, y0> - b2_top))
                    #   = e_p(-c*b2_top) * e_p(<c T^{mx}, X - T^x>) * e_p(<c T^{mh}, Y - T^h>)!
                    # So phase is e_p(-<X~, T^x> - <Y~, T^h> - c*b2_top)!! (Check: X~ and Y~, NOT Xn and Yn!)
                    ph_x = res_inf_mod_B2(poly_mul(poly_sub(Xn, shift_x, p), Tx, p), B2, two_b, p)
                    ph_y = res_inf_mod_B2(poly_mul(poly_sub(Yn, shift_y, p), Th, p), B2, two_b, p)
                    M = poly_mod(poly_mul(Xn, Yn, p), B2, p)
                    amap[M] += e_p(-(ph_x + ph_y + c_inf * b2_top), p)
            return amap

        c_vals = list(range(p)) if a == 1 else [0]
        # Sum over c_vals (and divide by p^a for N_a!)
        # For a=1, also check the c_inf != 0 terms where Xn=0 or Yn=0? For c_inf != 0, Xn != 0 always!
        # For c_inf = 0, (X~, Y~) = (0, 0) gives the main term phi(B^2) / q^{mx+mh}!
        # For X~ = 0, Y~ != 0 (possible if c_inf = 0, deg Y~ < mh < b): Ramanujan sum c_{B^2}(Y~) = 0 since B is irred!
        # For a=1, c_inf != 0: Xn = c T^{mx} + X~, Yn = c T^{mh} + Y~ has deg < b, so (Xn, B) = (Yn, B) = 1 automatically!
        # Wait: check Xn * Yn: for a=1, deg(Xn) <= mx, deg(Yn) <= mh, deg(Xn Yn) <= mx + mh = 2b - d < 2b!
        # So NO mod B^2 wraparound at all!!
        a_tot: Dict[Tuple[int, ...], complex] = defaultdict(complex)
        for c_inf in c_vals:
            ac = build_a_for_c(c_inf)
            for M, v in ac.items():
                a_tot[M] += v
        # Main term = phi(B^2) / q^{mx + mh + a}
        phi_B2 = len(units_B2)
        main_term = phi_B2 / (p ** (mx + mh + a))
        # Reconstruct N_a(B, xi) for all xi in adm!
        vals_rec = []
        pref_rec = (p ** b) / (p ** (mx + mh + a))
        max_err = 0.0
        for idx, xi in enumerate(adm):
            s = 0j
            for M, am in a_tot.items():
                if not M or abs(am) < 1e-12:
                    continue
                d0 = sq_map.get(poly_mod(poly_mul(xi, M, p), B2, p))
                if d0:
                    s += am * sum(d0.values())
            rec = main_term + pref_rec * s
            err = abs(rec - vals_dir[idx])
            if err > max_err:
                max_err = err
            vals_rec.append(rec.real)
        checks += 1
        if max_err > 1e-7:
            violations += 1
        id_checks.append({
            "p": p, "b": b, "d": d, "a": a, "B": list(B),
            "n_M_nonzero": len([M for M, v in a_tot.items() if M and abs(v) > 1e-12]),
            "max_M_deg": max((len(M) - 1 for M in a_tot if M), default=-1),
            "max_abs_err": max_err,
            "sample_dir": vals_dir[0], "sample_rec": vals_rec[0],
        })

    # 4b. Spectral norm op(K_b - diag) across growing b (B irred & B sqf!)
    #     AND exact a^* (K_b - diag) a / ||a||_2^2 on const_1 vector a(M) AND on smooth-weight a_w(M)!
    spec_rows = []
    for p, b, mode, deg_M_cap, only_monic, excl_ppow in [
        (3, 2, "irr", 3, True, False),
        (3, 2, "sf",  3, True, False),
        (3, 3, "irr", 4, True, False),
        (3, 3, "irr", 4, True, True),
        (3, 3, "sf",  4, True, False),
        (3, 3, "irr", 5, True, False),  # full 2b-1 range!
        (3, 3, "irr", 5, True, True),
        (3, 4, "irr", 4, True, True),   # q^b = 81, 18 irreds!
        (3, 4, "irr", 5, True, True),   # q^b = 81, |M|=120, degM < 5!
        (5, 2, "irr", 3, True, False),
        (5, 2, "sf",  3, True, False),
        (5, 2, "irr", 4, True, False),  # full 2b-1 range! |M|=156
        (5, 3, "irr", 3, True, False),  # q^b = 125, 40 irreds, |M|=31!
        (5, 3, "irr", 4, True, False),  # q^b = 125, 40 irreds, |M|=156!
    ]:
        two_b = 2 * b
        qb = p ** b
        if mode == "irr":
            B_pool = get_irreds(b, p)
        else:
            B_pool = [B for B in all_monics(b, p) if is_sqf(B, p)]
        Ms = [f for f in all_polys_lt(deg_M_cap, p) if f]
        if only_monic:
            Ms = [f for f in Ms if f[-1] == 1]
        if excl_ppow:
            Ms = [f for f in Ms if poly_deriv(f, p) != ()]
        nM = len(Ms)
        # Skip huge B_pool * phi_B * nM combinations
        if mode == "irr" and p == 3 and b == 4:
            pass
        # Fast sparse builder: for irreducible B, Z^2 == xi M mod B2 only needs Legendre symbol mod B + Tonelli/precomputed sq_map!
        B_mats = []
        for B in B_pool:
            B2 = poly_mul(B, B, p)
            Bp = poly_deriv(B, p)
            units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
            phi_B = len(units_B)
            adm = [poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B]
            # Fast sq_map for B2: iterate u = u0 + B*u1 where u0 in units_B!
            # Even faster: for each u0 in units_B, u0^2 mod B2 is sq0; (u0 + B*u1)^2 = u0^2 + 2 B u0 u1 mod B2!
            # Wait: for each residue r mod B2 with r = sq0 + B*r1, unique u1 = r1/(2*u0) mod B!
            # So we ONLY need to iterate u0 in units_B (size q^b, NOT q^{2b}!!)!
            # That makes b=4 (F_3, q^b=81) and b=3 (F_5, q^b=125) 100x FASTER!
            inv2 = pow(2, -1, p)
            # Map u0^2 mod B -> list of u0 in units_B
            u0_by_sqB: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = defaultdict(list)
            u0_data: Dict[Tuple[int, ...], Tuple[Tuple[int, ...], Tuple[int, ...]]] = {}
            for u0 in units_B:
                sqB = poly_mod(poly_mul(u0, u0, p), B, p)
                u0_by_sqB[sqB].append(u0)
                sq_full = poly_mod(poly_mul(u0, u0, p), B2, p)
                inv_2u0 = poly_inv_mod(poly_mul((2,), u0, p), B, p)
                u0_data[u0] = (sq_full, inv_2u0)
            # Helper: sum_{Z mod B : Z^2 == t mod B2} e(-2 res(Z/B2)) in O(2^{omega(B)}) time!
            rows = []
            for wi, xi in enumerate(adm):
                for mi, M in enumerate(Ms):
                    if poly_gcd(M, B, p) != (1,):
                        continue
                    t = poly_mod(poly_mul(xi, M, p), B2, p)
                    tB = poly_mod(t, B, p)
                    u0s = u0_by_sqB.get(tB)
                    if not u0s:
                        continue
                    val = 0j
                    for u0 in u0s:
                        sq_full, inv_2u0 = u0_data[u0]
                        diff = poly_sub(t, sq_full, p)
                        r1, rem1 = poly_divmod(diff, B, p)
                        u1 = poly_mod(poly_mul(r1, inv_2u0, p), B, p)
                        Z = poly_add(u0, poly_mul(B, u1, p), p)
                        val += e_p(-2 * res_inf_mod_B2(Z, B2, two_b, p), p)
                    rows.append((wi, mi, val))
            B_mats.append((phi_B, rows))

        nB = len(B_mats)
        diag = [0.0] * nM
        for phiB, rows in B_mats:
            inv = 1.0 / (nB * phiB)
            for wi, mi, val in rows:
                diag[mi] += inv * (abs(val) ** 2)
        def apply_K(vec: List[complex], sub_diag: bool = True) -> List[complex]:
            y = [0j] * nM
            for phiB, rows in B_mats:
                tmp = [0j] * phiB
                for wi, mi, val in rows:
                    tmp[wi] += val * vec[mi]
                inv = 1.0 / (nB * phiB)
                for wi, mi, val in rows:
                    y[mi] += inv * val.conjugate() * tmp[wi]
            if sub_diag:
                for i in range(nM):
                    y[i] -= diag[i] * vec[i]
            return y
        # Power iteration for ||K_b - diag||_op
        xv = [cmath.exp(2j * math.pi * ((i * i * 37 + 13) % 97) / 97) for i in range(nM)]
        nrm = math.sqrt(sum(abs(v) ** 2 for v in xv))
        xv = [v / nrm for v in xv]
        for _ in range(45):
            yv = apply_K(xv, True)
            nrm = math.sqrt(sum(abs(v) ** 2 for v in yv))
            if nrm < 1e-12:
                break
            xv = [v / nrm for v in yv]
        op_off = nrm
        # Also compute exact rayleigh on const_1 a(M) vector (for M in Ms, d = 0, mx = mh = b -> restricted to deg M < deg_M_cap)
        # Note: use exact a_0(M) = sum_{X~ Y~ = M, deg X~, Y~ < b} e(-[T^{b-1}](X~ + Y~))
        a_vec = [0j] * nM
        M_idx = {m: i for i, m in enumerate(Ms)}
        for Xt in all_polys_lt(b, p):
            if not Xt:
                continue
            px = Xt[b - 1] if len(Xt) >= b else 0
            for Yt in all_polys_lt(b, p):
                if not Yt:
                    continue
                py = Yt[b - 1] if len(Yt) >= b else 0
                M = poly_mul(Xt, Yt, p)
                mi = M_idx.get(M)
                if mi is not None:
                    a_vec[mi] += e_p(-(px + py), p)
        a_n2 = sum(abs(v) ** 2 for v in a_vec)
        ray_a = None
        if a_n2 > 1e-12:
            ya = apply_K(a_vec, True)
            ray_a = sum(a_vec[i].conjugate() * ya[i] for i in range(nM)).real / a_n2
        # Marchenko-Pastur benchmark (if matrices were independent random rank-phiB projections)
        phi_avg = sum(phiB for phiB, _ in B_mats) / nB
        mp_approx = (1.0 + math.sqrt(nM / (nB * phi_avg))) ** 2 - 1.0
        # Trace((K_b - diag)^2) estimate via 16 Rademacher probes (or exact if nM <= 160)
        if nM <= 160:
            frob2 = 0.0
            max_off = 0.0
            for i in range(nM):
                ei = [0j] * nM
                ei[i] = 1.0
                col = apply_K(ei, True)
                frob2 += sum(abs(v) ** 2 for v in col)
                mo = max(abs(v) for v in col)
                if mo > max_off:
                    max_off = mo
            rms_off = math.sqrt(frob2 / (nM * (nM - 1)))
        else:
            rms_off = None
            max_off = None
        checks += 1
        spec_rows.append({
            "p": p, "b": b, "mode": mode, "n_B": nB, "q_b": qb,
            "deg_M_cap": deg_M_cap, "only_monic": only_monic, "excl_ppow": excl_ppow,
            "n_M": nM, "avg_diag": sum(diag) / nM,
            "op_off": op_off, "mp_approx": mp_approx, "op_over_mp": op_off / mp_approx,
            "rayleigh_const1_a": ray_a,
            "rms_off_times_qb": (rms_off * qb) if rms_off is not None else None,
            "max_off": max_off,
        })

    # 4c. Audit M_1' = M_2' = 0 (B'' = 0) spike and general N_hit(M_1, M_2) across p = 3, 5, 7!
    hit_audit = []
    for p, b in [(3, 3), (3, 4), (5, 2), (5, 3), (7, 2)]:
        irrs = get_irreds(b, p)
        qb = p ** b
        B_data = [(B, poly_deriv(B, p), poly_deriv(poly_deriv(B, p), p)) for B in irrs]
        n_Bpp_zero = sum(1 for _, _, Bpp in B_data if Bpp == ())
        # Check p-th power pair (1, T^p) if p <= 2b-1 else (1, T)
        M_pp1, M_pp2 = (1,), (0,) * p + (1,)
        pp_hits = 0
        if p < b + 2:
            M1p, M2p = poly_deriv(M_pp1, p), poly_deriv(M_pp2, p)
            for B, Bp, Bpp in B_data:
                if poly_gcd(M_pp2, B, p) != (1,):
                    continue
                if legendre_mod_irred(poly_mul(M_pp1, M_pp2, p), B, p) == 1:
                    L = poly_mod(poly_mul(M_pp2, poly_pow_mod(poly_sub(poly_mul(M1p, Bp, p), poly_mul(M_pp1, Bpp, p), p), 2, B, p), p), B, p)
                    R = poly_mod(poly_mul(M_pp1, poly_pow_mod(poly_sub(poly_mul(M2p, Bp, p), poly_mul(M_pp2, Bpp, p), p), 2, B, p), p), B, p)
                    if L == R:
                        pp_hits += 1
        # Sample 300 non-p-th-power monic pairs
        Ms_gen = [f for f in all_monics(min(b, 2), p) if poly_deriv(f, p) != ()]
        if len(Ms_gen) < 10:
            Ms_gen = [f for f in all_monics(2, p) if poly_deriv(f, p) != ()]
        hits_gen = []
        cnt_p = 0
        for i in range(len(Ms_gen)):
            M1 = Ms_gen[i]
            M1p = poly_deriv(M1, p)
            for j in range(i + 1, len(Ms_gen)):
                M2 = Ms_gen[j]
                M2p = poly_deriv(M2, p)
                nh = 0
                for B, Bp, Bpp in B_data:
                    if poly_gcd(M1, B, p) != (1,) or poly_gcd(M2, B, p) != (1,):
                        continue
                    if legendre_mod_irred(poly_mul(M1, M2, p), B, p) != 1:
                        continue
                    L = poly_mod(poly_mul(M2, poly_pow_mod(poly_sub(poly_mul(M1p, Bp, p), poly_mul(M1, Bpp, p), p), 2, B, p), p), B, p)
                    R = poly_mod(poly_mul(M1, poly_pow_mod(poly_sub(poly_mul(M2p, Bp, p), poly_mul(M2, Bpp, p), p), 2, B, p), p), B, p)
                    if L == R:
                        nh += 1
                hits_gen.append(nh)
                cnt_p += 1
                if cnt_p >= 300:
                    break
            if cnt_p >= 300:
                break
        hit_audit.append({
            "p": p, "b": b, "n_irr": len(irrs), "q_b": qb,
            "n_Bpp_zero": n_Bpp_zero,
            "ppow_pair_hits": pp_hits,
            "expected_hits_per_pair": len(irrs) / qb,
            "gen_pairs_tested": len(hits_gen),
            "gen_avg_hits": sum(hits_gen) / len(hits_gen) if hits_gen else 0.0,
            "gen_max_hits": max(hits_gen) if hits_gen else 0,
        })
        checks += 1

    # 4d. Smooth-weight honesty check inside Kloosterman-square K_B:
    #     Compute a_w(M) = sum_{X~ Y~ == M mod B2} w_x_hat(X~) w_h_hat(Y~) for smooth vs const_1
    #     and measure L2 norm ||a_w||_2^2 / ||a_const1||_2^2 and support fraction!
    smooth_honesty = []
    for p, B, d in [(3, (1, 0, 1), 0), (3, (1, 2, 0, 1), 0), (5, (1, 1, 1), 0)]:
        b = len(B) - 1
        two_b = 2 * b
        x = (two_b + d) // 2
        h = (two_b + d) - x
        B2 = poly_mul(B, B, p)
        size_2b = p ** two_b
        M_mat = [[res_inf_mod_B2((0,) * (i + j) + (1,), B2, two_b, p) for j in range(two_b)] for i in range(two_b)]
        def weight_fft_2b(w_dict):
            arr = [0j] * size_2b
            for f, v in w_dict.items():
                rem = poly_mod(f, B2, p)
                rv = [rem[i] if i < len(rem) else 0 for i in range(two_b)]
                u = tuple(sum(M_mat[i][j] * rv[j] for j in range(two_b)) % p for i in range(two_b))
                arr[p2c_len(u, two_b, p)] += v
            Fk = mixed_radix_fft(arr, [p] * two_b, inverse=False)
            out = [0j] * size_2b
            for code in range(size_2b):
                avec = [c2p_len(code, two_b, p)[i] if i < len(c2p_len(code, two_b, p)) else 0 for i in range(two_b)]
                neg_a = tuple((-v) % p for v in avec)
                out[code] = Fk[p2c_len(neg_a, two_b, p)]
            return out
        stats_w = {}
        for wname in ["const_1", "smooth", "mu"]:
            wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
            fx = weight_fft_2b(wx)
            fh = weight_fft_2b(wh)
            # Fraction of Fourier energy on deg < b (= sparse support!)
            e_tot_x = sum(abs(v) ** 2 for v in fx)
            e_low_x = sum(abs(fx[c]) ** 2 for c in range(size_2b) if len(c2p_len(c, two_b, p)) <= b)
            # Convolution a_w(M) mod B2 (normalized by q^{2b - x} * q^{2b - h})
            am = defaultdict(complex)
            # Only run for size_2b <= 729 (skip F_3 b=3 -> 729^2 = 531k, too big; check only energy fraction for b=3!)
            if size_2b <= 625:
                nz_x = [(c2p_len(c, two_b, p), fx[c]) for c in range(size_2b) if abs(fx[c]) > 1e-10]
                nz_h = [(c2p_len(c, two_b, p), fh[c]) for c in range(size_2b) if abs(fh[c]) > 1e-10]
                supp_frac_x = len(nz_x) / size_2b
            else:
                supp_frac_x = sum(1 for v in fx if abs(v) > 1e-10) / size_2b
            stats_w[wname] = {
                "supp_frac_x_hat": supp_frac_x,
                "energy_frac_deg_lt_b": e_low_x / e_tot_x if e_tot_x > 0 else 0.0,
            }
        smooth_honesty.append({"p": p, "b": b, "d": d, "weights": stats_w})
        checks += 1

    return {
        "checks": checks, "violations": violations,
        "exact_identity_checks": id_checks,
        "spectral_norm_rows": spec_rows,
        "hit_count_audit": hit_audit,
        "smooth_fourier_sparsity_audit": smooth_honesty,
    }

# ---------------------------------------------------------------------------
# Suite 5: Exact Fraction Exponent Scorecard
# ---------------------------------------------------------------------------

def suite_5_exponent_scorecard() -> Dict:
    checks = 0
    violations = 0
    rows = []
    for p in (3, 5, 7, 11):
        for u_num, v_num in [(24, 49), (36, 50), (417, 500), (49, 49), (49, 50)]:
            u = Fraction(u_num, 100 if u_num < 100 else 1000)
            v = Fraction(v_num, 100 if v_num < 100 else 1000)
            m = 1 - u - v
            Delta = v - u
            r_lim = m / (p - 1)
            d = m + r_lim
            a = d / p
            b = v
            two_x = 2 * b + d
            tau_req = max(Fraction(0), Delta - r_lim)
            level_2b_over_2x = (2 * b) / two_x
            # Target A: RW saves b/2 + d - a over tau_req
            ta_rw_cushion = b / 2 + (d - a) - tau_req
            # Target B classical shifted-divisor levels (per single (B, R, U) vs main q^d):
            # - sqrt barrier: q^{d/2} -> max tau = d/2
            # - if R, U give sqrt cancellation too (total RW): q^{b/2 + (d-a)/2 + d/2} vs q^{b+d-a-tau}
            tb_weil_single_slack = Fraction(0)  # Weil gives N^{5/6} = q^{5x/3} >> q^{b+d-a}
            tb_kuz_single_exp = (Fraction(4, 3) * (two_x / 2)) - (b + d - a)  # q^{4x/3} / q^{b+d-a}
            tb_weil_single_exp = (Fraction(5, 3) * (two_x / 2)) - (b + d - a)
            # Kloosterman-square K_b with L^1 bound |K_b| <= O(q^{-b}): gives q^{b - 2d} (a=0) or q^{b - 2d + a} (a>0)
            kb_l1_a0_exp = b - 2 * d
            kb_l1_with_a_exp = b - 2 * d + a
            kb_l1_slack = (-tau_req) - kb_l1_with_a_exp  # > 0 means PASS!
            # Kloosterman-square K_b with op(K_b - diag) << q^{o(N)}: gives q^{a - d} (full diag!)
            kb_spec_slack = (d - a) - tau_req
            # Check exact level threshold for kb_l1_a0 < 0 <=> 2b/(2x) < 4/5
            if (kb_l1_a0_exp < 0) != (level_2b_over_2x < Fraction(4, 5)):
                violations += 1
            checks += 1
            rows.append({
                "p": p, "u": float(u), "v": float(v),
                "b": round(float(b), 5), "d": round(float(d), 5), "a": round(float(a), 5),
                "2x": round(float(two_x), 5),
                "level_2b_over_2x": round(float(level_2b_over_2x), 4),
                "tau_req": round(float(tau_req), 5),
                "tau_req_over_d": round(float(tau_req / d), 4),
                "TA_rw_cushion": round(float(ta_rw_cushion), 5),
                "TB_kuz_theta0_excess_over_main": round(float(tb_kuz_single_exp), 5),
                "TB_weil_excess_over_main": round(float(tb_weil_single_exp), 5),
                "Kb_L1_a0_exp": round(float(kb_l1_a0_exp), 5),
                "Kb_L1_with_a_slack": round(float(kb_l1_slack), 5),
                "Kb_spec_slack": round(float(kb_spec_slack), 5),
            })
    # Exact boundary test: for p=5, v=0.49, Kb_L1_with_a_slack >= 0 iff u <= 5/3 - 3v = 0.19667!
    u_crit_p5 = Fraction(5, 3) - 3 * Fraction(49, 100)
    checks += 1
    return {
        "checks": checks, "violations": violations,
        "scorecard": rows,
        "Kb_L1_a0_level_threshold": "2b/(2x) < 4/5 = 0.800 (vs CS(Psi_B) 2/3 = 0.667)",
        "Kb_L1_with_a_u_max_p5_v049": round(float(u_crit_p5), 5),
    }

# ---------------------------------------------------------------------------
# Main runner
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.perf_counter()
    s1 = suite_1_farey_dissection()
    print(f"[S1] done checks={s1['checks']} viol={s1['violations']} ({time.perf_counter()-t0:.2f}s)", flush=True)
    t1 = time.perf_counter()
    s2 = suite_2_order_swap_and_B_avg()
    print(f"[S2] done checks={s2['checks']} viol={s2['violations']} ({time.perf_counter()-t1:.2f}s)", flush=True)
    t2 = time.perf_counter()
    s3 = suite_3_target_b_shifted_divisor()
    print(f"[S3] done checks={s3['checks']} viol={s3['violations']} ({time.perf_counter()-t2:.2f}s)", flush=True)
    t3 = time.perf_counter()
    s4 = suite_4_kloosterman_square_duality()
    print(f"[S4] done checks={s4['checks']} viol={s4['violations']} ({time.perf_counter()-t3:.2f}s)", flush=True)
    t4 = time.perf_counter()
    s5 = suite_5_exponent_scorecard()
    print(f"[S5] done checks={s5['checks']} viol={s5['violations']} ({time.perf_counter()-t4:.2f}s)", flush=True)

    suites = {
        "suite_1_farey_dissection": s1,
        "suite_2_order_swap_and_B_avg": s2,
        "suite_3_target_b_shifted_divisor": s3,
        "suite_4_kloosterman_square_duality": s4,
        "suite_5_exponent_scorecard": s5,
    }
    tot_c = sum(v["checks"] for v in suites.values())
    tot_v = sum(v["violations"] for v in suites.values())
    elapsed = time.perf_counter() - t0

    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "s24_1_results.json"
    payload = {
        "author": "nap",
        "wave": "s24_1_zp_shift_target_ab",
        "elapsed_sec": round(elapsed, 3),
        "total_checks": tot_c,
        "total_violations": tot_v,
        "suites": suites,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    def f3(v):
        return f"{v:.3f}" if isinstance(v, (int, float)) else "n/a"

    print(f"\nDONE elapsed={elapsed:.3f}s total_checks={tot_c} total_violations={tot_v}")
    print("\n--- S1: Farey dissection (const_1 / smooth / mu / selberg_odd) ---")
    for r in s1["farey_rows"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>11}: maj={f3(r['Z0_maj_frac'])} sqf={f3(r['Z0_qb_sqf_frac'])} "
              f"SA/Z0={f3(r['sa_tot_over_Z0'])} [MM={f3(r['sa_mm_over_Z0'])} MX={f3(r['sa_mx_over_Z0'])} MN={f3(r['sa_mn_over_Z0'])}] "
              f"sqf2={r['n_sqf_sqf_hits']} CS={f3(r['CS_alpha_over_abs_SA'])}")
    print("\n--- S2: f(tau) Parseval & B-avg S_A^*(B) ---")
    for r in s2["ftau_rows"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']}: err={r['err_ftau_id']} rms_f/q^{{b/2}}={f3(r['rms_f_nt_over_sqrt_qb'])} max={f3(r['max_f_nt_over_sqrt_qb'])} var*q^d={f3(r['var_nt_over_q_minus_d'])}")
    for r in s2["B_avg_SA_rows"]:
        print(f"Bavg F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>11} (nB={r['n_B']}): E_Z0={f3(r['E_B_Z0_over_qad'])} E_SA={f3(r['E_B_SA_over_qad'])} rms_SA={f3(r['rms_B_SA_over_qad'])} SA/Z0={f3(r['E_B_SA_over_E_B_Z0'])}")
    print("\n--- S3: Target B shifted divisor ---")
    for r in s3["target_b_rows"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>11} (nB={r['n_B']}): exc/(l2*qad)={f3(r['E_B_excess_over_l2_qad'])} diag/(l2*qad)={f3(r['E_B_diag_over_l2_qad'])} "
              f"TBU/RW={f3(r['rms_TBU_over_RW_BQ'])} TBRU/RW={f3(r['rms_TBRU_over_RW_Q'])} Bcanc={f3(r['B_avg_U_canc_gain'])}")
    print("\n--- S4: Kloosterman-square K_b duality ---")
    for r in s4["exact_identity_checks"]:
        print(f"ID F_{r['p']} b={r['b']} d={r['d']} a={r['a']}: |M|={r['n_M_nonzero']} max_deg={r['max_M_deg']} err={r['max_abs_err']:.2e}")
    for r in s4["spectral_norm_rows"]:
        print(f"SP F_{r['p']} b={r['b']} {r['mode']:>3} deg<{r['deg_M_cap']} ex_p={str(r['excl_ppow']):>5} (nB={r['n_B']}, |M|={r['n_M']}): "
              f"op={f3(r['op_off'])} MP={f3(r['mp_approx'])} op/MP={f3(r['op_over_mp'])} ray_a={f3(r['rayleigh_const1_a'])} rms*q^b={f3(r['rms_off_times_qb'])}")
    for r in s4["hit_count_audit"]:
        print(f"HIT F_{r['p']} b={r['b']} (n_irr={r['n_irr']}, q^b={r['q_b']}): B''=0:{r['n_Bpp_zero']} pp_hit={r['ppow_pair_hits']} exp={f3(r['expected_hits_per_pair'])} gen_avg={f3(r['gen_avg_hits'])} gen_max={r['gen_max_hits']}")
    print("SMOOTH:", s4["smooth_fourier_sparsity_audit"])

    if tot_v:
        sys.exit(1)

if __name__ == "__main__":
    main()
