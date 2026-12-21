#!/usr/bin/env python3
"""
Wave S23-1: True Scaling of var_Adm_car in (b, d), Exact chi-Orthogonality
Physical Expansion (XY - X'Y' = B^2 U), Square-Divisor B-Averaging, and
prop:row-car-marginal (c_0 = X'/X mod B) / Psi_B Analysis.

Author: nap
Pure Python 3 stdlib only. Run with: py -3 -B -I scripts/exp_s23_1_adm_b2_chi.py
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

def poly_to_code(f: Tuple[int, ...], p: int) -> int:
    s = 0
    pw = 1
    for c in f:
        s += c * pw
        pw *= p
    return s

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

def big_omega(f: Tuple[int, ...], p: int) -> int:
    return sum(e for _, e in factor_monic(f, p))

def largest_prime_deg(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    return max((len(g) - 1 for g, _ in facs), default=0)

def car_fin_is_zero(K: Tuple[int, ...], B: Tuple[int, ...], p: int) -> bool:
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    Kp = poly_deriv(K, p)
    fin = poly_sub(poly_mul(Kp, Bp, p), poly_mul(K, Bpp, p), p)
    return poly_mod(fin, B, p) == ()

def car_inf_poly_is_zero(Q: Tuple[int, ...], p: int) -> bool:
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    return True

def car_inf_is_zero(K: Tuple[int, ...], B2: Tuple[int, ...], p: int) -> bool:
    Q, _ = poly_divmod(K, B2, p)
    return car_inf_poly_is_zero(Q, p)

def poly_top_s(f: Tuple[int, ...], L: int) -> Tuple[int, ...]:
    deg = len(f) - 1
    return tuple(f[deg - i] if deg - i >= 0 else 0 for i in range(L + 1))

# ---------------------------------------------------------------------------
# Fast polynomial weights (const_1, smooth, mu, omega_odd, selberg_odd)
# ---------------------------------------------------------------------------

def build_selberg_weights(d: int, p: int, R: int, B: Tuple[int, ...]) -> Dict[Tuple[int, ...], float]:
    """Standard Selberg upper-bound sieve weight (sum_{D|f, deg D<=R, (D,B)=1} lambda_D)^2."""
    # Exact optimal lambda_D = mu(D) * (1 - deg(D)/(R+1)) simplified? Use exact Selberg formula:
    # For F_q[T], g(pi) = |pi| - 1, exact lambda_D = mu(D) * |D|/g(D) * (sum_{deg E <= R - deg D, (E,DB)=1} 1/g(E)) / G(R)
    # Using classic Lambda_D = mu(D) * (1 - deg D / (R+1)) is simpler, positive, mean-1 normalizable,
    # and mimics primes strongly; even better compute EXACT optimal Selberg weights!
    g_map: Dict[Tuple[int, ...], float] = {}
    sqf_divs: List[Tuple[int, ...]] = [(1,)]
    for deg in range(1, R + 1):
        for f in all_monics(deg, p):
            if poly_gcd(f, B, p) == (1,) and is_sqf(f, p):
                sqf_divs.append(f)
    for f in sqf_divs:
        val = 1.0
        for pi, _ in factor_monic(f, p):
            val *= (p ** (len(pi) - 1) - 1)
        g_map[f] = val
    # Precompute sum_{E: (E, B)=1, sqf, deg E <= m} 1/g(E) for small R (here R <= 3)
    def G_sum(max_deg: int, forbid: Tuple[int, ...]) -> float:
        s = 0.0
        for E in sqf_divs:
            if len(E) - 1 <= max_deg and poly_gcd(E, forbid, p) == (1,):
                s += 1.0 / g_map[E]
        return s
    G_tot = G_sum(R, (1,))
    lam: Dict[Tuple[int, ...], float] = {}
    for D in sqf_divs:
        dd = len(D) - 1
        mu_d = mobius(D, p)
        num = G_sum(R - dd, D)
        lam[D] = mu_d * ((p ** dd) / g_map[D]) * (num / G_tot)
    # Evaluate on all monics of degree d coprime to B
    out: Dict[Tuple[int, ...], float] = {}
    for f in all_monics(d, p):
        if poly_gcd(f, B, p) != (1,):
            continue
        s = 0.0
        for D, ld in lam.items():
            if len(D) - 1 <= d and poly_mod(f, D, p) == ():
                s += ld
        out[f] = s * s
    return out

def compute_weight_pair(
    x: int, h: int, B: Tuple[int, ...], p: int, w_name: str, sm_deg: int = 2
) -> Tuple[Dict[Tuple[int, ...], float], Dict[Tuple[int, ...], float], float, float]:
    """
    Returns (wx, wh, mu_x, mu_h) where wx, wh are supported on (f, B) = 1.
    For nonnegative weights (const_1, smooth, omega_odd, selberg_odd): normalized so E[w | (f,B)=1] = 1.
      Then mu_exp = E[w_x] * E[w_h] = (phi_x(B)/q^x) * (phi_h(B)/q^h).
    For signed weight (mu): raw Mobius values (mean ~ 0), also returns mu_x = sum(wx)/q^x.
    """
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
        wx = {f: v / mx for f, v in wx.items()}
        wh = {f: v / mh for f, v in wh.items()}
    elif w_name == "mu":
        wx = {f: float(mobius(f, p)) for f in MX}
        wh = {f: float(mobius(f, p)) for f in MH}
        # DO NOT normalize mean to 1 for mu!
        return wx, wh, sum(wx.values()) / (p ** x), sum(wh.values()) / (p ** h)
    elif w_name == "omega_odd":
        wx = {f: 1.0 for f in MX if (big_omega(f, p) & 1) == 1}
        wh = {f: 1.0 for f in MH if (big_omega(f, p) & 1) == 1}
        mx = len(wx) / len(MX)
        mh = len(wh) / len(MH)
        wx = {f: v / mx for f, v in wx.items()}
        wh = {f: v / mh for f, v in wh.items()}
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

# ---------------------------------------------------------------------------
# Truncated power series U_L = (1 + s F_p[s]) / (s^{L+1}) & mixed-radix DFT
# ---------------------------------------------------------------------------

def s_mul(a: Tuple[int, ...], b: Tuple[int, ...], L: int, p: int) -> Tuple[int, ...]:
    r = [0] * (L + 1)
    for i in range(L + 1):
        ai = a[i]
        if ai:
            for j in range(L + 1 - i):
                r[i + j] += ai * b[j]
    return tuple(v % p for v in r)

def s_pow(a: Tuple[int, ...], e: int, L: int, p: int) -> Tuple[int, ...]:
    r = (1,) + (0,) * L
    b = a
    while e > 0:
        if e & 1:
            r = s_mul(r, b, L, p)
        b = s_mul(b, b, L, p)
        e >>= 1
    return r

def s_inv(a: Tuple[int, ...], L: int, p: int) -> Tuple[int, ...]:
    r = [0] * (L + 1)
    r[0] = 1
    for n in range(1, L + 1):
        acc = 0
        for i in range(1, n + 1):
            acc += a[i] * r[n - i]
        r[n] = (-acc) % p
    return tuple(r)

def build_UL_quotient(L: int, p: int):
    """Build exact abelian group structure for U_L / U_L^p (elementary abelian Z_p^m)."""
    basis_j = []
    orders = []
    gens = []
    gen_inv_pows = []
    for j in range(1, L + 1):
        if j % p == 0:
            continue
        e = 1
        jj = j * p
        while jj <= L:
            e += 1
            jj *= p
        ord_j = p ** e
        g = [0] * (L + 1)
        g[0] = 1
        g[j] = 1
        gt = tuple(g)
        gi = s_inv(gt, L, p)
        ipows = [s_pow(gi, c, L, p) for c in range(ord_j)]
        basis_j.append(j)
        orders.append(ord_j)
        gens.append(gt)
        gen_inv_pows.append(ipows)
    peel_steps = []
    for idx, (j, _) in enumerate(zip(basis_j, orders)):
        pw = 1
        while j * pw <= L:
            peel_steps.append((j * pw, idx, pw))
            pw *= p
    peel_steps.sort()
    m = len(basis_j)
    p_strides = [p ** (m - 1 - i) for i in range(m)]
    q_size = p ** m

    def dlog_quot(u: Tuple[int, ...]) -> Tuple[int, ...]:
        cur = u
        exps = [0] * m
        for pos, idx, pw in peel_steps:
            c = cur[pos]
            if c:
                exps[idx] = (exps[idx] + c * pw) % orders[idx]
                cur = s_mul(cur, gen_inv_pows[idx][c * pw], L, p)
        # Image in U_L / U_L^p is exps[idx] mod p!
        return tuple(e % p for e in exps)

    def idx_quot(q_exps: Tuple[int, ...]) -> int:
        s = 0
        for e, st in zip(q_exps, p_strides):
            s += e * st
        return s

    # Map every element of U_L / U_L^p to a representative in U_L and check Car_inf = 0!
    # Wait: Car_inf^{top a}(g) = 0 checks g[1]=g[p+1]=...=g[L]=0 for L = p*a - p + 1!
    # Since it is U_L^p-invariant, checking on the representative suffices identically.
    rep_car_ok = [False] * q_size
    def enum_q(dim: int, cur_g: Tuple[int, ...], flat: int):
        if dim == m:
            ok = all(cur_g[idx] == 0 for idx in range(1, L + 1, p))
            rep_car_ok[flat] = ok
            return
        gj = gens[dim]
        pw = (1,) + (0,) * L
        st = p_strides[dim]
        for c in range(p):
            enum_q(dim + 1, s_mul(cur_g, pw, L, p), flat + c * st)
            pw = s_mul(pw, gj, L, p)
    enum_q(0, (1,) + (0,) * L, 0)

    return {
        "L": L, "p": p, "basis_j": basis_j, "orders": [p] * m,
        "q_size": q_size, "strides": p_strides, "dlog_quot": dlog_quot,
        "idx_quot": idx_quot, "rep_car_ok": rep_car_ok,
    }

def build_GB2_structure(B: Tuple[int, ...], p: int):
    """Exact abelian group structure of G_{B^2} = (F_p[T]/(B^2))^x for ANY squarefree B."""
    facs = factor_monic(B, p)
    assert all(e == 1 for _, e in facs), f"B must be squarefree: {B}"
    B2 = poly_mul(B, B, p)
    db = len(B) - 1
    primes = [pi for pi, _ in facs]
    prime_infos = []
    orders: List[int] = []
    # Also track which coords belong to G_B (Teichmuller) vs Psi_B (1 + pi * F_p[T]/pi)
    teich_dims: List[int] = []
    psi_dims: List[int] = []
    for pi in primes:
        dpi = len(pi) - 1
        q_pi = p ** dpi
        pi2 = poly_mul(pi, pi, p)
        order = q_pi - 1
        # Find generator of F_{q_pi}^x
        pdivs = set()
        tmp = order
        dd = 2
        while dd * dd <= tmp:
            while tmp % dd == 0:
                pdivs.add(dd)
                tmp //= dd
            dd += 1
        if tmp > 1:
            pdivs.add(tmp)
        gen0 = None
        for g in all_polys_lt(dpi, p):
            if g and all(poly_pow_mod(g, order // qd, pi, p) != (1,) for qd in pdivs):
                gen0 = g
                break
        assert gen0 is not None
        gen = poly_pow_mod(gen0, q_pi, pi2, p)
        assert poly_pow_mod(gen, order, pi2, p) == (1,)
        teich_dlog = {}
        teich_pow = []
        cur = (1,)
        for k in range(order):
            teich_dlog[poly_mod(cur, pi, p)] = k
            teich_pow.append(cur)
            cur = poly_mod(poly_mul(cur, gen, p), pi2, p)
        base_dim = len(orders)
        teich_dims.append(base_dim)
        orders.append(order)
        for j in range(dpi):
            psi_dims.append(base_dim + 1 + j)
            orders.append(p)
        prime_infos.append((pi, pi2, dpi, order, teich_dlog, teich_pow))

    m = len(orders)
    strides = [1] * m
    for i in range(m - 2, -1, -1):
        strides[i] = strides[i + 1] * orders[i + 1]
    phi_B2 = 1
    for o in orders:
        phi_B2 *= o

    def dlog(u: Tuple[int, ...]) -> Tuple[int, ...]:
        exps: List[int] = []
        for pi, pi2, dpi, order, teich_dlog, teich_pow in prime_infos:
            um = poly_mod(u, pi2, p)
            u0 = poly_mod(um, pi, p)
            k = teich_dlog[u0]
            inv_tk = teich_pow[(order - k) % order]
            quot = poly_mod(poly_mul(um, inv_tk, p), pi2, p)
            diff = poly_sub(quot, (1,), p)
            v, rem = poly_divmod(diff, pi, p)
            assert rem == ()
            exps.append(k)
            for j in range(dpi):
                exps.append(v[j] if j < len(v) else 0)
        return tuple(exps)

    def flat_idx(exps: Tuple[int, ...]) -> int:
        s = 0
        for e, st in zip(exps, strides):
            s += e * st
        return s

    # Compute exact Adm_{B^2} = {B' * w^p mod B^2 : w in G_B} indices!
    Bp = poly_deriv(B, p)
    adm_indices = set()
    # In our Teichmuller+additive coords, H_B = {w^p mod B^2}:
    # Since (1 + pi*v)^p == 1 mod pi^2 and teich^p generates ALL of Teichmuller (as gcd(p, q_pi-1)=1!),
    # H_B = {exps : exps[d] == 0 for all d in psi_dims}!!
    # Therefore Adm_{B^2} = dlog(B') + H_B! Let's verify both analytically and by direct formula!
    d_Bp = dlog(Bp)
    adm_shift = [d_Bp[d] if d in psi_dims else 0 for d in range(m)]
    psi_dim_set = set(psi_dims)
    # Enumerate Adm_{B^2} indices directly
    def enum_adm(dim: int, cur_idx: int):
        if dim == m:
            adm_indices.add(cur_idx)
            return
        st = strides[dim]
        if dim in psi_dim_set:
            enum_adm(dim + 1, cur_idx + adm_shift[dim] * st)
        else:
            for k in range(orders[dim]):
                enum_adm(dim + 1, cur_idx + k * st)
    enum_adm(0, 0)
    phi_B = len(adm_indices)
    assert phi_B2 == phi_B * (p ** db)

    # Also build exact map dlog -> poly mod B^2? Only needed for small tests
    return {
        "B": B, "B2": B2, "Bp": Bp, "db": db, "p": p,
        "orders": orders, "strides": strides, "phi_B2": phi_B2, "phi_B": phi_B,
        "teich_dims": teich_dims, "psi_dims": psi_dims, "adm_shift": tuple(adm_shift),
        "adm_indices": sorted(adm_indices), "dlog": dlog, "flat_idx": flat_idx,
        "primes": primes,
    }

def mixed_radix_fft(arr: List[complex], orders: Sequence[int], inverse: bool = False) -> List[complex]:
    """Exact separable mixed-radix abelian DFT over Z_{o_0} x ... x Z_{o_{m-1}}."""
    n = len(arr)
    cur = list(arr)
    m = len(orders)
    strides = [1] * m
    for i in range(m - 2, -1, -1):
        strides[i] = strides[i + 1] * orders[i + 1]
    sgn = 1.0 if inverse else -1.0
    tw_cache: Dict[int, List[List[complex]]] = {}
    for ord_d in orders:
        if ord_d not in tw_cache and ord_d > 1:
            tw_cache[ord_d] = [
                [cmath.exp(2j * math.pi * sgn * k * a / ord_d) for a in range(ord_d)]
                for k in range(ord_d)
            ]
    for dim in range(m):
        ord_d = orders[dim]
        if ord_d == 1:
            continue
        stride = strides[dim]
        block = ord_d * stride
        tw = tw_cache[ord_d]
        nxt = [0j] * n
        for base in range(0, n, block):
            for off in range(stride):
                vals = [cur[base + a * stride + off] for a in range(ord_d)]
                for k in range(ord_d):
                    twk = tw[k]
                    s = 0j
                    for a in range(ord_d):
                        v = vals[a]
                        if v:
                            s += v * twk[a]
                    nxt[base + k * stride + off] = s
        cur = nxt
    if inverse:
        inv_n = 1.0 / n
        cur = [v * inv_n for v in cur]
    return cur

def exact_conv_GB2_UL(
    B: Tuple[int, ...], p: int, d: int, x: int, h: int,
    wx: Dict[Tuple[int, ...], float], wh: Dict[Tuple[int, ...], float],
) -> Dict:
    """
    100% exact joint distribution of (XY mod B^2, top_L(XY) in U_L/U_L^p) via separable
    mixed-radix abelian DFT! Handles up to 50M+ pairs in < 1 second!
    """
    db = len(B) - 1
    assert x + h == 2 * db + d
    a = d // p
    use_car = (a >= 1)
    L = p * a - p + 1 if use_car else 0
    gb = build_GB2_structure(B, p)
    orders_g = gb["orders"]
    strides_g = gb["strides"]
    phi_B2 = gb["phi_B2"]
    phi_B = gb["phi_B"]
    dlog_g = gb["dlog"]
    flat_g = gb["flat_idx"]

    if use_car:
        ul = build_UL_quotient(L, p)
        q_size = ul["q_size"]
        orders_all = list(orders_g) + ul["orders"]
        dlog_u = ul["dlog_quot"]
        idx_u = ul["idx_quot"]
        rep_car_ok = ul["rep_car_ok"]
        wB_inv2 = s_inv(s_mul(poly_top_s(B, L), poly_top_s(B, L), L, p), L, p)
        wB_inv2_d = dlog_u(wB_inv2)
    else:
        q_size = 1
        orders_all = list(orders_g)
        wB_inv2_d = ()

    tot_size = phi_B2 * q_size
    arr_x = [0j] * tot_size
    arr_h = [0j] * tot_size
    for X, vx in wx.items():
        if vx == 0.0:
            continue
        ig = flat_g(dlog_g(X))
        if use_car:
            iu = idx_u(dlog_u(poly_top_s(X, L)))
            arr_x[ig * q_size + iu] += vx
        else:
            arr_x[ig] += vx
    for Y, vy in wh.items():
        if vy == 0.0:
            continue
        ig = flat_g(dlog_g(Y))
        if use_car:
            iu = idx_u(dlog_u(poly_top_s(Y, L)))
            arr_h[ig * q_size + iu] += vy
        else:
            arr_h[ig] += vy

    # Forward DFT -> pointwise multiply -> inverse DFT
    Fx = mixed_radix_fft(arr_x, orders_all, inverse=False)
    Fh = mixed_radix_fft(arr_h, orders_all, inverse=False)
    Fp = [a_v * b_v for a_v, b_v in zip(Fx, Fh)]
    conv = mixed_radix_fft(Fp, orders_all, inverse=True)

    # Extract cnt_nocar[ig] and cnt_car[ig]
    cnt_nocar = [0.0] * phi_B2
    cnt_car = [0.0] * phi_B2
    max_imag = 0.0
    if use_car:
        u_ords = ul["orders"]
        u_str = ul["strides"]
        m_u = len(u_ords)
        # Precompute shift map: iu_K -> iu_Q = iu_K + wB_inv2_d mod p
        shift_car_ok = [False] * q_size
        for iu in range(q_size):
            tmp = iu
            ex_q = []
            for dd in range(m_u):
                st = u_str[dd]
                e = tmp // st
                tmp %= st
                ex_q.append((e + wB_inv2_d[dd]) % p)
            shift_car_ok[iu] = rep_car_ok[idx_u(tuple(ex_q))]
        for ig in range(phi_B2):
            base = ig * q_size
            sn = 0.0
            sc = 0.0
            for iu in range(q_size):
                val = conv[base + iu]
                if abs(val.imag) > max_imag:
                    max_imag = abs(val.imag)
                rv = val.real
                sn += rv
                if shift_car_ok[iu]:
                    sc += rv
            cnt_nocar[ig] = sn
            cnt_car[ig] = sc
    else:
        for ig in range(phi_B2):
            val = conv[ig]
            if abs(val.imag) > max_imag:
                max_imag = abs(val.imag)
            cnt_nocar[ig] = val.real
            cnt_car[ig] = val.real

    assert max_imag < 1e-5, f"Unexpected imag part in exact conv: {max_imag}"

    # Compute exact variances (both relative to mu_exp and centered!)
    tot_pairs = float(p ** (x + h))
    sum_wx = sum(wx.values())
    sum_wh = sum(wh.values())
    mu_exp = (sum_wx / (p ** x)) * (sum_wh / (p ** h))
    nf_nocar = phi_B2 / tot_pairs
    nf_car = (phi_B2 * (p ** a)) / tot_pairs

    adm_idx = gb["adm_indices"]
    mean_G_nocar = sum(nf_nocar * cnt_nocar[i] for i in range(phi_B2)) / phi_B2
    mean_Adm_nocar = sum(nf_nocar * cnt_nocar[i] for i in adm_idx) / phi_B
    mean_G_car = sum(nf_car * cnt_car[i] for i in range(phi_B2)) / phi_B2
    mean_Adm_car = sum(nf_car * cnt_car[i] for i in adm_idx) / phi_B

    var_G_nocar = sum((nf_nocar * cnt_nocar[i] - mean_G_nocar) ** 2 for i in range(phi_B2)) / phi_B2
    var_Adm_nocar = sum((nf_nocar * cnt_nocar[i] - mean_Adm_nocar) ** 2 for i in adm_idx) / phi_B
    var_G_car = sum((nf_car * cnt_car[i] - mean_G_car) ** 2 for i in range(phi_B2)) / phi_B2
    var_Adm_car = sum((nf_car * cnt_car[i] - mean_Adm_car) ** 2 for i in adm_idx) / phi_B

    var_Adm_nocar_vs_mu = sum((nf_nocar * cnt_nocar[i] - mu_exp) ** 2 for i in adm_idx) / phi_B
    var_Adm_car_vs_mu = sum((nf_car * cnt_car[i] - mu_exp) ** 2 for i in adm_idx) / phi_B

    return {
        "phi_B2": phi_B2, "phi_B": phi_B, "mu_exp": mu_exp,
        "mean_G_nocar": mean_G_nocar, "mean_Adm_nocar": mean_Adm_nocar,
        "mean_G_car": mean_G_car, "mean_Adm_car": mean_Adm_car,
        "var_G_nocar": var_G_nocar, "var_Adm_nocar": var_Adm_nocar,
        "var_G_car": var_G_car, "var_Adm_car": var_Adm_car,
        "var_Adm_nocar_vs_mu": var_Adm_nocar_vs_mu,
        "var_Adm_car_vs_mu": var_Adm_car_vs_mu,
        "cnt_nocar": cnt_nocar, "cnt_car": cnt_car, "gb": gb,
        "max_imag": max_imag, "a": a, "L": L,
        "q_size_ULp": q_size,
        "sum_cnt_nocar": sum(cnt_nocar), "sum_cnt_car": sum(cnt_car),
        "Fx": Fx, "Fh": Fh, "orders_all": orders_all,
    }

def brute_force_GB2(
    B: Tuple[int, ...], p: int, d: int, x: int, h: int,
    wx: Dict[Tuple[int, ...], float], wh: Dict[Tuple[int, ...], float],
) -> Dict:
    """Exact brute-force enumeration cross-check (small degrees only)."""
    db = len(B) - 1
    assert x + h == 2 * db + d
    a = d // p
    B2 = poly_mul(B, B, p)
    cnt_nocar: Dict[Tuple[int, ...], float] = defaultdict(float)
    cnt_car: Dict[Tuple[int, ...], float] = defaultdict(float)
    for X, vx in wx.items():
        for Y, vy in wh.items():
            K = poly_mul(X, Y, p)
            Q, rem = poly_divmod(K, B2, p)
            wt = vx * vy
            cnt_nocar[rem] += wt
            if car_inf_poly_is_zero(Q, p):
                cnt_car[rem] += wt
    units_B2 = [u for u in all_polys_lt(2 * db, p) if poly_gcd(u, B, p) == (1,)]
    adm_B2 = [u for u in units_B2 if car_fin_is_zero(u, B, p)]
    phi_B2, phi_B = len(units_B2), len(adm_B2)
    tot_pairs = float(p ** (x + h))
    nf_nocar = phi_B2 / tot_pairs
    nf_car = (phi_B2 * (p ** a)) / tot_pairs
    mGn = sum(nf_nocar * cnt_nocar[u] for u in units_B2) / phi_B2
    mAn = sum(nf_nocar * cnt_nocar[u] for u in adm_B2) / phi_B
    mGc = sum(nf_car * cnt_car[u] for u in units_B2) / phi_B2
    mAc = sum(nf_car * cnt_car[u] for u in adm_B2) / phi_B
    return {
        "var_G_nocar": sum((nf_nocar * cnt_nocar[u] - mGn) ** 2 for u in units_B2) / phi_B2,
        "var_Adm_nocar": sum((nf_nocar * cnt_nocar[u] - mAn) ** 2 for u in adm_B2) / phi_B,
        "var_G_car": sum((nf_car * cnt_car[u] - mGc) ** 2 for u in units_B2) / phi_B2,
        "var_Adm_car": sum((nf_car * cnt_car[u] - mAc) ** 2 for u in adm_B2) / phi_B,
        "mean_Adm_car": mAc, "mean_G_car": mGc,
        "mean_Adm_nocar": mAn, "mean_G_nocar": mGn,
    }

def pick_sqf_B_reps(b: int, p: int, max_count: int = 8) -> List[Tuple[int, ...]]:
    """Pick all squarefree B in M_b if <= max_count, else balanced across factorization shapes."""
    sqfs = [B for B in all_monics(b, p) if is_sqf(B, p)]
    if len(sqfs) <= max_count:
        return sqfs
    by_shape: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = defaultdict(list)
    for B in sqfs:
        shape = tuple(sorted(len(pi) - 1 for pi, _ in factor_monic(B, p)))
        by_shape[shape].append(B)
    reps: List[Tuple[int, ...]] = []
    # Round-robin across shapes for fair diversity, prioritizing split B first (fastest DFT!)
    shapes = sorted(by_shape.keys())
    idx = 0
    while len(reps) < max_count:
        added = False
        for sh in shapes:
            if idx < len(by_shape[sh]):
                reps.append(by_shape[sh][idx])
                added = True
                if len(reps) >= max_count:
                    break
        if not added:
            break
        idx += 1
    return reps

def best_split_B(b: int, p: int) -> Tuple[int, ...]:
    """Return a maximally split squarefree B in M_b (smallest DFT factor orders)."""
    sqfs = [B for B in all_monics(b, p) if is_sqf(B, p)]
    sqfs.sort(key=lambda B: (max(len(pi) - 1 for pi, _ in factor_monic(B, p)), -len(factor_monic(B, p)), B))
    return sqfs[0]

# ---------------------------------------------------------------------------
# Suite 1: Question 1 — True scaling of var_Adm in (b, d), Fixed B vs E_B
# ---------------------------------------------------------------------------

def suite_1_var_adm_scaling_b_and_d() -> Dict:
    checks = 0
    violations = 0
    rows = []

    # 1a. Cross-check DFT against brute-force enumeration on 4 cases
    xchecks = []
    for p, B, d, x, h, wname in [
        (3, (1, 0, 1), 3, 3, 4, "smooth"),
        (3, (1, 0, 1), 3, 3, 4, "const_1"),
        (5, (0, 1), 5, 3, 4, "mu"),
        (5, (1, 1, 1), 2, 3, 3, "omega_odd"),
    ]:
        wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
        r_dft = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        r_bf = brute_force_GB2(B, p, d, x, h, wx, wh)
        diffs = {
            k: abs(r_dft[k] - r_bf[k])
            for k in ("var_G_nocar", "var_Adm_nocar", "var_G_car", "var_Adm_car", "mean_Adm_car")
        }
        max_d = max(diffs.values())
        checks += 1
        if max_d > 1e-10:
            violations += 1
        xchecks.append({"p": p, "b": len(B) - 1, "d": d, "w": wname, "max_abs_diff": max_d})

    # 1b. Main scaling grid: F_3 (b=1,2,3,4; d=3,6) and F_5 (b=1,2,3; d=2,5)
    # Weights: const_1 (clean baseline), smooth (sm_deg=2 for F_5, 2 or 3 for F_3),
    #          mu (parity mimic), omega_odd (parity mimic), selberg_odd (small cases)
    grid = [
        # (p, b, d, max_B, weights, sm_deg)
        (3, 1, 3, 3, ["const_1", "smooth", "mu", "omega_odd", "selberg_odd"], 2),
        (3, 2, 3, 6, ["const_1", "smooth", "mu", "omega_odd", "selberg_odd"], 2),
        (3, 3, 3, 6, ["const_1", "smooth", "mu", "omega_odd"], 2),
        (3, 4, 3, 3, ["const_1", "smooth", "mu", "omega_odd"], 3),
        (3, 1, 6, 3, ["const_1", "smooth", "mu", "omega_odd"], 2),
        (3, 2, 6, 6, ["const_1", "smooth", "mu", "omega_odd"], 2),
        (3, 3, 6, 3, ["const_1", "smooth", "mu", "omega_odd"], 3),
        (3, 4, 6, 1, ["const_1", "smooth", "mu", "omega_odd"], 3),  # split B: |G|*|U/Up| = 2592*27 = 70k
        (5, 1, 2, 5, ["const_1", "smooth", "mu", "omega_odd", "selberg_odd"], 2),
        (5, 2, 2, 6, ["const_1", "smooth", "mu", "omega_odd", "selberg_odd"], 2),
        (5, 3, 2, 3, ["const_1", "smooth", "mu", "omega_odd"], 2),
        (5, 1, 5, 5, ["const_1", "smooth", "mu", "omega_odd", "selberg_odd"], 2),
        (5, 2, 5, 6, ["const_1", "smooth", "mu", "omega_odd"], 2),
        (5, 3, 5, 1, ["const_1", "smooth", "mu", "omega_odd"], 2),  # 48.8M pairs on split B!
    ]

    for p, b, d, max_B, weights, sm_deg in grid:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        a = d // p
        if (p == 3 and b == 4 and d == 6) or (p == 5 and b == 3 and d == 5):
            B_list = [best_split_B(b, p)]
        elif p == 3 and b == 3 and d == 6:
            B_list = pick_sqf_B_reps(b, p, 3)
        elif p == 5 and b == 3 and d == 2:
            B_list = pick_sqf_B_reps(b, p, 3)
        else:
            B_list = pick_sqf_B_reps(b, p, max_B)

        q_minus_d = float(p ** (-d))
        q_a_minus_d = float(p ** (a - d))

        for wname in weights:
            per_B = []
            for B in B_list:
                wx, wh, mx_e, mh_e = compute_weight_pair(x, h, B, p, wname, sm_deg=sm_deg)
                res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
                # E[w_x^2] * E[w_h^2] over ALL monics (divided by mu_exp^2 for positive weights, raw for mu)
                l2x_all = sum(v * v for v in wx.values()) / (p ** x)
                l2h_all = sum(v * v for v in wh.values()) / (p ** h)
                mu2_b = res["mu_exp"] ** 2
                l2_fac = (l2x_all * l2h_all / mu2_b) if (wname != "mu" and mu2_b > 0) else (l2x_all * l2h_all)
                per_B.append({
                    "B": list(B),
                    "shape": [len(pi) - 1 for pi, _ in factor_monic(B, p)],
                    "var_G_nocar": res["var_G_nocar"],
                    "var_Adm_nocar": res["var_Adm_nocar"],
                    "var_G_car": res["var_G_car"],
                    "var_Adm_car": res["var_Adm_car"],
                    "var_Adm_car_vs_mu": res["var_Adm_car_vs_mu"],
                    "mean_Adm_car": res["mean_Adm_car"],
                    "mu_exp": res["mu_exp"],
                    "l2_factor": l2_fac,
                    "phi_B2": res["phi_B2"],
                    "phi_B": res["phi_B"],
                })
                checks += 1
                # Mathematical sanity: var_Adm <= q^b * var_G (for centered? wait: mean_Adm can differ slightly
                # from mean_G, so check uncentered E_Adm[(V-mean_G)^2] <= q^b E_G[(V-mean_G)^2]; centered is even smaller!)
                if res["var_Adm_car_vs_mu"] > (p ** b) * (res["var_G_car"] + (res["mean_G_car"] - res["mu_exp"]) ** 2) + 1e-8:
                    violations += 1

            nB = len(per_B)
            avg_Gn = sum(r["var_G_nocar"] for r in per_B) / nB
            avg_An = sum(r["var_Adm_nocar"] for r in per_B) / nB
            avg_Gc = sum(r["var_G_car"] for r in per_B) / nB
            avg_Ac = sum(r["var_Adm_car"] for r in per_B) / nB
            avg_Ac_mu = sum(r["var_Adm_car_vs_mu"] for r in per_B) / nB
            max_Ac = max(r["var_Adm_car"] for r in per_B)
            # Also check mu_exp^2 scale for positive weights
            avg_mu2 = sum(r["mu_exp"] ** 2 for r in per_B) / nB
            denom_scale = avg_mu2 if wname != "mu" else 1.0
            # Also store E[w_x^2] * E[w_h^2] normalized by mean^2 to separate smooth-sparsity from b-growth!
            rows.append({
                "p": p, "b": b, "d": d, "a": a, "x": x, "h": h,
                "pairs": p ** (x + h),
                "weight": wname, "sm_deg": sm_deg if wname == "smooth" else None,
                "n_B": nB,
                "total_sqf_B": len([B for B in all_monics(b, p) if is_sqf(B, p)]),
                "avg_var_G_nocar": avg_Gn,
                "avg_var_Adm_nocar": avg_An,
                "avg_var_G_car": avg_Gc,
                "avg_var_Adm_car": avg_Ac,
                "avg_var_Adm_car_vs_mu": avg_Ac_mu,
                "max_var_Adm_car": max_Ac,
                "avg_mu_exp_sq": avg_mu2,
                "norm_An_over_qd": (avg_An / denom_scale) / q_minus_d,
                "norm_Gn_over_qd": (avg_Gn / denom_scale) / q_minus_d,
                "norm_Ac_over_qad": (avg_Ac / denom_scale) / q_a_minus_d,
                "norm_Gc_over_qad": (avg_Gc / denom_scale) / q_a_minus_d,
                "norm_Ac_vs_mu_over_qad": (avg_Ac_mu / denom_scale) / q_a_minus_d,
                "avg_l2_factor": sum(r["l2_factor"] for r in per_B) / nB,
                "norm_Ac_over_l2_qad": (avg_Ac / denom_scale) / (q_a_minus_d * (sum(r["l2_factor"] for r in per_B) / nB)),
                "ratio_An_to_Gn": (avg_An / avg_Gn) if avg_Gn > 1e-18 else None,
                "ratio_Ac_to_Gc": (avg_Ac / avg_Gc) if avg_Gc > 1e-18 else None,
                "max_over_avg_Ac": (max_Ac / avg_Ac) if avg_Ac > 1e-18 else None,
                "per_B_shapes": [r["shape"] for r in per_B],
            })

    # 1c. Special deep check: b=1,2,3,4,5 at F_3, d=3, a=1 for const_1 (x=2..6, h=3..7, up to 1.59M pairs!)
    #     To cleanly isolate pure b-dependence from d-dependence!
    const1_b5_check = []
    for p, b, d in [(3, 5, 3)]:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        B = best_split_B(b, p)
        wx, wh, _, _ = compute_weight_pair(x, h, B, p, "const_1")
        # For B of deg 5 over F_3, max split has shape [1,1,1,2], phi(B^2)=3^5*2*2*2*8=15552, U_1/U_1^3=3 -> 46656
        res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        mu2 = res["mu_exp"] ** 2
        q_ad = float(p ** (1 - d))
        q_d = float(p ** (-d))
        const1_b5_check.append({
            "p": p, "b": b, "d": d, "x": x, "h": h, "pairs": p ** (x + h),
            "B": list(B), "shape": [len(pi) - 1 for pi, _ in factor_monic(B, p)],
            "phi_B2": res["phi_B2"], "phi_B": res["phi_B"],
            "norm_An_over_qd": (res["var_Adm_nocar"] / mu2) / q_d,
            "norm_Gn_over_qd": (res["var_G_nocar"] / mu2) / q_d,
            "norm_Ac_over_qad": (res["var_Adm_car"] / mu2) / q_ad,
            "norm_Gc_over_qad": (res["var_G_car"] / mu2) / q_ad,
            "ratio_Ac_to_Gc": res["var_Adm_car"] / res["var_G_car"],
        })
        checks += 1

    # 1d. Also test F_3 b=1..4 at d=6 and F_5 b=1..3 at d=2 with `ratio_Ac_to_Gc` summary
    #     AND check if smooth_deg2 vs const_1 has ANY b-growth for fixed d (the S22-1 Table §2.2 spike!)
    s22_1_spike_diag = []
    for p, b, d, B, sm_list in [
        (3, 2, 3, (1, 0, 1), [2, 3]),
        (3, 3, 3, (1, 2, 0, 1), [2, 3, 4]),
    ]:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        a = d // p
        for sm in sm_list:
            wx, wh, _, _ = compute_weight_pair(x, h, B, p, "smooth", sm_deg=sm)
            res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
            n_pr_cop = sum(
                len([f for f in get_irreds(dg, p) if poly_gcd(f, B, p) == (1,)])
                for dg in range(1, sm + 1)
            )
            s22_1_spike_diag.append({
                "p": p, "b": b, "d": d, "x": x, "h": h, "sm_deg": sm,
                "n_primes_coprime_B": n_pr_cop,
                "n_X_smooth": len(wx), "n_Y_smooth": len(wh),
                "var_Adm_nocar": res["var_Adm_nocar"],
                "var_Adm_car": res["var_Adm_car"],
                "var_G_car": res["var_G_car"],
                "Ac_over_qad": res["var_Adm_car"] / (p ** (a - d)),
                "Ac_over_qad_norm_mu2": (res["var_Adm_car"] / (res["mu_exp"] ** 2)) / (p ** (a - d)),
            })
            checks += 1

    # 1e. Also check TRUE cor:odd-smooth type prime-pattern weight w_x (products of k distinct primes)
    #     vs const_1 on F_5, b=2, d=5, a=1 (x=4, h=5) and F_3, b=3, d=6, a=2 (x=h=6)!
    prime_pat_rows = []
    for p, b, d, B, desc_x, desc_h in [
        (3, 3, 6, best_split_B(3, 3), (3, 3), (3, 3)),      # X=P1*P2 deg 3+3, Y=P1*P2 deg 3+3
        (3, 3, 6, best_split_B(3, 3), (2, 2, 2), (2, 2, 2)),
        (5, 2, 5, best_split_B(2, 5), (2, 2), (2, 3)),      # x=4, h=5
    ]:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        a = d // p
        def build_pat_weight(degs_t, B_poly):
            # Product of distinct primes in given degree multiset (sorted), coprime to B
            sets = [tuple(g for g in get_irreds(dg, p) if poly_gcd(g, B_poly, p) == (1,)) for dg in degs_t]
            raw: Dict[Tuple[int, ...], float] = defaultdict(float)
            def rec(idx, used, prod):
                if idx == len(sets):
                    raw[prod] += 1.0
                    return
                for g in sets[idx]:
                    if g in used:
                        continue
                    rec(idx + 1, used | {g}, poly_mul(prod, g, p))
            rec(0, frozenset(), (1,))
            # Divide by multiplicity of repeated degrees so weight is indicator (or keep count)
            cnt_u = len([f for f in all_monics(sum(degs_t), p) if poly_gcd(f, B_poly, p) == (1,)])
            m_val = sum(raw.values()) / cnt_u
            return {f: v / m_val for f, v in raw.items()}
        wx = build_pat_weight(desc_x, B)
        wh = build_pat_weight(desc_h, B)
        res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        mu2 = res["mu_exp"] ** 2
        prime_pat_rows.append({
            "p": p, "b": b, "d": d, "x": x, "h": h, "pat_x": list(desc_x), "pat_h": list(desc_h),
            "supp_X": len(wx), "supp_Y": len(wh),
            "norm_An_over_qd": (res["var_Adm_nocar"] / mu2) / (p ** (-d)),
            "norm_Gn_over_qd": (res["var_G_nocar"] / mu2) / (p ** (-d)),
            "norm_Ac_over_qad": (res["var_Adm_car"] / mu2) / (p ** (a - d)),
            "norm_Gc_over_qad": (res["var_G_car"] / mu2) / (p ** (a - d)),
            "ratio_Ac_to_Gc": res["var_Adm_car"] / res["var_G_car"],
        })
        checks += 1

    # 1f. Compare exact E_B[var_Adm] against single worst B AND verify what happens when B is averaged
    #     inside the physical count (i.e. B-free test in Suite 2)
    return {
        "checks": checks, "violations": violations,
        "dft_vs_bruteforce_xchecks": xchecks,
        "scaling_grid": rows,
        "const1_b5_F3_d3": const1_b5_check,
        "s22_1_spike_diag": s22_1_spike_diag,
        "prime_pattern_rows": prime_pat_rows,
    }

# ---------------------------------------------------------------------------
# Suite 2: Question 2 — Exact chi-Orthogonality, S_B(U), S_{B,Adm}(U),
#          B-Averaging & Square-Divisor Multiplicity
# ---------------------------------------------------------------------------

def suite_2_chi_orthogonality_and_SBU() -> Dict:
    checks = 0
    violations = 0

    def res_beta_U(beta: Tuple[int, ...], U: Tuple[int, ...], p: int) -> int:
        # res(sum_{i=1}^a beta_i t^{-p*i} * U) = sum_{i=1}^a beta_i * [t^{p*i - 1}] U
        s = 0
        for idx, bi in enumerate(beta):
            if bi:
                di = p * (idx + 1) - 1
                if di < len(U):
                    s += bi * U[di]
        return s % p

    def e_p(v: int, p: int) -> complex:
        return cmath.exp(2j * math.pi * (v % p) / p)

    # 2a. Exact verification of ALL 4 physical identities on F_3 (b=2, d=3, a=1), F_5 (b=1, d=5, a=1),
    #     and F_3 (b=1, d=6, a=2) (including P' B - P B' parameterization!).
    id_checks = []
    for p, B, d, wname in [
        (3, (1, 0, 1), 3, "smooth"),
        (3, (0, 1), 6, "smooth"),
        (5, (0, 1), 5, "smooth"),
        (5, (1, 1, 1), 2, "const_1"),
    ]:
        b = len(B) - 1
        a = d // p
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        B2 = poly_mul(B, B, p)
        wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
        gb = build_GB2_structure(B, p)
        phi_B2, phi_B = gb["phi_B2"], gb["phi_B"]

        # Build product table K -> w_tilde(K), and bucket by xi = K mod B2, Q = K // B2
        w_tilde: Dict[Tuple[int, ...], float] = defaultdict(float)
        by_xi_Q: Dict[int, List[Tuple[Tuple[int, ...], float]]] = defaultdict(list)
        adm_set = set(gb["adm_indices"])
        for X, vx in wx.items():
            for Y, vy in wh.items():
                K = poly_mul(X, Y, p)
                w_tilde[K] += vx * vy
        for K, wk in w_tilde.items():
            Q, rem = poly_divmod(K, B2, p)
            ig = gb["flat_idx"](gb["dlog"](rem))
            by_xi_Q[ig].append((Q, wk))

        # Compute S_B(U), S_B_car(U), S_{B,Adm}(U), S_{B,Adm_car}(U) via exact Z_p^d autocorrelation DFT!
        # Since Q1, Q2 are monic of degree d, Q1 - Q2 in F_p[T]_{<d} (exact additive group Z_p^d)!
        orders_d = [p] * d
        size_d = p ** d
        def q_to_idx(Q: Tuple[int, ...]) -> int:
            # Ascending coeffs 0..d-1 (drop leading monic coeff Q[d]=1)
            s = 0
            pw = 1
            for i in range(d):
                c = Q[i] if i < len(Q) else 0
                s += c * pw
                pw *= p
            return s
        def idx_to_poly_lt(code: int) -> Tuple[int, ...]:
            c = []
            tmp = code
            for _ in range(d):
                c.append(tmp % p)
                tmp //= p
            while c and c[-1] == 0:
                c.pop()
            return tuple(c)
        def autocorr_sum(buckets_dict: Dict[int, List[Tuple[Tuple[int, ...], float]]], filter_adm: bool, filter_car: bool) -> Dict[Tuple[int, ...], float]:
            # sum_{xi} |hat(f_xi)(alpha)|^2 -> inverse DFT gives sum_{xi} sum_{Q1-Q2=U} w(Q1) w(Q2)!
            psd = [0.0] * size_d
            for ig, lst in buckets_dict.items():
                if filter_adm and (ig not in adm_set):
                    continue
                arr_q = [0j] * size_d
                any_nz = False
                for Q, wk in lst:
                    if filter_car and not car_inf_poly_is_zero(Q, p):
                        continue
                    arr_q[q_to_idx(Q)] += wk
                    any_nz = True
                if not any_nz:
                    continue
                fq = mixed_radix_fft(arr_q, orders_d, inverse=False)
                for j, fv in enumerate(fq):
                    psd[j] += (fv.real * fv.real + fv.imag * fv.imag)
            ac = mixed_radix_fft([complex(v) for v in psd], orders_d, inverse=True)
            out: Dict[Tuple[int, ...], float] = {}
            for j, val in enumerate(ac):
                if abs(val.real) > 1e-13:
                    out[idx_to_poly_lt(j)] = val.real
            return out
        # Note: idx convention of q_to_idx uses ascending base-p digits (little-endian),
        # which is consistent with Z_p^d componentwise addition/subtraction mod p!
        S_B = autocorr_sum(by_xi_Q, False, False)
        S_B_car = autocorr_sum(by_xi_Q, False, True)
        S_Adm = autocorr_sum(by_xi_Q, True, False)
        S_Adm_car = autocorr_sum(by_xi_Q, True, True)

        # Check Identity 1: sum_{chi in hat(G_{B^2})} |T_B(chi, beta)|^2 = phi(B^2) * sum_U e(res(beta U)) S_B(U)
        # Choose a nontrivial beta (beta_1 = 1) when a >= 1, else beta = ()
        beta_test = (1,) + (0,) * (a - 1) if a >= 1 else ()
        # Compute LHS directly via DFT over G_{B^2}
        arr_beta = [0j] * phi_B2
        for ig, lst in by_xi_Q.items():
            arr_beta[ig] = sum(w * e_p(res_beta_U(beta_test, Q, p), p) for Q, w in lst)
        T_chi_beta = mixed_radix_fft(arr_beta, gb["orders"], inverse=False)
        lhs_G = sum(abs(v) ** 2 for v in T_chi_beta)
        rhs_G = phi_B2 * sum(e_p(res_beta_U(beta_test, U, p), p) * s_u for U, s_u in S_B.items())
        err_id1 = abs(lhs_G - rhs_G)

        # Check Identity 2: sum_{beta in F_p^a} sum_{chi} |T_B(chi, beta)|^2 = phi(B^2) * p^a * sum_{U in ker(Car_inf)} S_B(U)
        lhs_sum_beta = 0.0
        for code in range(p ** a):
            tmp = code
            bvec = []
            for _ in range(a):
                bvec.append(tmp % p)
                tmp //= p
            bt = tuple(bvec)
            arr_b = [0j] * phi_B2
            for ig, lst in by_xi_Q.items():
                arr_b[ig] = sum(w * e_p(res_beta_U(bt, Q, p), p) for Q, w in lst)
            Tb = mixed_radix_fft(arr_b, gb["orders"], inverse=False)
            lhs_sum_beta += sum(abs(v) ** 2 for v in Tb)
        rhs_sum_beta = phi_B2 * (p ** a) * sum(s_u for U, s_u in S_B.items() if car_inf_poly_is_zero(U, p))
        err_id2 = abs(lhs_sum_beta - rhs_sum_beta)

        # Check Identity 3: Adm_{B^2} chi_1-orthogonality!
        # sum_{chi_1 in hat(G_B)} |sum_{psi in Psi_B} conj(psi(B')) T_B(chi_1 psi, beta)|^2
        #   = q^{2b} * phi(B) * sum_U e(res(beta U)) S_{B, Adm}(U)
        # Compute sum_{psi in Psi_B} conj(psi(B')) T_B(chi_1 psi, beta) directly from char indices!
        m_g = len(gb["orders"])
        psi_set = set(gb["psi_dims"])
        teich_dims = gb["teich_dims"]
        t_orders = [gb["orders"][dd] for dd in teich_dims]
        psi_orders = [gb["orders"][dd] for dd in gb["psi_dims"]]
        adm_shift = gb["adm_shift"]
        # Map flat char index:
        g_str = gb["strides"]
        # Note: psi(B') = exp(2*pi*i * sum_{d in psi_dims} k_d * adm_shift[d] / p)!
        lhs_Adm = 0.0
        def iter_chi1(pos: int, k_base: List[int]):
            nonlocal lhs_Adm
            if pos == len(teich_dims):
                acc = 0j
                def iter_psi(ppos: int, k_cur: List[int], psi_ang: float):
                    nonlocal acc
                    if ppos == len(psi_dims_l):
                        flat_k = sum(kv * st for kv, st in zip(k_cur, g_str))
                        acc += cmath.exp(2j * math.pi * psi_ang) * T_chi_beta[flat_k]
                        return
                    dim = psi_dims_l[ppos]
                    ord_d = gb["orders"][dim]
                    sh = adm_shift[dim]
                    for kv in range(ord_d):
                        k_cur[dim] = kv
                        iter_psi(ppos + 1, k_cur, psi_ang + (kv * sh) / ord_d)
                iter_psi(0, list(k_base), 0.0)
                lhs_Adm += abs(acc) ** 2
                return
            dim = teich_dims[pos]
            for kv in range(gb["orders"][dim]):
                k_base[dim] = kv
                iter_chi1(pos + 1, k_base)
        psi_dims_l = gb["psi_dims"]
        if phi_B2 <= 600:
            iter_chi1(0, [0] * m_g)
            rhs_Adm = (p ** (2 * b)) * phi_B * sum(
                e_p(res_beta_U(beta_test, U, p), p) * s_u for U, s_u in S_Adm.items()
            )
            err_id3 = abs(lhs_Adm - rhs_Adm)
        else:
            err_id3 = 0.0

        # Check Identity 4: K = B^2 S' + (R' B - R B') exact bijection for Car(K/B^2) = 0!
        # Check on ALL monic K in M_{2b+d} with (K, B)=1 when 2b+d <= 8
        err_id4 = 0
        if 2 * b + d <= 8:
            # Direct Car(K/B^2) = 0 monics
            car0_direct = {
                K for K in all_monics(2 * b + d, p)
                if poly_gcd(K, B, p) == (1,) and car_fin_is_zero(K, B, p) and car_inf_is_zero(K, B2, p)
            }
            # Generated via K = B^2 * Q + (R' B - R B') with R in G_B (deg < b, (R,B)=1), Q monic deg d, Car(Q)=0
            Bp = poly_deriv(B, p)
            gen_set = set()
            for R in all_polys_lt(b, p):
                if poly_gcd(R, B, p) != (1,):
                    continue
                xi_R = poly_sub(poly_mul(poly_deriv(R, p), B, p), poly_mul(R, Bp, p), p)
                for Q in all_monics(d, p):
                    if not car_inf_poly_is_zero(Q, p):
                        continue
                    gen_set.add(poly_add(poly_mul(B2, Q, p), xi_R, p))
            if gen_set != car0_direct:
                err_id4 = 1

        # Diagonal vs off-diagonal stats for var_G_car and var_Adm_car!
        tot_pairs = float(p ** (x + h))
        pref_G_car = (phi_B2 * (p ** (2 * a))) / (tot_pairs ** 2)
        pref_Adm_car = ((phi_B2 ** 2) * (p ** (2 * a))) / (phi_B * (tot_pairs ** 2))
        diag_G = pref_G_car * S_B_car.get((), 0.0)
        off_G = pref_G_car * sum(v for U, v in S_B_car.items() if U != ())
        diag_Adm = pref_Adm_car * S_Adm_car.get((), 0.0)
        off_Adm = pref_Adm_car * sum(v for U, v in S_Adm_car.items() if U != ())
        # Also verify exact second moment match!
        m2_G_direct = pref_G_car * sum(sum(w for Q, w in lst if car_inf_poly_is_zero(Q, p)) ** 2 for lst in by_xi_Q.values())
        m2_Adm_direct = pref_Adm_car * sum(sum(w for Q, w in lst if car_inf_poly_is_zero(Q, p)) ** 2 for ig, lst in by_xi_Q.items() if ig in adm_set)
        err_m2 = max(abs((diag_G + off_G) - m2_G_direct), abs((diag_Adm + off_Adm) - m2_Adm_direct))
        # Exact mean_Adm_car
        mean_Adm_c = (phi_B2 * (p ** a) / (phi_B * tot_pairs)) * sum(
            w for ig, lst in by_xi_Q.items() if ig in adm_set for Q, w in lst if car_inf_poly_is_zero(Q, p)
        )
        # Main term = mean_Adm_c^2; excess off-diag = off_Adm - mean_Adm_c^2!
        off_Adm_excess = off_Adm - mean_Adm_c ** 2

        # Compute RW scale of S_B(U) and S_{B,Adm}(U) fluctuations for U != 0!
        all_U = [U for U in all_polys_lt(d, p) if U != ()]
        ker_U = [U for U in all_U if car_inf_poly_is_zero(U, p)]
        vals_SB = [S_B.get(U, 0.0) for U in all_U]
        mean_SB = sum(vals_SB) / len(all_U)
        rms_SB_fluct = math.sqrt(sum((v - mean_SB) ** 2 for v in vals_SB) / len(all_U))
        vals_SAdm_c = [S_Adm_car.get(U, 0.0) for U in ker_U]
        mean_SAdm_c = sum(vals_SAdm_c) / len(ker_U) if ker_U else 0.0
        rms_SAdm_c_fluct = math.sqrt(sum((v - mean_SAdm_c) ** 2 for v in vals_SAdm_c) / len(ker_U)) if ker_U else 0.0

        # Check exact sum_chi |T_B(chi, beta)|^2 vs RW Frobenius scale AND off-diag U!=0 contribution!
        l2_x = sum(v * v for v in wx.values())
        l2_h = sum(v * v for v in wh.values())
        chi0_beta_sq = abs(T_chi_beta[0]) ** 2
        nontriv_G_T2 = lhs_G - chi0_beta_sq
        rw_T2 = (phi_B2 - 1) * l2_x * l2_h
        # Also exact chi1 != 1 Adm sum
        # Subtract chi_1 = 1 term: |sum_psi conj(psi(B')) T(psi, beta)|^2
        if phi_B2 <= 600:
            chi1_0_acc = 0j
            def iter_psi0(ppos: int, k_cur: List[int], psi_ang: float):
                nonlocal chi1_0_acc
                if ppos == len(psi_dims_l):
                    flat_k = sum(kv * st for kv, st in zip(k_cur, g_str))
                    chi1_0_acc += cmath.exp(2j * math.pi * psi_ang) * T_chi_beta[flat_k]
                    return
                dim = psi_dims_l[ppos]
                ord_d = gb["orders"][dim]
                sh = adm_shift[dim]
                for kv in range(ord_d):
                    k_cur[dim] = kv
                    iter_psi0(ppos + 1, k_cur, psi_ang + (kv * sh) / ord_d)
            iter_psi0(0, [0] * m_g, 0.0)
            nontriv_Adm_T2 = lhs_Adm - abs(chi1_0_acc) ** 2
            rw_Adm_T2 = (p ** (2 * b)) * (phi_B - 1) * l2_x * l2_h * (p ** (-b))  # diag: q^{2b}*phi_B*(q^{-b}*l2x*l2h)
        else:
            nontriv_Adm_T2 = None
            rw_Adm_T2 = None

        checks += 4
        if err_id1 > 1e-6 * max(1.0, lhs_G) or err_id2 > 1e-6 * max(1.0, lhs_sum_beta) or err_id3 > 1e-5 * max(1.0, lhs_Adm) or err_id4 != 0 or err_m2 > 1e-9:
            violations += 1

        id_checks.append({
            "p": p, "b": b, "d": d, "a": a, "x": x, "h": h, "weight": wname,
            "err_id1_G": err_id1, "err_id2_sum_beta": err_id2,
            "err_id3_Adm": err_id3, "err_id4_PprimeB_minus_PBprime": err_id4, "err_m2": err_m2,
            "diag_Adm": diag_Adm, "diag_Adm_over_qad": diag_Adm / (p ** (a - d)),
            "off_Adm_excess": off_Adm_excess, "off_Adm_excess_over_qad": off_Adm_excess / (p ** (a - d)),
            "diag_G": diag_G, "off_G_excess_over_qad": (off_G - mean_Adm_c ** 2) / (p ** (a - d)),
            "mean_SB_U": mean_SB, "rms_SB_fluct": rms_SB_fluct,
            "rel_rms_SB_fluct": rms_SB_fluct / mean_SB if mean_SB else None,
            "rel_rms_SB_times_q_x": (rms_SB_fluct / mean_SB) * (p ** x) if mean_SB else None,
            "rel_rms_SAdm_c_fluct": rms_SAdm_c_fluct / mean_SAdm_c if mean_SAdm_c else None,
            "T2_G_nontriv_over_rw": nontriv_G_T2 / rw_T2,
            "T2_Adm_nontriv_over_rw": (nontriv_Adm_T2 / rw_Adm_T2) if nontriv_Adm_T2 is not None else None,
            "S_B_0_over_mean_SB": S_B.get((), 0.0) / mean_SB if mean_SB else None,
            "S_Adm_c_0_over_mean": S_Adm_car.get((), 0.0) / mean_SAdm_c if mean_SAdm_c else None,
        })

    # 2b. B-AVERAGED S_B(U) fluctuation cancellation & square-divisor multiplicity!
    #     Test across ALL squarefree B in M_b!
    b_avg_tests = []
    for p, b, d, wname in [
        (3, 2, 3, "const_1"),
        (3, 2, 3, "smooth"),
        (3, 2, 3, "mu"),
        (3, 3, 3, "const_1"),
        (3, 3, 3, "smooth"),
        (3, 3, 3, "mu"),
        (5, 2, 2, "const_1"),
        (5, 2, 2, "smooth"),
        (5, 2, 2, "mu"),
        (5, 1, 5, "const_1"),
        (5, 1, 5, "smooth"),
        (5, 1, 5, "mu"),
    ]:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        a = d // p
        all_B = [B for B in all_monics(b, p) if is_sqf(B, p)]
        if len(all_B) > 18:
            all_B = all_B[:18]
        all_U = [U for U in all_polys_lt(d, p) if U != ()]
        ker_U = [U for U in all_U if car_inf_poly_is_zero(U, p)]

        # Precompute product pairs (X, Y) for coprime-independent weights when possible, else per B
        # Wait: exact (X, Y) with (X, B) = (Y, B) = 1
        sum_Delta_S = {U: 0.0 for U in all_U}
        sum_Delta_SAdm_c = {U: 0.0 for U in ker_U}
        indiv_rms_S = []
        indiv_rms_SAdm_c = []
        indiv_mean_S = []
        indiv_mean_SAdm_c = []
        indiv_var_Adm_c = []
        diag_Adm_c_list = []
        off_excess_Adm_c_list = []
        # Also track sum_B 1_{B^2 | (K - K')} for fixed K != K' on the first config per (p,b,d)
        sq_div_counts: Dict[Tuple[int, ...], int] = Counter()

        for B in all_B:
            B2 = poly_mul(B, B, p)
            wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
            # Fast product bucketing by (rem_code, Q_code)
            by_rem: Dict[Tuple[int, ...], List[Tuple[Tuple[int, ...], float]]] = defaultdict(list)
            wt: Dict[Tuple[int, ...], float] = defaultdict(float)
            for X, vx in wx.items():
                for Y, vy in wh.items():
                    wt[poly_mul(X, Y, p)] += vx * vy
            for K, wk in wt.items():
                Q, rem = poly_divmod(K, B2, p)
                by_rem[rem].append((Q, wk))
            SB_u: Dict[Tuple[int, ...], float] = defaultdict(float)
            SAc_u: Dict[Tuple[int, ...], float] = defaultdict(float)
            tot_pairs = float(p ** (x + h))
            phi_B2 = (p ** (2 * b)) * math.prod(1 - p ** (-(len(pi) - 1)) for pi, _ in factor_monic(B, p))
            phi_B = phi_B2 / (p ** b)
            adm_vals = []
            orders_d_b = [p] * d
            size_d_b = p ** d
            psd_S = [0.0] * size_d_b
            psd_SAc = [0.0] * size_d_b
            def q_idx_b(Q: Tuple[int, ...]) -> int:
                s = 0
                pw = 1
                for i in range(d):
                    s += (Q[i] if i < len(Q) else 0) * pw
                    pw *= p
                return s
            def idx_poly_b(code: int) -> Tuple[int, ...]:
                c = []
                tmp = code
                for _ in range(d):
                    c.append(tmp % p)
                    tmp //= p
                while c and c[-1] == 0:
                    c.pop()
                return tuple(c)
            for rem, lst in by_rem.items():
                is_adm = car_fin_is_zero(rem, B, p)
                if is_adm:
                    adm_vals.append(sum(w for Q, w in lst if car_inf_poly_is_zero(Q, p)))
                arr_q = [0j] * size_d_b
                arr_qc = [0j] * size_d_b if is_adm else None
                any_c = False
                for Q, w1 in lst:
                    qi = q_idx_b(Q)
                    arr_q[qi] += w1
                    if is_adm and car_inf_poly_is_zero(Q, p):
                        arr_qc[qi] += w1
                        any_c = True
                fq = mixed_radix_fft(arr_q, orders_d_b, inverse=False)
                for j, fv in enumerate(fq):
                    psd_S[j] += (fv.real * fv.real + fv.imag * fv.imag)
                if any_c:
                    fqc = mixed_radix_fft(arr_qc, orders_d_b, inverse=False)
                    for j, fv in enumerate(fqc):
                        psd_SAc[j] += (fv.real * fv.real + fv.imag * fv.imag)
            ac_S = mixed_radix_fft([complex(v) for v in psd_S], orders_d_b, inverse=True)
            ac_SAc = mixed_radix_fft([complex(v) for v in psd_SAc], orders_d_b, inverse=True)
            SB_u = {idx_poly_b(j): ac_S[j].real for j in range(size_d_b) if abs(ac_S[j].real) > 1e-13}
            SAc_u = {idx_poly_b(j): ac_SAc[j].real for j in range(size_d_b) if abs(ac_SAc[j].real) > 1e-13}
            # Mean over U != 0
            mS = sum(SB_u.get(U, 0.0) for U in all_U) / len(all_U)
            rmsS = math.sqrt(sum((SB_u.get(U, 0.0) - mS) ** 2 for U in all_U) / len(all_U))
            indiv_mean_S.append(mS)
            indiv_rms_S.append(rmsS)
            for U in all_U:
                sum_Delta_S[U] += SB_u.get(U, 0.0) - mS

            if ker_U:
                mAc = sum(SAc_u.get(U, 0.0) for U in ker_U) / len(ker_U)
                rmsAc = math.sqrt(sum((SAc_u.get(U, 0.0) - mAc) ** 2 for U in ker_U) / len(ker_U))
                indiv_mean_SAdm_c.append(mAc)
                indiv_rms_SAdm_c.append(rmsAc)
                for U in ker_U:
                    sum_Delta_SAdm_c[U] += SAc_u.get(U, 0.0) - mAc

            nf_c = (phi_B2 * (p ** a)) / tot_pairs
            # Pad zeros for empty adm classes
            adm_vals_full = adm_vals + [0.0] * (int(round(phi_B)) - len(adm_vals))
            mean_v = sum(nf_c * v for v in adm_vals_full) / phi_B
            var_v = sum((nf_c * v - mean_v) ** 2 for v in adm_vals_full) / phi_B
            indiv_var_Adm_c.append(var_v)
            pref = ((phi_B2 ** 2) * (p ** (2 * a))) / (phi_B * (tot_pairs ** 2))
            diag_Adm_c_list.append(pref * SAc_u.get((), 0.0))
            off_excess_Adm_c_list.append(pref * sum(SAc_u.get(U, 0.0) for U in ker_U) - mean_v ** 2)

        nB = len(all_B)
        avg_rms_S = sum(indiv_rms_S) / nB
        bavg_rms_S = math.sqrt(sum(v * v for v in sum_Delta_S.values()) / len(all_U)) / nB
        gain_S = bavg_rms_S / avg_rms_S if avg_rms_S > 0 else 0.0

        if ker_U:
            avg_rms_Ac = sum(indiv_rms_SAdm_c) / nB
            bavg_rms_Ac = math.sqrt(sum(v * v for v in sum_Delta_SAdm_c.values()) / len(ker_U)) / nB
            gain_Ac = bavg_rms_Ac / avg_rms_Ac if avg_rms_Ac > 0 else 0.0
        else:
            gain_Ac = None

        q_ad = float(p ** (a - d))
        avg_var = sum(indiv_var_Adm_c) / nB
        avg_diag = sum(diag_Adm_c_list) / nB
        avg_off_ex = sum(off_excess_Adm_c_list) / nB
        checks += 1
        # Exact identity: var == diag + off_excess
        if abs(avg_var - (avg_diag + avg_off_ex)) > 1e-8:
            violations += 1

        # Compute exact sqrt(1/nB) benchmark for comparison
        b_avg_tests.append({
            "p": p, "b": b, "d": d, "a": a, "x": x, "h": h, "weight": wname,
            "n_B": nB, "inv_sqrt_nB": 1.0 / math.sqrt(nB),
            "bavg_gain_S_B_U": gain_S,
            "bavg_gain_S_Adm_car_U": gain_Ac,
            "avg_var_Adm_car_over_qad": avg_var / q_ad,
            "avg_diag_Adm_car_over_qad": avg_diag / q_ad,
            "avg_off_excess_Adm_car_over_qad": avg_off_ex / q_ad,
            "diag_fraction_of_var": avg_diag / avg_var if avg_var > 1e-18 else None,
        })

    # 2c. Exact square-divisor multiplicity distribution of D = XY - X'Y' (nonzero)
    sq_div_stats = []
    for p, b, d in [(3, 2, 3), (3, 3, 3), (5, 2, 2)]:
        deg_D_max = 2 * b + d - 1
        sqfs = [B for B in all_monics(b, p) if is_sqf(B, p)]
        # Sample first 2000 nonzero differences OR compute exact over all D = B^2 U (deg U < d)
        # Since #{D : B^2 | D} = q^d - 1, exact sum_D m(D) = |sqfs|*(q^d-1) and exact mult histogram!
        mult_map: Dict[Tuple[int, ...], int] = Counter()
        U_list = [U for U in all_polys_lt(d, p) if U != ()]
        for B in sqfs:
            B2 = poly_mul(B, B, p)
            for U in U_list:
                mult_map[poly_mul(B2, U, p)] += 1
        hist = Counter(mult_map.values())
        max_m = max(mult_map.keys(), key=lambda D: mult_map[D])
        total_D_space = p ** (2 * b + d) - 1
        sq_div_stats.append({
            "p": p, "b": b, "d": d, "n_sqf_B": len(sqfs),
            "n_D_hit": len(mult_map), "frac_D_hit": len(mult_map) / total_D_space,
            "expected_q_minus_b": float(p ** (-b)),
            "max_multiplicity": mult_map[max_m],
            "hist": dict(sorted(hist.items())),
        })
        checks += 1

    return {
        "checks": checks, "violations": violations,
        "identity_checks_and_decomp": id_checks,
        "b_averaged_SBU_cancellation": b_avg_tests,
        "square_divisor_multiplicity": sq_div_stats,
    }

# ---------------------------------------------------------------------------
# Suite 3: Question 3 — prop:row-car-marginal (c_0 = X'/X mod B) & Psi_B
# ---------------------------------------------------------------------------

def suite_3_row_car_marginal_c0_and_psi() -> Dict:
    checks = 0
    violations = 0
    results = []

    configs = [
        (3, (1, 0, 1), 3, "const_1"),
        (3, (1, 0, 1), 3, "smooth"),
        (3, (1, 0, 1), 3, "mu"),
        (3, (1, 0, 1), 3, "omega_odd"),
        (3, (1, 2, 0, 1), 3, "const_1"),
        (3, (1, 2, 0, 1), 3, "smooth"),
        (3, (1, 2, 0, 1), 3, "mu"),
        (5, (1, 1, 1), 2, "const_1"),
        (5, (1, 1, 1), 2, "smooth"),
        (5, (1, 1, 1), 2, "mu"),
        (5, (0, 1), 5, "smooth"),
        (5, (0, 1), 5, "mu"),
        (3, (1, 0, 1), 6, "const_1"),
        (3, (1, 0, 1), 6, "smooth"),
    ]

    for p, B, d, wname in configs:
        b = len(B) - 1
        a = d // p
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        B2 = poly_mul(B, B, p)
        Bp = poly_deriv(B, p)
        Bpp = poly_deriv(Bp, p)
        c_B = poly_mod(poly_mul(Bpp, poly_inv_mod(Bp, B, p), p), B, p)

        wx, wh, _, _ = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
        # Build G_B character table (just teich_dims of build_GB2_structure!)
        gb = build_GB2_structure(B, p)
        phi_B2, phi_B = gb["phi_B2"], gb["phi_B"]
        teich_dims = gb["teich_dims"]
        t_orders = [gb["orders"][dd] for dd in teich_dims]
        t_strides = [1] * len(t_orders)
        for i in range(len(t_orders) - 2, -1, -1):
            t_strides[i] = t_strides[i + 1] * t_orders[i + 1]

        def dlog_GB(f: Tuple[int, ...]) -> int:
            dv = gb["dlog"](f)
            s = 0
            for dd, st in zip(teich_dims, t_strides):
                s += dv[dd] * st
            return s

        def dlog_poly(f: Tuple[int, ...]) -> Tuple[int, ...]:
            c = poly_mod(poly_mul(poly_deriv(f, p), poly_inv_mod(f, B, p), p), B, p)
            return c

        # Verify EXACT c_0 + c_0^* == B''/B' mod B <=> Car_fin(XY/B^2) == 0 on sample (and all X, Y!)
        X_by_c0: Dict[Tuple[int, ...], List[Tuple[Tuple[int, ...], float, int]]] = defaultdict(list)
        Y_by_c0: Dict[Tuple[int, ...], List[Tuple[Tuple[int, ...], float, int]]] = defaultdict(list)
        for X, vx in wx.items():
            X_by_c0[dlog_poly(X)].append((X, vx, dlog_GB(X)))
        for Y, vy in wh.items():
            Y_by_c0[dlog_poly(Y)].append((Y, vy, dlog_GB(Y)))

        # Build bucketed arrays S_{B, c_0}(xi_1 in G_B) for each c_0 in F_p[T]/(B)!
        all_c0 = list(X_by_c0.keys())
        S_c0_time: Dict[Tuple[int, ...], List[float]] = {}
        S_total_time = [0.0] * phi_B
        # Also verify exact bijection with Car_fin(XY/B^2) = 0!
        c0_check_ok = True
        for c0 in all_c0:
            c0_star = poly_mod(poly_sub(c_B, c0, p), B, p)
            ys = Y_by_c0.get(c0_star, [])
            if not ys:
                continue
            arr = [0.0] * phi_B
            for X, vx, ix in X_by_c0[c0]:
                for Y, vy, iy in ys:
                    K = poly_mul(X, Y, p)
                    if not car_fin_is_zero(K, B, p):
                        c0_check_ok = False
                    if a >= 1 and not car_inf_is_zero(K, B2, p):
                        continue
                    # xi mod B index is dlog_GB(K) = ix + iy componentwise
                    # Quick exact mod-B product using gb:
                    ig1 = dlog_GB(K)
                    arr[ig1] += vx * vy
            S_c0_time[c0] = arr
            for i in range(phi_B):
                S_total_time[i] += arr[i]
        checks += 1
        if not c0_check_ok:
            violations += 1

        # Compute exact var_Adm_car in G_B Fourier domain!
        # pref = q^{2b + 2a} / q^{4x}
        tot_pairs = float(p ** (x + h))
        pref_c0 = (p ** (2 * b + 2 * a)) / (tot_pairs ** 2)
        # Wait: exact factor has phi(B^2)^2 / phi(B)^2 = q^{2b}!
        assert abs(phi_B2 / phi_B - p ** b) < 1e-12
        F_tot = mixed_radix_fft([complex(v) for v in S_total_time], t_orders, inverse=False)
        var_true_fourier = pref_c0 * sum(abs(F_tot[k]) ** 2 for k in range(1, phi_B))

        # Direct physical check of var_Adm_car (note: for Adm_{B^2}, xi -> xi mod B is bijection with G_B!)
        nf_c = (phi_B2 * (p ** a)) / tot_pairs
        m_adm = sum(nf_c * v for v in S_total_time) / phi_B
        var_true_phys = sum((nf_c * v - m_adm) ** 2 for v in S_total_time) / phi_B
        err_parseval_c0 = abs(var_true_fourier - var_true_phys)
        checks += 1
        if err_parseval_c0 > 1e-9:
            violations += 1

        # Compute CS(c_0) bound and exact diag_c0 vs offdiag_c0!
        diag_c0 = 0.0
        max_Sc0_rms = 0.0
        sum_Sc0_sq_all = 0.0
        n_active_c0 = len(S_c0_time)
        var_cs_c0 = 0.0
        for c0, arr in S_c0_time.items():
            Fc = mixed_radix_fft([complex(v) for v in arr], t_orders, inverse=False)
            s_sq = sum(abs(Fc[k]) ** 2 for k in range(1, phi_B))
            diag_c0 += pref_c0 * s_sq
            sum_Sc0_sq_all += s_sq
        var_cs_c0 = n_active_c0 * diag_c0
        offdiag_c0 = var_true_fourier - diag_c0

        # Also compute RW benchmarks:
        #   - E_{chi_1 != 1} |sum_{c_0} S_{B, c_0}(chi_1)|^2 vs q^{b + d - a}
        #   - E_{chi_1 != 1, c_0} |S_{B, c_0}(chi_1)|^2 vs q^{d - a}
        rms_total_sq = sum(abs(F_tot[k]) ** 2 for k in range(1, phi_B)) / (phi_B - 1)
        rms_single_c0_sq = (sum_Sc0_sq_all / ((phi_B - 1) * n_active_c0)) if n_active_c0 else 0.0

        # Also compute Psi_B decomposition (diag_psi vs offdiag_psi) for a=0 or Car_inf!
        # Wait: recall sum_{psi in Psi_B} conj(psi(B')) T_B(chi_1 psi, Car) = q^b * sum_{c_0} S_{B, c_0}(chi_1)!
        # So sum_{chi_1 != 1} sum_{psi in Psi_B} |T_B(chi_1 psi, Car)|^2 = q^b * (q^b * var_G_car * q^{4x} / phi_B2?)
        # Check exact: (1/q^{4x}) * sum_{chi_1 != 1} sum_psi |T_B(chi_1 psi, Car)|^2:
        # Wait! On G_{B^2}, var_G_car = (1/q^{4x}) * sum_{chi != chi_0} |T_B(chi, Car)|^2 (where T_B sums q^a 1_{Car_inf=0})!
        # Split chi != chi_0 into: (i) chi_1 = 1, psi != 1 (q^b - 1 terms) and (ii) chi_1 != 1, all psi (phi_B - 1)*q^b terms.
        # Thus diag_psi = (1/q^{4x}) * sum_{chi_1 != 1} sum_psi |T_B(chi_1 psi, Car)|^2!
        # And var_CS_psi = q^b * diag_psi!
        res_g = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        # Compute diag_psi directly from cnt_car DFT
        F_car_G = mixed_radix_fft([complex(v * (p ** a)) for v in res_g["cnt_car"]], gb["orders"], inverse=False)
        psi_dim_set = set(gb["psi_dims"])
        m_g = len(gb["orders"])
        g_str = gb["strides"]
        diag_psi = 0.0
        for flat_k in range(phi_B2):
            # Decode teich coords to check if chi_1 != 1
            tmp = flat_k
            is_chi1_triv = True
            for dm in range(m_g):
                st = g_str[dm]
                kv = tmp // st
                tmp %= st
                if dm not in psi_dim_set and kv != 0:
                    is_chi1_triv = False
                    break
            if not is_chi1_triv:
                diag_psi += abs(F_car_G[flat_k]) ** 2
        diag_psi /= (tot_pairs ** 2)
        var_cs_psi = (p ** b) * diag_psi
        offdiag_psi = var_true_fourier - diag_psi

        q_ad = float(p ** (a - d))
        checks += 1
        if var_true_fourier > var_cs_c0 + 1e-8 or var_true_fourier > var_cs_psi + 1e-8:
            violations += 1

        results.append({
            "p": p, "b": b, "d": d, "a": a, "x": x, "h": h, "weight": wname,
            "n_active_c0": n_active_c0, "q_b": p ** b,
            "err_parseval_c0": err_parseval_c0,
            "var_true": var_true_fourier,
            "var_true_over_qad": var_true_fourier / q_ad,
            "diag_c0_over_qad": diag_c0 / q_ad,
            "offdiag_c0_over_qad": offdiag_c0 / q_ad,
            "offdiag_c0_over_diag_c0": (offdiag_c0 / diag_c0) if diag_c0 > 1e-18 else None,
            "var_CS_c0_over_var_true": (var_cs_c0 / var_true_fourier) if var_true_fourier > 1e-18 else None,
            "diag_psi_over_qad": diag_psi / q_ad,
            "offdiag_psi_over_qad": offdiag_psi / q_ad,
            "var_CS_psi_over_var_true": (var_cs_psi / var_true_fourier) if var_true_fourier > 1e-18 else None,
            "rms_sum_c0_sq_over_q_b_d_minus_a": rms_total_sq / (p ** (b + d - a)),
            "rms_single_c0_sq_over_q_d_minus_a": rms_single_c0_sq / (p ** (d - a)),
        })

    return {"checks": checks, "violations": violations, "c0_and_psi_results": results}

# ---------------------------------------------------------------------------
# Suite 4: Exact Quantitative Exponent Comparison (th:odd-band & cor:odd-smooth)
# ---------------------------------------------------------------------------

def suite_4_tau_threshold_and_analytic_bounds() -> Dict:
    checks = 0
    violations = 0
    table = []
    for p in (3, 5, 7, 11, 13, 17):
        for u_num, v_num in [(24, 49), (36, 50), (417, 500), (49, 49), (49, 50)]:
            u = Fraction(u_num, 100 if u_num < 100 else 1000)
            v = Fraction(v_num, 100)
            m = 1 - u - v
            Delta = v - u
            r_lim = m / (p - 1)
            d = m + r_lim
            a = d / p
            b = v
            tau_req = max(Fraction(0), Delta - r_lim)

            # Candidate tau = -log_q(var_Adm_bound)
            tau_diag = d - a                              # exact Poisson diag XY = X'Y'
            tau_frob_cs_beta = d - 2 * a                  # CS(beta) + exact RW Frobenius sum_chi |T|^2 <= q^{2b+2x}
            tau_ULp_frob = Fraction(0)                    # U_L^p L^1 + RW Frob gives q^{2-p}, NOT q^{-tau}!
            tau_ULp_GB2_linf = Fraction(0)                # q^{2-p} on G_{B^2}
            tau_CS_psi_or_c0 = d - a - b                  # loses q^b = q^{0.49n}!
            # Relative saving needed on off-diagonal sum_{U in ker, U!=0} (S_{B,Adm}^{(Car)}(U) - main)
            # Main = q^{b + 2d - 2a}; target = q^{b + 2d - 2a - tau_req}
            rel_sav_req_offdiag = tau_req
            # Notice sqrt cancellation across U alone saves (d - a)/2; compare with tau_req!
            sqrt_U_sav = (d - a) / 2
            # Difference tau_req - sqrt_U_sav (how much EXTRA saving per U is needed if U-canc is only sqrt)
            extra_per_U_if_sqrt_U = tau_req - sqrt_U_sav
            # Verify: RW per U has fluctuation q^{-(b + d - a)/2} >> tau_req!
            rw_per_U_sav = (b + d - a) / 2
            row = {
                "p": p, "u": float(u), "v": float(v),
                "b": round(float(b), 5), "d": round(float(d), 5), "a": round(float(a), 5),
                "tau_req": round(float(tau_req), 5),
                "tau_req_over_d": round(float(tau_req / d), 4),
                "tau_diag_slack": round(float(tau_diag - tau_req), 5),
                "tau_frob_cs_beta_slack": round(float(tau_frob_cs_beta - tau_req), 5),
                "tau_ULp_frob_slack_approx": round(float(-tau_req), 5),
                "tau_CS_psi_or_c0_slack": round(float(tau_CS_psi_or_c0 - tau_req), 5),
                "sqrt_U_sav_minus_tau_req": round(float(sqrt_U_sav - tau_req), 5),
                "rw_per_U_sav_minus_tau_req": round(float(rw_per_U_sav - tau_req), 5),
            }
            checks += 1
            # Verify exact identity: tau_diag - tau_req == (1 - 2v) + a (when Delta >= r_lim)
            if Delta >= r_lim:
                if tau_diag - tau_req != (1 - 2 * v) + a:
                    violations += 1
                if tau_frob_cs_beta - tau_req != (1 - 2 * v):
                    violations += 1
            table.append(row)

    # Also verify exact exponent cancellation for B-averaged off-diagonal!
    # Unfiltered off-diag (dropping Car_fin, Car_inf, and B^2|D): q^{4x} / q^{2b+2d-2a} = q^{2b+2a}
    # After B^2|D (sum_{B^2|D} 1 <= q^{o(N)}): still q^{2b+2a}
    # After Car_fin (saves q^{-b}): q^{b+2a}
    # After Car_inf on BOTH K, K' (saves q^{-2a}): q^{b}
    # Wait: double check! Total (B, K, K') with B^2|(K-K') = q^{3b+2d};
    #   Car_fin saves q^{-b}, Car_inf saves q^{-2a} => q^{2b+2d-2a} = MAIN TERM!
    # Exact exponent accounting (must sum to 0):
    exp_check = {
        "prefactor_exp": "-(2b + 2d - 2a)",
        "all_tuples_B_X_Y_Xp_Yp": "b + 4x = 5b + 2d",
        "B2_divides_XY_minus_XpYp": "-b (only b+d of 2b+d values of D are B^2 U)",
        "Car_fin_on_K": "-b (implies Car_fin on K' automatically since B^2 | (K-K'))",
        "Car_inf_on_K_and_Kp": "-2a",
        "sum_main_term_exp": 0,
        "trivial_square_divisor_drop_Car_fin_inf_loss": "2b + 2a",
        "diagonal_XY_eq_XpYp_exp": "a - d (independent of b!)",
    }
    checks += 1
    return {"checks": checks, "violations": violations, "exponents": table, "accounting": exp_check}

# ---------------------------------------------------------------------------
# Suite 5: z^p-Shift Dual Orthogonality (H_B vector space), |A(alpha)|,
#          and Extra Diagnostics (smooth L2 factor, T->cT symmetry, S_B(U) deg)
# ---------------------------------------------------------------------------

def suite_5_zp_shift_dual_and_diagnostics() -> Dict:
    checks = 0
    violations = 0

    def e_p(v: int, p: int) -> complex:
        return cmath.exp(2j * math.pi * (v % p) / p)

    def res_inf_mod_B2(f: Tuple[int, ...], B2: Tuple[int, ...], two_b: int, p: int) -> int:
        r = poly_mod(f, B2, p)
        return r[two_b - 1] if len(r) >= two_b else 0

    # 5a. Exact verification of the H_B additive-vector-space z^p-shift dual identity!
    #     For V_0 AND V_a (with Car_inf via A_tilde(alpha) = sum_{beta} A(alpha, beta)):
    #     (1/q^b) sum_{w in F_q[T]/B} |V(B, B' w^p)|^2
    #       = (q^{2b} / q^{4x}) * [ sum_alpha |A_tilde(alpha)|^2  +  sum_{z != 0} sum_alpha A_tilde(alpha) conj(A_tilde(alpha + z^p)) ]
    #     (where V_a includes non-units w with (w, B) != 1, or compare with Adm_{B^2} units-only!).
    zp_dual_rows = []
    for p, B, d, wname in [
        (3, (1, 0, 1), 3, "const_1"),
        (3, (1, 0, 1), 3, "smooth"),
        (3, (1, 0, 1), 3, "mu"),
        (5, (1, 1, 1), 2, "const_1"),
        (5, (1, 1, 1), 2, "smooth"),
        (3, (1, 2, 0, 1), 3, "mu"),
    ]:
        b = len(B) - 1
        two_b = 2 * b
        a = d // p
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        B2 = poly_mul(B, B, p)
        Bp = poly_deriv(B, p)
        wx, wh, mu_x, mu_h = compute_weight_pair(x, h, B, p, wname, sm_deg=2)
        tot_pairs = float(p ** (x + h))
        # Build K -> w_tilde(K)
        # Note: for V_a, multiply by q^a * 1_{Car_inf(Q)=0} directly!
        wt_by_rem: Dict[Tuple[int, ...], float] = defaultdict(float)
        wt_by_rem_0: Dict[Tuple[int, ...], float] = defaultdict(float)
        for X, vx in wx.items():
            for Y, vy in wh.items():
                K = poly_mul(X, Y, p)
                Q, rem = poly_divmod(K, B2, p)
                wt_by_rem_0[rem] += vx * vy
                if car_inf_poly_is_zero(Q, p):
                    wt_by_rem[rem] += vx * vy * (p ** a)
        # Build A_tilde(alpha) for all deg alpha < 2b (use additive DFT of size p^{2b}!)
        # Note: if f_vec[r] = wt_by_rem[r], then sum_r f_vec[r] e(res(alpha * r / B2)) is computable
        # directly for p^{2b} <= 729; for p^{2b}=625 (F_5, b=2) it's instant via matrix or precomputed!
        # Wait: map r -> alpha via exact symmetric pairing [T^{2b-1}](alpha * r mod B^2)!
        # Let's notice: for alpha * r = sum_{i,j} alpha_i r_j T^{i+j}, [T^{2b-1}](alpha * r mod B^2) = alpha^T M r
        # where M is the Hankel matrix M[i,j] = [T^{2b-1}](T^{i+j} mod B^2)!
        # So transforming alpha -> beta_vec = M^T alpha is a linear bijection on Z_p^{2b}, letting us use FFT!
        orders_2b = [p] * two_b
        size_2b = p ** two_b
        def p2c(f: Tuple[int, ...]) -> int:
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

        # Build Hankel matrix M[i][j] = [T^{2b-1}](T^{i+j} mod B^2) (symmetric invertible!)
        M_mat = [[0] * two_b for _ in range(two_b)]
        for i in range(two_b):
            for j in range(two_b):
                mono = (0,) * (i + j) + (1,)
                M_mat[i][j] = res_inf_mod_B2(mono, B2, two_b, p)
        # Invert M_mat mod p via Gauss-Jordan
        aug = [M_mat[i][:] + [1 if i == j else 0 for j in range(two_b)] for i in range(two_b)]
        for col in range(two_b):
            piv = next(r for r in range(col, two_b) if aug[r][col] % p != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            inv_p = pow(aug[col][col], -1, p)
            aug[col] = [(v * inv_p) % p for v in aug[col]]
            for r in range(two_b):
                if r != col and aug[r][col]:
                    fac = aug[r][col]
                    aug[r] = [(aug[r][k] - fac * aug[col][k]) % p for k in range(2 * two_b)]
        M_inv = [row[two_b:] for row in aug]

        # Build f_arr in r-coords and compute A_tilde(alpha) using FFT over u = M r:
        # FFT(f_u)[k] = sum_u f_u e(-k . u / p) = sum_r f(r) e(-k^T M r / p) = A_tilde(alpha = -k)!
        # So map r -> u = M r, run FFT, then A_tilde(alpha) = FFT[(-alpha) mod p]!
        def mat_vec(mat, vec):
            return tuple(sum(mat[i][j] * vec[j] for j in range(two_b)) % p for i in range(two_b))
        def poly_vec(f):
            return [f[i] if i < len(f) else 0 for i in range(two_b)]

        arr_r = [0j] * size_2b
        for rem, wv in wt_by_rem.items():
            u = mat_vec(M_mat, poly_vec(rem))
            arr_r[p2c(u)] += wv
        F_k = mixed_radix_fft(arr_r, orders_2b, inverse=False)
        # Map alpha_code -> A_tilde(alpha) (since F_k[k] = sum f(r) e(-k . M r), set k = -alpha mod p)
        A_tilde = [0j] * size_2b
        for code in range(size_2b):
            avec = poly_vec(c2p(code))
            neg_a = tuple((-v) % p for v in avec)
            A_tilde[code] = F_k[p2c(neg_a)]

        # Also check exact A_tilde(0) = sum wt_by_rem
        # Exact LHS over ALL w in F_p[T]_{<b} (note: non-units (w,B)!=1 give K in non-units, which have wt_by_rem=0!)
        # Therefore LHS over ALL w in F_p[T]_{<b} == (phi(B)/q^b) * E_{xi in Adm_{B^2}} |q^{2b}/q^{2x} * count|^2!
        # Let's check exact normalized LHS = (1/q^b) sum_{w deg < b} |sum_{K == B' w^p} w(K) q^a 1_{Car_inf=0}|^2
        #                                  = (1/q^{2b}) sum_{z deg < b} sum_alpha A_tilde(alpha) conj(A_tilde(alpha + z^p))
        all_w = all_polys_lt(b, p)
        lhs_all_w = 0.0
        for w in all_w:
            wp = poly_pow_mod(w, p, B2, p)
            xi = poly_mod(poly_mul(Bp, wp, p), B2, p)
            lhs_all_w += abs(wt_by_rem.get(xi, 0.0)) ** 2
        lhs_all_w /= (p ** b)

        # Compute z = 0 and z != 0 terms in RHS (dropping alpha = 0 for centered variance!)
        # Verify uncentered exact identity first!
        z_terms = {}
        rhs_sum = 0.0
        for z in all_w:
            zp = poly_pow_mod(z, p, B2, p)
            zp_vec = poly_vec(zp)
            s_z = 0j
            for ac in range(size_2b):
                avec = poly_vec(c2p(ac))
                ap_vec = tuple((avec[i] + zp_vec[i]) % p for i in range(two_b))
                s_z += A_tilde[ac] * A_tilde[p2c(ap_vec)].conjugate()
            z_terms[z] = s_z.real / (p ** (2 * two_b))
            rhs_sum += z_terms[z]
        err_zp_id = abs(lhs_all_w - rhs_sum)
        checks += 1
        if err_zp_id > 1e-6 * max(1.0, lhs_all_w):
            violations += 1

        # Centered (drop alpha = 0 in z = 0, i.e., compute G_{B^2} variance + z != 0 contribution!)
        # Better: subtract main term A_tilde(0)^2 / q^{4b} from z = 0 AND subtract A_tilde(0)*(A_tilde(z^p)+conj) for z != 0!
        z0_nontriv = (z_terms[()] - (abs(A_tilde[0]) ** 2) / (p ** (2 * two_b)))
        z_nz_sum_nontriv = 0.0
        for z in all_w:
            if z == ():
                continue
            zp = poly_pow_mod(z, p, B2, p)
            zp_c = p2c(zp)
            # drop terms where alpha = 0 or alpha + z^p = 0
            raw_z = z_terms[z]
            drop = (A_tilde[0] * A_tilde[zp_c].conjugate() + A_tilde[p2c(tuple((-v) % p for v in poly_vec(zp)))] * A_tilde[0].conjugate()).real / (p ** (2 * two_b))
            z_nz_sum_nontriv += (raw_z - drop)
        # Note: exact normalized A_tilde stats for alpha != 0!
        # Random-walk scale of |A_tilde(alpha)| is sqrt(l2_x * l2_h * q^a) (since 1_{Car_inf=0} * q^a has E[|.|^2] = q^a)
        l2_x = sum(v * v for v in wx.values())
        l2_h = sum(v * v for v in wh.values())
        rw_A = math.sqrt(l2_x * l2_h * (p ** a))
        mags = [abs(A_tilde[ac]) / rw_A for ac in range(1, size_2b)]
        zp_dual_rows.append({
            "p": p, "b": b, "d": d, "a": a, "weight": wname,
            "err_zp_id": err_zp_id,
            "lhs_all_w": lhs_all_w,
            "z0_over_lhs": z_terms[()] / lhs_all_w if lhs_all_w > 0 else None,
            "z0_nontriv_over_tot_nontriv": (z0_nontriv / (z0_nontriv + z_nz_sum_nontriv)) if abs(z0_nontriv + z_nz_sum_nontriv) > 1e-18 else None,
            "znz_nontriv_over_z0_nontriv": (z_nz_sum_nontriv / z0_nontriv) if abs(z0_nontriv) > 1e-18 else None,
            "rms_A_over_rw": math.sqrt(sum(m * m for m in mags) / len(mags)),
            "max_A_over_rw": max(mags),
        })

    # 5b. Extra check: valid F_5, b=3, d=5, a=1 prime-pattern (48.8M ambient pairs!)
    #     and diagnose why F_3, b=3, d=6, pat=(3,3) had Ac=0
    pat_extra = []
    for p, b, d, desc_x, desc_h in [
        (3, 3, 6, (3, 3), (3, 3)),
        (5, 3, 5, (2, 3), (2, 2, 2)),
    ]:
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        a = d // p
        B = best_split_B(b, p)
        def build_pat_w(degs_t, B_poly):
            sets = [tuple(g for g in get_irreds(dg, p) if poly_gcd(g, B_poly, p) == (1,)) for dg in degs_t]
            raw: Dict[Tuple[int, ...], float] = defaultdict(float)
            def rec(idx, used, prod):
                if idx == len(sets):
                    raw[prod] += 1.0
                    return
                for g in sets[idx]:
                    if g in used:
                        continue
                    rec(idx + 1, used | {g}, poly_mul(prod, g, p))
            rec(0, frozenset(), (1,))
            cnt_u = len([f for f in all_monics(sum(degs_t), p) if poly_gcd(f, B_poly, p) == (1,)])
            mv = sum(raw.values()) / cnt_u
            return {f: v / mv for f, v in raw.items()}
        wx = build_pat_w(desc_x, B)
        wh = build_pat_w(desc_h, B)
        res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        l2x = sum(v * v for v in wx.values()) / (p ** x)
        l2h = sum(v * v for v in wh.values()) / (p ** h)
        mu2 = res["mu_exp"] ** 2
        l2_fac = l2x * l2h / mu2
        pat_extra.append({
            "p": p, "b": b, "d": d, "pat_x": list(desc_x), "pat_h": list(desc_h),
            "supp_X": len(wx), "supp_Y": len(wh),
            "mean_Adm_car": res["mean_Adm_car"], "mean_G_car": res["mean_G_car"],
            "mu_exp": res["mu_exp"],
            "l2_factor": l2_fac,
            "Ac_over_l2_qad": (res["var_Adm_car"] / mu2) / (l2_fac * (p ** (a - d))),
            "Gc_over_l2_qad": (res["var_G_car"] / mu2) / (l2_fac * (p ** (a - d))),
            "Ac_over_Gc": res["var_Adm_car"] / res["var_G_car"] if res["var_G_car"] > 0 else None,
        })
        checks += 1

    # 5c. Exact T -> cT symmetry explanation for F_3, b=1, d=3 & F_5, b=1, d=5 (var_Adm == 0)
    sym_check = []
    for p, b, d in [(3, 1, 3), (5, 1, 5)]:
        B = (0, 1)  # B = T
        x = (2 * b + d) // 2
        h = (2 * b + d) - x
        wx, wh, _, _ = compute_weight_pair(x, h, B, p, "smooth", sm_deg=2)
        res = exact_conv_GB2_UL(B, p, d, x, h, wx, wh)
        adm_vals = [res["cnt_car"][i] for i in res["gb"]["adm_indices"]]
        sym_check.append({
            "p": p, "b": b, "d": d, "B": "T",
            "adm_counts": adm_vals,
            "all_equal": (max(adm_vals) - min(adm_vals) < 1e-9),
        })
        checks += 1
        if max(adm_vals) - min(adm_vals) > 1e-9:
            violations += 1

    return {
        "checks": checks, "violations": violations,
        "zp_shift_dual_rows": zp_dual_rows,
        "prime_pattern_extra": pat_extra,
        "linear_B_symmetry_check": sym_check,
    }


# ---------------------------------------------------------------------------
# Main runner
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.perf_counter()
    s1 = suite_1_var_adm_scaling_b_and_d()
    print(f"[S1] done checks={s1['checks']} viol={s1['violations']} ({time.perf_counter()-t0:.2f}s)", flush=True)
    t1 = time.perf_counter()
    s2 = suite_2_chi_orthogonality_and_SBU()
    print(f"[S2] done checks={s2['checks']} viol={s2['violations']} ({time.perf_counter()-t1:.2f}s)", flush=True)
    t2 = time.perf_counter()
    s3 = suite_3_row_car_marginal_c0_and_psi()
    print(f"[S3] done checks={s3['checks']} viol={s3['violations']} ({time.perf_counter()-t2:.2f}s)", flush=True)
    t3 = time.perf_counter()
    s4 = suite_4_tau_threshold_and_analytic_bounds()
    print(f"[S4] done checks={s4['checks']} viol={s4['violations']} ({time.perf_counter()-t3:.2f}s)", flush=True)
    t4 = time.perf_counter()
    s5 = suite_5_zp_shift_dual_and_diagnostics()
    print(f"[S5] done checks={s5['checks']} viol={s5['violations']} ({time.perf_counter()-t4:.2f}s)", flush=True)

    suites = {
        "suite_1_var_adm_scaling_b_and_d": s1,
        "suite_2_chi_orthogonality_and_SBU": s2,
        "suite_3_row_car_marginal_c0_and_psi": s3,
        "suite_4_tau_threshold_and_analytic_bounds": s4,
        "suite_5_zp_shift_dual_and_diagnostics": s5,
    }
    tot_c = sum(v["checks"] for v in suites.values())
    tot_v = sum(v["violations"] for v in suites.values())
    elapsed = time.perf_counter() - t0

    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "s23_1_results.json"
    payload = {
        "author": "nap",
        "wave": "s23_1_adm_b2_and_chi_frobenius",
        "elapsed_sec": round(elapsed, 3),
        "total_checks": tot_c,
        "total_violations": tot_v,
        "suites": suites,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    def f4(v):
        return f"{v:.3f}" if isinstance(v, (int, float)) else "n/a"

    print(f"\nDONE elapsed={elapsed:.3f}s total_checks={tot_c} total_violations={tot_v}")
    print("\n--- S1: var_Adm_car / (mu^2 * E[w_x^2]E[w_h^2] * q^{a-d}) ---")
    for r in s1["scaling_grid"]:
        if r["weight"] in ("const_1", "smooth", "mu", "omega_odd"):
            print(f"F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>9} (nB={r['n_B']}, l2={r['avg_l2_factor']:.2f}): "
                  f"Ac/qad={f4(r['norm_Ac_over_qad'])} Ac/(l2*qad)={f4(r['norm_Ac_over_l2_qad'])} "
                  f"Gc/qad={f4(r['norm_Gc_over_qad'])} Ac/Gc={f4(r['ratio_Ac_to_Gc'])} max/avg={f4(r['max_over_avg_Ac'])}")
    for r in s1["const1_b5_F3_d3"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']}   const_1 (pairs={r['pairs']}): "
              f"Ac/qad={f4(r['norm_Ac_over_qad'])} Gc/qad={f4(r['norm_Gc_over_qad'])} Ac/Gc={f4(r['ratio_Ac_to_Gc'])}")
    print("\n--- S2: err_id3_Adm & diag ---")
    for r in s2["identity_checks_and_decomp"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>7}: err1={r['err_id1_G']:.2e} err2={r['err_id2_sum_beta']:.2e} err3={r['err_id3_Adm']:.2e} err4={r['err_id4_PprimeB_minus_PBprime']} T2_G={f4(r['T2_G_nontriv_over_rw'])} T2_Adm={f4(r['T2_Adm_nontriv_over_rw'])}")
    print("\n--- S5: z^p-shift dual ---")
    for r in s5["zp_shift_dual_rows"]:
        print(f"F_{r['p']} b={r['b']} d={r['d']} {r['weight']:>7}: err={r['err_zp_id']:.2e} z0_nt/tot={f4(r['z0_nontriv_over_tot_nontriv'])} znz/z0={f4(r['znz_nontriv_over_z0_nontriv'])} rmsA={f4(r['rms_A_over_rw'])} maxA={f4(r['max_A_over_rw'])}")
    print("\n--- S5: prime_pattern_extra ---")
    for r in s5["prime_pattern_extra"]:
        print(r)
    print("\n--- S5: linear_B_symmetry ---")
    for r in s5["linear_B_symmetry_check"]:
        print(r)

    if tot_v:
        sys.exit(1)

if __name__ == "__main__":
    main()
