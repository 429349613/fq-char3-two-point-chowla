#!/usr/bin/env python3
"""
Wave S22-1: Hostile Audit of hexagon:2612.01695v1 Bridge, New U_L^p Quotient
Theorem, and Four-Weapon Attack on Bottom 2/(p+2) Car_inf Digits & Car_fin Gap.
Author: nap
Pure Python 3 stdlib only. Run with: py -3 -B -I scripts/exp_s22_1_car_inf.py
"""
from __future__ import annotations

import cmath
import json
import math
import random
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

# ---------------------------------------------------------------------------
# Finite-field polynomial arithmetic over F_p[T] (ascending coeffs)
# ---------------------------------------------------------------------------

def poly_add(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_sub(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_mul(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_divmod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    rem = list(a)
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    if len(rem) - 1 < db:
        return (), tuple(rem)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = (rem[i] * inv_lb) % p
        if c:
            q[i - db] = c
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - c * b[j]) % p
    while rem and rem[-1] == 0:
        rem.pop()
    while q and q[-1] == 0:
        q.pop()
    return tuple(q), tuple(rem)

def poly_mod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    return poly_divmod(a, b, p)[1]

def poly_gcd(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    x, y = tuple(a), tuple(b)
    while y:
        x, y = y, poly_mod(x, y, p)
    if not x:
        return ()
    inv = pow(x[-1], -1, p)
    return tuple((c * inv) % p for c in x)

def poly_deriv(a: Sequence[int], p: int) -> Tuple[int, ...]:
    res = [(i * a[i]) % p for i in range(1, len(a))]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_pow_mod(base: Sequence[int], exp: int, mod: Sequence[int], p: int) -> Tuple[int, ...]:
    res: Tuple[int, ...] = (1,)
    b = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        e >>= 1
    return res

def poly_xgcd(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    old_r, r = tuple(a), tuple(b)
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
    scale = lambda u: tuple((c * inv) % p for c in u)
    return scale(old_r), scale(old_s), scale(old_t)

def poly_inv_mod(a: Sequence[int], m: Sequence[int], p: int) -> Tuple[int, ...]:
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

def get_irreds(d: int, p: int) -> List[Tuple[int, ...]]:
    key = (d, p)
    if key not in _IRRED_CACHE:
        _IRRED_CACHE[key] = [f for f in all_monics(d, p) if is_irred(f, p)]
    return _IRRED_CACHE[key]

def factor_monic(f: Tuple[int, ...], p: int) -> List[Tuple[Tuple[int, ...], int]]:
    factors: List[Tuple[Tuple[int, ...], int]] = []
    cur = f
    d = len(cur) - 1
    if d == 0:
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
    return factors

def largest_prime_deg(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    return max((len(g) - 1 for g, _ in facs), default=0)

def is_sqf(f: Tuple[int, ...], p: int) -> bool:
    return all(e == 1 for _, e in factor_monic(f, p))

def car_fin_is_zero(K: Sequence[int], B: Sequence[int], p: int) -> bool:
    """Exact check of finite poles of Car(K/B^2)=0 for squarefree B and (K,B)=1."""
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    Kp = poly_deriv(K, p)
    fin = poly_sub(poly_mul(Kp, Bp, p), poly_mul(K, Bpp, p), p)
    return poly_mod(fin, B, p) == ()

def car_inf_is_zero(K: Sequence[int], B2: Sequence[int], p: int) -> bool:
    Q, _ = poly_divmod(K, B2, p)
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    return True

def e_p(x: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (x % p) / p)

def unit_group_chars_prime_sq(pi: Tuple[int, ...], p: int):
    """Exact unit group structure for (F_p[T]/pi^2)^x when pi is irreducible monic."""
    dpi = len(pi) - 1
    q_pi = p ** dpi
    pi2 = poly_mul(pi, pi, p)
    # G_{pi^2} = G_{pi} x (1 + pi * F_p[T]/(pi))
    # First find generator of F_{q_pi}^x lifted to pi^2 with g^{q_pi-1} == 1 mod pi^2
    elems_pi = [u for u in all_polys_lt(dpi, p) if u]
    order = q_pi - 1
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
    for g in elems_pi:
        if all(poly_pow_mod(g, order // qd, pi, p) != (1,) for qd in pdivs):
            gen0 = g
            break
    assert gen0 is not None
    # Teichmuller lift: gen = gen0^p mod pi^2 (Wait: gen0^{q_pi} == gen0 mod pi, and (gen0^{q_pi})^p? Wait: g = gen0^{q_pi} has g^{q_pi-1} == 1 mod pi^2 when dpi=1; in general g = gen0^{p^dpi} satisfies g' == 0 mod pi, so g^{q_pi - 1} = (gen0^{q_pi - 1})^{p^dpi} == 1 mod pi^2!)
    gen = poly_pow_mod(gen0, q_pi, pi2, p)
    assert poly_pow_mod(gen, order, pi2, p) == (1,)
    # Powers of gen mod pi^2
    teich_dlog = {}
    teich_pow = []
    cur = (1,)
    for k in range(order):
        teich_dlog[poly_mod(cur, pi, p)] = k
        teich_pow.append(cur)
        cur = poly_mod(poly_mul(cur, gen, p), pi2, p)
    # For any unit u mod pi^2: let u0 = u mod pi, k = teich_dlog[u0], then u * gen^{-k} = 1 + pi * v mod pi^2
    def dlog(u: Tuple[int, ...]) -> Tuple[int, ...]:
        um = poly_mod(u, pi2, p)
        u0 = poly_mod(um, pi, p)
        k = teich_dlog[u0]
        inv_tk = teich_pow[(order - k) % order]
        quot = poly_mod(poly_mul(um, inv_tk, p), pi2, p)
        diff = poly_sub(quot, (1,), p)
        v, rem = poly_divmod(diff, pi, p)
        assert rem == ()
        v_coeffs = tuple(v[i] if i < len(v) else 0 for i in range(dpi))
        return (k,) + v_coeffs

    orders = [order] + [p] * dpi
    char_vecs = []
    # Recursive enumeration of character vectors
    def rec(idx: int, cur_v: List[int]):
        if idx == len(orders):
            char_vecs.append(tuple(cur_v))
            return
        for c in range(orders[idx]):
            cur_v.append(c)
            rec(idx + 1, cur_v)
            cur_v.pop()
    rec(0, [])
    def eval_char(cv: Tuple[int, ...], dv: Tuple[int, ...]) -> complex:
        ang = 0.0
        for c, d, o in zip(cv, dv, orders):
            ang += (c * d) / o
        return cmath.exp(2j * math.pi * ang)
    return pi2, dlog, orders, char_vecs, eval_char

def adm_coset_check(B: Tuple[int, ...], p: int) -> Tuple[bool, int, int]:
    """Verify Adm_{B^2} = {B' * w^p mod B^2 : w in G_B} exact equality."""
    B2 = poly_mul(B, B, p)
    db = len(B) - 1
    Bp = poly_deriv(B, p)
    units_B = [u for u in all_polys_lt(db, p) if poly_gcd(u, B, p) == (1,)]
    units_B2 = [u for u in all_polys_lt(2 * db, p) if poly_gcd(u, B, p) == (1,)]
    adm_direct = {u for u in units_B2 if car_fin_is_zero(u, B, p)}
    coset = set()
    for w in units_B:
        wp = poly_pow_mod(w, p, B2, p)
        coset.add(poly_mod(poly_mul(Bp, wp, p), B2, p))
    return (adm_direct == coset and len(adm_direct) == len(units_B)), len(units_B2), len(adm_direct)

# ---------------------------------------------------------------------------
# Truncated formal power series U_L = (1 + s F_p[s]) / (s^{L+1})
# ---------------------------------------------------------------------------

def s_mul(a: Tuple[int, ...], b: Tuple[int, ...], L: int, p: int) -> Tuple[int, ...]:
    r = [0] * (L + 1)
    for i in range(L + 1):
        ai = a[i]
        if ai:
            for j in range(L + 1 - i):
                r[i + j] = (r[i + j] + ai * b[j]) % p
    return tuple(r)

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
    # a[0] == 1
    r = [0] * (L + 1)
    r[0] = 1
    for n in range(1, L + 1):
        acc = 0
        for i in range(1, n + 1):
            acc = (acc + a[i] * r[n - i]) % p
        r[n] = (-acc) % p
    return tuple(r)

def poly_top_s(f: Tuple[int, ...], L: int) -> Tuple[int, ...]:
    """Return top_L(f) = (1, f_{deg-1}, ..., f_{deg-L}) in U_L (0-padded below const term)."""
    deg = len(f) - 1
    return tuple(f[deg - i] if deg - i >= 0 else 0 for i in range(L + 1))

def build_UL_structure(L: int, p: int):
    """Build exact abelian group basis for U_L = (1 + s F_p[s]) / (s^{L+1}).

    Basis: for each j in 1..L with p \nmid j, generator g_j = 1 + s^j
    has order p^{e_j} where e_j = min{e >= 1 : j * p^e > L}.
    Because (1 + s^j)^p = 1 + s^{p j} in char p, this is an EXACT direct product!
    """
    basis_j = []
    orders = []
    gens = []
    gen_inv_pows = []  # gen_inv_pows[idx][c] = g_j^{-c}
    prod_ord = 1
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
        prod_ord *= ord_j
    assert prod_ord == p ** L, f"Order mismatch: {prod_ord} vs {p**L}"

    # Fast dlog by peeling powers of p: for level r = 0, 1, ..., peel digits j * p^r
    # Collect pairs (pos = j * p^r, idx_in_basis, p_pow = p^r) sorted by pos
    peel_steps = []
    for idx, (j, ord_j) in enumerate(zip(basis_j, orders)):
        pw = 1
        while j * pw <= L:
            peel_steps.append((j * pw, idx, pw))
            pw *= p
    peel_steps.sort()

    def dlog(u: Tuple[int, ...]) -> Tuple[int, ...]:
        cur = u
        exps = [0] * len(basis_j)
        for pos, idx, pw in peel_steps:
            c = cur[pos]
            if c:
                # Multiply by g_j^{-c * pw} so cur[pos] becomes 0 without affecting earlier positions
                exps[idx] = (exps[idx] + c * pw) % orders[idx]
                cur = s_mul(cur, gen_inv_pows[idx][c * pw], L, p)
        assert cur == (1,) + (0,) * L, f"dlog residual {cur}"
        return tuple(exps)

    def from_dlog(exps: Tuple[int, ...]) -> Tuple[int, ...]:
        cur = (1,) + (0,) * L
        for idx, c in enumerate(exps):
            if c:
                cur = s_mul(cur, s_pow(gens[idx], c, L, p), L, p)
        return cur

    # Quotient U_L / U_L^p: element g_j^{p} generates U_L^p! So chi annihilates U_L^p iff
    # p | (ord_j / p) * k_j? No: chi(g_j^p) = exp(2 pi i k_j * p / ord_j) = 1 iff (ord_j / p) | k_j!
    # Equivalently, k_j is a multiple of ord_j // p! (There are exactly p choices per basis_j!)
    quot_k_choices = [[m * (o // p) for m in range(p)] for o in orders]
    # Also verify exact order of U_L^p = p^{L // p}
    ul_p_order = 1
    for o in orders:
        ul_p_order *= (o // p)
    assert ul_p_order == p ** (L // p)
    assert (p ** L) // ul_p_order == p ** (L - L // p)

    # Precompute strides for mixed-radix indexing of dlog arrays
    strides = [1] * len(orders)
    for i in range(len(orders) - 2, -1, -1):
        strides[i] = strides[i + 1] * orders[i + 1]

    def mixed_radix_dft(arr: List[complex], inverse: bool = False) -> List[complex]:
        """Exact separable mixed-radix abelian DFT over Z_{o_0} x ... x Z_{o_{m-1}}."""
        N = len(arr)
        cur = list(arr)
        sign = 1.0 if inverse else -1.0
        for dim, ord_d in enumerate(orders):
            if ord_d == 1:
                continue
            stride = strides[dim]
            block = ord_d * stride
            tw = [[cmath.exp(2j * math.pi * sign * k * a / ord_d) for a in range(ord_d)] for k in range(ord_d)]
            nxt = [0j] * N
            for base in range(0, N, block):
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
            invN = 1.0 / N
            cur = [v * invN for v in cur]
        return cur

    def mixed_radix_quot_dft(arr: List[complex], conj_phase: bool = False) -> List[complex]:
        """Fast DFT of arr indexed by U_L evaluated ONLY on characters k in (U_L / U_L^p)^.
        If conj_phase=False: computes sum_u arr[u] * conj(eta_k(u))  (used for f_hat).
        If conj_phase=True:  computes sum_u arr[u] * eta_k(u)        (used for A(chi, eta)).
        Output has length p^{len(orders)} = |U_L / U_L^p|.
        """
        cur = list(arr)
        cur_orders = list(orders)
        for dim in range(len(cur_orders)):
            ord_d = cur_orders[dim]
            if ord_d == p:
                continue
            stride = 1
            for dd in range(dim + 1, len(cur_orders)):
                stride *= cur_orders[dd]
            outer = 1
            for dd in range(dim):
                outer *= cur_orders[dd]
            nxt = [0j] * (outer * p * stride)
            for ob in range(outer):
                in_base = ob * ord_d * stride
                out_base = ob * p * stride
                for a in range(ord_d):
                    am = a % p
                    src = in_base + a * stride
                    dst = out_base + am * stride
                    for off in range(stride):
                        nxt[dst + off] += cur[src + off]
            cur = nxt
            cur_orders[dim] = p
        m = len(cur_orders)
        sgn = 1.0 if conj_phase else -1.0
        tw = [[cmath.exp(2j * math.pi * sgn * k * a / p) for a in range(p)] for k in range(p)]
        p_strides = [p ** (m - 1 - d) for d in range(m)]
        for dim in range(m):
            stride = p_strides[dim]
            block = p * stride
            nxt = [0j] * len(cur)
            for base in range(0, len(cur), block):
                for off in range(stride):
                    vals = [cur[base + a * stride + off] for a in range(p)]
                    for k in range(p):
                        twk = tw[k]
                        s = 0j
                        for a in range(p):
                            v = vals[a]
                            if v:
                                s += v * twk[a]
                        nxt[base + k * stride + off] = s
            cur = nxt
        return cur

    def eval_char_idx(exps: Tuple[int, ...], k_idx: Tuple[int, ...]) -> complex:
        ang = 0.0
        for c, k, o in zip(exps, k_idx, orders):
            ang += (c * k) / o
        return cmath.exp(2j * math.pi * ang)

    return {
        "L": L, "p": p, "basis_j": basis_j, "orders": orders, "gens": gens,
        "strides": strides, "ul_p_order": ul_p_order,
        "quot_k_choices": quot_k_choices,
        "dlog": dlog, "from_dlog": from_dlog,
        "mixed_radix_dft": mixed_radix_dft,
        "mixed_radix_quot_dft": mixed_radix_quot_dft,
        "eval_char_idx": eval_char_idx,
    }

def car_inf_series_is_zero(g: Tuple[int, ...], L: int, p: int) -> bool:
    """For d = p*a, L = p*(a-1)+1, Car_inf(g)=0 checks g[1]=g[p+1]=...=g[L]=0."""
    for idx in range(1, L + 1, p):
        if g[idx] != 0:
            return False
    return True

# ---------------------------------------------------------------------------
# Suite 1: Hostile Audit of S21-2 Bridge (Adm_{B^2} vs G_{B^2} q^b gap & params)
# ---------------------------------------------------------------------------

def suite_1_hostile_audit_bridge() -> Dict:
    checks = 0
    violations = 0

    # 1a. Verify Adm_{B^2} = {B' * w^p mod B^2 : w in G_B} exact coset identity
    coset_tests = []
    for p, degs in [(3, [1, 2]), (5, [1, 2])]:
        for b in degs:
            for B in all_monics(b, p):
                if not is_sqf(B, p):
                    continue
                ok, n_g2, n_adm = adm_coset_check(B, p)
                checks += 1
                if not ok:
                    violations += 1
                if len(coset_tests) < 6 or (p == 5 and b == 2 and B == (1, 1, 1)):
                    coset_tests.append({
                        "p": p, "b": b, "B": list(B), "ok": ok,
                        "phi_B2": n_g2, "phi_B_adm": n_adm, "index": n_g2 // n_adm,
                    })

    # 1b. Measure EXACT var_G vs var_Adm (both beta=0 and full Car_inf) on:
    #     (i) F_5, b=1, d=5, a=1, x=3, h=4 (all 5 linear B)
    #     (ii) F_5, b=2, d=2, a=0, x=3, h=3 (B = T^2+T+1, |G_{B^2}|=600, |Adm|=24)
    #     (iii) F_3, b=2, d=3, a=1, x=3, h=4 (B = T^2+1, |G_{B^2}|=72, |Adm|=8)
    #     (iv) F_3, b=3, d=3, a=1, x=4, h=5 (B = T^3+2T+1, |G_{B^2}|=702, |Adm|=26)
    adm_vs_g_results = []
    configs = [
        (5, (0, 1), 1, 5, 1, 3, 4, 2, "F5_b1_d5_a1"),
        (5, (1, 1, 1), 2, 2, 0, 3, 3, 2, "F5_b2_d2_a0"),
        (3, (1, 0, 1), 2, 3, 1, 3, 4, 2, "F3_b2_d3_a1"),
        (3, (1, 2, 0, 1), 3, 3, 1, 4, 5, 2, "F3_b3_d3_a1"),
    ]
    for p, B, b, d, a, x, h, sm_deg, label in configs:
        assert x + h == 2 * b + d
        assert is_sqf(B, p)
        B2 = poly_mul(B, B, p)
        MX = all_monics(x, p)
        MH = all_monics(h, p)
        # Smooth weight normalized to mean 1 on (X, B) = 1
        wx_raw = {f: (1.0 if (poly_gcd(f, B, p) == (1,) and largest_prime_deg(f, p) <= sm_deg) else 0.0) for f in MX}
        wh_raw = {f: (1.0 if (poly_gcd(f, B, p) == (1,) and largest_prime_deg(f, p) <= sm_deg) else 0.0) for f in MH}
        ux_cnt = sum(1 for f in MX if poly_gcd(f, B, p) == (1,))
        uh_cnt = sum(1 for f in MH if poly_gcd(f, B, p) == (1,))
        mx = sum(wx_raw.values()) / ux_cnt
        mh = sum(wh_raw.values()) / uh_cnt
        wx = {f: v / mx for f, v in wx_raw.items() if v > 0}
        wh = {f: v / mh for f, v in wh_raw.items() if v > 0}
        mu_exp = (sum(wx.values()) / len(MX)) * (sum(wh.values()) / len(MH))

        cnt_nocar = defaultdict(float)
        cnt_car = defaultdict(float)
        for X, vx in wx.items():
            for Y, vy in wh.items():
                K = poly_mul(X, Y, p)
                Q, rem = poly_divmod(K, B2, p)
                wt = vx * vy
                cnt_nocar[rem] += wt
                ok_c = True
                for ii in range(p - 1, len(Q), p):
                    if Q[ii] != 0:
                        ok_c = False
                        break
                if ok_c:
                    cnt_car[rem] += wt

        units_B2 = [u for u in all_polys_lt(2 * b, p) if poly_gcd(u, B, p) == (1,)]
        adm_B2 = [u for u in units_B2 if car_fin_is_zero(u, B, p)]
        phi_B2 = len(units_B2)
        phi_B = len(adm_B2)
        assert phi_B2 == phi_B * (p ** b)
        nf_nocar = phi_B2 / (len(MX) * len(MH))
        nf_car = (phi_B2 * (p ** a)) / (len(MX) * len(MH))

        var_G_nocar = sum((nf_nocar * cnt_nocar[u] - mu_exp) ** 2 for u in units_B2) / phi_B2
        var_Adm_nocar = sum((nf_nocar * cnt_nocar[u] - mu_exp) ** 2 for u in adm_B2) / phi_B
        var_G_car = sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in units_B2) / phi_B2
        var_Adm_car = sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in adm_B2) / phi_B

        # Verify S21-2's naive Adm bound <= q^b * var_G holds (and check tightness)
        checks += 2
        if var_Adm_nocar > (p ** b) * var_G_nocar + 1e-12:
            violations += 1
        if var_Adm_car > (p ** b) * var_G_car + 1e-12:
            violations += 1

        # Exact Parseval verification of var_Adm_nocar using G_B x Psi_B on F_3, b=2, d=3, a=1
        parseval_adm_diff = None
        if label == "F3_b2_d3_a1":
            _, dlog_g, ords_g, chars_g, eval_g = unit_group_chars_prime_sq(B, p)
            # chars_g has order (q^2-1) * p^2 = 8 * 9 = 72; chi_1 varies first coord (0..7), psi varies coords 1,2 (0..2, 0..2)
            Bp = poly_deriv(B, p)
            dlog_Bp = dlog_g(Bp)
            # Verify psi on H_B = {w^p mod B^2} is trivial iff cv[0] == 0 (since g_0^p has first coord p*0.. actually p mod 8 is a unit!
            # Wait: for p=3, q^2-1=8, 3 is coprime to 8, so Teichmuller^3 generates ALL of Teichmuller, while (1+pi*v)^3 == 1 mod pi^2!
            # Therefore H_B = {teich^k : k=0..7}, and Psi_B = {cv : cv[0] == 0}!
            spec_adm = 0.0
            for k1 in range(ords_g[0]):
                acc = 0j
                for v1 in range(p):
                    for v2 in range(p):
                        cv = (k1, v1, v2)
                        psi_Bp = eval_g((0, v1, v2), dlog_Bp)
                        sX = sum(vx * eval_g(cv, dlog_g(X)) for X, vx in wx.items())
                        sY = sum(vy * eval_g(cv, dlog_g(Y)) for Y, vy in wh.items())
                        acc += psi_Bp.conjugate() * sX * sY
                if k1 == 0:
                    acc -= mu_exp * len(MX) * len(MH)
                spec_adm += abs(acc) ** 2
            spec_adm /= (len(MX) ** 2 * len(MH) ** 2)
            # Careful: mu_exp here is (ux_cnt/q^x)*(uh_cnt/q^h), and principal term of sum_psi is phi_B * E[1_{XY in Adm}] = sum_X sum_Y 1_{XY in Adm} * q^b
            # Wait: above var_Adm_nocar used mu_exp = c_B^2; exact equality uses exact mean over Adm
            exact_adm_mean = sum(nf_nocar * cnt_nocar[u] for u in adm_B2) / phi_B
            var_Adm_centered = sum((nf_nocar * cnt_nocar[u] - exact_adm_mean) ** 2 for u in adm_B2) / phi_B
            # Recompute k1=0 term using exact_adm_mean
            spec_adm_centered = 0.0
            for k1 in range(1, ords_g[0]):
                acc = 0j
                for v1 in range(p):
                    for v2 in range(p):
                        cv = (k1, v1, v2)
                        psi_Bp = eval_g((0, v1, v2), dlog_Bp)
                        sX = sum(vx * eval_g(cv, dlog_g(X)) for X, vx in wx.items())
                        sY = sum(vy * eval_g(cv, dlog_g(Y)) for Y, vy in wh.items())
                        acc += psi_Bp.conjugate() * sX * sY
                spec_adm_centered += abs(acc) ** 2
            spec_adm_centered /= (len(MX) ** 2 * len(MH) ** 2)
            parseval_adm_diff = abs(var_Adm_centered - spec_adm_centered)
            checks += 1
            if parseval_adm_diff > 1e-10:
                violations += 1

        # Compute mean of V_car over Adm vs G
        mean_Adm_car = sum(nf_car * cnt_car[u] for u in adm_B2) / phi_B
        mean_G_car = sum(nf_car * cnt_car[u] for u in units_B2) / phi_B2
        adm_vs_g_results.append({
            "label": label, "p": p, "b": b, "d": d, "a": a, "x": x, "h": h,
            "phi_B2": phi_B2, "phi_B_adm": phi_B,
            "var_G_nocar": var_G_nocar, "var_Adm_nocar": var_Adm_nocar,
            "var_G_car": var_G_car, "var_Adm_car": var_Adm_car,
            "q_minus_d": p ** (-d), "q_a_minus_d": p ** (a - d),
            "q_b_minus_d_s21_2_adm_bound": p ** (b - d),
            "ratio_Adm_nocar_to_q_minus_d": var_Adm_nocar * (p ** d),
            "ratio_Adm_car_to_q_a_minus_d": var_Adm_car * (p ** (d - a)),
            "ratio_Adm_car_to_G_car": var_Adm_car / var_G_car if var_G_car > 0 else None,
            "mean_Adm_car": mean_Adm_car, "mean_G_car": mean_G_car,
            "mu_exp": mu_exp,
            "parseval_adm_diff": parseval_adm_diff,
        })

    # 1c. Exact parameter check for th:odd-band bridge: (2p-1)v < p - u, c_0/(100N) vs d, a, deficit 2d/(p(p+2))
    param_checks = []
    for p in [3, 5, 7, 11, 13, 17]:
        for u, v in [(0.24, 0.49), (0.36, 0.50), (0.417, 0.50), (0.49, 0.49), (0.49, 0.50)]:
            m = 1.0 - u - v
            Delta = v - u
            r_lim = m / (p - 1)
            d_lim = m + r_lim
            a_lim = d_lim / p
            slack_2pm1 = (p - u) - (2 * p - 1) * v
            # Max eps keeping Delta - r < d - a (approx: r = r_lim - eps, d = m + r - eps = d_lim - 2 eps, d - a = (p-1)/p d)
            # Delta - (r_lim - eps) < (p-1)/p * (d_lim - 2 eps) => eps * (1 + 2(p-1)/p) < (d_lim - a_lim) - (Delta - r_lim)
            eps_max = ((d_lim - a_lim) - (Delta - r_lim)) / (1.0 + 2.0 * (p - 1) / p)
            # Also require r_lim - eps > 0 => eps < r_lim
            eps_max = min(eps_max, r_lim * 0.99)
            c0_max = ((p - 2) / p) * eps_max  # for p=3, (1/3)*eps_max
            theta_max = c0_max / 100.0
            car_inf_deficit = 2.0 * d_lim / (p * (p + 2))
            checks += 1
            if slack_2pm1 <= 0:
                violations += 1
            param_checks.append({
                "p": p, "u": u, "v": v, "m": round(m, 5), "Delta": round(Delta, 5),
                "d_lim": round(d_lim, 5), "a_lim": round(a_lim, 5),
                "Delta_minus_r_over_d": round((Delta - r_lim) / d_lim, 4),
                "slack_2pm1v_lt_pmu": round(slack_2pm1, 5),
                "eps_max": round(eps_max, 6),
                "theta_max_L4706": round(theta_max, 8),
                "theta_over_d": round(theta_max / d_lim, 6),
                "s21_2_car_inf_deficit": round(car_inf_deficit, 6),
                "car_fin_missing_b": round(v, 4),
            })

    return {
        "checks": checks, "violations": violations,
        "coset_tests": coset_tests,
        "adm_vs_g_results": adm_vs_g_results,
        "param_checks": [x for x in param_checks if x["p"] in (3, 5, 7) and x["u"] in (0.24, 0.36, 0.49)],
        "all_param_checks_positive": all(x["slack_2pm1v_lt_pmu"] > 0 for x in param_checks),
    }

# ---------------------------------------------------------------------------
# Suite 2: New 3-line U_L^p Quotient Theorem ([T][N])
# ---------------------------------------------------------------------------

def suite_2_ULp_quotient_theorem() -> Dict:
    checks = 0
    violations = 0
    results = []

    cases = [
        (3, 3, 1, 1),
        (3, 6, 2, 1),
        (3, 6, 2, 2),
        (3, 9, 3, 1),
        (3, 9, 3, 2),
        (3, 9, 3, 3),
        (5, 5, 1, 1),
        (5, 10, 2, 1),
        (5, 10, 2, 2),
    ]
    for p, d, a, k in cases:
        L = p * k - p + 1
        assert d == p * a
        assert 1 <= k <= a
        UL = build_UL_structure(L, p)
        N_UL = p ** L
        strides = UL["strides"]
        orders = UL["orders"]

        # Enumerate all U_L elements and build f_k(g) = q^k * 1_{Car_inf^{top k}(g)=0} - 1
        # Wait: Car_inf^{top k}(g) = 0 checks g[1] = g[p+1] = ... = g[L] = 0 (exactly k digits!)
        f_arr = [0j] * N_UL
        cnt_zero = 0
        # Iterate over all dlog tuples
        def enum_f(dim: int, cur_exps: List[int], flat_idx: int, cur_g: Tuple[int, ...]):
            nonlocal cnt_zero
            if dim == len(orders):
                ok = car_inf_series_is_zero(cur_g, L, p)
                if ok:
                    cnt_zero += 1
                    f_arr[flat_idx] = float(p ** k - 1)
                else:
                    f_arr[flat_idx] = -1.0
                return
            g_j = UL["gens"][dim]
            pw_g = (1,) + (0,) * L
            st = strides[dim]
            for c in range(orders[dim]):
                cur_exps.append(c)
                enum_f(dim + 1, cur_exps, flat_idx + c * st, s_mul(cur_g, pw_g, L, p))
                cur_exps.pop()
                pw_g = s_mul(pw_g, g_j, L, p)

        enum_f(0, [], 0, (1,) + (0,) * L)
        assert cnt_zero == p ** (L - k)
        checks += 1

        # Verify U_L^p invariance directly on a sample (or all for N_UL <= 2187)
        inv_ok = True
        if N_UL <= 2187:
            # Check generators g_j^p leave f_k invariant
            for dim in range(len(orders)):
                if orders[dim] == p:
                    continue
                gp = s_pow(UL["gens"][dim], p, L, p)
                # Spot check 50 random elements or all
                step_stride = strides[dim]
                ord_d = orders[dim]
                # Easier: verify exact Fourier support after DFT!
        # Compute exact DFT on U_L / U_L^p (size p^{L - k + 1}) AND full DFT for N_UL <= 2187
        f_hat_quot = [v / N_UL for v in UL["mixed_radix_quot_dft"](f_arr)]
        l2_sq_quot = sum(abs(v) ** 2 for v in f_hat_quot)
        l1_quot = sum(abs(v) for v in f_hat_quot)
        max_hat = max(abs(v) for v in f_hat_quot)
        # Also max excluding trivial-on-H_L (i.e. k_j=0 for j? Wait: eta_0 has f_hat == 0!)
        eta0_val = abs(f_hat_quot[0])
        assert eta0_val < 1e-11
        checks += 1

        # Exact Parseval check: l2_sq_quot == p^k - 1 proves ZERO mass outside (U_L / U_L^p)^!
        # (WAIT: that simultaneously proves U_L^p invariance of f_k on 100% of U_L!!)
        parseval_err = abs(l2_sq_quot - (p ** k - 1))
        if parseval_err > 1e-8:
            violations += 1
        checks += 1

        # Exact L^1 bound check: l1_quot <= q^{(L+1)/2}
        cs_bound = math.sqrt((p ** (L - k + 1)) * (p ** k - 1))
        q_L1_2 = p ** ((L + 1) / 2.0)
        if l1_quot > q_L1_2 + 1e-8:
            violations += 1
        checks += 1

        # Exact operator norm of M_{all, k, L}(u, v) = f_k(uv) is q^L * max_hat!
        op_norm_all = N_UL * max_hat
        # Exact operator norm of M_{imin=a-k+1, L} = sum_{beta_{a-k+1} != 0} M_{beta, L}
        # For k=1, M_{imin} = M_{all}. For k>=2, subtract q * (f_{k-1} lifted to L)
        op_norm_imin = None
        l1_imin = None
        schatten4_imin = None
        frob_imin = None
        supp_imin = None
        if k == 1:
            f_imin_hat = f_hat_quot
        else:
            # Build f_{imin}(g) = p^{k-1} * 1_{g[1]=...=g[L-p]=0} * (p * 1_{g[L]=0} - 1)
            f_imin = [0j] * N_UL
            def enum_fi(dim: int, flat_idx: int, cur_g: Tuple[int, ...]):
                if dim == len(orders):
                    ok_prev = all(cur_g[idx] == 0 for idx in range(1, L, p))
                    if ok_prev:
                        if cur_g[L] == 0:
                            f_imin[flat_idx] = float((p ** (k - 1)) * (p - 1))
                        else:
                            f_imin[flat_idx] = -float(p ** (k - 1))
                    return
                g_j = UL["gens"][dim]
                pw_g = (1,) + (0,) * L
                st = strides[dim]
                for c in range(orders[dim]):
                    enum_fi(dim + 1, flat_idx + c * st, s_mul(cur_g, pw_g, L, p))
                    pw_g = s_mul(pw_g, g_j, L, p)
            enum_fi(0, 0, (1,) + (0,) * L)
            f_imin_hat = [v / N_UL for v in UL["mixed_radix_quot_dft"](f_imin)]
            l2_imin = sum(abs(v) ** 2 for v in f_imin_hat)
            exp_l2_imin = (p ** (k - 1)) * (p - 1)
            if abs(l2_imin - exp_l2_imin) > 1e-8:
                violations += 1
            checks += 1

        max_imin_hat = max(abs(v) for v in f_imin_hat)
        op_norm_imin = N_UL * max_imin_hat
        l1_imin = sum(abs(v) for v in f_imin_hat)
        frob_imin = N_UL * math.sqrt(sum(abs(v) ** 2 for v in f_imin_hat))
        schatten4_imin = N_UL * (sum(abs(v) ** 4 for v in f_imin_hat) ** 0.25)
        supp_imin = sum(1 for v in f_imin_hat if abs(v) > 1e-9)

        # Also compare exact exponents (log_p)
        exp_s21_2 = (p + 2) * k - d - p + 2
        exp_ULp = p * k - p + 2 - d
        results.append({
            "p": p, "d": d, "a": a, "k": k, "L": L,
            "abs_UL": N_UL, "abs_ULp": UL["ul_p_order"], "abs_quot": p ** (L - k + 1),
            "parseval_err": parseval_err,
            "l1_quot": round(l1_quot, 6),
            "q_pow_Lp1_2": round(q_L1_2, 6),
            "l1_over_q_Lp1_2": round(l1_quot / q_L1_2, 6),
            "op_norm_all": round(op_norm_all, 6),
            "op_norm_imin": round(op_norm_imin, 6),
            "op_norm_imin_over_q_k_plus_Lm1_2": round(op_norm_imin / (p ** (k + (L - 1) / 2.0)), 6),
            "l1_imin": round(l1_imin, 6),
            "l1_imin_over_q_Lp1_2": round(l1_imin / q_L1_2, 6),
            "frob_imin_over_q_LpK_2": round(frob_imin / (p ** ((L + k) / 2.0)), 6),
            "schatten4_imin_over_op": round(schatten4_imin / op_norm_imin, 6),
            "supp_imin": supp_imin,
            "ratio_supp_to_quot": round(supp_imin / (p ** (L - k + 1)), 6),
            "s21_2_var_exponent": exp_s21_2,
            "ULp_var_exponent": exp_ULp,
            "saved_exponent_vs_s21_2": exp_s21_2 - exp_ULp,
        })

    return {"checks": checks, "violations": violations, "cases": results}

# ---------------------------------------------------------------------------
# Suite 3: Weapon 1 — B-Averaging 3-Tensor over B_top
# ---------------------------------------------------------------------------

def suite_3_weapon1_B_averaging_3tensor() -> Dict:
    checks = 0
    violations = 0

    # 3a. Verify w -> w^{-2} bijection on U_L for p=3,5,7
    bij_checks = []
    for p, L in [(3, 4), (5, 3), (7, 2)]:
        # Enumerate all U_L elements
        elems = []
        tot = p ** L
        for code in range(tot):
            x = code
            arr = [1]
            for _ in range(L):
                arr.append(x % p)
                x //= p
            elems.append(tuple(arr))
        imgs = {s_inv(s_mul(w, w, L, p), L, p) for w in elems}
        ok = (len(imgs) == len(elems))
        checks += 1
        if not ok:
            violations += 1
        bij_checks.append({"p": p, "L": L, "size": len(elems), "bijection": ok})

    # 3b. Verify exact 3-tensor identity for w-independent v in C^{q^L}:
    #     q^{-L} sum_{w in U_L} |v^T M_{beta w^{-2}, L} v|^2
    #     = q^{-(L-1)} sum_{eta in hat(U_{L-1})} |sum_{u in U_L} v(u) e(beta_1 u_L) eta(u)|^4
    #     Test on F_3, d=6, a=2, L=4 (|U_4|=81) with beta = t^{-3} + b2 t^{-6} (beta*(s) = 1 + b2 s^3)
    rng = random.Random(20261221)
    p, d, a, L = 3, 6, 2, 4
    UL = build_UL_structure(L, p)
    ULm1 = build_UL_structure(L - 1, p)
    elems_4 = []
    for code in range(p ** L):
        x = code
        arr = [1]
        for _ in range(L):
            arr.append(x % p)
            x //= p
        elems_4.append(tuple(arr))
    bstar = (1, 0, 0, 2, 0)  # beta_1 = 1, beta_2 = 2
    tensor_tests = []
    for vtype in ["random_complex", "flat_pm1", "smooth_v0L"]:
        if vtype == "random_complex":
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in elems_4]
        elif vtype == "flat_pm1":
            v = [complex(rng.choice([-1, 1]), 0) for _ in elems_4]
        else:
            # smooth deg 4 monics mod B=T (just use top_4 of 2-smooth monics in M_4, centered!)
            m4 = all_monics(4, p)
            cnt = defaultdict(float)
            for f in m4:
                if largest_prime_deg(f, p) <= 2:
                    cnt[poly_top_s(f, L)] += 1.0
            mean_c = sum(cnt.values()) / len(elems_4)
            v = [complex(cnt[u] - mean_c, 0) for u in elems_4]
        norm2_sq = sum(abs(x) ** 2 for x in v)
        norm2_4 = norm2_sq ** 2
        # LHS: exact average over z = w^{-2} in U_L
        lhs = 0.0
        for z in elems_4:
            # M_{beta z}(u, v_el) = e([s^L](bstar * z * u * v_el))
            bz = s_mul(bstar, z, L, p)
            tot_s = 0j
            for i, u in enumerate(elems_4):
                bzu = s_mul(bz, u, L, p)
                vi = v[i]
                if not vi:
                    continue
                inner = 0j
                for j, u2 in enumerate(elems_4):
                    vj = v[j]
                    if not vj:
                        continue
                    dot = 0
                    for m in range(L + 1):
                        dot += bzu[m] * u2[L - m]
                    inner += vj * e_p(dot % p, p)
                tot_s += vi * inner
            lhs += abs(tot_s) ** 2
        lhs /= len(elems_4)
        # EXACT RHS with carry term:
        #   q^{-L} sum_{z in U_L} |v^T M_{beta z, L} v|^2
        #   = sum_{g in U_{L-1}} | sum_{u0*v0 == g mod s^L} w(u0) w(v0) e(beta_1 * [s^L](u0*v0)) |^2
        # where w(u0) = sum_{u_L in F_p} v(u0, u_L) e(beta_1 u_L), u0,v0 zero-padded at s^L!
        w_m1 = defaultdict(complex)
        for i, u in enumerate(elems_4):
            w_m1[u[:L] + (0,)] += v[i] * e_p(bstar[0] * u[L], p)
        g_bins = defaultdict(complex)
        u0_items = list(w_m1.items())
        for u0, wu in u0_items:
            if not wu:
                continue
            for v0, wv in u0_items:
                if not wv:
                    continue
                prod_uv = s_mul(u0, v0, L, p)
                g_key = prod_uv[:L]
                carry = prod_uv[L]
                g_bins[g_key] += wu * wv * e_p(bstar[0] * carry, p)
        rhs = sum(abs(val) ** 2 for val in g_bins.values())
        # Also record the carry-free approximation error for transparency
        arr_m1 = [0j] * (p ** (L - 1))
        st_m1 = ULm1["strides"]
        for u0, wu in u0_items:
            exps = ULm1["dlog"](u0[:L])
            idx = sum(c * s for c, s in zip(exps, st_m1))
            arr_m1[idx] += wu
        hat_m1 = ULm1["mixed_radix_dft"](arr_m1)
        rhs_nocarry = sum(abs(x) ** 4 for x in hat_m1) / (p ** (L - 1))
        diff = abs(lhs - rhs)
        checks += 1
        if diff > 1e-6 * max(1.0, lhs):
            violations += 1
        op_bound = (p ** (L + 1)) * norm2_4
        tensor_tests.append({
            "vtype": vtype, "lhs": lhs, "rhs": rhs, "rhs_nocarry": rhs_nocarry,
            "rel_diff": diff / max(1.0, lhs),
            "lhs_over_norm2_4": lhs / max(1e-18, norm2_4),
            "op_bound_over_norm2_4": float(p ** (L + 1)),
            "saving_factor_vs_Mop": op_bound / max(1e-18, lhs),
        })

    # 3c. Test B-averaged Car_inf variance WITH real B-coupled chi mod B^2!
    #     Compare (a) fixed B=T vs (b) averaged over ALL monic B in M_b (F_3, b=2, d=3, a=1, x=3, h=4; and F_5, b=1, d=5, a=1, x=3, h=4)
    #     Also test the physical twin-smoothness formula on F_3, b=2, d=3, a=1!
    b_coupled_results = []
    for p_c, b_c, d_c, a_c, x_c, h_c, sm_deg in [(5, 1, 5, 1, 3, 4, 2), (3, 1, 6, 2, 4, 4, 2), (3, 2, 3, 1, 3, 4, 2)]:
        B_list = [B for B in all_monics(b_c, p_c) if is_sqf(B, p_c)]
        MX = all_monics(x_c, p_c)
        MH = all_monics(h_c, p_c)
        vG_list, vAdm_list, vG_nocar_list = [], [], []
        for B in B_list:
            B2 = poly_mul(B, B, p_c)
            wx_r = {f: (1.0 if (poly_gcd(f, B, p_c) == (1,) and largest_prime_deg(f, p_c) <= sm_deg) else 0.0) for f in MX}
            wh_r = {f: (1.0 if (poly_gcd(f, B, p_c) == (1,) and largest_prime_deg(f, p_c) <= sm_deg) else 0.0) for f in MH}
            ux = sum(1 for f in MX if poly_gcd(f, B, p_c) == (1,))
            uh = sum(1 for f in MH if poly_gcd(f, B, p_c) == (1,))
            mx = sum(wx_r.values()) / ux
            mh = sum(wh_r.values()) / uh
            wx = {f: v / mx for f, v in wx_r.items() if v > 0}
            wh = {f: v / mh for f, v in wh_r.items() if v > 0}
            mu_exp = (sum(wx.values()) / len(MX)) * (sum(wh.values()) / len(MH))
            cnt_all = defaultdict(float)
            cnt_car = defaultdict(float)
            for X, vx in wx.items():
                for Y, vy in wh.items():
                    Q, rem = poly_divmod(poly_mul(X, Y, p_c), B2, p_c)
                    wt = vx * vy
                    cnt_all[rem] += wt
                    if all(Q[ii] == 0 for ii in range(p_c - 1, len(Q), p_c)):
                        cnt_car[rem] += wt
            uB2 = [u for u in all_polys_lt(2 * b_c, p_c) if poly_gcd(u, B, p_c) == (1,)]
            adm = [u for u in uB2 if car_fin_is_zero(u, B, p_c)]
            nf_all = len(uB2) / (len(MX) * len(MH))
            nf_car = (len(uB2) * (p_c ** a_c)) / (len(MX) * len(MH))
            vG_nocar_list.append(sum((nf_all * cnt_all[u] - mu_exp) ** 2 for u in uB2) / len(uB2))
            vG_list.append(sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in uB2) / len(uB2))
            vAdm_list.append(sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in adm) / len(adm))
        b_coupled_results.append({
            "p": p_c, "b": b_c, "d": d_c, "a": a_c, "n_B_sqf": len(B_list),
            "avg_var_G_nocar": sum(vG_nocar_list) / len(B_list),
            "max_var_G_nocar": max(vG_nocar_list),
            "avg_var_G_car": sum(vG_list) / len(B_list),
            "max_var_G_car": max(vG_list),
            "avg_var_Adm_car": sum(vAdm_list) / len(B_list),
            "max_var_Adm_car": max(vAdm_list),
            "q_a_minus_d": p_c ** (a_c - d_c),
            "avg_G_car_over_q_a_minus_d": (sum(vG_list) / len(B_list)) * (p_c ** (d_c - a_c)),
            "avg_Adm_car_over_q_a_minus_d": (sum(vAdm_list) / len(B_list)) * (p_c ** (d_c - a_c)),
        })

    # 3d. Verify physical twin-smoothness identity on F_3, b=2, d=3, a=1 (one B = T^2+1)
    p_t, B_t, x_t, h_t, a_t = 3, (1, 0, 1), 3, 4, 1
    B2_t = poly_mul(B_t, B_t, p_t)
    w_tilde = defaultdict(float)
    MX_t, MH_t = all_monics(x_t, p_t), all_monics(h_t, p_t)
    wx_t = {f: (1.0 if (poly_gcd(f, B_t, p_t) == (1,) and largest_prime_deg(f, p_t) <= 2) else 0.0) for f in MX_t}
    wh_t = {f: (1.0 if (poly_gcd(f, B_t, p_t) == (1,) and largest_prime_deg(f, p_t) <= 2) else 0.0) for f in MH_t}
    mx_t = sum(wx_t.values()) / sum(1 for f in MX_t if poly_gcd(f, B_t, p_t) == (1,))
    mh_t = sum(wh_t.values()) / sum(1 for f in MH_t if poly_gcd(f, B_t, p_t) == (1,))
    for X, vx in wx_t.items():
        if not vx:
            continue
        for Y, vy in wh_t.items():
            if not vy:
                continue
            w_tilde[poly_mul(X, Y, p_t)] += (vx / mx_t) * (vy / mh_t)
    # Count K1, K2 with K1 - K2 = B^2 * Z where Car(Z) = 0, and Car(K1/B^2) = 0
    twin_sum = 0.0
    for K1, wt1 in w_tilde.items():
        if not (car_fin_is_zero(K1, B_t, p_t) and car_inf_is_zero(K1, B2_t, p_t)):
            continue
        Q1, r1 = poly_divmod(K1, B2_t, p_t)
        for K2, wt2 in w_tilde.items():
            diff = poly_sub(K1, K2, p_t)
            Z, rZ = poly_divmod(diff, B2_t, p_t)
            if rZ == () and all(Z[ii] == 0 for ii in range(p_t - 1, len(Z), p_t)):
                twin_sum += wt1 * wt2
    # Compare with sum_{xi in Adm} |sum_{K == xi, Car_inf=0} w_tilde(K)|^2
    adm_t = [u for u in all_polys_lt(4, p_t) if poly_gcd(u, B_t, p_t) == (1,) and car_fin_is_zero(u, B_t, p_t)]
    phys_sq = 0.0
    for xi in adm_t:
        s = sum(wt for K, wt in w_tilde.items() if poly_mod(K, B2_t, p_t) == xi and car_inf_is_zero(K, B2_t, p_t))
        phys_sq += s * s
    checks += 1
    if abs(twin_sum - phys_sq) > 1e-8:
        violations += 1

    return {
        "checks": checks, "violations": violations,
        "bijection_checks": bij_checks,
        "tensor_3_identity": tensor_tests,
        "b_coupled_results": b_coupled_results,
        "twin_smooth_diff": abs(twin_sum - phys_sq),
    }

# ---------------------------------------------------------------------------
# Suite 4: Weapon 2 — Free Factor Z in K = X Y Z (unrestricted vs smooth!)
# ---------------------------------------------------------------------------

def suite_4_weapon2_free_factor_Z() -> Dict:
    checks = 0
    violations = 0
    z_results = []

    # Test F_5 (b=1, d=5, a=1, 2b+d=7) and F_3 (b=1, d=6, a=2, 2b+d=8)
    specs = [
        # (p, B, b, d, a, (x, y, z), z_mode, label)
        (5, (0, 1), 1, 5, 1, (3, 4, 0), "no_Z_baseline", "F5_XY_34"),
        (5, (0, 1), 1, 5, 1, (3, 3, 1), "unrestricted", "F5_XYZ_331_freeZ"),
        (5, (0, 1), 1, 5, 1, (2, 3, 2), "unrestricted", "F5_XYZ_232_freeZ"),
        (5, (0, 1), 1, 5, 1, (2, 3, 2), "smooth_1", "F5_XYZ_232_1smZ"),
        (5, (0, 1), 1, 5, 1, (2, 2, 3), "unrestricted", "F5_XYZ_223_freeZ"),
        (5, (0, 1), 1, 5, 1, (2, 2, 3), "smooth_2", "F5_XYZ_223_2smZ"),
        (5, (0, 1), 1, 5, 1, (1, 1, 5), "unrestricted", "F5_XYZ_115_freeZ"),
        (5, (0, 1), 1, 5, 1, (1, 1, 5), "smooth_2", "F5_XYZ_115_2smZ"),
        (3, (0, 1), 1, 6, 2, (4, 4, 0), "no_Z_baseline", "F3_XY_44"),
        (3, (0, 1), 1, 6, 2, (3, 3, 2), "unrestricted", "F3_XYZ_332_freeZ"),
        (3, (0, 1), 1, 6, 2, (3, 3, 2), "smooth_1", "F3_XYZ_332_1smZ"),
        (3, (0, 1), 1, 6, 2, (2, 2, 4), "unrestricted", "F3_XYZ_224_freeZ"),
        (3, (0, 1), 1, 6, 2, (2, 2, 4), "smooth_2", "F3_XYZ_224_2smZ"),
        (3, (0, 1), 1, 6, 2, (2, 2, 4), "smooth_1", "F3_XYZ_224_1smZ"),
        (3, (0, 1), 1, 6, 2, (1, 1, 6), "unrestricted", "F3_XYZ_116_freeZ"),
        (3, (0, 1), 1, 6, 2, (1, 1, 6), "smooth_2", "F3_XYZ_116_2smZ"),
    ]
    for p, B, b, d, a, (x, y, z), zmode, label in specs:
        assert x + y + z == 2 * b + d
        B2 = poly_mul(B, B, p)
        _, dlog_g, ords_g, chars_g, eval_g = unit_group_chars_prime_sq(B, p)
        phi_B2 = len(chars_g)
        MX = all_monics(x, p)
        MY = all_monics(y, p)
        # Build weights on X, Y (2-smooth if deg >= 2, else all units)
        def mk_w(M_list, deg_v, sm_cap):
            raw = {}
            u_cnt = 0
            for f in M_list:
                if poly_gcd(f, B, p) == (1,):
                    u_cnt += 1
                    raw[f] = 1.0 if (deg_v < 2 or largest_prime_deg(f, p) <= sm_cap) else 0.0
                else:
                    raw[f] = 0.0
            mean_w = sum(raw.values()) / u_cnt
            return {f: v / mean_w for f, v in raw.items() if v > 0}
        wx = mk_w(MX, x, 2)
        wy = mk_w(MY, y, 2)
        # Convolve wx * wy first -> map from (rem, top_L) or full poly
        w_xy = defaultdict(float)
        for X, vx in wx.items():
            for Y, vy in wy.items():
                w_xy[poly_mul(X, Y, p)] += vx * vy
        if z == 0:
            w_all = w_xy
            qz = 1
        else:
            MZ = all_monics(z, p)
            qz = len(MZ)
            if zmode == "unrestricted":
                # Keep (Z, B) = 1 for fair comparison (or unrestricted? test with (Z,B)=1 normalized)
                wz = mk_w(MZ, z, z)
            elif zmode == "smooth_2":
                wz = mk_w(MZ, z, 2)
            elif zmode == "smooth_1":
                wz = mk_w(MZ, z, 1)
            else:
                raise ValueError(zmode)
            w_all = defaultdict(float)
            for XY, vxy in w_xy.items():
                for Z, vz in wz.items():
                    w_all[poly_mul(XY, Z, p)] += vxy * vz
        total_space = len(MX) * len(MY) * qz
        mu_exp = sum(w_all.values()) / total_space
        # Build (rem, dig_vec) histogram
        cnt_car = defaultdict(float)
        hist = defaultdict(float)
        for K, wk in w_all.items():
            Q, rem = poly_divmod(K, B2, p)
            digs = tuple(Q[p * (i + 1) - 1] if p * (i + 1) - 1 < len(Q) else 0 for i in range(a))
            hist[(dlog_g(rem), digs)] += wk
            if all(dd == 0 for dd in digs):
                cnt_car[rem] += wk
        uB2 = [u for u in all_polys_lt(2 * b, p) if poly_gcd(u, B, p) == (1,)]
        adm = [u for u in uB2 if car_fin_is_zero(u, B, p)]
        nf_car = (phi_B2 * (p ** a)) / total_space
        var_G_car = sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in uB2) / phi_B2
        var_Adm_car = sum((nf_car * cnt_car[u] - mu_exp) ** 2 for u in adm) / len(adm)
        # Measure S(chi, beta) for i_min = 1 (beta_0 != 0) specifically!
        hitems = list(hist.items())
        s2_chi0_imin1 = 0.0
        s2_chinz_imin1 = 0.0
        n_beta_imin1 = 0
        # Enumerate beta = (b0, b1, ...) with b0 != 0
        def enum_betas(idx, cur):
            nonlocal s2_chi0_imin1, s2_chinz_imin1, n_beta_imin1
            if idx == a:
                n_beta_imin1 += 1
                for cv in chars_g:
                    is0 = all(c == 0 for c in cv)
                    val = 0j
                    for (dv, digs), wt in hitems:
                        ph = sum(bi * di for bi, di in zip(cur, digs)) % p
                        val += wt * eval_g(cv, dv) * e_p(ph, p)
                    if is0:
                        s2_chi0_imin1 += abs(val) ** 2
                    else:
                        s2_chinz_imin1 += abs(val) ** 2
                return
            rng_b = range(1, p) if idx == 0 else range(p)
            for bi in rng_b:
                cur.append(bi)
                enum_betas(idx + 1, cur)
                cur.pop()
        enum_betas(0, [])
        # Normalize S^2 by (q^{2b+d}) * (#chars) * (#beta) (random-walk ideal = 1.0)
        rw_chi0 = n_beta_imin1 * total_space
        rw_chinz = (phi_B2 - 1) * n_beta_imin1 * total_space
        z_results.append({
            "label": label, "p": p, "b": b, "d": d, "a": a,
            "deg_split": [x, y, z], "z_mode": zmode,
            "var_G_car_over_q_a_minus_d": round(var_G_car * (p ** (d - a)), 5),
            "var_Adm_car_over_q_a_minus_d": round(var_Adm_car * (p ** (d - a)), 5),
            "chi0_imin1_over_rw": round(s2_chi0_imin1 / rw_chi0, 6),
            "chinz_imin1_over_rw": round(s2_chinz_imin1 / rw_chinz, 6),
        })

    # Verify analytic annihilation: chi=chi_0, beta != 0, Z unrestricted with z >= L = d - p + 1 gives ~0!
    # Check F5_XYZ_115_freeZ (z=5 >= L=1) and F3_XYZ_116_freeZ (z=6 >= L=4) and F3_XYZ_224_freeZ (z=4 == L=4)!
    # Note: (Z,B)=1 removes Z divisible by T (tiny 1/p bias!), so ALSO check pure unrestricted M_z at B=1!
    prime_annih = []
    for p, L, z in [(5, 1, 1), (5, 1, 2), (5, 1, 3), (3, 4, 4), (3, 4, 5)]:
        MZ = all_monics(z, p)
        PZ = [f for f in get_irreds(z, p)]
        alpha = tuple([1] + [(i * 2 + 1) % p for i in range(1, L + 1)])
        s_monic = sum(e_p(s_mul(alpha, poly_top_s(f, L), L, p)[L], p) for f in MZ)
        s_prime = sum(e_p(s_mul(alpha, poly_top_s(f, L), L, p)[L], p) for f in PZ)
        checks += 1
        if abs(s_monic) > 1e-8:
            violations += 1
        prime_annih.append({
            "p": p, "L": L, "z": z, "abs_sum_monic_exact": abs(s_monic),
            "abs_sum_prime": abs(s_prime), "n_primes": len(PZ),
            "abs_sum_prime_over_sqrt_q_z": abs(s_prime) / (p ** (z / 2.0)),
        })

    return {"checks": checks, "violations": violations, "z_results": z_results, "prime_annih": prime_annih}

# ---------------------------------------------------------------------------
# Suite 5: Weapon 3 — Multi-factor K = X_1 ... X_r & Cross-eta Correlation
# ---------------------------------------------------------------------------

def suite_5_weapon3_multifactor_and_corr() -> Dict:
    checks = 0
    violations = 0

    # 5a. Multi-factor K = X_1 ... X_r on F_3 (b=1, d=6, a=2, 2b+d=8) and F_5 (b=1, d=5, a=1, 2b+d=7)
    mf_results = []
    mf_specs = [
        (3, (0, 1), 1, 6, 2, [4, 4], "F3_r2_4_4"),
        (3, (0, 1), 1, 6, 2, [2, 2, 4], "F3_r3_2_2_4"),
        (3, (0, 1), 1, 6, 2, [2, 2, 2, 2], "F3_r4_2_2_2_2"),
        (3, (0, 1), 1, 6, 2, [1]*8, "F3_r8_ones"),
        (5, (0, 1), 1, 5, 1, [3, 4], "F5_r2_3_4"),
        (5, (0, 1), 1, 5, 1, [2, 2, 3], "F5_r3_2_2_3"),
        (5, (0, 1), 1, 5, 1, [1, 2, 2, 2], "F5_r4_1_2_2_2"),
        (5, (0, 1), 1, 5, 1, [1]*7, "F5_r7_ones"),
    ]
    for p, B, b, d, a, degs, label in mf_specs:
        assert sum(degs) == 2 * b + d
        B2 = poly_mul(B, B, p)
        _, dlog_g, ords_g, chars_g, eval_g = unit_group_chars_prime_sq(B, p)
        phi_B2 = len(chars_g)
        L = p * a - p + 1
        UL = build_UL_structure(L, p)
        # Build factor distributions (rem, top_L) to avoid exponential blowup!
        # Wait: (rem, top_L) is a direct-product semigroup under multiplication mod B^2 and mod s^{L+1}!
        # So we can convolve r factors in O(r * phi_B2 * q^L) via DFT on G_{B^2} x U_L!
        # Even simpler: for each factor degree deg_j, compute A_{deg_j}(chi, eta) on G_{B^2} x (U_L / U_L^p)!
        # WAIT: Car_inf(K/B^2) depends only on top_L(K) mod U_L^p! Let's check exact convolution!
        # Actually, f_a(g) = q^a 1_{Car_inf=0} - 1 is supported on (U_L / U_L^p)^, so A_K(chi, eta) = prod_j A_{deg_j}(chi, eta)!
        n_quot = p ** (L - a + 1)
        A_factors = []
        total_space = 1
        for dj in degs:
            Mj = all_monics(dj, p)
            total_space *= len(Mj)
            raw = {}
            uj = 0
            for f in Mj:
                if poly_gcd(f, B, p) == (1,):
                    uj += 1
                    raw[f] = 1.0 if (dj < 2 or largest_prime_deg(f, p) <= 2) else 0.0
            mw = sum(raw.values()) / uj
            wj = {f: v / mw for f, v in raw.items() if v > 0}
            # Accumulate per (dlog(rem), dlog(top_L))
            arr_by_chi = []
            for cv in chars_g:
                arr = [0j] * (p ** L)
                for f, wt in wj.items():
                    ch = eval_g(cv, dlog_g(f))
                    ex = UL["dlog"](poly_top_s(f, L))
                    idx = sum(c * s for c, s in zip(ex, UL["strides"]))
                    arr[idx] += wt * ch
                # Quot DFT
                qhat = UL["mixed_radix_quot_dft"](arr, conj_phase=True)
                arr_by_chi.append(qhat)
            A_factors.append(arr_by_chi)
        # Build f_a_hat on U_L / U_L^p
        f_arr = [0j] * (p ** L)
        def enum_f(dim, flat, cur_g):
            if dim == len(UL["orders"]):
                f_arr[flat] = float(p ** a - 1) if car_inf_series_is_zero(cur_g, L, p) else -1.0
                return
            g_j = UL["gens"][dim]
            pw_g = (1,) + (0,) * L
            st = UL["strides"][dim]
            for c in range(UL["orders"][dim]):
                enum_f(dim + 1, flat + c * st, s_mul(cur_g, pw_g, L, p))
                pw_g = s_mul(pw_g, g_j, L, p)
        enum_f(0, 0, (1,) + (0,) * L)
        f_hat = [v / (p ** L) for v in UL["mixed_radix_quot_dft"](f_arr)]
        # Note B = T => w = top_L(T) = (1, 0, ..., 0), so eta(w) = 1 identically!
        var_G_nocar = 0.0
        var_G_car_only = 0.0
        var_G_total = 0.0
        l1_rhs_bound = 0.0
        max_prod_A_chinz = 0.0
        for ci, cv in enumerate(chars_g):
            is0 = all(c == 0 for c in cv)
            # eta = 0 is index 0
            prod_0 = 1j
            for Af in A_factors:
                prod_0 *= Af[ci][0]
            if not is0:
                var_G_nocar += abs(prod_0) ** 2
            s_car = 0j
            s_l1 = 0.0
            for ei in range(n_quot):
                if abs(f_hat[ei]) < 1e-12:
                    continue
                pr = 1j
                for Af in A_factors:
                    pr *= Af[ci][ei]
                s_car += f_hat[ei] * pr
                s_l1 += abs(f_hat[ei]) * abs(pr)
                if not is0:
                    max_prod_A_chinz = max(max_prod_A_chinz, abs(pr))
            var_G_car_only += abs(s_car) ** 2
            var_G_total += abs(s_car + (0j if is0 else prod_0)) ** 2
            l1_rhs_bound += s_l1 ** 2
        denom = float(total_space) ** 2
        var_G_nocar /= denom
        var_G_car_only /= denom
        var_G_total /= denom
        l1_rhs_bound /= denom
        checks += 1
        if var_G_car_only > l1_rhs_bound + 1e-9:
            violations += 1
        mf_results.append({
            "label": label, "p": p, "d": d, "a": a, "r": len(degs), "degs": degs,
            "var_G_nocar_over_q_minus_d": round(var_G_nocar * (p ** d), 5),
            "var_G_car_only_over_q_a_minus_d": round(var_G_car_only * (p ** (d - a)), 5),
            "var_G_total_over_q_a_minus_d": round(var_G_total * (p ** (d - a)), 5),
            "ULp_l1_bound_val": round(l1_rhs_bound, 5),
            "max_prod_A_over_sqrt_degK": round(max_prod_A_chinz / (total_space ** 0.5), 5),
            "ratio_actual_car_to_l1_bound": round(var_G_car_only / max(1e-18, l1_rhs_bound), 6),
        })

    # 5b. Measure cross-eta correlation E_chi[A_x(chi, e1) A_h(chi, e1) conj(A_x(chi, e2) A_h(chi, e2))]
    #     for e1 != e2 vs e1 == e2 on F_3 (b=1, d=6, a=2, x=h=4) and F_5 (b=1, d=5, a=1, x=3, h=4)
    corr_results = []
    for p, b, d, a, x, h in [(3, 1, 6, 2, 4, 4), (5, 1, 5, 1, 3, 4)]:
        B = (0, 1)
        _, dlog_g, ords_g, chars_g, eval_g = unit_group_chars_prime_sq(B, p)
        L = p * a - p + 1
        UL = build_UL_structure(L, p)
        n_quot = p ** (L - a + 1)
        def get_A(deg_v):
            Mv = all_monics(deg_v, p)
            raw = {f: (1.0 if largest_prime_deg(f, p) <= 2 else 0.0) for f in Mv if poly_gcd(f, B, p) == (1,)}
            mw = sum(raw.values()) / len(raw)
            wv = {f: v / mw for f, v in raw.items() if v > 0}
            out = []
            for cv in chars_g:
                arr = [0j] * (p ** L)
                for f, wt in wv.items():
                    ex = UL["dlog"](poly_top_s(f, L))
                    idx = sum(c * s for c, s in zip(ex, UL["strides"]))
                    arr[idx] += wt * eval_g(cv, dlog_g(f))
                out.append(UL["mixed_radix_quot_dft"](arr, conj_phase=True))
            return out
        Ax = get_A(x)
        Ah = get_A(h) if h != x else Ax
        # Product P[ci][ei] = Ax[ci][ei] * Ah[ci][ei]
        P = [[Ax[ci][ei] * Ah[ci][ei] for ei in range(n_quot)] for ci in range(len(chars_g))]
        # Compute f_hat
        f_arr = [0j] * (p ** L)
        def enum_f2(dim, flat, cur_g):
            if dim == len(UL["orders"]):
                f_arr[flat] = float(p ** a - 1) if car_inf_series_is_zero(cur_g, L, p) else -1.0
                return
            g_j = UL["gens"][dim]
            pw_g = (1,) + (0,) * L
            st = UL["strides"][dim]
            for c in range(UL["orders"][dim]):
                enum_f2(dim + 1, flat + c * st, s_mul(cur_g, pw_g, L, p))
                pw_g = s_mul(pw_g, g_j, L, p)
        enum_f2(0, 0, (1,) + (0,) * L)
        f_hat = [v / (p ** L) for v in UL["mixed_radix_quot_dft"](f_arr)]
        # Split variance into diagonal (e1 == e2) and off-diagonal (e1 != e2)
        denom = float(p ** (2 * (x + h)))
        diag_sum = 0.0
        tot_sum = 0.0
        for ci in range(len(chars_g)):
            s_c = 0j
            d_c = 0.0
            for ei in range(n_quot):
                term = f_hat[ei] * P[ci][ei]
                s_c += term
                d_c += abs(term) ** 2
            diag_sum += d_c
            tot_sum += abs(s_c) ** 2
        diag_var = diag_sum / denom
        tot_var = tot_sum / denom
        offdiag_var = tot_var - diag_var
        corr_results.append({
            "p": p, "b": b, "d": d, "a": a, "x": x, "h": h, "n_quot": n_quot,
            "diag_var_over_q_a_minus_d": round(diag_var * (p ** (d - a)), 5),
            "offdiag_var_over_q_a_minus_d": round(offdiag_var * (p ** (d - a)), 5),
            "total_var_over_q_a_minus_d": round(tot_var * (p ** (d - a)), 5),
            "abs_offdiag_over_diag": round(abs(offdiag_var) / max(1e-18, diag_var), 5),
            "note": "Exact split of sum_chi |sum_eta f_hat P|^2 into (e1=e2) and (e1!=e2)!",
        })

    return {"checks": checks, "violations": violations, "mf_results": mf_results, "corr_results": corr_results}

# ---------------------------------------------------------------------------
# Suite 6: Weapon 4 — Exact Asymptotic Scaling (incl. F_3 d=9 a=3 & F_5 d=10 a=2!)
# ---------------------------------------------------------------------------

def suite_6_weapon4_asymptotic_scaling() -> Dict:
    checks = 0
    violations = 0
    scaling = []

    # Exact fast spectral evaluation via G_{B^2} x (U_L / U_L^p) DFT!
    # Works for ANY (p, b, d, a, x, h) where p^x + p^h is <= ~40k!
    # Includes:
    #   F_3: (b=1, d=3, a=1, x=2, h=3), (b=1, d=6, a=2, x=4, h=4), (b=1, d=9, a=3, x=5, h=6) [177k pairs!]
    #   F_5: (b=1, d=5, a=1, x=3, h=4), (b=1, d=10, a=2, x=6, h=6) [244 MILLION pairs exact!]
    specs = [
        (3, 1, 3, 1, 2, 3, 1, "smooth"),
        (3, 1, 3, 1, 2, 3, 3, "const_1"),
        (3, 1, 6, 2, 4, 4, 2, "smooth"),
        (3, 1, 6, 2, 4, 4, 4, "const_1"),
        (3, 1, 9, 3, 5, 6, 2, "smooth"),
        (3, 1, 9, 3, 5, 6, 3, "smooth"),
        (3, 1, 9, 3, 5, 6, 6, "const_1"),
        (5, 1, 5, 1, 3, 4, 2, "smooth"),
        (5, 1, 5, 1, 3, 4, 4, "const_1"),
        (5, 1, 10, 2, 6, 6, 3, "smooth"),
        (5, 1, 10, 2, 6, 6, 6, "const_1"),
    ]
    for p, b, d, a, x, h, sm_deg, wmode in specs:
        t0 = time.perf_counter()
        B = (0, 1)
        _, dlog_g, ords_g, chars_g, eval_g = unit_group_chars_prime_sq(B, p)
        phi_B2 = len(chars_g)
        L = p * a - p + 1
        UL = build_UL_structure(L, p)
        n_quot = p ** (L - a + 1)

        # Build f_a_hat on U_L / U_L^p
        f_arr = [0j] * (p ** L)
        def enum_f(dim, flat, cur_g):
            if dim == len(UL["orders"]):
                f_arr[flat] = float(p ** a - 1) if car_inf_series_is_zero(cur_g, L, p) else -1.0
                return
            g_j = UL["gens"][dim]
            pw_g = (1,) + (0,) * L
            st = UL["strides"][dim]
            for c in range(UL["orders"][dim]):
                enum_f(dim + 1, flat + c * st, s_mul(cur_g, pw_g, L, p))
                pw_g = s_mul(pw_g, g_j, L, p)
        enum_f(0, 0, (1,) + (0,) * L)
        f_hat = [v / (p ** L) for v in UL["mixed_radix_quot_dft"](f_arr)]
        l1_fhat = sum(abs(v) for v in f_hat)

        # Build factor vectors indexed by (dlog(rem), dlog(top_L)) first (avoid re-factoring!)
        def build_v_map(deg_v):
            Mv = all_monics(deg_v, p)
            # Fast smooth filter: only test gcd(f, T) != 1 <=> f[0] == 0
            u_cnt = 0
            entries = []
            # For F_5 deg=6, trial division by irreds up to deg 3 is fast if we stop early
            irreds_small = []
            for dd in range(1, sm_deg + 1):
                irreds_small.extend(get_irreds(dd, p))
            for f in Mv:
                if f[0] == 0:
                    continue
                u_cnt += 1
                if wmode == "const_1":
                    dv = dlog_g(f)
                    ex = UL["dlog"](poly_top_s(f, L))
                    idx = sum(c * s for c, s in zip(ex, UL["strides"]))
                    entries.append((dv, idx))
                    continue
                # Check if f is sm_deg-smooth
                cur = f
                for g in irreds_small:
                    dg = len(g) - 1
                    while len(cur) - 1 >= dg:
                        q, r = poly_divmod(cur, g, p)
                        if not r:
                            cur = q
                        else:
                            break
                    if len(cur) - 1 == 0:
                        break
                if len(cur) - 1 == 0:
                    dv = dlog_g(f)
                    ex = UL["dlog"](poly_top_s(f, L))
                    idx = sum(c * s for c, s in zip(ex, UL["strides"]))
                    entries.append((dv, idx))
            mw = len(entries) / u_cnt
            return entries, 1.0 / mw, len(Mv)

        ex_list, wt_x, qx = build_v_map(x)
        if h == x:
            eh_list, wt_h, qh = ex_list, wt_x, qx
        else:
            eh_list, wt_h, qh = build_v_map(h)

        # Group by dv for ultra-fast character evaluation!
        def group_by_dv(entries):
            gmap = defaultdict(list)
            for dv, idx in entries:
                gmap[dv].append(idx)
            return gmap
        gx = group_by_dv(ex_list)
        gh = gx if h == x else group_by_dv(eh_list)

        var_nocar = 0.0
        var_car = 0.0
        var_tot = 0.0
        diag_car = 0.0
        max_Ax_over_sqrt = 0.0
        max_Ah_over_sqrt = 0.0
        l1_bound_tot = 0.0
        # For exact F_5, d=10, a=2, verify also the naive S21-2 bound q^{2a + L + 1 - d}
        for ci, cv in enumerate(chars_g):
            is0 = all(c == 0 for c in cv)
            arr_x = [0j] * (p ** L)
            for dv, idxs in gx.items():
                ch = eval_g(cv, dv) * wt_x
                for idx in idxs:
                    arr_x[idx] += ch
            Ax_c = UL["mixed_radix_quot_dft"](arr_x, conj_phase=True)
            if h == x:
                Ah_c = Ax_c
            else:
                arr_h = [0j] * (p ** L)
                for dv, idxs in gh.items():
                    ch = eval_g(cv, dv) * wt_h
                    for idx in idxs:
                        arr_h[idx] += ch
                Ah_c = UL["mixed_radix_quot_dft"](arr_h, conj_phase=True)
            if not is0:
                var_nocar += abs(Ax_c[0] * Ah_c[0]) ** 2
            sc = 0j
            dc = 0.0
            sl1 = 0.0
            for ei in range(n_quot):
                if not is0 or ei != 0:
                    max_Ax_over_sqrt = max(max_Ax_over_sqrt, abs(Ax_c[ei]) / math.sqrt(qx))
                    max_Ah_over_sqrt = max(max_Ah_over_sqrt, abs(Ah_c[ei]) / math.sqrt(qh))
                fh = f_hat[ei]
                if abs(fh) < 1e-12:
                    continue
                pr = Ax_c[ei] * Ah_c[ei]
                term = fh * pr
                sc += term
                dc += abs(term) ** 2
                sl1 += abs(fh) * abs(pr)
            var_car += abs(sc) ** 2
            diag_car += dc
            var_tot += abs(sc + (0j if is0 else Ax_c[0] * Ah_c[0])) ** 2
            l1_bound_tot += sl1 ** 2

        denom = float(qx * qh) ** 2
        var_nocar /= denom
        var_car /= denom
        diag_car /= denom
        var_tot /= denom
        l1_bound_tot /= denom

        # Exact physical cross-check on F_3 (d=6, smooth) and F_5 (d=5, smooth) to verify sign of conj_phase!
        if wmode == "smooth" and (p, d) in [(3, 6), (5, 5)]:
            B2 = poly_mul(B, B, p)
            MX_c, MH_c = all_monics(x, p), all_monics(h, p)
            def mk_wc(Ml):
                r = {f: (1.0 if (poly_gcd(f, B, p) == (1,) and largest_prime_deg(f, p) <= sm_deg) else 0.0) for f in Ml}
                uc = sum(1 for f in Ml if poly_gcd(f, B, p) == (1,))
                m0 = sum(r.values()) / uc
                return {f: v / m0 for f, v in r.items() if v > 0}
            wxc, whc = mk_wc(MX_c), mk_wc(MH_c)
            mu_c = (sum(wxc.values()) / len(MX_c)) * (sum(whc.values()) / len(MH_c))
            cnt_c = defaultdict(float)
            for Xc, vxc in wxc.items():
                for Yc, vyc in whc.items():
                    Kc = poly_mul(Xc, Yc, p)
                    Qc, remc = poly_divmod(Kc, B2, p)
                    if all(Qc[ii] == 0 for ii in range(p - 1, len(Qc), p)):
                        cnt_c[remc] += vxc * vyc
            uB2_c = [u for u in all_polys_lt(2 * b, p) if poly_gcd(u, B, p) == (1,)]
            nf_c = (len(uB2_c) * (p ** a)) / (len(MX_c) * len(MH_c))
            var_tot_phys = sum((nf_c * cnt_c[u] - mu_c) ** 2 for u in uB2_c) / len(uB2_c)
            checks += 1
            if abs(var_tot_phys - var_tot) > 1e-9:
                violations += 1
                print(f"MISMATCH phys vs spec for p={p},d={d}: {var_tot_phys} vs {var_tot}")

        # Also compare against S21-2 bound, ULp bound, and random-walk q^{a - d}!
        s21_2_bound = float(p ** (2 * a + L + 1 - d))
        ulp_bound = float(p ** (L + 1 - d))  # = p^{2 - p}!
        rw_ideal = float(p ** (a - d))
        checks += 1
        if var_car > l1_bound_tot + 1e-9:
            violations += 1
        dt = time.perf_counter() - t0
        scaling.append({
            "p": p, "b": b, "d": d, "a": a, "x": x, "h": h, "L": L, "sm_deg": sm_deg, "wmode": wmode,
            "total_pairs": qx * qh, "elapsed_s": round(dt, 3),
            "var_nocar_over_q_minus_d": round(var_nocar * (p ** d), 5),
            "var_car": var_car,
            "diag_car": diag_car,
            "var_tot": var_tot,
            "rw_ideal_q_a_minus_d": rw_ideal,
            "var_car_over_rw": round(var_car / rw_ideal, 5),
            "diag_car_over_rw": round(diag_car / rw_ideal, 5),
            "var_tot_over_rw": round(var_tot / rw_ideal, 5),
            "var_car_over_ulp_bound": round(var_car / ulp_bound, 7),
            "var_car_over_s21_2_bound": round(var_car / s21_2_bound, 9),
            "ulp_bound_q_2_minus_p": ulp_bound,
            "s21_2_bound_q_2a_minus_p_plus_2": s21_2_bound,
            "l1_fhat": round(l1_fhat, 5),
            "l1_fhat_over_q_Lp1_2": round(l1_fhat / (p ** ((L + 1) / 2.0)), 5),
            "max_Ax_over_sqrt_qx": round(max_Ax_over_sqrt, 5),
            "max_Ah_over_sqrt_qh": round(max_Ah_over_sqrt, 5),
            "log_p_var_car": round(math.log(max(1e-30, var_car)) / math.log(p), 4),
            "log_p_diag_car": round(math.log(max(1e-30, diag_car)) / math.log(p), 4),
            "log_p_a_minus_d": a - d,
            "log_p_ulp_bound": 2 - p,
            "log_p_s21_2_bound": 2 * a - p + 2,
        })

    return {"checks": checks, "violations": violations, "scaling": scaling}

def main():
    t_start = time.perf_counter()
    out = {}
    for name, fn in [
        ("suite_1_hostile_audit_bridge", suite_1_hostile_audit_bridge),
        ("suite_2_ULp_quotient_theorem", suite_2_ULp_quotient_theorem),
        ("suite_3_weapon1_B_averaging_3tensor", suite_3_weapon1_B_averaging_3tensor),
        ("suite_4_weapon2_free_factor_Z", suite_4_weapon2_free_factor_Z),
        ("suite_5_weapon3_multifactor_and_corr", suite_5_weapon3_multifactor_and_corr),
        ("suite_6_weapon4_asymptotic_scaling", suite_6_weapon4_asymptotic_scaling),
    ]:
        ts = time.perf_counter()
        res = fn()
        res["runtime_s"] = round(time.perf_counter() - ts, 3)
        out[name] = res
        print(f"[{name}] checks={res['checks']} violations={res['violations']} time={res['runtime_s']}s", flush=True)

    tot_checks = sum(v["checks"] for v in out.values())
    tot_viol = sum(v["violations"] for v in out.values())
    payload = {
        "meta": {
            "author": "nap",
            "wave": "S22-1",
            "total_checks": tot_checks,
            "total_violations": tot_viol,
            "total_runtime_s": round(time.perf_counter() - t_start, 3),
        },
        "suites": out,
    }
    res_path = Path(__file__).resolve().parent.parent / "results" / "s22_1_results.json"
    res_path.parent.mkdir(parents=True, exist_ok=True)
    with res_path.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")
    print(f"DONE: {tot_checks} checks, {tot_viol} violations, {payload['meta']['total_runtime_s']}s -> {res_path.name}")
    assert tot_viol == 0, f"Violations detected: {tot_viol}"

if __name__ == "__main__":
    main()
