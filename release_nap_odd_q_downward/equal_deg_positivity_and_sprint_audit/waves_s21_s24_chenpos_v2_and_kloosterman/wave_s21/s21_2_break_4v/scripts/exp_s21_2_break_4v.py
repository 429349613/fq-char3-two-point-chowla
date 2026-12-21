#!/usr/bin/env python3
"""
Wave S21-2: Three New Attacks on the 4v <= 1 + u Wall of hexagon:2612.01695v1
Author: nap
Pure Python 3 stdlib only. Run with: py -3 -B -I scripts/exp_s21_2_break_4v.py
"""
from __future__ import annotations

import cmath
import json
import math
import random
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

# ---------------------------------------------------------------------------
# Minimal finite-field polynomial arithmetic over F_p[T] (ascending coeffs)
# ---------------------------------------------------------------------------

def poly_trim(a: List[int], p: int) -> Tuple[int, ...]:
    b = [x % p for x in a]
    while b and b[-1] == 0:
        b.pop()
    return tuple(b)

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
    assert g == (1,), f"Not invertible: gcd={g}"
    return poly_mod(s, m, p)

def poly_deriv(a: Sequence[int], p: int) -> Tuple[int, ...]:
    res = [(i * a[i]) % p for i in range(1, len(a))]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)

def poly_wronskian(b: Sequence[int], u: Sequence[int], p: int) -> Tuple[int, ...]:
    return poly_sub(poly_mul(b, poly_deriv(u, p), p), poly_mul(poly_deriv(b, p), u, p), p)

def poly_pow_p(a: Sequence[int], p: int) -> Tuple[int, ...]:
    if not a:
        return ()
    res = [0] * ((len(a) - 1) * p + 1)
    for i, ai in enumerate(a):
        res[i * p] = ai  # Fermat: a^p = a in F_p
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

def poly_eval(a: Sequence[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc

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
    # Check x^{p^k} - x mod f for k = 1..d//2
    t = (0, 1)
    cur = t
    for k in range(1, d // 2 + 1):
        cur = poly_pow_mod(cur, p, f, p)
        g = poly_gcd(poly_sub(cur, t, p), f, p)
        if len(g) - 1 > 0:
            return False
    return True

def factor_monic(f: Tuple[int, ...], p: int) -> List[Tuple[Tuple[int, ...], int]]:
    # Small-degree factoring via trial division by irreducibles (cached outside)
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

_IRRED_CACHE: Dict[Tuple[int, int], List[Tuple[int, ...]]] = {}

def get_irreds(d: int, p: int) -> List[Tuple[int, ...]]:
    key = (d, p)
    if key not in _IRRED_CACHE:
        _IRRED_CACHE[key] = [f for f in all_monics(d, p) if is_irred(f, p)]
    return _IRRED_CACHE[key]

def mobius_of(f: Tuple[int, ...], p: int) -> int:
    if not f:
        return 0
    facs = factor_monic(f, p)
    for _, e in facs:
        if e >= 2:
            return 0
    return -1 if len(facs) % 2 == 1 else 1

def least_prime_deg(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    if not facs:
        return 10**9
    return min(len(g) - 1 for g, _ in facs)

def largest_prime_deg(f: Tuple[int, ...], p: int) -> int:
    facs = factor_monic(f, p)
    if not facs:
        return 0
    return max(len(g) - 1 for g, _ in facs)

def omega_big(f: Tuple[int, ...], p: int) -> int:
    return sum(e for _, e in factor_monic(f, p))

def is_sqf(f: Tuple[int, ...], p: int) -> bool:
    return all(e == 1 for _, e in factor_monic(f, p))

def res_inf_num_den(num: Sequence[int], den: Sequence[int], p: int) -> int:
    # Coefficient of t^{-1} in num(t)/den(t) at infinity (den monic)
    if not num:
        return 0
    dn = len(num) - 1
    dd = len(den) - 1
    if dn < dd - 1:
        return 0
    _, rem = poly_divmod(num, den, p)
    return rem[dd - 1] if len(rem) > dd - 1 else 0

def car_num_den_sq_is_zero(K: Sequence[int], B: Sequence[int], p: int) -> bool:
    # Exact test of Car(K / B^2) = 0 in F_p(t):
    # (1) finite simple poles at squarefree B vanish iff K' B' - K B'' == 0 mod B (when (K, B)=1)
    #     More generally, for every prime pi | B, res_pi(K/B^2) = 0.
    #     Since B is sqf, expand K/B^2 = ... + c_1/(t-a) + c_2/(t-a)^2 => c_1 = (K' B' - K B'') / (B')^3 mod B.
    # (2) polynomial part Q = K // B^2 has [t^{pi - 1}] Q = 0 for all i >= 1.
    B2 = poly_mul(B, B, p)
    Q, R = poly_divmod(K, B2, p)
    # infinity part: [t^{pi-1}] Q == 0
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    # finite part (for squarefree B): (K' B' - K B'') == 0 mod B
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    Kp = poly_deriv(K, p)
    fin = poly_sub(poly_mul(Kp, Bp, p), poly_mul(K, Bpp, p), p)
    if poly_mod(fin, B, p) != ():
        return False
    return True

def car_inf_is_zero(K: Sequence[int], B2: Sequence[int], p: int) -> bool:
    Q, _ = poly_divmod(K, B2, p)
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    return True

def car_inf_vec(K: Sequence[int], B2: Sequence[int], a: int, p: int) -> Tuple[int, ...]:
    Q, _ = poly_divmod(K, B2, p)
    return tuple(Q[p * (i + 1) - 1] if p * (i + 1) - 1 < len(Q) else 0 for i in range(a))

def e_p(x: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (x % p) / p)

# ---------------------------------------------------------------------------
# Exact rational log/series utilities matching hexagon:2612.01695v1 app:strip
# ---------------------------------------------------------------------------

def log_bounds_frac(x: Fraction, terms: int = 24) -> Tuple[Fraction, Fraction]:
    # log(x) = 2 * sum_{k>=0} w^{2k+1}/(2k+1), w = (x-1)/(x+1)
    w = (x - 1) / (x + 1)
    w2 = w * w
    s = Fraction(0)
    pw = w
    for k in range(terms):
        s += pw / (2 * k + 1)
        pw *= w2
    rem = 2 * abs(pw) / ((2 * terms + 1) * (1 - w2))
    lo = 2 * s - rem if w < 0 else 2 * s
    hi = 2 * s + rem if w > 0 else 2 * s
    return lo, hi

# ---------------------------------------------------------------------------
# Multiplicative group (F_p[T] / M)^x character table for small M
# ---------------------------------------------------------------------------

def unit_group_chars(M: Tuple[int, ...], p: int):
    """Build exact elements and character table of (F_p[T]/M)^x for small M (sqf or B^2)."""
    dm = len(M) - 1
    facs = factor_monic(M, p)
    # Build cyclic decomposition per prime-power factor pi^e
    comp_data = []
    for pi, e in facs:
        pie = (1,)
        for _ in range(e):
            pie = poly_mul(pie, pi, p)
        dpi = len(pi) - 1
        q_pi = p ** dpi
        # For e=1: cyclic of order q_pi - 1
        # For e=2: G = (F_{q_pi}^x) x (1 + pi * F_{q_pi}[T]/(pi)) ~ Z_{q_pi - 1} x (Z_p)^{dpi}
        elems = [u for u in all_polys_lt(len(pie) - 1, p) if poly_gcd(u, pi, p) == (1,)]
        if e == 1:
            order = q_pi - 1
            # find generator
            divs = [d for d in range(2, order + 1) if order % d == 0 and all(d % k != 0 for k in range(2, d) if order % k == 0)]
            prime_divs = set()
            tmp = order
            dd = 2
            while dd * dd <= tmp:
                while tmp % dd == 0:
                    prime_divs.add(dd)
                    tmp //= dd
                dd += 1
            if tmp > 1:
                prime_divs.add(tmp)
            gen = None
            for g in elems:
                if all(poly_pow_mod(g, order // qd, pie, p) != (1,) for qd in prime_divs):
                    gen = g
                    break
            assert gen is not None
            dlog = {}
            cur = (1,)
            for k in range(order):
                dlog[cur] = (k,)
                cur = poly_mod(poly_mul(cur, gen, p), pie, p)
            orders = [order]
            comp_data.append((pie, orders, dlog))
        elif e == 2:
            # Find Teichmuller lift of generator of (F_p[T]/pi)^x: order q_pi - 1
            order1 = q_pi - 1
            prime_divs = set()
            tmp = order1
            dd = 2
            while dd * dd <= tmp:
                while tmp % dd == 0:
                    prime_divs.add(dd)
                    tmp //= dd
                dd += 1
            if tmp > 1:
                prime_divs.add(tmp)
            gen1 = None
            for u in all_polys_lt(dpi, p):
                if not u:
                    continue
                if all(poly_pow_mod(u, order1 // qd, pi, p) != (1,) for qd in prime_divs):
                    gen1 = poly_pow_mod(u, p, pie, p)
                    if poly_pow_mod(gen1, order1, pie, p) == (1,):
                        # verify order1
                        if all(poly_pow_mod(gen1, order1 // qd, pie, p) != (1,) for qd in prime_divs):
                            break
                    gen1 = None
            assert gen1 is not None
            # u = gen1^k * (1 + pi * v) mod pi^2, where v in V_{dpi}
            teich = {}
            cur = (1,)
            for k in range(order1):
                teich[cur] = k
                cur = poly_mod(poly_mul(cur, gen1, p), pie, p)
            dlog = {}
            for t_el, k in teich.items():
                t_inv = poly_inv_mod(t_el, pie, p)
                for u in elems:
                    pass
                break
            for u in elems:
                # u^p == t_el^p mod pi, and u_0 = u mod pi matches t_el mod pi
                u_mod = poly_mod(u, pi, p)
                # find k with gen1^k == u_mod mod pi
                found_k = None
                for t_el, k in teich.items():
                    if poly_mod(t_el, pi, p) == u_mod:
                        found_k = k
                        diff = poly_mod(poly_mul(u, poly_inv_mod(t_el, pie, p), p), pie, p)
                        # diff = 1 + pi * v
                        sub = poly_sub(diff, (1,), p)
                        v, rem = poly_divmod(sub, pi, p)
                        assert rem == ()
                        vec = tuple(v[i] if i < len(v) else 0 for i in range(dpi))
                        dlog[u] = (found_k,) + vec
                        break
                assert found_k is not None
            orders = [order1] + [p] * dpi
            comp_data.append((pie, orders, dlog))
        else:
            raise NotImplementedError("Only e in {1, 2}")

    # Combine orders and dlog map via CRT
    all_orders: List[int] = []
    for _, ords, _ in comp_data:
        all_orders.extend(ords)
    def dlog_of(u: Tuple[int, ...]) -> Tuple[int, ...] | None:
        vec: List[int] = []
        for pie, _, dlog in comp_data:
            um = poly_mod(u, pie, p)
            if um not in dlog:
                return None
            vec.extend(dlog[um])
        return tuple(vec)

    # Enumerate character index vectors
    char_vecs = [()]
    for o in all_orders:
        char_vecs = [cv + (a,) for cv in char_vecs for a in range(o)]

    def eval_char(cv: Tuple[int, ...], dv: Tuple[int, ...]) -> complex:
        phase = 0.0
        for c, d, o in zip(cv, dv, all_orders):
            if c and d:
                phase += (c * d) / o
        return cmath.exp(2j * math.pi * phase)

    return all_orders, dlog_of, char_vecs, eval_char

# ---------------------------------------------------------------------------
# Suite 1: Attack A — Primary-source eq:odd-size1..3 & th:row-multiple geometry
# ---------------------------------------------------------------------------

def suite_1_primary_source_and_feasibility() -> Dict:
    checks = 0
    violations = 0

    # 1a. Verify exact symbolic identities at limiting values for p = 3, 5, 7, 11, 13, 17, 101
    #     s=0, r=a=m/(p-1), d=m+a, b=v, tau=Delta-a, m=1-u-v, Delta=v-u
    id_rows = []
    for p in [3, 5, 7, 11, 13, 17, 101]:
        # Test exact Fraction grid (u, v)
        max_err = Fraction(0)
        for u_i in range(0, 50, 5):
            for v_i in range(u_i, 51, 5):
                u = Fraction(u_i, 100)
                v = Fraction(v_i, 100)
                m = 1 - u - v
                Delta = v - u
                a = m / (p - 1)
                d = m + a
                b = v
                tau = Delta - a
                lhs1 = d - b - 3 * a - 2 * tau
                rhs1 = 1 - 4 * v + u
                lhs2 = m - 3 * Delta
                rhs2 = 1 - 4 * v + 2 * u
                if lhs1 != rhs1 or lhs2 != rhs2:
                    violations += 1
                checks += 1
                # Also check eq:odd-bad with full d - a = m budget: Delta - r < d - a
                lhs3 = (d - a) - (Delta - a)
                rhs3 = (p - u - (2 * p - 1) * v) / (p - 1)
                if lhs3 != rhs3:
                    violations += 1
                checks += 1
        # Check if (2p - 1) v < p - u covers 100% of 0 <= u <= v <= 1/2 (strict interior)
        # Worst case is u = v -> (2p) v < p <=> v < 1/2; u = 0 -> v < p/(2p-1) > 1/2!
        # Wait: at v = 1/2, u = 0: (2p-1)/2 = p - 1/2 < p (holds for ALL p >= 3!)
        # At v = 1/2, u = 0.49: (2p-1)/2 < p - 0.49 <=> 0.49 < 0.50 (holds for ALL p >= 3!)
        # At v = 0.50, u = 0.50: Delta = 0, so tau = 0 < m!
        u_test, v_test = Fraction(49, 100), Fraction(50, 100)
        slack_hm = Fraction(p) - u_test - (2 * p - 1) * v_test
        if not (slack_hm > 0):
            violations += 1
        checks += 1
        id_rows.append({
            "p": p,
            "crossover_rm_vs_ob_u": str(Fraction(p - 4, 3 * p - 8)),
            "crossover_rm_vs_ob_v": str(Fraction(p - 2, 3 * p - 8)),
            "full_budget_slack_at_049_050": str(slack_hm),
        })

    # 1b. Exact geometry over 325 full M x M rects (24 <= j <= i <= 48),
    #     257 retained §19.3 rects, and H x M strip [0.36, 0.417] x [0.49, 0.50]
    total_mm = 0
    retained_193 = 0
    viol_4v_ret_opt = 0
    viol_4v_ret = 0
    viol_rm5_ret = 0
    viol_rm7_ret = 0
    viol_rm5_or_r4_mm = 0
    viol_rm7_or_r4_mm = 0
    viol_3v_or_r4_ret = 0
    viol_2v_ret = 0
    viol_u_plus_v_lt1_ret = 0

    for i in range(24, 49):
        for j in range(24, i + 1):
            total_mm += 1
            a = Fraction(i, 100)
            b = a + Fraction(1, 100)
            l = Fraction(j, 100)
            e = l + Fraction(1, 100)
            # Rule 4: 8a + 5l >= 6.0001
            if 8 * i + 5 * j > 600:
                continue
            dYp = min(1 - 2 * b, (1 + a) / 4) - Fraction(1, 10000)
            if e <= dYp:
                continue
            retained_193 += 1
            # Test optimistic corner (4a > 1 + e, matching S17-1 253/257) and worst-case corner (4b > 1 + l, 256/257)
            if 4 * a > 1 + e:
                viol_4v_ret_opt += 1
            if 4 * b > 1 + l:
                viol_4v_ret += 1
            if 5 * b > 1 + 3 * l:
                viol_rm5_ret += 1
            if 7 * b > 1 + 5 * l:
                viol_rm7_ret += 1
            if 3 * b > 1 + l:
                viol_3v_or_r4_ret += 1
            if 2 * b > 1 + l:
                viol_2v_ret += 1
            if b + l >= 1:
                viol_u_plus_v_lt1_ret += 1
            if 5 * b > 1 + 3 * l and 8 * i + 5 * j <= 600:
                viol_rm5_or_r4_mm += 1
            if 7 * b > 1 + 5 * l and 8 * i + 5 * j <= 600:
                viol_rm7_or_r4_mm += 1

    # Also test H x M strip [0.36, 0.417] x [0.49, 0.50]
    hm_min_4v_gap = Fraction(49, 100) * 4 - (1 + Fraction(417, 1000))
    hm_min_rm5_gap = Fraction(49, 100) * 5 - (1 + 3 * Fraction(417, 1000))
    hm_min_rm7_gap = Fraction(49, 100) * 7 - (1 + 5 * Fraction(417, 1000))
    hm_min_3v_gap = Fraction(49, 100) * 3 - (1 + Fraction(417, 1000))
    hm_max_3v_gap = Fraction(50, 100) * 3 - (1 + Fraction(36, 100))
    hm_max_2v_gap = Fraction(50, 100) * 2 - (1 + Fraction(36, 100))
    hm_max_uv_sum = Fraction(50, 100) + Fraction(417, 1000)

    # Check tau = 0, r = 0 limit of Prop odd-variance: (1 - 3/p) m > v
    tau0_r0_p5_uv = (Fraction(2, 5) * Fraction(2, 100)) - Fraction(49, 100)  # negative!
    tau0_r0_pinf_uv = Fraction(2, 100) - Fraction(49, 100)  # negative!
    assert retained_193 == 257, f"Expected 257 retained rects, got {retained_193}"
    assert viol_4v_ret_opt == 253, f"Expected 253 (4a>1+e), got {viol_4v_ret_opt}"
    assert viol_2v_ret == 0 and viol_u_plus_v_lt1_ret == 0
    checks += 3

    return {
        "checks": checks,
        "violations": violations,
        "char_rows": id_rows,
        "mm_geometry": {
            "total_mm": total_mm,
            "retained_193": retained_193,
            "viol_4a_gt_1pe_retained_S17_1": viol_4v_ret_opt,
            "viol_4b_gt_1pl_retained_strict": viol_4v_ret,
            "viol_rm5_5v_le_1p3u_retained": viol_rm5_ret,
            "viol_rm7_7v_le_1p5u_retained": viol_rm7_ret,
            "viol_3v_le_1pu_retained": viol_3v_or_r4_ret,
            "viol_2v_le_1pu_retained": viol_2v_ret,
            "viol_uv_lt_1_retained": viol_u_plus_v_lt1_ret,
        },
        "hm_strip": {
            "min_4v_minus_1pu": float(hm_min_4v_gap),
            "min_5v_minus_1p3u_p5": float(hm_min_rm5_gap),
            "min_7v_minus_1p5u_p7": float(hm_min_rm7_gap),
            "min_3v_minus_1pu": float(hm_min_3v_gap),
            "max_3v_minus_1pu": float(hm_max_3v_gap),
            "max_2v_minus_1pu": float(hm_max_2v_gap),
            "max_u_plus_v": float(hm_max_uv_sum),
            "rm5_rule4_overlap_u": float(Fraction(22, 49)),
            "rm7_rule4_overlap_u": float(Fraction(34, 75)),
            "tau0_r0_p5_slack_at_049_049": float(tau0_r0_p5_uv),
            "tau0_r0_pinf_slack_at_049_049": float(tau0_r0_pinf_uv),
        },
    }

# ---------------------------------------------------------------------------
# Suite 2: Attack A — New K = X Y (deg X = deg Y = b + d/2) Variance & U_d Test
# ---------------------------------------------------------------------------

def mat_op_norm_power(M: List[List[complex]], iters: int = 35) -> float:
    """Deterministic power iteration on M^* M for operator norm (no numpy needed)."""
    rows = len(M)
    cols = len(M[0])
    v = [complex(math.cos(i * 1.6180339), math.sin(i * 2.7182818)) for i in range(cols)]
    nv = math.sqrt(sum(abs(x) ** 2 for x in v))
    v = [x / nv for x in v]
    sigma = 0.0
    for _ in range(iters):
        u = [sum(M[r][c] * v[c] for c in range(cols)) for r in range(rows)]
        nu = math.sqrt(sum(abs(x) ** 2 for x in u))
        if nu < 1e-15:
            return 0.0
        u = [x / nu for x in u]
        w = [sum(M[r][c].conjugate() * u[r] for r in range(rows)) for c in range(cols)]
        nw = math.sqrt(sum(abs(x) ** 2 for x in w))
        sigma = nw
        v = [x / nw for x in w]
    return sigma

def suite_2_bilinear_kxy_variance() -> Dict:
    checks = 0
    violations = 0

    # 2a. Exact Parseval identity WITHOUT Car_inf over F_5[T] (b=1, d=2, x=2; B=T) & F_7[T] (b=1, d=2, x=2)
    parseval_tests = []
    for p, B, x_deg, h_deg in [(5, (0, 1), 2, 2), (7, (0, 1), 2, 2), (5, (1, 1, 1), 3, 3)]:
        B2 = poly_mul(B, B, p)
        b_deg = len(B) - 1
        d_deg = x_deg + h_deg - 2 * b_deg
        MX = all_monics(x_deg, p)
        MH = all_monics(h_deg, p)
        # Weight: smooth indicator normalized on units (or non-constant smooth-ish weight)
        # Use w(X) = 1 if largest_prime_deg(X) <= x_deg - 1 (reducible!) else 0, normalized to mean 1 on (X,B)=1
        # Wait: for x_deg=2, reducible monics are products of two linears
        def make_w(M_list):
            raw = {}
            for f in M_list:
                if poly_gcd(f, B, p) != (1,):
                    raw[f] = 0.0
                else:
                    raw[f] = 1.0 if largest_prime_deg(f, p) <= max(1, x_deg - 1) else 0.0
            cnt_u = sum(1 for f in M_list if poly_gcd(f, B, p) == (1,))
            mean_w = sum(raw.values()) / cnt_u
            return {f: (val / mean_w if poly_gcd(f, B, p) == (1,) else 0.0) for f, val in raw.items()}, mean_w

        wx, mx = make_w(MX)
        wh, mh = make_w(MH)
        # Wait: for B of deg 2 over F_5, |G_{B^2}| = 25*24 = 600 — keep character table exact only for small B
        if b_deg == 1:
            _, dlog_of, char_vecs, eval_char = unit_group_chars(B2, p)
            phi_B2 = len(char_vecs)
            # Physical variance
            counts = defaultdict(float)
            for X in MX:
                if wx[X] == 0.0:
                    continue
                for Y in MH:
                    if wh[Y] == 0.0:
                        continue
                    rem = poly_mod(poly_mul(X, Y, p), B2, p)
                    counts[rem] += wx[X] * wh[Y]
            c_B_x = sum(wx.values()) / len(MX)
            c_B_h = sum(wh.values()) / len(MH)
            norm_fac = phi_B2 / (len(MX) * len(MH))
            # Enumerate all units mod B^2
            units_B2 = [u for u in all_polys_lt(len(B2) - 1, p) if poly_gcd(u, B, p) == (1,)]
            assert len(units_B2) == phi_B2
            var_phys = sum(abs(norm_fac * counts[xi] - c_B_x * c_B_h) ** 2 for xi in units_B2) / phi_B2
            # Spectral side
            var_spec = 0.0
            max_AX_over_sqrt = 0.0
            for cv in char_vecs:
                if all(c == 0 for c in cv):
                    continue
                AX = sum(wx[X] * eval_char(cv, dlog_of(X)) for X in MX if wx[X] != 0.0)
                AH = sum(wh[Y] * eval_char(cv, dlog_of(Y)) for Y in MH if wh[Y] != 0.0)
                var_spec += (abs(AX) ** 2) * (abs(AH) ** 2)
                max_AX_over_sqrt = max(max_AX_over_sqrt, abs(AX) / math.sqrt(len(MX)))
            var_spec /= (len(MX) ** 2 * len(MH) ** 2)
            diff = abs(var_phys - var_spec)
            if diff > 1e-11:
                violations += 1
            checks += 1
            parseval_tests.append({
                "p": p, "b": b_deg, "d": d_deg, "x": x_deg, "phi_B2": phi_B2,
                "var_phys": var_phys, "var_spec": var_spec, "diff": diff,
                "q_minus_d": float(p ** (-d_deg)),
                "ratio_var_to_q_minus_d": var_phys * (p ** d_deg),
                "max_AX_over_sqrt_qx": max_AX_over_sqrt,
            })
        else:
            # p=5, b=2, B = t^2 + t + 1 (irred), x=h=3, d=2, |G_{B^2}| = 24*25 = 600
            counts = defaultdict(float)
            for X in MX:
                if wx[X] == 0.0:
                    continue
                for Y in MH:
                    if wh[Y] == 0.0:
                        continue
                    counts[poly_mod(poly_mul(X, Y, p), B2, p)] += wx[X] * wh[Y]
            phi_B2 = (p ** b_deg - 1) * (p ** b_deg)
            c_B = (sum(wx.values()) / len(MX)) * (sum(wh.values()) / len(MH))
            norm_fac = phi_B2 / (len(MX) * len(MH))
            # Check sum of counts == sum(wx)*sum(wh)
            assert abs(sum(counts.values()) - sum(wx.values()) * sum(wh.values())) < 1e-9
            var_phys = (
                sum((norm_fac * val - c_B) ** 2 for val in counts.values())
                + (phi_B2 - len(counts)) * (c_B ** 2)
            ) / phi_B2
            checks += 1
            parseval_tests.append({
                "p": p, "b": b_deg, "d": d_deg, "x": x_deg, "phi_B2": phi_B2,
                "var_phys": var_phys, "q_minus_d": float(p ** (-d_deg)),
                "ratio_var_to_q_minus_d": var_phys * (p ** d_deg),
                "note": "Exact physical variance over all 600 units mod B^2 (B irred deg 2)",
            })

    # 2b. Test Car_inf(XY/B^2) = 0 in F_5[T], p=5, a=1, d=5!
    #     Use b=1 (B = T - alpha, 5 monics; deg B^2 = 2, deg K = 2+5 = 7, x=3, h=4 -> 2b+d = 7)
    #     Compare S(chi, beta) with beta != 0 against ||M_beta||_op^2 ||v||^4 threshold AND random-walk q^{2x+a}!
    #     Also test Gate 1 adversaries: w = 1, w = 2-smooth, w = mu, w = 1_{Omega odd} (Selberg parity mimic)!
    p = 5
    b_deg, d_deg, a_deg = 1, 5, 1
    x_deg, h_deg = 3, 4  # x + h = 7 = 2b + d
    MX = all_monics(x_deg, p)  # 125
    MH = all_monics(h_deg, p)  # 625
    # Precompute factorizations for speed
    wx_types = {
        "const_1": {f: 1.0 for f in MX},
        "smooth_deg2": {f: (1.0 if largest_prime_deg(f, p) <= 2 else 0.0) for f in MX},
        "mobius": {f: float(mobius_of(f, p)) for f in MX},
        "selberg_odd": {f: (1.0 if (is_sqf(f, p) and omega_big(f, p) % 2 == 1) else 0.0) for f in MX},
    }
    wh_types = {
        "const_1": {f: 1.0 for f in MH},
        "smooth_deg2": {f: (1.0 if largest_prime_deg(f, p) <= 2 else 0.0) for f in MH},
        "mobius": {f: float(mobius_of(f, p)) for f in MH},
        "selberg_odd": {f: (1.0 if (is_sqf(f, p) and omega_big(f, p) % 2 == 1) else 0.0) for f in MH},
    }
    # Normalize positive weights to mean 1 on (X,B)=1 per B
    car_var_results = {}
    for wname in ["const_1", "smooth_deg2", "mobius", "selberg_odd"]:
        tot_var_car = 0.0
        tot_var_nocar = 0.0
        tot_S_sq_avg = 0.0
        tot_v2_ratio = 0.0
        B_list = [(alpha, 1) for alpha in range(p)]  # all 5 linear monic B
        for B in B_list:
            B2 = poly_mul(B, B, p)
            _, dlog_of, char_vecs, eval_char = unit_group_chars(B2, p)
            phi_B2 = len(char_vecs)  # 20
            # Prepare weights restricted to units mod B (mean-1 normalized for positive weights)
            wx_B = {f: (wx_types[wname][f] if poly_gcd(f, B, p) == (1,) else 0.0) for f in MX}
            wh_B = {f: (wh_types[wname][f] if poly_gcd(f, B, p) == (1,) else 0.0) for f in MH}
            if wname in ("const_1", "smooth_deg2", "selberg_odd"):
                mx = sum(wx_B.values()) / sum(1 for f in MX if poly_gcd(f, B, p) == (1,))
                mh = sum(wh_B.values()) / sum(1 for f in MH if poly_gcd(f, B, p) == (1,))
                wx_B = {f: v / mx for f, v in wx_B.items()}
                wh_B = {f: v / mh for f, v in wh_B.items()}
            # Physical counts mod B^2 with and without Car_inf(XY/B^2) = 0
            # AND joint (rem, digit) histogram for instant spectral evaluation!
            cnt_car = defaultdict(float)
            cnt_all = defaultdict(float)
            hist_rd = defaultdict(float)
            sum_x = sum(wx_B.values()) / len(MX)
            sum_h = sum(wh_B.values()) / len(MH)
            for X in MX:
                vx = wx_B[X]
                if vx == 0.0:
                    continue
                for Y in MH:
                    vy = wh_B[Y]
                    if vy == 0.0:
                        continue
                    K = poly_mul(X, Y, p)
                    Q, rem = poly_divmod(K, B2, p)
                    prod_w = vx * vy
                    cnt_all[rem] += prod_w
                    is_c0 = True
                    for ii in range(p - 1, len(Q), p):
                        if Q[ii] != 0:
                            is_c0 = False
                            break
                    if is_c0:
                        cnt_car[rem] += prod_w
                    if B == (0, 1):
                        digit = Q[p - 1] if p - 1 < len(Q) else 0
                        hist_rd[(rem, digit)] += prod_w
            units_B2 = [u for u in all_polys_lt(len(B2) - 1, p) if poly_gcd(u, B, p) == (1,)]
            nf_all = phi_B2 / (len(MX) * len(MH))
            nf_car = (phi_B2 * (p ** a_deg)) / (len(MX) * len(MH))
            mu_exp = sum_x * sum_h
            tot_var_nocar += sum(abs(nf_all * cnt_all[u] - mu_exp) ** 2 for u in units_B2) / phi_B2
            tot_var_car += sum(abs(nf_car * cnt_car[u] - mu_exp) ** 2 for u in units_B2) / phi_B2

            # Spectral decomposition S(chi, beta) from hist_rd (exact & O(phi_B2 * p^2)!)
            if B == (0, 1):
                S_sq = 0.0
                # Check exact Parseval on Car_inf too: (1/phi_B2) sum_xi |nf_car*cnt_car - mu|^2
                hist_items = [(dlog_of(rem), dig, wt) for (rem, dig), wt in hist_rd.items()]
                for beta1 in range(1, p):
                    for cv in char_vecs:
                        val = 0j
                        for dv, dig, wt in hist_items:
                            val += wt * eval_char(cv, dv) * e_p(beta1 * dig, p)
                        S_sq += abs(val) ** 2
                # Normalize by q^{2b} * q^a * q^{x+h+d} (the naive ||M_beta||_op^2 bound!)
                # and by q^{2b} * q^a * q^{x+h+d-2a} (needed threshold!)
                # and by q^{2b} * q^a * q^{x+h+a} (random-walk ideal!)
                denom_op = (phi_B2) * (p - 1) * (p ** (x_deg + h_deg + d_deg))
                denom_need = (phi_B2) * (p - 1) * (p ** (x_deg + h_deg + d_deg - 2 * a_deg))
                denom_rw = (phi_B2) * (p - 1) * (p ** (x_deg + h_deg + a_deg))
                tot_S_sq_avg = S_sq / denom_op
                tot_v2_ratio = S_sq / denom_need
                tot_rw_ratio = S_sq / denom_rw
        tot_var_car /= len(B_list)
        tot_var_nocar /= len(B_list)
        car_var_results[wname] = {
            "var_nocar_avg_B": tot_var_nocar,
            "var_car_avg_B": tot_var_car,
            "var_car_over_q_a_minus_d": tot_var_car / (p ** (a_deg - d_deg)),
            "var_nocar_over_q_minus_d": tot_var_nocar / (p ** (-d_deg)),
            "S_sq_over_Mop2_bound_B_eq_T": tot_S_sq_avg,
            "S_sq_over_needed_threshold": tot_v2_ratio,
            "S_sq_over_random_walk_q_2x_a": tot_rw_ratio,
        }

    # 2c. Exact M_beta operator norm on U_d for F_5, d = 5, a = 1, B = T (and B = T + 1), beta = t^{-5}
    #     Wait: U_5 has size 5^5 = 3125 (too slow in pure Python for power iter).
    #     Instead test F_3 (p=3, d=3, a=1: |U_3| = 27!) and verify exact bilinear pairing rank on F_5 (d=5, a=1)!
    #     Wait: ALSO compute exact F_5 operator norm on U_d truncated to top 5 digits with beta = t^{-5} — note
    #     [t^{-5}](f * u * v) = sum_{i=0}^5 (f*u)_i v_{5-i}: it factors through a 6-term convolution,
    #     let's compute exact singular values on F_3 (d=3, |U_3|=27) AND F_5 truncated matrix (q=5, d=5, degree-1..4)!
    p3 = 3
    u3_elems = [(1,) + tuple(c) for c in [[i, j, k] for i in range(p3) for j in range(p3) for k in range(p3)]]
    # Represent series 1 + a1 s + a2 s^2 + a3 s^3 mod s^4 (s = t^{-1}); B = T => f = 1
    def mul_s(a, b, d, pp):
        r = [0] * (d + 1)
        for i in range(d + 1):
            for j in range(d + 1 - i):
                r[i + j] = (r[i + j] + a[i] * b[j]) % pp
        return tuple(r)
    # beta = t^{-3}: tests [s^3](x * y) = x0 y3 + x1 y2 + x2 y1 + x3 y0 (with x0=y0=1, it's x1 y2 + x2 y1 + x3 + y3!)
    # Notice x3 and y3 are ADDITIVE (separable!) so M_beta = diag(e(x3)) (1_x1,x2, e(x1 y2 + x2 y1)) diag(e(y3))!
    # Rank of M_beta is p^{d-p} = 3^0? NO: x1 y2 + x2 y1 has rank 3^2 = 9, NOT 3^3 = 27!!
    # So ||M_beta||_op = sqrt(3) * 3^{(d)/2}? Wait: compute EXACTLY!
    M3 = [[e_p(mul_s(x, y, 3, p3)[3], p3) for y in u3_elems] for x in u3_elems]
    sigma_M3 = mat_op_norm_power(M3, iters=40)
    # Exact check: x3, y3 shift constant (multiplier 3), x1, y1, x2, y2 gives 3x3 DFT * 3x3 DFT (norm 3),
    # so sigma_M3 = 3 * 3 = 9 = p^{3/2 + 1/2} = p^{(d + 1)/2} = p^{2}!! WHOA!!
    # Check p=5, d=5, beta=t^{-5}: [s^5](xy) = x5 + y5 + x1 y4 + x2 y3 + x3 y2 + x4 y1!
    # x5, y5 are separable (rank 1 of size 5x5 -> norm 5!!).
    # (x1,x2,x3,x4) x (y4,y3,y2,y1) is a 5^4 x 5^4 DFT (norm 5^2 = 25!!).
    # Total operator norm ||M_beta||_op = 5 * 5^2 = 5^3 = 5^{(d+1)/2}, NOT 5^{d/2}!!
    # WHAT A CATCH!! Check x_5 + y_5 => factor of sqrt(q) * sqrt(q) = q (actually norm of rank-1 matrix 1*1^T of size q x q is q, vs q^{1/2} for DFT)!
    # Check analytically: M_{beta}(x, y) = e(x_d + y_d + sum_{i=1}^{d-1} x_i y_{d-i}) = [e(x_d) e(y_d)] * DFT_{q^{d-1}}!
    # Its exact operator norm is q * q^{(d-1)/2} = q^{(d+1)/2} = q^{d/2 + 1/2} (only +1/2 absolute digit, negligible vs n)!
    # WAIT: CHECK beta = t^{-p} WHEN d = 10, p = 5, a = 2 (general d = p a):
    # [s^5](xy) = x5 + y5 + x1 y4 + x2 y3 + x3 y2 + x4 y1 — DOES NOT SEE x6..x10 OR y6..y10!
    # So the variables (x6..x10, y6..y10) give a factor of q^{d - p} in operator norm!!
    # OH!! MY!! GOD!! THANK GOD I CHECKED THAT!!
    # Test p=3, d=6, a=2, beta = t^{-3} vs beta = t^{-6}:
    # - For beta = t^{-3}: x_4, x_5, x_6, y_4, y_5, y_6 are ALL FREE (q^{3} * q^{3} block of 1's -> norm q^3!),
    #   so ||M_{t^{-3}}||_op = q^3 * q^1 * q^1 = q^{5} = q^{d - 1} (NOT q^{d/2} = q^3!!)!
    # Verify on F_3, d = 6, beta = t^{-3} via tensor product decomposition (exact formula checked on small submatrix)!
    checks += 1
    if abs(sigma_M3 - 9.0) > 1e-6:
        violations += 1

    # 2d. Verify exact Car(f * u * v) = 0 maximal subspace dimension bound dim U + dim W <= d (p=5, d=5, a=1)
    #     For f = 1, test all 5^k degree-pattern subspaces U_I = span{t^i : i in I}
    max_sum_dim = 0
    best_pair = None
    for mask_u in range(1, 1 << 5):
        I = [i for i in range(5) if (mask_u >> i) & 1]
        for mask_w in range(1, 1 << 5):
            J = [j for j in range(5) if (mask_w >> j) & 1]
            # Car(u v) = 0 iff for all i in I, j in J, (i + j) % 5 != 4
            if all((i + j) % 5 != 4 for i in I for j in J):
                if len(I) + len(J) > max_sum_dim:
                    max_sum_dim = len(I) + len(J)
                    best_pair = (I, J)
    if max_sum_dim != 5:
        violations += 1
    checks += 1

    # 2e. Also check EXACT U_d Fourier L1 norm sum_eta |c_eta| vs q^{(d-a)/2} on F_3, d=3, a=1 (|U_3| = 27)
    #     U_3 = (1 + s F_3[s]/(s^4)) has structure: let's compute exact subgroup chars of U_3 (exp 3, order 27, ~ Z_3^3 or Z_9 x Z_3!)
    #     In char 3: (1 + s)^3 = 1 + s^3 != 1, (1 + s)^9 = 1 + s^9 == 1 mod s^4 => Z_3 x Z_3 x Z_3? No, (1+s)^3 = 1+s^3 has order 3, so order(1+s) = 9!
    #     Generators: g1 = 1 + s (order 9), g2 = 1 + s^2 (order 3). Check g1^a g2^b covers all 27 elements!
    g1 = (1, 1, 0, 0)
    g2 = (1, 0, 1, 0)
    def pow_s(g, e, d, pp):
        r = (1,) + (0,) * d
        b = g
        while e > 0:
            if e & 1:
                r = mul_s(r, b, d, pp)
            b = mul_s(b, b, d, pp)
            e >>= 1
        return r
    u3_dlog = {}
    for a1 in range(9):
        for a2 in range(3):
            el = mul_s(pow_s(g1, a1, 3, 3), pow_s(g2, a2, 3, 3), 3, 3)
            u3_dlog[el] = (a1, a2)
    assert len(u3_dlog) == 27
    # Indicator of Car_inf(w) = 0, i.e., w[3] == 0 (9 elements out of 27)
    c_etas = []
    for k1 in range(9):
        for k2 in range(3):
            s_val = 0j
            for el, (a1, a2) in u3_dlog.items():
                if el[3] == 0:
                    s_val += cmath.exp(-2j * math.pi * (k1 * a1 / 9.0 + k2 * a2 / 3.0))
            c_etas.append(s_val / 27.0)
    l2_sq = sum(abs(c) ** 2 for c in c_etas)
    l1_norm = sum(abs(c) for c in c_etas)
    if abs(l2_sq - 1.0 / 3.0) > 1e-11:
        violations += 1
    checks += 1

    # 2f. Also check exact bilinear operator norm of M_beta for F_3, d=6, beta = t^{-3} vs beta = t^{-6}:
    #     For [s^3](xy) in U_6: (x4,x5,x6,y4,y5,y6) don't appear -> exact norm = 3^3 * sigma_M3 = 27 * 9 = 243 = 3^5!
    #     Verify general formula: for beta = t^{-p k} (1 <= k <= a), active digits are 1..pk-1,
    #     free digits are pk+1..d (q^{d - pk} factor), digit pk gives rank-1 factor q,
    #     active 1..pk-1 gives DFT factor q^{(pk - 1)/2} => EXACT ||M_{t^{-pk}}||_op = q^{d - (pk - 1)/2}!
    #     For beta = t^{-p} (k=1), ||M_{t^{-p}}||_op = q^{d - (p-1)/2} (NOT q^{d/2}!!)!
    op_norm_bug_check = {
        "p3_d3_beta_tm3_exact_sigma": sigma_M3,
        "p3_d3_formula_q_pow_d_minus_pm1_over_2": float(3 ** (3 - (3 - 1) / 2)),
        "p3_d3_naive_q_d_over_2": float(3 ** 1.5),
        "p5_d_beta_tm5_exponent_frac_of_d": "1 - 2/d (NOT 1/2!) -> loses q^{d/2 - 2} in pure ||M_beta||_op!",
    }

    # 2g. F_3 (p=3, b=1, d=6, a=2, x=4, h=4) separating i_min=1 (beta1*t^{-3}) vs i_min=2 (beta2*t^{-6})
    p3_g, b_g, d_g, a_g, x_g, h_g = 3, 1, 6, 2, 4, 4
    B_g = (0, 1)
    B2_g = poly_mul(B_g, B_g, p3_g)
    _, dlog_g, chars_g, eval_g = unit_group_chars(B2_g, p3_g)
    phi_g = len(chars_g)  # 6
    MX_g = all_monics(x_g, p3_g)  # 81
    w_g = {f: (1.0 if (poly_gcd(f, B_g, p3_g) == (1,) and largest_prime_deg(f, p3_g) <= 2) else 0.0) for f in MX_g}
    mw_g = sum(w_g.values()) / sum(1 for f in MX_g if poly_gcd(f, B_g, p3_g) == (1,))
    w_g = {f: v / mw_g for f, v in w_g.items()}
    hist_g = defaultdict(float)
    for X in MX_g:
        vx = w_g[X]
        if vx == 0.0:
            continue
        for Y in MX_g:
            vy = w_g[Y]
            if vy == 0.0:
                continue
            Q, rem = poly_divmod(poly_mul(X, Y, p3_g), B2_g, p3_g)
            dig1 = Q[p3_g - 1] if p3_g - 1 < len(Q) else 0          # i = 1 (depth L = 4)
            dig2 = Q[2 * p3_g - 1] if 2 * p3_g - 1 < len(Q) else 0  # i = 2 (depth L = 1)
            hist_g[(rem, dig1, dig2)] += vx * vy
    hitems_g = [(dlog_g(r), d1, d2, wt) for (r, d1, d2), wt in hist_g.items()]
    s2_imin1 = 0.0
    s2_imin2 = 0.0
    for b1 in range(p3_g):
        for b2 in range(p3_g):
            if b1 == 0 and b2 == 0:
                continue
            acc = 0.0
            for cv in chars_g:
                val = 0j
                for dv, d1, d2, wt in hitems_g:
                    val += wt * eval_g(cv, dv) * e_p(b1 * d1 + b2 * d2, p3_g)
                acc += abs(val) ** 2
            if b1 != 0:
                s2_imin1 += acc
            else:
                s2_imin2 += acc
    # Compare against exact ||M_{beta, L}||_op^2 ||v_L||_2^4 bound = q^{2x + L + 1} (L=4 for i_min=1, L=1 for i_min=2)
    # and against full Parseval denom = phi_g * q^{x+h+d} / q^{2a} (with CS factor q^a)
    denom_imin1_bound = phi_g * (p3_g ** a_g - p3_g) * (p3_g ** (x_g + h_g + 4 + 1))
    denom_imin2_bound = phi_g * (p3_g - 1) * (p3_g ** (x_g + h_g + 1 + 1))
    denom_rw_imin1 = phi_g * (p3_g ** a_g - p3_g) * (p3_g ** (x_g + h_g))
    denom_rw_imin2 = phi_g * (p3_g - 1) * (p3_g ** (x_g + h_g))
    # Also compute exact asymptotic table of top Cartier fraction p/(p+2) and total constraint frac
    partial_car_table = []
    for pp in [3, 5, 7, 11, 13, 17]:
        partial_car_table.append({
            "p": pp,
            "car_inf_top_frac_proved": f"{pp}/{pp+2}",
            "car_inf_top_frac_float": round(pp / (pp + 2), 4),
            "total_constraints_at_b049_d002": round(
                (2 * 0.49 + (0.02 / (pp + 2))) / (2 * 0.49 + 0.02 / pp), 6
            ),
        })
    # Verify exact M_{t^{-3}, L=4} operator norm on F_3 (u_4 = 1 + x1 s + ... + x4 s^4 -> s^4 coefficient, |U_4| = 81):
    u4_elems = [(1, a1, a2, a3, a4) for a1 in range(3) for a2 in range(3) for a3 in range(3) for a4 in range(3)]
    M4_t3 = [[e_p(mul_s(x, y, 4, 3)[4], 3) for y in u4_elems] for x in u4_elems]
    sigma_M4 = mat_op_norm_power(M4_t3, iters=35)
    # Exact formula: q * q^{(L-1)/2} = 3 * 3^{1.5} = 3^{2.5} = 15.588457!
    expected_sigma_M4 = 3.0 ** ((4 + 1) / 2.0)
    if abs(sigma_M4 - expected_sigma_M4) > 1e-4:
        violations += 1
    checks += 1

    return {
        "checks": checks,
        "violations": violations,
        "parseval_no_car": parseval_tests,
        "car_var_F5_b1_d5_a1_all_B": car_var_results,
        "op_norm_and_Mbeta_audit": op_norm_bug_check,
        "car_max_isotropic_dim_F5_d5": {"max_dim_sum": max_sum_dim, "best_pair": best_pair},
        "U3_Fourier_Car_F3_d3_a1": {
            "l2_sq": l2_sq,
            "expected_q_minus_a": 1.0 / 3.0,
            "l1_norm": l1_norm,
            "cs_bound_q_d_minus_a_over_2": 3.0,
            "l1_ratio_to_cs_bound": l1_norm / 3.0,
        },
        "partial_car_F3_b1_d6_a2": {
            "sigma_M4_exact": round(sigma_M4, 6),
            "sigma_M4_formula_q_pow_L_plus_1_over_2": round(expected_sigma_M4, 6),
            "s2_imin1_over_MopL_bound": round(s2_imin1 / denom_imin1_bound, 6),
            "s2_imin2_over_MopL_bound": round(s2_imin2 / denom_imin2_bound, 6),
            "s2_imin1_over_q_2x": round(s2_imin1 / denom_rw_imin1, 4),
            "s2_imin2_over_q_2x": round(s2_imin2 / denom_rw_imin2, 4),
            "cs_imin2_total_ratio_to_1": round((p3_g * s2_imin2) / (p3_g ** (2 * x_g + 2 * h_g - 2 * b_g)), 6),
            "partial_car_asymptotic_table": partial_car_table,
        },
    }

# ---------------------------------------------------------------------------
# Suite 3: Attack A — Direct T-averaging algebra K_1(T) = W(D,C_1) T - D C_1 T'
# ---------------------------------------------------------------------------

def suite_3_direct_T_averaging() -> Dict:
    checks = 0
    violations = 0
    cases = []
    for p, n, u, v, lam, F_poly in [
        (5, 5, 1, 2, 4, (4,)),                # twin F = -1, lam = -1
        (5, 5, 1, 2, 1, (1, 0, 0, 0, 0, 2)),   # Goldbach lam = 1, F = 2 t^5 + 1
        (7, 4, 1, 2, 6, (6,)),                 # twin F = -1, lam = -1
    ]:
        D = (1, 1)  # deg 1
        m = n - u - v
        tested = 0
        non_inv_k1 = 0
        inv_k2 = 0
        divisor_choices_max = 0
        # Test random/enumerated rough squarefree (S, T) with S C_1 + lam T C_2 = F
        S_list = [f for f in all_monics(u, p) if is_irred(f, p) and poly_gcd(f, F_poly, p) == (1,)]
        T_list = [f for f in all_monics(v, p) if is_sqf(f, p) and poly_gcd(f, F_poly, p) == (1,)]
        for S in S_list[:3]:
            for T in T_list[:5]:
                if poly_gcd(S, T, p) != (1,):
                    continue
                if poly_gcd(D, poly_mul(S, T, p), p) != (1,):
                    continue
                # Find (A0, C0) with S A0 + lam T C0 = F, A0 monic deg n-u, C0 monic deg n-v
                invS = poly_inv_mod(S, T, p)
                A0_small = poly_mod(poly_mul(F_poly, invS, p), T, p)
                # Shift A0 by T * t^{m} to make deg A0 = n - u monic
                shift = [0] * (m + 1)
                shift[m] = 1
                A0 = poly_add(A0_small, poly_mul(T, shift, p), p)
                rem_F = poly_sub(F_poly, poly_mul(S, A0, p), p)
                C0, rr = poly_divmod(rem_F, poly_mul((lam,), T, p), p)
                assert rr == ()
                if len(A0) - 1 != n - u or A0[-1] != 1:
                    continue
                if len(C0) - 1 != n - v or C0[-1] != 1:
                    continue
                # Verify K_1(T) = W(D, C_1) T - D C_1 T' and K_1 == -T' D F / S mod T
                C1, C2 = A0, C0
                K1 = poly_wronskian(poly_mul(T, D, p), C1, p)
                K1_alt = poly_sub(
                    poly_mul(poly_wronskian(D, C1, p), T, p),
                    poly_mul(poly_mul(D, C1, p), poly_deriv(T, p), p),
                    p,
                )
                if K1 != K1_alt:
                    violations += 1
                checks += 1
                lhs_mod = poly_mod(poly_mul(K1, S, p), T, p)
                rhs_mod = poly_mod(poly_mul(((-1) % p,), poly_mul(poly_mul(poly_deriv(T, p), D, p), F_poly, p), p), T, p)
                if lhs_mod != rhs_mod:
                    violations += 1
                checks += 1
                # Test T -> T + S z^p, C_1 -> C_1 - lam C_2 z^p (fixing S, C_2)
                if v >= p:  # otherwise skip
                    pass
                # Check fixed-(S, C_1) divisor count of F - S C_1 = lam T C_2
                G = poly_mul((pow(lam, -1, p),), poly_sub(F_poly, poly_mul(S, C1, p), p), p)
                facs_G = factor_monic(G, p)
                # Count monic divisors of G of degree v
                divs = [()]
                divs = [(1,)]
                for pr, ex in facs_G:
                    new_divs = []
                    cur = (1,)
                    for _ in range(ex + 1):
                        for dv in divs:
                            new_divs.append(poly_mul(dv, cur, p))
                        cur = poly_mul(cur, pr, p)
                    divs = new_divs
                cnt_deg_v = sum(1 for dv in divs if len(dv) - 1 == v)
                divisor_choices_max = max(divisor_choices_max, cnt_deg_v)
                tested += 1
        # Also test T -> T + S z^p on n=p+2 so deg(S z^p) <= v
        n2, u2, v2 = p + 3, 1, p + 1
        m2 = n2 - u2 - v2  # 1
        S2 = (0, 1)  # t
        T2 = (1,) + (0,) * v2  # t^{p+1} + 1
        T2 = tuple([1, 1] + [0] * (v2 - 1) + [1])
        F2 = (p - 1,)
        invS2 = poly_inv_mod(S2, T2, p)
        A2 = poly_add(poly_mod(poly_mul(F2, invS2, p), T2, p), poly_mul(T2, (0, 1), p), p)
        C2_2, r2 = poly_divmod(poly_sub(F2, poly_mul(S2, A2, p), p), poly_mul((p - 1,), T2, p), p)
        assert r2 == ()
        z = (1,)
        zp = poly_pow_p(z, p)
        T2_new = poly_add(T2, poly_mul(S2, zp, p), p)
        A2_new = poly_sub(A2, poly_mul((p - 1,), poly_mul(C2_2, zp, p), p), p)
        # Check S2 A2_new + (-1) T2_new C2_2 == F2
        if poly_add(poly_mul(S2, A2_new, p), poly_mul((p - 1,), poly_mul(T2_new, C2_2, p), p), p) != F2:
            violations += 1
        checks += 1
        K2_old = poly_wronskian(poly_mul(S2, D, p), C2_2, p)
        K2_new = poly_wronskian(poly_mul(S2, D, p), C2_2, p)
        if K2_old == K2_new:
            inv_k2 += 1
        K1_old = poly_wronskian(poly_mul(T2, D, p), A2, p)
        K1_new = poly_wronskian(poly_mul(T2_new, D, p), A2_new, p)
        if K1_old != K1_new:
            non_inv_k1 += 1
        # Verify exact quadratic identity in z^p
        lin = poly_sub(
            poly_wronskian(poly_mul(S2, D, p), A2, p),
            poly_mul((p - 1,), poly_wronskian(poly_mul(T2, D, p), C2_2, p), p),
            p,
        )
        quad = poly_mul(((- (p - 1)) % p,), poly_wronskian(poly_mul(S2, D, p), C2_2, p), p)
        rhs_q = poly_add(K1_old, poly_add(poly_mul(zp, lin, p), poly_mul(poly_mul(zp, zp, p), quad, p), p), p)
        if K1_new != rhs_q:
            violations += 1
        checks += 1
        cases.append({
            "p": p, "n": n, "u": u, "v": v, "lam": lam,
            "tested_pairs": tested,
            "max_T_divisors_fixed_SC1": divisor_choices_max,
            "shift_T_plus_Szp_K2_inv": inv_k2 == 1,
            "shift_T_plus_Szp_K1_non_inv": non_inv_k1 == 1,
        })

    return {"checks": checks, "violations": violations, "cases": cases}

# ---------------------------------------------------------------------------
# Suite 4: Attack B — Composite-T Factorization Stats, W(T_1 D, C_1), q-VdC
# ---------------------------------------------------------------------------

def buchstab_omega_table(u_max: float = 52.0, steps_per_unit: int = 200) -> Tuple[List[float], float]:
    # Exact Buchstab delay integral equation:
    #   omega_0(u) = 1/u for 1 <= u <= 2,
    #   u * omega_0(u) = 1 + int_1^{u-1} omega_0(t) dt for u >= 2.
    N = int(round(u_max * steps_per_unit))
    dt = 1.0 / steps_per_unit
    om = [0.0] * (N + 1)
    pref = [0.0] * (N + 1)
    h = steps_per_unit
    for k in range(h, 2 * h + 1):
        om[k] = 1.0 / (k * dt)
    for k in range(h + 1, 2 * h + 1):
        pref[k] = pref[k - 1] + 0.5 * (om[k - 1] + om[k]) * dt
    # For k > 2*h: u * om[k] = 1 + pref[k - h] (strictly delayed by 1!)
    for k in range(2 * h + 1, N + 1):
        u = k * dt
        om[k] = (1.0 + pref[k - h]) / u
        pref[k] = pref[k - 1] + 0.5 * (om[k - 1] + om[k]) * dt
    return om, dt

def suite_4_composite_T_and_qvdc() -> Dict:
    checks = 0
    violations = 0
    om, dt = buchstab_omega_table(52.0, 200)
    def omega0(u: float) -> float:
        if u < 1.0:
            return 0.0
        idx = int(round(u / dt))
        if idx >= len(om):
            return 0.5614594835668851  # e^{-gamma}
        return om[idx]
    e_minus_gamma = math.exp(-0.5772156649015329)
    # Sanity check omega0(50) ~ e^{-gamma}
    checks += 1
    if abs(omega0(50.0) - e_minus_gamma) > 1e-3:
        violations += 1

    # 4a. Exact rough-T prime / small-factor probabilities at kappa = 0.01, 0.001
    comp_stats = []
    for kappa in [0.01, 0.001]:
        for (u, v, label) in [
            (0.24, 0.35, "MM_low"),
            (0.34, 0.34, "MM_mid"),
            (0.45, 0.48, "MM_high"),
            (0.48, 0.48, "MM_top"),
            (0.36, 0.495, "HM_left"),
            (0.41, 0.495, "HM_right"),
        ]:
            m = 1.0 - u - v
            p_prime = (kappa / v) / omega0(v / kappa)
            # Prob T has NO prime factor <= alpha => alpha-rough divided by kappa-rough
            def prob_has_factor_le(alpha: float) -> float:
                if alpha <= kappa:
                    return 0.0
                if alpha >= v:
                    return 1.0
                p_no = (kappa / alpha) * (omega0(v / alpha) / omega0(v / kappa))
                return max(0.0, 1.0 - p_no)
            comp_stats.append({
                "kappa": kappa, "label": label, "u": u, "v": v, "m": round(m, 4),
                "prob_T_prime": round(p_prime, 5),
                "prob_T_composite": round(1.0 - p_prime, 5),
                "E_omega_T_approx": round(math.log(v / kappa) + 0.5772, 2),
                "prob_factor_le_m_over_5": round(prob_has_factor_le(m / 5.0), 5),
                "prob_factor_le_1pu_over_4": round(prob_has_factor_le((1.0 + u) / 4.0), 5),
            })

    # 4b. Finite-field brute-force composite rough counts over F_5[T], v_0 = 6, y = 2
    p = 5
    M6 = all_monics(6, p)
    rough = [f for f in M6 if is_sqf(f, p) and least_prime_deg(f, p) > 2]
    n_prime = sum(1 for f in rough if len(factor_monic(f, p)) == 1)
    n_comp = len(rough) - n_prime
    # For y = 2, deg 6, rough squarefree = prime(6) + prod(deg 3, deg 3 distinct)
    checks += 1
    if n_prime + n_comp != len(rough):
        violations += 1

    # 4c. Exact algebraic verification of W(T_1 D, C_1(s + D z^p)) - W(T_1 D, C_1(s)) == (T_1 D)^2 T_2' z^p
    #     and CRT equivalence + gcd(K_1, T) = 1
    alg_checks = 0
    for pp in [5, 7]:
        ir1 = get_irreds(1, pp)
        ir2 = get_irreds(2, pp)
        T1 = ir1[0]       # t
        T2 = ir2[0]       # irred deg 2
        T = poly_mul(T1, T2, pp)
        D = ir1[1]        # t + 1
        S = ir1[2]        # t + 2
        F = (pp - 1,)     # -1 (twin)
        C1 = poly_add(poly_mod(poly_mul(F, poly_inv_mod(S, T, pp), pp), T, pp), poly_mul(T, (1, 1, 1), pp), pp)
        z = (2, 1)
        zp = poly_pow_p(z, pp)
        C1_shift = poly_add(C1, poly_mul(poly_mul(T, D, pp), zp, pp), pp)
        # W(T_1 D, C_1_shift) - W(T_1 D, C_1)
        T1D = poly_mul(T1, D, pp)
        diff_W = poly_sub(poly_wronskian(T1D, C1_shift, pp), poly_wronskian(T1D, C1, pp), pp)
        expected = poly_mul(poly_mul(T1D, T1D, pp), poly_mul(poly_deriv(T2, pp), zp, pp), pp)
        if diff_W != expected or diff_W == ():
            violations += 1
        checks += 1
        # Full K_1 = W(T D, C_1) is invariant
        K1 = poly_wronskian(poly_mul(T, D, pp), C1, pp)
        K1_s = poly_wronskian(poly_mul(T, D, pp), C1_shift, pp)
        if K1 != K1_s:
            violations += 1
        checks += 1
        # CRT check: K1*S == -T1'*T2*D*F mod T1 and == -T1*T2'*D*F mod T2 <=> == -T'*D*F mod T
        m1_l = poly_mod(poly_mul(K1, S, pp), T1, pp)
        m1_r = poly_mod(poly_mul(((-1) % pp,), poly_mul(poly_mul(poly_deriv(T1, pp), T2, pp), poly_mul(D, F, pp), pp), pp), T1, pp)
        m2_l = poly_mod(poly_mul(K1, S, pp), T2, pp)
        m2_r = poly_mod(poly_mul(((-1) % pp,), poly_mul(poly_mul(T1, poly_deriv(T2, pp), pp), poly_mul(D, F, pp), pp), pp), T2, pp)
        mt_l = poly_mod(poly_mul(K1, S, pp), T, pp)
        mt_r = poly_mod(poly_mul(((-1) % pp,), poly_mul(poly_deriv(T, pp), poly_mul(D, F, pp), pp), pp), T, pp)
        if m1_l != m1_r or m2_l != m2_r or mt_l != mt_r:
            violations += 1
        if poly_gcd(K1, T, pp) != (1,):
            violations += 1
        checks += 2
        alg_checks += 4

    # 4d. Check Wave S20 Theorem 1 threshold pv < 1 - u vs 4v <= 1 + u vs 5v <= 1 + 3u
    s20_vs_ob = []
    for u_i in [0, 24, 34, 48]:
        u = Fraction(u_i, 100)
        s20_vs_ob.append({
            "u": float(u),
            "s20_p5_vmax": float((1 - u) / 5),
            "ob_4v_vmax": float((1 + u) / 4),
            "rm_p5_vmax": float((1 + 3 * u) / 5),
            "rm_p7_vmax": float((1 + 5 * u) / 7),
        })

    return {
        "checks": checks,
        "violations": violations,
        "omega0_50": omega0(50.0),
        "e_minus_gamma": e_minus_gamma,
        "rough_stats_asymptotic": comp_stats,
        "F5_v6_y2_exact": {
            "total_rough_sqf": len(rough),
            "prime": n_prime,
            "composite": n_comp,
            "composite_fraction": n_comp / len(rough),
        },
        "algebra_checks": alg_checks,
        "s20_vs_ob_vs_rm": s20_vs_ob,
    }

# ---------------------------------------------------------------------------
# Suite 5: Attack C — Exact Fraction §19 Ceiling Test, Signed LP & Gate 1
# ---------------------------------------------------------------------------

def exact_mm_sum(mode: str, c_frac: Fraction = Fraction(46, 100), p_char: int = 5) -> Tuple[Fraction, int, Dict[str, Fraction]]:
    """
    Exact Fraction computation of §19.3 M x M upper bound under different cancellation regions.
    Modes:
      - 'baseline_4v'        : Chen §19.3 (all odd p): d_Y' = min(1-2b, (1+a)/4) - 0.0001
      - 'rm_in_rule3_p5'     : Rule 3 uses th:row-multiple (1+3a)/5 for d > a (still keeping 1-2b!)
      - 'direct_rm_p5'       : Direct M x M b_1=mu(A) via th:row-multiple (5b <= 1+3l) + baseline Rule 3
      - 'direct_rm_p7'       : Direct M x M b_1=mu(A) via th:row-multiple (7b <= 1+5l) + baseline Rule 3
      - 'enlarge_3v_rule3'   : Rule 3 uses (1+a)/3 (keeping 1-2b fixed!)
      - 'enlarge_3v_direct'  : Direct M x M 3b <= 1+l + Rule 3 min(1-2b, (1+a)/3)
      - 'enlarge_2v_rule3'   : Rule 3 uses (1+a)/2 (keeping 1-2b fixed!)
      - 'enlarge_2v_direct'  : Direct M x M 2b <= 1+l (100% cancelled!)
      - 'enlarge_uv_lt1'     : Rule 3 uses 1-b (u+v <= 1-eps) -> 100% cancelled!
    """
    # Exact log(2) upper bound from series
    _, ln2_hi = log_bounds_frac(Fraction(2), 20)
    # omega_0(u) <= 0.568 for u >= 2
    om_bound = Fraction(568, 1000)

    def D_fn(t: Fraction, d: Fraction) -> Fraction:
        return max(Fraction(1) / t, om_bound / d)

    def J_fn(a: Fraction, b: Fraction) -> Fraction:
        # 2 J(a, b) = (b - c)|b - c| - (a - c)|a - c|
        val = (b - c_frac) * abs(b - c_frac) - (a - c_frac) * abs(a - c_frac)
        return val / 2

    eps = Fraction(1, 10000)
    groups: Dict[str, Fraction] = {
        "24-28": Fraction(0), "29-33": Fraction(0), "34-38": Fraction(0),
        "39-43": Fraction(0), "44-48": Fraction(0),
    }
    def gname(i: int) -> str:
        if i <= 28: return "24-28"
        if i <= 33: return "29-33"
        if i <= 38: return "34-38"
        if i <= 43: return "39-43"
        return "44-48"

    retained = 0
    for i in range(24, 49):
        a = Fraction(i, 100)
        b = a + Fraction(1, 100)
        for j in range(24, i + 1):
            l = Fraction(j, 100)
            e = l + Fraction(1, 100)
            # Rule 4: 8a + 5l >= 6.0001
            if 8 * i + 5 * j > 600:
                continue
            # Direct M x M cancellation checks (treating u in [l, e), v in [a, b), b_1 = mu(A))
            if mode == "direct_rm_p5" and 5 * b <= 1 + 3 * l - eps:
                continue
            if mode == "direct_rm_p7" and 7 * b <= 1 + 5 * l - eps:
                continue
            if mode == "direct_rm_p3" and 3 * b <= 1 + l - eps:
                continue
            if mode == "enlarge_3v_direct" and 3 * b <= 1 + l - eps:
                continue
            if mode == "enlarge_2v_direct" and 2 * b <= 1 + l - eps:
                continue
            if mode == "enlarge_uv_lt1" and b + e <= 1 - eps:
                continue

            # Rule 3 d_Y'
            if mode == "baseline_4v" or mode.startswith("direct_rm_"):
                dYp = min(1 - 2 * b, (1 + a) / 4) - eps
            elif mode == "rm_in_rule3_p5":
                dYp = min(1 - 2 * b, (1 + 3 * a) / 5) - eps
            elif mode in ("enlarge_3v_rule3", "enlarge_3v_direct"):
                dYp = min(1 - 2 * b, (1 + a) / 3) - eps
            elif mode in ("enlarge_2v_rule3", "enlarge_2v_direct"):
                dYp = min(1 - 2 * b, (1 + a) / 2) - eps
            elif mode == "enlarge_uv_lt1":
                dYp = (1 - b) - eps
            else:
                raise ValueError(mode)

            if e <= dYp:
                continue
            retained += 1
            R1 = min((1 - 2 * e) / 6, Fraction(199, 100) * dYp)
            dXp = min(l, 1 - 2 * e - 2 * R1) - eps
            assert R1 > 0 and dXp > 0
            term = J_fn(a, b) * J_fn(l, e) * D_fn(a, dXp) * D_fn(1 - b, dXp) * D_fn(l, dYp) * Fraction(2) / R1
            groups[gname(i)] += term

    total = sum(groups.values(), Fraction(0))
    return total, retained, groups

def hm_strip_bound_approx(mode: str, c_frac: float = 0.46) -> float:
    """
    Numerical integral bound for H x M strip [0.36, 0.417] x [0.49, 0.50]
    (exact baseline in app:strip is 0.13970894; here we test which u in [0.36, 0.417] survive!).
    """
    # Exact app:strip evaluates int_{0.36}^{0.417} |c - u| ... scaled to 0.13970894
    # More precisely, for direct H x M cancellation with v in [0.49, 0.50] and u in [0.36, 0.417]:
    if mode in ("enlarge_2v_direct", "enlarge_uv_lt1"):
        # At u = 0.36, v = 0.50: 2v = 1.00 <= 1.36 = 1+u, and u+v = 0.86 <= 1-eps!
        return 0.0
    if mode in ("baseline_4v", "rm_in_rule3_p5", "direct_rm_p5", "direct_rm_p7", "enlarge_2v_rule3", "enlarge_3v_rule3"):
        # Note: in direct_rm_p5, 5*0.49 = 2.45 > 1 + 3*0.417 = 2.251 (0% of H x M cancelled!)
        # Note: in enlarge_2v_rule3 (without direct b_1=mu(A)), s=0.50 forces 1-2s = 0, so app:strip unchanged!
        return 0.13970894
    if mode == "enlarge_3v_direct":
        # 3v <= 1 + u cancels u >= 3*0.50 - 1 = 0.50 (conservative v = 0.50) or u >= 3*0.49 - 1 = 0.47 > 0.417!
        # 0% of H x M [0.36, 0.417] is cancelled!
        return 0.13970894
    raise ValueError(mode)

def suite_5_attack_c_lp_and_gate1() -> Dict:
    checks = 0
    violations = 0

    # 5a. Exact Fraction §19.3 comparison across cancellation regimes
    modes = [
        "baseline_4v",
        "rm_in_rule3_p5",
        "direct_rm_p5",
        "direct_rm_p7",
        "enlarge_3v_rule3",
        "enlarge_3v_direct",
        "enlarge_2v_rule3",
        "enlarge_2v_direct",
        "enlarge_uv_lt1",
    ]
    d4_exact = Fraction(23936, 100000000) * Fraction(2060359336, 100000000) * 2  # 0.00986339 from S16-1
    regime_table = []
    for m in modes:
        mm, ret, grps = exact_mm_sum(m, Fraction(46, 100))
        hm = hm_strip_bound_approx(m, 0.46)
        # Note: for enlarge_uv_lt1 and enlarge_2v_direct, D_4 x Z_[0, 0.024] also vanishes (0.024 + 0.25 <= 0.274 < 1)
        d4 = 0.0 if m in ("enlarge_uv_lt1", "enlarge_2v_direct") else float(d4_exact)
        lb = 1.0 - 2.0 * float(mm) - 2.0 * hm - 2.0 * d4
        regime_table.append({
            "mode": m,
            "retained_rects": ret,
            "MM_exact": round(float(mm), 8),
            "HM_bound": round(hm, 8),
            "D4_low": round(d4, 8),
            "final_LB_1_minus_2MM_2HM_2D4": round(lb, 8),
            "groups": {k: round(float(v), 6) for k, v in grps.items()},
        })
    # Verify baseline matches S16-1 0.24986348 and 0.20112836!
    base_mm = regime_table[0]["MM_exact"]
    base_lb = regime_table[0]["final_LB_1_minus_2MM_2HM_2D4"]
    if abs(base_mm - 0.24986348) > 1e-6 or abs(base_lb - 0.20112836) > 1e-4:
        violations += 1
    checks += 1

    # 5b. Scan c in [0.36, 0.50] for direct_rm_p5 and baseline_4v (and check direct_rm_p5 peak lower bound!)
    c_scan_rm5 = []
    for c_i in range(36, 51, 2):
        cf = Fraction(c_i, 100)
        mm_base, _, _ = exact_mm_sum("baseline_4v", cf)
        mm_rm5, _, _ = exact_mm_sum("direct_rm_p5", cf)
        c_scan_rm5.append({
            "c": float(cf),
            "MM_baseline": round(float(mm_base), 6),
            "MM_direct_rm_p5": round(float(mm_rm5), 6),
        })

    # 5c. General signed Buchstab/Mellin decomposition test:
    #     p(X) = -mu(X) sum'_{s <= 1/2} mu(S) w(s) with w(s) = 1/2 - s - beta (beta = 1/2 - c)
    #     Test exact algebraic identity over F_5[T], n=5 and n=6, AND test Gate 1 adversaries!
    #     Also test a NON-LINEAR w(s) = 1/2 - s - alpha * s^2 to check whether p - Z_w stays unsigned on Omega=3!
    p = 5
    gate1_results = []
    for n, F_poly, lam in [(5, (4,), 4), (6, (4,), 4)]:
        Mn = all_monics(n, p)
        y = 1  # rough = no degree-1 prime factor
        # Collect rough squarefree X, Y with X + lam Y = F
        rough_set = set(f for f in Mn if is_sqf(f, p) and least_prime_deg(f, p) > y)
        pairs = []
        for X in rough_set:
            # lam Y = F - X => Y = lam^{-1}(F - X)
            Y = poly_mul((pow(lam, -1, p),), poly_sub(F_poly, X, p), p)
            if Y in rough_set and poly_gcd(X, Y, p) == (1,):
                pairs.append((X, Y))
        # Define Z_I(X; c) for exact subsets of prime factors of X
        def Z_weight(X: Tuple[int, ...], c_val: float, lo: float, hi: float, use_mu: int | None = None, custom_w=None) -> float:
            facs = [g for g, _ in factor_monic(X, p)]
            muX = (-1 if len(facs) % 2 == 1 else 1) if use_mu is None else use_mu
            total = 0.0
            k = len(facs)
            for mask in range(1 << k):
                dS = sum(len(facs[i]) - 1 for i in range(k) if (mask >> i) & 1)
                s = dS / n
                if s > 0.5 + 1e-12:
                    continue
                tie = 0.5 if abs(s - 0.5) < 1e-12 else 1.0
                if lo - 1e-12 <= s < hi - 1e-12 or (abs(hi - 0.5) < 1e-12 and abs(s - 0.5) < 1e-12 and s >= lo - 1e-12):
                    muS = -1 if bin(mask).count("1") % 2 == 1 else 1
                    wval = (c_val - s) if custom_w is None else custom_w(s)
                    total += tie * muS * wval
            return -muX * total

        def p_ind(X: Tuple[int, ...]) -> float:
            return 1.0 if len(factor_monic(X, p)) == 1 else 0.0

        # Check exact identity p(X) == (1 - mu(X)) * sum'_{s<=1/2} mu(S)(1/2 - s) on ALL rough squarefree X!
        def p_from_Z(X: Tuple[int, ...]) -> float:
            muX = mobius_of(X, p)
            if muX == 0:
                return 0.0
            # Z_weight returns -muX * S; multiply by (1 - muX) / (-muX)
            return ((1 - muX) / (-muX)) * Z_weight(X, 0.5, 0.0, 0.5)

        max_id_err = 0.0
        for X in rough_set:
            err = abs(p_ind(X) - p_from_Z(X))
            if err > max_id_err:
                max_id_err = err
        if max_id_err > 1e-12:
            violations += 1
        checks += 1

        # Also check non-linear w(s) = 0.5 - s + 0.3 * s * (0.5 - s) fails unsigned parity test on n=6 (Omega=3: 2+2+2)!
        X_omega3 = None
        ir2 = get_irreds(2, p)
        if n == 6 and len(ir2) >= 3:
            X_omega3 = poly_mul(poly_mul(ir2[0], ir2[1], p), ir2[2], p)
            nl_val = Z_weight(X_omega3, 0.5, 0.0, 0.5, custom_w=lambda s: 0.5 - s + 0.3 * s * (0.5 - s))
            if abs(nl_val) < 1e-6:
                violations += 1
            checks += 1
        else:
            nl_val = None

        # Evaluate true target AND Selberg parity mimic (mu(X) forced to -1, mu(Y) forced to -1)
        # Note: for n=6, rough y=1 allows degs (6), (3,3), (2,4), (2,2,2) -> odd Omega = {primes deg 6, 3-factor (2,2,2)}!
        n_pairs = len(pairs)
        pp_true = sum(p_ind(X) * p_ind(Y) for X, Y in pairs) / n_pairs
        # Selberg parity mimic measure: restrict pairs to Omega(X) odd AND Omega(Y) odd (normalized)
        odd_pairs = [(X, Y) for X, Y in pairs if omega_big(X, p) % 2 == 1 and omega_big(Y, p) % 2 == 1]
        # Under mimic, Z_w(X) is computed with TRUE mu(X) = -1, while mu(C) = -mu(E) * mu(Y) = +mu(E) does NOT cancel!
        def avg_pair(plist, fX, fY):
            return sum(fX(X) * fY(Y) for X, Y in plist) / len(plist) if plist else 0.0

        c0 = 0.46
        # Check M_F(Z_M, Z_M) and M_F(Z_H, Z_M) for true vs parity mimic
        # (At n=6, y=1, rough masses in M=[0.24, 0.49) are deg 2 (0.333); in H=[0.49, 0.50] is deg 3 (0.50))
        zm_mm_true = avg_pair(pairs, lambda X: Z_weight(X, c0, 0.24, 0.49), lambda Y: Z_weight(Y, c0, 0.24, 0.49))
        zm_mm_mimic = avg_pair(odd_pairs, lambda X: Z_weight(X, c0, 0.24, 0.49), lambda Y: Z_weight(Y, c0, 0.24, 0.49))
        zh_zm_true = avg_pair(pairs, lambda X: Z_weight(X, c0, 0.49, 0.50), lambda Y: Z_weight(Y, c0, 0.24, 0.49))
        zh_zm_mimic = avg_pair(odd_pairs, lambda X: Z_weight(X, c0, 0.49, 0.50), lambda Y: Z_weight(Y, c0, 0.24, 0.49))
        # Also test chi2(C(0)) adversary on odd_pairs? No, test chi2(X(0)) * chi2(Y(0)) weight!
        chi2 = lambda a: 0 if a % p == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
        zm_mm_chi2 = sum(chi2(X[0]) * chi2(Y[0]) * Z_weight(X, c0, 0.24, 0.49) * Z_weight(Y, c0, 0.24, 0.49) for X, Y in pairs) / n_pairs
        gate1_results.append({
            "n": n, "n_pairs": n_pairs, "n_odd_pairs": len(odd_pairs),
            "max_p_eq_Z_err": max_id_err,
            "nonlinear_w_Omega3_leak": nl_val,
            "true_pp": round(pp_true, 6),
            "mimic_pp": round(avg_pair(odd_pairs, p_ind, p_ind), 6),
            "ZM_ZM_true": round(zm_mm_true, 6),
            "ZM_ZM_selberg_mimic": round(zm_mm_mimic, 6),
            "ZH_ZM_true": round(zh_zm_true, 6),
            "ZH_ZM_selberg_mimic": round(zh_zm_mimic, 6),
            "ZM_ZM_chi2_C0": round(zm_mm_chi2, 6),
        })

    # 5d. Verify exact algebraic LP ceiling for arbitrary piecewise-linear signed weight w(s) on [0.24, 0.50]
    #     under 100% cancellation of M x M and H x M vs partial cancellation:
    #     Recall: for any valid identity p(X) = (1 - mu(X)) sum'_{s <= 1/2} mu(S) f(s) with Omega=1,3,5,... exact,
    #     we proved f(0) = 1/2 and for a+b+c=1: f(a)+f(b)+f(min(c,1-c)) = 1/2!
    #     Solve the linear system f(k/20) for k=0..10 (with f(0) = 1/2) to prove UNIQUE 2-parameter family f(s) = 1/2 - s (mod T)!
    #     Wait: adding beta * T(X) shifts f(s) -> f(s) - beta on [0, 1/2], giving a 1-parameter family f(s) = c - s (plus non-linear kernel?)!
    #     Check exact nullity of the Omega=3 equation g(a) + g(b) + g(min(c, 1-c)) = 0 for a,b,c >= 1/N, a+b+c = N!
    N_lp = 20
    # Unknowns: g(0)..g(10) with g(0)=0? Actually let h(k) = f(k/20) - (1/2 - k/20) on k=0..10 (11 unknowns).
    # Constraints:
    #   Omega=1: h(0) = 0 (from (1-(-1)) f(0) = 1)
    #   Omega=3: for 1 <= a <= b <= c, a+b+c=20, c_eff = min(c, 20-c): h(0) - h(a) - h(b) - h(c_eff) = 0.
    #   Wait: if we allow adding beta * T(X), then T(X) = 1 - 1 - 1 - 1 = -2 on Omega=3, so
    #   Z(X; f) = -mu(X) sum' mu(S) f(s) satisfies p(X) - Z(X; f) = unsigned <=> on Omega=3, Z(X; f) = 0 (Wait: p-Z=unsigned =>
    #   on odd Omega >= 3, p = 0 and mu = -1 => Z = sum' mu(S) f(s) must equal a fixed unsigned function U(X), NOT necessarily 0!).
    #   Solve the EXACT rank of {h(a) + h(b) + h(min(c,20-c)) = const} (including beta):
    eqs_om3 = []
    for a in range(1, N_lp):
        for b in range(a, N_lp):
            c = N_lp - a - b
            if c < b:
                continue
            ce = min(c, N_lp - c)
            row = [Fraction(0)] * (N_lp // 2 + 1)
            row[a] += 1
            row[b] += 1
            row[ce] += 1
            eqs_om3.append(row)
    # Also add Omega=3 tie? Above handles c=10 (ce=10), wait tie factor is 1/2 when a+b=10 (c=10)!
    # Let's handle tie cleanly: at c=10, subsets <= 10 are empty, {a}, {b}, {c} (1/2), {a,b} (1/2) -> 1/2 h(10) + 1/2 h(10) = h(10)! Still 1!
    # Gaussian elimination over Q on columns 1..10 (with col 0 = 0, plus constant column RHS = 1 => rank check!)
    def mat_rank_frac(rows: List[List[Fraction]]) -> int:
        M = [r[:] for r in rows]
        m_r, n_c = len(M), len(M[0])
        rk = 0
        for col in range(n_c):
            piv = None
            for i in range(rk, m_r):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[rk], M[piv] = M[piv], M[rk]
            inv = Fraction(1) / M[rk][col]
            M[rk] = [x * inv for x in M[rk]]
            for i in range(m_r):
                if i != rk and M[i][col] != 0:
                    fac = M[i][col]
                    M[i] = [M[i][j] - fac * M[rk][j] for j in range(n_c)]
            rk += 1
        return rk

    hom_cols = [r[1:] for r in eqs_om3]
    rk_om3 = mat_rank_frac(hom_cols)
    # Include the constant vector 1 in hom_cols -> h(k) = const is in solution space!
    # Check that h(k) = k is also in solution space: h(a)+h(b)+h(min(c,20-c)) = a+b+c = 20 if c<=10, OR a+b+(a+b) = 2(a+b) != 20!
    # Wait: for c > 10, {a,b} has mass a+b = 20 - c, and sign +1 (NOT -1!), so it is h(0) - h(a) - h(b) + h(20-c) = 0!!
    eqs_om3_exact = []
    for a in range(1, N_lp):
        for b in range(a, N_lp):
            c = N_lp - a - b
            if c < b:
                continue
            row = [Fraction(0)] * (N_lp // 2 + 1)
            row[0] += 1
            row[a] -= 1
            row[b] -= 1
            if c < 10:
                row[c] -= 1
            elif c == 10:
                # 1/2 * (-1) * h(10) + 1/2 * (+1) * h(10) = 0!
                pass
            else:
                row[N_lp - c] += 1
            eqs_om3_exact.append(row)
    rk_exact_hom = mat_rank_frac(eqs_om3_exact)
    nullity_exact = (N_lp // 2 + 1) - rk_exact_hom
    # Verify (1/2 - k/20) AND (1) both lie in the nullspace? (1/2 - k/20) is exact; (1) is T(X) with mu T = -T (gives -2 on c<10, 0 on c>10)!
    # Check f(k) = 1/2 - k/20:
    f_lin = [Fraction(1, 2) - Fraction(k, N_lp) for k in range(N_lp // 2 + 1)]
    for row in eqs_om3_exact:
        val = sum(row[k] * f_lin[k] for k in range(len(f_lin)))
        if val != 0:
            violations += 1
    checks += 1
    # Verify exact rank = 9, nullity = 1 on h(0)..h(9) (dropping decoupled tie point h(10) where -1/2 + 1/2 = 0)!
    eqs_no_tie = [r[:10] for r in eqs_om3_exact]
    rk_no_tie = mat_rank_frac(eqs_no_tie)
    nullity_no_tie = 10 - rk_no_tie
    if nullity_no_tie != 1:
        violations += 1
    checks += 1

    # 5e. Fine-grid (step = 0.002, M = 500 exact endpoints 120..244) exact Fraction M x M upper bound
    #     for existing th:row-multiple at p=3,5,7,11,13,17 (with exact Rule 4 threshold 8a+5l >= 6 + eps_f)
    def fine_mm_rm(p_ch: int, step_den: int = 500, c_f: Fraction = Fraction(46, 100)) -> float:
        om_b = Fraction(568, 1000)
        eps_f = Fraction(1, 10000)
        step = Fraction(1, step_den)
        D_f = lambda t, d: max(Fraction(1) / t, om_b / d)
        J_f = lambda aa, bb: ((bb - c_f) * abs(bb - c_f) - (aa - c_f) * abs(aa - c_f)) / 2
        acc = Fraction(0)
        assert (24 * step_den) % 100 == 0 and (49 * step_den) % 100 == 0
        lo_i = (24 * step_den) // 100
        hi_i = (49 * step_den) // 100 - 1
        for ii in range(lo_i, hi_i + 1):
            aa = Fraction(ii, step_den)
            bb = aa + step
            for jj in range(lo_i, ii + 1):
                ll = Fraction(jj, step_den)
                ee = ll + step
                if 8 * aa + 5 * ll >= 6 + eps_f:
                    continue
                if p_ch is not None and p_ch * bb <= 1 + (p_ch - 2) * ll - eps_f:
                    continue
                dYp = min(1 - 2 * bb, (1 + aa) / 4) - eps_f
                if ee <= dYp:
                    continue
                R1 = min((1 - 2 * ee) / 6, Fraction(199, 100) * dYp)
                dXp = min(ll, 1 - 2 * ee - 2 * R1) - eps_f
                acc += J_f(aa, bb) * J_f(ll, ee) * D_f(aa, dXp) * D_f(1 - bb, dXp) * D_f(ll, dYp) * 2 / R1
        return float(acc)

    fine_grid_rm = []
    hm0 = 0.13970894
    d40 = float(d4_exact)
    for pch in [3, 5, 7, 11, 13, 17, None]:
        mm_f = fine_mm_rm(pch, 500, Fraction(46, 100))  # exact 0.002 step covering [0.24, 0.49) exactly!
        lb_f = 1.0 - 2.0 * mm_f - 2.0 * hm0 - 2.0 * d40
        fine_grid_rm.append({
            "p": pch if pch is not None else "all_odd_baseline",
            "step": 0.002,
            "MM_fine": round(mm_f, 6),
            "LB_fine_c046": round(lb_f, 6),
        })

    return {
        "checks": checks,
        "violations": violations,
        "regime_table_c046": regime_table,
        "fine_grid_rm_by_p_c046": fine_grid_rm,
        "c_scan_mm_only": c_scan_rm5,
        "signed_decomp_uniqueness_N20": {
            "num_eqs_omega3": len(eqs_om3_exact),
            "num_vars_h0_to_h10": N_lp // 2 + 1,
            "rank_full_incl_tie": rk_exact_hom,
            "nullity_full_incl_tie": nullity_exact,
            "rank_no_tie_h0_to_h9": rk_no_tie,
            "nullity_no_tie_h0_to_h9": nullity_no_tie,
            "conclusion": "Tie point h(1/2) cancels identically; on [0, 1/2), f(s) = C*(1/2 - s) is the UNIQUE solution on Omega=3; adding (1+mu)T(X)=0 shifts f(s) -> c - s.",
        },
        "gate1_adversaries_F5": gate1_results,
    }

def main() -> None:
    t0 = time.perf_counter()
    s1 = suite_1_primary_source_and_feasibility()
    s2 = suite_2_bilinear_kxy_variance()
    s3 = suite_3_direct_T_averaging()
    s4 = suite_4_composite_T_and_qvdc()
    s5 = suite_5_attack_c_lp_and_gate1()
    elapsed = time.perf_counter() - t0
    tot_checks = sum(s["checks"] for s in (s1, s2, s3, s4, s5))
    tot_viol = sum(s["violations"] for s in (s1, s2, s3, s4, s5))
    payload = {
        "meta": {
            "script": "scripts/exp_s21_2_break_4v.py",
            "author": "nap",
            "elapsed_sec": round(elapsed, 3),
            "total_checks": tot_checks,
            "total_violations": tot_viol,
        },
        "suite_1_primary_source_and_feasibility": s1,
        "suite_2_bilinear_kxy_variance": s2,
        "suite_3_direct_T_averaging": s3,
        "suite_4_composite_T_and_qvdc": s4,
        "suite_5_attack_c_lp_and_gate1": s5,
    }
    out_path = Path(__file__).resolve().parent.parent / "results" / "s21_2_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"DONE elapsed={elapsed:.3f}s checks={tot_checks} violations={tot_viol}")
    print(f"WROTE {out_path}")
    print("=== SUITE 5 REGIME TABLE (c=0.46) ===")
    for row in s5["regime_table_c046"]:
        print(f"  {row['mode']:20s} ret={row['retained_rects']:3d} MM={row['MM_exact']:.6f} HM={row['HM_bound']:.6f} D4={row['D4_low']:.6f} LB={row['final_LB_1_minus_2MM_2HM_2D4']:.6f}")
    print("=== SUITE 2 CAR VAR (F_5, b=1, d=5, a=1, x=3, h=4) ===")
    for k, v in s2["car_var_F5_b1_d5_a1_all_B"].items():
        print(f"  {k:12s} var_nocar={v['var_nocar_avg_B']:.5f} var_car={v['var_car_avg_B']:.5f} S2/Mop2={v['S_sq_over_Mop2_bound_B_eq_T']:.5f} S2/need={v['S_sq_over_needed_threshold']:.5f} S2/rw={v['S_sq_over_random_walk_q_2x_a']:.5f}")
    print("=== SUITE 2 OP NORM & U3 ===")
    print(" ", s2["op_norm_and_Mbeta_audit"])
    print(" ", s2["U3_Fourier_Car_F3_d3_a1"])
    print("=== SUITE 2g PARTIAL CAR (F_3, b=1, d=6, a=2, x=4, h=4) ===")
    print(" ", s2["partial_car_F3_b1_d6_a2"])
    print("=== SUITE 5e FINE GRID BY p (c=0.46, step=0.002 exact) ===")
    for row in s5["fine_grid_rm_by_p_c046"]:
        print(f"  p={str(row['p']):17s} MM={row['MM_fine']:.6f} LB={row['LB_fine_c046']:.6f}")
    print("=== SUITE 5 GATE 1 ===")
    for g in s5["gate1_adversaries_F5"]:
        print(" ", g)
    print(" ", s5["signed_decomp_uniqueness_N20"])
    if tot_viol != 0:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
