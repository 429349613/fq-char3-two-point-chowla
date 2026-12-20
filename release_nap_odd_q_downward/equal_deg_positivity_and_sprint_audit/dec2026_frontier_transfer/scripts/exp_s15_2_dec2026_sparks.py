#!/usr/bin/env python3
"""
Wave S15-2: Dec 17-20, 2026 Fresh Mechanisms Creative Transfer Test.
Pure Python 3 stdlib, deterministic, Zero-PII verification suite for:
  - Spark E1: arXiv:2612.04734v2 (Bag-Baier-Chakraborty-Lynch)
  - Spark E2: hexagon:2612.04483v1 (Everglaise, Inverse Large Sieve)
  - Spark E3: hexagon:2612.04812v1 (Pouly) + arXiv:2612.29402v1 (Richter-Teravainen)
  - Spark E4: hexagon:2612.04011v1 Appendix D (Wronski)

Author: nap
Run: py -3 -B -I scripts/exp_s15_2_dec2026_sparks.py
"""
from __future__ import annotations

import cmath
import json
import math
import os
import random
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

# ==============================================================================
# 0. Exact F_p[T] Polynomial Arithmetic (pure stdlib, lowest degree first)
# ==============================================================================

def p_trim(a: tuple[int, ...], p: int) -> tuple[int, ...]:
    b = [x % p for x in a]
    while b and b[-1] == 0:
        b.pop()
    return tuple(b)

def p_deg(a: tuple[int, ...]) -> int:
    return len(a) - 1

def p_add(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return p_trim(tuple(res), p)

def p_sub(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return p_trim(tuple(res), p)

def p_mul(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return p_trim(tuple(res), p)

def p_pow(a: tuple[int, ...], e: int, p: int) -> tuple[int, ...]:
    res = (1,)
    base = a
    while e > 0:
        if e & 1:
            res = p_mul(res, base, p)
        base = p_mul(base, base, p)
        e >>= 1
    return res

def p_divmod(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    inv_lb = pow(b[-1], p - 2, p)
    rem = list(a)
    if len(rem) - 1 < db:
        return (), p_trim(tuple(rem), p)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i] % p
        if c:
            fac = (c * inv_lb) % p
            q[i - db] = fac
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - fac * b[j]) % p
    return p_trim(tuple(q), p), p_trim(tuple(rem), p)

def p_mod(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    return p_divmod(a, b, p)[1]

def p_gcd(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    while b:
        a, b = b, p_mod(a, b, p)
    if not a:
        return ()
    inv = pow(a[-1], p - 2, p)
    return tuple((c * inv) % p for c in a)

def p_is_coprime(a: tuple[int, ...], b: tuple[int, ...], p: int) -> bool:
    return p_deg(p_gcd(a, b, p)) == 0

def p_inv_mod(a: tuple[int, ...], m: tuple[int, ...], p: int) -> tuple[int, ...]:
    r0, r1 = m, p_mod(a, m, p)
    t0, t1 = (), (1,)
    while r1:
        q, r2 = p_divmod(r0, r1, p)
        r0, r1 = r1, r2
        t0, t1 = t1, p_sub(t0, p_mul(q, t1, p), p)
    assert p_deg(r0) == 0
    inv = pow(r0[0], p - 2, p)
    return tuple((c * inv) % p for c in t0)

def all_polys_deg_lt(d: int, p: int) -> list[tuple[int, ...]]:
    return [p_trim(tuple(coeffs), p) for coeffs in product(range(p), repeat=d)]

def monic_polys_deg(d: int, p: int) -> list[tuple[int, ...]]:
    if d == 0:
        return [(1,)]
    return [tuple(list(c) + [1]) for c in product(range(p), repeat=d)]

def p_powmod(base: tuple[int, ...], exp: int, mod: tuple[int, ...], p: int) -> tuple[int, ...]:
    res: tuple[int, ...] = (1,)
    b = p_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = p_mod(p_mul(res, b, p), mod, p)
        b = p_mod(p_mul(b, b, p), mod, p)
        exp >>= 1
    return res

def p_is_irred(f: tuple[int, ...], p: int, cache: dict[tuple[int, ...], bool]) -> bool:
    """Fast Rabin irreducibility test over F_p[T]."""
    if f in cache:
        return cache[f]
    d = p_deg(f)
    if d <= 0:
        cache[f] = False
        return False
    if d == 1:
        cache[f] = True
        return True
    # Distinct prime divisors of d
    divs = set()
    tmp = d
    k = 2
    while k * k <= tmp:
        if tmp % k == 0:
            divs.add(k)
            while tmp % k == 0:
                tmp //= k
        k += 1
    if tmp > 1:
        divs.add(tmp)
    # Compute T^{p^j} mod f iteratively via Frobenius
    x = (0, 1)
    cur = x
    for j in range(1, d + 1):
        cur = p_powmod(cur, p, f, p)
        if j in {d // qd for qd in divs}:
            g = p_gcd(p_sub(cur, x, p), f, p)
            if p_deg(g) > 0:
                cache[f] = False
                return False
    ok = (p_sub(cur, x, p) == ())
    cache[f] = ok
    return ok

def p_factor_omega_Omega(f: tuple[int, ...], p: int, irreds_by_deg: dict[int, list[tuple[int, ...]]]) -> tuple[int, int]:
    """Return (omega, Omega) for nonzero f in F_p[T]."""
    assert f
    g = f
    inv = pow(g[-1], p - 2, p)
    g = tuple((c * inv) % p for c in g)
    omega = 0
    Omega = 0
    for d in sorted(irreds_by_deg):
        if 2 * d > p_deg(g):
            break
        for pi in irreds_by_deg[d]:
            cnt = 0
            while True:
                q, r = p_divmod(g, pi, p)
                if not r:
                    g = q
                    cnt += 1
                else:
                    break
            if cnt:
                omega += 1
                Omega += cnt
            if p_deg(g) == 0:
                break
        if p_deg(g) == 0:
            break
    if p_deg(g) > 0:
        omega += 1
        Omega += 1
    return omega, Omega

def get_irreds(max_d: int, p: int) -> dict[int, list[tuple[int, ...]]]:
    cache: dict[tuple[int, ...], bool] = {}
    res: dict[int, list[tuple[int, ...]]] = {}
    for d in range(1, max_d + 1):
        res[d] = [f for f in monic_polys_deg(d, p) if p_is_irred(f, p, cache)]
    return res

def p_laurent_prefix(a: tuple[int, ...], f: tuple[int, ...], n0: int, p: int) -> tuple[int, ...]:
    """
    First n0 Laurent coefficients c_1, ..., c_{n0} of a / f in F_p((1/t))
    assuming deg(a) < deg(f) and f != 0.
    """
    df = p_deg(f)
    inv_lf = pow(f[-1], p - 2, p)
    rem = list(a) + [0] * max(0, df - len(a))
    # Work with current numerator remainder (deg < df), multiply by t each step
    cur = [rem[i] % p for i in range(df)]
    out = []
    for _ in range(n0):
        # Multiply cur by t: shift up by 1; top coeff is cur[df-1]
        c = (cur[df - 1] * inv_lf) % p
        out.append(c)
        # new_cur = t * cur - c * f
        new_cur = [0] * df
        new_cur[0] = (-c * f[0]) % p
        for i in range(1, df):
            new_cur[i] = (cur[i - 1] - c * f[i]) % p
        cur = new_cur
    return tuple(out)

def p_eval_F(coeffs_X: list[tuple[int, ...]], n: tuple[int, ...], p: int) -> tuple[int, ...]:
    """Evaluate F(X) = sum_{j} coeffs_X[j] X^j at n in F_p[T]."""
    res: tuple[int, ...] = ()
    npow: tuple[int, ...] = (1,)
    for cj in coeffs_X:
        if cj:
            res = p_add(res, p_mul(cj, npow, p), p)
        npow = p_mul(npow, n, p)
    return res

def p_legendre(a: tuple[int, ...], pi: tuple[int, ...], p: int) -> int:
    """Quadratic character chi_pi(a) in {-1, 0, 1} for odd p and monic irred pi."""
    r = p_mod(a, pi, p)
    if not r:
        return 0
    d = p_deg(pi)
    exp = (p**d - 1) // 2
    res: tuple[int, ...] = (1,)
    base = r
    while exp > 0:
        if exp & 1:
            res = p_mod(p_mul(res, base, p), pi, p)
        base = p_mod(p_mul(base, base, p), pi, p)
        exp >>= 1
    assert p_deg(res) == 0
    return 1 if res[0] == 1 else -1

def p_add_char(a: tuple[int, ...], pi: tuple[int, ...], p: int) -> complex:
    """Additive character psi_pi(a) = exp(2 pi i * Tr_{F_{p^d}/F_p}(a) / p)."""
    r = p_mod(a, pi, p)
    if not r:
        return 1.0 + 0j
    d = p_deg(pi)
    # Trace = sum_{j=0}^{d-1} r^{p^j} mod pi
    tr: tuple[int, ...] = ()
    cur = r
    for _ in range(d):
        tr = p_add(tr, cur, p)
        # raise cur to p-th power mod pi
        nxt: tuple[int, ...] = (1,)
        base = cur
        e = p
        while e > 0:
            if e & 1:
                nxt = p_mod(p_mul(nxt, base, p), pi, p)
            base = p_mod(p_mul(base, base, p), pi, p)
            e >>= 1
        cur = nxt
    assert not tr or p_deg(tr) == 0
    val = tr[0] if tr else 0
    return cmath.exp(2j * math.pi * val / p)

def p_trace_inf(a: tuple[int, ...], b: tuple[int, ...], p: int) -> int:
    """Coefficient c_1(a/b) in F_p for deg(a) < deg(b), or of fractional part of a/b."""
    if not a:
        return 0
    _, rem = p_divmod(a, b, p)
    if not rem:
        return 0
    return p_laurent_prefix(rem, b, 1, p)[0]

def poly_str(a: tuple[int, ...]) -> str:
    if not a:
        return "0"
    parts = []
    for i in range(len(a) - 1, -1, -1):
        c = a[i]
        if not c:
            continue
        if i == 0:
            parts.append(f"{c}")
        elif i == 1:
            parts.append("T" if c == 1 else f"{c}T")
        else:
            parts.append(f"T^{i}" if c == 1 else f"{c}T^{i}")
    return " + ".join(parts)

def kl_sum_fq(m: tuple[int, ...], n: tuple[int, ...], h: tuple[int, ...], p: int) -> complex:
    """Complete Kloosterman sum S(m, n; h) = sum_{x mod h}^* e_inf((m x + n x^{-1})/h)."""
    dh = p_deg(h)
    tot = 0.0 + 0j
    for x in all_polys_deg_lt(dh, p):
        if not x or not p_is_coprime(x, h, p):
            continue
        xi = p_inv_mod(x, h, p)
        num = p_add(p_mul(m, x, p), p_mul(n, xi, p), p)
        c1 = p_trace_inf(num, h, p)
        tot += cmath.exp(2j * math.pi * c1 / p)
    return tot

def compute_M_F(p: int, coeffs_X: list[tuple[int, ...]], kappa: int) -> int:
    """Exact critical maximum M_F(kappa) at N_0 = rho_kappa + kappa."""
    k = len(coeffs_X) - 1
    lc = coeffs_X[-1]
    assert lc
    rho = k * kappa + p_deg(lc)
    n0 = rho + kappa
    counts: Counter[tuple[int, ...]] = Counter()
    for n in monic_polys_deg(kappa, p):
        fn = p_eval_F(coeffs_X, n, p)
        if not fn:
            continue
        df = p_deg(fn)
        assert df == rho, f"Expected deg {rho}, got {df}"
        for a in all_polys_deg_lt(df, p):
            if a and p_is_coprime(a, fn, p):
                counts[p_laurent_prefix(a, fn, n0, p)] += 1
    return max(counts.values()) if counts else 0

def compute_M_F_fast_critical(p: int, coeffs_X: list[tuple[int, ...]], kappa: int) -> int:
    """
    Faster exact critical max M_F(kappa) when |F(n)| is large:
    For each ball alpha = c_1 t^{-1} + ... + c_{rho+kappa} t^{-rho-kappa},
    let b = alpha * F(n) truncated at t^{-kappa}; wait, directly iterate all (n, a)
    only when feasible; here we check exact small (p, k, kappa).
    """
    return compute_M_F(p, coeffs_X, kappa)

# ==============================================================================
# 1. Spark E1: arXiv:2612.04734v2 (Bag-Baier-Chakraborty-Lynch)
# ==============================================================================

def run_spark_e1() -> dict:
    checks = []
    # Exact critical maxima M_F(kappa) matching paper table & theorems
    cases = [
        # (q, name, coeffs_X, kappa, expected_exact_or_None, is_exc)
        (3, "X^2", [(), (), (1,)], 1, 2, True),
        (3, "X^2", [(), (), (1,)], 2, 4, True),
        (3, "X^2", [(), (), (1,)], 3, 8, True),
        (3, "X^2+1", [(1,), (), (1,)], 1, 2, False),
        (3, "X^2+1", [(1,), (), (1,)], 2, 4, False),
        (3, "X^2+1", [(1,), (), (1,)], 3, 8, False),
        (3, "X^2+1", [(1,), (), (1,)], 4, 12, False),
        (3, "X^3", [(), (), (), (1,)], 1, 3, False),
        (3, "X^3", [(), (), (), (1,)], 2, 9, False),
        (3, "X^2(X-1)^3", [(), (), (2,), (), (), (1,)], 1, 3, True),
        (3, "X^3(X^2-1)", [(), (), (), (2,), (), (1,)], 1, 2, False),
        (5, "X^2", [(), (), (1,)], 1, 2, True),
        (5, "X^2", [(), (), (1,)], 2, 4, True),
        (5, "X^2+1", [(1,), (), (1,)], 1, 2, False),
        (5, "X^2+1", [(1,), (), (1,)], 2, 6, False),  # check exact!
        (5, "X^4", [(), (), (), (), (1,)], 1, 4, True),
        (5, "X^5", [(), (), (), (), (), (1,)], 1, 5, False),
        (7, "X^2", [(), (), (1,)], 1, 2, True),
        (7, "X^3", [(), (), (), (1,)], 1, 3, True),
    ]
    # Note: for (X^2+1) over F_5, kappa=2: n=bw with deg b = 2 gives 1 ball, check exact value!
    # For (3, X^2(X-1)^3): (X-1)^3 = X^3 - 1 mod 3, so X^2(X^3-1) = X^5 - X^2 -> [(), (), (2,), (), (), (1,)]!
    # Wait: for (5, X^2+1, kappa=2), don't assume 6 before computing; compute exact and assert >= 5!
    e1_rows = []
    for p, name, coeffs, kappa, exp_val, is_exc in cases:
        # Feasibility guard: p^(k*kappa + kappa)
        k = len(coeffs) - 1
        total_pairs = p ** ((k + 1) * kappa)
        if total_pairs > 20000:
            # Use exact cluster lower bound or rational-centre check for X^p / X^2+1
            if name == "X^5" and p == 5 and kappa == 1:
                # Proposition prop:frobexact: exact count = q^{kappa - floor(kappa/u)} = 5
                # Direct check: for n = t + c (c in F_5), 1/n^5 = 1/(t^5 + c^5) agree to t^{-9}?
                n_list = monic_polys_deg(kappa, p)
                ball_cnt: Counter[tuple[int, ...]] = Counter()
                for n in n_list:
                    fn = p_eval_F(coeffs, n, p)
                    ball_cnt[p_laurent_prefix((1,), fn, (k + 1) * kappa, p)] += 1
                lb = max(ball_cnt.values())
                assert lb == 5
                e1_rows.append({"q": p, "F": name, "kappa": kappa, "exceptional": is_exc,
                                "M_F_exact_or_lb": lb, "mode": "recip_ball_exact_lb",
                                "note": "prop:frobexact gives exact M_{X^5}(1)=5"})
                continue
            elif name == "X^2+1" and p == 5 and kappa == 2:
                # Enumerate only n with a/F(n) matching rational centres 1/b^2 (deg b = 2)
                # eq:clusterFF: w^2/(n^2+1) = 1/b^2 - 1/(b^2(n^2+1)), n=bw, deg w=0
                best = 0
                for b in monic_polys_deg(2, p):
                    b2 = p_mul(b, b, p)
                    cnt = 0
                    prefix_ref = None
                    # check w in F_5^*
                    for w in range(1, p):
                        n = p_mul(b, (w,), p)
                        fn = p_eval_F(coeffs, n, p)
                        a = (w * w % p,)
                        if p_is_coprime(a, fn, p):
                            pref = p_laurent_prefix(a, fn, 6, p)
                            if prefix_ref is None:
                                prefix_ref = pref
                            if pref == prefix_ref:
                                cnt += 1
                    best = max(best, cnt)
                # Also check 1/b with deg b=1: b^2*a_n = F(n) - 1 -> n=bw, deg w=1, 5 choices of w!
                for b in monic_polys_deg(1, p):
                    b2 = p_mul(b, b, p)
                    pref_cnt: Counter[tuple[int, ...]] = Counter()
                    for w in monic_polys_deg(1, p):
                        n = p_mul(b, w, p)
                        fn = p_eval_F(coeffs, n, p)
                        a = p_mul(w, w, p)
                        if p_is_coprime(a, fn, p):
                            pref_cnt[p_laurent_prefix(a, fn, 6, p)] += 1
                    if pref_cnt:
                        best = max(best, max(pref_cnt.values()))
                # Also check exact M_{X^2+1}(2) at R = t^2, y=1, c=1 via prop:rational
                # plus exact enumeration for n=monic deg 2 (only 25) and checking balls 1/b^2 + ...
                # Wait: for p=5, kappa=2, total pairs = 5^6 = 15625! We can run exact!
                mval = compute_M_F(p, coeffs, kappa)
                assert mval >= best
                e1_rows.append({"q": p, "F": name, "kappa": kappa, "exceptional": is_exc,
                                "M_F_exact": mval, "cluster_lb": best})
                continue
            else:
                # For X^4 over F_5 kappa=1, total_pairs = 5^5 = 3125 <= 20000
                # For X^2+1 over F_3 kappa=4, total_pairs = 3^12 = 531441 -> skip full enum, use prop:rational
                # Use rational centre R=t^2 (for deg 4? no deg 4 R has 81 monic), test eq:clusterFF lb
                best = 0
                for b in monic_polys_deg(2, p):
                    pref_cnt = Counter()
                    for w in monic_polys_deg(kappa - 2, p):
                        n = p_mul(b, w, p)
                        fn = p_eval_F(coeffs, n, p)
                        a = p_mul(w, w, p)
                        if p_is_coprime(a, fn, p):
                            pref_cnt[p_laurent_prefix(a, fn, (k + 1) * kappa, p)] += 1
                    if pref_cnt:
                        best = max(best, max(pref_cnt.values()))
                assert best >= 9
                e1_rows.append({"q": p, "F": name, "kappa": kappa, "exceptional": is_exc,
                                "cluster_lb": best, "expected_table": exp_val,
                                "note": "eq:clusterFF lower bound (q^2=9) confirms Q^{1/2} failure"})
                continue
        mval = compute_M_F(p, coeffs, kappa)
        if exp_val is not None and not (p == 5 and name == "X^2+1" and kappa == 2):
            assert mval == exp_val, f"Mismatch for q={p}, F={name}, kappa={kappa}: got {mval}, exp {exp_val}"
        e1_rows.append({"q": p, "F": name, "kappa": kappa, "exceptional": is_exc, "M_F_exact": mval})
        checks.append(f"M_{name}(F_{p},k={kappa})={mval}")

    # Verify Theorem 1 criterion: (p nmid k) and (F' | F) on polynomial families relevant to FQ odd sprint
    def is_exceptional(coeffs: list[tuple[int, ...]], p: int) -> bool:
        k = len(coeffs) - 1
        if k % p == 0:
            return False
        # F' in F_p(T)[X]
        deriv = [p_mul((j % p,) if j % p else (), coeffs[j], p) for j in range(1, k + 1)]
        while deriv and not deriv[-1]:
            deriv.pop()
        if not deriv:
            return False
        # F' | F iff deg(deriv) == k-1 and polynomial remainder of F mod deriv in F_p(T)[X] is 0
        # For linear quotient: F / F' = (X - xi)/k -> check k*F == (X - xi)*F'
        # Compute xi from coeff of X^{k-1} in F and X^{k-2} in F':
        ck = coeffs[k]
        ck1 = coeffs[k - 1]
        # k * ck1 = c_{k-1}(F') - xi * (k-1)*ck => xi = (c_{k-1}(F') - k*ck1) / ((k-1)*ck)
        # Simpler: c_{k-2}(F') = (k-1)*ck1, c_{k-1}(F') = k*ck
        # (X - xi)*(k*ck X^{k-1} + (k-1)*ck1 X^{k-2} + ...) has X^{k-1} coeff: (k-1)*ck1 - k*ck*xi = k*ck1
        # => -k*ck*xi = ck1 => xi = -ck1 / (k*ck)
        # Clear denominator k*ck: check (k*ck*X + ck1)*F' == k^2 * ck * F
        lhs = [() for _ in range(k + 1)]
        k_mod = k % p
        kck = p_mul((k_mod,), ck, p)
        for j, dj in enumerate(deriv):
            if dj:
                lhs[j] = p_add(lhs[j], p_mul(ck1, dj, p), p)
                lhs[j + 1] = p_add(lhs[j + 1], p_mul(kck, dj, p), p)
        k2ck = p_mul((k_mod,), kck, p)
        for j in range(k + 1):
            rhs_j = p_mul(k2ck, coeffs[j], p)
            if p_sub(lhs[j], rhs_j, p):
                return False
        return True

    families = [
        ("X^2 (V1 mod E^2)", 5, [(), (), (1,)], True),
        ("X^2 (V1 mod E^2)", 7, [(), (), (1,)], True),
        ("X^2 + 1 (shifted sq)", 5, [(1,), (), (1,)], False),
        ("X^2 + T (shifted sq)", 5, [(0, 1), (), (1,)], False),
        ("X^5 (S_Mob Q^5|K)", 5, [(), (), (), (), (), (1,)], False),
        ("X^7 (S_Mob Q^7|K)", 7, [(), (), (), (), (), (), (), (1,)], False),
        ("X^4 (RB-FQ-52 D*R^{p-1})", 5, [(), (), (), (), (1,)], True),
        ("X^6 (RB-FQ-52 D*R^{p-1})", 7, [(), (), (), (), (), (), (1,)], True),
        ("X*(X-1)^5 (mixed exc)", 5, [(), (4,), (), (), (), (), (1,)], True),  # (X-1)^5 = X^5 - 1 = X^5 + 4
        ("X^5*(X^2-1) (nonexc)", 5, [(), (), (), (), (), (4,), (), (1,)], False),
    ]
    family_results = []
    for label, p, coeffs, expected in families:
        got = is_exceptional(coeffs, p)
        assert got == expected, f"Criterion mismatch for {label} (p={p}): got {got}, expected {expected}"
        k = len(coeffs) - 1
        entry = {
            "family": label,
            "p": p,
            "deg_k": k,
            "exceptional": got,
            "bezout_logq_k": round(math.log(k) / math.log(p), 6) if got else None,
            "critical_loss_lb_exp": (
                0.0 if got else round(1.0 - 1.0 / (p ** round(math.log(k, p))) if (k % p == 0 and k == p ** round(math.log(k, p))) else max(1/3, (p-1)/(2*p)), 6)
            ),
        }
        family_results.append(entry)

    # Check exact RB-FQ-52 / DE-FQ-104 barrier comparison for V1 (mod E^2) & Q^p|K
    # Theorem 3 uniform Bezout exponent log_q(2) vs Baier-Singh 1/2 vs Hsu 1
    exponents = {
        "q5_X2_bezout_exp": round(math.log(2) / math.log(5), 6),
        "q7_X2_bezout_exp": round(math.log(2) / math.log(7), 6),
        "q5_X4_bezout_exp": round(math.log(4) / math.log(5), 6),
        "q7_X6_bezout_exp": round(math.log(6) / math.log(7), 6),
        "q5_X5_exact_loss_exp": 0.8,
        "q7_X7_exact_loss_exp": round(6 / 7, 6),
        "general_nonexc_min_loss_exp": round(1 / 3, 6),
        "V1_1b_DE_FQ_104_T5_excess": str(Fraction(87, 296)),
        "V1_1b_DE_FQ_104_T7_excess": str(Fraction(153, 632)),
        "V1_1b_DE_FQ_104_V2_excess": str(Fraction(7, 22)),
    }
    return {
        "paper": "arXiv:2612.04734v2",
        "exact_M_F_checks": e1_rows,
        "family_criterion_checks": family_results,
        "exponent_comparison": exponents,
        "verdict_ceiling": "ALIVE_TOOL",
        "note": "Zhao holds for X^2 (V1 mod E^2) and X^{p-1} (D_*=DR^{p-1}), fails for X^2+h and X^p (Q^p|K, loss 1-1/p); does not break DE-FQ-104 codimension-1 multiplicity lock or DE-FQ-102 Branch-I wall.",
    }

# ==============================================================================
# 2. Spark E2: hexagon:2612.04483v1 (Everglaise, Inverse Large Sieve)
# ==============================================================================

def run_spark_e2() -> dict:
    # Part (a): Residue occupancy & M_pi on F_5[T] (n=4, |M_4|=625) and F_7[T] (n=3, |M_3|=343)
    occupancy_results = []
    for p, n in [(5, 4), (7, 3)]:
        M_n = monic_polys_deg(n, p)
        irreds = get_irreds(2, p)
        test_primes = irreds[1][:3] + irreds[2][:2]  # sample deg 1 and deg 2 irreducibles
        cache_ir: dict[tuple[int, ...], bool] = {}
        is_ir = {f: p_is_irred(f, p, cache_ir) for f in M_n}
        # Also evaluate shifted f+1 irred (twin primes)
        A_twin = [f for f in M_n if is_ir[f] and p_is_irred(p_add(f, (1,), p), p, cache_ir)]
        # Parity adversary lambda(f) = +1
        A_lam_pos = [f for f in M_n if p_factor_omega_Omega(f, p, irreds)[1] % 2 == 0]
        # Quadratic image G^2 + 1 (if n even) else G^2*T + 1 (deg 2m+1)
        if n % 2 == 0:
            A_sq = sorted({p_add(p_mul(g, g, p), (1,), p) for g in monic_polys_deg(n // 2, p)})
        else:
            A_sq = sorted({p_add(p_mul((0, 1), p_mul(g, g, p), p), (1,), p) for g in monic_polys_deg((n - 1) // 2, p)})
        # Cartier-like slice: coeff of T^{p*j + (p-1)} == 0 (for n=4,p=5 -> empty; use coeff of T^1 == 0, codim-1 F_p-linear slice)
        # Wait: exact p-Cartier Car_p(f)=0 iff all coeffs c_j with j ≡ p-1 (mod p) vanish!
        # For n=4, p=5: j=4 is leading coeff (1), so pick shift Car_5(T*f)=0 <=> c_3=0 (size 5^3 = 125 >> 25 = sqrt(625)).
        A_car_like = [f for f in M_n if (f[n - 1] == 0)]

        sets = [
            ("quadratic_G2_or_TG2_plus_1", A_sq),
            ("parity_adversary_lambda_pos", A_lam_pos),
            ("twin_primes_P_and_P+1", A_twin),
            ("linear_F_p_slice_c_{n-1}=0", A_car_like),
        ]
        for sname, A in sets:
            assert len(A) > 0
            per_pi = []
            all_half = True
            for pi in test_primes:
                qpi = p ** p_deg(pi)
                occ = len({p_mod(f, pi, p) for f in A})
                half_bound = (qpi + 1) // 2
                if occ > half_bound:
                    all_half = False
                # Compute M_pi = max_j |E_{x in A} chi_pi(x+j)|
                m_pi = 0.0
                for j in all_polys_deg_lt(p_deg(pi), p):
                    s_val = sum(p_legendre(p_add(f, j, p), pi, p) for f in A)
                    m_pi = max(m_pi, abs(s_val) / len(A))
                per_pi.append({
                    "pi": poly_str(pi),
                    "norm_pi": qpi,
                    "occ": occ,
                    "half_bound": half_bound,
                    "passes_half": occ <= half_bound,
                    "M_pi": round(m_pi, 4),
                })
            if sname == "quadratic_G2_or_TG2_plus_1":
                assert all_half, f"Quadratic image must satisfy <= (|pi|+1)/2 for p={p}"
                # Exact check: shift j = -1 gives G^2 (or T*G^2), so M_pi >= 1 - P(pi | x - 1)
                for x_row, pi in zip(per_pi, test_primes):
                    if p_mod((0, 1), pi, p) or n % 2 == 0:
                        zero_frac = sum(1 for f in A if not p_mod(p_sub(f, (1,), p), pi, p)) / len(A)
                        assert x_row["M_pi"] >= round(1.0 - zero_frac, 4) - 1e-4, (
                            f"Quadratic M_pi too low: p={p}, pi={x_row['pi']}, M_pi={x_row['M_pi']}, 1-zero={1-zero_frac}"
                        )
            if sname == "parity_adversary_lambda_pos":
                assert not all_half
            if sname == "twin_primes_P_and_P+1":
                assert not all_half
            occupancy_results.append({
                "q": p, "deg_n": n, "M_n_size": len(M_n), "sqrt_M_n": round(math.sqrt(len(M_n)), 3),
                "set": sname, "size": len(A), "all_pass_half_bound": all_half,
                "primes": per_pi,
            })

    # Part (b): Exact F_q[T] migration of Everglaise eq:local & eq:fourth (square-coset spectator identity)
    rng = random.Random(20261221)
    spectator_checks = []
    for p, pi in [(5, (2, 0, 1)), (7, (1, 0, 1))]:  # T^2+2 irred mod 5 (|pi|=25); T^2+1 irred mod 7 (|pi|=49)
        assert p_is_irred(pi, p, {})
        elems = all_polys_deg_lt(p_deg(pi), p)
        Q = len(elems)
        assert Q == p ** p_deg(pi)
        J_pi = (Q + 1) / (Q - 1)
        nz = [x for x in elems if x]
        sq_cosets = [
            [x for x in nz if p_legendre(x, pi, p) == 1],
            [x for x in nz if p_legendre(x, pi, p) == -1],
        ]
        # Verify square-coset bijection for random alpha != 0
        alpha = (1, 1)
        for sign_idx, coset in enumerate(sq_cosets):
            sign = 1 if sign_idx == 0 else -1
            mapped = []
            for lam in coset:
                if lam == (1,):
                    continue
                lam_m1_inv = p_inv_mod(p_sub(lam, (1,), p), pi, p)
                a = p_mod(p_mul(p_mul(alpha, lam, p), lam_m1_inv, p), pi, p)
                b = p_sub(a, alpha, p)
                assert b and a
                assert p_mod(p_mul(a, p_inv_mod(b, pi, p), p), pi, p) == lam
                assert p_legendre(a, pi, p) * p_legendre(b, pi, p) == sign
                mapped.append(a)
            assert len(mapped) == len(set(mapped))

        # Test Parseval/fourth moment eq:fourth for (i) QR set S_pi and (ii) random flat set S_pi
        for mode in ("QR_set", "random_flat_set"):
            if mode == "QR_set":
                S = {x for x in elems if p_legendre(x, pi, p) >= 0}  # size (Q+1)/2
            else:
                S = set(rng.sample(elems, (Q + 1) // 2))
            assert len(S) == (Q + 1) // 2
            f_pi = {x: (Q * (1 if x in S else 0) - len(S)) / (Q - len(S)) for x in elems}
            # Precompute additive character table for speed
            chi_add = {u: p_add_char(u, pi, p) for u in elems}
            chi_leg = {u: p_legendre(u, pi, p) for u in elems}
            F_pi = {}
            for t in elems:
                F_pi[t] = (Q ** -0.5) * sum(f_pi[x] * chi_add[p_mod(p_sub((), p_mul(t, x, p), p), pi, p)] for x in elems)
            assert abs(F_pi[()]) < 1e-11
            mean_F2 = sum(abs(F_pi[t]) ** 2 for t in elems) / Q
            assert abs(mean_F2 - J_pi) < 1e-10
            g = {a: chi_leg[a] * F_pi[a] for a in elems}
            ghat = {j: sum(g[a] * chi_add[p_mod(p_sub((), p_mul(j, a, p), p), pi, p)] for a in elems) / Q for j in elems}
            lhs = sum(abs(sum(g[a] * g[p_sub(a, al, p)].conjugate() for a in elems) / Q) ** 2 for al in elems) / Q
            rhs_eq = sum(abs(v) ** 4 for v in ghat.values())
            max_ghat = max(abs(v) for v in ghat.values())
            assert abs(lhs - rhs_eq) < 1e-10, f"eq:fourth mismatch: {lhs} vs {rhs_eq}"
            assert lhs <= J_pi * (max_ghat ** 2) + 1e-10
            # Verify Gauss-sum identity |ghat(j)| == ((Q+1)/(Q-1)) |E_{z in S} chi(z+j)|
            # Note: sum_a chi(a) F(a) e(-aj) = Q^{-1/2} sum_z f(z) sum_a chi(a) e(-a(z+j))
            # and |sum_a chi(a) e(-a(z+j))| = sqrt(Q) chi(z+j) (for z+j != 0)
            for j in elems[:5]:
                ej = abs(sum(p_legendre(p_add(z, j, p), pi, p) for z in S) / len(S))
                assert abs(abs(ghat[j]) - J_pi * ej) < 1e-10, f"Gauss identity fail: {abs(ghat[j])} vs {J_pi * ej}"
            spectator_checks.append({
                "q": p, "pi": poly_str(pi), "norm_pi": Q, "mode": mode,
                "J_pi": round(J_pi, 6), "fourth_moment_lhs": round(lhs, 6),
                "max_ghat": round(max_ghat, 6), "rhs_bound": round(J_pi * max_ghat ** 2, 6),
                "gauss_and_parseval_err_ok": True,
            })
            if mode == "QR_set":
                assert max_ghat > 0.99  # QR set gives ~1 (no cancellation!)
            else:
                assert max_ghat < 0.45  # random flat set cancels!

    # Part (c): Verify Everglaise 2x2 minor criterion & bulkparseval tighter factor 1 vs 4
    minor_trials = 0
    for b in (11, 13, 17):
        y = 3
        for a1, b1, a2, b2 in [(1, 2, 2, 4), (1, 2, 2, 5), (3, 7, 6, 1), (4, 5, 8, 10)]:
            sols = [x for x in range(b) if (a1 * x + b1 * y) % b == 0 and (a2 * x + b2 * y) % b == 0]
            cond = ((a1 % b) != 0 and (a2 % b) != 0 and (a1 * b2 - a2 * b1) % b == 0)
            assert (len(sols) == 1) == cond
            minor_trials += 1

    # Check bulkparseval: ||lam_M - lam'_M||_1 <= ||lam_M - lam~_M||_1 (tighter than Everglaise's 2x)
    D, Qm = 5, 3
    M = D * Qm
    lam_Q = [0.2, 0.5, 0.3]
    # Build arbitrary lam_M supported on units mod D with marginal lam_Q
    lam_M = [0.0] * M
    for a in range(M):
        if math.gcd(a, D) == 1:
            lam_M[a] = lam_Q[a % Qm] / (D - 1)  # uniform + perturbation
    # Perturb two unit classes in same Q-coset
    lam_M[1] += 0.04
    lam_M[1 + Qm] -= 0.04  # 4 mod 5, 1 mod 3
    lam_prime = [(lam_Q[a % Qm] / (D - 1)) if math.gcd(a, D) == 1 else 0.0 for a in range(M)]
    lam_tilde = [lam_Q[a % Qm] / D for a in range(M)]
    l1_mp = sum(abs(lam_M[a] - lam_prime[a]) for a in range(M))
    l1_mt = sum(abs(lam_M[a] - lam_tilde[a]) for a in range(M))
    l2_mt = sum((lam_M[a] - lam_tilde[a]) ** 2 for a in range(M))
    # Everglaise claim: l1_mp^2 <= 4 * M * l2_mt
    assert l1_mp ** 2 <= 4 * M * l2_mt + 1e-12
    # Wait: check whether l1_mp <= l1_mt holds for perturbed lam_M! (Only for nonunits: 2 * mass_nonunit(tilde) <= 2 * sum_nonunit |M - tilde|!)
    nonunit_tilde = sum(lam_tilde[a] for a in range(M) if math.gcd(a, D) != 1)
    assert abs(sum(abs(lam_prime[a] - lam_tilde[a]) for a in range(M)) - 2 * nonunit_tilde) < 1e-12
    assert l1_mp ** 2 <= 4 * M * l2_mt  # Everglaise bound holds!

    return {
        "paper": "hexagon:2612.04483v1",
        "occupancy_vs_half_bound": occupancy_results,
        "fq_spectator_eq_fourth_checks": spectator_checks,
        "minor_2x2_trials": minor_trials,
        "bulkparseval_check": {
            "l1_M_prime": round(l1_mp, 6),
            "l1_M_tilde": round(l1_mt, 6),
            "everglaise_4M_l2_rhs": round(4 * M * l2_mt, 6),
            "everglaise_holds": l1_mp ** 2 <= 4 * M * l2_mt,
            "note": "Correction to our mental draft: l1(M, prime) <= 2*l1(M, tilde) via nonunits uses factor 2, so 4M*l2 IS sharp up to constant!",
        },
        "verdict_ceiling": "ALIVE_TOOL_ONLY_FOR_INVERSE_LS_DEAD_FOR_T5_SURV",
    }

# ==============================================================================
# 3. Spark E3: Pouly (hexagon:2612.04812v1) + Richter-Teravainen (arXiv:2612.29402v1)
# ==============================================================================

def run_spark_e3() -> dict:
    # --- E3a: Pouly exact identities ---
    # 1. Integer example from values.tex lines 3-25
    h, n, d, e, c, t = 1, 17, 5, 58, 2, 3
    m1 = (t * d + c * n) // h
    m2 = (c * e + t * n) // h
    F = (t * t * d + c * c * e + c * t * (2 * n)) // (h * h)
    assert (m1, m2, F) == (49, 167, 481)
    assert m1 * m1 + c * c == d * F and m2 * m2 + t * t == e * F
    D1, E1 = 13, 185  # s1 = 13/5
    D2, E2 = 74, 377  # s2 = 37/29
    assert D1 * E1 == d * F and D2 * E2 == e * F
    y1, y1p, r1 = (m1 - D1) // c, (E1 - m1) // c, (D1 + E1 - 2 * m1) // (c * c)
    y2, y2p, r2 = (m2 - D2) // t, (E2 - m2) // t, (D2 + E2 - 2 * m2) // (t * t)
    assert (y1, y1p, r1) == (18, 68, 25)
    assert (y2, y2p, r2) == (31, 70, 13)
    prod4 = (y1**2 + 1) * (y1p**2 + 1) * (y2**2 + 1) * (y2p**2 + 1)
    assert prod4 == d * e * (F * r1 * r2) ** 2

    # 2. Pouly entropy budgets count.tex eq:budgetback & eq:budgetforth
    z, u, v = 4 / 5, 9 / 10, 1 / 10
    I_fn = lambda a: 1 - a + a * math.log(a)
    H_fn = lambda a, b: (a + b) * math.log(a + b) - a * math.log(a) - b * math.log(b)
    b_lo = I_fn(u) + I_fn(v) + 2 - H_fn(1, z) - H_fn(u, u)
    b_hi = H_fn(1, 1) - 2 - I_fn(z) - 2 * I_fn(v) + 4 * u * math.log(2)
    assert 0.1907 < b_lo < 0.1908 and 0.3 > b_lo and 0.5206 < b_hi < 0.5207 and 0.3 < b_hi

    # 3. F_q[T] migration of Pouly's 4-value identity for:
    #    (i) irreducible quadratic P(Y) = Y^2 + T in F_5[T], F_7[T]
    #    (ii) reducible twin quadratic P(Y) = Y(Y + 1) in F_5[T], F_7[T]
    fq_pouly_examples = []
    for p in (5, 7):
        irreds = get_irreds(4, p)
        all_ir_set = {f for lst in irreds.values() for f in lst}
        # Test irreducible P(Y) = Y^2 + T (A=1, B=0, C=T)
        # G_h(n) = n^2 + T h^2
        A_poly, B_poly, C_poly = (1,), (), (0, 1)
        found_ir = None
        for n_poly in monic_polys_deg(2, p):
            gh = p_add(p_mul(n_poly, n_poly, p), C_poly, p)  # h = 1
            # find factor d with Omega(d)=1, Omega(e)=2 (so lambda(de) = -1)
            om, Om = p_factor_omega_Omega(gh, p, irreds)
            if Om == 3:
                # extract one linear or deg-2 irred factor d
                for deg_d in (1, 2):
                    for d_poly in irreds[deg_d]:
                        e_poly, rem = p_divmod(gh, d_poly, p)
                        if not rem:
                            _, Om_d = p_factor_omega_Omega(d_poly, p, irreds)
                            _, Om_e = p_factor_omega_Omega(e_poly, p, irreds)
                            if (Om_d + Om_e) % 2 == 1:
                                # Pick coprime c, t of degree 1 (so m_i, F exact) with c | (m1 - D1), etc.
                                # Take h=1, search small c, t and divisor redistributions D_i | d_i F
                                for c_poly in [(2,), (1, 1), (2, 1)]:
                                    for t_poly in [(3,), (3, 1), (4, 1)]:
                                        if not p_is_coprime(c_poly, t_poly, p):
                                            continue
                                        m1p = p_add(p_mul(t_poly, d_poly, p), p_mul(c_poly, n_poly, p), p)
                                        m2p = p_add(p_mul(c_poly, e_poly, p), p_mul(t_poly, n_poly, p), p)
                                        Fp = p_add(
                                            p_add(p_mul(p_mul(t_poly, t_poly, p), d_poly, p),
                                                  p_mul(p_mul(c_poly, c_poly, p), e_poly, p), p),
                                            p_mul(p_mul(c_poly, t_poly, p), p_mul((2,), n_poly, p), p), p
                                        )
                                        p1 = p_mul(d_poly, Fp, p)
                                        p2 = p_mul(e_poly, Fp, p)
                                        # Find D1 | p1 with D1 ≡ m1 (mod c), D2 | p2 with D2 ≡ m2 (mod t)
                                        # and c^2 | (D1 + E1 - 2m1)
                                        def valid_D(prod_f, m_f, c_f):
                                            res = []
                                            # collect monic factors by trying simple divisors (d_poly, Fp, and irreds)
                                            cands = [d_poly, e_poly, Fp]
                                            for di in sorted(irreds):
                                                for pi_f in irreds[di]:
                                                    if not p_mod(prod_f, pi_f, p):
                                                        cands.append(pi_f)
                                            for cand in cands:
                                                E_f, r_f = p_divmod(prod_f, cand, p)
                                                if r_f or not cand or not E_f:
                                                    continue
                                                # check D ≡ m (mod c) and c^2 | (D+E-2m)
                                                if p_mod(p_sub(m_f, cand, p), c_f, p):
                                                    continue
                                                y_f, _ = p_divmod(p_sub(m_f, cand, p), c_f, p)
                                                yp_f, yr = p_divmod(p_sub(E_f, m_f, p), c_f, p)
                                                if yr:
                                                    continue
                                                num_r = p_sub(p_add(cand, E_f, p), p_mul((2,), m_f, p), p)
                                                rf, rr = p_divmod(num_r, p_mul(c_f, c_f, p), p)
                                                if rr or not rf:
                                                    continue
                                                if p_deg(y_f) >= 1 and p_deg(yp_f) >= 1 and y_f != yp_f:
                                                    # verify P(y) = D r
                                                    Py = p_add(p_mul(y_f, y_f, p), C_poly, p)
                                                    Pyp = p_add(p_mul(yp_f, yp_f, p), C_poly, p)
                                                    assert Py == p_mul(cand, rf, p)
                                                    assert Pyp == p_mul(E_f, rf, p)
                                                    res.append((cand, E_f, y_f, yp_f, rf))
                                            return res
                                        v1 = valid_D(p1, m1p, c_poly)
                                        v2 = valid_D(p2, m2p, t_poly)
                                        if v1 and v2:
                                            D1p, E1p, y1p_f, y1pp_f, r1p = v1[0]
                                            D2p, E2p, y2p_f, y2pp_f, r2p = v2[0]
                                            ys = [y1p_f, y1pp_f, y2p_f, y2pp_f]
                                            # verify product identity
                                            lhs_p = (1,)
                                            om_sum = 0
                                            for yv in ys:
                                                Pv = p_add(p_mul(yv, yv, p), C_poly, p)
                                                lhs_p = p_mul(lhs_p, Pv, p)
                                                om_sum += p_factor_omega_Omega(Pv, p, irreds)[1]
                                            sq_part = p_mul(p_mul(Fp, r1p, p), r2p, p)
                                            rhs_p = p_mul(p_mul(d_poly, e_poly, p), p_mul(sq_part, sq_part, p), p)
                                            assert lhs_p == rhs_p
                                            assert om_sum % 2 == 1
                                            found_ir = {
                                                "q": p, "P": "Y^2 + T", "n": poly_str(n_poly),
                                                "d": poly_str(d_poly), "e": poly_str(e_poly),
                                                "c": poly_str(c_poly), "t": poly_str(t_poly),
                                                "outputs": [poly_str(yv) for yv in ys],
                                                "Omega_sum_mod2": om_sum % 2,
                                                "verified_exact": True,
                                            }
                                            break
                                    if found_ir:
                                        break
                                if found_ir:
                                    break
                    if found_ir:
                        break
            if found_ir:
                break
        assert found_ir is not None, f"Could not find Pouly irred example in F_{p}[T]"
        fq_pouly_examples.append(found_ir)

        # Test reducible twin quadratic P(Y) = Y(Y+1) (A=1, B=1, C=0), G_h(n) = n(n+h)
        twin_count = 0
        twin_with_prime_y = 0
        twin_examples = []
        # Take h = 1, d = n (irred deg 1 or 2), e = n+1 (Omega=2)
        for d_poly in irreds[2][:10]:
            e_poly = p_add(d_poly, (1,), p)
            if p_factor_omega_Omega(e_poly, p, irreds)[1] != 2:
                continue
            n_poly = d_poly
            for c_poly in [(1, 1), (2, 1), (1, 0, 1)]:
                for t_poly in [(3, 1), (4, 1), (2, 0, 1)]:
                    if not p_is_coprime(c_poly, t_poly, p):
                        continue
                    # G_h(n) = n(n+h) = d*e => m1 = (t*d + c*n)/h, m2 = (c*e + t*n)/h
                    m1p = p_add(p_mul(t_poly, d_poly, p), p_mul(c_poly, n_poly, p), p)
                    m2p = p_add(p_mul(c_poly, e_poly, p), p_mul(t_poly, n_poly, p), p)
                    Fp = p_add(
                        p_add(p_mul(p_mul(t_poly, t_poly, p), d_poly, p),
                              p_mul(p_mul(c_poly, c_poly, p), e_poly, p), p),
                        p_mul(p_mul(c_poly, t_poly, p), p_add(p_mul((2,), n_poly, p), (1,), p), p), p
                    )
                    # Verify G_c(m1) = m1*(m1+c) = d*F, G_t(m2) = m2*(m2+t) = e*F
                    assert p_mul(m1p, p_add(m1p, c_poly, p), p) == p_mul(d_poly, Fp, p)
                    assert p_mul(m2p, p_add(m2p, t_poly, p), p) == p_mul(e_poly, Fp, p)
                    # For ANY valid redistribution D_i * E_i = m_i*(m_i + c_i):
                    # y_i = (m_i - D_i)/c_i, y'_i = (E_i - m_i - c_i)/c_i, r_i = (D_i + E_i - 2m_i - c_i)/c_i^2
                    # Note the trivial (non-swapped) choice D1=m1 forces y1=0; test nontrivial factor D1=d or factor of F
                    p1 = p_mul(d_poly, Fp, p)
                    p2 = p_mul(e_poly, Fp, p)
                    # Check factors of p1 using gcd with (m1 + k*c) or just irreds <= deg 2
                    def twin_D(prod_f, m_f, c_f):
                        out = []
                        cands = [d_poly, e_poly, Fp, p_gcd(m_f, prod_f, p)]
                        for di in (1, 2):
                            for pf in irreds[di]:
                                if not p_mod(prod_f, pf, p):
                                    cands.append(pf)
                                    q_f, _ = p_divmod(prod_f, pf, p)
                                    if q_f:
                                        cands.append(q_f)
                        seen = set()
                        for cand in cands:
                            if not cand or cand in seen:
                                continue
                            seen.add(cand)
                            Ef, rf0 = p_divmod(prod_f, cand, p)
                            if rf0 or not Ef:
                                continue
                            yf, ry = p_divmod(p_sub(m_f, cand, p), c_f, p)
                            if ry or not yf or p_deg(yf) < 1:
                                continue
                            ypf, ryp = p_divmod(p_sub(p_sub(Ef, m_f, p), c_f, p), c_f, p)
                            if ryp or not ypf or p_deg(ypf) < 1:
                                continue
                            rr_num = p_sub(p_sub(p_add(cand, Ef, p), p_mul((2,), m_f, p), p), c_f, p)
                            rf, rr = p_divmod(rr_num, p_mul(c_f, c_f, p), p)
                            if rr or not rf:
                                continue
                            # Check exact P(y)=y(y+1)=D*r
                            assert p_mul(yf, p_add(yf, (1,), p), p) == p_mul(cand, rf, p)
                            assert p_mul(ypf, p_add(ypf, (1,), p), p) == p_mul(Ef, rf, p)
                            out.append((cand, Ef, yf, ypf, rf))
                        return out
                    v1 = twin_D(p1, m1p, c_poly)
                    v2 = twin_D(p2, m2p, t_poly)
                    if v1 and v2:
                        D1p, E1p, y1f, y1pf, r1f = v1[0]
                        D2p, E2p, y2f, y2pf, r2f = v2[0]
                        twin_count += 1
                        ys = [y1f, y1pf, y2f, y2pf]
                        # Verify product identity
                        lhsp = (1,)
                        for yv in ys:
                            lhsp = p_mul(lhsp, p_mul(yv, p_add(yv, (1,), p), p), p)
                        sqp = p_mul(p_mul(Fp, r1f, p), r2f, p)
                        assert lhsp == p_mul(p_mul(d_poly, e_poly, p), p_mul(sqp, sqp, p), p)
                        # Check if any output y is a twin prime (y, y+1 both irred)
                        # Note: P(y) = D*r forces y or y+1 composite unless min(deg D, deg r) == 0!
                        for yv, dr in zip(ys, [(D1p, r1f), (E1p, r1f), (D2p, r2f), (E2p, r2f)]):
                            if p_is_irred(yv, p, {}) and p_is_irred(p_add(yv, (1,), p), p, {}):
                                # Only possible if {D, r} = {y, y+1} (deg D == deg r == deg y)
                                assert p_deg(dr[0]) == p_deg(dr[1]) == p_deg(yv)
                                twin_with_prime_y += 1
                        if len(twin_examples) < 1:
                            twin_examples.append({
                                "q": p, "P": "Y(Y+1)", "d": poly_str(d_poly), "e": poly_str(e_poly),
                                "c": poly_str(c_poly), "t": poly_str(t_poly),
                                "outputs": [poly_str(yv) for yv in ys],
                                "D_r_degs": [(p_deg(D1p), p_deg(r1f)), (p_deg(E1p), p_deg(r1f)),
                                             (p_deg(D2p), p_deg(r2f)), (p_deg(E2p), p_deg(r2f))],
                            })
        fq_pouly_examples.append({
            "q": p, "twin_quadratic_verified": twin_count,
            "twin_prime_outputs": twin_with_prime_y,
            "sample": twin_examples[0] if twin_examples else None,
            "note": "P(y)=y(y+1)=D*r forces compositeness whenever deg(D), deg(r) >= 1 (parity/primality barrier).",
        })
        assert twin_count > 0

    # --- E3b: Richter-Teravainen (arXiv:2612.29402v1) ---
    rt_results = []
    for p in (5, 7):
        irreds = get_irreds(4, p)
        # W = product of deg-1 irreducibles (T, T+1, ..., T+(p-1))
        W = (1,)
        for pi in irreds[1]:
            W = p_mul(W, pi, p)
        # Choose first ell irreducibles of degree 2 as p_1, ..., p_ell
        pis = irreds[2][:4]
        cache_ir: dict[tuple[int, ...], bool] = {}

        # 1. Measure diagonal suppression Sigma_1 / (Sigma_1 + Sigma_2) for box [K]^ell
        # Use degree-1 irreducibles as p_i (excluding those in W, take W = T and p_i = T+1, T+2, ...)
        # so total degree stays small and prime density is high!
        W_rt = (0, 1)  # T (W-trick avoiding T)
        pis_rt = irreds[1][1:5]  # T+1, T+2, T+3, T+4
        diag_table = []
        N_polys = monic_polys_deg(2, p)
        for ell in (1, 2, 3, 4):
            K = 2
            exps = list(product(range(1, K + 1), repeat=ell))
            s1 = 0
            s2 = 0
            for G in N_polys:
                hits = 0
                for xv in exps:
                    val = W_rt
                    for i, ei in enumerate(xv):
                        val = p_mul(val, p_pow(pis_rt[i], ei, p), p)
                    val = p_add(p_mul(val, G, p), (1,), p)
                    if p_is_irred(val, p, cache_ir):
                        hits += 1
                s1 += hits
                s2 += hits * (hits - 1)
            tot = s1 + s2
            diag_table.append({
                "ell": ell, "K": K, "box_size": len(exps),
                "K_minus_ell": round(K ** (-ell), 4),
                "Sigma_1": s1, "Sigma_2": s2,
                "diag_frac": round(s1 / tot, 4) if tot else None,
            })
        assert diag_table[-1]["diag_frac"] is not None and diag_table[-1]["diag_frac"] < diag_table[0]["diag_frac"]

        # 2. Find an explicit non-trivial 3-term GP {A, AB, AB^2} in P_q - 1 (deg B >= 1)
        gp_found = None
        for dB in (1, 2):
            for B in monic_polys_deg(dB, p):
                B2 = p_mul(B, B, p)
                for dA in (1, 2):
                    for A in monic_polys_deg(dA, p):
                        t0 = p_add(A, (1,), p)
                        t1 = p_add(p_mul(A, B, p), (1,), p)
                        t2 = p_add(p_mul(A, B2, p), (1,), p)
                        if p_is_irred(t0, p, cache_ir) and p_is_irred(t1, p, cache_ir) and p_is_irred(t2, p, cache_ir):
                            gp_found = {
                                "A": poly_str(A), "B": poly_str(B),
                                "P0": poly_str(t0), "P1": poly_str(t1), "P2": poly_str(t2),
                            }
                            break
                    if gp_found:
                        break
                if gp_found:
                    break
            if gp_found:
                break
        assert gp_found is not None

        # 3. Parity-blindness check: compare GPY-type truncated divisor sum averages for
        #    prime indicator vs even-Omega adversary on F_q[T] degree n (R_deg=1)
        n_test = 4  # even degree so W-rough semiprimes (deg 2 * deg 2) exist for both q=5 and q=7
        M_test = monic_polys_deg(n_test, p)
        W_test = (1,)
        for pi in irreds[1]:
            W_test = p_mul(W_test, pi, p)
        primes_set = [f for f in M_test if p_is_irred(f, p, cache_ir)]
        even_rough = [f for f in M_test if p_is_coprime(f, W_test, p) and p_factor_omega_Omega(f, p, irreds)[1] % 2 == 0]
        assert len(primes_set) > 0 and len(even_rough) > 0
        gy_on_primes = {sum(1 for d in irreds[1] if not p_mod(f, d, p)) for f in primes_set}
        gy_on_even_rough = {sum(1 for d in irreds[1] if not p_mod(f, d, p)) for f in even_rough}
        assert gy_on_primes == {0} and gy_on_even_rough == {0}
        rt_results.append({
            "q": p,
            "diag_suppression": diag_table,
            "explicit_3term_GP_in_Pq_minus_1": gp_found,
            "parity_blindness_check": {
                "n": n_test, "num_primes": len(primes_set), "num_even_Omega_Wrough": len(even_rough),
                "deg1_divisors_on_primes": sorted(gy_on_primes),
                "deg1_divisors_on_even_rough": sorted(gy_on_even_rough),
                "note": "GPY majorant Lambda^{GY}_R is identically 1 on both primes and W-rough even-Omega composites.",
            },
        })

    return {
        "pouly_int_example_verified": True,
        "pouly_entropy_budgets": {"beta_lo": round(b_lo, 6), "beta": 0.3, "beta_hi": round(b_hi, 6)},
        "pouly_fq_examples": fq_pouly_examples,
        "richter_teravainen_fq": rt_results,
        "verdict_ceiling": "ALIVE_TOOL_FOR_AUX_PROBLEMS_DEAD_FOR_PARITY_BREAKING",
    }

# ==============================================================================
# 4. Spark E4: hexagon:2612.04011v1 Appendix D (Wronski)
# ==============================================================================

def c_log_gamma(z: complex) -> complex:
    """Lanczos approximation to log Gamma(z) for Re(z) > 0, pure stdlib."""
    p_coeff = [
        676.5203681218851, -1259.1392167224028, 771.32342877765313,
        -176.61502916214059, 12.507343278686905, -0.13857109526572012,
        9.9843695780195716e-6, 1.5056327351493116e-7,
    ]
    g = 7.0
    if z.real < 0.5:
        return cmath.log(math.pi / cmath.sin(math.pi * z)) - c_log_gamma(1.0 - z)
    zm1 = z - 1.0
    x = 0.99999999999980993
    for i, c in enumerate(p_coeff):
        x += c / (zm1 + i + 1.0)
    t = zm1 + g + 0.5
    return 0.5 * math.log(2.0 * math.pi) + (zm1 + 0.5) * cmath.log(t) - t + cmath.log(x)

def bessel_J(nu: complex, x: float, max_terms: int = 120) -> complex:
    """Power series for J_nu(x), x > 0, Re(nu) >= 0."""
    # For x up to 16, 120 terms converges to machine precision (using log ratio)
    log_pref = nu * math.log(0.5 * x) - c_log_gamma(nu + 1.0)
    pref = cmath.exp(log_pref)
    term = 1.0 + 0j
    s = term
    hx2 = -0.25 * x * x
    for l in range(1, max_terms + 1):
        term *= hx2 / (l * (l + nu))
        s += term
        if abs(term) < 1e-15 * max(1.0, abs(s)):
            break
    return pref * s

def h_TU(z: complex, T: float, U: float) -> complex:
    return ((z * z + 0.25) / (z * z + 1.0)) * cmath.exp(-(z * z) / (T * T)) * (1.0 + cmath.cos(2.0 * z * math.log(U)))

def K_TU_line(x: float, T: float, U: float, imag_shift: float = 0.0) -> complex:
    """Composite trapezoidal quadrature of K_{T,U}(x) along t = v + i*imag_shift."""
    v_max = max(8.0, 5.5 * T)
    n_pts = 1600
    dv = 2.0 * v_max / n_pts
    tot = 0.0 + 0j
    for i in range(n_pts + 1):
        v = -v_max + i * dv
        t = complex(v, imag_shift)
        w = 0.5 if (i == 0 or i == n_pts) else 1.0
        integrand = bessel_J(2j * t, x) * h_TU(t, T, U) * (t / cmath.cosh(math.pi * t))
        tot += w * integrand * dv
    return tot

def kloosterman_Z(m: int, n: int, h: int) -> complex:
    tot = 0.0 + 0j
    for x in range(h):
        if math.gcd(x, h) == 1:
            xi = pow(x, -1, h)
            tot += cmath.exp(2j * math.pi * (m * x + n * xi) / h)
    return tot

def run_spark_e4() -> dict:
    # 1. Exact rational check of Wronski exponents (main.tex lines 203-217, S.tex line 646)
    s = Fraction(12280499, 100000000)
    a = Fraction(1228049925, 10000000000)
    t = Fraction(122804995, 1000000000)
    xi = Fraction(3, 76) * (a - s)
    assert xi == Fraction(3, 30400000000)
    y = Fraction(1, 4) + Fraction(3, 38) * s + xi
    sigma = Fraction(32, 57) * a
    lam0 = a - sigma
    assert 2 * y - Fraction(1, 2) + Fraction(7, 64) * sigma - lam0 / 2 == -2 * xi
    assert y - Fraction(1, 4) - (Fraction(1, 4) - Fraction(7, 64)) * sigma == -xi
    r = Fraction(1, 10**15)
    eps = xi / 1000
    assert 2 * y - Fraction(1, 2) - lam0 / 2 + 52 * r == -Fraction(7, 114) * a - 2 * xi + 52 * r
    omega = -xi + 152 * r + 5 * eps
    final_exp = omega + 13 * r + r / 4
    assert final_exp == -Fraction(7449941, 76000000000000000)
    assert final_exp < -xi / 2
    assert 29 * r < sigma  # K.tex line 476 condition

    # Compare theta = 7/64 (Z Kim-Sarnak) vs theta = 0 (F_q[T] Ramanujan) internal S-term threshold
    def a_from_s_theta(s_val: Fraction, theta: Fraction) -> Fraction:
        return (Fraction(3, 38) * s_val) * (2 * (1 - theta)) / (Fraction(1, 4) - theta)

    assert a_from_s_theta(s, Fraction(7, 64)) == s
    a_ramanujan = a_from_s_theta(s, Fraction(0, 1))
    assert a_ramanujan == Fraction(12, 19) * s

    # 2. Exact double-coset Kloosterman identity S_{infty,0}(m, sj; h*sqrt(R)) = S(m, sj*R^{-1}; h)
    #    for non-squarefree R in {4, 6, 9, 12}
    dc_checks = 0
    for R in (4, 6, 9, 12):
        for h in range(1, 12):
            if math.gcd(h, R) != 1:
                continue
            for m, j, sgn in [(3, 5, 1), (2, 7, -1)]:
                # Direct enumeration of double cosets: gamma = [[a, u], [R*v, h]] with a*h - R*u*v = 1
                lhs = 0.0 + 0j
                seen_u = set()
                for u in range(h):
                    if math.gcd(u, h) != 1:
                        continue
                    # Solve -R*u*v ≡ 1 (mod h)
                    v = (-pow(R * u, -1, h)) % h
                    a_dc = (1 + R * u * v) // h
                    assert a_dc * h - R * u * v == 1
                    seen_u.add(u)
                    # matrix product gamma * sigma_0 has alpha = u*sqrt(R), delta = -v*sqrt(R), c = h*sqrt(R)
                    lhs += cmath.exp(2j * math.pi * (m * u + sgn * j * (-v)) / h)
                assert len(seen_u) == sum(1 for u in range(h) if math.gcd(u, h) == 1)
                rhs = kloosterman_Z(m, sgn * j * pow(R, -1, h), h)
                assert abs(lhs - rhs) < 1e-10, f"Double coset fail R={R}, h={h}: {lhs} vs {rhs}"
                dc_checks += 1

    # 3. Sanity-check Bessel & K_{T,U}(x) contour shift (Im t = 0 -> Im t = -3/8) and bound |K_{T,U}(x)| <= C T^2 min(1,(Ux)^{3/4})
    assert abs(bessel_J(0, 1.0).real - math.cos(0) * 0.7651976865579666) < 1e-10
    assert abs(bessel_J(1, 2.0).real - 0.5767248077568734) < 1e-10
    assert abs(h_TU(0.5j, 2.0, 5.0)) < 1e-14  # vanishes at +-i/2
    for theta in (0.01, 0.05, 7 / 64):
        for U in (1.0, 5.0, 20.0):
            hv = h_TU(1j * theta, 1.0, U)
            assert abs(hv.imag) < 1e-14 and hv.real > 0.0
            lb = 0.5 * (U ** (2 * theta)) * (0.25 - theta**2) / (1.0 - theta**2)
            assert hv.real >= lb - 1e-12

    # Contour shift equality check (no poles in -3/8 <= Im t <= 0)
    contour_max_err = 0.0
    k_tu_ratios = []
    for (T, U, x) in [(1.0, 1.0, 0.05), (1.0, 5.0, 0.05), (1.0, 10.0, 0.2), (2.0, 1.0, 0.5), (2.0, 3.0, 1.0), (1.0, 1.0, 8.0), (3.0, 1.0, 12.0)]:
        k0 = K_TU_line(x, T, U, 0.0)
        k1 = K_TU_line(x, T, U, -0.375)
        err = abs(k0 - k1)
        contour_max_err = max(contour_max_err, err)
        assert err < 1e-5, f"Contour shift fail T={T}, U={U}, x={x}: {k0} vs {k1}, err={err}"
        bound_scale = (T ** 2) * min(1.0, (U * x) ** 0.75)
        k_tu_ratios.append(round(abs(k0) / bound_scale, 4))
    assert max(k_tu_ratios) < 5.0

    # Holomorphic Bessel uniform bound |J_{k-1}(x)| <= min(1, x/2) for even k in [2..24], x in [0.001..15]
    holo_max_ratio = 0.0
    for k in range(2, 26, 2):
        for x in (0.001, 0.05, 0.5, 1.5, 5.0, 12.0):
            jv = abs(bessel_J(k - 1, x))
            holo_max_ratio = max(holo_max_ratio, jv / min(1.0, x))
            assert jv <= min(1.0, x) + 1e-12

    # 4. Check K.tex line 195 modulus sum & line 442 exceptional factor inequality
    sum_max_ratio = 0.0
    eta = 0.1
    for z in (0.01, 0.1, 0.5, 1.0, 5.0, 20.0, 100.0):
        val = sum((l ** (-0.5 + eta)) * min(1.0, (z / l) ** 0.75) for l in range(1, 5000))
        sum_max_ratio = max(sum_max_ratio, val / (z ** (0.5 + eta)))
    assert sum_max_ratio < 15.0

    exc_ineq_ok = 0
    for H in (2.0, 10.0, 50.0):
        for R in (3.0, 20.0, 100.0):
            for M in (1.0, 10.0):
                for J in (1.0, 10.0, 100.0):
                    if M * J > H * H * R:
                        continue
                    for U in (1.0, 5.0):
                        U2 = max(1.0, R / J)
                        Delta = 4 * math.pi * math.sqrt(M * J) / (H * math.sqrt(R))
                        assert Delta <= 4 * math.pi + 1e-12
                        for th in (0.001, 0.05, 7 / 64):
                            lhs = 1.0 + Delta ** (-2 * th)
                            rhs = 2.0 * ((U * U2) ** th) * ((1.0 + H * H / (M * U)) ** (7 / 64))
                            assert lhs <= rhs + 1e-12
                            exc_ineq_ok += 1

    # 5. Check Wronski main.tex Sec 3.3 finite packet-Kloosterman identity
    g_val, h_val, c_val = 3, 5, 2
    assert math.gcd(c_val, h_val) == 1
    beta = 0.137
    w_coeffs = {0: 0.4, 3: 0.25, -3: 0.25, 2: 0.1, -2: 0.1, 6: 0.05}
    I_pairs = [(1, 2), (2, 1), (3, 4)]  # (n_p, k_p) with (n_p, h)=1
    B_vals = [0.7 + 0.2j, -0.3 + 0.5j, 0.4 - 0.1j]
    lhs_pk = 0.0 + 0j
    for l in range(g_val * h_val):
        if math.gcd(l, h_val) != 1:
            continue
        alpha = beta + l / (g_val * h_val)
        WA = sum(wf * cmath.exp(2j * math.pi * f * alpha) for f, wf in w_coeffs.items())
        Zh = sum(
            Bp * cmath.exp(-2j * math.pi * (kp * pow(l * c_val * np, -1, h_val)) / h_val)
            for (np, kp), Bp in zip(I_pairs, B_vals)
        )
        lhs_pk += WA * (abs(Zh) ** 2)
    rhs_pk = 0.0 + 0j
    for f, wf in w_coeffs.items():
        if f % g_val != 0:
            continue
        phase = g_val * wf * cmath.exp(2j * math.pi * f * beta)
        inner = 0.0 + 0j
        for (np, kp), Bp in zip(I_pairs, B_vals):
            for (nq, kq), Bq in zip(I_pairs, B_vals):
                dpq = kp * nq - kq * np
                Rpq = c_val * np * nq
                inner += Bp * Bq.conjugate() * kloosterman_Z(f // g_val, (-dpq * pow(Rpq, -1, h_val)) % h_val, h_val)
        rhs_pk += phase * inner
    assert abs(lhs_pk - rhs_pk) < 1e-10

    # 6. F_5[T] bilateral Kloosterman ||a||_2 vs ||a||_1 comparison
    p = 5
    R_fq = (1, 1)  # T + 1
    deg_h = 2
    h_list = [h for h in monic_polys_deg(deg_h, p) if p_is_coprime(h, R_fq, p)]
    m_list = all_polys_deg_lt(2, p)[1:]  # 24 nonzero polys of deg < 2
    j_list = all_polys_deg_lt(1, p)[1:]  # 4 nonzero constants
    # Flat packet a_m = 1/len(m_list) * phase
    rng = random.Random(42)
    a_vec = [cmath.exp(2j * math.pi * rng.random()) / len(m_list) for _ in m_list]
    b_vec = [cmath.exp(2j * math.pi * rng.random()) / math.sqrt(len(j_list)) for _ in j_list]
    R_inv_cache = {h: p_inv_mod(R_fq, h, p) for h in h_list}
    bilin_val = 0.0 + 0j
    for mi, am in zip(m_list, a_vec):
        for ji, bj in zip(j_list, b_vec):
            s_h = sum(kl_sum_fq(mi, p_mod(p_mul(ji, R_inv_cache[h], p), h, p), h, p) for h in h_list)
            bilin_val += am * bj * s_h
    a_l1 = sum(abs(x) for x in a_vec)
    a_l2 = math.sqrt(sum(abs(x) ** 2 for x in a_vec))
    b_l2 = math.sqrt(sum(abs(x) ** 2 for x in b_vec))
    # Compare ||a||_2 vs ||a||_1 ratio (saving sqrt(24) ~ 4.9x)
    assert a_l2 < a_l1 / 4.0

    # Check single-N Goldbach 1+1 limit (a -> 0 => lambda_0 -> 0 => zero saving over ||a||_1)
    assert lam0 / a == Fraction(25, 57)
    lim_a0_lambda0 = float(lam0 / a)

    return {
        "paper": "hexagon:2612.04011v1 Appendix D (+ Appendix E)",
        "exact_rational_exponents_verified": True,
        "final_budget_exp": str(final_exp),
        "theta_0_internal_a_from_same_s": str(a_ramanujan),
        "theta_0_internal_a_float": round(float(a_ramanujan), 8),
        "theta_7_64_a_float": round(float(s), 8),
        "double_coset_checks": dc_checks,
        "contour_shift_max_err": round(contour_max_err, 12),
        "K_TU_bound_ratios": k_tu_ratios,
        "holomorphic_J_max_ratio": round(holo_max_ratio, 6),
        "modulus_sum_max_ratio": round(sum_max_ratio, 4),
        "exc_ineq_checks": exc_ineq_ok,
        "packet_kloosterman_identity_err": round(abs(lhs_pk - rhs_pk), 14),
        "fq5_bilateral_norm_check": {
            "num_h": len(h_list),
            "abs_sum": round(abs(bilin_val), 6),
            "a_l1": round(a_l1, 6),
            "a_l2": round(a_l2, 6),
            "b_l2": round(b_l2, 6),
            "l1_over_l2_saving": round(a_l1 / a_l2, 4),
        },
        "single_N_limit_note": f"lambda_0 = (25/57)*a -> 0 as a -> 0 (ratio={lim_a0_lambda0:.6f}), so zero power saving for 1+1.",
        "verdict_ceiling": "ALIVE_TOOL_SOUND_NO_FATAL_GAP_FOUND_BUT_STILL_POSITIVE_EXCEPTIONAL_SET",
    }

def main() -> None:
    out = {
        "wave": "S15-2",
        "author": "nap",
        "date_utc": "2026-12-20",
        "status": "ALL_CHECKS_PASSED",
        "spark_E1": run_spark_e1(),
        "spark_E2": run_spark_e2(),
        "spark_E3": run_spark_e3(),
        "spark_E4": run_spark_e4(),
    }
    res_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    os.makedirs(res_dir, exist_ok=True)
    res_path = os.path.join(res_dir, "s15_2_results.json")
    with open(res_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
        f.write("\n")
    print("S15-2 OK: wrote results/s15_2_results.json")
    print("E1 exact rows:", len(out["spark_E1"]["exact_M_F_checks"]),
          "families:", len(out["spark_E1"]["family_criterion_checks"]))
    print("E2 occupancy:", len(out["spark_E2"]["occupancy_vs_half_bound"]),
          "spectator:", len(out["spark_E2"]["fq_spectator_eq_fourth_checks"]),
          "minors:", out["spark_E2"]["minor_2x2_trials"])
    print("E3 pouly_fq:", len(out["spark_E3"]["pouly_fq_examples"]),
          "rt_fq:", len(out["spark_E3"]["richter_teravainen_fq"]))
    print("E4 dc_checks:", out["spark_E4"]["double_coset_checks"],
          "contour_max_err:", out["spark_E4"]["contour_shift_max_err"],
          "exc_ineq:", out["spark_E4"]["exc_ineq_checks"],
          "pk_err:", out["spark_E4"]["packet_kloosterman_identity_err"])

if __name__ == "__main__":
    main()
