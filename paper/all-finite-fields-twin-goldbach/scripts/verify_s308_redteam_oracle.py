#!/usr/bin/env python3
"""
S308 Subagent 6 — Ruthless Red-Team & Zero-Float Finite-Field Oracle.

Python 3.14 standard library ONLY.
Strict AST self-audit: zero float literals, zero complex literals, zero `/` true-division,
zero float()/complex() calls.
Dual-run (`normal` vs `--reverse`) produces byte-for-byte identical canonical JSON SHA-256.

Implements 4 independent exact zero-float experiments & red-team audits:
  Experiment 1 (Attack D — Pure-D Step 5, E-Averaged Order-B6 Phase, D -> D + z_D^p, Adversary 1A)
  Experiment 2 (Attack B — S305 Form V Complete a0-Sum in Z[zeta_p] & Exact Schatten-6 of M_{Q0})
  Experiment 3 (Attack C — Exact Weil-GRH Character 4th Moment & S304 Smoothed AP 4th Moment)
  Experiment 4 (Attack A — S306 §B Exact W(C) Weight Audit & Exact Fraction Polytope Ledger)
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path


# ---------------------------------------------------------------------------
# Strict AST zero-float / zero-complex / zero-truediv self-audit
# ---------------------------------------------------------------------------
def ast_zero_float_audit(path: str) -> dict[str, int]:
    src = Path(path).read_text(encoding="utf-8")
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


def f_div(a: Fraction, b: Fraction) -> Fraction:
    assert b != 0
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def dec_str(x: Fraction, places: int = 6) -> str:
    """Exact decimal string rounded half-up using pure integer arithmetic."""
    num, den = x.numerator, x.denominator
    neg = num < 0
    num = -num if neg else num
    scale = 10 ** places
    q, _ = divmod(num * scale * 2 + den, 2 * den)
    ip, fp = divmod(q, scale)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{places}d}"


def sqrt_dec(x: Fraction, places: int = 6) -> str:
    """Exact decimal string of sqrt(x) for x >= 0 using integer isqrt only."""
    assert x >= 0
    num, den = x.numerator, x.denominator
    scale = 10 ** places
    val = math.isqrt((num * scale * scale * 4 + den) // (4 * den))
    while (2 * val + 1) * (2 * val + 1) * den <= 4 * num * scale * scale:
        val += 1
    while val > 0 and (2 * val - 1) * (2 * val - 1) * den > 4 * num * scale * scale:
        val -= 1
    ip, fp = divmod(val, scale)
    return f"{ip}.{fp:0{places}d}"


def cbrt_dec(x: Fraction, places: int = 6) -> str:
    """Exact decimal string of x^(1/3) for x >= 0 using pure integer binary search."""
    assert x >= 0
    num, den = x.numerator, x.denominator
    scale = 10 ** places
    # Find integer v >= 0 minimizing |v / scale - (num/den)^(1/3)|
    target_num = num * (scale ** 3)
    lo, hi = 0, 1
    while (hi ** 3) * den <= target_num:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 3) * den <= target_num:
            lo = mid
        else:
            hi = mid
    # Round half-up: compare (2*lo + 1)^3 * den vs 8 * target_num
    v = lo + 1 if ((2 * lo + 1) ** 3) * den <= 8 * target_num else lo
    ip, fp = divmod(v, scale)
    return f"{ip}.{fp:0{places}d}"


# ---------------------------------------------------------------------------
# Exact Q(sqrt(5)) arithmetic for real norms in Z[zeta_5]
# Element (a, b) represents a + b * sqrt(5), with a, b in Fraction
# ---------------------------------------------------------------------------
def q5_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1])


def q5_sub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (x[0] - y[0], x[1] - y[1])


def q5_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_div(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    den = y[0] * y[0] - 5 * y[1] * y[1]
    assert den != 0
    inv = (f_div(y[0], den), f_div(-y[1], den))
    return q5_mul(x, inv)


def q5_sign(x: tuple[Fraction, Fraction]) -> int:
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    diff = a * a - 5 * b * b
    if a > 0:
        return 1 if diff > 0 else (-1 if diff < 0 else 0)
    return -1 if diff > 0 else (1 if diff < 0 else 0)


def q5_gt(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> bool:
    return q5_sign(q5_sub(x, y)) > 0


def q5_dec(x: tuple[Fraction, Fraction], places: int = 6) -> str:
    """Exact decimal approximation of a + b*sqrt(5) using pure integer isqrt."""
    a, b = x
    if b == 0:
        return dec_str(a, places)
    scale = 10 ** (places + 4)
    # Approximate b*sqrt(5) * scale as integer
    b_neg = b < 0
    ab = -b if b_neg else b
    val_sq_num = 5 * (ab.numerator ** 2) * (scale ** 2)
    val_sq_den = ab.denominator ** 2
    s_b = math.isqrt(val_sq_num // val_sq_den)
    if b_neg:
        s_b = -s_b
    s_a = (a.numerator * scale) // a.denominator
    tot = s_a + s_b
    neg = tot < 0
    tot = -tot if neg else tot
    # Round from places+4 down to places
    q, _ = divmod(tot * 2 + 10000, 20000)
    ip, fp = divmod(q, 10 ** places)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{places}d}"


# ---------------------------------------------------------------------------
# Exact Cyclotomic Ring Z[zeta_p] / (1 + zeta + ... + zeta^{p-1})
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
    if p == 3:
        # a0 + a1*w -> (a0 - a1) - a1*w
        return (a[0] - a[1], -a[1])
    res = [0] * (p - 1)
    res[0] += a[0]
    for k in range(1, p - 1):
        ck = a[k]
        if ck:
            nk = p - k
            if nk < p - 1:
                res[nk] += ck
            else:
                for j in range(p - 1):
                    res[j] -= ck
    return tuple(res)


def cyc_mul(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    if p == 3:
        a0, a1 = a
        b0, b1 = b
        c2 = a1 * b1
        return (a0 * b0 - c2, a0 * b1 + a1 * b0 - c2)
    raw = [0] * p
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    raw[(i + j) % p] += ai * bj
    c_last = raw[p - 1]
    return tuple(raw[k] - c_last for k in range(p - 1))


def cyc_real_q5(a: tuple[int, ...], p: int) -> tuple[Fraction, Fraction]:
    """Convert a real element of Z[zeta_p] (p in {3, 5}) to exact Q(sqrt(5))."""
    if p == 3:
        assert a[1] == 0, f"Not real in Z[zeta_3]: {a}"
        return (F(a[0]), F(0))
    assert p == 5
    # Real elements of Z[zeta_5] have form A + B*(zeta^2 + zeta^3) = (A, 0, B, B)
    # where zeta^2 + zeta^3 = (-1 - sqrt(5)) / 2
    assert a[1] == 0 and a[2] == a[3], f"Not real in Z[zeta_5]: {a}"
    A, B = a[0], a[2]
    return (F(2 * A - B, 2), F(-B, 2))


def cyc_norm_sq_q5(a: tuple[int, ...], p: int) -> tuple[Fraction, Fraction]:
    return cyc_real_q5(cyc_mul(a, cyc_conj(a, p), p), p)


def cyc_is_int(a: tuple[int, ...]) -> int | None:
    if all(a[k] == 0 for k in range(1, len(a))):
        return a[0]
    return None


# ---------------------------------------------------------------------------
# Exact Polynomial Arithmetic over F_p[T] (tuples low-to-high, trimmed)
# ---------------------------------------------------------------------------
def p_trim(a: list[int] | tuple[int, ...], p: int) -> tuple[int, ...]:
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


def p_deriv(a: tuple[int, ...], p: int) -> tuple[int, ...]:
    if len(a) <= 1:
        return ()
    return p_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def p_wronskian(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    """W(a, b) = a * b' - a' * b."""
    return p_sub(p_mul(a, p_deriv(b, p), p), p_mul(p_deriv(a, p), b, p), p)


def p_pow_p(a: tuple[int, ...], p: int) -> tuple[int, ...]:
    """a(T)^p = sum a_i T^{p*i} over F_p[T]."""
    if not a:
        return ()
    out = [0] * (p * (len(a) - 1) + 1)
    for i, ai in enumerate(a):
        out[p * i] = ai
    return p_trim(out, p)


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


def p_powmod(base: tuple[int, ...], exp: int, mod: tuple[int, ...], p: int) -> tuple[int, ...]:
    res = (1,)
    b = p_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = p_mod(p_mul(res, b, p), mod, p)
        b = p_mod(p_mul(b, b, p), mod, p)
        e >>= 1
    return res


def p_res_inf(num: tuple[int, ...], den: tuple[int, ...], p: int) -> int:
    """Exact coefficient of T^{-1} in num(T)/den(T) in F_p((T^{-1}))."""
    rem = p_mod(num, den, p)
    dd = p_deg(den)
    if p_deg(rem) < dd - 1:
        return 0
    return (rem[dd - 1] * pow(den[-1], p - 2, p)) % p


def p_coeff(a: tuple[int, ...], k: int) -> int:
    return a[k] if 0 <= k < len(a) else 0


def p_all_V(d: int, p: int) -> list[tuple[int, ...]]:
    if d <= 0:
        return [()]
    return [p_trim(c, p) for c in product(range(p), repeat=d)]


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
    xk = x
    for _k in range(1, d // 2 + 1):
        xk = p_powmod(xk, p, f, p)
        if p_gcd(p_sub(xk, x, p), f, p) != (1,):
            return False
    return True


def p_is_sqf(f: tuple[int, ...], p: int) -> bool:
    if not f:
        return False
    if p_deg(f) == 0:
        return True
    df = p_deriv(f, p)
    if not df:
        return False
    return p_gcd(f, df, p) == (1,)


def p_all_P(d: int, p: int) -> list[tuple[int, ...]]:
    return [f for f in p_all_M(d, p) if p_is_irred(f, p)]


_SMALL_IRRED_CACHE: dict[tuple[int, int], list[tuple[int, ...]]] = {}


def _get_small_irreds(d_s: int, p: int) -> list[tuple[int, ...]]:
    key = (d_s, p)
    if key not in _SMALL_IRRED_CACHE:
        res: list[tuple[int, ...]] = []
        for d in range(1, d_s + 1):
            res.extend(sorted(p_all_P(d, p)))
        _SMALL_IRRED_CACHE[key] = res
    return _SMALL_IRRED_CACHE[key]


def p_is_smooth(f: tuple[int, ...], d_s: int, p: int) -> bool:
    """Exact d_s-smoothness test: fast trial division by small irreds (d_s<=2, p<=5) or Frobenius-DDF."""
    if not f:
        return False
    if len(f) - 1 <= d_s:
        return True
    cur = f
    if d_s <= 2 and p <= 5:
        # Fast exact linear root stripping via Horner + synthetic division
        for a in range(p):
            # Evaluate cur(a) mod p
            while len(cur) - 1 > d_s:
                val = 0
                for c in reversed(cur):
                    val = (val * a + c) % p
                if val != 0:
                    break
                # Synthetic division by (T - a)
                deg = len(cur) - 1
                q = [0] * deg
                acc = cur[deg]
                q[deg - 1] = acc
                for i in range(deg - 2, -1, -1):
                    acc = (cur[i + 1] + acc * a) % p
                    q[i] = acc
                cur = tuple(q)
            if len(cur) - 1 <= d_s:
                return True
        if d_s == 1:
            return len(cur) - 1 <= 1
        # Now strip quadratic irreducibles (3 for p=3, 10 for p=5)
        for qpoly in _get_small_irreds(2, p):
            if len(qpoly) != 3:
                continue
            q0, q1 = qpoly[0], qpoly[1]
            while len(cur) - 1 > 2:
                # Fast exact division by monic T^2 + q1*T + q0
                deg = len(cur) - 1
                rem = list(cur)
                quo = [0] * (deg - 1)
                for i in range(deg - 2, -1, -1):
                    c = rem[i + 2]
                    if c:
                        quo[i] = c
                        rem[i + 1] = (rem[i + 1] - c * q1) % p
                        rem[i] = (rem[i] - c * q0) % p
                if rem[0] != 0 or rem[1] != 0:
                    break
                cur = tuple(quo)
            if len(cur) - 1 <= 2:
                return True
        return len(cur) - 1 <= 2
    x = (0, 1)
    for k in range(1, d_s + 1):
        if p_deg(cur) <= d_s:
            return True
        xk = p_powmod(x, p ** k, cur, p)
        g = p_gcd(p_sub(xk, x, p), cur, p)
        while p_deg(g) > 0:
            cur, rem = p_divmod(cur, g, p)
            assert not rem
            if p_deg(cur) <= d_s:
                return True
            g = p_gcd(g, cur, p)
    return p_deg(cur) == 0


def p_factor_deg_multiset(f: tuple[int, ...], p: int) -> list[int]:
    """Exact sorted list of irreducible factor degrees (with multiplicity) via DDF + p-th root."""
    assert f
    cur = f
    degs: list[int] = []
    # Make monic
    inv_lc = pow(cur[-1], p - 2, p)
    cur = tuple((c * inv_lc) % p for c in cur)
    x = (0, 1)
    d = 1
    while p_deg(cur) > 0:
        df = p_deriv(cur, p)
        if not df:
            # cur is a pure p-th power
            root = tuple(cur[i] for i in range(0, len(cur), p))
            sub = p_factor_deg_multiset(root, p)
            degs.extend(sub * p)
            break
        # Separate squarefree part via Yun/DDF
        if d * 2 > p_deg(cur):
            # If cur is squarefree, it must be irreducible; else check gcd(cur, cur')
            g_sq = p_gcd(cur, df, p)
            if p_deg(g_sq) == 0:
                degs.append(p_deg(cur))
                break
            sqf_part, rem = p_divmod(cur, g_sq, p)
            assert not rem
            degs.extend(p_factor_deg_multiset(sqf_part, p))
            degs.extend(p_factor_deg_multiset(g_sq, p))
            break
        xk = p_powmod(x, p ** d, cur, p)
        g = p_gcd(p_sub(xk, x, p), cur, p)
        while p_deg(g) > 0:
            # g is product of distinct irreducibles of degree d
            cnt = p_deg(g) // d
            assert p_deg(g) % d == 0
            degs.extend([d] * cnt)
            cur, rem = p_divmod(cur, g, p)
            assert not rem
            g = p_gcd(g, cur, p)
        d += 1
    degs.sort()
    return degs


def p_cartier_zero_check(K: tuple[int, ...], B: tuple[int, ...], p: int) -> bool:
    """Exact check of Car(K / B^2) == 0 in F_p[T], i.e. B^2 | K_odd? Wait:
    Car(K / B^2) = Car(K * B^{p-2} / B^p) = Car(K * B^{p-2}) / B == 0 iff Car(K * B^{p-2}) == 0!
    """
    bp2 = (1,)
    for _ in range(p - 2):
        bp2 = p_mul(bp2, B, p)
    prod = p_mul(K, bp2, p)
    # Car(sum c_j T^j) = sum c_{p*i + p - 1} T^i over F_p
    for j in range(p - 1, len(prod), p):
        if prod[j] != 0:
            return False
    return True


def p_poly_str(a: tuple[int, ...]) -> str:
    if not a:
        return "0"
    terms = []
    for i in range(len(a) - 1, -1, -1):
        c = a[i]
        if not c:
            continue
        if i == 0:
            terms.append(str(c))
        elif i == 1:
            terms.append("T" if c == 1 else f"{c}T")
        else:
            terms.append(f"T^{i}" if c == 1 else f"{c}T^{i}")
    return "+".join(terms)


# ===========================================================================
# EXPERIMENT 1: Attack D — Pure-D Step 5, E-Averaged Order-B6, D+z_D^p, Adv 1A
# ===========================================================================
def pure_d_step5_for_E(
    E: tuple[int, ...],
    Ds: list[tuple[int, ...]],
    m: int,
    d_s: int,
    p: int,
    rev: bool,
    verify_orbit: bool = False,
) -> dict:
    """Exact Fraction Step-5 variance decomposition for Pure D at fixed irreducible E.
    Uses exact canonical D*z^p-orbit reduction when m > s (fiber size exactly p^{c0}).
    """
    v = p_deg(E)
    units = [u for u in p_all_V(v, p) if u]
    N_U = len(units)
    assert N_U == (p ** v) - 1
    M_D = len(Ds)
    q_m = p ** m
    s = p_deg(Ds[0])
    # Monic C of degree v + m with C == zeta mod E: C = T^{v+m} + (zeta - T^{v+m} mod E) + E * x, x in V_m.
    # Under x -> x + D * z^p (z in V_{c0}, c0 = ceil((m - s)/p) when m > s),
    # W(E*D, C) is identically invariant, and setting x_{s + p*j} = 0 (0 <= j < c0) picks
    # a 100% exact bijection with orbits (every orbit has exact size p^{c0})!
    c0 = (m - s + p - 1) // p if m > s else 0
    zero_pos = {s + p * j for j in range(c0)}
    free_pos = [i for i in range(m) if i not in zero_pos]
    fiber_sz = p ** c0
    assert len(free_pos) == m - c0

    # Precompute base polynomials C0(zeta) = T^{v+m} + (zeta - T^{v+m} mod E)
    T_top = (0,) * (v + m) + (1,)
    T_top_mod = p_mod(T_top, E, p)
    C0_list = [p_add(T_top, p_sub(u, T_top_mod, p), p) for u in units]
    # Precompute E * x for all canonical orbit representatives x
    Ex_reps = []
    for vals in product(range(p), repeat=len(free_pos)):
        x_arr = [0] * m
        for pos, val in zip(free_pos, vals):
            x_arr[pos] = val
        Ex_reps.append(p_mul(E, p_trim(x_arr, p), p))
    if rev:
        Ds = list(reversed(Ds))
        Ex_reps = list(reversed(Ex_reps))

    counts_per_D: list[list[int]] = []
    for D in Ds:
        B = p_mul(E, D, p)
        cnts = [0] * N_U
        for uidx, C0 in enumerate(C0_list):
            c_hit = 0
            for Ex in Ex_reps:
                C = p_add(C0, Ex, p)
                K = p_wronskian(B, C, p)
                if K and p_is_smooth(K, d_s, p):
                    c_hit += 1
            cnts[uidx] = c_hit * fiber_sz
        if verify_orbit and c0 > 0:
            # Independent unreduced check on first D
            Cs_full = [C for C in p_all_M(v + m, p) if p_mod(C, E, p)]
            u_to_i = {u: i for i, u in enumerate(units)}
            cnts_ref = [0] * N_U
            for C in Cs_full:
                K = p_wronskian(B, C, p)
                if K and p_is_smooth(K, d_s, p):
                    cnts_ref[u_to_i[p_mod(C, E, p)]] += 1
            assert cnts == cnts_ref, "Orbit reduction mismatch!"
            verify_orbit = False
        counts_per_D.append(cnts)

    # Exact means and variances over zeta in G_E
    # p(D, zeta) = cnts[zeta] / q^m
    # mean_D = sum_zeta cnts[zeta] / (N_U * q^m)
    tot_all = sum(sum(row) for row in counts_per_D)
    mu = F(tot_all, M_D * N_U * q_m)

    # V_single = E_D Var_zeta(p(D, zeta))
    v_single_sum = F(0)
    for row in counts_per_D:
        s1 = sum(row)
        s2 = sum(c * c for c in row)
        # Var_zeta = s2/(N_U * q_m^2) - s1^2/(N_U^2 * q_m^2)
        var_d = F(s2 * N_U - s1 * s1, (N_U * N_U) * (q_m * q_m))
        v_single_sum += var_d
    V_single = f_div(v_single_sum, F(M_D))

    # V_avg = Var_zeta(E_D p(D, zeta))
    bar_cnts = [sum(counts_per_D[di][u] for di in range(M_D)) for u in range(N_U)]
    b1 = sum(bar_cnts)
    b2 = sum(c * c for c in bar_cnts)
    V_avg = F(b2 * N_U - b1 * b1, (N_U * N_U) * (M_D * M_D) * (q_m * q_m))

    # Exact identity: V_avg = (1/M) V_single + ((M-1)/M) C_off
    C_off = f_div(F(M_D) * V_avg - V_single, F(M_D - 1)) if M_D > 1 else F(0)
    assert F(M_D) * V_avg == V_single + F(M_D - 1) * C_off

    red = f_div(V_single, V_avg) if V_avg > 0 else F(0)
    coff_ratio = f_div(C_off, V_single) if V_single > 0 else F(0)
    return {
        "mu": mu,
        "V_single": V_single,
        "V_avg": V_avg,
        "C_off": C_off,
        "red": red,
        "coff_ratio": coff_ratio,
    }


def run_exp1_pure_d_and_order_b6(rev: bool) -> dict:
    # Self-audit p_is_smooth against full p_factor_deg_multiset on 200 polynomials over F_3 and F_5
    smooth_audit = 0
    for p in (3, 5):
        for d in (5, 6):
            polys = p_all_M(d, p)[:50]
            if rev:
                polys = list(reversed(polys))
            for f in polys:
                degs = p_factor_deg_multiset(f, p)
                assert sum(degs) == d
                for d_s in (2, 3):
                    assert p_is_smooth(f, d_s, p) == all(x <= d_s for x in degs)
                    smooth_audit += 1

    # (1a-i) Fixed-E vs E-averaged Step-5 variance for Pure D
    e_configs = [
        # (name, p, v, s, m, d_s, max_E)
        ("F3_v3_s1_m3_ds2", 3, 3, 1, 3, 2, 8),   # ALL 8 irreducibles of deg 3
        ("F3_v3_s2_m3_ds2", 3, 3, 2, 3, 2, 8),   # ALL 8 irreducibles of deg 3
        ("F3_v4_s1_m3_ds2", 3, 4, 1, 3, 2, 6),   # 6 sorted irreducibles of deg 4 (|G_E|=80)
        ("F3_v4_s2_m3_ds2", 3, 4, 2, 3, 2, 6),   # 6 sorted irreducibles of deg 4 (|G_E|=80)
        ("F5_v2_s1_m3_ds2", 5, 2, 1, 3, 2, 10),  # ALL 10 irreducibles of deg 2
        ("F5_v2_s2_m3_ds2", 5, 2, 2, 3, 2, 10),  # ALL 10 irreducibles of deg 2
        ("F5_v3_s1_m2_ds2", 5, 3, 1, 2, 2, 8),   # 8 sorted irreducibles of deg 3 (|G_E|=124)
        ("F5_v3_s2_m3_ds2", 5, 3, 2, 3, 2, 4),   # 4 sorted irreducibles of deg 3 (|G_E|=124)
    ]
    if rev:
        e_configs = list(reversed(e_configs))

    step5_summary = {}
    for name, p, v, s, m, d_s, max_E in e_configs:
        Es_all = sorted(p_all_P(v, p))[:max_E]
        Ds_all = sorted([D for D in p_all_M(s, p) if p_is_sqf(D, p)])
        if rev:
            Es_all = list(reversed(Es_all))
        per_E = []
        for idx_E, E in enumerate(Es_all):
            Ds_ok = [D for D in Ds_all if p_gcd(D, E, p) == (1,)]
            st = pure_d_step5_for_E(
                E, Ds_ok, m, d_s, p, rev,
                verify_orbit=(name in ("F3_v3_s1_m3_ds2", "F5_v2_s1_m3_ds2") and idx_E == 0),
            )
            per_E.append((E, len(Ds_ok), st))
        nE = len(per_E)
        avg_V_single = f_div(sum((x[2]["V_single"] for x in per_E), F(0)), F(nE))
        avg_V_avg = f_div(sum((x[2]["V_avg"] for x in per_E), F(0)), F(nE))
        avg_C_off = f_div(sum((x[2]["C_off"] for x in per_E), F(0)), F(nE))
        avg_mu = f_div(sum((x[2]["mu"] for x in per_E), F(0)), F(nE))
        e_avg_red = f_div(avg_V_single, avg_V_avg) if avg_V_avg > 0 else F(0)
        e_avg_coff_ratio = f_div(avg_C_off, avg_V_single) if avg_V_single > 0 else F(0)
        min_red = min(x[2]["red"] for x in per_E)
        max_red = max(x[2]["red"] for x in per_E)
        min_coff = min(x[2]["coff_ratio"] for x in per_E)
        max_coff = max(x[2]["coff_ratio"] for x in per_E)
        step5_summary[name] = {
            "p": p, "v": v, "s": s, "m": m, "d_s": d_s,
            "n_E": nE, "M_D": per_E[0][1], "N_U": (p ** v) - 1,
            "E_avg_mu_dec": dec_str(avg_mu, 6),
            "E_avg_V_single": frac_str(avg_V_single),
            "E_avg_V_avg": frac_str(avg_V_avg),
            "E_avg_red_dec": dec_str(e_avg_red, 4),
            "fixed_E_red_range": [dec_str(min_red, 4), dec_str(max_red, 4)],
            "E_avg_Coff_over_V1_dec": dec_str(e_avg_coff_ratio, 6),
            "fixed_E_Coff_over_V1_range": [dec_str(min_coff, 6), dec_str(max_coff, 6)],
        }

    # (1a-ii) Order-B6 Off-Diagonal p-Group Phase & Exact Z[zeta_p] Cancellation Audit
    # Part A: Pure E-averaged phase sum Phi_v(delta) = sum_{E in P_v} e_E(-delta * E''/E')
    phase_configs = [
        ("F3_v3_irred", 3, 3, True),
        ("F3_v4_irred", 3, 4, True),
        ("F3_v3_sqf",   3, 3, False),
        ("F5_v2_irred", 5, 2, True),
        ("F5_v3_irred", 5, 3, True),
        ("F5_v2_sqf",   5, 2, False),
    ]
    if rev:
        phase_configs = list(reversed(phase_configs))
    b6_pure_phase = {}
    for name, p, v, only_irred in phase_configs:
        Es = sorted(p_all_P(v, p) if only_irred else [f for f in p_all_M(v, p) if p_is_sqf(f, p)])
        deltas = [d for d in p_all_V(v, p) if d]
        if rev:
            Es = list(reversed(Es))
            deltas = list(reversed(deltas))
        # Precompute E''/E' mod E for each E
        e_ratio = []
        zero_e2_cnt = 0
        for E in Es:
            E1 = p_deriv(E, p)
            E2 = p_deriv(E1, p)
            if not E2:
                zero_e2_cnt += 1
            inv_E1 = p_invmod(E1, E, p)
            assert inv_E1 is not None
            r = p_mod(p_mul(p_neg(E2, p), inv_E1, p), E, p)
            e_ratio.append((E, r))
        nE = len(Es)
        sum_norm_sq = (F(0), F(0))
        max_norm_sq = (F(0), F(0))
        zero_phase_deltas = 0
        for delta in deltas:
            acc = cyc_zero(p)
            for E, r in e_ratio:
                e = p_res_inf(p_mul(delta, r, p), E, p)
                acc = cyc_add(acc, cyc_unit(e, p))
            nsq = cyc_norm_sq_q5(acc, p)
            sum_norm_sq = q5_add(sum_norm_sq, nsq)
            if q5_gt(nsq, max_norm_sq):
                max_norm_sq = nsq
            if nsq == (F(nE * nE), F(0)):
                zero_phase_deltas += 1
        # Galois invariance over delta -> c*delta guarantees sum_norm_sq is pure rational!
        assert sum_norm_sq[1] == 0
        mean_norm_sq = f_div(sum_norm_sq[0], F(len(deltas)))
        # Random phase baseline has E[|sum|^2] = nE, so ratio mean_norm_sq / nE ~ 1 if random, ~ nE if coherent
        rms_over_sqrtE = sqrt_dec(f_div(mean_norm_sq, F(nE)), 4)
        rms_over_E = sqrt_dec(f_div(mean_norm_sq, F(nE * nE)), 4)
        b6_pure_phase[name] = {
            "p": p, "v": v, "n_E": nE, "n_deltas": len(deltas),
            "E_with_E2_eq_0": zero_e2_cnt,
            "deltas_with_max_coherence": zero_phase_deltas,
            "mean_abs_sq": frac_str(mean_norm_sq),
            "rms_over_sqrt_nE": rms_over_sqrtE,
            "rms_over_nE": rms_over_E,
            "max_abs_sq_dec": q5_dec(max_norm_sq, 4),
        }

    # Part B: FULL Order-B6 beta=0 exact Z[zeta_p] decomposition T_total = T_diag + T_off vs T_off_abs
    # AND E-averaged cancellation across E in P_v!
    b6_full_configs = [
        ("F3_v3_s1_kdeg6_ds2", 3, 3, 1, 6, 2),
        ("F3_v3_s2_kdeg6_ds2", 3, 3, 2, 6, 2),
        ("F5_v2_s1_kdeg5_ds2", 5, 2, 1, 5, 2),
        ("F5_v2_s2_kdeg5_ds2", 5, 2, 2, 5, 2),
    ]
    if rev:
        b6_full_configs = list(reversed(b6_full_configs))
    b6_full_audit = {}
    for name, p, v, s, kdeg, d_s in b6_full_configs:
        Es = sorted(p_all_P(v, p))
        Ds_all = sorted([D for D in p_all_M(s, p) if p_is_sqf(D, p)])
        Ks_smooth = [K for K in p_all_M(kdeg, p) if p_is_smooth(K, d_s, p)]
        a_list = p_all_V(v, p)
        nA = len(a_list)
        assert nA == p ** v
        if rev:
            Es = list(reversed(Es))
            a_list = list(reversed(a_list))

        tot_T_total = F(0)
        tot_T_diag = F(0)
        tot_T_off = F(0)
        tot_T_off_abs_sum = (F(0), F(0))
        # Track per-delta sum over E: sum_E T_off(delta; E) vs sum_E |T_off(delta; E)|
        per_delta_E_sum: dict[tuple[int, ...], tuple[int, ...]] = {d: cyc_zero(p) for d in a_list if d}
        per_delta_E_abs_sq_sum: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {
            d: (F(0), F(0)) for d in a_list if d
        }
        # Note: use |T_off(delta; E)|^2 sum for zero-sqrt exact comparison, and exact L1 via sqrt at end
        nE = len(Es)
        for E in Es:
            units = [u for u in p_all_V(v, p) if u]
            N_U = len(units)
            u_to_idx = {u: idx for idx, u in enumerate(units)}
            E1 = p_deriv(E, p)
            E2 = p_deriv(E1, p)
            inv_E1 = p_invmod(E1, E, p)
            assert inv_E1 is not None
            e_shift = p_mod(p_mul(E2, inv_E1, p), E, p)  # E''/E' mod E
            neg_E1 = p_neg(E1, p)
            inv_neg_E1 = p_invmod(neg_E1, E, p)
            assert inv_neg_E1 is not None

            Ds_ok = [D for D in Ds_all if p_gcd(D, E, p) == (1,)]
            M_D = len(Ds_ok)
            # Precompute for each D: D_mod_E, inv_D_mod_E, -2*D'/D mod E
            D_info = []
            for D in Ds_ok:
                Dm = p_mod(D, E, p)
                invD = p_invmod(Dm, E, p)
                assert invD is not None
                ld = p_mod(p_mul(p_deriv(D, p), invD, p), E, p)
                m2ld = p_mod(p_mul(((-2) % p,), ld, p), E, p)
                D_info.append((Dm, invD, m2ld))

            # Precompute for each smooth K coprime to E: (K mod E, K'/K mod E)
            # Group by (K mod E, K'/K mod E) to make both direct & Fourier exact and fast!
            K_bins: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = defaultdict(int)
            K_by_mod: dict[int, list[tuple[tuple[int, ...], int]]] = defaultdict(list)
            for K in Ks_smooth:
                Km = p_mod(K, E, p)
                if not Km:
                    continue
                invK = p_invmod(Km, E, p)
                assert invK is not None
                lk = p_mod(p_mul(p_deriv(K, p), invK, p), E, p)
                K_bins[(Km, lk)] += 1
            for (Km, lk), cnt in K_bins.items():
                K_by_mod[u_to_idx[Km]].append((lk, cnt))

            # Direct physical-space beta=0 count: for each zeta in G_E,
            # P_phys(zeta) = sum_D #{K smooth : K == -E'*D*zeta mod E and K'/K == E''/E' + 2*D'/D mod E}
            phys_cnt = [0] * N_U
            for Dm, _invD, m2ld in D_info:
                target_lk = p_sub(e_shift, m2ld, p)  # E''/E' + 2 D'/D mod E
                # Wait: m2ld = -2 D'/D, so e_shift - m2ld = E''/E' + 2 D'/D!
                c_factor = p_mod(p_mul(neg_E1, Dm, p), E, p)
                for z_idx, z in enumerate(units):
                    Km = p_mod(p_mul(c_factor, z, p), E, p)
                    phys_cnt[z_idx] += K_bins.get((Km, target_lk), 0)
            s1 = sum(phys_cnt)
            s2 = sum(c * c for c in phys_cnt)
            # Normalized by (M_D * q^kdeg)^2: wait, work in unnormalized integer counts then divide!
            # Exact variance over zeta of unnormalized phys_cnt: (s2*N_U - s1^2) / N_U^2
            # By Fourier over a in V_v: phys_cnt(zeta) = (1/q^v) sum_a e_E(-a E''/E') F_a(zeta)
            # where F_a(zeta) = sum_D e_E(-2 a D'/D) sum_{K == -E' D zeta mod E} e_E(a K'/K)
            # So q^{2v} Var_zeta(phys_cnt) = sum_{a1, a2} e_E(-(a1-a2) E''/E') Cov_zeta(F_{a1}, F_{a2})!
            F_mat: list[list[tuple[int, ...]]] = []
            F_sum: list[tuple[int, ...]] = []
            for a in a_list:
                # Precompute K-sum per Km_idx: sum_{K == Km} e_E(a K'/K)
                k_a = [cyc_zero(p)] * N_U
                for km_idx, lst in K_by_mod.items():
                    acc = cyc_zero(p)
                    for lk, cnt in lst:
                        e = p_res_inf(p_mul(a, lk, p), E, p)
                        acc = cyc_add(acc, cyc_scale(cyc_unit(e, p), cnt))
                    k_a[km_idx] = acc
                # Convolve with D
                row = [cyc_zero(p)] * N_U
                for Dm, _invD, m2ld in D_info:
                    eD = p_res_inf(p_mul(a, m2ld, p), E, p)
                    c_factor = p_mod(p_mul(neg_E1, Dm, p), E, p)
                    uD = cyc_unit(eD, p)
                    for z_idx, z in enumerate(units):
                        km_idx = u_to_idx[p_mod(p_mul(c_factor, z, p), E, p)]
                        if k_a[km_idx] != cyc_zero(p):
                            row[z_idx] = cyc_add(row[z_idx], cyc_mul(uD, k_a[km_idx], p))
                s_row = cyc_zero(p)
                for val in row:
                    s_row = cyc_add(s_row, val)
                F_mat.append(row)
                F_sum.append(s_row)

            # Exact Parseval cross-check: N_U^2 * q^{2v} * Var(phys_cnt) == sum_{a1,a2} phase * (N_U * <F_a1, F_a2> - sum1 * conj(sum2))
            lhs_int = (s2 * N_U - s1 * s1) * (nA * nA)
            rhs_cyc = cyc_zero(p)
            diag_cyc = cyc_zero(p)
            off_cyc = cyc_zero(p)
            off_abs_sq_acc = (F(0), F(0))
            per_delta_this_E: dict[tuple[int, ...], tuple[int, ...]] = {d: cyc_zero(p) for d in a_list if d}
            for i1, a1 in enumerate(a_list):
                r1 = F_mat[i1]
                s1_a = F_sum[i1]
                for i2, a2 in enumerate(a_list):
                    r2 = F_mat[i2]
                    s2_a = F_sum[i2]
                    ip = cyc_zero(p)
                    for z_idx in range(N_U):
                        if r1[z_idx] != cyc_zero(p) and r2[z_idx] != cyc_zero(p):
                            ip = cyc_add(ip, cyc_mul(r1[z_idx], cyc_conj(r2[z_idx], p), p))
                    cov_num = cyc_sub(cyc_scale(ip, N_U), cyc_mul(s1_a, cyc_conj(s2_a, p), p))
                    delta = p_sub(a1, a2, p)
                    e_ph = p_res_inf(p_mul(p_neg(delta, p), e_shift, p), E, p)
                    term = cyc_mul(cyc_unit(e_ph, p), cov_num, p)
                    rhs_cyc = cyc_add(rhs_cyc, term)
                    if i1 == i2:
                        diag_cyc = cyc_add(diag_cyc, term)
                    else:
                        off_cyc = cyc_add(off_cyc, term)
                        per_delta_this_E[delta] = cyc_add(per_delta_this_E[delta], term)
                        # Accumulate exact |term|^2 for Cauchy-Schwarz / L2 comparison
                        off_abs_sq_acc = q5_add(off_abs_sq_acc, cyc_norm_sq_q5(term, p))

            assert cyc_is_int(rhs_cyc) == lhs_int, f"Order-B6 identity mismatch: {rhs_cyc} vs {lhs_int}"
            diag_int = cyc_is_int(diag_cyc)
            off_int = cyc_is_int(off_cyc)
            assert diag_int is not None and off_int is not None
            assert diag_int + off_int == lhs_int

            denom_norm = (N_U * N_U) * (nA * nA) * (M_D * M_D) * (p ** (2 * kdeg))
            tot_T_total += F(lhs_int, denom_norm)
            tot_T_diag += F(diag_int, denom_norm)
            tot_T_off += F(off_int, denom_norm)
            tot_T_off_abs_sum = q5_add(tot_T_off_abs_sum, (F(0), F(0)))  # tracked below via delta-slices
            for delta, val in per_delta_this_E.items():
                per_delta_E_sum[delta] = cyc_add(per_delta_E_sum[delta], val)
                per_delta_E_abs_sq_sum[delta] = q5_add(
                    per_delta_E_abs_sq_sum[delta], cyc_norm_sq_q5(val, p)
                )

        # Compute exact L2 cancellation ratio across E for fixed delta:
        # E_cancel_ratio_sq = (sum_delta |sum_E T_off(delta; E)|^2) / (sum_delta sum_E |T_off(delta; E)|^2)
        # Note: if E-phases are independent random across nE values of E, ratio ~ 1.0!
        # If E-terms are coherent (all same sign), ratio ~ nE!
        # If E-averaging gives EXTRA super-random cancellation, ratio < 1.0!
        num_e_cancel = (F(0), F(0))
        den_e_cancel = (F(0), F(0))
        for delta, sval in per_delta_E_sum.items():
            num_e_cancel = q5_add(num_e_cancel, cyc_norm_sq_q5(sval, p))
            den_e_cancel = q5_add(den_e_cancel, per_delta_E_abs_sq_sum[delta])
        assert num_e_cancel[1] == 0 and den_e_cancel[1] == 0
        e_cancel_ratio_sq = f_div(num_e_cancel[0], den_e_cancel[0]) if den_e_cancel[0] > 0 else F(0)
        b6_full_audit[name] = {
            "p": p, "v": v, "s": s, "kdeg": kdeg, "d_s": d_s, "n_E": nE,
            "E_avg_T_total_dec": dec_str(f_div(tot_T_total, F(nE)), 8),
            "E_avg_T_diag_dec": dec_str(f_div(tot_T_diag, F(nE)), 8),
            "E_avg_T_off_dec": dec_str(f_div(tot_T_off, F(nE)), 8),
            "T_total_over_T_diag_dec": dec_str(f_div(tot_T_total, tot_T_diag), 6),
            "T_off_over_T_diag_dec": dec_str(f_div(tot_T_off, tot_T_diag), 6),
            "E_coherence_ratio_L2_sq": dec_str(e_cancel_ratio_sq, 4),
            "E_coherence_benchmark_random": "1.0000",
            "E_coherence_benchmark_coherent": f"{nE}.0000",
        }

    # (1b) Test the D -> D + z_D^p shift (exact algebra + smoothness preservation + Cartier break)
    shift_tests = [
        ("F3_v3_s4_zdeg1", 3, 3, 4, 3, 2, 2),  # z_D in V_2 (deg <= 1, z_D^3 deg <= 3 < s=4!)
        ("F3_v3_s2_zdeg0", 3, 3, 2, 3, 2, 1),  # z_D in V_1 (const shift)
        ("F5_v2_s2_zdeg0", 5, 2, 2, 3, 2, 1),  # z_D in V_1 (const shift)
    ]
    if rev:
        shift_tests = list(reversed(shift_tests))
    shift_audit = {}
    for name, p, v, s, m, d_s, z_dim in shift_tests:
        E = sorted(p_all_P(v, p))[0]
        # Take a deterministic non-p-power monic D of degree s coprime to E
        Ds_cand = [D for D in p_all_M(s, p) if p_is_sqf(D, p) and p_gcd(D, E, p) == (1,)]
        D0 = Ds_cand[0]
        z_list = [z for z in p_all_V(z_dim, p) if z]
        Cs = [C for C in p_all_M(v + m, p) if p_mod(C, E, p)][:120]
        if rev:
            z_list = list(reversed(z_list))
            Cs = list(reversed(Cs))

        alg_checks = 0
        cartier_preserved = 0
        logderiv_preserved = 0
        base_smooth = 0
        both_smooth = 0
        shifted_smooth = 0
        total_pairs = 0
        for z in z_list:
            zp = p_pow_p(z, p)
            D1 = p_add(D0, zp, p)
            assert p_deriv(D1, p) == p_deriv(D0, p)
            B0 = p_mul(E, D0, p)
            B1 = p_mul(E, D1, p)
            # Check D1'/D1 mod E vs D0'/D0 mod E
            if p_gcd(D1, E, p) == (1,):
                ld0 = p_mod(p_mul(p_deriv(D0, p), p_invmod(D0, E, p), p), E, p)
                ld1 = p_mod(p_mul(p_deriv(D1, p), p_invmod(D1, E, p), p), E, p)
                if ld0 == ld1:
                    logderiv_preserved += 1
            for C in Cs:
                K0 = p_wronskian(B0, C, p)
                K1 = p_wronskian(B1, C, p)
                K_expected = p_add(K0, p_mul(zp, p_wronskian(E, C, p), p), p)
                assert K1 == K_expected
                alg_checks += 1
                # Does K0 still lie in Car( . / B1^2 ) == 0?
                if p_cartier_zero_check(K0, B1, p):
                    cartier_preserved += 1
                sm0 = bool(K0 and p_is_smooth(K0, d_s, p))
                sm1 = bool(K1 and p_is_smooth(K1, d_s, p))
                total_pairs += 1
                if sm0:
                    base_smooth += 1
                if sm1:
                    shifted_smooth += 1
                if sm0 and sm1:
                    both_smooth += 1

        p_sm0 = F(base_smooth, total_pairs)
        p_sm1 = F(shifted_smooth, total_pairs)
        p_both = F(both_smooth, total_pairs)
        indep_both = p_sm0 * p_sm1
        shift_audit[name] = {
            "p": p, "v": v, "s": s, "z_dim": z_dim,
            "alg_identity_checks": alg_checks,
            "alg_identity_exact": True,
            "logderiv_D_preserved_out_of_z": f"{logderiv_preserved}/{len(z_list)}",
            "cartier_space_preserved_out_of_pairs": f"{cartier_preserved}/{total_pairs}",
            "P_smooth_D0": dec_str(p_sm0, 4),
            "P_smooth_D1": dec_str(p_sm1, 4),
            "P_both_smooth": dec_str(p_both, 4),
            "P_indep_baseline": dec_str(indep_both, 4),
            "cond_preservation_P_sm1_given_sm0": dec_str(f_div(p_both, p_sm0), 4) if p_sm0 > 0 else "0",
        }

    # (1c) Pure-D Injectivity of D -> D'/D mod E & Exact Pure-D Adversary 1A
    inj_configs = [
        ("F3_v3_s1", 3, 3, 1),  # 2s-2 = 0 < 3 -> 100% injective
        ("F3_v3_s2", 3, 3, 2),  # 2s-2 = 2 < 3 -> 100% injective!
        ("F3_v3_s3", 3, 3, 3),  # 2s-2 = 4 >= 3 -> collisions!
        ("F3_v4_s2", 3, 4, 2),  # 2s-2 = 2 < 4 -> 100% injective
        ("F3_v4_s3", 3, 4, 3),  # 2s-2 = 4 >= 4 -> collisions!
        ("F5_v2_s1", 5, 2, 1),  # 2s-2 = 0 < 2 -> 100% injective
        ("F5_v2_s2", 5, 2, 2),  # 2s-2 = 2 >= 2 -> collisions!
        ("F5_v3_s1", 5, 3, 1),  # 2s-2 = 0 < 3 -> 100% injective
        ("F5_v3_s2", 5, 3, 2),  # 2s-2 = 2 < 3 -> 100% injective!
    ]
    if rev:
        inj_configs = list(reversed(inj_configs))
    inj_and_adv = {}
    for name, p, v, s in inj_configs:
        E = sorted(p_all_P(v, p))[0]
        # Monic p-th-power-free (here squarefree) D of degree s coprime to E
        Ds = [D for D in p_all_M(s, p) if p_is_sqf(D, p) and p_gcd(D, E, p) == (1,)]
        if rev:
            Ds = list(reversed(Ds))
        img_map: dict[tuple[int, ...], list[tuple[int, ...]]] = defaultdict(list)
        for D in Ds:
            ld = p_mod(p_mul(p_deriv(D, p), p_invmod(D, E, p), p), E, p)
            img_map[ld].append(D)
        is_inj = (len(img_map) == len(Ds))
        if 2 * s - 2 < v:
            assert is_inj, f"Expected 100% injectivity for {name}"
        rec: dict = {
            "p": p, "v": v, "s": s, "2s_minus_2_lt_v": (2 * s - 2 < v),
            "n_sqf_D": len(Ds),
            "distinct_logderivs": len(img_map),
            "injective_100pct": is_inj,
            "max_fiber_size": max(len(v_lst) for v_lst in img_map.values()),
        }
        # If injective, construct and verify exact Pure-D Adversary 1A!
        if is_inj:
            units = sorted([u for u in p_all_V(v, p) if u])
            N_U = len(units)
            # Choose S_bad of size floor(N_U / p) (density ~ q^{-Delta} for Delta=1)
            bad_sz = max(1, N_U // p)
            S_bad = set(units[:bad_sz])
            c_target = F(1, 5)
            mu0 = f_div(c_target * F(N_U), F(N_U - bad_sz))
            # Pade lookup: a = D'/D mod E -> unique D
            pade = {a: lst[0] for a, lst in img_map.items()}
            # Evaluate p_adv(D, D*zeta0) = F(D'/D mod E, D*zeta0)
            # F(a, zeta) = 0 if Pade(a)^{-1} * zeta in S_bad else mu0
            var_single_acc = F(0)
            avg_by_z0 = {z0: F(0) for z0 in units}
            for D in Ds:
                a = p_mod(p_mul(p_deriv(D, p), p_invmod(D, E, p), p), E, p)
                D_rec = pade[a]
                assert D_rec == D
                inv_Drec = p_invmod(D_rec, E, p)
                assert inv_Drec is not None
                vals = []
                for z0 in units:
                    zeta = p_mod(p_mul(D, z0, p), E, p)
                    test_z0 = p_mod(p_mul(inv_Drec, zeta, p), E, p)
                    val = F(0) if test_z0 in S_bad else mu0
                    vals.append(val)
                    avg_by_z0[z0] += val
                mean_d = f_div(sum(vals, F(0)), F(N_U))
                assert mean_d == c_target
                var_d = f_div(sum(((x - mean_d) * (x - mean_d) for x in vals), F(0)), F(N_U))
                var_single_acc += var_d
            V_single_adv = f_div(var_single_acc, F(len(Ds)))
            for z0 in units:
                avg_by_z0[z0] = f_div(avg_by_z0[z0], F(len(Ds)))
                if z0 in S_bad:
                    assert avg_by_z0[z0] == 0
                else:
                    assert avg_by_z0[z0] == mu0
            V_avg_adv = f_div(
                sum(((avg_by_z0[z0] - c_target) * (avg_by_z0[z0] - c_target) for z0 in units), F(0)),
                F(N_U),
            )
            red_adv = f_div(V_single_adv, V_avg_adv)
            assert red_adv == F(1, 1)
            rec["adversary_1A"] = {
                "bad_set_size": f"{bad_sz}/{N_U}",
                "exact_marginal_mean": frac_str(c_target),
                "V_single": frac_str(V_single_adv),
                "V_avg": frac_str(V_avg_adv),
                "variance_reduction": frac_str(red_adv),
                "zero_on_all_S_bad": True,
            }
        inj_and_adv[name] = rec

    return {
        "smooth_checker_self_audit_checks": smooth_audit,
        "part_1a_fixed_vs_E_avg_step5": step5_summary,
        "part_1a_order_B6_pure_phase": b6_pure_phase,
        "part_1a_order_B6_full_exact_Z_zeta": b6_full_audit,
        "part_1b_D_plus_zDp_shift": shift_audit,
        "part_1c_pure_D_injectivity_and_adversary_1A": inj_and_adv,
    }


# ===========================================================================
# EXPERIMENT 2: Attack B — S305 Form V a0-Sum & Exact Schatten-6 of M_{Q0}
# ===========================================================================
def run_exp2_form_v_and_schatten6(rev: bool) -> dict:
    # (2a) Exact Z[zeta_p] Form V complete a0 mod P sum:
    #   S_V(P, U1, U2, m) = sum_{a0 in V_z, (a0, P)=1} e_P(m*h / (U1*U2*a0)) G1(a0) G2(a0)
    #   G_j(a0) = sum_{w_j in M_{u-z}, (a0+P*w_j, U_j)=1} e_{U_j}(m*h / (P*U_{3-j}*(a0+P*w_j)))
    fv_configs = [
        ("F3_n7_z2_h1",    3,  7, 3, 3, 2, (1,),           4, 2),
        ("F3_n7_z2_2T7",   3,  7, 3, 3, 2, (0,)*7 + (2,),  4, 2),
        ("F3_n10_z3_h1",   3, 10, 4, 4, 3, (1,),           4, 2),  # phi(P)=26 (3.25x jump!)
        ("F3_n10_z3_2T10", 3, 10, 4, 4, 3, (0,)*10 + (2,), 4, 2),
        ("F5_n6_z1_h1",    5,  6, 2, 2, 1, (1,),           4, 2),  # phi(P)=4
        ("F5_n6_z1_2T6",   5,  6, 2, 2, 1, (0,)*6 + (2,),  4, 2),
        ("F5_n7_z2_h1",    5,  7, 3, 3, 2, (1,),           3, 2),  # phi(P)=24 (6x jump!)
        ("F5_n7_z2_2T7",   5,  7, 3, 3, 2, (0,)*7 + (2,),  3, 2),
    ]
    if rev:
        fv_configs = list(reversed(fv_configs))

    form_v_results = {}
    for name, p, n, ud, sd, zd, h, max_P, max_pairs in fv_configs:
        dU = n - sd - zd
        dZ = n - ud
        M0 = (zd + 2 * dU) - dZ
        dK = ud - zd
        Us = sorted([U for U in p_all_P(dU, p) if p_gcd(U, h, p) == (1,)])
        Ps_irred = sorted([P for P in p_all_P(zd, p) if p_gcd(P, h, p) == (1,)])[:max_P]
        ws = p_all_M(dK, p)
        ms = [m for m in p_all_V(M0, p) if m]
        # Build deterministic distinct pairs (U1, U2)
        pairs = []
        for i in range(len(Us)):
            for j in range(len(Us)):
                if i != j:
                    pairs.append((Us[i], Us[j]))
        pairs = pairs[:max_pairs]
        if rev:
            Ps_irred = list(reversed(Ps_irred))
            pairs = list(reversed(pairs))
            ms = list(reversed(ms))
            ws = list(reversed(ws))

        sum_SV_sq = (F(0), F(0))
        sum_no_eP_sq = (F(0), F(0))
        sum_diag_a0 = (F(0), F(0))
        max_ratio_q5 = (F(0), F(0))
        n_tuples = 0
        phi_P = (p ** zd) - 1

        for U1, U2 in pairs:
            U1U2 = p_mul(U1, U2, p)
            for P in Ps_irred:
                if p_gcd(P, U1, p) != (1,) or p_gcd(P, U2, p) != (1,):
                    continue
                PU1 = p_mul(P, U1, p)
                PU2 = p_mul(P, U2, p)
                a0s = [a0 for a0 in p_all_V(zd, p) if p_gcd(a0, P, p) == (1,)]
                assert len(a0s) == phi_P
                if rev:
                    a0s = list(reversed(a0s))
                # Precompute inverses independent of m!
                # inv_P[a0] = (h / (U1*U2*a0)) mod P
                # inv_U1[a0] = list of (h / (P*U2*(a0+P*w))) mod U1
                # inv_U2[a0] = list of (h / (P*U1*(a0+P*w))) mod U2
                inv_P_list = []
                inv_U1_lists = []
                inv_U2_lists = []
                for a0 in a0s:
                    inv_p = p_invmod(p_mul(U1U2, a0, p), P, p)
                    assert inv_p is not None
                    inv_P_list.append(p_mod(p_mul(h, inv_p, p), P, p))
                    l1 = []
                    l2 = []
                    for w in ws:
                        v_poly = p_add(a0, p_mul(P, w, p), p)
                        if p_gcd(v_poly, U1, p) == (1,):
                            iv1 = p_invmod(p_mul(PU2, v_poly, p), U1, p)
                            assert iv1 is not None
                            l1.append(p_mod(p_mul(h, iv1, p), U1, p))
                        if p_gcd(v_poly, U2, p) == (1,):
                            iv2 = p_invmod(p_mul(PU1, v_poly, p), U2, p)
                            assert iv2 is not None
                            l2.append(p_mod(p_mul(h, iv2, p), U2, p))
                    inv_U1_lists.append(l1)
                    inv_U2_lists.append(l2)

                for m in ms:
                    SV = cyc_zero(p)
                    S_no_eP = cyc_zero(p)
                    diag_a0 = (F(0), F(0))
                    for idx_a0 in range(phi_P):
                        eP = p_res_inf(p_mul(m, inv_P_list[idx_a0], p), P, p)
                        G1 = cyc_zero(p)
                        for b1 in inv_U1_lists[idx_a0]:
                            G1 = cyc_add(G1, cyc_unit(p_res_inf(p_mul(m, b1, p), U1, p), p))
                        G2 = cyc_zero(p)
                        for b2 in inv_U2_lists[idx_a0]:
                            G2 = cyc_add(G2, cyc_unit(p_res_inf(p_mul(m, b2, p), U2, p), p))
                        prod12 = cyc_mul(G1, G2, p)
                        SV = cyc_add(SV, cyc_mul(cyc_unit(eP, p), prod12, p))
                        S_no_eP = cyc_add(S_no_eP, prod12)
                        diag_a0 = q5_add(diag_a0, cyc_norm_sq_q5(prod12, p))

                    sv_sq = cyc_norm_sq_q5(SV, p)
                    no_ep_sq = cyc_norm_sq_q5(S_no_eP, p)
                    sum_SV_sq = q5_add(sum_SV_sq, sv_sq)
                    sum_no_eP_sq = q5_add(sum_no_eP_sq, no_ep_sq)
                    sum_diag_a0 = q5_add(sum_diag_a0, diag_a0)
                    if diag_a0 != (F(0), F(0)):
                        r_q5 = q5_div(sv_sq, diag_a0)
                        if q5_gt(r_q5, max_ratio_q5):
                            max_ratio_q5 = r_q5
                    n_tuples += 1

        # Exact Galois invariance over m in V_M \ {0} forces all sums to be pure rationals!
        assert sum_SV_sq[1] == 0 and sum_no_eP_sq[1] == 0 and sum_diag_a0[1] == 0
        ratio_with_eP = f_div(sum_SV_sq[0], sum_diag_a0[0])
        ratio_no_eP = f_div(sum_no_eP_sq[0], sum_diag_a0[0])
        form_v_results[name] = {
            "p": p, "n": n, "z": zd, "dU": dU, "dK": dK, "M0": M0,
            "phi_P_trivial_cap": phi_P,
            "n_tuples_P_U1_U2_m": n_tuples,
            "ratio_SV_sq_over_diag_exact": frac_str(ratio_with_eP),
            "ratio_SV_sq_over_diag_dec": dec_str(ratio_with_eP, 4),
            "ratio_no_eP_sq_over_diag_dec": dec_str(ratio_no_eP, 4),
            "max_single_tuple_ratio_dec": q5_dec(max_ratio_q5, 4),
        }

    # (2b) Exact Schatten-2, Schatten-4, Schatten-6 Traces of S305 corner submatrix M_{Q0}
    # (M_{Q0})_{ell, m} = sum_{P in M_z, (P, Q0)=1} Kl_{P Q0}(h*ell, m),
    # for ell in V_i \ {0}, m in V_M \ {0}.
    # Fast exact CRT factorization:
    #   Kl_{P U1 U2}(a, b) = Kl_P(a * (U1 U2)^{-1}, b * (U1 U2)^{-1})
    #                        * Kl_{U1}(a * (P U2)^{-1}, b * (P U2)^{-1})
    #                        * Kl_{U2}(a * (P U1)^{-1}, b * (P U1)^{-1}).
    schatten_configs = [
        ("F3_n7_h1_generic",       3,  7, 3, 3, 2, (1,),           False), # 26 x 8, q^{u-z}=3
        ("F3_n7_2T7_generic",      3,  7, 3, 3, 2, (0,)*7 + (2,),  False), # 26 x 8, q^{u-z}=3
        ("F3_n10_h1_involution",   3, 10, 4, 4, 2, (1,),           True),  # 728 x 80, U2=U1(-T), q^{u-z}=9
        ("F3_n10_h1_noninvol",     3, 10, 4, 4, 2, (1,),           False), # 728 x 80, U2!=U1(-T), q^{u-z}=9
        ("F3_n10_2T10_involution", 3, 10, 4, 4, 2, (0,)*10 + (2,), True),  # 728 x 80, U2=U1(-T), q^{u-z}=9
        ("F3_n10_2T10_noninvol",   3, 10, 4, 4, 2, (0,)*10 + (2,), False), # 728 x 80, U2!=U1(-T), q^{u-z}=9
        ("F5_n7_h1_involution",    5,  7, 3, 3, 2, (1,),           True),  # 124 x 24, U2=U1(-T), q^{u-z}=5
        ("F5_n7_h1_noninvol",      5,  7, 3, 3, 2, (1,),           False), # 124 x 24, U2!=U1(-T), q^{u-z}=5
        ("F5_n7_2T7_noninvol",     5,  7, 3, 3, 2, (0,)*7 + (2,),  False), # 124 x 24, U2!=U1(-T), q^{u-z}=5
    ]
    if rev:
        schatten_configs = list(reversed(schatten_configs))

    def monic_neg_T(f: tuple[int, ...], p: int) -> tuple[int, ...]:
        deg = len(f) - 1
        out = [(f[i] * (1 if i % 2 == 0 else p - 1)) % p for i in range(deg + 1)]
        if deg % 2 == 1:
            out = [(-c) % p for c in out]
        return tuple(out)

    schatten_results = {}
    for name, p, n, ud, sd, zd, h, want_invol in schatten_configs:
        dU = n - sd - zd
        dZ = n - ud
        sigma = n - sd - ud
        i_deg = sigma + dU
        M0 = (zd + 2 * dU) - dZ
        q_uz = p ** (ud - zd)

        Us = sorted([U for U in p_all_P(dU, p) if p_gcd(U, h, p) == (1,)])
        U1 = Us[0]
        U1_inv = monic_neg_T(U1, p)
        if want_invol:
            U2 = U1_inv
            assert U2 in Us and U2 != U1
        else:
            U2 = next(U for U in Us[1:] if U != U1_inv)
        is_invol_pair = (U2 == U1_inv)
        Q0 = p_mul(U1, U2, p)
        Ps = sorted([P for P in p_all_M(zd, p) if p_gcd(P, Q0, p) == (1,) and p_gcd(P, h, p) == (1,)])
        ells = [ell for ell in p_all_V(i_deg, p) if ell]
        ms = [m for m in p_all_V(M0, p) if m]
        R_rows = len(ells)
        C_cols = len(ms)
        if rev:
            Ps = list(reversed(Ps))
            ells = list(reversed(ells))
            ms = list(reversed(ms))

        # Precompute Kloosterman tables for U1, U2 (irreducible: Kl_U(a, b) depends on a*b mod U if a!=0 and b!=0,
        # equals -1 if exactly one is 0, equals phi(U) if both are 0!)
        def precomp_kl_irred(U: tuple[int, ...]) -> tuple[dict[tuple[int, ...], tuple[int, ...]], int]:
            du = p_deg(U)
            phi_u = (p ** du) - 1
            us = [u for u in p_all_V(du, p) if u]
            invs = [p_invmod(u, U, p) for u in us]
            res_inv = [p_res_inf(iv, U, p) for iv in invs]
            tbl: dict[tuple[int, ...], tuple[int, ...]] = {}
            for c in us:
                acc = cyc_zero(p)
                for u, ri in zip(us, res_inv):
                    e = (p_res_inf(p_mul(c, u, p), U, p) + ri) % p
                    acc = cyc_add(acc, cyc_unit(e, p))
                tbl[c] = acc
            return tbl, phi_u

        kl_U1_tbl, phi_U1 = precomp_kl_irred(U1)
        kl_U2_tbl, phi_U2 = precomp_kl_irred(U2)
        c_minus1 = cyc_scale(cyc_unit(0, p), -1)

        def eval_kl_irred(tbl: dict, phi_u: int, a_mod: tuple[int, ...], b_mod: tuple[int, ...], U: tuple[int, ...]) -> tuple[int, ...]:
            if not a_mod and not b_mod:
                return cyc_scale(cyc_unit(0, p), phi_u)
            if not a_mod or not b_mod:
                return c_minus1
            return tbl[p_mod(p_mul(a_mod, b_mod, p), U, p)]

        # Precompute Kloosterman table for each P (small deg z=2 -> at most 25 residues!)
        kl_P_tbls = {}
        P_crt_invs = {}
        for P in Ps:
            units_P = [u for u in p_all_V(zd, p) if p_gcd(u, P, p) == (1,)]
            invs_P = [p_invmod(u, P, p) for u in units_P]
            all_res_P = p_all_V(zd, p)
            tbl_P = {}
            for a_r in all_res_P:
                for b_r in all_res_P:
                    acc = cyc_zero(p)
                    for u, iu in zip(units_P, invs_P):
                        e = (p_res_inf(p_mul(a_r, u, p), P, p) + p_res_inf(p_mul(b_r, iu, p), P, p)) % p
                        acc = cyc_add(acc, cyc_unit(e, p))
                    tbl_P[(a_r, b_r)] = acc
            kl_P_tbls[P] = tbl_P
            inv_Q0_P = p_invmod(Q0, P, p)
            inv_PU2_U1 = p_invmod(p_mul(P, U2, p), U1, p)
            inv_PU1_U2 = p_invmod(p_mul(P, U1, p), U2, p)
            assert inv_Q0_P is not None and inv_PU2_U1 is not None and inv_PU1_U2 is not None
            P_crt_invs[P] = (inv_Q0_P, inv_PU2_U1, inv_PU1_U2)

        # Build exact matrix M_Q0[row][col] in Z[zeta_p]
        # Precompute h*ell mod P, U1, U2 and m mod P, U1, U2!
        M_mat: list[list[tuple[int, ...]]] = [[cyc_zero(p) for _ in range(C_cols)] for _ in range(R_rows)]
        cop_row_indices = [r_idx for r_idx, ell in enumerate(ells) if p_gcd(ell, Q0, p) == (1,)]

        for P in Ps:
            inv_Q0_P, inv_PU2_U1, inv_PU1_U2 = P_crt_invs[P]
            tbl_P = kl_P_tbls[P]
            # For fixed P:
            # a_P(ell) = h*ell * inv_Q0_P mod P, b_P(m) = m * inv_Q0_P mod P
            # a_1(ell) = h*ell * inv_PU2_U1 mod U1, b_1(m) = m * inv_PU2_U1 mod U1
            # a_2(ell) = h*ell * inv_PU1_U2 mod U2, b_2(m) = m * inv_PU1_U2 mod U2
            aP = [p_mod(p_mul(p_mul(h, ell, p), inv_Q0_P, p), P, p) for ell in ells]
            bP = [p_mod(p_mul(m, inv_Q0_P, p), P, p) for m in ms]
            a1 = [p_mod(p_mul(p_mul(h, ell, p), inv_PU2_U1, p), U1, p) for ell in ells]
            b1 = [p_mod(p_mul(m, inv_PU2_U1, p), U1, p) for m in ms]
            a2 = [p_mod(p_mul(p_mul(h, ell, p), inv_PU1_U2, p), U2, p) for ell in ells]
            b2 = [p_mod(p_mul(m, inv_PU1_U2, p), U2, p) for m in ms]

            for r_idx in range(R_rows):
                ap_r, a1_r, a2_r = aP[r_idx], a1[r_idx], a2[r_idx]
                row_M = M_mat[r_idx]
                for c_idx in range(C_cols):
                    vP = tbl_P[(ap_r, bP[c_idx])]
                    v1 = eval_kl_irred(kl_U1_tbl, phi_U1, a1_r, b1[c_idx], U1)
                    v2 = eval_kl_irred(kl_U2_tbl, phi_U2, a2_r, b2[c_idx], U2)
                    prod = cyc_mul(cyc_mul(vP, v1, p), v2, p)
                    row_M[c_idx] = cyc_add(row_M[c_idx], prod)

        # Helper to compute exact Tr(G), Tr(G^2), Tr(G^3) and ||M beta||^2 for any row subset
        beta_vec = [cyc_unit((-p_coeff(m, M0 - 1)) % p, p) for m in ms]

        def analyze_submatrix(row_idxs: list[int]) -> dict:
            R = len(row_idxs)
            C = C_cols
            # Form Hermitian Gram matrix G = M^* M (C x C) over Z[zeta_p]
            # Fast specialization for p=3 (2 ints) and general for p=5
            G = [[cyc_zero(p) for _ in range(C)] for _ in range(C)]
            if p == 3:
                for a in range(C):
                    for b in range(a, C):
                        s0 = 0
                        s1 = 0
                        for ri in row_idxs:
                            x0, x1 = M_mat[ri][a]
                            y0, y1 = M_mat[ri][b]
                            # conj(x) = (x0 - x1, -x1)
                            cx0 = x0 - x1
                            cx1 = -x1
                            c2 = cx1 * y1
                            s0 += cx0 * y0 - c2
                            s1 += cx0 * y1 + cx1 * y0 - c2
                        G[a][b] = (s0, s1)
                        if b != a:
                            G[b][a] = (s0 - s1, -s1)
            else:
                for a in range(C):
                    for b in range(a, C):
                        acc = cyc_zero(p)
                        for ri in row_idxs:
                            acc = cyc_add(acc, cyc_mul(cyc_conj(M_mat[ri][a], p), M_mat[ri][b], p))
                        G[a][b] = acc
                        if b != a:
                            G[b][a] = cyc_conj(acc, p)

            # Tr(G)
            tr1_c = cyc_zero(p)
            for a in range(C):
                tr1_c = cyc_add(tr1_c, G[a][a])
            # Tr(G^2) = sum_{a, b} |G_{a,b}|^2 = sum_{a,b} G_{a,b} G_{b,a}
            tr2_c = cyc_zero(p)
            for a in range(C):
                for b in range(C):
                    tr2_c = cyc_add(tr2_c, cyc_mul(G[a][b], G[b][a], p))
            # G^2 and Tr(G^3) = sum_{a, b} (G^2)_{a,b} G_{b,a}
            tr3_c = cyc_zero(p)
            if p == 3:
                for a in range(C):
                    for b in range(C):
                        s0 = 0
                        s1 = 0
                        Ga = G[a]
                        for k in range(C):
                            x0, x1 = Ga[k]
                            y0, y1 = G[k][b]
                            c2 = x1 * y1
                            s0 += x0 * y0 - c2
                            s1 += x0 * y1 + x1 * y0 - c2
                        # multiply (s0, s1) by G[b][a]
                        z0, z1 = G[b][a]
                        c2 = s1 * z1
                        tr3_c = (tr3_c[0] + s0 * z0 - c2, tr3_c[1] + s0 * z1 + s1 * z0 - c2)
            else:
                for a in range(C):
                    for b in range(C):
                        g2_ab = cyc_zero(p)
                        for k in range(C):
                            g2_ab = cyc_add(g2_ab, cyc_mul(G[a][k], G[k][b], p))
                        tr3_c = cyc_add(tr3_c, cyc_mul(g2_ab, G[b][a], p))

            # Galois invariance over m in V_M \ {0} forces Tr(G^k) in Z identically!
            tr1 = cyc_is_int(tr1_c)
            tr2 = cyc_is_int(tr2_c)
            tr3 = cyc_is_int(tr3_c)
            assert tr1 is not None and tr2 is not None and tr3 is not None

            # Actual rank-1 beta: ||M beta||_2^2 = beta^* G beta
            mb_sq_c = cyc_zero(p)
            for ri in row_idxs:
                v = cyc_zero(p)
                row_M = M_mat[ri]
                for c_idx in range(C):
                    v = cyc_add(v, cyc_mul(row_M[c_idx], beta_vec[c_idx], p))
                mb_sq_c = cyc_add(mb_sq_c, cyc_mul(v, cyc_conj(v, p), p))
            mb_sq_q5 = cyc_real_q5(mb_sq_c, p)
            assert mb_sq_q5[1] == 0  # beta_m = psi(-[T^{M-1}] m) is Galois-invariant in ||M beta||^2!
            mb_sq = mb_sq_q5[0]

            # Exact Marchenko-Pastur complex Gaussian benchmarks with sigma^2 = tr1 / (R*C):
            # MP1 = tr1
            # MP2 = (R + C) / (R * C) * tr1^2
            # MP3 = (R^2 + 3*R*C + C^2 + 1) / (R^2 * C^2) * tr1^3
            mp2 = F((R + C) * tr1 * tr1, R * C)
            mp3 = F((R * R + 3 * R * C + C * C + 1) * (tr1 ** 3), (R * C) ** 2)
            ratio_tr2_mp2 = f_div(F(tr2), mp2)
            ratio_tr3_mp3 = f_div(F(tr3), mp3)

            # Average eigenvalue bar_lam = tr1 / C
            bar_lam = F(tr1, C)
            # Actual rank-1 Rayleigh quotient: (||M beta||^2 / ||beta||^2) / bar_lam (||beta||^2 = C)
            rayleigh_beta = f_div(mb_sq, F(tr1))
            # Schatten-6 effective top-eigenvalue upper bound normalized by bar_lam:
            # lam_max <= (tr3)^{1/3}, so (tr3)^{1/3} / bar_lam and (tr3 / C)^{1/3} / bar_lam
            s6_rms_over_bar = f_div(F(tr3), F(C) * (bar_lam ** 3))   # ((tr3/C)^{1/3} / bar_lam)^3
            s6_op_over_bar_cubed = f_div(F(tr3), bar_lam ** 3)       # (tr3^{1/3} / bar_lam)^3
            # Also S281 benchmark: S281 bounds ||M beta||^2 / (C * bar_lam) by ~ q^{u-z}
            return {
                "R": R, "C": C, "q_u_minus_z": q_uz,
                "Tr_G": tr1,
                "Tr_G2": tr2,
                "Tr_G3": tr3,
                "Tr_G2_over_MP2_dec": dec_str(ratio_tr2_mp2, 4),
                "Tr_G3_over_MP3_dec": dec_str(ratio_tr3_mp3, 4),
                "beta_Rayleigh_over_bar_lam_dec": dec_str(rayleigh_beta, 4),
                "S6_rms_eig_over_bar_lam_dec": cbrt_dec(s6_rms_over_bar, 4),
                "S6_op_bound_over_bar_lam_dec": cbrt_dec(s6_op_over_bar_cubed, 4),
                "S6_op_bound_over_S281_q_uz_dec": cbrt_dec(f_div(s6_op_over_bar_cubed, F(q_uz ** 3)), 4),
            }

        full_stats = analyze_submatrix(list(range(R_rows)))
        cop_stats = analyze_submatrix(cop_row_indices)
        schatten_results[name] = {
            "p": p, "n": n, "U1": p_poly_str(U1), "U2": p_poly_str(U2),
            "is_involution_pair": is_invol_pair,
            "n_P": len(Ps), "q_u_minus_z": q_uz,
            "full_M_Q0": full_stats,
            "coprime_rows_M_Q0": cop_stats,
        }

    return {
        "part_2a_form_V_complete_a0_sum": form_v_results,
        "part_2b_schatten6_M_Q0": schatten_results,
    }


# ===========================================================================
# EXPERIMENT 3: Attack C — Exact Weil-GRH 4th-Moment AP Test (Primes vs Semiprimes vs Adversary)
# ===========================================================================
def run_exp3_weil_grh_4th_moment(rev: bool) -> dict:
    # For each (p, t, split (t1, t2), a_list):
    # Compute over ALL (or first max_Q) irreducibles Q in P_a:
    #   (A) Unsmoothed AP 4th moment (confirming a > t triviality N(x) in {0, 1})
    #   (B) Multiplicative character 4th moment (Weil-GRH 4th moment):
    #       S4_char(A; Q) = (1/phi(Q)) sum_{chi != chi0} |sum_{A} chi(A)|^4
    #                     = sum_{x mod Q}^* (r2(A; x) - |A|^2 / phi(Q))^2
    #       Comparing actual primes P_t, semiprimes P_{t1}*P_{t2}, and adversarial cluster
    #       against diagonal 2*|A|^2 and Weil-GRH pointwise bound q^{2t}!
    #   (C) S304 Smoothed AP 4th moment (THE reflection-cap object!):
    #       M4_S304(A; Q, H) = sum_{x mod Q}^* |#{A in A, k in M_{a-H} : A*k == x mod Q} - |A|*q^{a-H}/phi(Q)|^4
    #       Comparing actual primes P_t, semiprimes P_{t1}*P_{t2}, and S304's explicit adversary alpha_adv
    #       against Poisson shot-noise phi(Q)*(mu + 3*mu^2), Weil-GRH, and S304 adversary |Z(W0)|^4!
    configs = [
        # (name, p, t, t1, t2, a, H_sm, max_Q)
        ("F3_t3_a4_H1", 3, 3, 1, 2, 4, 1, 6),   # a in (t, 2t): 4 in (3, 6)
        ("F3_t3_a5_H1", 3, 3, 1, 2, 5, 1, 6),   # a in (t, 2t): 5 in (3, 6)
        ("F3_t3_a6_H2", 3, 3, 1, 2, 6, 2, 4),   # a = 2t = 6
        ("F3_t3_a7_H2", 3, 3, 1, 2, 7, 2, 3),   # a > 2t: 7 > 6
        ("F3_t4_a5_H1", 3, 4, 2, 2, 5, 1, 6),   # a in (t, 2t): 5 in (4, 8)
        ("F3_t4_a6_H2", 3, 4, 2, 2, 6, 2, 4),   # a in (t, 2t): 6 in (4, 8)
        ("F3_t4_a7_H2", 3, 4, 2, 2, 7, 2, 3),   # a in (t, 2t): 7 in (4, 8)
        ("F5_t2_a3_H1", 5, 2, 1, 1, 3, 1, 6),   # a in (t, 2t): 3 in (2, 4)
        ("F5_t2_a4_H2", 5, 2, 1, 1, 4, 2, 4),   # a = 2t = 4
        ("F5_t2_a5_H2", 5, 2, 1, 1, 5, 2, 3),   # a > 2t: 5 > 4
        ("F5_t3_a4_H1", 5, 3, 1, 2, 4, 1, 4),   # a in (t, 2t): 4 in (3, 6)
        ("F5_t3_a5_H2", 5, 3, 1, 2, 5, 2, 3),   # a in (t, 2t): 5 in (3, 6)
    ]
    if rev:
        configs = list(reversed(configs))

    out = {}
    for name, p, t, t1, t2, a, H_sm, max_Q in configs:
        primes_t = sorted(p_all_P(t, p))
        P1s = sorted(p_all_P(t1, p))
        P2s = sorted(p_all_P(t2, p))
        # Ordered bilinear semiprimes (with exact multiplicity from P1 * P2)
        semi_mult: dict[tuple[int, ...], int] = defaultdict(int)
        for u1 in P1s:
            for u2 in P2s:
                semi_mult[p_mul(u1, u2, p)] += 1
        semi_items = sorted(semi_mult.items())
        # Distinct semiprimes (weight 1)
        semi_distinct = [k for k, _ in semi_items]

        Qs = sorted(p_all_P(a, p))[:max_Q]
        ks_sm = p_all_M(a - H_sm, p)
        if rev:
            Qs = list(reversed(Qs))
            primes_t = list(reversed(primes_t))
            semi_items = list(reversed(semi_items))
            semi_distinct = list(reversed(semi_distinct))
            ks_sm = list(reversed(ks_sm))

        phi_Q = (p ** a) - 1
        n_Q = len(Qs)
        all_M_t = p_all_M(t, p)

        def eval_unsmoothed_M4(elems: list[tuple[int, ...]]) -> Fraction:
            # Exact for a > t (irreducible Q): every elem is distinct mod Q!
            N = len(elems)
            assert a > t
            mu = F(N, phi_Q)
            return F(N) * ((F(1) - mu) ** 4) + F(phi_Q - N) * (mu ** 4)

        def eval_char_4th_moment(weighted_elems: list[tuple[tuple[int, ...], int]], Q: tuple[int, ...]) -> dict:
            # S4_char = sum_{x mod Q}^* (r2(x) - W_tot^2 / phi(Q))^2
            # where r2(x) = sum_{A1*A2 == x mod Q} w(A1)*w(A2)
            r2: dict[tuple[int, ...], int] = defaultdict(int)
            w_tot = 0
            for A1, w1 in weighted_elems:
                w_tot += w1
                for A2, w2 in weighted_elems:
                    r2[p_mod(p_mul(A1, A2, p), Q, p)] += w1 * w2
            sum_r2_sq = sum(c * c for c in r2.values())
            s4_char = F(sum_r2_sq) - F(w_tot * w_tot * w_tot * w_tot, phi_Q)
            # Exact positive diagonal (A1*A2 = A3*A4 in F_p[T]; the W^4/phi(Q) main term cancels off-diagonal!):
            r2_exact: dict[tuple[int, ...], int] = defaultdict(int)
            for A1, w1 in weighted_elems:
                for A2, w2 in weighted_elems:
                    r2_exact[p_mul(A1, A2, p)] += w1 * w2
            diag_exact = F(sum(c * c for c in r2_exact.values()))
            return {"s4_char": s4_char, "diag_exact": diag_exact, "w_tot": w_tot}

        def eval_s304_smoothed_M4(weighted_elems: list[tuple[tuple[int, ...], int]], Q: tuple[int, ...]) -> dict:
            cnts: dict[tuple[int, ...], int] = defaultdict(int)
            w_tot = 0
            for A, w in weighted_elems:
                w_tot += w
                for k in ks_sm:
                    cnts[p_mod(p_mul(A, k, p), Q, p)] += w
            n_k = len(ks_sm)
            tot_mass = w_tot * n_k
            mu = F(tot_mass, phi_Q)
            m4 = F(0)
            max_dev = F(0)
            n_nonzero = len(cnts)
            for c in cnts.values():
                d = F(c) - mu
                ad = -d if d < 0 else d
                if ad > max_dev:
                    max_dev = ad
                d2 = d * d
                m4 += d2 * d2
            m4 += F(phi_Q - n_nonzero) * (mu ** 4)
            # Exact Poisson shot-noise 4th central moment: phi(Q) * (mu + 3*mu^2)
            # (for weighted sums with average weight w_bar, scale by sum(w^2)/w_tot for 2nd, etc.;
            # for unit-weight sets, Poisson(mu) has E[(X-mu)^4] = mu + 3*mu^2!)
            shot4 = F(phi_Q) * (mu + 3 * mu * mu)
            return {"m4": m4, "shot4": shot4, "max_dev": max_dev, "mu": mu}

        # Build S304's explicit adversary alpha_adv(A) = 1_{(-W0 * Q^{-1} mod A) in M_{t - H_sm}}
        # (with W0 = 1, Q = Q_cur; note if t - H_sm >= 0 this forces Q*k0 + A*k = 1 => A*k == 1 mod Q!)
        prime_w = [(P, 1) for P in primes_t]
        semi_dist_w = [(A, 1) for A in semi_distinct]

        acc_char_P = F(0)
        acc_diag_P = F(0)
        acc_char_S = F(0)
        acc_diag_S = F(0)

        acc_sm_P = F(0)
        acc_shot_P = F(0)
        acc_maxdev_P = F(0)
        acc_sm_S = F(0)
        acc_shot_S = F(0)
        acc_maxdev_S = F(0)
        acc_sm_adv = F(0)
        acc_shot_adv = F(0)
        acc_maxdev_adv = F(0)
        adv_support_sum = 0

        for Q in Qs:
            # (B) Character 4th moment
            cp = eval_char_4th_moment(prime_w, Q)
            cs = eval_char_4th_moment(semi_dist_w, Q)
            acc_char_P += cp["s4_char"]
            acc_diag_P += cp["diag_exact"]
            acc_char_S += cs["s4_char"]
            acc_diag_S += cs["diag_exact"]

            # (C) S304 smoothed AP 4th moment
            sp = eval_s304_smoothed_M4(prime_w, Q)
            ss = eval_s304_smoothed_M4(semi_dist_w, Q)
            acc_sm_P += sp["m4"]
            acc_shot_P += sp["shot4"]
            if sp["max_dev"] > acc_maxdev_P:
                acc_maxdev_P = sp["max_dev"]
            acc_sm_S += ss["m4"]
            acc_shot_S += ss["shot4"]
            if ss["max_dev"] > acc_maxdev_S:
                acc_maxdev_S = ss["max_dev"]

            # S304 Adversary for this Q (targeting residue W0 = (1,)):
            # Pick A in M_t such that there exists k in M_{a - H_sm} with A*k == 1 mod Q!
            # Wait: for deg A = t and deg k = a - H_sm, A*k = 1 + Q * m0 with deg m0 = t - H_sm (monic)!
            # That's LITERALLY S304 §3's alpha_adv(A) = 1_{(-1 * Q^{-1} mod A) in M_{t - H_sm}}!
            adv_set = []
            if t >= H_sm:
                deg_m0 = t - H_sm
                for A in all_M_t:
                    # Check if Q * m0 == -1 mod A for some monic m0 of deg t - H_sm
                    invQ_A = p_invmod(Q, A, p)
                    if invQ_A is None:
                        continue
                    m0 = p_mod(p_neg(invQ_A, p), A, p)
                    if p_deg(m0) == deg_m0 and m0[-1] == 1:
                        # Verify A*k == 1 mod Q for k = (1 + Q*m0) / A (monic of deg a - H_sm!)
                        k_cand, rem = p_divmod(p_add((1,), p_mul(Q, m0, p), p), A, p)
                        assert not rem and p_deg(k_cand) == a - H_sm and k_cand[-1] == 1
                        adv_set.append((A, 1))
            adv_support_sum += len(adv_set)
            sa = eval_s304_smoothed_M4(adv_set, Q) if adv_set else {"m4": F(0), "shot4": F(1), "max_dev": F(0)}
            acc_sm_adv += sa["m4"]
            acc_shot_adv += sa["shot4"]
            if sa["max_dev"] > acc_maxdev_adv:
                acc_maxdev_adv = sa["max_dev"]

        unsm_P = eval_unsmoothed_M4(primes_t)
        unsm_S = eval_unsmoothed_M4(semi_distinct)
        q_t = p ** t
        q_2t = p ** (2 * t)
        out[name] = {
            "p": p, "t": t, "a": a, "H_sm": H_sm, "regime": "a_in_(t,2t)" if a < 2 * t else ("a_eq_2t" if a == 2 * t else "a_gt_2t"),
            "n_Q": n_Q, "n_primes": len(primes_t), "n_semi_distinct": len(semi_distinct),
            "avg_adv_support": dec_str(F(adv_support_sum, n_Q), 2),
            "unsmoothed_M4_P_over_nP": dec_str(f_div(unsm_P, F(len(primes_t))), 4),
            "unsmoothed_M4_S_over_nS": dec_str(f_div(unsm_S, F(len(semi_distinct))), 4),
            "char_S4_P_over_diag": dec_str(f_div(acc_char_P, acc_diag_P), 4),
            "char_S4_P_over_q2t": dec_str(f_div(acc_char_P, F(n_Q * q_2t)), 6),
            "char_S4_S_over_diag": dec_str(f_div(acc_char_S, acc_diag_S), 4),
            "char_S4_S_over_q2t": dec_str(f_div(acc_char_S, F(n_Q * q_2t)), 6),
            "S304_sm_M4_P_over_shot": dec_str(f_div(acc_sm_P, acc_shot_P), 4),
            "S304_sm_M4_S_over_shot": dec_str(f_div(acc_sm_S, acc_shot_S), 4),
            "S304_sm_M4_ADV_over_shot": dec_str(f_div(acc_sm_adv, acc_shot_adv), 4),
            "S304_mu_P": dec_str(F(len(primes_t) * len(ks_sm), phi_Q), 4),
            "S304_maxdev_P": dec_str(acc_maxdev_P, 4),
            "S304_maxdev_S": dec_str(acc_maxdev_S, 4),
            "S304_maxdev_ADV": dec_str(acc_maxdev_adv, 4),
            "S304_ADV_over_P_M4_ratio": dec_str(f_div(acc_sm_adv, acc_sm_P), 2) if acc_sm_P > 0 else "0",
        }
    return out


# ===========================================================================
# EXPERIMENT 4: Attack A — S306 §B Exact W(C) Weight Audit & Exact Fraction Polytope
# ===========================================================================
def clip_polygon(
    poly: list[tuple[Fraction, Fraction]],
    a: Fraction, b: Fraction, c: Fraction,
) -> list[tuple[Fraction, Fraction]]:
    """Exact-rational Sutherland-Hodgman clip to half-plane a*u + b*s <= c."""
    if not poly:
        return []
    out: list[tuple[Fraction, Fraction]] = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        in1 = (v1 <= 0)
        in2 = (v2 <= 0)
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = f_div(-v1, v2 - v1)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif not in1 and in2:
            t = f_div(-v1, v2 - v1)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            out.append(p2)
    # Remove consecutive duplicate vertices
    cleaned: list[tuple[Fraction, Fraction]] = []
    for pt in out:
        if not cleaned or cleaned[-1] != pt:
            cleaned.append(pt)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned


def poly_area(verts: list[tuple[Fraction, Fraction]]) -> Fraction:
    if len(verts) < 3:
        return F(0)
    acc = F(0)
    k = len(verts)
    for i in range(k):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % k]
        acc += x1 * y2 - x2 * y1
    return abs(acc) * F(1, 2)


def verts_canon(verts: list[tuple[Fraction, Fraction]]) -> list[list[str]]:
    return [[frac_str(u), frac_str(s)] for u, s in sorted(verts)]


def run_exp4_s306b_and_polytopes(rev: bool) -> dict:
    # (4a) Exhaustive audit of S306 §B's W(C) = -sum_{D|C, deg D <= T0} (mu * mu)(D)
    # on ALL squarefree polynomials of degree m over F_3[T] and F_5[T]!
    wc_configs = [
        ("F3_m6_T2", 3, 6, 2),  # 3*T0 = 6 == m -> catches (2,2,2) counterexample!
        ("F3_m7_T2", 3, 7, 2),  # 3*T0 = 6 < 7  -> 3t < m holds!
        ("F3_m8_T2", 3, 8, 2),  # 3*T0 = 6 < 8  -> 4-prime (2,2,2,2) appears!
        ("F3_m8_T3", 3, 8, 3),  # 3*T0 = 9 > 8  -> 3t > m! catches (2,3,3)!
        ("F5_m5_T2", 5, 5, 2),  # 3*T0 = 6 > 5  -> 3t > m! catches (1,2,2) & (2,2,1)!
        ("F5_m6_T2", 5, 6, 2),  # 3*T0 = 6 == m -> catches (2,2,2) on F_5!
    ]
    if rev:
        wc_configs = list(reversed(wc_configs))

    wc_audit = {}
    for name, p, m, T0 in wc_configs:
        assert 2 * T0 < m, f"Need 2*T0 < m for unique long prime: {name}"
        polys = [C for C in p_all_M(m, p) if p_is_sqf(C, p)]
        if rev:
            polys = list(reversed(polys))
        type_weights: dict[tuple[int, ...], set[int]] = defaultdict(set)
        type_counts: dict[tuple[int, ...], int] = defaultdict(int)
        long_prime_checks = 0
        no_subprod_counterexamples = []

        for C in polys:
            degs = tuple(p_factor_deg_multiset(C, p))
            r = len(degs)
            mu_C = -1 if (r % 2 == 1) else 1
            # Compute W(C) directly from all 2^r squarefree divisors D | C
            # (since C is squarefree, divisors correspond 1-to-1 with subsets S of {0..r-1},
            # and (mu*mu)(D) = (-2)^{|S|})
            w_sum = 0
            sub_degs: set[int] = set()
            for mask in range(1 << r):
                d_sub = 0
                pop = 0
                for bit in range(r):
                    if (mask >> bit) & 1:
                        d_sub += degs[bit]
                        pop += 1
                sub_degs.add(d_sub)
                if d_sub <= T0:
                    w_sum += (-2) ** pop
            W_C = -w_sum
            rem = mu_C - W_C

            # Verify exact equality W(C) == mu(C) whenever C has a prime >= m - T0
            has_long = any(d >= m - T0 for d in degs)
            if has_long:
                assert rem == 0, f"W(C) != mu(C) on long-prime C={C}, degs={degs}"
                long_prime_checks += 1
            type_weights[degs].add(rem)
            type_counts[degs] += 1

        # Verify constant weight per degree type & check subproduct in (T0, m - T0)
        type_ledger = {}
        for degs in sorted(type_weights.keys()):
            ws_set = type_weights[degs]
            assert len(ws_set) == 1, f"Non-constant weight on type {degs}: {ws_set}"
            w_val = next(iter(ws_set))
            r = len(degs)
            has_long = any(d >= m - T0 for d in degs)
            # Check if ANY subproduct has degree strictly in (T0, m - T0)
            has_mid = False
            for mask in range(1, (1 << r) - 1):
                ds = sum(degs[b] for b in range(r) if (mask >> b) & 1)
                if T0 < ds < m - T0:
                    has_mid = True
                    break
            if (not has_long) and (not has_mid) and w_val != 0:
                no_subprod_counterexamples.append({"type": list(degs), "rem_weight": w_val, "count": type_counts[degs]})
            type_ledger[str(list(degs))] = {
                "count": type_counts[degs],
                "mu_minus_W": w_val,
                "has_long_prime_ge_m_minus_T0": has_long,
                "has_subprod_in_open_T0_to_m_minus_T0": has_mid,
            }

        wc_audit[name] = {
            "p": p, "m": m, "T0": T0, "3T0_lt_m": (3 * T0 < m),
            "total_sqf_C": len(polys),
            "long_prime_exact_equality_checks": long_prime_checks,
            "no_mid_subprod_nonzero_types": no_subprod_counterexamples,
            "degree_type_ledger": type_ledger,
        }

    # (4b) Exact Fraction Polytope Ledger (coordinates (u, s) with u <= s)
    # Start with bounding box [0, 1]^2
    box = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]

    # 1. Delta_rem: u <= s, s <= 4u - 1 (i.e. -4u + s <= -1), 2u + 5s <= 3
    delta_rem = clip_polygon(box, F(1), F(-1), F(0))
    delta_rem = clip_polygon(delta_rem, F(-4), F(1), F(-1))
    delta_rem = clip_polygon(delta_rem, F(2), F(5), F(3))
    area_rem = poly_area(delta_rem)
    assert area_rem == F(1, 231)

    # 2. S306 §B triangle: Delta_rem cap {14u + 8s >= 9, u + 6s >= 3}
    s306b = clip_polygon(delta_rem, F(-14), F(-8), F(-9))
    s306b = clip_polygon(s306b, F(-1), F(-6), F(-3))
    area_s306b = poly_area(s306b)
    assert area_s306b == F(1, 6384)

    # 3. p=5 post-S300+S302 (Chen Thm 12.1: 5s - 3u < 1 covered -> remaining 5s - 3u >= 1, i.e. 3u - 5s <= -1)
    p5_post_chen = clip_polygon(delta_rem, F(3), F(-5), F(-1))
    area_p5_chen = poly_area(p5_post_chen)

    # 4. p=5 post-Shen Prop 2.13(b) (21s - 11u < 5 covered -> remaining 21s - 11u >= 5, i.e. 11u - 21s <= -5)
    p5_post_213 = clip_polygon(delta_rem, F(11), F(-21), F(-5))
    area_p5_213 = poly_area(p5_post_213)
    # Verify p5_post_213 is strictly contained in p5_post_chen (on Delta_rem)
    p5_diff_check = clip_polygon(p5_post_213, F(-3), F(5), F(1))
    assert poly_area(p5_diff_check) == F(0)

    # 5. Overlap of S306 §B with p=5 post-Prop-2.13(b):
    p5_s306b_overlap = clip_polygon(p5_post_213, F(-14), F(-8), F(-9))
    p5_s306b_overlap = clip_polygon(p5_s306b_overlap, F(-1), F(-6), F(-3))
    area_p5_s306b_overlap = poly_area(p5_s306b_overlap)

    # 6. p=5 remaining polygon AFTER S300 + S302 + Shen Prop 2.13(b) + S306 §B:
    # Since u + 6s >= 3 holds on all of p5_post_213 cap {14u + 8s >= 9}, verify!
    p5_14u8s = clip_polygon(p5_post_213, F(-14), F(-8), F(-9))
    assert poly_area(p5_14u8s) == area_p5_s306b_overlap
    p5_after_all = clip_polygon(p5_post_213, F(14), F(8), F(9))
    area_p5_after_all = poly_area(p5_after_all)
    assert area_p5_after_all + area_p5_s306b_overlap == area_p5_213

    # 7. Exact Pure-D non-injective / 3t >= m corner: 2u + 3s <= 2
    rem_3t_ge_m = clip_polygon(delta_rem, F(2), F(3), F(2))
    area_rem_3t_ge_m = poly_area(rem_3t_ge_m)
    p5_3t_ge_m = clip_polygon(p5_post_213, F(2), F(3), F(2))
    area_p5_3t_ge_m = poly_area(p5_3t_ge_m)

    # 8. Cross-check S304 Delta_ABC (5u + 23s >= 12) and S305 Target (*) (8u + 14s >= 9) on p5_post_213
    s304_abc = clip_polygon(delta_rem, F(-5), F(-23), F(-12))
    assert poly_area(s304_abc) == F(3, 7469)
    p5_s304_abc = clip_polygon(p5_post_213, F(-5), F(-23), F(-12))
    s305_star = clip_polygon(delta_rem, F(-8), F(-14), F(-9))
    assert poly_area(s305_star) == F(27, 19712)
    p5_s305_star = clip_polygon(p5_post_213, F(-8), F(-14), F(-9))

    def pack_poly(verts: list[tuple[Fraction, Fraction]], area: Fraction) -> dict:
        return {
            "vertices": verts_canon(verts),
            "area_exact": frac_str(area),
            "area_dec": dec_str(area, 8),
            "frac_of_Delta_rem": frac_str(f_div(area, area_rem)),
            "pct_of_Delta_rem": dec_str(f_div(area * 100, area_rem), 4),
        }

    return {
        "part_4a_s306b_W_C_audit": wc_audit,
        "part_4b_polytope_ledger": {
            "Delta_rem": pack_poly(delta_rem, area_rem),
            "S306_B_triangle": pack_poly(s306b, area_s306b),
            "p5_post_S300_S302_Chen12_1": pack_poly(p5_post_chen, area_p5_chen),
            "p5_post_Shen_Prop2_13b": pack_poly(p5_post_213, area_p5_213),
            "p5_Prop2_13b_cap_S306_B": pack_poly(p5_s306b_overlap, area_p5_s306b_overlap),
            "p5_remaining_after_Prop2_13b_and_S306_B": pack_poly(p5_after_all, area_p5_after_all),
            "Delta_rem_cap_3t_ge_m_2u3s_le_2": pack_poly(rem_3t_ge_m, area_rem_3t_ge_m),
            "p5_Prop2_13b_cap_3t_ge_m_2u3s_le_2": pack_poly(p5_3t_ge_m, area_p5_3t_ge_m),
            "S304_Delta_ABC": pack_poly(s304_abc, poly_area(s304_abc)),
            "p5_Prop2_13b_cap_S304_ABC": pack_poly(p5_s304_abc, poly_area(p5_s304_abc)),
            "S305_Target_Star_14s_8u_gt_9": pack_poly(s305_star, poly_area(s305_star)),
            "p5_Prop2_13b_cap_S305_Star": pack_poly(p5_s305_star, poly_area(p5_s305_star)),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="S308 Subagent 6 Zero-Float Red-Team Oracle")
    parser.add_argument("--reverse", action="store_true", help="Reverse all enumeration orders")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to write canonical JSON")
    args = parser.parse_args()
    rev = args.reverse

    self_path = __file__
    ast_counts = ast_zero_float_audit(self_path)
    script_sha256 = hashlib.sha256(Path(self_path).read_bytes()).hexdigest()

    exp1 = run_exp1_pure_d_and_order_b6(rev)
    exp2 = run_exp2_form_v_and_schatten6(rev)
    exp3 = run_exp3_weil_grh_4th_moment(rev)
    exp4 = run_exp4_s306b_and_polytopes(rev)

    payload = {
        "scout": "S308_SUB6_REDTEAM_ORACLE",
        "ast_zero_float_audit": ast_counts,
        "exp1_pure_D_and_order_B6": exp1,
        "exp2_S305_formV_and_schatten6": exp2,
        "exp3_weil_grh_4th_moment": exp3,
        "exp4_S306B_and_polytopes": exp4,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {
        "script_sha256": script_sha256,
        "payload_sha256": payload_sha256,
        "payload": payload,
    }
    text = json.dumps(out, sort_keys=True, indent=2)
    if args.json_out:
        Path(args.json_out).write_text(text, encoding="utf-8")
    print(f"AST_AUDIT={ast_counts}")
    print(f"SCRIPT_SHA256={script_sha256}")
    print(f"PAYLOAD_SHA256={payload_sha256}")
    print(f"JSON_BYTES={len(text)}")


if __name__ == "__main__":
    main()
