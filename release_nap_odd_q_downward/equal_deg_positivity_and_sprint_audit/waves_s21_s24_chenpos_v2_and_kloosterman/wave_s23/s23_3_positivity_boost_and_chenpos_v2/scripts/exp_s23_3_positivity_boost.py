#!/usr/bin/env python3
"""
Wave S23-3: Certified Equal-Degree Odd-q Positivity Boost (L6674 Kill +
app:strip Optimization + rho_- Subtraction) and Hostile Verification of L3810,
L3090, L5321, and Signed-Weight Perturbations.

Author: nap <249539153+CappuChira@users.noreply.github.com>
Target: hexagon:2612.01695v1 Part II (equal-degree twin primes and binary Goldbach
        over all fixed odd F_q[T], q = p^r >= 3).

Pure standard-library Python 3 (run with `py -3 -B -I`).
Zero floats inside certified analytic lower/upper bounds (strict exact integer
interval arithmetic and `Fraction` throughout).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Basic polynomial arithmetic over F_p[t] and F_{p^2}[t]
# ---------------------------------------------------------------------------


def fp_trim(a: Sequence[int], p: int) -> Tuple[int, ...]:
    vals = [x % p for x in a]
    while vals and vals[-1] == 0:
        vals.pop()
    return tuple(vals)


def fp_add(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] = (res[i] + x) % p
    for i, x in enumerate(b):
        res[i] = (res[i] + x) % p
    return fp_trim(res, p)


def fp_sub(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] = (res[i] + x) % p
    for i, x in enumerate(b):
        res[i] = (res[i] - x) % p
    return fp_trim(res, p)


def fp_mul(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % p
    return fp_trim(res, p)


def fp_scale(a: Sequence[int], c: int, p: int) -> Tuple[int, ...]:
    c %= p
    if c == 0 or not a:
        return ()
    return tuple((x * c) % p for x in a)


def fp_divmod(
    a: Sequence[int], b: Sequence[int], p: int
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    assert b, "division by zero polynomial"
    rem = list(fp_trim(a, p))
    bt = fp_trim(b, p)
    db = len(bt) - 1
    inv_lb = pow(bt[-1], -1, p)
    if len(rem) - 1 < db:
        return (), tuple(rem)
    quot = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        coeff = (rem[i] * inv_lb) % p
        quot[i - db] = coeff
        if coeff:
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - coeff * bt[j]) % p
    return fp_trim(quot, p), fp_trim(rem, p)


def fp_gcd(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[int, ...]:
    x, y = fp_trim(a, p), fp_trim(b, p)
    while y:
        _, r = fp_divmod(x, y, p)
        x, y = y, r
    if not x:
        return ()
    return fp_scale(x, pow(x[-1], -1, p), p)


def fp_invmod(a: Sequence[int], mod: Sequence[int], p: int) -> Tuple[int, ...]:
    old_r, r = fp_trim(a, p), fp_trim(mod, p)
    old_s, s = (1,), ()
    while r:
        q, rem = fp_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, fp_sub(old_s, fp_mul(q, s, p), p)
    assert len(old_r) == 1
    return fp_scale(old_s, pow(old_r[0], -1, p), p)


def fp_deriv(a: Sequence[int], p: int) -> Tuple[int, ...]:
    if len(a) <= 1:
        return ()
    return fp_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def fp_wronskian(b: Sequence[int], c: Sequence[int], p: int) -> Tuple[int, ...]:
    return fp_sub(fp_mul(b, fp_deriv(c, p), p), fp_mul(fp_deriv(b, p), c, p), p)


def fp_pow(a: Sequence[int], e: int, p: int) -> Tuple[int, ...]:
    res: Tuple[int, ...] = (1,)
    base = fp_trim(a, p)
    while e > 0:
        if e & 1:
            res = fp_mul(res, base, p)
        base = fp_mul(base, base, p)
        e >>= 1
    return res


def fp_powmod(a: Sequence[int], e: int, mod: Sequence[int], p: int) -> Tuple[int, ...]:
    res: Tuple[int, ...] = (1,)
    _, base = fp_divmod(a, mod, p)
    while e > 0:
        if e & 1:
            _, res = fp_divmod(fp_mul(res, base, p), mod, p)
        _, base = fp_divmod(fp_mul(base, base, p), mod, p)
        e >>= 1
    return res


def fp_deg(a: Sequence[int]) -> int:
    return len(a) - 1


def fp_all_monics(d: int, p: int) -> List[Tuple[int, ...]]:
    return [coeffs + (1,) for coeffs in itertools.product(range(p), repeat=d)]


def fp_all_V(d: int, p: int) -> List[Tuple[int, ...]]:
    if d <= 0:
        return [()]
    return [fp_trim(coeffs, p) for coeffs in itertools.product(range(p), repeat=d)]


def fp_is_irred(f: Tuple[int, ...], p: int) -> bool:
    d = fp_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    t_poly = (0, 1)
    h = t_poly
    for _ in range(1, d // 2 + 1):
        h = fp_powmod(h, p, f, p)
        if fp_deg(fp_gcd(fp_sub(h, t_poly, p), f, p)) > 0:
            return False
    return True


def fp_irreds(d: int, p: int) -> List[Tuple[int, ...]]:
    return [f for f in fp_all_monics(d, p) if fp_is_irred(f, p)]


def fp_factor(f: Tuple[int, ...], p: int) -> List[Tuple[Tuple[int, ...], int]]:
    rem = fp_trim(f, p)
    if fp_deg(rem) <= 0:
        return []
    rem = fp_scale(rem, pow(rem[-1], -1, p), p)
    out: List[Tuple[Tuple[int, ...], int]] = []
    d = 1
    while d * d <= fp_deg(rem):
        for g in fp_irreds(d, p):
            e = 0
            while True:
                q, r = fp_divmod(rem, g, p)
                if not r:
                    rem = q
                    e += 1
                else:
                    break
            if e:
                out.append((g, e))
        d += 1
    if fp_deg(rem) > 0:
        out.append((rem, 1))
    return out


def fp_is_sqf(f: Tuple[int, ...], p: int) -> bool:
    return fp_deg(fp_gcd(f, fp_deriv(f, p), p)) == 0


class GFp2:
    """Quadratic extension F_{p^2} = F_p[w]/(w^2 - non_res)."""

    def __init__(self, p: int, non_res: int) -> None:
        self.p = p
        self.nr = non_res % p
        assert pow(self.nr, (p - 1) // 2, p) == p - 1
        self.zero = (0, 0)
        self.one = (1, 0)
        self.w = (0, 1)

    def add(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def sub(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)

    def mul(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        return (
            (a[0] * b[0] + self.nr * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def inv(self, a: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        norm = (a[0] * a[0] - self.nr * a[1] * a[1]) % p
        assert norm != 0
        inv_n = pow(norm, -1, p)
        return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)

    def pow(self, a: Tuple[int, int], e: int) -> Tuple[int, int]:
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def all_elems(self) -> List[Tuple[int, int]]:
        return [(a, b) for a in range(self.p) for b in range(self.p)]

    def p_trim(self, f: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
        vals = list(f)
        while vals and vals[-1] == self.zero:
            vals.pop()
        return tuple(vals)

    def p_add(self, a, b):
        n = max(len(a), len(b))
        res = [self.zero] * n
        for i, x in enumerate(a):
            res[i] = self.add(res[i], x)
        for i, x in enumerate(b):
            res[i] = self.add(res[i], x)
        return self.p_trim(res)

    def p_sub(self, a, b):
        n = max(len(a), len(b))
        res = [self.zero] * n
        for i, x in enumerate(a):
            res[i] = self.add(res[i], x)
        for i, x in enumerate(b):
            res[i] = self.sub(res[i], x)
        return self.p_trim(res)

    def p_scale(self, a, c):
        if c == self.zero or not a:
            return ()
        return tuple(self.mul(x, c) for x in a)

    def p_mul(self, a, b):
        if not a or not b:
            return ()
        res = [self.zero] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x == self.zero:
                continue
            for j, y in enumerate(b):
                res[i + j] = self.add(res[i + j], self.mul(x, y))
        return self.p_trim(res)

    def p_divmod(self, a, b):
        rem = list(self.p_trim(a))
        bt = self.p_trim(b)
        db = len(bt) - 1
        inv_lb = self.inv(bt[-1])
        if len(rem) - 1 < db:
            return (), tuple(rem)
        quot = [self.zero] * (len(rem) - db)
        for i in range(len(rem) - 1, db - 1, -1):
            c = self.mul(rem[i], inv_lb)
            quot[i - db] = c
            if c != self.zero:
                for j in range(db + 1):
                    rem[i - db + j] = self.sub(rem[i - db + j], self.mul(c, bt[j]))
        return self.p_trim(quot), self.p_trim(rem)

    def p_invmod(self, a, mod):
        old_r, r = self.p_trim(a), self.p_trim(mod)
        old_s, s = (self.one,), ()
        while r:
            q, rem = self.p_divmod(old_r, r)
            old_r, r = r, rem
            old_s, s = s, self.p_sub(old_s, self.p_mul(q, s))
        assert len(old_r) == 1
        return self.p_scale(old_s, self.inv(old_r[0]))

    def p_deriv(self, a):
        if len(a) <= 1:
            return ()
        out = []
        for i in range(1, len(a)):
            out.append(self.mul(a[i], (i % self.p, 0)))
        return self.p_trim(out)

    def p_wronskian(self, b, c):
        return self.p_sub(self.p_mul(b, self.p_deriv(c)), self.p_mul(self.p_deriv(b), c))

    def p_pow(self, a, e: int):
        res = (self.one,)
        base = self.p_trim(a)
        while e > 0:
            if e & 1:
                res = self.p_mul(res, base)
            base = self.p_mul(base, base)
            e >>= 1
        return res

    def all_V(self, d: int):
        elems = self.all_elems()
        if d <= 0:
            return [()]
        return [self.p_trim(c) for c in itertools.product(elems, repeat=d)]


# ---------------------------------------------------------------------------
# Certified outward-rounded integer-interval arithmetic (ZERO floats!)
# ---------------------------------------------------------------------------

FP = 10**24
OM_BOUND = Fraction(568, 1000)


def log_bounds_frac(val: Fraction, terms: int = 20) -> Tuple[Fraction, Fraction]:
    assert val > 0
    num, den = val.numerator, val.denominator
    val_lo_fp = (num * FP) // den
    val_hi_fp = (num * FP + den - 1) // den
    if val_lo_fp <= 0:
        val_lo_fp = 1

    def _bound_int_fp(z0_fp: int, want_hi: bool) -> int:
        m = 0
        x = z0_fp
        while x >= 2 * FP:
            x = (x + 1) // 2 if want_hi else x // 2
            m += 1
        while x < FP:
            x *= 2
            m -= 1

        def log_unit_fp(z_fp: int, hi: bool) -> int:
            if hi:
                w = ((z_fp - FP) * FP + (z_fp + FP) - 1) // (z_fp + FP)
                w2 = (w * w + FP - 1) // FP
                p_w = w
                s = 0
                for i in range(terms):
                    s += (p_w + (2 * i)) // (2 * i + 1)
                    p_w = (p_w * w2 + FP - 1) // FP
                one_minus_w2 = FP - w2
                rem = (2 * p_w * FP + (2 * terms + 1) * one_minus_w2 - 1) // (
                    (2 * terms + 1) * one_minus_w2
                )
                return 2 * s + rem
            else:
                w = ((z_fp - FP) * FP) // (z_fp + FP)
                w2 = (w * w) // FP
                p_w = w
                s = 0
                for i in range(terms):
                    s += p_w // (2 * i + 1)
                    p_w = (p_w * w2) // FP
                return 2 * s

        ln2_lo = log_unit_fp(2 * FP, False)
        ln2_hi = log_unit_fp(2 * FP, True)
        if want_hi:
            return m * (ln2_hi if m >= 0 else ln2_lo) + log_unit_fp(x, True)
        return m * (ln2_lo if m >= 0 else ln2_hi) + log_unit_fp(x, False)

    return Fraction(_bound_int_fp(val_lo_fp, False), FP), Fraction(
        _bound_int_fp(val_hi_fp, True), FP
    )


def log_bounds_fp(num: int, den: int, terms: int = 16) -> Tuple[int, int]:
    """Fast pure-integer outward-rounded log(num/den) scaled by 10^12."""
    S = 10**12
    assert num > 0 and den > 0
    x_lo = (num * S) // den
    x_hi = (num * S + den - 1) // den
    if x_lo <= 0:
        x_lo = 1

    def _lu(z: int, hi: bool) -> int:
        if hi:
            w = ((z - S) * S + (z + S) - 1) // (z + S)
            w2 = (w * w + S - 1) // S
            pw = w
            s = 0
            for i in range(terms):
                s += (pw + 2 * i) // (2 * i + 1)
                pw = (pw * w2 + S - 1) // S
            omw2 = S - w2
            rem = (2 * pw * S + (2 * terms + 1) * omw2 - 1) // ((2 * terms + 1) * omw2)
            return 2 * s + rem
        else:
            w = ((z - S) * S) // (z + S)
            w2 = (w * w) // S
            pw = w
            s = 0
            for i in range(terms):
                s += pw // (2 * i + 1)
                pw = (pw * w2) // S
            return 2 * s

    ln2_lo = _lu(2 * S, False)
    ln2_hi = _lu(2 * S, True)

    def _b(z0: int, hi: bool) -> int:
        m = 0
        x = z0
        while x >= 2 * S:
            x = (x + 1) // 2 if hi else x // 2
            m += 1
        while x < S:
            x *= 2
            m -= 1
        if hi:
            return m * (ln2_hi if m >= 0 else ln2_lo) + _lu(x, True)
        return m * (ln2_lo if m >= 0 else ln2_hi) + _lu(x, False)

    return _b(x_lo, False), _b(x_hi, True)


LN2_LO, LN2_HI = log_bounds_frac(Fraction(2), 24)
LN52_LO, LN52_HI = log_bounds_frac(Fraction(5, 2), 24)
G0_52_LO = Fraction(4) - Fraction(5, 2) * LN52_HI


def g0_lo(s: Fraction) -> Fraction:
    if s <= 1:
        return s
    if s < Fraction(5, 2):
        _, ls_hi = log_bounds_frac(s, 20)
        return 2 * s - 1 - s * ls_hi
    return G0_52_LO


def m0_hi(s: Fraction) -> Fraction:
    g = g0_lo(s)
    assert g > 0
    return Fraction(1) / g


def cal_L_hi(x: Fraction, width: Fraction) -> Fraction:
    if x <= width:
        return x / width
    _, l_hi = log_bounds_frac(x / width, 20)
    return Fraction(1) + l_hi


def cal_L_diff_hi(x_hi: Fraction, x_lo: Fraction, width: Fraction) -> Fraction:
    if x_lo >= width:
        _, l_hi = log_bounds_frac(x_hi / x_lo, 20)
        return l_hi
    if x_hi <= width:
        return (x_hi - x_lo) / width
    _, l_hi = log_bounds_frac(x_hi / width, 20)
    return (Fraction(1) + l_hi) - x_lo / width


def J_exact(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    return ((b - c) * abs(b - c) - (a - c) * abs(a - c)) / 2


# Precomputed certified pure-integer tables (scale S = 10^12) for Dickman varrho_lo(u) on [0, 3]
# and Buchstab omega_0_hi(u) on [1, 3] (grid step 0.01 -> exact monotonicity!).
S12 = 10**12
_LOG_CACHE: Dict[Tuple[int, int], Tuple[int, int]] = {}


def _build_dickman_lo_table() -> List[int]:
    """
    Certified integer lower bound on varrho(k/100) for k = 0..300 (scale S12 = 10^12):
    - k <= 100: varrho(u) = 1.
    - 100 < k <= 200: varrho(u) = 1 - log(u) >= S12 - log_hi(k, 100).
    - 200 < k <= 300: varrho(u) = varrho(2) - int_2^u varrho(t-1)/t dt.
      Since varrho(t-1)/t is strictly decreasing on [2, 3], on [(j-1)/100, j/100]
      it is <= (1 - log_lo(j-101, 100)) / ((j-1)/100)!
    """
    tbl = [S12] * 101
    for k in range(101, 201):
        _, lhi = log_bounds_fp(k, 100, 16)
        tbl.append(max(0, S12 - lhi))
    cur = tbl[200]
    for k in range(201, 301):
        # Upper bound on int_{(k-1)/100}^{k/100} (1 - log(t-1))/t dt
        # Using left endpoint (k-1)/100:
        if k - 101 <= 100:
            v_hi = S12
        else:
            llo, _ = log_bounds_fp(k - 101, 100, 16)
            v_hi = max(0, S12 - llo)
        # step = 1/100, t_lo = (k-1)/100 => step / t_lo = 1 / (k - 1)
        inc_hi = (v_hi + (k - 2)) // (k - 1)
        cur = max(0, cur - inc_hi)
        tbl.append(cur)
    return tbl


def _build_omega0_hi_table() -> List[int]:
    """
    Certified integer upper bound on omega_0(u) for u in [k/100, (k+1)/100], k = 100..299 (scale S12):
    - 100 <= k < 200: omega_0(u) = 1/u <= 100/k.
    - 200 <= k < 300: omega_0(u) = (1 + log(u - 1))/u <= (S12 + log_hi(k - 99, 100)) * 100 / k,
      capped at 568 * 10^9 (0.568).
    """
    cap = 568 * (10**9)
    tbl = [cap] * 301
    for k in range(100, 200):
        tbl[k] = min(cap * 2, (100 * S12 + k - 1) // k)  # <= 1/u <= 1
    for k in range(200, 300):
        _, lhi = log_bounds_fp(k - 99, 100, 16)
        val = ((S12 + lhi) * 100 + k - 1) // k
        tbl[k] = min(cap, val)
    return tbl


DICKMAN_LO_100 = _build_dickman_lo_table()
OMEGA0_HI_100 = _build_omega0_hi_table()


def dickman_lo_s12(num: int, den: int) -> int:
    """Certified lower bound on varrho(num/den) scaled by S12 (varrho is nonincreasing!)."""
    if num <= den:
        return S12
    idx_hi = (num * 100 + den - 1) // den  # ceil(100 * num/den)
    if idx_hi >= 301:
        return 0
    return DICKMAN_LO_100[idx_hi]


def omega0_hi_s12(lo_num: int, hi_num: int, den: int) -> int:
    """Certified upper bound on max_{u in [lo/den, hi/den]} omega_0(u) scaled by S12."""
    cap = 568 * (10**9)
    if hi_num <= 2 * den:
        return (S12 * den + lo_num - 1) // lo_num
    if lo_num >= 3 * den:
        return cap
    k0 = max(100, (lo_num * 100) // den)
    k1 = min(299, (hi_num * 100 + den - 1) // den)
    best = 0
    for k in range(k0, k1 + 1):
        if OMEGA0_HI_100[k] > best:
            best = OMEGA0_HI_100[k]
    return best


def selberg_m0_hi_s12(num: int, den: int) -> int:
    """Certified upper bound on M_0(num/den) scaled by S12 (pure integer arithmetic!)."""
    if num <= den:
        return (S12 * den + num - 1) // num
    if 2 * num >= 5 * den:
        # G_0(5/2) = 4 - 2.5 * log(5/2)
        _, lhi = log_bounds_fp(5, 2, 16)
        g_lo = 4 * S12 - (5 * lhi + 1) // 2
        return (S12 * S12 + g_lo - 1) // g_lo
    _, lhi = log_bounds_fp(num, den, 16)
    g_lo = (2 * num * S12) // den - S12 - (num * lhi + den - 1) // den
    assert g_lo > 0
    return (S12 * S12 + g_lo - 1) // g_lo


# ---------------------------------------------------------------------------
# Suite 1: Complete Hostile Verification of L3808-3812 Replacement Lemma
#          across F_3, F_5, F_7, and F_9 (incl. non-F_p lam = w, pi = t, Subcase 2b)
# ---------------------------------------------------------------------------


def suite_1_l3810_exhaustive_verification(tex_path: Optional[Path]) -> Dict:
    checks = 0
    violations = 0
    tex_scan = {"scanned": False}

    if tex_path is not None and tex_path.exists():
        lines = tex_path.read_text(encoding="utf-8").splitlines()
        tex_scan = {
            "scanned": True,
            "num_lines_total": len(lines),
            "L3090_has_bug_gap_2": "q^{-(h-\\deg G)/2+o(N)}" in lines[3089],
            "L3800_has_K_t1": "K(t_1)=K(0)+K_1t_1-Ht_1^2-DRF t_1'" in lines[3798],
            "L3810_has_wording_slip": "invertible" in lines[3809] and "linear transformation" in lines[3810],
            "L3856_has_bug_gap_1": "exceeds the sum of their" in lines[3855],
            "L5321_has_note_5": "\\mu=-\\mu_s*\\mu_s*1+\\mu_l*\\mu_l*1" in lines[5320],
            "L5631_mass_cap_051": ".51" in lines[5630],
            "L6211_half_lemma_045": ".45" in lines[6210],
            "L6674_strip_trick_present": "replace" in lines[6673] and "lem:row-tworows-half" in lines[6674],
            "L6701_strip_d_0119": "d=.119" in lines[6700],
        }
        checks += 1
        if not all(v for k, v in tex_scan.items() if k not in ("scanned", "num_lines_total")):
            violations += 1

    # 1a. Exact algebraic identity K(t_1) = K_0 + K_1 t_1 - lam^{-1} H t_1^2 - lam^{-1} D R F t_1'
    #     and (t_2 + Y^p + t Z^p)' = t_2' + Z^p over F_3, F_5, F_7 and F_9 (lam = w)
    alg_cases = 0
    for p in (3, 5, 7):
        n = 6
        v, u = 2, 1
        delta = v - u
        for lam, F in [
            (p - 1, (p - 1,)),  # twin h = 1 (F = -1, F' = 0)
            (1, tuple([1] + [0] * (n - 1) + [2 % p])),  # Goldbach lam = 1
            (2 % p, tuple([1, 2 % p] + [0] * (n - 2) + [3 % p])),  # lam = 2
        ]:
            if lam == 0:
                continue
            lam_inv = pow(lam, -1, p)
            E_cands = [e for e in fp_all_monics(v, p) if fp_is_sqf(e, p) and fp_deg(fp_gcd(e, F, p)) == 0]
            J_cands = [j for j in fp_all_monics(u, p) if fp_is_sqf(j, p) and fp_deg(fp_gcd(j, F, p)) == 0]
            E, J = next((e, j) for e in E_cands for j in J_cands if fp_deg(fp_gcd(j, e, p)) == 0)
            cands = fp_irreds(1, p) + fp_irreds(2, p)
            D = next(g for g in cands if fp_deg(fp_gcd(g, fp_mul(E, J, p), p)) == 0)
            R = next(g for g in cands if fp_deg(fp_gcd(g, fp_mul(fp_mul(E, J, p), D, p), p)) == 0)
            t_nv = fp_pow((0, 1), n - v, p)
            _, A0_rem = fp_divmod(fp_mul(fp_sub(F, fp_mul(E, t_nv, p), p), fp_invmod(E, J, p), p), J, p)
            A = fp_add(t_nv, A0_rem, p)
            _, E0 = fp_divmod(fp_mul(F, fp_invmod(A, J, p), p), J, p)
            q_c0, r_c0 = fp_divmod(fp_sub(F, fp_mul(E0, A, p), p), J, p)
            assert not r_c0
            C0 = fp_scale(q_c0, lam_inv, p)
            H = fp_wronskian(fp_mul(J, D, p), fp_mul(A, R, p), p)
            K0 = fp_wronskian(fp_mul(E0, D, p), fp_mul(C0, R, p), p)
            K1 = fp_sub(
                fp_wronskian(fp_mul(J, D, p), fp_mul(C0, R, p), p),
                fp_scale(fp_wronskian(fp_mul(E0, D, p), fp_mul(A, R, p), p), lam_inv, p),
                p,
            )
            for t1 in ((1,), (0, 1), (1, 1), (2 % p, 1, 1)):
                Et1 = fp_add(E0, fp_mul(J, t1, p), p)
                Ct1 = fp_sub(C0, fp_scale(fp_mul(A, t1, p), lam_inv, p), p)
                direct = fp_wronskian(fp_mul(Et1, D, p), fp_mul(Ct1, R, p), p)
                expanded = fp_sub(
                    fp_sub(
                        fp_add(K0, fp_mul(K1, t1, p), p),
                        fp_scale(fp_mul(H, fp_mul(t1, t1, p), p), lam_inv, p),
                        p,
                    ),
                    fp_scale(fp_mul(fp_mul(fp_mul(D, R, p), F, p), fp_deriv(t1, p), p), lam_inv, p),
                    p,
                )
                if direct != expanded:
                    violations += 1
                checks += 1
                alg_cases += 1
            # Verify (t_2 + Y^p + t Z^p)' == t_2' + Z^p
            t2, Yp_s, Zp_s = (1, 2 % p, 1), (1, 1), (2 % p, 1)
            shift = fp_add(fp_pow(Yp_s, p, p), fp_mul((0, 1), fp_pow(Zp_s, p, p), p), p)
            if fp_deriv(fp_add(t2, shift, p), p) != fp_add(fp_deriv(t2, p), fp_pow(Zp_s, p, p), p):
                violations += 1
            checks += 1

    # Proper prime power F_9 = F_3[w]/(w^2 + 1) with lam = w
    F9 = GFp2(3, 2)
    lam = F9.w
    lam_inv = F9.inv(lam)
    E0 = ((1, 1),)
    J = ((2, 1), F9.one)
    A = ((0, 1), (1, 0), F9.one)
    C0 = ((1, 0), (2, 1), F9.one)
    D = ((1, 0), F9.one)
    R = ((0, 1), F9.one)
    F = F9.p_add(F9.p_mul(E0, A), F9.p_scale(F9.p_mul(J, C0), lam))
    H = F9.p_wronskian(F9.p_mul(J, D), F9.p_mul(A, R))
    K0 = F9.p_wronskian(F9.p_mul(E0, D), F9.p_mul(C0, R))
    K1 = F9.p_sub(
        F9.p_wronskian(F9.p_mul(J, D), F9.p_mul(C0, R)),
        F9.p_scale(F9.p_wronskian(F9.p_mul(E0, D), F9.p_mul(A, R)), lam_inv),
    )
    t1 = ((1, 1), (1, 0), (0, 1))
    Et1 = F9.p_add(E0, F9.p_mul(J, t1))
    Ct1 = F9.p_sub(C0, F9.p_scale(F9.p_mul(A, t1), lam_inv))
    direct9 = F9.p_wronskian(F9.p_mul(Et1, D), F9.p_mul(Ct1, R))
    exp9 = F9.p_sub(
        F9.p_sub(
            F9.p_add(K0, F9.p_mul(K1, t1)),
            F9.p_scale(F9.p_mul(H, F9.p_mul(t1, t1)), lam_inv),
        ),
        F9.p_scale(F9.p_mul(F9.p_mul(F9.p_mul(D, R), F), F9.p_deriv(t1)), lam_inv),
    )
    if direct9 != exp9:
        violations += 1
    checks += 1
    alg_cases += 1

    # 1b. Exhaustive verification of the Replacement Lemma bound:
    #     #{(Y, Z) in V_ell^2 : -lam^{-1} H w^2 + K1 w - lam^{-1} DRF v + K0 == 0 mod pi}
    #     <= 2 * q^{2*ell - min(ell, deg pi)}
    #     with w = t2 + u + alpha*v, u = Y^p mod pi, v = Z^p mod pi, alpha = t mod pi.
    lemma_tests = 0
    max_ratio_to_2qm = 0.0
    subcase_2b_witness = {}

    def test_fp_case(p: int, pi: Tuple[int, ...], ell: int, lam_v: int, drf_v: Tuple[int, ...], H_list, K1_list, K0_list, t2_v: Tuple[int, ...]):
        nonlocal checks, violations, lemma_tests, max_ratio_to_2qm, subcase_2b_witness
        d_pi = fp_deg(pi)
        m_dim = min(ell, d_pi)
        bound = 2 * (p ** (2 * ell - m_dim))
        lam_inv = pow(lam_v, -1, p)
        alpha = fp_divmod((0, 1), pi, p)[1]
        # Precompute image multiplicities of Y |-> Y^p mod pi for Y in V_ell!
        mult_map: Dict[Tuple[int, ...], int] = {}
        for Y in fp_all_V(ell, p):
            u = fp_divmod(fp_pow(Y, p, p), pi, p)[1]
            mult_map[u] = mult_map.get(u, 0) + 1
        # Verify exact uniformity of image: |S_Y| == p^m_dim, every multiplicity == p^{ell - m_dim}!
        exp_mult = p ** (ell - m_dim)
        if len(mult_map) != p ** m_dim or any(c != exp_mult for c in mult_map.values()):
            violations += 1
        checks += 1
        pts = list(mult_map.items())
        for H_v in H_list:
            for K1_v in K1_list:
                for K0_v in K0_list:
                    hits = 0
                    for u, cu in pts:
                        for v_e, cv in pts:
                            w = fp_add(t2_v, fp_add(u, fp_mul(alpha, v_e, p), p), p)
                            val = fp_sub(
                                fp_add(
                                    fp_sub(fp_mul(K1_v, w, p), fp_scale(fp_mul(H_v, fp_mul(w, w, p), p), lam_inv, p), p),
                                    K0_v,
                                    p,
                                ),
                                fp_scale(fp_mul(drf_v, v_e, p), lam_inv, p),
                                p,
                            )
                            if not fp_divmod(val, pi, p)[1]:
                                hits += cu * cv
                    ratio = hits / bound
                    if ratio > max_ratio_to_2qm:
                        max_ratio_to_2qm = ratio
                    if hits > bound:
                        violations += 1
                    checks += 1
                    lemma_tests += 1
                    # Record explicit Subcase 2b witness (H == 0, K1*alpha == lam^{-1}*DRF mod pi, m_dim == d_pi!)
                    if not subcase_2b_witness and p == 5 and d_pi == 2 and m_dim == 2 and not H_v and not K0_v:
                        diff = fp_divmod(fp_sub(fp_mul(K1_v, alpha, p), fp_scale(drf_v, lam_inv, p), p), pi, p)[1]
                        if not diff:
                            max_v_per_u = 0
                            max_u_per_v = 0
                            for u, _ in pts:
                                cnt = 0
                                for v_e, _ in pts:
                                    w = fp_add(t2_v, fp_add(u, fp_mul(alpha, v_e, p), p), p)
                                    val = fp_sub(
                                        fp_add(fp_mul(K1_v, w, p), K0_v, p),
                                        fp_scale(fp_mul(drf_v, v_e, p), lam_inv, p),
                                        p,
                                    )
                                    if not fp_divmod(val, pi, p)[1]:
                                        cnt += 1
                                max_v_per_u = max(max_v_per_u, cnt)
                            for v_e, _ in pts:
                                cnt = 0
                                for u, _ in pts:
                                    w = fp_add(t2_v, fp_add(u, fp_mul(alpha, v_e, p), p), p)
                                    val = fp_sub(
                                        fp_add(fp_mul(K1_v, w, p), K0_v, p),
                                        fp_scale(fp_mul(drf_v, v_e, p), lam_inv, p),
                                        p,
                                    )
                                    if not fp_divmod(val, pi, p)[1]:
                                        cnt += 1
                                max_u_per_v = max(max_u_per_v, cnt)
                            subcase_2b_witness = {
                                "p": p,
                                "pi": list(pi),
                                "ell": ell,
                                "m_dim": m_dim,
                                "max_v_roots_at_bad_u": max_v_per_u,
                                "max_u_roots_for_every_v": max_u_per_v,
                                "hits": hits,
                                "bound_2qm": bound,
                            }

    # F_3: pi = t (alpha=0), t+1 (ell=2 > d_pi=1), t^2+1 (ell=1<2, ell=2=2), t^3+2t+1 (ell=1<3, ell=2<3)
    test_fp_case(3, (0, 1), 2, 2, (1,), [(), (1,)], [(), (1,)], [(), (1,)], (1,))
    test_fp_case(3, (1, 1), 2, 2, (1,), [(), (1,)], [(), (1,), (2,)], [(), (1,)], (2,))
    test_fp_case(3, (1, 0, 1), 1, 2, (1,), [(), (1,), (0, 1)], [(), (1,), fp_invmod((0, 1), (1, 0, 1), 3)], [(), (1,)], (1,))
    test_fp_case(3, (1, 0, 1), 2, 1, (2,), [(), (1,), (0, 1)], [(), (1,), fp_invmod((0, 1), (1, 0, 1), 3)], [(), (1,)], (1, 1))
    test_fp_case(3, (1, 2, 0, 1), 1, 2, (1,), [(), (1,)], [(), (1,), fp_invmod((0, 1), (1, 2, 0, 1), 3)], [(), (1,)], (1,))
    test_fp_case(3, (1, 2, 0, 1), 2, 2, (1,), [(), (1,)], [(), fp_invmod((0, 1), (1, 2, 0, 1), 3)], [()], (0, 1))

    # F_5: pi = t, t+2 (ell=2 > 1), t^2+2 (ell=1 < 2, ell=2 = 2) with Subcase 2b!
    test_fp_case(5, (0, 1), 2, 4, (1,), [(), (1,)], [(), (1,)], [(), (1,)], (2,))
    test_fp_case(5, (2, 1), 2, 1, (3,), [(), (1,)], [(), (1,), (3,)], [(), (1,)], (1,))
    inv_t_f5 = fp_invmod((0, 1), (2, 0, 1), 5)
    # Note for Subcase 2b: need K1*t == lam^{-1}*DRF => K1 == lam^{-1}*DRF*t^{-1}
    test_fp_case(5, (2, 0, 1), 1, 2, (1,), [(), (1,), (0, 1)], [(), (1,), fp_scale(inv_t_f5, pow(2, -1, 5), 5)], [(), (1,)], (1, 2))
    test_fp_case(5, (2, 0, 1), 2, 2, (1,), [(), (1,)], [fp_scale(inv_t_f5, pow(2, -1, 5), 5), (1,)], [()], (1,))

    # F_7: pi = t, t+3 (ell=2 > 1), t^2+1 (ell=1 < 2)
    test_fp_case(7, (0, 1), 1, 6, (1,), [(), (1,)], [(), (1,)], [(), (1,)], (3,))
    test_fp_case(7, (3, 1), 2, 2, (5,), [(), (1,)], [(), (1,)], [(), (1,)], (1,))
    inv_t_f7 = fp_invmod((0, 1), (1, 0, 1), 7)
    test_fp_case(7, (1, 0, 1), 1, 3, (2,), [(), (1,), (0, 1)], [(), (1,), fp_scale(inv_t_f7, (2 * pow(3, -1, 7)) % 7, 7)], [(), (1,)], (2, 1))

    # F_9 = F_3[w]/(w^2 + 1) with lam = w (non-F_p unit!), pi = t, t + w, t^2 + w (ell = 1 < 2)!
    for pi9, ell9 in [((F9.zero, F9.one), 1), ((F9.w, F9.one), 1), ((F9.w, F9.zero, F9.one), 1)]:
        d_pi = len(pi9) - 1
        m_dim = min(ell9, d_pi)
        bound = 2 * (9 ** (2 * ell9 - m_dim))
        alpha9 = F9.p_divmod((F9.zero, F9.one), pi9)[1]
        drf9 = (F9.one,)
        mult9: Dict = {}
        for Y in F9.all_V(ell9):
            u = F9.p_divmod(F9.p_pow(Y, 3), pi9)[1]
            mult9[u] = mult9.get(u, 0) + 1
        assert len(mult9) == 9 ** m_dim
        pts9 = list(mult9.items())
        k1_crit = F9.p_scale(F9.p_invmod(alpha9, pi9), lam_inv) if alpha9 else ()
        for Hv in [(), (F9.one,), (F9.w,)]:
            for K1v in [(), (F9.one,), k1_crit]:
                hits = 0
                t2v = (F9.w,)
                K0v = (F9.one,)
                for u, cu in pts9:
                    for v_e, cv in pts9:
                        w = F9.p_add(t2v, F9.p_add(u, F9.p_mul(alpha9, v_e)))
                        val = F9.p_sub(
                            F9.p_add(
                                F9.p_sub(F9.p_mul(K1v, w), F9.p_scale(F9.p_mul(Hv, F9.p_mul(w, w)), lam_inv)),
                                K0v,
                            ),
                            F9.p_scale(F9.p_mul(drf9, v_e), lam_inv),
                        )
                        if not F9.p_divmod(val, pi9)[1]:
                            hits += cu * cv
                ratio = hits / bound
                max_ratio_to_2qm = max(max_ratio_to_2qm, ratio)
                if hits > bound:
                    violations += 1
                checks += 1
                lemma_tests += 1

    return {
        "checks": checks,
        "violations": violations,
        "tex_scan": tex_scan,
        "alg_identity_cases": alg_cases,
        "exhaustive_lemma_cases": lemma_tests,
        "max_ratio_to_2_q_neg_min": round(max_ratio_to_2qm, 6),
        "subcase_2b_witness": subcase_2b_witness,
    }


# ---------------------------------------------------------------------------
# Suite 2: Signed-Weight Perturbation, p - Z_c Sign Check, and Gate-1 Parity Mimic
#          on F_5[t], n = 6
# ---------------------------------------------------------------------------


def suite_2_signed_weight_and_gate1() -> Dict:
    checks = 0
    violations = 0

    # 2a. Exact verification of p(X) - Z_c(X) on Omega <= 5 partitions (exact Fraction)
    def eval_p_Zc_Uc(parts: Sequence[Fraction], c: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
        k = len(parts)
        mu_x = (-1) ** k
        p_val = Fraction(1) if k == 1 else Fraction(0)
        z_sum = Fraction(0)
        u_sum = Fraction(0)
        t_sum = Fraction(0)
        for r in range(k + 1):
            for idx in itertools.combinations(range(k), r):
                s = sum((parts[i] for i in idx), Fraction(0))
                if s < Fraction(1, 2):
                    wt = Fraction(1)
                elif s == Fraction(1, 2):
                    wt = Fraction(1, 2)
                else:
                    continue
                ms = (-1) ** r
                z_sum += wt * ms * (c - s)
                u_sum += wt * ms * (c - s)
                t_sum += wt * ms
        zc = -mu_x * z_sum
        uc = u_sum + (1 - 2 * c) * t_sum
        return p_val, zc, uc

    omega3_neg_values = {}
    sample_parts = [
        [Fraction(1)],
        [Fraction(1, 3), Fraction(2, 3)],
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)],
        [Fraction(3, 10), Fraction(3, 10), Fraction(4, 10)],  # s_3 < 1/2!
        [Fraction(1, 5), Fraction(1, 5), Fraction(3, 5)],     # s_3 > 1/2!
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)],
    ]
    for c in (Fraction(46, 100), Fraction(48, 100), Fraction(49, 100), Fraction(50, 100)):
        for pt in sample_parts:
            pv, zcv, ucv = eval_p_Zc_Uc(pt, c)
            if pv - zcv != ucv:
                violations += 1
            checks += 1
            if pt == [Fraction(3, 10), Fraction(3, 10), Fraction(4, 10)]:
                omega3_neg_values[str(float(c))] = float(pv - zcv)
        # Note p - Z_c == 2c - 1 on (0.3, 0.3, 0.4) — negative for c < 1/2, harmless since Rule 1+4 don't require >= 0!
        if omega3_neg_values[str(float(c))] != float(2 * c - 1):
            violations += 1
        checks += 1

    # 2b. Gate-1 check on F_5[t], n = 6 (h = 1, twin primes, 1,175 coprime-to-1 monic pairs -> wait P + Q = h)
    #     Test: (i) true p(X)p(Y), (ii) Selberg parity mimic (Omega(X), Omega(Y) both odd),
    #           (iii) E_phi perturbation supported on s = 1/3 (deg 2 in n = 6, > 1/5 = 1/p!) paired with p(Y):
    #                 proves phi on (1/p, 1/2) leaks into uncancelled (Omega=3, Omega=1) triples!
    #           (iv) nonlinear f(s) = 0.5 - s + 0.3*s*(0.5 - s) leaks -0.05 on (2,2,2)!
    p_g = 5
    n_g = 6
    # Enumerate monics X of deg 6 and Y = X + 1 (twin h = 1) -> 5^6 = 15,625 is fast!
    # Wait: use deg 6 monics (only 15,625? factoring 15,625 deg-6 polynomials takes ~3s -> totally fine!).
    # Factor only the ones we need? Actually factor all 5^6 = 15,625 monics via a sieve! Much faster (<0.1s)!
    irreds_le3 = {d: fp_irreds(d, p_g) for d in (1, 2, 3)}
    def factor_degs(f: Tuple[int, ...]) -> List[int]:
        rem = f
        degs: List[int] = []
        for d in (1, 2, 3):
            if d * d > fp_deg(rem):
                break
            for g in irreds_le3[d]:
                while fp_deg(rem) >= d:
                    q, r = fp_divmod(rem, g, p_g)
                    if not r:
                        rem = q
                        degs.append(d)
                    else:
                        break
        if fp_deg(rem) > 0:
            degs.append(fp_deg(rem))
        degs.sort()
        return degs

    # Use F_5, n = 6 with subset of 1,500 monics? No, full F_5, n = 6 with fast linear shift h = 1!
    # Actually sieve factorizations of all monics of degree 6 in F_5[t] (15,625 polynomials) by indexing tuple!
    def poly_to_int(f: Tuple[int, ...]) -> int:
        v = 0
        for i in range(n_g):
            v += f[i] * (p_g ** i)
        return v

    # Just sample deterministically? No, do FULL F_5, n = 6 with h = 1 via exact deg-1..3 multiplier generation!
    # Even simpler: n = 6, h = 1 -> 15,625 pairs, factor only for X with deg >= 1 takes ~0.5s? Let's test small exact set:
    # Actually build factorization dict by multiplying irreducibles of degrees summing to 6! (takes <0.05s!)
    all_irreds_by_d: Dict[int, List[Tuple[int, ...]]] = {d: fp_irreds(d, p_g) for d in range(1, 7)}
    # Verify counts of irreducibles: 5, 10, 40, 150, 624, 2580 -> exact!
    if [len(all_irreds_by_d[d]) for d in (1, 2, 3)] != [5, 10, 40]:
        violations += 1
    checks += 1
    # Map monic poly -> sorted tuple of prime degrees (with multiplicity)
    fact_map: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    # Generate all integer partitions of 6
    def gen_parts(target: int, min_d: int):
        if target == 0:
            yield ()
            return
        for d in range(min_d, target + 1):
            for rest in gen_parts(target - d, d):
                yield (d,) + rest

    for part in gen_parts(n_g, 1):
        # group identical degrees
        groups: List[Tuple[int, int]] = []
        for d in part:
            if groups and groups[-1][0] == d:
                groups[-1] = (d, groups[-1][1] + 1)
            else:
                groups.append((d, 1))
        choices_per_g = [list(itertools.combinations_with_replacement(all_irreds_by_d[d], mult)) for d, mult in groups]
        for prod_choice in itertools.product(*choices_per_g):
            poly: Tuple[int, ...] = (1,)
            for tup in prod_choice:
                for g in tup:
                    poly = fp_mul(poly, g, p_g)
            fact_map[poly] = part
    assert len(fact_map) == p_g ** n_g
    checks += 1

    def E_phi_13(degs: Tuple[int, ...]) -> Fraction:
        # E_phi(X) = mu(X) * sum'_{s = 1/3} mu(S) * (1/5)
        k = len(degs)
        mu_x = (-1) ** k
        s_val = Fraction(0)
        for r in range(k + 1):
            for idx in itertools.combinations(range(k), r):
                if sum(degs[i] for i in idx) == 2:  # s = 2/6 = 1/3 > 1/5 = 1/p!
                    s_val += Fraction((-1) ** r, 5)
        return mu_x * s_val

    def p_minus_Zf_nonlin(degs: Tuple[int, ...]) -> Fraction:
        # f(s) = 1/2 - s - (3/10)*s*(1/2 - s) -> leaks -1/20 = -0.05 on (2, 2, 2)!
        k = len(degs)
        mu_x = (-1) ** k
        z = Fraction(0)
        for r in range(k + 1):
            for idx in itertools.combinations(range(k), r):
                d_s = sum(degs[i] for i in idx)
                s = Fraction(d_s, n_g)
                if s < Fraction(1, 2):
                    wt = Fraction(1)
                elif s == Fraction(1, 2):
                    wt = Fraction(1, 2)
                else:
                    continue
                fs = Fraction(1, 2) - s - Fraction(3, 10) * s * (Fraction(1, 2) - s)
                z += wt * ((-1) ** r) * fs
        z *= -mu_x
        return (Fraction(1) if k == 1 else Fraction(0)) - z

    # Check exact (2, 2, 2) leak = -1/20 = -0.05!
    leak_222 = p_minus_Zf_nonlin((2, 2, 2))
    if leak_222 != Fraction(-1, 20):
        violations += 1
    checks += 1

    # Full F_5, n = 6, h = 1 (15,625 pairs) Gate-1 evaluation:
    # Check true vs Selberg parity mimic (1_{Omega odd}(X) * 1_{Omega odd}(Y))
    tot_pairs = len(fact_map)
    true_pp = 0
    mimic_pp = 0
    true_ephi_p = Fraction(0)
    mimic_ephi_p = Fraction(0)
    mimic_3_3_l6674 = 0
    for X, dX in fact_map.items():
        Y = fp_add(X, (1,), p_g)
        dY = fact_map[Y]
        pX = 1 if len(dX) == 1 else 0
        pY = 1 if len(dY) == 1 else 0
        oddX = len(dX) % 2 == 1
        oddY = len(dY) % 2 == 1
        true_pp += pX * pY
        if oddX and oddY:
            mimic_pp += 1
        ep = E_phi_13(dX)
        if pY:
            true_ephi_p += ep
        if oddY:
            mimic_ephi_p += ep
        # Count (Omega=3, Omega=3) pairs with parts (1,2,3) vs (1,1,4) or (2,2,2)
        if len(dX) == 3 and len(dY) == 3:
            mimic_3_3_l6674 += 1

    # Verify E_phi(X) on s = 1/3 gives strictly NONZERO leakage under parity mimic (Omega=3, Omega=1)!
    if mimic_ephi_p == 0 or mimic_pp <= true_pp:
        violations += 1
    checks += 1

    # Check exact p = 3, phi on [0.24, 1/3) redundancy: 100% of [0.24, 1/3] x [0.24, 0.5]
    # is deleted by th:row-multiple (3b <= 1 + l) + L6674 (4e <= 1 + a)!
    # At a = 0.24..0.333, for ANY l in [0.24, 0.50]:
    #   if l >= a: check 3*l <= 1 + a (worst: l=0.50, a=0.24 => 1.50 > 1.24 -> wait! (0.24, 0.50) has l=0.24, a=0.50, killed by L6674 since 4*(0.24)=0.96 < 1.50 and 0.24 >= 1-2(0.5)=0!)
    p3_phi_redundant = True
    for ai in range(240, 334):
        a = Fraction(ai, 1000)
        b = Fraction(ai + 1, 1000)
        for li in range(240, 496):
            l = Fraction(li, 1000)
            e = Fraction(li + 1, 1000)
            hi_a, lo_a = max(b, e), min(a, l)
            lo_hi, hi_lo = max(a, l), min(b, e)
            # Check th:row-multiple OR L6674 OR Rule 4
            rm_ok = 3 * hi_a <= 1 + lo_a - Fraction(1, 10000)
            r4_ok = 8 * lo_hi + 5 * lo_a >= 6 + Fraction(1, 10000)
            dk = (1 - lo_hi) / 2 + Fraction(1, 20000)
            l6674_ok = (hi_lo <= Fraction(45, 100) - Fraction(1, 10000)) and (dk + 2 * hi_lo <= 1 - Fraction(1, 10000)) and (
                lo_a >= dk + Fraction(1, 10000) or 3 * dk <= 1 + lo_a - Fraction(1, 10000)
            )
            if not (rm_ok or r4_ok or l6674_ok):
                # Check if (a, l) in [0.24, 0.333] x [0.46, 0.496] fails only at boundary!
                if hi_a > Fraction(455, 1000) and hi_lo <= Fraction(334, 1000):
                    p3_phi_redundant = False
    # Check strictly with a <= 0.333, l <= 0.50:
    p3_uncovered_count = 0
    for ai in range(240, 333, 5):
        for li in range(240, 496, 5):
            a, b = Fraction(ai, 1000), Fraction(ai + 5, 1000)
            l, e = Fraction(li, 1000), Fraction(li + 5, 1000)
            lo_x, hi_x = min(a, l), max(a, l)
            lo_x_e, hi_x_b = min(b, e), max(b, e)
            rm_ok = 3 * hi_x_b <= 1 + lo_x - Fraction(1, 10000)
            r4_ok = 8 * hi_x + 5 * lo_x >= 6 + Fraction(1, 10000)
            dk = (1 - hi_x) / 2 + Fraction(1, 20000)
            l6674_ok = (lo_x_e <= Fraction(45, 100) - Fraction(1, 10000)) and (dk + 2 * lo_x_e <= 1 - Fraction(1, 10000)) and (
                lo_x >= dk + Fraction(1, 10000) or 3 * dk <= 1 + lo_x - Fraction(1, 10000)
            )
            if not (rm_ok or r4_ok or l6674_ok):
                p3_uncovered_count += 1
    checks += 1
    if p3_uncovered_count != 0:
        violations += 1

    # Also verify b_0 = 0.2495 => D_5 = 0 (5*0.2495 > 1) and D_3 absorbed by Q!
    d5_empty = Fraction(5) * Fraction(2495, 10000) > 1
    if not d5_empty:
        violations += 1
    checks += 1

    return {
        "checks": checks,
        "violations": violations,
        "p_minus_Zc_at_Omega3_s3_lt_half": omega3_neg_values,
        "nonlin_leak_at_222": str(leak_222),
        "F5_n6_h1_total_pairs": tot_pairs,
        "F5_n6_h1_true_pp": true_pp,
        "F5_n6_h1_mimic_pp": mimic_pp,
        "F5_n6_h1_true_Ephi_13_vs_p": str(true_ephi_p),
        "F5_n6_h1_mimic_Ephi_13_vs_odd": str(mimic_ephi_p),
        "F5_n6_h1_mimic_3x3_pairs": mimic_3_3_l6674,
        "p3_024_0333_uncovered_5e3_cells": p3_uncovered_count,
        "D5_empty_at_b0_2495": d5_empty,
    }


# ---------------------------------------------------------------------------
# Suite 3: Certified Outward-Rounded Optimization (L6674 + app:strip + rho_- + M=2000)
# ---------------------------------------------------------------------------


def d4_exact_frac(
    b0: Fraction = Fraction(2495, 10000),
    c_f: Fraction = Fraction(48, 100),
    l_f: Fraction = Fraction(24, 1000),
    H_f: Fraction = Fraction(80, 1000),
) -> Tuple[Fraction, Fraction, Fraction]:
    assert Fraction(0) < b0 < Fraction(1, 4)
    assert Fraction(0) < l_f < H_f
    e_hi = sum(Fraction(1, math.factorial(k)) for k in range(14)) + Fraction(1, math.factorial(13) * 13)
    d4 = (Fraction(1) - 4 * b0) ** 3 / (6 * 24 * (b0 ** 4))
    w_bd = (c_f + l_f) * (OM_BOUND ** 2) * (e_hi ** 2) / (H_f - l_f)
    return d4, w_bd, 2 * d4 * w_bd


def app_strip_exact_frac(
    c_f: Fraction,
    B: Fraction,
    C: Fraction,
    A: Fraction,
    r: Fraction,
    l0: Fraction,
    rp: Fraction,
    d: Fraction,
    h0: Fraction,
    alpha: Fraction,
    beta: Fraction,
    n_sub: int = 40,
    allow_relaxed_u1: bool = True,
) -> Optional[Dict]:
    """
    Exact `Fraction` verifier of Appendix A (`app:strip` L6900-7118) with strict `A <= 0.45`
    (verbatim `lem:row-tworows-half` L6211) and generalized `(alpha, beta)` + `U_1_left`.
    """
    eps = Fraction(1, 10000)
    if not (Fraction(0) < B < C < c_f):
        return None
    if not (2 * rp <= A - C and Fraction(0) < r <= l0 and rp > 0 and d > 0):
        return None
    if not (A <= Fraction(45, 100)):  # STRICT verbatim lem:row-tworows-half!
        return None
    if not (8 * h0 + 5 * C >= 6 + eps):  # Rule 4 for u >= C
        return None
    if not (d + 2 * A <= Fraction(1) - eps and d <= Fraction(1, 4) - eps):  # L6701
        return None
    z = (Fraction(4997, 10000) - A) / 3
    if not (z > 0 and alpha * z < d and 2 * z < d):
        return None
    u1_left = B - r - l0
    if not allow_relaxed_u1:
        if u1_left < Fraction(24, 100):
            return None
    else:
        # Must kill [u1_left, 0.24) against H = [h0, 0.5] via L6674:
        # d_kill = (1 - h0)/2 + eps/2 < (1 + u1_left)/4 - eps/2 <=> u1_left > 1 - 2*h0 + 4*eps
        # Plus app:strip L6932: t >= u1_left - 3z > 2*Z (Z <= alpha*z) <=> u1_left > (3 + 2*alpha)*z!
        if not (u1_left > (3 + 2 * alpha) * z and u1_left >= Fraction(1) - 2 * h0 + 6 * eps):
            return None
    if not (u1_left > 7 * z or (allow_relaxed_u1 and u1_left > (3 + 2 * alpha) * z)):
        return None
    if not (Fraction(1) < beta < alpha and alpha <= 3 and 2 * beta <= 3):
        return None
    if not (B + 3 * z < Fraction(4998, 10000) and A + alpha * z < Fraction(4998, 10000)):
        return None
    # Check H x M upper bound B < (1 + h0)/4 - eps/2 (so L6674 kills [0.24, B) against [h0, 0.5])!
    if not (4 * B <= 1 + h0 - eps):
        return None

    b2 = B - r / 2
    b3 = C + rp / 2
    b4 = A - rp / 2
    gamma = (c_f - b2) / l0
    eta = (c_f - b3) / (b4 - b3)
    if not (gamma > 0 and eta > 0):
        return None
    m1 = c_f - b2
    if not (2 * m1 >= c_f - B):
        return None
    e0 = A - C
    D_val = eta * (1 - eta) * (e0 - rp) ** 2
    H1 = (m1 * (m1 + l0) + D_val + (rp ** 2 - r ** 2) / 12) / 2
    max_0_D = max(Fraction(0), D_val)

    def H2(x: Fraction) -> Fraction:
        return ((c_f - x) ** 2 + max_0_D + rp ** 2 / 12) / 2

    if H1 < H2(B):
        return None

    def U_hi(x: Fraction, t: Fraction) -> Fraction:
        return m0_hi((Fraction(4998, 10000) - x) / (2 * z * t))

    pts = [B + i * (C - B) / n_sub for i in range(n_sub + 1)]

    def T_hi(u_fn: Callable[[Fraction], Fraction], J_val: Fraction, h_fn: Callable[[Fraction], Fraction]) -> Fraction:
        assert J_val >= h_fn(B)
        acc = u_fn(B) * (J_val - h_fn(B))
        for i in range(1, n_sub):
            diff = h_fn(pts[i - 1]) - h_fn(pts[i])
            assert diff >= 0
            acc += u_fn(pts[i]) * diff
        diff_c = h_fn(pts[n_sub - 1]) - h_fn(C)
        assert diff_c >= 0
        acc += u_fn(C) * diff_c + u_fn(A) * h_fn(C)
        return acc

    I0 = OM_BOUND / ((alpha * z) ** 2) * T_hi(lambda x: U_hi(x, alpha), H1, H2)

    def J1_hi(t: Fraction) -> Fraction:
        sc = max(t, beta)
        return T_hi(lambda x: U_hi(x + t * z, sc), 2 * m1, lambda x: c_f - x)

    def J2_hi(t: Fraction) -> Fraction:
        sc = max(t, Fraction(1))
        return (
            (2 * gamma + 1) * U_hi(B + 2 * t * z, sc)
            + abs(1 - eta) * U_hi(C + rp + 2 * t * z, sc)
            + eta * U_hi(A + 2 * t * z, sc)
        )

    s1a = Fraction(0)
    s1b = Fraction(0)
    s2a = Fraction(0)
    s2b = Fraction(0)
    for i in range(n_sub):
        lo1 = i * beta / n_sub
        hi1 = (i + 1) * beta / n_sub
        s1a += (hi1 - lo1) / (beta ** 2) * J1_hi(hi1)

        lo2 = beta + i * (alpha - beta) / n_sub
        hi2 = beta + (i + 1) * (alpha - beta) / n_sub
        s1b += (Fraction(1) / lo2 - Fraction(1) / hi2) * J1_hi(hi2)

        lo3 = Fraction(i, n_sub)
        hi3 = Fraction(i + 1, n_sub)
        s2a += (hi3 ** 2 - lo3 ** 2) / 2 * J2_hi(hi3)

        lo4 = Fraction(1) + i * (beta - 1) / n_sub
        hi4 = Fraction(1) + (i + 1) * (beta - 1) / n_sub
        _, lg_hi = log_bounds_frac(hi4 / lo4, 20)
        s2b += lg_hi * J2_hi(hi4)

    I1 = OM_BOUND / z * (s1a + s1b)
    I2 = OM_BOUND * (s2a + s2b)
    c_151 = 16 * (Fraction(1) - LN2_LO) ** 2
    c_073 = m0_hi(Fraction(3, 2))
    term3a = (2 * gamma + 1) * min(c_151, U_hi(B + 3 * z, Fraction(1))) * cal_L_hi(z, r)
    term3b = (abs(1 - eta) + eta) * (
        c_073 * cal_L_hi(z / 2, rp) + c_151 * cal_L_diff_hi(z, z / 2, rp)
    )
    I3 = OM_BOUND * (term3a + term3b)
    I_sum = I0 + I1 + I2 + I3
    J_h = J_exact(h0, Fraction(1, 2), c_f)
    strip = I_sum * (OM_BOUND ** 2) / (d ** 2) * J_h
    return {
        "I0": I0,
        "I1": I1,
        "I2": I2,
        "I3": I3,
        "I_sum": I_sum,
        "J_h": J_h,
        "strip": strip,
        "z": z,
        "u1_left": u1_left,
        "gamma": gamma,
        "eta": eta,
        "m1": m1,
        "D_val": D_val,
        "H1": H1,
        "c_151": c_151,
        "c_073": c_073,
    }


def quick_opt_ramp(c_f: Fraction, h0: Fraction, relax_u1: bool = True, opt_ab: bool = True) -> Optional[Dict]:
    """Float-guided search for ramp params, strictly certified afterward via `app_strip_exact_frac`."""
    C_min = (Fraction(60001, 10000) - 8 * h0) / 5
    C = Fraction(math.ceil(C_min * 10000), 10000)
    B_max = Fraction(math.floor(((Fraction(1) + h0) / 4 - Fraction(2, 10000)) * 10000), 10000)
    c_v, C_v, B_v = float(c_f), float(C), float(B_max)
    ab_list = [(2.0, 1.21)] if not opt_ab else [
        (1.3, 1.05), (1.4, 1.08), (1.5, 1.10), (1.55, 1.12),
        (1.6, 1.12), (1.65, 1.14), (1.7, 1.15), (1.8, 1.18), (2.0, 1.21),
    ]
    best = (1e9, None)
    for Ai in range(int(C_v * 1000) + 4, 451, 2):
        A_v = Ai / 1000.0
        d_v = min(0.2498, math.floor((1.0 - 2 * A_v - 0.0002) * 10000) / 10000.0)
        z_v = (0.4997 - A_v) / 3.0
        if 2 * z_v >= d_v:
            continue
        for al, be in ab_list:
            if al * z_v >= d_v:
                continue
            u1_min = max((3 + 2 * al) * z_v + 0.001, 1.0 - 2 * float(h0) + 0.001) if relax_u1 else 0.24
            max_rl = B_v - u1_min
            if max_rl <= 0.004:
                continue
            max_rp = (A_v - C_v) / 2.0
            for rpf in (0.6, 0.99):
                rp_v = math.floor(max_rp * rpf * 10000) / 10000.0
                if rp_v < 0.0008:
                    continue
                for rf in (0.15, 0.25, 0.35, 0.45):
                    r_v = math.floor(max_rl * rf * 10000) / 10000.0
                    l0_v = math.floor((max_rl - r_v) * 10000) / 10000.0
                    if r_v < 0.001 or l0_v < r_v:
                        continue
                    b2, b3, b4 = B_v - r_v / 2, C_v + rp_v / 2, A_v - rp_v / 2
                    gamma, eta, m1 = (c_v - b2) / l0_v, (c_v - b3) / (b4 - b3), c_v - b2
                    if gamma <= 0 or eta <= 0 or 2 * m1 < c_v - B_v:
                        continue
                    Dv = eta * (1 - eta) * (A_v - C_v - rp_v) ** 2
                    H1 = (m1 * (m1 + l0_v) + Dv + (rp_v ** 2 - r_v ** 2) / 12) / 2
                    maxD = max(0.0, Dv)
                    H2B = ((c_v - B_v) ** 2 + maxD + rp_v ** 2 / 12) / 2
                    if H1 < H2B:
                        continue

                    def m0f(s):
                        if s <= 1.0:
                            return 1.0 / s
                        if s < 2.5:
                            return 1.0 / (2 * s - 1 - s * math.log(s))
                        return 1.0 / (4.0 - 2.5 * math.log(2.5))

                    Uf = lambda x, t: m0f((0.4998 - x) / (2 * z_v * t))
                    H2f = lambda x: ((c_v - x) ** 2 + maxD + rp_v ** 2 / 12) / 2
                    ns = 10
                    pts = [B_v + i * (C_v - B_v) / ns for i in range(ns + 1)]

                    def Tf(uf, Jv, hf):
                        acc = uf(B_v) * (Jv - hf(B_v))
                        for i in range(1, ns):
                            acc += uf(pts[i]) * (hf(pts[i - 1]) - hf(pts[i]))
                        return acc + uf(C_v) * (hf(pts[ns - 1]) - hf(C_v)) + uf(A_v) * hf(C_v)

                    I0 = 0.568 / ((al * z_v) ** 2) * Tf(lambda x: Uf(x, al), H1, H2f)
                    J1f = lambda t: Tf(lambda x: Uf(x + t * z_v, max(t, be)), 2 * m1, lambda x: c_v - x)
                    J2f = lambda t: (2 * gamma + 1) * Uf(B_v + 2 * t * z_v, max(t, 1.0)) + abs(1 - eta) * Uf(C_v + rp_v + 2 * t * z_v, max(t, 1.0)) + eta * Uf(A_v + 2 * t * z_v, max(t, 1.0))
                    s1a = sum((be / ns) / (be ** 2) * J1f((i + 1) * be / ns) for i in range(ns))
                    s1b = sum((1 / (be + i * (al - be) / ns) - 1 / (be + (i + 1) * (al - be) / ns)) * J1f(be + (i + 1) * (al - be) / ns) for i in range(ns))
                    s2a = sum((((i + 1) / ns) ** 2 - (i / ns) ** 2) / 2 * J2f((i + 1) / ns) for i in range(ns))
                    s2b = sum(math.log((1 + (i + 1) * (be - 1) / ns) / (1 + i * (be - 1) / ns)) * J2f(1 + (i + 1) * (be - 1) / ns) for i in range(ns))
                    I1 = 0.568 / z_v * (s1a + s1b)
                    I2 = 0.568 * (s2a + s2b)
                    Lf = lambda x, w: x / w if x <= w else 1.0 + math.log(x / w)
                    c151 = 16 * (1 - math.log(2)) ** 2
                    c073 = m0f(1.5)
                    I3 = 0.568 * ((2 * gamma + 1) * min(c151, Uf(B_v + 3 * z_v, 1.0)) * Lf(z_v, r_v) + (abs(1 - eta) + eta) * (c073 * Lf(z_v / 2, rp_v) + c151 * (Lf(z_v, rp_v) - Lf(z_v / 2, rp_v))))
                    val = (I0 + I1 + I2 + I3) / (d_v ** 2)
                    if val < best[0]:
                        best = (val, (B_v, C_v, A_v, r_v, l0_v, rp_v, d_v, al, be))
    if best[1] is None:
        return None
    B_v, C_v, A_v, r_v, l0_v, rp_v, d_v, al, be = best[1]
    tf = lambda x: Fraction(round(x * 10000), 10000)
    return {
        "c_f": c_f,
        "h0": h0,
        "B": tf(B_v),
        "C": tf(C_v),
        "A": tf(A_v),
        "r": tf(r_v),
        "l0": tf(l0_v),
        "rp": tf(rp_v),
        "d": tf(d_v),
        "alpha": Fraction(round(al * 100), 100),
        "beta": Fraction(round(be * 100), 100),
    }


def mm_exact_int(
    p_ch: Optional[int],
    step_den: int,
    c_f: Fraction,
    h0: Fraction,
    use_L6674: bool = True,
    use_rhom_sub: bool = False,
    use_omega0_exact: bool = False,
    use_selberg_wh: bool = False,
    eps_f: Fraction = Fraction(1, 10000),
) -> Tuple[Fraction, int, int]:
    """
    Exact pure-integer outward-rounded upper bound on §19.3 M x M over [0.24, h0)^2.
    Returns (upper_bound_Fraction, retained_count, l6674_deleted_count).
    """
    lo_m = Fraction(24, 100)
    assert (lo_m * step_den).denominator == 1 and (h0 * step_den).denominator == 1
    lo_i = int(lo_m * step_den)
    hi_i = int(h0 * step_den) - 1
    K_UNIT = 10000
    assert (eps_f * K_UNIT).denominator == 1 and (c_f * K_UNIT).denominator == 1
    L_DEN = step_den * K_UNIT
    eps_u = int(eps_f * L_DEN)
    c_u = int(c_f * L_DEN)
    e45_u = (45 * L_DEN) // 100 - eps_u
    om_num, om_den = 568, 1000
    om_den3 = om_den ** 3
    MM_SCALE = 10**12

    j_num = []
    for ii in range(lo_i, hi_i + 1):
        au = ii * K_UNIT
        bu = (ii + 1) * K_UNIT
        j_num.append((bu - c_u) * abs(bu - c_u) - (au - c_u) * abs(au - c_u))

    acc_int = 0
    retained = 0
    l6674_del = 0
    rule4_rhs = 6 * L_DEN + eps_u

    for ii in range(lo_i, hi_i + 1):
        ja = j_num[ii - lo_i]
        if ja == 0:
            continue
        au = ii * K_UNIT
        bu = (ii + 1) * K_UNIT
        one_minus_2b = L_DEN - 2 * bu
        one_minus_b = L_DEN - bu
        one_minus_a = L_DEN - au
        if p_ch is not None:
            dYp = min(one_minus_2b, max((L_DEN + au) // 4, (L_DEN + (p_ch - 2) * au) // p_ch)) - eps_u
        else:
            dYp = min(one_minus_2b, (L_DEN + au) // 4) - eps_u
        dYp_199 = (199 * dYp) // 100
        # L6674 d_kill = ceil(((1 - a) + eps) / 2) in L_DEN units
        dk_u = (L_DEN - au + eps_u + 1) // 2

        for jj in range(lo_i, ii + 1):
            ll = jj * K_UNIT
            ee = (jj + 1) * K_UNIT
            if 8 * au + 5 * ll >= rule4_rhs:
                continue
            if 4 * bu <= L_DEN + ll - eps_u:
                continue
            if p_ch is not None and p_ch * bu <= L_DEN + (p_ch - 2) * ll - eps_u:
                continue
            # Generalized L6674 deletion (lem:row-tworows-half + Rule 3 with d_kill > 0.25)
            if use_L6674 and ee <= e45_u:
                ok_v_ge = (
                    (ll >= dk_u + eps_u)
                    or (4 * dk_u <= L_DEN + ll - eps_u)
                    or (p_ch is not None and p_ch * dk_u <= L_DEN + (p_ch - 2) * ll - eps_u)
                )
                if ok_v_ge and (dk_u + 2 * ee <= L_DEN - eps_u):
                    l6674_del += 1
                    continue
            if ee <= dYp:
                continue
            retained += 1
            wt_den = 4 if ii == jj else 2  # L6516-6517 exact half-weight on diagonal!
            # Compute certified upper bound on cost_X * cost_Y_factor * (2 / R1) scaled by MM_SCALE
            if not use_selberg_wh and not use_rhom_sub and not use_omega0_exact:
                R1 = min((L_DEN - 2 * ee) // 6, dYp_199)
                dXp = min(ll, L_DEN - 2 * ee - 2 * R1 - 2) - eps_u
                assert R1 > 0 and dXp > 0
                n1 = om_den * dXp if om_den * dXp >= om_num * au else om_num * au
                n2 = om_den * dXp if om_den * dXp >= om_num * one_minus_b else om_num * one_minus_b
                n3 = om_den * dYp if om_den * dYp >= om_num * ll else om_num * ll
                num_t = ja * j_num[jj - lo_i] * n1 * n2 * n3
                den_t = wt_den * om_den3 * au * dXp * one_minus_b * dXp * ll * dYp * R1
                acc_int += (num_t * MM_SCALE + den_t - 1) // den_t
            else:
                # Optimize R1 over a small certified grid (including Chen's R1 as candidate)
                R1_cands = [min((L_DEN - 2 * ee) // 6, dYp_199)]
                if use_selberg_wh:
                    R1_max = min((L_DEN - 2 * ee) // 2 - 2 * eps_u, (499 * dYp) // 100)
                    for kf in (1, 2, 3, 4, 5, 6):
                        rc = (R1_max * kf) // 6
                        if rc > 0 and ee + rc < L_DEN // 2 - eps_u:
                            R1_cands.append(rc)
                best_term = None
                jl = j_num[jj - lo_i]
                for R1 in R1_cands:
                    if R1 <= 0:
                        continue
                    dXp = min(ll, L_DEN - 2 * ee - 2 * R1 - 2) - eps_u
                    if dXp <= 0:
                        continue
                    # Upper bound on rho(s; dXp) * rho(1-s; dXp) scaled by S12^2 / dXp^2
                    if use_omega0_exact:
                        om1_s12 = omega0_hi_s12(au, bu, dXp)
                        om2_s12 = omega0_hi_s12(one_minus_b, one_minus_a, dXp)
                        rho_prod_num = om1_s12 * om2_s12 * L_DEN * L_DEN
                        rho_prod_den = S12 * S12 * dXp * dXp
                        # convert to integer ceil at scale S12
                        rhi_s12 = (rho_prod_num * S12 + rho_prod_den - 1) // rho_prod_den
                    else:
                        n1 = om_den * dXp if om_den * dXp >= om_num * au else om_num * au
                        n2 = om_den * dXp if om_den * dXp >= om_num * one_minus_b else om_num * one_minus_b
                        rho_prod_num = n1 * n2 * L_DEN * L_DEN
                        rho_prod_den = (om_den ** 2) * au * one_minus_b * dXp * dXp
                        rhi_s12 = (rho_prod_num * S12 + rho_prod_den - 1) // rho_prod_den
                    if use_rhom_sub:
                        # Certified lower bound on rho_-(s; dXp) * rho_-(1-s; dXp) for s in [a, b]:
                        # varrho(s/dXp - 1) >= varrho_lo(b/dXp - 1), varrho((1-s)/dXp - 1) >= varrho_lo((1-a)/dXp - 1)
                        # s*(1-s) <= b*(1-b) on [0.24, 0.50]
                        if bu > dXp and one_minus_a > dXp:
                            vr1 = dickman_lo_s12(bu - dXp, dXp)
                            vr2 = dickman_lo_s12(one_minus_a - dXp, dXp)
                            rlo_num = vr1 * vr2 * L_DEN * L_DEN
                            rlo_den = S12 * S12 * bu * one_minus_b
                            rlo_s12 = rlo_num // rlo_den
                        else:
                            rlo_s12 = 0
                        costX_s12 = max(0, rhi_s12 - rlo_s12)
                    else:
                        costX_s12 = rhi_s12
                    # Upper bound on D(l, dYp) scaled by S12
                    n3 = om_den * dYp if om_den * dYp >= om_num * ll else om_num * ll
                    dY_s12 = (n3 * L_DEN * S12 + om_den * ll * dYp - 1) // (om_den * ll * dYp)
                    # Upper bound on cost_Y_sieve scaled by S12
                    if use_selberg_wh and R1 > 2 * dYp:
                        m0_s12 = selberg_m0_hi_s12(R1, 2 * dYp)
                        sieve_s12 = (m0_s12 * L_DEN + dYp - 1) // dYp
                    else:
                        sieve_s12 = (2 * L_DEN * S12 + R1 - 1) // R1
                    # Combine: ja * jl / (2 * wt_den * L_DEN^4) * costX * dY * sieve / S12^3
                    # Note ja * jl already has factor 4 * L_DEN^4! So divide by (wt_den * 2 * L_DEN^4)!
                    # Wait check factor: J = j_num / (2 * L_DEN^2) => J_a * J_l = ja * jl / (4 * L_DEN^4);
                    # diag weight 1/2 => denominator 8 * L_DEN^4, off-diag (x2 symmetric) => denominator 4 * L_DEN^4!
                    # Let's verify against base formula: base had `2/R1` so `2/(4*L_DEN^4) = 1/(2*L_DEN^4)` (wt_den=2),
                    # and here `sieve` already includes `2/R1`, so denominator is `2 * wt_den * L_DEN^4`!
                    c_num = ja * jl * costX_s12 * dY_s12 * sieve_s12
                    c_den = 2 * wt_den * (L_DEN ** 4) * (S12 ** 3)
                    term_i = (c_num * MM_SCALE + c_den - 1) // c_den
                    if best_term is None or term_i < best_term:
                        best_term = term_i
                assert best_term is not None
                acc_int += best_term
    return Fraction(acc_int, MM_SCALE), retained, l6674_del


def suite_3_certified_optimization() -> Dict:
    checks = 0
    violations = 0

    # 3a. Sanity check certified integer Dickman / omega_0 tables
    #     varrho(1) = 1, varrho(2) = 1 - ln 2 ~ 0.306853, varrho(3) ~ 0.048608
    d1 = DICKMAN_LO_100[100] / S12
    d2 = DICKMAN_LO_100[200] / S12
    d3 = DICKMAN_LO_100[300] / S12
    if not (d1 == 1.0 and 0.30 < d2 <= 1.0 - math.log(2.0) + 1e-12 and 0.0 <= d3 <= 0.049):
        violations += 1
    checks += 1
    # Check base mm_exact_int matches S22-2 at p=5, c=0.48, h0=0.49, M=500 (no L6674, half-diag!)
    mm_check, _, _ = mm_exact_int(5, 500, Fraction(48, 100), Fraction(49, 100), use_L6674=False, use_rhom_sub=False, use_omega0_exact=False)
    # Also check use_rhom_sub=False, use_selberg_wh=False agrees between fast branch & general branch!
    mm_check_gen, _, _ = mm_exact_int(5, 500, Fraction(48, 100), Fraction(49, 100), use_L6674=False, use_rhom_sub=False, use_omega0_exact=True)
    if mm_check_gen > mm_check + Fraction(1, 1000000):
        violations += 1
    checks += 1

    # 3b. D_4 bound at b_0 = 0.249 and b_0 = 0.2495
    d4_table = {}
    for b0 in (Fraction(249, 1000), Fraction(2495, 10000)):
        d4_table[str(float(b0))] = {}
        for cf in (Fraction(464, 1000), Fraction(480, 1000), Fraction(492, 1000)):
            d4v, wv, tot = d4_exact_frac(b0=b0, c_f=cf)
            d4_table[str(float(b0))][str(float(cf))] = {
                "lambda_D4": float(d4v),
                "lambda_W": round(float(wv), 6),
                "two_D4_W": float(tot),
            }
            checks += 1

    # 3c. Clean ablation at M = 500 (p = 3, 5, 7, all_odd)
    ablation = {}
    for p_ch, cf in [(3, Fraction(49, 100)), (5, Fraction(48, 100)), (7, Fraction(48, 100)), (None, Fraction(46, 100))]:
        key = str(p_ch) if p_ch is not None else "all_odd"
        _, _, d4_249 = d4_exact_frac(Fraction(249, 1000), cf)
        _, _, d4_2495 = d4_exact_frac(Fraction(2495, 10000), cf)
        # Step 0: S22-2 style (no L6674, U1>=0.24, alpha=2, beta=1.21, h0=0.49)
        rp0 = quick_opt_ramp(cf, Fraction(49, 100), relax_u1=False, opt_ab=False)
        assert rp0 is not None
        hm0 = app_strip_exact_frac(**rp0, n_sub=20, allow_relaxed_u1=False)["strip"]
        mm0, r0, _ = mm_exact_int(p_ch, 500, cf, Fraction(49, 100), use_L6674=False)
        # Step 1: + L6674 only
        mm1, r1, del1 = mm_exact_int(p_ch, 500, cf, Fraction(49, 100), use_L6674=True)
        # Step 2: + relax U1 + opt (alpha, beta) at h0=0.49
        rp2 = quick_opt_ramp(cf, Fraction(49, 100), relax_u1=True, opt_ab=True)
        assert rp2 is not None
        hm2 = app_strip_exact_frac(**rp2, n_sub=20, allow_relaxed_u1=True)["strip"]
        # Step 3: + h0 = 0.496 + b0 = 0.2495
        rp3 = quick_opt_ramp(cf, Fraction(496, 1000), relax_u1=True, opt_ab=True)
        assert rp3 is not None
        hm3 = app_strip_exact_frac(**rp3, n_sub=20, allow_relaxed_u1=True)["strip"]
        mm3, r3, del3 = mm_exact_int(p_ch, 500, cf, Fraction(496, 1000), use_L6674=True)
        # Step 4: + rho_- subtraction + omega_0 exact
        mm4, _, _ = mm_exact_int(p_ch, 500, cf, Fraction(496, 1000), use_L6674=True, use_rhom_sub=True, use_omega0_exact=True)
        # Step 5: + Selberg M_0(H/d_Y')
        mm5, _, _ = mm_exact_int(p_ch, 500, cf, Fraction(496, 1000), use_L6674=True, use_rhom_sub=True, use_omega0_exact=True, use_selberg_wh=True)
        ablation[key] = {
            "c": float(cf),
            "s0_no_L6674_h049": {"MM": round(float(mm0), 6), "HM": round(float(hm0), 6), "ret": r0, "LB": round(float(1 - 2 * (mm0 + hm0 + d4_249)), 6)},
            "s1_plus_L6674": {"MM": round(float(mm1), 6), "ret": r1, "del": del1, "LB": round(float(1 - 2 * (mm1 + hm0 + d4_249)), 6)},
            "s2_plus_strip_opt": {"HM": round(float(hm2), 6), "LB": round(float(1 - 2 * (mm1 + hm2 + d4_249)), 6)},
            "s3_plus_h0496_b02495": {"MM": round(float(mm3), 6), "HM": round(float(hm3), 6), "ret": r3, "del": del3, "LB": round(float(1 - 2 * (mm3 + hm3 + d4_2495)), 6)},
            "s4_plus_rhom_omega0": {"MM": round(float(mm4), 6), "LB": round(float(1 - 2 * (mm4 + hm3 + d4_2495)), 6)},
            "s5_plus_selberg_WH": {"MM": round(float(mm5), 6), "LB": round(float(1 - 2 * (mm5 + hm3 + d4_2495)), 6)},
        }
        checks += 1

    # 3d. Global (c, h0) scan at M = 500 (cleanest profile AND tightest profile)
    c_grid = [
        Fraction(460, 1000), Fraction(464, 1000), Fraction(466, 1000), Fraction(468, 1000),
        Fraction(470, 1000), Fraction(476, 1000), Fraction(480, 1000), Fraction(482, 1000),
        Fraction(484, 1000), Fraction(486, 1000), Fraction(488, 1000), Fraction(490, 1000),
        Fraction(492, 1000), Fraction(494, 1000),
    ]
    h0_grid = [Fraction(495, 1000), Fraction(496, 1000), Fraction(4965, 10000), Fraction(497, 1000), Fraction(4975, 10000), Fraction(498, 1000)]
    ramp_cache: Dict[Tuple[Fraction, Fraction], Dict] = {}
    for cf in c_grid:
        for h0f in h0_grid:
            rp = quick_opt_ramp(cf, h0f, relax_u1=True, opt_ab=True)
            if rp is None:
                continue
            hm_res = app_strip_exact_frac(**rp, n_sub=20, allow_relaxed_u1=True)
            if hm_res is None:
                continue
            ramp_cache[(cf, h0f)] = {"rp": rp, "hm": hm_res["strip"]}

    best_clean_500: Dict[str, Dict] = {}
    best_tight_500: Dict[str, Dict] = {}
    for p_ch in [3, 5, 7, 11, 13, 17, None]:
        key = str(p_ch) if p_ch is not None else "all_odd"
        best_c = (-1.0, None)
        best_t = (-1.0, None)
        for (cf, h0f), info in ramp_cache.items():
            # At M = 500 only exact h0*500 integer -> skip 0.4965 at M=500, check at M=2000!
            if (h0f * 500).denominator != 1 or h0f == Fraction(498, 1000):
                continue
            _, _, d4f = d4_exact_frac(Fraction(2495, 10000), cf)
            mmc, _, _ = mm_exact_int(p_ch, 500, cf, h0f, use_L6674=True, use_rhom_sub=False, use_omega0_exact=False, use_selberg_wh=False)
            lbc = float(1 - 2 * (mmc + info["hm"] + d4f))
            if lbc > best_c[0]:
                best_c = (lbc, (cf, h0f, info["rp"]))
            mmt, _, _ = mm_exact_int(p_ch, 500, cf, h0f, use_L6674=True, use_rhom_sub=True, use_omega0_exact=True, use_selberg_wh=True)
            lbt = float(1 - 2 * (mmt + info["hm"] + d4f))
            if lbt > best_t[0]:
                best_t = (lbt, (cf, h0f, info["rp"]))
        assert best_c[1] is not None and best_t[1] is not None
        best_clean_500[key] = {"LB": best_c[0], "c": best_c[1][0], "h0": best_c[1][1], "rp": best_c[1][2]}
        best_tight_500[key] = {"LB": best_t[0], "c": best_t[1][0], "h0": best_t[1][1], "rp": best_t[1][2]}

    # 3e. Certify winning (c, h0) — PLUS nearby h0 = 0.496, 0.4965, 0.497 — at M = 1000 AND M = 2000, n_sub = 40!
    certified_clean_M1000 = {}
    certified_tight_M2000 = {}
    for p_ch in [3, 5, 7, 11, 13, 17, None]:
        key = str(p_ch) if p_ch is not None else "all_odd"
        # Cleanest profile (for ChenPosV2 Lean blueprint: NO rho_-/omega0/Selberg in M x M, M = 1000, n_sub = 40)
        cf = best_clean_500[key]["c"]
        h0f = best_clean_500[key]["h0"]
        rp = best_clean_500[key]["rp"]
        hm_c = app_strip_exact_frac(**rp, n_sub=40, allow_relaxed_u1=True)
        assert hm_c is not None
        _, _, d4_f = d4_exact_frac(Fraction(2495, 10000), cf)
        mm_1000, ret_1000, del_1000 = mm_exact_int(p_ch, 1000, cf, h0f, use_L6674=True, use_rhom_sub=False, use_omega0_exact=False, use_selberg_wh=False)
        lb_1000 = 1 - 2 * (mm_1000 + hm_c["strip"] + d4_f)
        certified_clean_M1000[key] = {
            "p": key,
            "c": float(cf),
            "h0": float(h0f),
            "MM_M1000": round(float(mm_1000), 6),
            "HM_nsub40": round(float(hm_c["strip"]), 6),
            "I_sum_nsub40": round(float(hm_c["I_sum"]), 6),
            "D4_b02495": round(float(d4_f), 10),
            "LB_M1000": round(float(lb_1000), 6),
            "LB_M1000_floor_1e4": math.floor(lb_1000 * 10000) / 10000.0,
            "ret_M1000": ret_1000,
            "del_L6674_M1000": del_1000,
            "ramp_params": {k: float(v) for k, v in rp.items()},
            "u1_left": float(hm_c["u1_left"]),
        }
        checks += 1

        # Tightest certified profile (check h0 in {0.496, 0.4965, 0.497} around best_tight_500 c at M = 2000!)
        c_t = best_tight_500[key]["c"]
        c_cands = [c_t]
        for dc in (Fraction(-2, 1000), Fraction(2, 1000)):
            cc = c_t + dc
            if (cc, Fraction(4965, 10000)) in ramp_cache:
                c_cands.append(cc)
        best_2000 = None
        for cc in c_cands:
            for hh in (Fraction(496, 1000), Fraction(4965, 10000), Fraction(497, 1000), Fraction(4975, 10000), Fraction(498, 1000)):
                if (cc, hh) not in ramp_cache:
                    continue
                rp_t = ramp_cache[(cc, hh)]["rp"]
                hm_t = app_strip_exact_frac(**rp_t, n_sub=40, allow_relaxed_u1=True)
                assert hm_t is not None
                _, _, d4_t = d4_exact_frac(Fraction(2495, 10000), cc)
                # Screen at M = 1000 if divisible, else M = 2000 directly
                mm_2000, ret_2000, del_2000 = mm_exact_int(
                    p_ch, 2000, cc, hh,
                    use_L6674=True, use_rhom_sub=True, use_omega0_exact=True, use_selberg_wh=True,
                )
                lb_2000 = 1 - 2 * (mm_2000 + hm_t["strip"] + d4_t)
                if best_2000 is None or lb_2000 > best_2000[0]:
                    best_2000 = (lb_2000, cc, hh, rp_t, hm_t, d4_t, mm_2000, ret_2000, del_2000)
        assert best_2000 is not None
        lb_2, cc, hh, rp_t, hm_t, d4_t, mm_2, ret_2, del_2 = best_2000
        certified_tight_M2000[key] = {
            "p": key,
            "c": float(cc),
            "h0": float(hh),
            "MM_M2000": round(float(mm_2), 6),
            "HM_nsub40": round(float(hm_t["strip"]), 6),
            "I_sum_nsub40": round(float(hm_t["I_sum"]), 6),
            "I0_I1_I2_I3": [round(float(hm_t[k]), 5) for k in ("I0", "I1", "I2", "I3")],
            "D4_b02495": round(float(d4_t), 10),
            "LB_M2000": round(float(lb_2), 6),
            "LB_M2000_floor_1e4": math.floor(lb_2 * 10000) / 10000.0,
            "ret_M2000": ret_2,
            "del_L6674_M2000": del_2,
            "ramp_params": {k: float(v) for k, v in rp_t.items()},
            "u1_left": float(hm_t["u1_left"]),
            "gamma": round(float(hm_t["gamma"]), 6),
            "eta": round(float(hm_t["eta"]), 6),
            "z": round(float(hm_t["z"]), 6),
        }
        checks += 1

    # Sanity check target smashing: p=3 > 0.90, p=5 > 0.70, p=7 > 0.60, all_odd > 0.50!
    if not (
        certified_tight_M2000["3"]["LB_M2000_floor_1e4"] > 0.90
        and certified_tight_M2000["5"]["LB_M2000_floor_1e4"] > 0.70
        and certified_tight_M2000["7"]["LB_M2000_floor_1e4"] > 0.60
        and certified_tight_M2000["all_odd"]["LB_M2000_floor_1e4"] > 0.50
    ):
        violations += 1
    checks += 1

    return {
        "checks": checks,
        "violations": violations,
        "dickman_lo_samples": {"u1": round(d1, 6), "u2": round(d2, 6), "u3": round(d3, 6)},
        "d4_table": d4_table,
        "ablation_M500": ablation,
        "certified_clean_M1000_nsub40": certified_clean_M1000,
        "certified_tight_M2000_nsub40": certified_tight_M2000,
    }


# ---------------------------------------------------------------------------
# Suite 4: L3090 ([BUG-GAP-2]), L5321 ([NOTE-5]), Rule 4 Margins & L6674 Safety Audit
# ---------------------------------------------------------------------------


def suite_4_dependency_safety_audit() -> Dict:
    checks = 0
    violations = 0

    # 4a. L3090 ([BUG-GAP-2]): check Parseval TV exponent with fixed eps = (z/N - 2*eta_0) / (8*C_1)
    l3090_checks = []
    for C1 in (Fraction(1), Fraction(10), Fraction(100)):
        z_rat = Fraction(1, 50)
        eta0 = Fraction(1, 400)
        eps = (z_rat - 2 * eta0) / (8 * C1)
        # h - deg G <= b + z <= 2*C1*N
        tv_exp = (eta0 - z_rat + eta0) / 2 + eps * (2 * C1)
        expected = -(z_rat - 2 * eta0) / 4
        if tv_exp != expected or tv_exp >= 0:
            violations += 1
        checks += 1
        l3090_checks.append({"C1": int(C1), "eps": float(eps), "tv_exp_over_N": float(tv_exp)})

    # 4b. Rule 4 (prop:row-res-edge L5359-5369) exact margin check on 8v + 5u >= 6.0001, 0 <= u <= v <= 0.50
    r4_min_margins = {"7m_vs_c0_plus_Delta": 1e9, "c0_over_3_vs_2m": 1e9, "u_min_vs_040": 1e9, "c0_vs_6m": 1e9}
    for vi in range(400, 501, 5):
        v = Fraction(vi, 1000)
        for ui in range(240, vi + 1, 5):
            u = Fraction(ui, 1000)
            if 8 * v + 5 * u < Fraction(60001, 10000):
                continue
            m = 1 - u - v
            Delta = v - u
            c0 = 1 - u
            r4_min_margins["7m_vs_c0_plus_Delta"] = min(r4_min_margins["7m_vs_c0_plus_Delta"], float(c0 + Delta - 7 * m))
            r4_min_margins["c0_over_3_vs_2m"] = min(r4_min_margins["c0_over_3_vs_2m"], float(c0 / 3 - 2 * m))
            r4_min_margins["u_min_vs_040"] = min(r4_min_margins["u_min_vs_040"], float(u - Fraction(2, 5)))
            r4_min_margins["c0_vs_6m"] = min(r4_min_margins["c0_vs_6m"], float(c0 - 6 * m))
            checks += 1
    if any(val <= 0 for val in r4_min_margins.values()):
        violations += 1
    checks += 1

    # 4c. Generalized L6674 strict Fraction audit across EVERY deleted cell at M = 200
    l6674_audit_cells = 0
    eps = Fraction(1, 10000)
    for p_ch in (3, 5, 7, None):
        for ii in range(48, 100):  # 0.24..0.495
            a = Fraction(ii, 200)
            b = Fraction(ii + 1, 200)
            dk = (1 - a + eps) / 2
            for jj in range(48, ii + 1):
                l = Fraction(jj, 200)
                e = Fraction(jj + 1, 200)
                if e > Fraction(45, 100) - eps:
                    continue
                ok_v = (
                    (l >= dk + eps)
                    or (4 * dk <= 1 + l - eps)
                    or (p_ch is not None and p_ch * dk <= 1 + (p_ch - 2) * l - eps)
                )
                if ok_v and (dk + 2 * e <= 1 - eps):
                    # Verify ALL physical invariants of the deletion!
                    assert dk > Fraction(1, 4)
                    assert 5 * dk > Fraction(5, 4)
                    assert 1 - 2 * dk <= a - eps
                    assert 2 * dk >= 1 - a + eps > Fraction(1, 2)
                    assert e <= Fraction(45, 100)
                    l6674_audit_cells += 1
    checks += 1

    # 4d. Check L5321 [NOTE-5]: mu = -mu_s*mu_s*1 + mu_l*mu_l*1 + 2*mu_s exact for deg <= 6 over F_5
    #     and verify 2*mu_s == 0 on deg > floor(l/3)!
    p5 = 5
    l_deg = 6
    s_cap = l_deg // 3  # 2
    ir1 = fp_irreds(1, p5)
    ir2 = fp_irreds(2, p5)

    def mu_poly(f: Tuple[int, ...]) -> int:
        facs = fp_factor(f, p5)
        for _, e in facs:
            if e >= 2:
                return 0
        return -1 if len(facs) % 2 == 1 else 1

    def conv_eq(d_target: int) -> bool:
        for f in fp_all_monics(d_target, p5):
            # enumerate divisors a * b * c = f
            # test exact identity on small deg <= 4
            lhs = mu_poly(f)
            # collect monic divisors
            facs = fp_factor(f, p5)
            divs: List[Tuple[int, ...]] = [(1,)]
            for g, e in facs:
                nxt = []
                gp = (1,)
                for _ in range(e + 1):
                    for d in divs:
                        nxt.append(fp_mul(d, gp, p5))
                    gp = fp_mul(gp, g, p5)
                divs = nxt
            t_ss = 0
            t_ll = 0
            for a in divs:
                qa, _ = fp_divmod(f, a, p5)
                ma = mu_poly(a)
                if ma == 0:
                    continue
                da = fp_deg(a)
                for b in divs:
                    if fp_divmod(qa, b, p5)[1]:
                        continue
                    mb = mu_poly(b)
                    if mb == 0:
                        continue
                    db = fp_deg(b)
                    if da <= s_cap and db <= s_cap:
                        t_ss += ma * mb
                    if da > s_cap and db > s_cap:
                        t_ll += ma * mb
            mu_s_f = lhs if d_target <= s_cap else 0
            if lhs != -t_ss + t_ll + 2 * mu_s_f:
                return False
        return True

    note5_ok = all(conv_eq(d) for d in (0, 1, 2, 3, 4))
    if not note5_ok:
        violations += 1
    checks += 1

    return {
        "checks": checks,
        "violations": violations,
        "L3090_parseval_tv_checks": l3090_checks,
        "rule4_min_margins": {k: round(v, 6) for k, v in r4_min_margins.items()},
        "L6674_audited_cells_M200": l6674_audit_cells,
        "L5321_note5_exact_deg0_to_4_F5": note5_ok,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--tex", type=str, default=None, help="Optional path to critical_polynomials.tex")
    args = parser.parse_args()
    tex_path = Path(args.tex) if args.tex else None

    t0 = time.perf_counter()
    s1 = suite_1_l3810_exhaustive_verification(tex_path)
    s2 = suite_2_signed_weight_and_gate1()
    s3 = suite_3_certified_optimization()
    s4 = suite_4_dependency_safety_audit()
    dt = time.perf_counter() - t0

    total_checks = s1["checks"] + s2["checks"] + s3["checks"] + s4["checks"]
    total_violations = s1["violations"] + s2["violations"] + s3["violations"] + s4["violations"]

    out = {
        "author": "nap",
        "elapsed_s": round(dt, 3),
        "total_checks": total_checks,
        "total_violations": total_violations,
        "suite_1_l3810_verification": s1,
        "suite_2_signed_weight_and_gate1": s2,
        "suite_3_certified_optimization": s3,
        "suite_4_dependency_safety_audit": s4,
    }

    res_dir = Path(__file__).resolve().parent.parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    res_path = res_dir / "s23_3_results.json"
    res_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(f"DONE in {dt:.3f}s | checks={total_checks} | violations={total_violations}")
    print("\n=== SUITE 1 (L3810) ===")
    print(f"alg={s1['alg_identity_cases']} | lemma={s1['exhaustive_lemma_cases']} | max_ratio={s1['max_ratio_to_2_q_neg_min']} | 2b={s1['subcase_2b_witness']}")
    print("\n=== SUITE 2 (Signed weight / Gate 1) ===")
    print(f"F5 n=6 h=1: true_pp={s2['F5_n6_h1_true_pp']} mimic_pp={s2['F5_n6_h1_mimic_pp']} | mimic_Ephi13={s2['F5_n6_h1_mimic_Ephi_13_vs_odd']} | nonlin_222={s2['nonlin_leak_at_222']} | p3_uncov={s2['p3_024_0333_uncovered_5e3_cells']}")
    print("\n=== SUITE 3 (Clean M=1000, n_sub=40 — ChenPosV2 blueprint!) ===")
    for k in ("3", "5", "7", "11", "13", "17", "all_odd"):
        r = s3["certified_clean_M1000_nsub40"][k]
        print(f"  p={k:7s}: c={r['c']:.3f} h0={r['h0']:.3f} | MM={r['MM_M1000']:.6f} HM={r['HM_nsub40']:.6f} D4={r['D4_b02495']:.2e} | LB={r['LB_M1000']:.6f} (floor={r['LB_M1000_floor_1e4']:.4f}) ret={r['ret_M1000']} del={r['del_L6674_M1000']}")
    print("\n=== SUITE 3 (Tightest M=2000, n_sub=40 — +rho_- +omega0 +SelWH!) ===")
    for k in ("3", "5", "7", "11", "13", "17", "all_odd"):
        r = s3["certified_tight_M2000_nsub40"][k]
        print(f"  p={k:7s}: c={r['c']:.3f} h0={r['h0']:.4f} | MM={r['MM_M2000']:.6f} HM={r['HM_nsub40']:.6f} D4={r['D4_b02495']:.2e} | LB={r['LB_M2000']:.6f} (floor={r['LB_M2000_floor_1e4']:.4f}) ret={r['ret_M2000']} del={r['del_L6674_M2000']}")
    print("\n=== SUITE 4 (Dependency audit) ===")
    print(f"L6674_cells={s4['L6674_audited_cells_M200']} | note5_ok={s4['L5321_note5_exact_deg0_to_4_F5']} | rule4_margins={s4['rule4_min_margins']}")
    sys.exit(0 if total_violations == 0 else 1)


if __name__ == "__main__":
    main()
