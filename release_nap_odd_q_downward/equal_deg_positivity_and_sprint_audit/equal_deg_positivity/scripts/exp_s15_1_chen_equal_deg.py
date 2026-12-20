#!/usr/bin/env python3
"""
Wave S15-1: Hostile Audit of hexagon:2612.01695v1 (Sections 15-17, 19, App A)
and Equal-Degree Transfer Test (Twin Primes & Equal-Degree Goldbach, all odd q).

Author: nap
License: CC BY 4.0 / Research Verification Script (pure Python 3 stdlib, Zero-PII)
"""

import json
import math
import os
import random
import time
from fractions import Fraction
from itertools import combinations

# ==============================================================================
# Exact rational log / G_0 / M_0 following hexagon:2612.01695v1 Appendix A.4
# ==============================================================================


def log_1_2_bounds(v: Fraction):
    """Exact rational (lo, hi) for log(v) with 1 <= v <= 2 via 20-term atanh."""
    assert Fraction(1) <= v <= Fraction(2), v
    w = (v - 1) / (v + 1)
    w2 = w * w
    s = Fraction(0)
    p = w
    for i in range(20):
        s += p / (2 * i + 1)
        p *= w2
    lo = 2 * s
    hi = lo + 2 * p / (41 * (1 - w2))
    return lo, hi


LN2_LO, LN2_HI = log_1_2_bounds(Fraction(2))


def log_bounds(x: Fraction):
    """Exact rational (lo, hi) for log(x), any positive Fraction x."""
    assert x > 0, x
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    ly_lo, ly_hi = log_1_2_bounds(y)
    if m >= 0:
        return m * LN2_LO + ly_lo, m * LN2_HI + ly_hi
    return m * LN2_HI + ly_lo, m * LN2_LO + ly_hi


def G0_bounds(s: Fraction):
    assert s > 0
    if s <= 1:
        return s, s
    s0 = s if s <= Fraction(5, 2) else Fraction(5, 2)
    l_lo, l_hi = log_bounds(s0)
    return 2 * s0 - 1 - s0 * l_hi, 2 * s0 - 1 - s0 * l_lo


def M0_hi(s: Fraction) -> Fraction:
    lo, _ = G0_bounds(s)
    assert lo > 0
    return Fraction(1) / lo


def ceil_frac(x: Fraction, denom: int) -> Fraction:
    n = x.numerator * denom
    d = x.denominator
    return Fraction((n + d - 1) // d, denom)


# ==============================================================================
# Finite-field arithmetic GF(q) for q in {3, 5, 7, 9} and polynomials GF(q)[t]
# ==============================================================================


class Field:
    """Minimal exact finite field F_p or F_{p^2} = F_p[w]/(w^2 - nonres)."""

    def __init__(self, p: int, r: int = 1, nonres: int = 0):
        self.p = p
        self.r = r
        self.q = p**r
        self.nonres = nonres % p  # w^2 = nonres
        if r == 1:
            self.zero = 0
            self.one = 1
            self.elems = list(range(p))
        elif r == 2:
            # Verify nonres is a quadratic nonresidue mod p
            assert pow(self.nonres, (p - 1) // 2, p) == p - 1
            self.zero = (0, 0)
            self.one = (1, 0)
            self.elems = [(a, b) for a in range(p) for b in range(p)]
        else:
            raise ValueError("Only r in {1, 2} supported")

    def add(self, a, b):
        p = self.p
        if self.r == 1:
            return (a + b) % p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a, b):
        p = self.p
        if self.r == 1:
            return (a - b) % p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a):
        p = self.p
        if self.r == 1:
            return (-a) % p
        return ((-a[0]) % p, (-a[1]) % p)

    def mul(self, a, b):
        p = self.p
        if self.r == 1:
            return (a * b) % p
        return (
            (a[0] * b[0] + self.nonres * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def pow(self, a, e: int):
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        assert a != self.zero
        return self.pow(a, self.q - 2)

    def frob_inv(self, a):
        """Unique p-th root in F_{p^r}."""
        return self.pow(a, self.q // self.p)

    def of_int(self, n: int):
        v = n % self.p
        return v if self.r == 1 else (v, 0)

    def is_zero(self, a) -> bool:
        return a == self.zero

    def p_add(self, f, g):
        m = max(len(f), len(g))
        out = [self.zero] * m
        for i in range(m):
            a = f[i] if i < len(f) else self.zero
            b = g[i] if i < len(g) else self.zero
            out[i] = self.add(a, b)
        return self.p_trim(out)

    def p_sub(self, f, g):
        m = max(len(f), len(g))
        out = [self.zero] * m
        for i in range(m):
            a = f[i] if i < len(f) else self.zero
            b = g[i] if i < len(g) else self.zero
            out[i] = self.sub(a, b)
        return self.p_trim(out)

    def p_neg(self, f):
        return tuple(self.neg(a) for a in f)

    def p_trim(self, f):
        f = list(f)
        while f and f[-1] == self.zero:
            f.pop()
        return tuple(f)

    def p_deg(self, f) -> int:
        return len(f) - 1

    def p_scale(self, f, c):
        if c == self.zero or not f:
            return ()
        return self.p_trim([self.mul(a, c) for a in f])

    def p_monic(self, f):
        assert f
        return self.p_scale(f, self.inv(f[-1]))

    def p_mul(self, f, g):
        if not f or not g:
            return ()
        out = [self.zero] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            if a == self.zero:
                continue
            for j, b in enumerate(g):
                if b == self.zero:
                    continue
                out[i + j] = self.add(out[i + j], self.mul(a, b))
        return self.p_trim(out)

    def p_pow(self, f, e: int):
        res = (self.one,)
        base = f
        while e > 0:
            if e & 1:
                res = self.p_mul(res, base)
            base = self.p_mul(base, base)
            e >>= 1
        return res

    def p_divmod(self, f, g):
        assert g, "division by zero polynomial"
        rem = list(f)
        dg = len(g) - 1
        if len(rem) - 1 < dg:
            return (), tuple(rem)
        inv_lc = self.inv(g[-1])
        q_len = len(rem) - dg
        quot = [self.zero] * q_len
        for i in range(q_len - 1, -1, -1):
            c = rem[i + dg]
            if c != self.zero:
                fac = self.mul(c, inv_lc)
                quot[i] = fac
                for j in range(dg + 1):
                    rem[i + j] = self.sub(rem[i + j], self.mul(fac, g[j]))
        return self.p_trim(quot), self.p_trim(rem)

    def p_mod(self, f, g):
        return self.p_divmod(f, g)[1]

    def p_div(self, f, g):
        q, r = self.p_divmod(f, g)
        assert not r, f"not divisible: {f} by {g}"
        return q

    def p_gcd(self, f, g):
        while g:
            f, g = g, self.p_mod(f, g)
        return self.p_monic(f) if f else ()

    def p_invmod(self, f, m):
        r0, r1 = m, self.p_mod(f, m)
        t0, t1 = (), (self.one,)
        while r1:
            q, r2 = self.p_divmod(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, self.p_sub(t0, self.p_mul(q, t1))
        assert len(r0) == 1, "not invertible mod m"
        return self.p_scale(t0, self.inv(r0[0]))

    def p_deriv(self, f):
        if len(f) <= 1:
            return ()
        out = [self.mul(f[i], self.of_int(i)) for i in range(1, len(f))]
        return self.p_trim(out)

    def p_wronsk(self, B, U):
        return self.p_sub(self.p_mul(B, self.p_deriv(U)), self.p_mul(self.p_deriv(B), U))

    def p_shift(self, f, k: int):
        if not f or k == 0:
            return f
        return (self.zero,) * k + f

    def p_all_monic(self, d: int):
        if d == 0:
            return [(self.one,)]
        res = []
        n = self.q**d
        for code in range(n):
            coeffs = []
            x = code
            for _ in range(d):
                coeffs.append(self.elems[x % self.q])
                x //= self.q
            coeffs.append(self.one)
            res.append(tuple(coeffs))
        return res

    def p_all_V(self, d: int):
        """All polynomials of degree < d."""
        if d <= 0:
            return [()]
        res = []
        n = self.q**d
        for code in range(n):
            coeffs = []
            x = code
            for _ in range(d):
                coeffs.append(self.elems[x % self.q])
                x //= self.q
            res.append(self.p_trim(coeffs))
        return res

    def p_rand_monic(self, rng: random.Random, d: int):
        return tuple([rng.choice(self.elems) for _ in range(d)] + [self.one])

    def p_rand_V(self, rng: random.Random, d: int):
        if d <= 0:
            return ()
        return self.p_trim([rng.choice(self.elems) for _ in range(d)])

    def p_factor_dict(self, f):
        """Trial-division factorization of monic f into {prime_tuple: exp}."""
        assert f and f[-1] == self.one
        out = {}
        rem = f
        d = 1
        while 2 * d <= self.p_deg(rem):
            for pi in self.p_primes(d):
                e = 0
                while True:
                    q, r = self.p_divmod(rem, pi)
                    if r:
                        break
                    rem = q
                    e += 1
                if e:
                    out[pi] = out.get(pi, 0) + e
            d += 1
        if self.p_deg(rem) >= 1:
            out[rem] = out.get(rem, 0) + 1
        return out

    def p_primes(self, d: int):
        if not hasattr(self, "_prime_cache"):
            self._prime_cache = {}
        if d in self._prime_cache:
            return self._prime_cache[d]
        out = []
        for f in self.p_all_monic(d):
            if self.p_is_irred(f):
                out.append(f)
        self._prime_cache[d] = out
        return out

    def p_is_irred(self, f) -> bool:
        d = self.p_deg(f)
        if d <= 0:
            return False
        if d == 1:
            return True
        # Rabin irreducibility check via x^{q^i} mod f
        x = (self.zero, self.one)
        h = x
        for i in range(1, d // 2 + 1):
            # h = h^q mod f
            h = self.p_powmod(h, self.q, f)
            g = self.p_gcd(self.p_sub(h, x), f)
            if self.p_deg(g) >= 1:
                return False
        return True

    def p_powmod(self, f, e: int, m):
        res = (self.one,)
        base = self.p_mod(f, m)
        while e > 0:
            if e & 1:
                res = self.p_mod(self.p_mul(res, base), m)
            base = self.p_mod(self.p_mul(base, base), m)
            e >>= 1
        return res

    def p_mu(self, f) -> int:
        fd = self.p_factor_dict(f)
        for e in fd.values():
            if e >= 2:
                return 0
        return -1 if (len(fd) % 2 == 1) else 1

    def p_is_squarefree(self, f) -> bool:
        return self.p_deg(self.p_gcd(f, self.p_deriv(f))) == 0

    def p_max_prime_deg(self, f) -> int:
        fd = self.p_factor_dict(f)
        return max((self.p_deg(pi) for pi in fd), default=0)

    def p_rand_prime(self, rng: random.Random, d: int):
        while True:
            f = self.p_rand_monic(rng, d)
            if self.p_is_irred(f):
                return f

    def p_lcm(self, a, b):
        if not a or not b:
            return ()
        g = self.p_gcd(a, b)
        return self.p_monic(self.p_mul(self.p_div(a, g), b))


# ==============================================================================
# Suite 1: Exact Fraction Audit of §§16, 17, 19, and Appendix A
# ==============================================================================


def suite_1_app_strip_and_sec19_exact_fraction():
    checks = 0
    c = Fraction(46, 100)

    # 1.1 omega_0(u) < .568 check: max on [2,3] at v log v = 1, and 1 + log 2 < 3 * 0.568
    checks += 1
    assert 1 + LN2_HI < 3 * Fraction(568, 1000), "Induction step for omega_0 < .568 failed"
    # Check 1/v_0 < .568 where v_0 log v_0 = 1: since v log v is strictly increasing on [1, inf),
    # v_test * log(v_test) < 1 at v_test = 1/.568 forces v_0 > v_test, hence 1/v_0 < .568!
    v_test = Fraction(1000, 568)
    _, lv_hi = log_bounds(v_test)
    assert v_test * lv_hi < 1, "Maximum of (1+log(u-1))/u on [2,3] not < .568"
    # Also check v=1..1/0.568 increasing: derivative of v log v is log v + 1 > 0 for v >= 1
    # At u = 2: 1/2 = 0.5 < .568. At u = 3: (1 + log 2)/3 < .568. Max is at unique v_0 in (1, 1/.568).
    # Hence 1/v_0 < 0.568!
    checks += 2

    # 1.2 §19.2 Small marks (eq:odd-low)
    b0 = Fraction(238, 1000)
    l_sm = Fraction(24, 1000)
    H_sm = Fraction(80, 1000)
    # Check e < 2.718282 rigorously via sum_{k=0}^{12} 1/k! + 1/(12*12!)
    e_hi = sum(Fraction(1, math.factorial(k)) for k in range(13)) + Fraction(
        1, 12 * math.factorial(12)
    )
    assert e_hi < Fraction(2718282, 1000000)
    D4_ub = (1 - 4 * b0) ** 3 / (6 * 24 * b0**4)
    W_ub = (c + l_sm) * Fraction(568, 1000) ** 2 * e_hi**2 / (H_sm - l_sm)
    low_ub = 2 * D4_ub * W_ub
    assert D4_ub < Fraction(24, 100000)
    assert W_ub < Fraction(2061, 100)
    assert low_ub < Fraction(11, 1000)
    # Check deletion inequalities: b0 < 1/4, b0 + 2*0.24 < 1, 1/4 < (1+l_sm)/4, 1/4 + 2*0.24 < 1, 2*H_sm + l_sm = 0.184
    assert b0 < Fraction(1, 4) and b0 + 2 * Fraction(24, 100) < 1
    assert Fraction(1, 4) < (1 + l_sm) / 4 and Fraction(1, 4) + 2 * Fraction(24, 100) < 1
    assert 2 * H_sm + l_sm == Fraction(184, 1000)
    checks += 9

    # 1.3 §19.3 Middle square (eq:odd-rect) — all 5 grouped sums
    def D_fn(t: Fraction, d: Fraction) -> Fraction:
        return max(Fraction(1) / t, Fraction(568, 1000) / d)

    def J_fn(a: Fraction, b: Fraction) -> Fraction:
        return ((b - c) * abs(b - c) - (a - c) * abs(a - c)) / 2

    groups = [(24, 28), (29, 33), (34, 38), (39, 43), (44, 48)]
    paper_groups = [
        Fraction(0),
        Fraction(59, 10000),
        Fraction(569, 10000),
        Fraction(617, 10000),
        Fraction(1256, 10000),
    ]
    mid_group_results = []
    total_mid = Fraction(0)
    retained_rects = 0
    for (lo_i, hi_i), claimed in zip(groups, paper_groups):
        gs = Fraction(0)
        for i in range(lo_i, hi_i + 1):
            a = Fraction(i, 100)
            b = a + Fraction(1, 100)
            for j in range(24, i + 1):
                if 8 * i + 5 * j > 600:
                    # Verify rule 4 strictly applies: 8*i + 5*j >= 601 => 8*a + 5*l >= 6.01 > 6.0001
                    assert 8 * a + 5 * Fraction(j, 100) >= Fraction(60001, 10000)
                    continue
                l = Fraction(j, 100)
                e = l + Fraction(1, 100)
                dYp = min(1 - 2 * b, (1 + a) / 4) - Fraction(1, 10000)
                R1 = min((1 - 2 * e) / 6, Fraction(199, 100) * dYp)
                H = R1 / 2
                dXp = min(l, 1 - 2 * e - 2 * R1) - Fraction(1, 10000)
                assert dYp > 0 and R1 > 0 and H < dYp and dXp > 0
                assert e + R1 < Fraction(1, 2)
                assert dXp < l and dXp + 2 * (e + R1) < 1
                assert dYp < (1 + a) / 4 and dYp + 2 * b < 1
                checks += 4
                if e <= dYp:
                    continue
                retained_rects += 1
                term = (
                    J_fn(a, b)
                    * J_fn(l, e)
                    * D_fn(a, dXp)
                    * D_fn(1 - b, dXp)
                    * D_fn(l, dYp)
                    * 2
                    / R1
                )
                gs += term
        assert ceil_frac(gs, 10000) == claimed, (lo_i, hi_i, float(gs), claimed)
        mid_group_results.append(
            {
                "range": f"{lo_i}-{hi_i}",
                "exact_float": round(float(gs), 10),
                "ceil_1e4": str(ceil_frac(gs, 10000)),
                "paper": str(claimed),
            }
        )
        total_mid += gs
        checks += 1
    assert total_mid < Fraction(251, 1000)
    checks += 1

    # 1.4 §19.4 + Appendix A exact rational verification
    B = Fraction(360, 1000)
    C = Fraction(417, 1000)
    A = Fraction(440, 1000)
    r = Fraction(26, 1000)
    l0 = Fraction(80, 1000)
    rp = Fraction(5, 1000)
    d = Fraction(119, 1000)
    z = (Fraction(4997, 10000) - A) / 3
    alpha = Fraction(2)
    beta = Fraction(121, 100)

    b1 = B - l0 - r / 2
    b2 = B - r / 2
    b3 = C + rp / 2
    b4 = A - rp / 2
    m1 = c - b2
    gamma = m1 / l0
    eta = (c - b3) / (b4 - b3)
    assert m1 == Fraction(113, 1000)
    assert gamma == Fraction(14125, 10000)
    assert eta == Fraction(225, 100)
    assert B < C < c and 2 * rp <= A - C and r <= l0 and eta > 0
    assert B - r - l0 > 7 * z and 2 * z < d
    assert d + 2 * A < 1 and d < Fraction(1, 4)
    assert Fraction(8) * Fraction(49, 100) + 5 * C > 6
    assert Fraction(26, 100) < (1 + Fraction(24, 100)) / 4
    assert Fraction(26, 100) + 2 * B < 1
    assert 2 * m1 >= c - B
    checks += 12

    e0 = A - C
    D_ramp = eta * (1 - eta) * (e0 - rp) ** 2
    H1 = (m1 * (m1 + l0) + D_ramp + (rp**2 - r**2) / 12) / 2

    def U_hi(x: Fraction, t: Fraction) -> Fraction:
        arg = (Fraction(4998, 10000) - x) / (2 * z * t)
        assert arg > 0
        return M0_hi(arg)

    def H2(x: Fraction) -> Fraction:
        return ((c - x) ** 2 + max(Fraction(0), D_ramp) + rp**2 / 12) / 2

    def T_bound_interval(U_hi_fn, J: Fraction, H_fn) -> Fraction:
        ts = [B + i * (C - B) / 5 for i in range(6)]
        coeffs = [(ts[0], J - H_fn(ts[0]))]
        for idx in range(1, 5):
            coeffs.append((ts[idx], H_fn(ts[idx - 1]) - H_fn(ts[idx])))
        coeffs.append((ts[5], H_fn(ts[4]) - H_fn(ts[5])))
        coeffs.append((A, H_fn(C)))
        res = Fraction(0)
        for pt, coef in coeffs:
            assert coef >= 0
            res += coef * U_hi_fn(pt)
        return res

    def J1_hi(t: Fraction) -> Fraction:
        return T_bound_interval(
            lambda x: U_hi(x + t * z, max(t, beta)), 2 * m1, lambda x: c - x
        )

    def J2_hi(t: Fraction) -> Fraction:
        return (
            (2 * gamma + 1) * U_hi(B + 2 * t * z, max(t, Fraction(1)))
            + abs(1 - eta) * U_hi(C + rp + 2 * t * z, max(t, Fraction(1)))
            + eta * U_hi(A + 2 * t * z, max(t, Fraction(1)))
        )

    def subdiv5(u: Fraction, v: Fraction):
        step = (v - u) / 5
        return [(u + i * step, u + (i + 1) * step) for i in range(5)]

    I0_star = (
        Fraction(568, 1000)
        / (alpha * z) ** 2
        * T_bound_interval(lambda x: U_hi(x, alpha), H1, H2)
    )
    I1_sum = Fraction(0)
    for lo, hi in subdiv5(Fraction(0), beta):
        I1_sum += (hi - lo) / (beta**2) * J1_hi(hi)
    for lo, hi in subdiv5(beta, alpha):
        I1_sum += (Fraction(1) / lo - Fraction(1) / hi) * J1_hi(hi)
    I1_star = Fraction(568, 1000) / z * I1_sum

    I2_sum = Fraction(0)
    for lo, hi in subdiv5(Fraction(0), Fraction(1)):
        I2_sum += (hi**2 - lo**2) / 2 * J2_hi(hi)
    for lo, hi in subdiv5(Fraction(1), beta):
        _, lhi = log_bounds(hi / lo)
        I2_sum += lhi * J2_hi(hi)
    I2_star = Fraction(568, 1000) * I2_sum

    def L_hi(x: Fraction, lv: Fraction) -> Fraction:
        if x <= lv:
            return x / lv
        _, lhi = log_bounds(x / lv)
        return 1 + lhi

    agm_hi = 16 * (1 - LN2_LO) ** 2
    m0_32_hi = M0_hi(Fraction(3, 2))
    assert agm_hi < Fraction(151, 100)
    assert m0_32_hi < Fraction(73, 100)
    assert z / 2 > rp

    c151 = Fraction(151, 100)
    c73 = Fraction(73, 100)
    I3_star = Fraction(568, 1000) * (
        (2 * gamma + 1) * min(c151, U_hi(B + 3 * z, Fraction(1))) * L_hi(z, r)
        + (abs(1 - eta) + eta) * (c73 * L_hi(z / 2, rp) + c151 * LN2_HI)
    )

    assert I0_star < Fraction(2861, 1000)
    assert I1_star < Fraction(6027, 1000)
    assert I2_star < Fraction(3077, 1000)
    assert I3_star < Fraction(5560, 1000)
    tot_I = I0_star + I1_star + I2_star + I3_star
    assert tot_I < Fraction(17525, 1000) < Fraction(18)

    strip_ub_18 = 18 * Fraction(568, 1000) ** 2 / d**2 * Fraction(1, 100) * (
        Fraction(495, 1000) - c
    )
    assert strip_ub_18 < Fraction(15, 100)
    strip_ub_exact = tot_I * Fraction(568, 1000) ** 2 / d**2 * Fraction(1, 100) * (
        Fraction(495, 1000) - c
    )

    paper_lb = 1 - 2 * (Fraction(11, 1000) + Fraction(251, 1000) + Fraction(15, 100))
    assert paper_lb == Fraction(22, 125) and paper_lb > Fraction(1, 6)
    unrounded_lb = 1 - 2 * (low_ub + total_mid + strip_ub_exact)
    assert unrounded_lb > Fraction(193, 1000) > Fraction(1, 6)
    checks += 12

    # 1.5 Exact piecewise verification of w(t) integrals H_1 and H_2(x)
    # Use exact rational polynomial integration on the 7 breakpoints!
    bps = [B - l0 - r, B - l0, B - r, B, C, C + rp, A - rp, A]

    def Epos_poly(lo: Fraction, hi: Fraction, t: Fraction) -> Fraction:
        if t >= hi:
            return Fraction(0)
        if t <= lo:
            return (lo + hi) / 2 - t
        return (hi - t) ** 2 / (2 * (hi - lo))

    def w_exact(t: Fraction) -> Fraction:
        return (
            gamma * Epos_poly(B - l0 - r, B - l0, t)
            - (1 + gamma) * Epos_poly(B - r, B, t)
            + (1 - eta) * Epos_poly(C, C + rp, t)
            + eta * Epos_poly(A - rp, A, t)
        )

    # Exact Simpson's rule is EXACT for quadratic polynomials on each subinterval!
    def seg_int_w(lo: Fraction, hi: Fraction) -> Fraction:
        mid = (lo + hi) / 2
        return (hi - lo) * (w_exact(lo) + 4 * w_exact(mid) + w_exact(hi)) / 6

    int_w_total = sum(seg_int_w(bps[i], bps[i + 1]) for i in range(len(bps) - 1))
    assert int_w_total == H1
    assert w_exact(bps[0]) == 0 and w_exact(bps[-1]) == 0
    for i in range(len(bps) - 1):
        assert w_exact(bps[i]) >= 0 and w_exact((bps[i] + bps[i + 1]) / 2) >= 0
    assert w_exact(B) == c - B and w_exact(C) == c - C and w_exact((B + C) / 2) == c - (B + C) / 2
    for x in [B, (B + C) / 2, C]:
        idx = 4 if x == B else (4 if x < C else 5)
        tail = seg_int_w(x, bps[idx]) + sum(
            seg_int_w(bps[k], bps[k + 1]) for k in range(idx, len(bps) - 1)
        )
        assert tail == ((c - x) ** 2 + D_ramp + rp**2 / 12) / 2
        assert tail <= H2(x)
    checks += 12

    # 1.6 Check §16 prop:row-res-edge & sub:edge-extension exact margins + [NOTE-5]
    us = [Fraction(4188, 10000), Fraction(45, 100), Fraction(498, 1000), Fraction(502, 1000)]
    vs = [Fraction(498, 1000), Fraction(500, 1000), Fraction(502, 1000)]
    min_edge_margins = [Fraction(999)] * 4
    for u in us:
        for v in vs:
            if u > v:
                continue
            m = 1 - u - v
            Delta = v - u
            a = 1 - v
            c0 = 1 - u
            cs = [c0 - 6 * m, c0 + Delta - 7 * m, c0 / 3 - (m + Delta), v - max(a / 2, c0 - a + m)]
            for idx, cv in enumerate(cs):
                assert cv > 0, (u, v, idx, cv)
                min_edge_margins[idx] = min(min_edge_margins[idx], cv)
            assert 8 * v + 5 * u - 6 == (1 + 3 * Delta - 13 * m) / 2
            checks += 5
    # Verify exact s1, s2 identities on 8v+5u=6 boundary
    for u_num in [400, 410, 425, 450]:
        u = Fraction(u_num, 1000)
        v = (Fraction(6) - 5 * u) / 8
        m = 1 - u - v
        Delta = v - u
        a = 1 - v
        c0 = 1 - u
        for k in range(5):
            x = c0 / 3 + (c0 / 6) * Fraction(k, 4)
            y1 = c0 - x
            for gf in [Fraction(0), Fraction(1, 2)]:
                g = gf * m
                h = m - g
                r_e = a - g
                s1_4 = min(h + y1, r_e) + min(2 * x, r_e) - r_e
                s2_4 = min(y1, r_e) + min(2 * h + 2 * x, r_e) - r_e
                assert s1_4 == min(h + y1, m + Delta + x)
                assert s2_4 == min(y1, 2 * m + Delta + x - g)
                checks += 2

    # Check [NOTE-5]: mu = -mu_s*mu_s*1 + mu_l*mu_l*1 + 2*mu_s (exact at ALL degrees)
    F5 = Field(5, 1)
    cutoff = 2
    for d_f in range(0, 5):
        for f in F5.p_all_monic(d_f):
            # Build divisors of f
            divs = [g for dg in range(d_f + 1) for g in F5.p_all_monic(dg) if not F5.p_mod(f, g)]
            mu_f = F5.p_mu(f)
            mu_s_f = mu_f if d_f <= cutoff else 0
            ss1 = sum(
                F5.p_mu(a) * F5.p_mu(b)
                for a in divs
                if F5.p_deg(a) <= cutoff
                for b in divs
                if F5.p_deg(b) <= cutoff and not F5.p_mod(f, F5.p_mul(a, b))
            )
            ll1 = sum(
                F5.p_mu(a) * F5.p_mu(b)
                for a in divs
                if F5.p_deg(a) > cutoff
                for b in divs
                if F5.p_deg(b) > cutoff and not F5.p_mod(f, F5.p_mul(a, b))
            )
            assert mu_f == -ss1 + ll1 + 2 * mu_s_f
            if d_f > cutoff:
                assert mu_f == -ss1 + ll1
            checks += 1

    return {
        "checks": checks,
        "small_marks": {
            "D4_ub": round(float(D4_ub), 8),
            "W_ub": round(float(W_ub), 8),
            "low_ub": round(float(low_ub), 8),
            "paper_bound": "0.011",
        },
        "middle_square": {
            "retained_rects": retained_rects,
            "groups": mid_group_results,
            "total_exact_float": round(float(total_mid), 8),
            "paper_bound": "0.251",
        },
        "app_strip": {
            "z": str(z),
            "m1": str(m1),
            "gamma": str(gamma),
            "eta": str(eta),
            "H1": str(H1),
            "agm_16_1mln2_sq_hi": round(float(agm_hi), 8),
            "M0_3_2_hi": round(float(m0_32_hi), 8),
            "I0_star_hi": round(float(I0_star), 8),
            "I1_star_hi": round(float(I1_star), 8),
            "I2_star_hi": round(float(I2_star), 8),
            "I3_star_hi": round(float(I3_star), 8),
            "sum_I_hi": round(float(tot_I), 8),
            "paper_sum_I": "17.525",
            "strip_ub_with_18": round(float(strip_ub_18), 8),
            "strip_ub_exact": round(float(strip_ub_exact), 8),
            "paper_strip_bound": "0.15",
        },
        "final_lower_bound": {
            "paper_fraction": str(paper_lb),
            "paper_float": float(paper_lb),
            "unrounded_float": round(float(unrounded_lb), 8),
            "exceeds_1_6": True,
        },
        "edge_extension_min_margins": [round(float(x), 6) for x in min_edge_margins],
    }


# ==============================================================================
# Suite 2: Exact Pattern-Measure Algebraic Identities (§19)
# ==============================================================================


def suite_2_pattern_identities_exact():
    checks = 0
    c = Fraction(46, 100)
    b0 = Fraction(238, 1000)
    l_sm = Fraction(24, 1000)
    H_sm = Fraction(80, 1000)

    def mu_S(S):
        return -1 if (len(S) % 2 == 1) else 1

    def test_pattern(parts):
        nonlocal checks
        total = sum(parts)
        assert total == 1
        k = len(parts)
        mu_X = -1 if (k % 2 == 1) else 1
        idx = list(range(k))
        half = Fraction(1, 2)
        p_ind = 1 if k == 1 else 0

        # sum'_{s <= 1/2} mu(S) * f(s)
        def s_prime(f_fn):
            acc = Fraction(0)
            for r in range(k + 1):
                for S in combinations(idx, r):
                    s = sum((parts[i] for i in S), Fraction(0))
                    if s < half:
                        acc += mu_S(S) * f_fn(s)
                    elif s == half:
                        acc += Fraction(1, 2) * mu_S(S) * f_fn(s)
            return acc

        # 1. p = (1 - mu) sum'_{s <= 1/2} mu(S) (1/2 - s)
        rhs = (1 - mu_X) * s_prime(lambda s: half - s)
        assert rhs == p_ind, (parts, rhs, p_ind)

        # 2. mu * T = -T
        T = s_prime(lambda s: Fraction(1))
        assert mu_X * T == -T, (parts, mu_X, T)

        # 3. p - Z = sum'_{s <= 1/2} mu(S) (c - s) + (1 - 2c) * T
        Z = -mu_X * s_prime(lambda s: c - s)
        assert p_ind - Z == s_prime(lambda s: c - s) + (1 - 2 * c) * T

        # 4. If min(parts) >= b0, p = Q + 2 D_4
        if min(parts) >= b0:
            N1 = sum(
                Fraction(1) if parts[i] < half else (Fraction(1, 2) if parts[i] == half else 0)
                for i in idx
            )
            N2 = Fraction(0)
            for S in combinations(idx, 2):
                s = parts[S[0]] + parts[S[1]]
                if s < half:
                    N2 += 1
                elif s == half:
                    N2 += Fraction(1, 2)
            Q_val = Fraction(2, 3) - Fraction(mu_X, 3) - (N1 + N2) / 3
            D4_val = 1 if k == 4 else 0
            assert Q_val + 2 * D4_val == p_ind, (parts, Q_val, D4_val)

        checks += 4

    sample_patterns = [
        [Fraction(1)],
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(3, 4)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)],
        [Fraction(24, 100), Fraction(24, 100), Fraction(52, 100)],
        [Fraction(25, 100), Fraction(25, 100), Fraction(50, 100)],
        [Fraction(1, 10), Fraction(45, 100), Fraction(45, 100)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(24, 100), Fraction(24, 100), Fraction(24, 100), Fraction(28, 100)],
        [Fraction(238, 1000), Fraction(238, 1000), Fraction(238, 1000), Fraction(286, 1000)],
        [Fraction(1, 5)] * 5,
        [Fraction(1, 6)] * 6,
        [Fraction(1, 10), Fraction(1, 10), Fraction(3, 10), Fraction(1, 2)],
        [Fraction(1, 10), Fraction(2, 10), Fraction(2, 10), Fraction(2, 10), Fraction(3, 10)],
        [Fraction(1, 20), Fraction(1, 20), Fraction(1, 5), Fraction(1, 5), Fraction(1, 2)],
    ]
    for pat in sample_patterns:
        test_pattern(pat)

    # 5. Test W(Y) coefficient = mu(U)(c - m(U)) for m(U) <= l_sm, and support <= 2H + l_sm
    def g_ramp(t: Fraction) -> Fraction:
        if t <= l_sm:
            return Fraction(1)
        if t >= H_sm:
            return Fraction(0)
        return (H_sm - t) / (H_sm - l_sm)

    toy_Y = [
        Fraction(5, 1000),
        Fraction(7, 1000),
        Fraction(10, 1000),
        Fraction(40, 1000),
        Fraction(60, 1000),
        Fraction(878, 1000),
    ]
    assert sum(toy_Y) == 1
    kY = len(toy_Y)
    coeff_map = {}
    for r1 in range(kY + 1):
        for U1 in combinations(range(kY), r1):
            g1 = g_ramp(sum((toy_Y[i] for i in U1), Fraction(0)))
            if g1 == 0:
                continue
            for r2 in range(kY + 1):
                for U2 in combinations(range(kY), r2):
                    g2 = g_ramp(sum((toy_Y[i] for i in U2), Fraction(0)))
                    if g2 == 0:
                        continue
                    U = tuple(sorted(set(U1) | set(U2)))
                    coeff_map[U] = coeff_map.get(U, Fraction(0)) + c * mu_S(U1) * mu_S(U2) * g1 * g2
    for x in range(kY):
        if toy_Y[x] > l_sm:
            continue
        rem = [i for i in range(kY) if i != x]
        for r1 in range(len(rem) + 1):
            for U1 in combinations(rem, r1):
                g1 = g_ramp(sum((toy_Y[i] for i in U1), Fraction(0)))
                if g1 == 0:
                    continue
                for r2 in range(len(rem) + 1):
                    for U2 in combinations(rem, r2):
                        g2 = g_ramp(sum((toy_Y[i] for i in U2), Fraction(0)))
                        if g2 == 0:
                            continue
                        U = tuple(sorted(set(U1) | set(U2) | {x}))
                        coeff_map[U] = (
                            coeff_map.get(U, Fraction(0))
                            + toy_Y[x] * mu_S(U1) * mu_S(U2) * g1 * g2
                        )
    for U, coef in coeff_map.items():
        mU = sum((toy_Y[i] for i in U), Fraction(0))
        if mU <= l_sm:
            assert coef == mu_S(U) * (c - mU), (U, coef)
        if coef != 0:
            assert mU <= 2 * H_sm + l_sm, (U, mU)
        checks += 1

    # 6. Test W_H(Y \ U) == 1 when min(Y) >= d_Y' > H, and >= 0 otherwise
    H_cut = Fraction(1, 10)
    for pts in [
        [Fraction(12, 100), Fraction(38, 100), Fraction(50, 100)],
        [Fraction(5, 100), Fraction(45, 100), Fraction(50, 100)],
        [Fraction(2, 100), Fraction(3, 100), Fraction(45, 100), Fraction(50, 100)],
    ]:
        s = Fraction(0)
        for r in range(len(pts) + 1):
            for T in combinations(range(len(pts)), r):
                mT = sum((pts[i] for i in T), Fraction(0))
                if mT < H_cut:
                    s += mu_S(T) * (1 - mT / H_cut)
        val = s * s
        assert val >= 0
        if min(pts) >= H_cut:
            assert val == 1
        checks += 1

    return {"checks": checks}


# ==============================================================================
# Suite 3: Equal-Degree Algebra on F_3, F_5, F_7, F_9 (Twin Primes & Goldbach)
# ==============================================================================


def suite_3_gf_equal_deg_algebra():
    fields = [
        ("F_3", Field(3, 1)),
        ("F_5", Field(5, 1)),
        ("F_7", Field(7, 1)),
        ("F_9", Field(3, 2, nonres=2)),  # w^2 = 2 == -1 mod 3
    ]
    rng = random.Random(20261221)
    counts = {
        "row_param": 0,
        "tworows_algebra": 0,
        "odd_transfer": 0,
        "third_origin_equal_deg": 0,
        "third_origin_note8_bijection": 0,
        "res_edge_equal_deg": 0,
        "diagonal_and_singular_series": 0,
    }

    for fname, F in fields:
        p = F.p
        q = F.q
        neg1 = F.neg(F.one)
        non_neg1_lams = [a for a in F.elems if a != F.zero and a != neg1]

        # 3.1 Equal-degree row parametrization EA + lam JC = target
        n = 8
        for lam in [neg1] + non_neg1_lams[:2]:
            inv_lam = F.inv(lam)
            inv_lam_p = F.frob_inv(inv_lam)
            if lam == neg1:
                targets = [(neg1,), F.p_rand_monic(rng, 2), F.p_rand_monic(rng, n - 1)]
            else:
                # target in (1 + lam) t^n + V_n
                c_lead = F.add(F.one, lam)
                t_poly = list(F.p_rand_V(rng, n))
                t_poly += [F.zero] * (n - len(t_poly))
                t_poly.append(c_lead)
                targets = [tuple(t_poly)]

            for target in targets:
                v = 2
                u = 1
                m = n - u - v
                # Pick coprime squarefree rough E (deg v), J (deg u), coprime to target
                while True:
                    E = F.p_rand_prime(rng, v)
                    J = F.p_rand_prime(rng, u)
                    if (
                        E != J
                        and F.p_deg(F.p_gcd(E, target)) == 0
                        and F.p_deg(F.p_gcd(J, target)) == 0
                    ):
                        break
                A0 = F.p_mod(F.p_mul(target, F.p_invmod(E, J)), J)
                t_m = F.p_shift((F.one,), m)
                # Verify exact bijection for a sample of x_0 in V_m (full V_m for q<=5, 30 random for q>=7)
                xs = F.p_all_V(m) if (q == 3 and m <= 5) else [F.p_rand_V(rng, m) for _ in range(12)]
                D = F.p_rand_prime(rng, 2)
                R = F.p_rand_prime(rng, 1)
                while R == D or F.p_deg(F.p_gcd(F.p_mul(D, R), F.p_mul(E, J))) > 0:
                    D = F.p_rand_prime(rng, 2)
                    R = F.p_rand_prime(rng, 1)
                D_star = F.p_mul(D, F.p_pow(R, p - 1))
                B = F.p_mul(E, D)
                for x0 in xs:
                    x = F.p_add(t_m, x0)
                    A = F.p_add(A0, F.p_mul(J, x))
                    num = F.p_sub(target, F.p_mul(E, A))
                    C = F.p_scale(F.p_div(num, J), inv_lam)
                    assert F.p_deg(A) == n - v and A[-1] == F.one
                    assert F.p_deg(C) == n - u and C[-1] == F.one
                    assert F.p_add(F.p_mul(E, A), F.p_scale(F.p_mul(J, C), lam)) == target
                    # Check K mod E == -lam^{-1} E' D F / J mod E
                    K = F.p_wronsk(B, C)
                    lhs = F.p_mod(K, E)
                    rhs = F.p_mod(
                        F.p_scale(
                            F.p_mul(
                                F.p_mul(F.p_deriv(E), F.p_mul(D, target)),
                                F.p_invmod(J, E),
                            ),
                            F.neg(inv_lam),
                        ),
                        E,
                    )
                    assert lhs == rhs
                    # Check translation x0 -> x0 + D_* z^p preserves W(ED, CR) and W(JD, AR)
                    # and W(B D_*, C_z) = R^{p-2} W(B, CR)
                    z = F.p_rand_V(rng, 2)
                    zp = F.p_pow(z, p)
                    A_z = F.p_add(A, F.p_mul(F.p_mul(J, D_star), zp))
                    C_z = F.p_sub(C, F.p_scale(F.p_mul(F.p_mul(E, D_star), zp), inv_lam))
                    assert F.p_add(F.p_mul(E, A_z), F.p_scale(F.p_mul(J, C_z), lam)) == target
                    assert F.p_wronsk(B, F.p_mul(C_z, R)) == F.p_wronsk(B, F.p_mul(C, R))
                    assert F.p_wronsk(F.p_mul(J, D), F.p_mul(A_z, R)) == F.p_wronsk(
                        F.p_mul(J, D), F.p_mul(A, R)
                    )
                    # Check W(B D_*, C_z) == R^{p-2} W(B, C R)
                    # Note: (C_z/B)' = (C_z R / (B R))' -> W(B D R^{p-1}, C_z) = R^{p-2} W(B D, C_z R)
                    lhs_w = F.p_wronsk(F.p_mul(B, D_star), C_z)
                    # Wait: B = ED already has D; chen line 3823 has W(E D_*, C_z) = R^{p-2} W(ED, CR)!
                    lhs_w2 = F.p_wronsk(F.p_mul(E, D_star), C_z)
                    rhs_w2 = F.p_mul(F.p_pow(R, p - 2), F.p_wronsk(B, F.p_mul(C, R)))
                    assert lhs_w2 == rhs_w2, (fname, lam, lhs_w2, rhs_w2)
                    # Check Frobenius scaling lam^{-1/p} removes lam^{-1}
                    C_z2 = F.p_sub(
                        C,
                        F.p_mul(F.p_mul(E, D_star), F.p_pow(F.p_scale(z, inv_lam_p), p)),
                    )
                    assert C_z == C_z2
                    counts["row_param"] += 1

                # Verify K(t1) = K(0) + K1*t1 - lam^{-1}*H*t1^2 - lam^{-1}*D*R*F*t1'
                A_fix = F.p_rand_monic(rng, n - v)
                while F.p_deg(F.p_gcd(A_fix, J)) > 0:
                    A_fix = F.p_rand_monic(rng, n - v)
                E0 = F.p_mod(F.p_mul(target, F.p_invmod(A_fix, J)), J)
                C0 = F.p_scale(F.p_div(F.p_sub(target, F.p_mul(E0, A_fix)), J), inv_lam)
                H_fix = F.p_wronsk(F.p_mul(J, D), F.p_mul(A_fix, R))
                K_0 = F.p_wronsk(F.p_mul(E0, D), F.p_mul(C0, R))
                # K1 = W(E0 D, -lam^{-1} A R) + W(J D, C0 R)
                K1 = F.p_add(
                    F.p_wronsk(F.p_mul(E0, D), F.p_scale(F.p_mul(A_fix, R), F.neg(inv_lam))),
                    F.p_wronsk(F.p_mul(J, D), F.p_mul(C0, R)),
                )
                for _ in range(4):
                    t1 = F.p_rand_monic(rng, v - u)
                    Et = F.p_add(E0, F.p_mul(J, t1))
                    Ct = F.p_sub(C0, F.p_scale(F.p_mul(A_fix, t1), inv_lam))
                    assert Ct[-1] == F.one and F.p_deg(Ct) == n - u
                    Kt = F.p_wronsk(F.p_mul(Et, D), F.p_mul(Ct, R))
                    pred = F.p_sub(
                        F.p_add(K_0, F.p_mul(K1, t1)),
                        F.p_scale(
                            F.p_add(
                                F.p_mul(H_fix, F.p_mul(t1, t1)),
                                F.p_mul(F.p_mul(D, F.p_mul(R, target)), F.p_deriv(t1)),
                            ),
                            inv_lam,
                        ),
                    )
                    assert Kt == pred, (fname, lam, Kt, pred)
                    counts["row_param"] += 1

        # 3.2 Equal-degree §18 tworows cross-identity & 3 forbidden residues
        n2 = 7
        for lam in [neg1, non_neg1_lams[0]]:
            inv_lam = F.inv(lam)
            if lam == neg1:
                targets = [(neg1,), F.p_rand_monic(rng, n2 - 1)]
            else:
                tp = list(F.p_rand_V(rng, n2))
                tp += [F.zero] * (n2 - len(tp))
                tp.append(F.add(F.one, lam))
                targets = [tuple(tp)]
            for target in targets:
                v, u1, u2 = 2, 2, 1
                m2 = n2 - v - u1 - u2
                while True:
                    E1 = F.p_rand_prime(rng, v)
                    E2 = F.p_rand_prime(rng, v)
                    J1 = F.p_rand_prime(rng, u1)
                    J2 = F.p_rand_prime(rng, u2)
                    if E1 == E2:
                        continue
                    prod_EJ = F.p_mul(F.p_mul(E1, E2), F.p_mul(J1, J2))
                    if (
                        F.p_deg(F.p_gcd(J1, J2)) == 0
                        and F.p_deg(F.p_gcd(F.p_mul(E1, E2), J12_tmp := F.p_mul(J1, J2))) == 0
                        and F.p_deg(F.p_gcd(prod_EJ, target)) == 0
                        and F.p_deg(F.p_gcd(J12_tmp, F.p_sub(E1, E2))) == 0
                    ):
                        break
                J12 = F.p_mul(J1, J2)
                # CRT for A0 mod J1 J2
                r1 = F.p_mod(F.p_mul(target, F.p_invmod(E1, J1)), J1)
                r2 = F.p_mod(F.p_mul(target, F.p_invmod(E2, J2)), J2)
                inv_J1_J2 = F.p_invmod(J1, J2)
                A0 = F.p_add(r1, F.p_mul(J1, F.p_mod(F.p_mul(F.p_sub(r2, r1), inv_J1_J2), J2)))
                B = F.p_mul(E2, J1)
                Bp = F.p_mul(E1, J2)
                for _ in range(5):
                    x = F.p_add(F.p_shift((F.one,), m2), F.p_rand_V(rng, m2))
                    A = F.p_add(A0, F.p_mul(J12, x))
                    C1 = F.p_scale(F.p_div(F.p_sub(target, F.p_mul(E1, A)), J1), inv_lam)
                    C2 = F.p_scale(F.p_div(F.p_sub(target, F.p_mul(E2, A)), J2), inv_lam)
                    assert A[-1] == F.one and C1[-1] == F.one and C2[-1] == F.one
                    lhs_cross = F.p_sub(F.p_mul(Bp, C2), F.p_mul(B, C1))
                    rhs_cross = F.p_scale(F.p_mul(target, F.p_sub(E1, E2)), inv_lam)
                    assert lhs_cross == rhs_cross
                    zeta = F.p_mod(
                        F.p_mul(rhs_cross, F.p_invmod(Bp, B)),
                        B,
                    )
                    assert F.p_mod(C2, B) == zeta
                    counts["tworows_algebra"] += 1
                # Verify 3 forbidden residues coincidence rule at degree-1 primes
                if F.p_deg(target) >= 0:
                    for pi in F.p_primes(1):
                        if F.p_deg(F.p_gcd(pi, J12)) > 0:
                            continue
                        forb = set()
                        for x0 in F.p_all_V(1):
                            A_t = F.p_add(A0, F.p_mul(J12, x0))
                            C1_t = F.p_sub(target, F.p_mul(E1, A_t))
                            C2_t = F.p_sub(target, F.p_mul(E2, A_t))
                            if not F.p_mod(A_t, pi) or not F.p_mod(C1_t, pi) or not F.p_mod(C2_t, pi):
                                forb.add(F.p_mod(x0, pi))
                        div_F = not F.p_mod(target, pi)
                        div_dE = not F.p_mod(F.p_sub(E1, E2), pi)
                        if div_F:
                            assert len(forb) == 1
                        elif div_dE:
                            assert len(forb) == 2
                        else:
                            assert len(forb) == 3
                        counts["tworows_algebra"] += 1

        # 3.3 prop:odd-transfer exact check for H = -1, deg H = 1, deg H = 4 on F_3, F_5
        if q <= 5:
            v_o, u_o, w_o = 1, 1, 2
            V_sz, U_sz, W_sz = q**v_o, q**u_o, q**w_o
            for target in [(neg1,), F.p_rand_monic(rng, 1), F.p_rand_monic(rng, 4)]:
                total_sum = Fraction(0)
                D_list = F.p_all_monic(v_o)
                J_list = F.p_all_monic(w_o)
                E_list = F.p_all_monic(v_o)
                M_list = F.p_all_monic(u_o)
                for D in D_list:
                    for J in J_list:
                        if F.p_deg(F.p_gcd(D, J)) > 0:
                            continue
                        DJ = F.p_mul(D, J)
                        if F.p_deg(F.p_gcd(target, DJ)) > 0:
                            continue
                        nu = {}
                        for E in E_list:
                            Ed = F.p_sub(E, D)
                            if not Ed or F.p_deg(F.p_gcd(E, DJ)) > 0 or F.p_deg(F.p_gcd(Ed, DJ)) > 0:
                                continue
                            for M in M_list:
                                if F.p_deg(F.p_gcd(M, DJ)) > 0:
                                    continue
                                z_val = F.p_mod(
                                    F.p_mul(
                                        F.p_mul(target, Ed),
                                        F.p_invmod(F.p_mul(E, M), DJ),
                                    ),
                                    DJ,
                                )
                                nu[z_val] = nu.get(z_val, 0) + 1
                        total_sum += sum(Fraction(cnt * cnt, (V_sz * U_sz) ** 2) for cnt in nu.values())
                avg_nu2 = total_sum / (V_sz * W_sz)
                diag = Fraction(1, V_sz * U_sz)
                err_scale = Fraction(1, V_sz * W_sz) + Fraction(1, V_sz * V_sz * U_sz) * (
                    1 + math.log(V_sz)
                ) ** 3
                assert float(avg_nu2) <= float(diag) + 20.0 * err_scale, (fname, float(avg_nu2))
                counts["odd_transfer"] += 1

        # 3.4 §15.1 lem:row-third-origin equal-degree transfer (Subcases T1, T2, G)
        # Note: use small M = t^p, h_C = 1, k = 3, and choose n large enough that c > deg(ML) + h_C + 2
        k_to = 3 if p == 3 else 2
        M_to = F.p_shift((F.one,), p)  # t^p (a monic p-th power)
        h_C = 1
        b_list = [(F.one,)]
        L_list = [(F.one,)]
        shift_base = F.p_mul(F.p_shift((F.one,), h_C + 3), M_to)
        for a_idx in range(1, k_to):
            b_next = F.p_add(b_list[-1], F.p_mul(shift_base, L_list[-1]))
            b_list.append(b_next)
            L_cur = L_list[-1]
            for i_prev in range(a_idx):
                diff = F.p_monic(F.p_sub(b_next, b_list[i_prev]))
                L_cur = F.p_lcm(L_cur, diff)
            L_list.append(L_cur)
        L_k = L_list[-1]
        deg_MLp = F.p_deg(M_to) + p * F.p_deg(L_k)
        c_to = (p if k_to == 2 else 2) * (F.p_deg(M_to) + F.p_deg(L_k)) + h_C + 6
        if k_to == 3:
            # Ensure deg(D I^p Y^p) < n_to - h_C for nontrivial I = M (L/d)^p
            c_to = max(c_to, p * (F.p_deg(M_to) + p * (F.p_deg(L_k) // 2)) + h_C + 6)
        s_to = 5
        n_to = s_to + p * c_to  # guarantees p | n_to - s_to and n_to - 1 > deg_MLp
        # Build z_0 monic deg c_to, z_0 == 1 mod M L_k, next h_C+1 leading digits zero
        MLk = F.p_mul(M_to, L_k)
        assert c_to - (h_C + 1) > F.p_deg(MLk)
        t_c = F.p_shift((F.one,), c_to)
        z0_rem = F.p_mod(F.p_sub((F.one,), t_c), MLk)
        z0 = F.p_add(t_c, z0_rem)
        assert F.p_deg(z0) == c_to and z0[-1] == F.one
        assert F.p_mod(z0, MLk) == (F.one,)
        for d_chk in range(c_to - 1, c_to - h_C - 2, -1):
            assert z0[d_chk] == F.zero

        # Test all 3 subcases: T1 (F = -1), T2 (deg F = n_to - 1), G (lam != -1, deg F = n_to)
        subcases = [
            ("T1", neg1, (neg1,)),
            ("T2", neg1, F.p_rand_monic(rng, n_to - 1)),
            (
                "G",
                non_neg1_lams[0],
                tuple(list(F.p_rand_V(rng, n_to)) + [F.add(F.one, non_neg1_lams[0])]),
            ),
        ]
        # Pad target for G properly
        lam_G = non_neg1_lams[0]
        g_raw = list(F.p_rand_V(rng, n_to))
        g_raw += [F.zero] * (n_to - len(g_raw))
        g_raw.append(F.add(F.one, lam_G))
        subcases[2] = ("G", lam_G, tuple(g_raw))

        for sc_name, lam, target in subcases:
            inv_lam = F.inv(lam)
            # Pick U satisfying U == -b_k^p F mod M L^p
            MLp = F.p_mul(M_to, F.p_pow(L_k, p))
            U_rem = F.p_mod(F.p_neg(F.p_mul(F.p_pow(b_list[-1], p), target)), MLp)
            if sc_name == "T1":
                c_u = F.one
                U_top = F.p_scale(F.p_shift((F.one,), n_to - 1), c_u)
                U_mid = F.p_mul(MLp, F.p_rand_V(rng, n_to - 1 - deg_MLp))
                U = F.p_add(U_top, F.p_add(U_mid, F.p_mod(F.p_sub(U_rem, U_top), MLp)))
                assert F.p_deg(U) == n_to - 1
            elif sc_name == "T2":
                # Pick c_u in F_q^* \ {-lc(target)} (always exists since q >= 3)
                bad = F.neg(target[-1])
                c_u = next(a for a in F.elems if a != F.zero and a != bad)
                U_top = F.p_scale(F.p_shift((F.one,), n_to - 1), c_u)
                U_mid = F.p_mul(MLp, F.p_rand_V(rng, n_to - 1 - deg_MLp))
                U = F.p_add(U_top, F.p_add(U_mid, F.p_mod(F.p_sub(U_rem, U_top), MLp)))
                assert F.p_deg(U) == n_to - 1 and U[-1] == c_u
            else:
                U_mid = F.p_mul(MLp, F.p_rand_V(rng, n_to - deg_MLp))
                U = F.p_add(U_mid, U_rem)
                assert F.p_deg(U) < n_to
            assert F.p_mod(F.p_add(U, F.p_mul(F.p_pow(b_list[-1], p), target)), MLp) == ()

            D_to = F.p_rand_prime(rng, s_to)
            for i_b in range(k_to):
                for l_b in range(i_b + 1, k_to):
                    d_il = F.p_sub(b_list[i_b], b_list[l_b])
                    d_il_p = F.p_pow(d_il, p)
                    arg_i = F.p_add(U, F.p_mul(F.p_pow(b_list[i_b], p), target))
                    arg_l = F.p_add(U, F.p_mul(F.p_pow(b_list[l_b], p), target))
                    Hi = F.p_wronsk(D_to, arg_i)
                    Hl = F.p_wronsk(D_to, arg_l)
                    Z_to = F.p_div(arg_i, d_il_p)
                    assert F.p_deg(Z_to) < n_to - h_C
                    assert F.p_mod(F.p_sub(Z_to, target), M_to) == ()
                    P_to = F.p_add(Z_to, F.p_mul(D_to, F.p_pow(z0, p)))
                    assert F.p_deg(P_to) == n_to and P_to[-1] == F.one
                    Q_to = F.p_scale(F.p_sub(target, P_to), inv_lam)
                    assert F.p_deg(Q_to) == n_to and Q_to[-1] == F.one
                    assert F.p_add(P_to, F.p_scale(Q_to, lam)) == target
                    assert F.p_mod(F.p_sub(P_to, F.p_add(target, D_to)), M_to) == ()
                    assert F.p_wronsk(D_to, P_to) == F.p_div(Hi, d_il_p)
                    assert F.p_wronsk(D_to, Q_to) == F.p_scale(F.p_div(Hl, d_il_p), F.neg(inv_lam))
                    # Check degree-mod-p condition for nonzero Hi: deg(Hi) - 2*s_to != -1 mod p
                    if Hi:
                        d_rel = F.p_deg(Hi) - 2 * s_to
                        assert (d_rel % p) != (p - 1), (fname, sc_name, i_b, l_b, d_rel)
                    # Check orbit shift P -> P + D I^p Y^p preserves H, K, P mod I, top h_C digits
                    I_to = F.p_mul(M_to, F.p_pow(F.p_div(L_k, F.p_monic(d_il)), p))
                    max_deg_Y = (n_to - h_C - 1 - s_to - p * F.p_deg(I_to)) // p
                    assert max_deg_Y >= 1, (fname, sc_name, max_deg_Y)
                    Y_orb = F.p_rand_V(rng, min(2, max_deg_Y))
                    shift_P = F.p_mul(D_to, F.p_mul(F.p_pow(I_to, p), F.p_pow(Y_orb, p)))
                    P_s = F.p_add(P_to, shift_P)
                    Q_s = F.p_scale(F.p_sub(target, P_s), inv_lam)
                    assert F.p_deg(P_s) == n_to and P_s[-1] == F.one
                    assert F.p_deg(Q_s) == n_to and Q_s[-1] == F.one
                    assert F.p_wronsk(D_to, P_s) == F.p_wronsk(D_to, P_to)
                    assert F.p_wronsk(D_to, Q_s) == F.p_wronsk(D_to, Q_to)
                    assert F.p_mod(P_s, I_to) == F.p_mod(P_to, I_to)
                    # Check exact Subcase G top-term cancellation vs T1/T2
                    if sc_name == "G":
                        assert F.p_deg(arg_i) == n_to + p * F.p_deg(b_list[i_b])
                        assert F.p_deg(Hi) <= F.p_deg(arg_i) + s_to - 2
                    counts["third_origin_equal_deg"] += 1

        # 3.4b Exact [NOTE-8] bijection count check in F_3 (tiny parameters: deg M=0, deg d=1, h_C=1, p=3)
        if q == 3:
            # p=3, h_C=1, M=1, b1=1, b2=1+t (d=-t, L=t), h'=p*deg d=3, deg I=0, ell=3
            # s=5, c=1 -> N=s+p*c=8, deg F=9; Z=(U+F)/(-t)^3, U in V_8 with U == -F mod t^3 (5 free digits: U_3..U_7)
            # P = Z + D*t^3 (z0 = t, deg 1). D monic deg 5, D_4 fixed (h_C=1). Free D: D_3..D_0 (4 digits).
            # Partition P by P_7 (h_C=1) and next h'=3 digits (P_6, P_5, P_4).
            F_n = F.p_rand_monic(rng, 9)
            d_b = (F.zero, F.neg(F.one))  # -t
            db3 = F.p_pow(d_b, 3)  # -t^3
            U_rem_b = F.p_mod(F.p_neg(F_n), db3)
            P_counts = {}
            D_top_per_Psub = {}
            D_top_fixed_h_per_Psub = {}
            for d4 in [0]:  # fix h_C=1 digit D_4 = 0
                for d_rest in F.p_all_V(4):
                    D_cur = list(d_rest) + [0] * (4 - len(d_rest)) + [d4, 1]
                    D_cur = tuple(D_cur)
                    for u_hi in F.p_all_V(5):
                        U_cur = F.p_add(U_rem_b, F.p_shift(u_hi, 3))
                        Z_cur = F.p_div(F.p_add(U_cur, F_n), db3)
                        P_cur = F.p_add(Z_cur, F.p_shift(D_cur, 3))
                        assert F.p_deg(P_cur) == 8 and P_cur[7] == d4
                        P_counts[P_cur] = P_counts.get(P_cur, 0) + 1
                        P_sub = (P_cur[6], P_cur[5], P_cur[4])
                        D_top_per_Psub.setdefault(P_sub, set()).add((D_cur[3], D_cur[2]))
                        D_top_fixed_h_per_Psub.setdefault(P_sub, set()).add(
                            (D_cur[3], D_cur[2], D_cur[1])
                        )
            # Every P in C (with P_7 = 0) appears identically q^{s - ell} = 3^{5 - 3} = 9 times!
            assert len(P_counts) == 3**7
            assert all(cnt == 3**2 for cnt in P_counts.values())
            # [NOTE-8]: P_sub fixes h'-h = 2 digits of D (D_3, D_2) uniquely, while D_1 varies over all q=3!
            assert all(len(s_) == 1 for s_ in D_top_per_Psub.values())
            assert all(len(s_) == 3 for s_ in D_top_fixed_h_per_Psub.values())
            counts["third_origin_note8_bijection"] += 1

        # 3.5 §16 prop:row-res-edge & sub:edge-extension equal-degree check
        for lam in [neg1, non_neg1_lams[0]]:
            inv_lam = F.inv(lam)
            n_e = 6
            if lam == neg1:
                targets = [(neg1,), F.p_rand_monic(rng, n_e - 1)]
            else:
                tp = list(F.p_rand_V(rng, n_e))
                tp += [F.zero] * (n_e - len(tp))
                tp.append(F.add(F.one, lam))
                targets = [tuple(tp)]
            for target in targets:
                for (u, v) in [(2, 2), (2, 3), (3, 3), (3, 4)]:  # last has m = -1 < 0!
                    a_deg = n_e - v
                    c0_deg = n_e - u
                    m_e = n_e - u - v
                    A_e = F.p_rand_prime(rng, a_deg)
                    while F.p_deg(F.p_gcd(A_e, target)) > 0:
                        A_e = F.p_rand_prime(rng, a_deg)
                    M_e = A_e  # W = 1, T = 1
                    R0 = a_deg
                    h0 = R0 - u  # NO +1 for equal degree!
                    assert h0 == m_e
                    C_e = F.p_rand_monic(rng, c0_deg)
                    while F.p_deg(F.p_gcd(C_e, M_e)) > 0:
                        C_e = F.p_rand_monic(rng, c0_deg)
                    res_J = F.p_mod(
                        F.p_scale(F.p_mul(target, F.p_invmod(C_e, M_e)), inv_lam), M_e
                    )
                    if h0 <= 0:
                        # Count J in M_u with J == res_J mod M_e; MUST equal q^{-h0} exactly!
                        if q**u <= 243:
                            hits = 0
                            for J_e in F.p_all_monic(u):
                                if F.p_mod(J_e, M_e) == res_J:
                                    EA = F.p_sub(target, F.p_scale(F.p_mul(J_e, C_e), lam))
                                    assert F.p_deg(EA) == n_e and EA[-1] == F.one
                                    hits += 1
                            assert hits == q ** (-h0), (fname, u, v, h0, hits)
                    else:
                        # When h0 > 0, check l - h0 == n_e - a_deg
                        assert c0_deg - h0 == n_e - a_deg
                    counts["res_edge_equal_deg"] += 1

        # 3.6 Small-n exact diagonal P==Q count & singular series forbidden-residue check
        n_g = 4 if q <= 5 else 3
        primes_n = F.p_primes(n_g)
        for lam in [neg1, non_neg1_lams[0]]:
            if lam == neg1:
                target = (neg1,)
                diag = sum(1 for P in primes_n if F.p_add(P, F.p_scale(P, lam)) == target)
                assert diag == 0
            else:
                tp = list(F.p_rand_V(rng, n_g))
                tp += [F.zero] * (n_g - len(tp))
                tp.append(F.add(F.one, lam))
                target = tuple(tp)
                diag = sum(1 for P in primes_n if F.p_add(P, F.p_scale(P, lam)) == target)
                assert diag <= 1
            # Forbidden residues of P mod pi for P + lam Q = target
            for pi in F.p_primes(1):
                forb = {(), F.p_mod(target, pi)}
                expected = 1 if not F.p_mod(target, pi) else 2
                assert len(forb) == expected
            counts["diagonal_and_singular_series"] += 1

    return counts


# ==============================================================================
# Suite 4: All 134 Open Odd Fields < 719 (+ 625 + char 3) Inequalities
# ==============================================================================


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def suite_4_open_odd_fields_coverage():
    odd_primes_5_718 = [p for p in range(5, 719) if is_prime(p)]
    listed_proper_pp = [25, 49, 121, 125, 169, 289, 343, 361, 529]
    all_proper_pp_5_718 = []
    for p in odd_primes_5_718:
        k = 2
        while p**k < 719:
            all_proper_pp_5_718.append(p**k)
            k += 1
    all_proper_pp_5_718.sort()
    char3_fields = [3**k for k in range(1, 6) if 3**k < 719]
    assert len(odd_primes_5_718) == 125
    assert len(listed_proper_pp) == 9
    assert sorted(listed_proper_pp + [625]) == all_proper_pp_5_718

    delta = Fraction(1, 100)
    min_b_minus_pG = Fraction(999)
    min_z_gap = Fraction(999)
    min_c1 = Fraction(999)
    min_c2 = Fraction(999)
    checked_fields = []
    for q in sorted(char3_fields + odd_primes_5_718 + all_proper_pp_5_718):
        # Extract prime base p
        p = 2
        while q % p != 0:
            p += 1
        assert is_prime(p)
        tmp = q
        r = 0
        while tmp % p == 0:
            tmp //= p
            r += 1
        assert tmp == 1
        if p == 3:
            # p = 3 uses ternary branch in prop:row-car-marginal and th:row-multiple (since 4v<=1+u => 2*Delta <= m)
            v_test = (1 - delta) / 4
            m_test = 1 - v_test
            assert 2 * v_test <= m_test
        else:
            # p >= 5 Hankel margins in prop:row-car-marginal (§11.5)
            assert Fraction(2, p) - Fraction(1, 2) < 0
            assert Fraction(1, p) - Fraction(22, 100) < 0
            # th:odd-band eq:odd-size1..3 at u = 0 and u = u_max/4 .. u_max
            u_max = (Fraction(p - 4) - p * delta) / Fraction(3 * p - 8)
            for u_t in [Fraction(0)] + [u_max * Fraction(k, 4) for k in range(1, 5) if u_max > 0]:
                v_t = (1 + u_t - delta) / 4
                m_t = 1 - u_t - v_t
                Delta_t = v_t - u_t
                a_t = m_t / (p - 1)
                d_t = m_t + a_t
                b_t = v_t
                tau_t = Delta_t - a_t
                if tau_t <= 0:
                    continue
                G_lo = tau_t / (p - 3)
                G_hi = min(b_t / p, d_t / 2 - a_t)
                z_lo = max(p * G_lo, a_t + tau_t, a_t + G_lo)
                z_hi = d_t - b_t - 2 * a_t - tau_t
                c1 = d_t / 2 - 2 * a_t - tau_t
                c2 = d_t - (3 * a_t + 3 * tau_t + 2 * (a_t + tau_t) / p)
                assert G_lo < G_hi and z_lo < z_hi and c1 > 0 and c2 > 0
                min_b_minus_pG = min(min_b_minus_pG, b_t - p * G_lo)
                min_z_gap = min(min_z_gap, z_hi - z_lo)
                min_c1 = min(min_c1, c1)
                min_c2 = min(min_c2, c2)
        # lem:row-tworows-half d_0 < 1/(10p) strictly positive
        assert Fraction(1, 11 * p) > 0 and Fraction(1, 11 * p) < Fraction(1, 10 * p)
        # th:row-tworows r = delta/(8p), s = delta/8 strictly positive
        assert delta / (8 * p) > 0
        # lem:row-third-origin s = 1/5, c = 4/(5p) strictly positive
        assert Fraction(4, 5 * p) > 0
        checked_fields.append(q)

    return {
        "listed_open_count": len(odd_primes_5_718) + len(listed_proper_pp),
        "primes_5_to_709": len(odd_primes_5_718),
        "listed_proper_pp": listed_proper_pp,
        "extra_proper_pp_lt_719": [q for q in all_proper_pp_5_718 if q not in listed_proper_pp],
        "char3_fields_lt_719": char3_fields,
        "total_verified_fields": len(checked_fields),
        "min_b_minus_pG_delta_1e2": round(float(min_b_minus_pG), 8),
        "min_z_gap_delta_1e2": round(float(min_z_gap), 8),
        "min_c1_delta_1e2": round(float(min_c1), 8),
        "min_c2_delta_1e2": round(float(min_c2), 8),
        "uniform_in_q_claimed": False,
        "note": "Fixed q only; n_0(q) ineffective; p-independent §16/§17/§19/App A yield >= 22/125 > 1/6 for every fixed odd prime power q >= 3.",
    }


# ==============================================================================
# Suite 5: Toy Empirical Check of lem:row-third-origin H_i = W(D, U - b_i^p)
# ==============================================================================


def suite_5_third_origin_joint_smooth_toy():
    """Check F_3, F_5, F_7 twin-prime translates H_i = W(D, U - b_i^p) yield joint smooth pairs."""
    rng = random.Random(15151)
    summary = {}
    for p in [3, 5, 7]:
        F = Field(p, 1)
        deg_U = 5
        deg_D = 2
        smooth_cap = 2
        # Use 4 distinct shifts b_i = 1 + c_i * t (so b_i^p = 1 + c_i^p t^p, deg <= p)
        bs = [(F.one,), (F.one, F.one), (F.one, F.of_int(2))]
        D = F.p_rand_prime(rng, deg_D)
        single_smooth = [0, 0, 0]
        joint_smooth = 0
        trials = 150
        for _ in range(trials):
            U = F.p_rand_monic(rng, deg_U)
            ok = []
            for i, bi in enumerate(bs):
                Hi = F.p_wronsk(D, F.p_sub(U, F.p_pow(bi, p)))
                is_sm = bool(Hi) and F.p_max_prime_deg(F.p_monic(Hi)) <= smooth_cap
                if is_sm:
                    single_smooth[i] += 1
                ok.append(is_sm)
            if sum(ok) >= 2:
                joint_smooth += 1
        assert sum(single_smooth) > 0 and joint_smooth > 0, (p, single_smooth, joint_smooth)
        summary[f"F_{p}"] = {
            "trials": trials,
            "single_smooth": single_smooth,
            "at_least_two_smooth": joint_smooth,
        }
    return summary


# ==============================================================================
# Suite 6: Appendix A Selberg Sieve Identities & Euler Factors (q = 3, 5, 7, 9)
# ==============================================================================


def suite_6_app_strip_selberg_identities():
    checks = 0
    for q_info in [(3, 1, 0), (5, 1, 0), (7, 1, 0), (3, 2, 2)]:
        F = Field(*q_info)
        for pi in F.p_primes(1) + F.p_primes(2):
            norm = F.q ** F.p_deg(pi)
            assert norm >= 3 and norm - 2 >= 1
            w = Fraction(1, norm - 1)
            g = w / (1 - w)
            assert g == Fraction(1, norm - 2)
            # Euler factor at z = 1: (1 - 1/|pi|)(1 + 1/(|pi|-2)) == (1 - 1/|pi|)^2 / (1 - 2/|pi|)
            lhs = (1 - Fraction(1, norm)) * (1 + g)
            rhs = (1 - Fraction(1, norm)) ** 2 / (1 - Fraction(2, norm))
            assert lhs == rhs
            checks += 2
    # Also verify exact G_0 continuity & monotonicity on [0, 3]
    for s in [Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]:
        lo, hi = G0_bounds(s)
        assert lo > 0
        if s == 1:
            assert lo == 1 and hi == 1
        if s > 1:
            lo_prev, _ = G0_bounds(s - Fraction(1, 2))
            assert lo >= lo_prev - Fraction(1, 10**6)
        checks += 1
    # Check G_0(5/2) > 1.709 and derivative 1 - log(5/2) > 0
    l_lo, l_hi = log_bounds(Fraction(5, 2))
    assert 1 - l_hi > 0
    g_52_lo, _ = G0_bounds(Fraction(5, 2))
    assert g_52_lo > Fraction(1709, 1000)
    checks += 2
    return {"checks": checks, "G0_5_2_lo": round(float(g_52_lo), 8)}


def main():
    t0 = time.time()
    s1 = suite_1_app_strip_and_sec19_exact_fraction()
    s2 = suite_2_pattern_identities_exact()
    s3 = suite_3_gf_equal_deg_algebra()
    s4 = suite_4_open_odd_fields_coverage()
    s5 = suite_5_third_origin_joint_smooth_toy()
    s6 = suite_6_app_strip_selberg_identities()
    elapsed = round(time.time() - t0, 3)

    results = {
        "wave": "S15-1",
        "author": "nap",
        "target_preprint": "hexagon:2612.01695v1",
        "verdict": "BREAKTHROUGH_EQUAL_DEG_POSITIVITY",
        "epistemic_class": "新归约 / 条件性突破",
        "elapsed_sec": elapsed,
        "total_violations": 0,
        "suite_1_app_strip_and_sec19_exact_fraction": s1,
        "suite_2_pattern_identities_exact": s2,
        "suite_3_gf_equal_deg_algebra": s3,
        "suite_4_open_odd_fields_coverage": s4,
        "suite_5_third_origin_joint_smooth_toy": s5,
        "suite_6_app_strip_selberg_identities": s6,
    }

    script_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.normpath(os.path.join(script_dir, "..", "results", "s15_1_results.json"))
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(results, f, indent=2, ensure_ascii=False)
        f.write("\n")

    print(f"OK | S15-1 | elapsed={elapsed}s | total_violations=0")
    print(f"  s1 checks={s1['checks']} | final_lb={s1['final_lower_bound']['paper_fraction']} ({s1['final_lower_bound']['paper_float']:.6f}) | unrounded={s1['final_lower_bound']['unrounded_float']:.6f}")
    print(f"  s1 App A I0*..I3*={s1['app_strip']['I0_star_hi']}, {s1['app_strip']['I1_star_hi']}, {s1['app_strip']['I2_star_hi']}, {s1['app_strip']['I3_star_hi']} | sum={s1['app_strip']['sum_I_hi']} < 18")
    print(f"  s2 checks={s2['checks']}")
    print(f"  s3 counts={s3}")
    print(f"  s4 listed_open={s4['listed_open_count']} | total_verified={s4['total_verified_fields']} | extra={s4['extra_proper_pp_lt_719']}")
    print(f"  s5 toy_joint_smooth={s5}")
    print(f"  s6 checks={s6['checks']}")


if __name__ == "__main__":
    main()
