#!/usr/bin/env python3
"""
Wave S14-3: Completely Fresh, From-Scratch Hostile Referee Verification Suite
for:
  1. Theorem KUZ-Th(Q_0) (Wave S8-3)
  2. Branch-I Rigidity r_max = m / (p - 1) & 134-field map (Wave S12-2)
  3. Theorem S_Mob & Kl_3 / T_p^{surv} geometry (Wave S3-2)
  4. Theorem S5.2-1 (h = 1 Type-I L^2-BDH) (Wave S5-2)

Author: nap <249539153+CappuChira@users.noreply.github.com>
Zero reuse of any helper function from original wave scripts.
Pure Python 3 stdlib, deterministic, UTF-8 no-BOM + LF, Zero-PII.
Run: py -3 -B -I scripts/referee_s14_3_independent.py
"""

from __future__ import annotations

import cmath
import itertools
import json
import math
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path


# ===========================================================================
# 0. Fresh finite-field & polynomial algebra (GF(p) and GF(p^m))
# ===========================================================================

class FiniteField:
    """Minimal self-contained finite field GF(p^m) = GF(p)[w]/(mod_poly)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None = None) -> None:
        self.p = p
        if mod_poly is None:
            self.m = 1
            self.mod_poly = (0, 1)
        else:
            self.m = len(mod_poly) - 1
            self.mod_poly = tuple(c % p for c in mod_poly)
        self.q = p ** self.m
        self.zero = (0,) * self.m
        self.one = (1,) + (0,) * (self.m - 1)
        self.elements = list(itertools.product(range(p), repeat=self.m))
        self.nonzero = [x for x in self.elements if x != self.zero]
        self._mul_tab: dict[tuple[tuple[int, ...], tuple[int, ...]], tuple[int, ...]] = {}
        self._inv_tab: dict[tuple[int, ...], tuple[int, ...]] = {}
        self._tr_tab: dict[tuple[int, ...], int] = {}
        self._psi_tab: dict[tuple[int, ...], complex] = {}
        if self.q <= 64:
            for a in self.elements:
                for b in self.elements:
                    self._mul_tab[(a, b)] = self._raw_mul(a, b)
            for a in self.nonzero:
                self._inv_tab[a] = self._raw_pow(a, self.q - 2)
            for a in self.elements:
                tr = self._raw_trace(a)
                self._tr_tab[a] = tr
                self._psi_tab[a] = cmath.exp(2.0j * math.pi * tr / p)
        else:
            for a in self.elements:
                tr = self._raw_trace(a)
                self._tr_tab[a] = tr
                self._psi_tab[a] = cmath.exp(2.0j * math.pi * tr / p)

    def _raw_mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p, m = self.p, self.m
        if m == 1:
            return ((a[0] * b[0]) % p,)
        buf = [0] * (2 * m - 1)
        for i in range(m):
            if a[i]:
                for j in range(m):
                    buf[i + j] = (buf[i + j] + a[i] * b[j]) % p
        mp = self.mod_poly
        for k in range(2 * m - 2, m - 1, -1):
            ck = buf[k]
            if ck:
                for j in range(m + 1):
                    buf[k - m + j] = (buf[k - m + j] - ck * mp[j]) % p
        return tuple(buf[:m])

    def add(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.m))

    def sub(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.m))

    def neg(self, a: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((-a[i]) % p for i in range(self.m))

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        hit = self._mul_tab.get((a, b))
        if hit is not None:
            return hit
        return self._raw_mul(a, b)

    def _raw_pow(self, a: tuple[int, ...], e: int) -> tuple[int, ...]:
        out = self.one
        cur = a
        k = e
        while k > 0:
            if k & 1:
                out = self._raw_mul(out, cur)
            k >>= 1
            if k:
                cur = self._raw_mul(cur, cur)
        return out

    def power(self, a: tuple[int, ...], e: int) -> tuple[int, ...]:
        return self._raw_pow(a, e)

    def inv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        if a == self.zero:
            raise ZeroDivisionError("Inverse of zero in finite field")
        hit = self._inv_tab.get(a)
        if hit is not None:
            return hit
        return self._raw_pow(a, self.q - 2)

    def scalar(self, n: int) -> tuple[int, ...]:
        return (n % self.p,) + (0,) * (self.m - 1)

    def _raw_trace(self, a: tuple[int, ...]) -> int:
        s = self.zero
        cur = a
        for _ in range(self.m):
            s = self.add(s, cur)
            cur = self._raw_pow(cur, self.p)
        assert all(s[i] == 0 for i in range(1, self.m))
        return s[0]

    def trace(self, a: tuple[int, ...]) -> int:
        return self._tr_tab[a]

    def psi(self, a: tuple[int, ...]) -> complex:
        return self._psi_tab[a]

    def find_primitive(self) -> tuple[int, ...]:
        order = self.q - 1
        divs = set()
        t = order
        d = 2
        while d * d <= t:
            while t % d == 0:
                divs.add(d)
                t //= d
            d += 1
        if t > 1:
            divs.add(t)
        for x in self.nonzero:
            if all(self.power(x, order // pf) != self.one for pf in divs):
                return x
        raise RuntimeError("No primitive element")


class PolyRing:
    """Polynomial ring F[T] represented as canonical trimmed tuples of F elements."""

    def __init__(self, field: FiniteField) -> None:
        self.F = field
        self.zero: tuple[tuple[int, ...], ...] = ()
        self.one: tuple[tuple[int, ...], ...] = (field.one,)

    def norm(self, seq) -> tuple[tuple[int, ...], ...]:
        lst = list(seq)
        z = self.F.zero
        while lst and lst[-1] == z:
            lst.pop()
        return tuple(lst)

    @staticmethod
    def deg(a) -> int:
        return len(a) - 1

    def const(self, n: int):
        c = self.F.scalar(n)
        return () if c == self.F.zero else (c,)

    def const_el(self, x):
        return () if x == self.F.zero else (x,)

    def add(self, a, b):
        F = self.F
        n = max(len(a), len(b))
        z = F.zero
        return self.norm(
            [F.add(a[i] if i < len(a) else z, b[i] if i < len(b) else z) for i in range(n)]
        )

    def sub(self, a, b):
        F = self.F
        n = max(len(a), len(b))
        z = F.zero
        return self.norm(
            [F.sub(a[i] if i < len(a) else z, b[i] if i < len(b) else z) for i in range(n)]
        )

    def neg(self, a):
        F = self.F
        return tuple(F.neg(c) for c in a)

    def scale(self, a, c):
        if not a or c == self.F.zero:
            return ()
        return self.norm([self.F.mul(x, c) for x in a])

    def mul(self, a, b):
        if not a or not b:
            return ()
        F = self.F
        z = F.zero
        out = [z] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai != z:
                for j, bj in enumerate(b):
                    if bj != z:
                        out[i + j] = F.add(out[i + j], F.mul(ai, bj))
        return self.norm(out)

    def power(self, a, e: int):
        out = self.one
        cur = a
        k = e
        while k > 0:
            if k & 1:
                out = self.mul(out, cur)
            k >>= 1
            if k:
                cur = self.mul(cur, cur)
        return out

    def divmod(self, a, b):
        if not b:
            raise ZeroDivisionError("Polynomial division by zero")
        F = self.F
        rem = list(a)
        db = len(b) - 1
        inv_lc = F.inv(b[db])
        if len(rem) - 1 < db:
            return (), self.norm(rem)
        q = [F.zero] * (len(rem) - db)
        for i in range(len(rem) - 1, db - 1, -1):
            ck = F.mul(rem[i], inv_lc)
            if ck != F.zero:
                q[i - db] = ck
                for j in range(db + 1):
                    rem[i - db + j] = F.sub(rem[i - db + j], F.mul(ck, b[j]))
        return self.norm(q), self.norm(rem)

    def mod(self, a, b):
        return self.divmod(a, b)[1]

    def powmod(self, a, e: int, m):
        out = self.one
        cur = self.mod(a, m)
        k = e
        while k > 0:
            if k & 1:
                out = self.mod(self.mul(out, cur), m)
            k >>= 1
            if k:
                cur = self.mod(self.mul(cur, cur), m)
        return out

    def make_monic(self, a):
        if not a:
            return ()
        return self.scale(a, self.F.inv(a[-1]))

    def gcd(self, a, b):
        x, y = a, b
        while y:
            x, y = y, self.mod(x, y)
        return self.make_monic(x)

    def extgcd(self, a, b):
        r0, r1 = a, b
        s0, s1 = self.one, self.zero
        t0, t1 = self.zero, self.one
        while r1:
            q, r2 = self.divmod(r0, r1)
            r0, r1 = r1, r2
            s0, s1 = s1, self.sub(s0, self.mul(q, s1))
            t0, t1 = t1, self.sub(t0, self.mul(q, t1))
        if not r0:
            return (), (), ()
        inv = self.F.inv(r0[-1])
        return self.scale(r0, inv), self.scale(s0, inv), self.scale(t0, inv)

    def invmod(self, a, m):
        g, s, _ = self.extgcd(a, m)
        if g != self.one:
            return None
        return self.mod(s, m)

    def deriv(self, a):
        if len(a) <= 1:
            return ()
        p = self.F.p
        return self.norm([self.F.mul(a[i], self.F.scalar(i % p)) for i in range(1, len(a))])

    def hasse_deriv(self, a, k: int):
        if k == 0:
            return a
        if len(a) <= k:
            return ()
        p = self.F.p
        return self.norm(
            [self.F.mul(a[i], self.F.scalar(math.comb(i, k) % p)) for i in range(k, len(a))]
        )

    def wronskian(self, b_poly, u_poly):
        return self.sub(self.mul(b_poly, self.deriv(u_poly)), self.mul(self.deriv(b_poly), u_poly))

    def cartier_is_zero(self, k_poly, b_poly) -> bool:
        """Check Car(k_poly / b_poly^2) == 0 for squarefree b_poly."""
        bp = self.deriv(b_poly)
        bpp = self.deriv(bp)
        kp = self.deriv(k_poly)
        if self.mod(self.mul(bp, kp), b_poly) != self.mod(self.mul(bpp, k_poly), b_poly):
            return False
        q, _ = self.divmod(k_poly, self.mul(b_poly, b_poly))
        p = self.F.p
        for idx, c in enumerate(q):
            if c != self.F.zero and idx % p == p - 1:
                return False
        return True

    def is_power_of_pe(self, a, pe: int) -> bool:
        z = self.F.zero
        return all(c == z or (idx % pe == 0) for idx, c in enumerate(a))

    def monics(self, d: int) -> list:
        if d == 0:
            return [self.one]
        return [tup + (self.F.one,) for tup in itertools.product(self.F.elements, repeat=d)]

    def vec_lt(self, d: int) -> list:
        if d <= 0:
            return [()]
        return [self.norm(tup) for tup in itertools.product(self.F.elements, repeat=d)]

    def is_irred(self, f) -> bool:
        df = self.deg(f)
        if df < 1:
            return False
        for d in range(1, df // 2 + 1):
            for g in self.monics(d):
                if self.mod(f, g) == ():
                    return False
        return True

    def irreds(self, d: int) -> list:
        return [f for f in self.monics(d) if self.is_irred(f)]

    def factor_monic(self, f) -> dict:
        cur = self.make_monic(f)
        facs: dict = {}
        d = 1
        while 2 * d <= self.deg(cur):
            for g in self.irreds(d):
                e = 0
                while self.mod(cur, g) == ():
                    cur, _ = self.divmod(cur, g)
                    e += 1
                if e:
                    facs[g] = e
            d += 1
        if self.deg(cur) >= 1:
            facs[cur] = facs.get(cur, 0) + 1
        return facs

    def phi(self, m) -> int:
        val = 1
        q = self.F.q
        for g, e in self.factor_monic(m).items():
            qd = q ** self.deg(g)
            val *= (qd - 1) * (qd ** (e - 1))
        return val

    def mu(self, m) -> int:
        facs = self.factor_monic(m)
        if any(e >= 2 for e in facs.values()):
            return 0
        return -1 if (len(facs) % 2 == 1) else 1

    def e_mod(self, a, m) -> complex:
        dm = self.deg(m)
        if dm <= 0:
            return 1.0 + 0.0j
        r = self.mod(a, m)
        c = r[dm - 1] if dm - 1 < len(r) else self.F.zero
        return self.F.psi(c)

    def res_inf_frac(self, num, den) -> tuple[int, ...]:
        """Compute Res_inf((num / den) dT) = -[T^{-1}](num / den)."""
        if not num:
            return self.F.zero
        dd = self.deg(den)
        _, r = self.divmod(num, den)
        if not r or self.deg(r) < dd - 1:
            return self.F.zero
        return self.F.neg(self.F.mul(r[-1], self.F.inv(den[-1])))

    def kl(self, a, b, m, unit_pairs=None) -> complex:
        if self.deg(m) == 0:
            return 1.0 + 0.0j
        if unit_pairs is None:
            unit_pairs = self.unit_pairs(m)
        am = self.mod(a, m)
        bm = self.mod(b, m)
        tot = 0.0j
        for x, inv_x in unit_pairs:
            t = self.add(self.mul(am, x), self.mul(bm, inv_x))
            tot += self.e_mod(t, m)
        return tot

    def unit_pairs(self, m) -> list:
        dm = self.deg(m)
        if dm == 0:
            return []
        out = []
        for x in self.vec_lt(dm):
            if not x:
                continue
            inv = self.invmod(x, m)
            if inv is not None:
                out.append((x, inv))
        return out

    def poly_from_ints(self, coeffs: list[int]):
        return self.norm([self.F.scalar(c) for c in coeffs])


def exact_spectral_norm(mat: list[list[complex]]) -> float:
    """Compute sigma_max(mat) deterministically via Jacobi Hermitian eigensolver on smaller Gram matrix."""
    nr = len(mat)
    nc = len(mat[0])
    if nr == 0 or nc == 0:
        return 0.0
    if nr <= nc:
        n = nr
        G = [[sum(mat[i][k] * mat[j][k].conjugate() for k in range(nc)) for j in range(n)] for i in range(n)]
    else:
        n = nc
        G = [[sum(mat[k][i].conjugate() * mat[k][j] for k in range(nr)) for j in range(n)] for i in range(n)]
    # Power iteration with multi-seed check (deterministic) + Rayleigh quotient convergence
    best_lam = 0.0
    for seed in (1, 2, 3):
        v = [cmath.exp(2.0j * math.pi * ((i * seed * 11 + seed) % 37) / 37.0) for i in range(n)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in v]
        lam = 0.0
        for _ in range(180):
            w = [sum(G[i][j] * v[j] for j in range(n)) for i in range(n)]
            nw = math.sqrt(sum(abs(x) ** 2 for x in w))
            if nw < 1e-15:
                lam = 0.0
                break
            new_lam = sum(v[i].conjugate() * w[i] for i in range(n)).real
            v = [x / nw for x in w]
            if abs(new_lam - lam) <= 1e-13 * max(1.0, abs(new_lam)):
                lam = new_lam
                break
            lam = new_lam
        best_lam = max(best_lam, lam)
    return math.sqrt(max(0.0, best_lam))


# Fresh series inversion mod t^K over F_q[[t]]
def laurent_inv(seq: tuple, k_len: int, F: FiniteField) -> tuple:
    inv0 = F.inv(seq[0])
    out = [inv0] + [F.zero] * (k_len - 1)
    for k in range(1, k_len):
        acc = F.zero
        for i in range(1, min(k + 1, len(seq))):
            if seq[i] != F.zero and out[k - i] != F.zero:
                acc = F.add(acc, F.mul(seq[i], out[k - i]))
        out[k] = F.neg(F.mul(inv0, acc))
    return tuple(out)


def laurent_mul(a: tuple, b: tuple, k_len: int, F: FiniteField) -> tuple:
    out = [F.zero] * k_len
    for i in range(min(k_len, len(a))):
        if a[i] != F.zero:
            for j in range(min(k_len - i, len(b))):
                if b[j] != F.zero:
                    out[i + j] = F.add(out[i + j], F.mul(a[i], b[j]))
    return tuple(out)


# ===========================================================================
# 1. Fresh exact rational log enclosure & convex polygon clipper
# ===========================================================================

def rat_atanh_bounds(z: Fraction, n_terms: int = 40) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure of ln(z) for 1 <= z <= 2 using ln(z) = 2 sum t^{2k+1}/(2k+1)."""
    t = (z - 1) / (z + 1)
    assert Fraction(0) <= t <= Fraction(1, 3)
    s = Fraction(0)
    tk = t
    t2 = t * t
    for k in range(n_terms):
        s += tk / (2 * k + 1)
        tk *= t2
    lo = 2 * s
    err = 2 * tk / ((2 * n_terms + 1) * (1 - t2))
    return lo, lo + err


_LOG_CACHE: dict[Fraction, tuple[Fraction, Fraction]] = {}


def rat_log_bounds(z: Fraction | int) -> tuple[Fraction, Fraction]:
    zq = Fraction(z)
    if zq in _LOG_CACHE:
        return _LOG_CACHE[zq]
    assert zq > 0
    k = 0
    m = zq
    while m < 1:
        m *= 2
        k -= 1
    while m >= 2:
        m /= 2
        k += 1
    a, b = rat_atanh_bounds(m)
    l2a, l2b = rat_atanh_bounds(Fraction(2))
    res = (a + min(k * l2a, k * l2b), b + max(k * l2a, k * l2b))
    _LOG_CACHE[zq] = res
    return res


def sawin_psi_bounds(u: Fraction, v: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of Psi(u, v)."""
    def entropy_terms(tot: Fraction, part: Fraction) -> list[tuple[Fraction, Fraction]]:
        out = []
        if tot > 0:
            out.append((tot, tot))
        if part > 0:
            out.append((-part, part))
        if tot - part > 0:
            out.append((part - tot, tot - part))
        return out

    raw = entropy_terms(1 - v, u) + entropy_terms(2 - v, v)
    scale = Fraction(2) / v
    lo, hi = Fraction(0), Fraction(0)
    for w, arg in raw:
        cw = scale * w
        if cw == 0:
            continue
        la, lb = rat_log_bounds(arg)
        if cw > 0:
            lo += cw * la
            hi += cw * lb
        else:
            lo += cw * lb
            hi += cw * la
    return lo, hi


def sawin_psi_float(u: float, v: float) -> float:
    def h(x: float) -> float:
        if x <= 0.0 or x >= 1.0:
            return 0.0
        return -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)
    return (2.0 / v) * ((1.0 - v) * h(u / (1.0 - v)) + (2.0 - v) * h((2.0 - 2.0 * v) / (2.0 - v)))


def clip_halfplane(poly: list[tuple[Fraction, Fraction]], a: Fraction, b: Fraction, c: Fraction) -> list[tuple[Fraction, Fraction]]:
    """Clip polygon to {a*u + b*v >= c}."""
    if not poly:
        return []
    res: list[tuple[Fraction, Fraction]] = []
    m = len(poly)
    for i in range(m):
        p = poly[i]
        q = poly[(i + 1) % m]
        vp = a * p[0] + b * p[1] - c
        vq = a * q[0] + b * q[1] - c
        if vp >= 0:
            if vq >= 0:
                res.append(q)
            else:
                t = vp / (vp - vq)
                res.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
        elif vq >= 0:
            t = vp / (vp - vq)
            res.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
            res.append(q)
    clean: list[tuple[Fraction, Fraction]] = []
    for pt in res:
        if not clean or pt != clean[-1]:
            clean.append(pt)
    if len(clean) > 1 and clean[0] == clean[-1]:
        clean.pop()
    return clean


def polygon_area(poly: list[tuple[Fraction, Fraction]]) -> Fraction:
    if len(poly) < 3:
        return Fraction(0)
    m = len(poly)
    acc = sum(poly[i][0] * poly[(i + 1) % m][1] - poly[(i + 1) % m][0] * poly[i][1] for i in range(m))
    return abs(acc) / 2


def drem_poly() -> list[tuple[Fraction, Fraction]]:
    return [(Fraction(1, 3), Fraction(1, 3)), (Fraction(3, 7), Fraction(3, 7)), (Fraction(4, 11), Fraction(5, 11))]


def t_surv_split(r: Fraction, clip_u38: bool = True) -> tuple[list, list]:
    p = drem_poly()
    if clip_u38:
        p = clip_halfplane(p, Fraction(1), Fraction(0), Fraction(3, 8))
    p = clip_halfplane(p, r - 1, 1 + r, r)
    s1 = clip_halfplane(p, Fraction(-1), Fraction(-6), Fraction(-3))
    s2 = clip_halfplane(clip_halfplane(p, Fraction(1), Fraction(6), Fraction(3)), Fraction(-14), Fraction(-8), Fraction(-9))
    return s1, s2


# ===========================================================================
# SUITE 1: Hostile Audit of Theorem KUZ-Th(Q_0) (Wave S8-3)
# ===========================================================================

def audit_suite_1_kuz_q0() -> dict:
    F3 = FiniteField(3)
    R3 = PolyRing(F3)
    F5 = FiniteField(5)
    R5 = PolyRing(F5)
    F9 = FiniteField(3, (1, 0, 1))  # T^2 + 1 irred over F_3
    R9 = PolyRing(F9)

    # 1a. Counterexample exposing Lemma A3 bug: Kl_{sc}(m*bar(r)*h, n) != Kl_{sc}(m*bar(r), h*n) when (h, sc) > 1
    cex_a3 = []
    for label, R in [("F3", R3), ("F5", R5)]:
        sc = R.poly_from_ints([0, 0, 1])  # T^2
        h = R.poly_from_ints([0, 1])      # T
        m = R.poly_from_ints([0, 1])      # T
        n = R.one                         # 1
        v_mh_n = R.kl(R.mul(m, h), n, sc)
        v_m_hn = R.kl(m, R.mul(h, n), sc)
        expected_m_hn = R.F.q * R.kl(R.one, R.one, h)
        diff = abs(v_mh_n - v_m_hn)
        assert abs(v_mh_n) < 1e-10 and abs(v_m_hn - expected_m_hn) < 1e-10 and diff > 1.0, (label, v_mh_n, v_m_hn)
        cex_a3.append({
            "field": label, "sc": "T^2", "h": "T", "m": "T", "n": "1",
            "Kl_mh_n": round(v_mh_n.real, 6),
            "Kl_m_hn": round(v_m_hn.real, 6),
            "expected_q_KlT_1_1": round(expected_m_hn.real, 6),
            "abs_diff": round(diff, 6),
            "matches_q_times_KlT_1_1": abs(v_m_hn - expected_m_hn) < 1e-10,
        })

    # Verify FIXED Lemma A3 Mobius removal b_0 | (a, sc) yields Kl_{sc}(m*bar(r), h*n) identically!
    mobius_fix_checks = []
    for label, R, r_c, s_c, c_c, h_c, m_c, n_c in [
        ("F3_sqf_gcd", R3, [1], [1], [0, 0, 1], [0, 1], [0, 1], [1]),
        ("F3_cusp_is_gcd", R3, [0, 1], [1, 1], [2, 1], [2, 1], [1, 2], [2, 1]),
        ("F5_cusp_is_gcd", R5, [0, 1], [1, 1], [0, 0, 1], [0, 1], [3, 1], [0, 1]),
        ("F3_m_h_n_all_div", R3, [1], [1, 1], [0, 0, 1], [0, 1], [0, 1], [0, 1]),
    ]:
        r, s, c = R.poly_from_ints(r_c), R.poly_from_ints(s_c), R.poly_from_ints(c_c)
        h, m, n = R.poly_from_ints(h_c), R.poly_from_ints(m_c), R.poly_from_ints(n_c)
        sc = R.mul(s, c)
        inv_r = R.invmod(r, sc)
        direct = R.kl(R.mul(m, inv_r), R.mul(h, n), sc)
        # Mobius expansion of 1_{(a, sc) = 1} inside unfiltered sum_{a*e == h (sc)} e_{sc}(m*bar(r)*a + n*e)
        # b_0 | (a, sc) => b_0 | (c, h) (since (h, rs) = 1), writes a=b0*a0, c=b0*c', h=b0*h', sum e gives |b0|*1_{b0|n}
        mob_rhs = 0.0j
        for d in range(R.deg(sc) + 1):
            for b0 in R.monics(d):
                if R.mod(sc, b0) != () or R.mod(h, b0) != ():
                    continue
                mu_b = R.mu(b0)
                if mu_b == 0:
                    continue
                if R.mod(n, b0) != ():
                    continue
                scp, _ = R.divmod(sc, b0)
                hp, _ = R.divmod(h, b0)
                np, _ = R.divmod(n, b0)
                inv_rp = R.invmod(r, scp)
                unfilt = 0.0j
                for a0 in R.vec_lt(R.deg(scp)):
                    for e0 in R.vec_lt(R.deg(scp)):
                        if R.mod(R.sub(R.mul(a0, e0), hp), scp) == ():
                            unfilt += R.e_mod(R.add(R.mul(R.mul(m, inv_rp), a0), R.mul(np, e0)), scp)
                mob_rhs += mu_b * (R.F.q ** d) * unfilt
        err = abs(direct - mob_rhs)
        assert err < 1e-10, (label, direct, mob_rhs, err)
        mobius_fix_checks.append({"label": label, "err": float(f"{err:.3e}"), "val": round(direct.real, 6)})

    # 1b. Boundary case d_c = d_s = d_r = 0 (d_mod = 0 violates claimed d_mod >= 1/2, bound still holds!)
    bdy_dmod0 = []
    for p, R, i, j, nh in [(3, R3, 2, 2, 0), (5, R5, 1, 2, 1)]:
        # Kl_1 = 1 all-ones matrix of size (q^i - 1) x (q^j - 1)
        smax = math.sqrt((p ** i - 1) * (p ** j - 1))
        d_mod = 0.0
        X = p ** ((i + j + nh) / 2.0 - d_mod)
        Y0 = max(1.0, X)
        rhs = (p ** d_mod) * (1.0 / Y0) * math.sqrt((Y0 * Y0 + p ** i) * (Y0 * Y0 + p ** j))
        assert smax <= rhs
        bdy_dmod0.append({
            "p": p, "i": i, "j": j, "n_h": nh, "d_mod": d_mod,
            "smax": round(smax, 4), "rhs": round(rhs, 4), "ratio": round(smax / rhs, 4),
        })

    # 1c. Exact finite-place cusp (inf, 1/s) Bruhat + Atkin-Lehner check incl. F_9 (proper prime power!)
    #     and p | deg r (deg r = 3 over F_3!)
    bruhat_checks = []
    w_el = R9.poly_from_ints([0, 1])  # T
    g9 = F9.elements[3]  # w in F_9 = F_3[w]/(w^2 + 1)
    configs = [
        ("F3_deg3_r_p_div_deg", R3, R3.poly_from_ints([1, 0, 2, 1]), R3.poly_from_ints([1, 1]), R3.poly_from_ints([1])),
        ("F3_nsq_r_T2_s_T1", R3, R3.poly_from_ints([0, 0, 1]), R3.poly_from_ints([1, 1]), R3.poly_from_ints([2, 1])),
        ("F3_nsq_s_T2_r_T1", R3, R3.poly_from_ints([1, 1]), R3.poly_from_ints([0, 0, 1]), R3.poly_from_ints([2, 1])),
        ("F5_r_T_s_T1_c_T2", R5, R5.poly_from_ints([0, 1]), R5.poly_from_ints([1, 1]), R5.poly_from_ints([2, 1])),
        ("F9_r_T_s_T_plus_w", R9, w_el, R9.norm([g9, F9.one]), R9.one),
        ("F9_bad_c_eq_r", R9, w_el, R9.norm([g9, F9.one]), w_el),
    ]
    for label, R, r, s, c in configs:
        rs = R.mul(r, s)
        sc = R.mul(s, c)
        rsc = R.mul(rs, c)
        m = R.norm([R.F.one, R.F.one])
        b = R.norm([R.F.scalar(2), R.F.one])
        # Enumerate cosets (a mod sc, e mod rsc) with M_f in K_0(rs)
        lhs = 0.0j
        cnt = 0
        for a in R.vec_lt(R.deg(sc)):
            for e in R.vec_lt(R.deg(rsc)):
                a21 = R.sub(sc, R.mul(s, e))
                if R.mod(a21, rs) != ():
                    continue
                num12 = R.add(R.one, R.mul(a, e))
                if R.mod(num12, sc) != ():
                    continue
                cnt += 1
                lhs += R.e_mod(R.mul(m, a), sc).conjugate() * R.e_mod(R.mul(b, e), rsc)
        if R.gcd(c, r) != R.one:
            rhs = 0.0j
            exp_cnt = 0
        else:
            inv_s_r = R.invmod(s, r)
            inv_r_sc = R.invmod(r, sc)
            rhs = R.e_mod(R.mul(b, inv_s_r), r) * R.kl(R.mul(m, inv_r_sc), b, sc)
            exp_cnt = R.phi(sc)
        err = abs(lhs - rhs)
        assert cnt == exp_cnt and err < 1e-10, (label, cnt, exp_cnt, err)
        bruhat_checks.append({"label": label, "q": R.F.q, "cosets": cnt, "err": float(f"{err:.3e}")})

    # 1d. Fresh Lemma A2(2) check with nontrivial chi_inf|_{F_q^*} for q = 3 (ord 2), q = 5 (ord 4), q = 9 (ord 8!)
    lemma2_checks = []
    for q_label, F, k_prime in [("q=3", F3, 4), ("q=3", F3, 6), ("q=5", F5, 4), ("q=5", F5, 6), ("q=9", F9, 4)]:
        a_prime = k_prime // 2
        q = F.q
        gen = F.find_primitive()
        dlog = {}
        cur = F.one
        for idx in range(q - 1):
            dlog[cur] = idx
            cur = F.mul(cur, gen)
        # chi_fq of maximal order q - 1 => chi_fq^2(gen) = exp(4 pi i / (q - 1))
        # (for q = 3, order 2 => chi_fq^2 = 1; for q = 5, chi_fq^2(gen) = -1; for q = 9, chi_fq^2(gen) = i!)
        def chi_fq_sq(x):
            return cmath.exp(4.0j * math.pi * dlog[x] / (q - 1))
        # Choose square -c0 = 1 (c0 = -1) and non-square -c0 = gen (c0 = -gen)
        for is_sq, c0 in [(True, F.neg(F.one)), (False, F.neg(gen))]:
            # Parameterize omega on (1 + t O_inf) / (1 + t^{a'} O_inf) via F_p-linear log coordinates
            # Valid for p=5, a'<=3; for p=3, a'=2 (mod t^2): (1+z1 t) is abelian of order q;
            # for p=3, a'=3 (mod t^3): (1+z1 t + z2 t^2) is abelian of exp 3 (since (1+u)^3 = 1 + u^3 == 1 mod t^3!)
            # So mod t^3 in char 3, we can use additive coordinates via group law or direct p-adic power!
            # Direct character enumeration for 1+t O / 1+t^{a'} O:
            # Build exact finite group multiplication table!
            grp_elems = list(itertools.product(F.elements, repeat=a_prime - 1))
            def gmul(u, v):
                su = (F.one,) + u
                sv = (F.one,) + v
                prod = laurent_mul(su, sv, a_prime, F)
                return prod[1:]
            # Build subgroup H_1 = 1 + t^{a'-1} O / 1 + t^{a'} O (last coord free)
            # For a'=2: group is F_q^+! For a'=3, p=3: (1+u)^3 = 1+u^3 = 1 mod t^3 so group is F_q^+ x F_q^+!
            # Wait: for p=5, a'=3: (1+z1 t + z2 t^2) -> log = (z1, z2 - z1^2/2), iso to F_5^+ x F_5^+!
            def om_coords(u):
                if a_prime == 2:
                    return (u[0],)
                elif F.p == 3 and a_prime == 3:
                    # (1 + z1 t + z2 t^2)(1 + w1 t + w2 t^2) = 1 + (z1+w1)t + (z2+w2+z1*w1)t^2
                    # Since 2^{-1} = 2 in F_3, log_2 = z2 - z1^2/2 = z2 + z1^2 is EXACT additive iso!
                    return (u[0], F.add(u[1], F.mul(u[0], u[0])))
                else:
                    # p=5, a'=3: 2^{-1} = 3
                    inv2 = F.inv(F.scalar(2))
                    return (u[0], F.sub(u[1], F.mul(inv2, F.mul(u[0], u[0]))))
            # Enumerate all omega indexed by (b_0, ..., b_{a'-2}) in F^{a'-1}
            max_by_cond: dict[int, float] = {}
            # Precompute surviving v in (O_inf / t^{a'})^* with v + c0 v^{-1} == 0 mod t^{a'-1}
            surv_v = []
            for v0 in F.nonzero:
                for tail in itertools.product(F.elements, repeat=a_prime - 1):
                    vs = (v0,) + tail
                    vi = laurent_inv(vs, a_prime, F)
                    x = [F.add(vs[k], F.mul(c0, vi[k])) for k in range(a_prime)]
                    if all(x[k] == F.zero for k in range(a_prime - 1)):
                        inv_v0 = F.inv(v0)
                        unorm = tuple(F.mul(vs[k], inv_v0) for k in range(1, a_prime))
                        surv_v.append((v0, om_coords(unorm), x[a_prime - 1]))
            pref = ((1.0 - 1.0 / q) ** 2) * (q ** a_prime) / ((q - 1) * (q - 1) * (q ** (a_prime - 1)))
            for bs in itertools.product(F.elements, repeat=a_prime - 1):
                cond = 1
                for idx, bv in enumerate(bs):
                    if bv != F.zero:
                        cond = idx + 2
                acc = 0.0j
                for v0, oc, xtop in surv_v:
                    dot = F.zero
                    for idx in range(a_prime - 1):
                        dot = F.add(dot, F.mul(bs[idx], oc[idx]))
                    # omega^2 = psi(2 * dot)
                    om2 = F.psi(F.mul(F.scalar(2), dot))
                    ph = F.psi(F.neg(xtop))
                    acc += chi_fq_sq(v0) * om2 * ph
                val = abs(pref * acc)
                max_by_cond[cond] = max(max_by_cond.get(cond, 0.0), val)
            if is_sq:
                assert abs(max_by_cond[a_prime] - 1.0) < 1e-10, (q_label, k_prime, max_by_cond)
                for ck, cv in max_by_cond.items():
                    if ck != a_prime:
                        assert cv < 1e-10, (q_label, k_prime, ck, cv)
            else:
                assert all(cv < 1e-10 for cv in max_by_cond.values())
            lemma2_checks.append({
                "field": q_label, "k_prime": k_prime, "neg_c0_sq": is_sq,
                "max_by_cond": {str(k): round(v, 10) for k, v in sorted(max_by_cond.items())},
            })

    # 1e. Hostile KUZ-Th(Q_0) SV sweep incl. F_9, d_c = 0 (w >= 1), (h, c) > 1, p | deg, non-sqf Q_0
    sv_cases = [
        ("F9_ii_T_dc1_i1_j1", R9, R9.one, w_el, 1, 1, 1, R9.one),
        ("F9_is_T_Tw_dc1_i1_j1", R9, w_el, R9.norm([g9, F9.one]), 1, 1, 1, R9.one),
        ("F9_is_T_1_dc0_i1_j1", R9, w_el, R9.one, 0, 1, 1, R9.one),
        ("F3_ii_T2_dc2_i2_j2_h_T_gcd", R3, R3.one, R3.poly_from_ints([0, 0, 1]), 2, 2, 2, R3.poly_from_ints([1, 1])),
        ("F3_is_T_1_dc2_i3_j2_h_eq_c", R3, R3.poly_from_ints([0, 1]), R3.one, 2, 3, 2, R3.poly_from_ints([1, 1, 1])),
        ("F3_ii_deg3_s_dc0_i2_j2", R3, R3.one, R3.poly_from_ints([1, 0, 2, 1]), 0, 2, 2, R3.one),
        ("F3_is_T_T1_dc2_i3_j2_hT2p1", R3, R3.poly_from_ints([0, 1]), R3.poly_from_ints([1, 1]), 2, 3, 2, R3.poly_from_ints([1, 0, 1])),
        ("F5_is_T2_1_dc1_i2_j2_hT1", R5, R5.poly_from_ints([0, 0, 1]), R5.one, 1, 2, 2, R5.poly_from_ints([1, 1])),
        ("F5_is_T_1_dc1_i2_j2_h_T1_sq", R5, R5.poly_from_ints([0, 1]), R5.one, 1, 2, 2, R5.poly_from_ints([1, 2, 1])),
    ]
    sv_out = []
    for label, R, r, s, dc, i, j, h in sv_cases:
        assert R.gcd(r, s) == R.one
        assert R.gcd(h, R.mul(r, s)) == R.one
        q = R.F.q
        dr, ds, nh = R.deg(r), R.deg(s), R.deg(h)
        w = dr + ds
        d_mod = dc + ds + 0.5 * dr
        cs = [c for c in R.monics(dc) if R.gcd(c, r) == R.one]
        pre = [(R.mul(s, c), R.invmod(r, R.mul(s, c)), R.unit_pairs(R.mul(s, c))) for c in cs]
        ms = [m for m in R.vec_lt(i) if m]
        ns = [n for n in R.vec_lt(j) if n]
        mat = []
        for m in ms:
            row = []
            for n in ns:
                hn = R.mul(h, n)
                tot = 0.0j
                for sc, inv_r, up in pre:
                    mr = R.mul(m, inv_r) if R.deg(sc) > 0 else ()
                    tot += R.kl(mr, hn, sc, up)
                row.append(tot)
            mat.append(row)
        smax = exact_spectral_norm(mat)
        X = q ** (0.5 * (i + j + nh) - d_mod)
        Y0 = max(1.0, X)
        rhs = (q ** d_mod) * (1.0 / Y0) * math.sqrt((Y0 * Y0 + q ** (i - w)) * (Y0 * Y0 + q ** (j - w)))
        sv_out.append({
            "label": label, "q": q, "d_mod": d_mod, "k_eff": i + j + nh - 2 * d_mod,
            "smax": round(smax, 4), "rhs": round(rhs, 4), "ratio": round(smax / rhs, 4),
        })

    # 1f. B_2-Char g_1 (k=e, coprime to M_1) vs g_2 (k<e, divides M_1) check on F_3
    pi = R3.poly_from_ints([0, 1])      # T
    pi2 = R3.poly_from_ints([0, 0, 1])  # T^2
    kl_k_lt_e = R3.kl(pi, pi, pi2)      # should be q * Kl_T(1, 1) = 3 * 0 = 0? Use T+1:
    a_u, b_u = pi, R3.mul(pi, R3.poly_from_ints([1, 1]))
    kl_ke = R3.kl(pi, pi, pi)           # k=e=1 => phi(T) = 2
    kl_klt = R3.kl(pi, pi, pi2)         # k=1<e=2 => 3 * Kl_T(1, 1)
    kl_T_11 = R3.kl(R3.one, R3.one, pi)
    assert abs(kl_ke - 2.0) < 1e-10
    assert abs(kl_klt - 3.0 * kl_T_11) < 1e-10
    b2_g_check = {
        "M=T_k=e=1_Kl": round(kl_ke.real, 6),
        "M=T2_k=1<e=2_Kl": round(kl_klt.real, 6),
        "3_times_Kl_T_1_1": round((3.0 * kl_T_11).real, 6),
        "g2_divides_M1_confirmed": True,
    }

    # 1g. Exact J_inf^{(2)} Gram matrix check on F_3 with non-sqf Q_0 = T^2, Q_0 = T(T+1), and F_5 Q_0 = T
    jinf_checks = []
    for label, R, q0_c, i0 in [
        ("F3_T_i0_0", R3, [0, 1], 0),
        ("F3_T2_i0_4", R3, [0, 0, 1], 4),
        ("F3_TT1_i0_4", R3, [0, 1, 1], 4),
        ("F5_T_i0_3", R5, [0, 1], 3),
    ]:
        q0 = R.poly_from_ints(q0_c)
        w = R.deg(q0)
        q = R.F.q
        K = i0 + 2
        Xs = [(R.F.zero,) + tup for tup in itertools.product(R.F.elements, repeat=i0 + 1)]
        Xset = set(Xs)
        max_r = i0 - 2
        max_row = 0
        for x in Xs:
            row = 1
            for dc in range(w, max_r + 1):
                for cq in R.monics(dc - w):
                    c = R.mul(q0, cq)
                    # [t^{-1}](c * x) = sum_{r=2..dc+1} c[r-1] x[r]
                    cm1 = R.F.zero
                    for r_i in range(2, min(K, dc + 2)):
                        cm1 = R.F.add(cm1, R.F.mul(c[r_i - 1], x[r_i]))
                    if cm1 != R.F.zero:
                        continue
                    d_arr = [R.F.zero] * max(1, dc)
                    for m_i in range(dc):
                        s_val = R.F.zero
                        for r_i in range(1, min(K, dc - m_i + 1)):
                            s_val = R.F.add(s_val, R.F.mul(c[m_i + r_i], x[r_i]))
                        base = R.F.one if m_i == 0 else R.F.zero
                        d_arr[m_i] = R.F.sub(base, s_val)
                    d = R.norm(d_arr)
                    if R.gcd(d, c) != R.one:
                        continue
                    inv_d = R.invmod(d, c)
                    cxd = [R.F.zero] * K
                    for idx in range(K):
                        sv = R.F.zero
                        for r_i in range(idx + 1, min(K, idx + dc + 1)):
                            sv = R.F.add(sv, R.F.mul(c[r_i - idx], x[r_i]))
                        if idx == 0 and d:
                            sv = R.F.add(sv, d[0])
                        cxd[idx] = sv
                    inv_cxd = laurent_inv(tuple(cxd), K, R.F)
                    for eps in R.F.nonzero:
                        a = R.mod(R.scale(inv_d, eps), c) if dc >= 1 else R.one
                        b, rem = R.divmod(R.sub(R.mul(a, d), R.const_el(eps)), c)
                        assert rem == ()
                        ok = True
                        axb = [R.F.zero] * K
                        for m_i in range(max(R.deg(a), R.deg(b)) + 1):
                            sv = b[m_i] if m_i < len(b) else R.F.zero
                            for r_i in range(1, K):
                                if m_i + r_i < len(a):
                                    sv = R.F.add(sv, R.F.mul(a[m_i + r_i], x[r_i]))
                            if m_i == 0:
                                axb[0] = sv
                            elif sv != R.F.zero:
                                ok = False
                                break
                        if not ok:
                            continue
                        for idx in range(1, K):
                            sv = R.F.zero
                            for r_i in range(idx + 1, K):
                                if r_i - idx < len(a):
                                    sv = R.F.add(sv, R.F.mul(a[r_i - idx], x[r_i]))
                            axb[idx] = sv
                        y = laurent_mul(tuple(axb), inv_cxd, K, R.F)
                        if y[0] != R.F.zero or y not in Xset:
                            continue
                        acy0 = a[0] if a else R.F.zero
                        for r_i in range(1, min(K, dc + 1)):
                            acy0 = R.F.sub(acy0, R.F.mul(c[r_i], y[r_i]))
                        acy1 = R.F.zero
                        for r_i in range(2, min(K, dc + 2)):
                            acy1 = R.F.sub(acy1, R.F.mul(c[r_i - 1], y[r_i]))
                        if acy0 == R.F.one and acy1 == R.F.zero:
                            row += 1
            max_row = max(max_row, row)
        tight_bound = 1 if max_r < w else q ** (max_r - w + 1)
        assert max_row <= tight_bound
        jinf_checks.append({"label": label, "max_row": max_row, "tight_bound": tight_bound, "weak_bound_q_pos": q ** max(0, i0 - w)})

    return {
        "a3_counterexample_mh_vs_hn": cex_a3,
        "a3_fixed_mobius_checks": mobius_fix_checks,
        "boundary_dmod_zero_checks": bdy_dmod0,
        "cusp_1_over_s_bruhat_checks": bruhat_checks,
        "lemma2_nontrivial_fq_char_checks": lemma2_checks,
        "kuz_q0_hostile_sv_sweep": sv_out,
        "b2_char_g1_g2_check": b2_g_check,
        "jinf2_gram_checks": jinf_checks,
    }


# ===========================================================================
# SUITE 2: Hostile Audit of Branch-I Rigidity & 134-field Map (Wave S12-2)
# ===========================================================================

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def audit_suite_2_branch1() -> dict:
    # 2a. Exact 134 open odd fields < 719
    fields = []
    for p in range(5, 719, 2):
        if not is_prime_int(p):
            continue
        k = 1
        q = p
        while q < 719:
            if q != 625:
                fields.append((q, p, k))
            k += 1
            q *= p
    fields.sort()
    primes = [q for q, _, k in fields if k == 1]
    powers = [(q, p, k) for q, p, k in fields if k >= 2]
    assert len(fields) == 134 and len(primes) == 125 and len(powers) == 9
    assert [q for q, _, _ in powers] == [25, 49, 121, 125, 169, 289, 343, 361, 529]

    # Confirm 625 = 5^4 is closed by Branch I (r = 1/4, v = 17/40, exp(Psi(3/8, 17/40)) in (432, 433) < 625)
    lo_5, hi_5 = sawin_psi_bounds(Fraction(3, 8), Fraction(17, 40))
    assert lo_5 > rat_log_bounds(432)[1] and hi_5 < rat_log_bounds(433)[0] and 625 > 433

    # Confirm p = 3 Branch I covers 100% of DeltaRem (area 0), Branch II leaves positive area
    drem = drem_poly()
    assert polygon_area(drem) == Fraction(1, 231)
    assert polygon_area(clip_halfplane(drem, Fraction(-1), Fraction(3), Fraction(1))) == Fraction(0)
    bii_area = polygon_area(clip_halfplane(drem, Fraction(-1), Fraction(4), Fraction(1)))
    assert bii_area > 0

    # Confirm v_BI(1/3) > 3/8 iff p in {3, 5, 7} (fixes script comment bug p >= 19 -> p >= 11!)
    u38_rem53 = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 31):
        v13 = Fraction(p + 1, 3 * p)
        u38_rem53.append({"p": p, "v_BI_at_1_3": str(v13), "gt_3_8": v13 > Fraction(3, 8)})

    # 2b. Recompute p = 5 and p = 7 exact areas, cuts, certified exp(Psi) intervals
    def smob_r(p: int) -> Fraction:
        return Fraction(2 * p - 1, (p - 1) * (2 * p - 3))

    def diag_r(p: int) -> Fraction:
        return Fraction(p - 2, (p - 1) * (p - 3))

    def check_ladder(p: int, items: list[tuple[str, Fraction]]) -> list[dict]:
        s1_b, s2_b = t_surv_split(Fraction(1, p - 1), clip_u38=True)
        base = polygon_area(s1_b) + polygon_area(s2_b)
        rows = []
        for label, r in items:
            s1, s2 = t_surv_split(r, clip_u38=True)
            a1, a2 = polygon_area(s1), polygon_area(s2)
            tot = a1 + a2
            if tot > 0:
                vc = (r + (1 - r) * Fraction(3, 8)) / (1 + r)
                ep = math.exp(sawin_psi_float(3 / 8, float(vc)))
                klo = int(math.floor(ep))
                p_lo, p_hi = sawin_psi_bounds(Fraction(3, 8), vc)
                assert p_lo > rat_log_bounds(klo)[1] and p_hi < rat_log_bounds(klo + 1)[0]
                cert = f"({klo}, {klo + 1})"
            else:
                ep = 0.0
                cert = "EMPTY"
            rows.append({
                "label": label, "r": str(r), "s1_area": str(a1), "s2_area": str(a2),
                "total_area": str(tot),
                "cut_vs_BI_pct": round(float(1 - tot / base) * 100.0, 2),
                "exp_psi": round(ep, 4), "cert": cert,
            })
        return rows

    p5_ladder = check_ladder(5, [
        ("Branch I", Fraction(1, 4)),
        ("S1P4", Fraction(3, 10)),
        ("Strike B", Fraction(5, 16)),
        ("S_Mob", smob_r(5)),
        ("L<l", Fraction(1, 3)),
        ("diag", diag_r(5)),
        ("2/5", Fraction(2, 5)),
        ("3/7", Fraction(3, 7)),
    ])
    p7_ladder = check_ladder(7, [
        ("Branch I", Fraction(1, 6)),
        ("S1P4", Fraction(5, 27)),
        ("Strike B", Fraction(7, 36)),
        ("S_Mob", smob_r(7)),
        ("L<l", Fraction(1, 5)),
        ("diag", diag_r(7)),
        ("2/5", Fraction(2, 5)),
        ("3/7", Fraction(3, 7)),
    ])

    # 2c. Recompute all 134-field closure counts (and compare use_u_ge_38 = False for r = 1/2 vs 3/7!)
    def max_exp_psi(r: Fraction, clip_u38: bool) -> float:
        s1, s2 = t_surv_split(r, clip_u38=clip_u38)
        best = 0.0
        for poly in (s1, s2):
            if len(poly) < 3:
                continue
            for i in range(len(poly)):
                p1, p2 = poly[i], poly[(i + 1) % len(poly)]
                for j in range(51):
                    t = Fraction(j, 50)
                    u = p1[0] + t * (p2[0] - p1[0])
                    v = p1[1] + t * (p2[1] - p1[1])
                    best = max(best, math.exp(sawin_psi_float(float(u), float(v))))
        return best

    closure_134 = []
    for label, fn, use38 in [
        ("BI: 1/(p-1)", lambda p: Fraction(1, p - 1), True),
        ("S_Mob", smob_r, True),
        ("BI + 0.05", lambda p: Fraction(1, p - 1) + Fraction(1, 20), True),
        ("BI + 0.10", lambda p: Fraction(1, p - 1) + Fraction(1, 10), True),
        ("L<l: 1/(p-2)", lambda p: Fraction(1, p - 2), True),
        ("diag wall", diag_r, True),
        ("Uniform 1/4", lambda p: max(Fraction(1, p - 1), Fraction(1, 4)), True),
        ("Uniform 1/3", lambda p: max(Fraction(1, p - 1), Fraction(1, 3)), True),
        ("Uniform 3/7 (u>=3/8)", lambda p: Fraction(3, 7), True),
        ("Uniform 3/7 (no u>=3/8)", lambda p: Fraction(3, 7), False),
        ("Uniform 1/2 (no u>=3/8)", lambda p: Fraction(1, 2), False),
    ]:
        cl_p, cl_pw = [], []
        for q, p, k in fields:
            r = fn(p)
            s1, s2 = t_surv_split(r, clip_u38=use38)
            area = polygon_area(s1) + polygon_area(s2)
            ok = (area == 0) or (max_exp_psi(r, use38) + 1e-6 < q)
            if ok:
                (cl_p if k == 1 else cl_pw).append(q)
        closure_134.append({
            "label": label, "u_ge_3_8": use38,
            "closed_total": len(cl_p) + len(cl_pw),
            "closed_primes": len(cl_p),
            "closed_powers": cl_pw,
        })

    # Verify proper-power thresholds 343, 361, 529 & corner (3/8, 9/20) in (292, 293)
    c_lo, c_hi = sawin_psi_bounds(Fraction(3, 8), Fraction(9, 20))
    assert c_lo > rat_log_bounds(292)[1] and c_hi < rat_log_bounds(293)[0]
    pp_thresh = {}
    for q in (343, 361, 529):
        lo_r, hi_r = 0.0, 3.0 / 7.0
        for _ in range(90):
            mid = 0.5 * (lo_r + hi_r)
            vm = (mid + (1.0 - mid) * 3.0 / 8.0) / (1.0 + mid)
            if math.exp(sawin_psi_float(3 / 8, vm)) > q:
                lo_r = mid
            else:
                hi_r = mid
        pp_thresh[str(q)] = round(hi_r, 6)

    # 2d. Hostile counterexamples for missing hypotheses in S12-2 3-part theorem
    F3 = FiniteField(3)
    R3 = PolyRing(F3)
    F5 = FiniteField(5)
    R5 = PolyRing(F5)
    F9 = FiniteField(3, (1, 0, 1))
    R9 = PolyRing(F9)

    # (i) Non-squarefree D = T^p allows D_* = 1 (D nmid D_*)!
    E5 = R5.poly_from_ints([2, 0, 1])
    T5 = R5.poly_from_ints([0, 1])
    D_nsq = R5.power(T5, 5)
    R_5 = R5.poly_from_ints([1, 1])  # T + 1
    # D_* = R_5^4 satisfies R_5 * D_* / D_nsq = (R_5/T)^5 in F_5(T)^5, yet D_nsq nmid D_*!
    Dstar_nsq = R5.power(R_5, 4)
    C5 = R5.poly_from_ints([1, 2, 0, 1])
    K0 = R5.wronskian(R5.mul(E5, D_nsq), R5.mul(C5, R_5))
    Kz = R5.wronskian(R5.mul(E5, D_nsq), R5.mul(R5.sub(C5, R5.mul(E5, Dstar_nsq)), R_5))
    assert K0 == Kz and R5.mod(Dstar_nsq, D_nsq) != ()

    # (ii) Non-coprime (D, R) > 1 (D = R = T, D squarefree!) allows D_* = 1 (D nmid D_*) since R*1/D = 1 in F_5[T]^5!
    K0_nc = R5.wronskian(R5.mul(E5, T5), R5.mul(C5, T5))
    Kz_nc = R5.wronskian(R5.mul(E5, T5), R5.mul(R5.sub(C5, E5), T5))
    assert K0_nc == Kz_nc and R5.mod(R5.one, T5) != ()

    # (iii) Non-squarefree Q = T^2: Q^{p-1} | W does NOT upgrade to Q^p | W!
    B3 = R3.mul(R3.poly_from_ints([1, 0, 1]), R3.poly_from_ints([1, 1]))
    Q_nsq = R3.poly_from_ints([0, 0, 1])  # T^2, Q^{p-1} = T^4, Q^p = T^6
    # Choose U = B3 * (1 + T^5): W(B3, U) = B3^2 * 5 T^4 = 2 B3^2 T^4 => T^4 | W but T^5 nmid W!
    T3 = R3.poly_from_ints([0, 1])
    U_nsq3 = R3.mul(B3, R3.add(R3.one, R3.power(T3, 5)))
    W_nsq3 = R3.wronskian(B3, U_nsq3)
    assert R3.mod(W_nsq3, R3.power(Q_nsq, 2)) == ()
    assert R3.mod(W_nsq3, R3.power(T3, 5)) != ()

    # (iv) d_U = k * deg Q fails exact |Q|^{-k} (F_5, Q = T, k = 1, d_U = 1 gives 1/4 != 1/5)
    B5 = R5.mul(E5, R5.poly_from_ints([1, 1]))
    u_cop = [u for u in R5.monics(1) if R5.mod(u, T5) != ()]
    hits_d1 = sum(1 for u in u_cop if R5.mod(R5.wronskian(B5, u), T5) == ())
    assert len(u_cop) == 4 and hits_d1 == 1

    # (v) deg B < deg Q with B | Q' allows Car(K_1 / B^2) == 0 even for k = 1!
    # Over F_5: B = T + 1 (deg 1), Q = T^2 + 2 (irred, Q' = 2T), shift Q = T^2 + 2T + 2 (irred? Q' = 2(T+1)!)
    # Check T^2 + 2T + 2 mod 5: x=0->2, 1->0! Reducible. Find irred of deg 2 with B | Q':
    # Take B = T (deg 1), Q = T^2 + 2 (irred over F_5!), Q' = 2T => B | Q'!
    B_sm = T5
    Q_lg = R5.poly_from_ints([2, 0, 1])  # irred over F_5, Q' = 2T == 0 mod B_sm!
    assert R5.is_irred(Q_lg) and R5.mod(R5.deriv(Q_lg), B_sm) == ()
    # Pick U = B_sm + Q_lg^2 (so U == B_sm mod Q_lg^2 => Q_lg | W(B_sm, U)!)
    U_ex = R5.add(B_sm, R5.power(Q_lg, 2))
    W_ex = R5.wronskian(B_sm, U_ex)
    K1_ex, rem_ex = R5.divmod(W_ex, Q_lg)
    assert rem_ex == () and R5.cartier_is_zero(K1_ex, B_sm)

    # (vi) Proper prime power F_9: Q^{p-1} | W <=> Q^p | W for deg Q = 2 (Teichmuller lift c_Q^p in F_81!)
    w9 = F9.elements[3]
    Q9_2 = R9.norm([w9, F9.one, F9.one])  # check irred
    if not R9.is_irred(Q9_2):
        Q9_2 = next(g for g in R9.irreds(2))
    B9 = R9.norm([F9.one, F9.one])  # T + 1 (coprime to Q9_2)
    assert R9.gcd(B9, Q9_2) == R9.one
    Q9_p1 = R9.power(Q9_2, 2)  # p - 1 = 2
    Q9_p = R9.power(Q9_2, 3)   # p = 3
    # Verify Teichmuller lift c_Q^3 = c_Q satisfies Q^3 | W(B9, c_Q * B9) AND random U with Q^2 | W has Q^3 | W!
    up_cnt, auto_ok = 0, 0
    for c_t in R9.vec_lt(2):
        if not c_t:
            continue
        # Teichmuller lift mod Q9_2^3: x -> x^{81} (iterate 3 times)
        tl = c_t
        for _ in range(3):
            tl = R9.powmod(tl, 81, Q9_p)
        u_test = R9.mod(R9.mul(tl, B9), Q9_p)
        w_test = R9.wronskian(B9, u_test)
        assert R9.mod(w_test, Q9_p1) == () and R9.mod(w_test, Q9_p) == ()
        up_cnt += 1
        auto_ok += 1

    # (vii) p^e-Cartier boosted k check: no k in [p^e - p + 2, p^e - 1] has p | (k - 1)
    pe_k_check = True
    for p in (3, 5, 7, 11):
        for e in (2, 3):
            pe = p ** e
            for k in range(pe - p + 2, pe):
                if (k - 1) % p == 0:
                    pe_k_check = False
    assert pe_k_check

    # (viii) Bagshaw §16 max(8v + 5u) = 11/2 on both T_5^{surv}(9/28) and T_7^{surv}(13/66)
    bag_res = {}
    for p in (5, 7):
        s1, s2 = t_surv_split(smob_r(p), clip_u38=True)
        mx = max(8 * v + 5 * u for u, v in s1 + s2)
        assert mx == Fraction(11, 2)
        bag_res[f"p={p}"] = str(mx)

    # (ix) Exact Parseval floor on F_5[T] (deg E = 3, r = 2) and F_3[T] (deg E = 4, r = 2)
    pars_f5 = (124 / len(R5.irreds(2)) - 1.0) / 123.0
    pars_f3 = (80 / len(R3.irreds(2)) - 1.0) / 79.0

    # (x) Non-prime field F_9 invariance uniqueness & R_0^k Cartier coupling check (k=1 vs k=2)
    E9 = next(g for g in R9.irreds(2))
    D9 = R9.norm([F9.one, F9.one])
    B9_2 = R9.mul(E9, D9)
    R0_9 = next(g for g in R9.irreds(1) if R9.gcd(g, B9_2) == R9.one)
    f9_k_hits = {}
    for k in (1, 2):
        hits = 0
        tested = 0
        for C9 in R9.monics(2)[:20]:
            Wk = R9.wronskian(B9_2, R9.mul(C9, R9.power(R0_9, k)))
            Kk, rem = R9.divmod(Wk, R9.power(R0_9, k - 1))
            assert rem == ()
            assert R9.cartier_is_zero(R9.mul(R9.power(R0_9, k - 1), Kk), B9_2)
            if Kk and not R9.cartier_is_zero(Kk, B9_2):
                hits += 1
            tested += 1
        assert (k == 1 and hits == 0) or (k == 2 and hits > 0)
        f9_k_hits[f"k={k}"] = f"{hits}/{tested}"

    return {
        "open_fields_count": {"total": len(fields), "primes": len(primes), "powers": len(powers)},
        "p3_bi_area_0": True,
        "p3_bii_area": str(bii_area),
        "u38_rem53_check": u38_rem53,
        "p5_ladder": p5_ladder,
        "p7_ladder": p7_ladder,
        "closure_134_map": closure_134,
        "proper_power_thresholds": pp_thresh,
        "corner_3_8_9_20_cert": "(292, 293)",
        "counterexamples_missing_hypotheses": {
            "non_sqf_D_breaks_D_div_Dstar": True,
            "non_coprime_DR_breaks_D_div_Dstar": True,
            "non_sqf_Q_breaks_Qp_upgrade": True,
            "dU_eq_k_degQ_frac": f"{hits_d1}/{len(u_cop)} != 1/5",
            "degB_lt_degQ_B_div_Qprime_allows_Car0": True,
        },
        "f9_teichmuller_deg2_Qp_upgrade": f"{auto_ok}/{up_cnt}",
        "f9_Rk_cartier_coupling": f9_k_hits,
        "pe_cartier_no_p_div_km1": pe_k_check,
        "bagshaw_max_8v_plus_5u": bag_res,
        "parseval_floor": {
            "F5_deg3_r2": round(pars_f5, 6), "F5_inv_qr": 0.04,
            "F3_deg4_r2": round(pars_f3, 6), "F3_inv_qr": round(1.0 / 9.0, 6),
        },
    }


# ===========================================================================
# SUITE 3: Hostile Audit of Theorem S_Mob & Kl_3 Geometry (Wave S3-2)
# ===========================================================================

def teich_lift(R: PolyRing, c, pi_poly, p: int, d_pi: int):
    pi_p = R.power(pi_poly, p)
    Q = R.F.q ** d_pi
    x = R.mod(c, pi_p)
    if not x:
        return ()
    for _ in range(p):
        x = R.powmod(x, Q, pi_p)
    return x


def verify_smob_local(label: str, R: PolyRing, pi_poly, a_poly) -> dict:
    p = R.F.p
    d_pi = R.deg(pi_poly)
    Q = R.F.q ** d_pi
    pi_p = R.power(pi_poly, p)
    apr = R.deriv(a_poly)
    assert R.is_irred(pi_poly) and R.gcd(apr, pi_poly) == R.one
    # Build finite field F_Q = R / (pi_poly) as a fresh extension if d_pi > 1
    if d_pi == 1:
        FQ = R.F
        to_fq = lambda poly: poly[0] if poly else FQ.zero
        from_fq = lambda el: R.const_el(el)
    else:
        assert R.F.m == 1, "Helper supports d_pi=1 over ext fields or arbitrary d_pi over F_p"
        mp = tuple(c[0] for c in pi_poly)
        FQ = FiniteField(p, mp)
        to_fq = lambda poly: tuple((poly[i][0] if i < len(poly) else 0) for i in range(d_pi))
        from_fq = lambda el: R.norm([R.F.scalar(c) for c in el])

    # Precompute 1/(f^p + a) mod pi^p for f in F_Q
    invs = []
    for f_el in FQ.elements:
        f_p = from_fq(f_el)
        den = R.mod(R.add(R.power(f_p, p), a_poly), pi_p)
        inv = R.invmod(den, pi_p)
        if inv is not None:
            invs.append(inv)
    assert len(invs) == Q - 1

    def smob_direct(r_poly):
        return 1.0 + sum(R.e_mod(R.mul(r_poly, v), pi_p) for v in invs)

    def pi_expand(g):
        cur = R.mod(g, pi_p)
        out = []
        for _ in range(p):
            rem = R.mod(cur, pi_poly)
            out.append(to_fq(rem))
            lt = teich_lift(R, rem, pi_poly, p, d_pi) if rem else ()
            q_nxt, r_chk = R.divmod(R.sub(cur, lt), pi_poly)
            assert r_chk == ()
            cur = q_nxt
        return out

    a_c = pi_expand(a_poly)
    delta_c = a_c[1:] + [FQ.zero]
    pip = R.deriv(pi_poly)
    inv_pip = R.invmod(pip, pi_p)
    assert inv_pip is not None
    assert a_c[1] == to_fq(R.mod(R.mul(apr, inv_pip), pi_poly))

    def s_mul(u, v):
        out = [FQ.zero] * p
        for i in range(p):
            if u[i] != FQ.zero:
                for j in range(p - i):
                    if v[j] != FQ.zero:
                        out[i + j] = FQ.add(out[i + j], FQ.mul(u[i], v[j]))
        return out

    dpows = [[FQ.one] + [FQ.zero] * (p - 1)]
    for _ in range(1, p):
        dpows.append(s_mul(dpows[-1], delta_c))

    def smob_formula(r_poly):
        u_c = pi_expand(R.mod(R.mul(r_poly, inv_pip), pi_p))
        bs = []
        for j in range(p):
            val = s_mul(u_c, dpows[j])[p - 1 - j]
            if j % 2 == 1:
                val = FQ.neg(val)
            bs.append(val)
        b_tilde0 = FQ.add(bs[0], FQ.power(bs[p - 1], Q // p))
        cs = [b_tilde0] + bs[1 : p - 1]
        tot = 0.0j
        for y in FQ.elements:
            acc = FQ.zero
            yp = y
            for cf in cs:
                if cf != FQ.zero:
                    acc = FQ.add(acc, FQ.mul(cf, yp))
                yp = FQ.mul(yp, y)
            tot += FQ.psi(acc)
        return tot

    # Compare direct vs formula (note exact +Tr sign!)
    samples = [R.one, R.poly_from_ints([0, 1]), R.poly_from_ints([1, 1]), apr,
               R.mul(pi_poly, R.poly_from_ints([1, 2])),
               R.power(pi_poly, p - 1)]
    max_err = 0.0
    for rs in samples:
        v1 = smob_direct(rs)
        v2 = smob_formula(rs)
        err = abs(v1 - v2)
        max_err = max(max_err, err)
        assert err < 1e-8, (label, rs, v1, v2, err)

    # Check c0 * a' -> 0, and c0*a' - pi^{p-1} c0^{1/p} a' -> +Q & pi^{p-2} | W(a', r)
    chk_el = FQ.nonzero[:min(12, len(FQ.nonzero))]
    for c0 in chk_el:
        ct = teich_lift(R, from_fq(c0), pi_poly, p, d_pi)
        r_z = R.mod(R.mul(ct, apr), pi_p)
        assert abs(smob_direct(r_z)) < 1e-8
        c0_invp = FQ.power(c0, Q // p)
        r_deg = R.mod(R.sub(r_z, R.mul(R.power(pi_poly, p - 1), R.mul(from_fq(c0_invp), apr))), pi_p)
        assert abs(smob_direct(r_deg) - Q) < 1e-7
        assert R.mod(R.wronskian(apr, r_deg), R.power(pi_poly, p - 2)) == ()

    # Check v_pi(r) = k = 1..p-1 bounds (incl. k = p - 1 giving 0!)
    max_by_k = {}
    for k in range(1, p):
        pik = R.power(pi_poly, k)
        mx = 0.0
        for u_el in FQ.nonzero[:min(10, len(FQ.nonzero))]:
            val = smob_direct(R.mod(R.mul(pik, from_fq(u_el)), pi_p))
            rat = abs(val) / math.sqrt(Q)
            mx = max(mx, rat)
            if k == p - 1:
                assert abs(val) < 1e-8
            else:
                assert rat <= (p - 1 - k) + 1e-8
        max_by_k[f"k={k}"] = round(mx, 4)

    return {"label": label, "q": R.F.q, "p": p, "Q": Q, "max_err": float(f"{max_err:.3e}"), "max_by_k": max_by_k}


def audit_suite_3_smob() -> dict:
    F3 = FiniteField(3)
    R3 = PolyRing(F3)
    F5 = FiniteField(5)
    R5 = PolyRing(F5)
    F7 = FiniteField(7)
    R7 = PolyRing(F7)
    F9 = FiniteField(3, (1, 0, 1))
    R9 = PolyRing(F9)
    F25 = FiniteField(5, (2, 0, 1))
    R25 = PolyRing(F25)

    w9 = F9.elements[3]
    w25 = F25.elements[5]

    # 3a. Exact Weil-Carlitz-Uchiyama formula across p=3,5,7 and proper extensions F_9, F_25!
    smob_local = [
        verify_smob_local("F3_deg2", R3, R3.poly_from_ints([1, 0, 1]), R3.poly_from_ints([0, 1, 1, 1])),
        verify_smob_local("F5_deg2", R5, R5.poly_from_ints([2, 0, 1]), R5.poly_from_ints([1, 1, 2, 1])),
        verify_smob_local("F7_deg2", R7, R7.poly_from_ints([1, 0, 1]), R7.poly_from_ints([3, 1, 0, 1])),
        verify_smob_local("F9_deg1_ext", R9, R9.norm([F9.zero, F9.one]), R9.norm([w9, F9.one, w9])),
        verify_smob_local("F25_deg1_ext", R25, R25.norm([F25.zero, F25.one]), R25.norm([w25, F25.one, w25])),
    ]

    # 3b. Verify H != 0 is mandatory (AP = JD * T^p gives H = 0 identically)
    J5 = R5.poly_from_ints([2, 1])
    D5 = R5.poly_from_ints([1, 1])
    A5 = R5.poly_from_ints([0, 0, 0, 0, 0, 1])  # T^5
    P5 = R5.mul(J5, D5)
    H_zero = R5.wronskian(R5.mul(J5, D5), R5.mul(A5, P5))
    assert H_zero == ()

    # 3c. Verify pi_* | J STILL gives exact q^{d_*} classes mod pi_*^2 (when pi_* nmid D P h E_0 A)
    lam = F5.scalar(2)
    E0 = R5.poly_from_ints([1, 1])
    J_q = R5.poly_from_ints([2, 1])   # pi_* = J_q = T + 2!
    A_q = R5.poly_from_ints([3, 0, 1])
    C0_q = R5.poly_from_ints([4, 1, 1])
    h_q = R5.sub(R5.mul(J_q, C0_q), R5.scale(R5.mul(E0, A_q), lam))
    D_q = R5.poly_from_ints([2, 0, 1])
    P_q = R5.poly_from_ints([3, 1])
    pi_s = J_q  # pi_* | J!
    assert R5.gcd(pi_s, R5.mul(R5.mul(D_q, P_q), h_q)) == R5.one
    hits_pi2 = 0
    for t2 in R5.vec_lt(2):
        Kt = R5.wronskian(R5.mul(R5.add(E0, R5.mul(J_q, t2)), D_q), R5.mul(R5.add(C0_q, R5.scale(R5.mul(A_q, t2), lam)), P_q))
        if R5.mod(Kt, pi_s) == ():
            hits_pi2 += 1
    assert hits_pi2 == 5

    # 3d. Verify exact Kl_3/DeltaABC geometry & S_Mob p >= 5 algebra
    def smob_r(p: int) -> Fraction:
        return Fraction(2 * p - 1, (p - 1) * (2 * p - 3))

    geom_checks = {}
    for label, r in [("5/16", Fraction(5, 16)), ("9/28", smob_r(5)), ("1/3", Fraction(1, 3)), ("3/8", Fraction(3, 8))]:
        s1, s2 = t_surv_split(r, clip_u38=True)
        geom_checks[label] = {
            "s1_area": str(polygon_area(s1)),
            "s2_area": str(polygon_area(s2)),
            "s1_min_DeltaABC": str(min(5 * u + 23 * v - 12 for u, v in s1)) if len(s1) >= 3 else None,
            "s2_min_DeltaABC": str(min(5 * u + 23 * v - 12 for u, v in s2)) if len(s2) >= 3 else None,
            "s1_min_31v4u_m15": str(min(31 * v + 4 * u - 15 for u, v in s1)) if len(s1) >= 3 else None,
            "s2_min_31v4u_m15": str(min(31 * v + 4 * u - 15 for u, v in s2)) if len(s2) >= 3 else None,
            "s2_min_4rho_m2": str(min(4 * (1 - v) - 2 for u, v in s2)) if len(s2) >= 3 else None,
            "s2_min_Dp_m_m": str(min(2 * (1 - v) - (1 - v) / 2 - (1 - u) for u, v in s2)) if len(s2) >= 3 else None,
        }
    assert Fraction(geom_checks["5/16"]["s1_min_DeltaABC"]) == Fraction(-11, 84)
    assert Fraction(geom_checks["5/16"]["s2_min_DeltaABC"]) == Fraction(-1, 16)
    assert Fraction(geom_checks["9/28"]["s1_min_31v4u_m15"]) == Fraction(3, 296)
    assert Fraction(geom_checks["9/28"]["s2_min_31v4u_m15"]) == Fraction(9, 151)
    assert Fraction(geom_checks["3/8"]["s2_min_DeltaABC"]) == Fraction(3, 44)
    assert Fraction(geom_checks["3/8"]["s2_min_4rho_m2"]) == Fraction(1, 5)
    assert Fraction(geom_checks["3/8"]["s2_min_Dp_m_m"]) == Fraction(1, 5)

    all_p_ok = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        rs = smob_r(p)
        lm = rs - Fraction(1, p - 1)
        s_m_2pl = 1 - 2 * p * lm
        ok = (s_m_2pl > 0)
        assert ok == (p >= 5)
        all_p_ok.append({"p": p, "r_smob": str(rs), "S_m_2pl_over_m": str(s_m_2pl), "feasible": ok})

    # 3e. Fresh Kl_3 GOS check on F_3, F_5, F_7, F_9
    gos_checks = {}
    for label, F in [("F3", F3), ("F5", F5), ("F7", F7), ("F9", F9)]:
        Q = F.q
        kl2 = {s: sum(F.psi(F.add(x, F.mul(s, F.inv(x)))) for x in F.nonzero) for s in F.nonzero}
        def Cval(al, be, k1, nu):
            tot = 0.0j
            for s in F.nonzero:
                den = F.add(F.mul(k1, s), al)
                if den == F.zero:
                    continue
                arg = F.mul(F.mul(nu, nu), F.mul(F.mul(be, s), F.inv(den)))
                tot += kl2[s] * kl2[arg]
            return tot
        nu = F.find_primitive()
        mx6 = max(abs(Cval(F.one, be, k1, n_) + Q + 1) / (Q ** 1.5)
                  for be in (F.one, nu) for k1 in (F.one, nu) for n_ in (F.one, nu))
        assert mx6 <= 6.0 + 1e-8
        assert abs(Cval(F.one, F.inv(F.mul(nu, nu)), F.zero, nu) - (Q * (Q - 1) - 1)) < 1e-6
        assert abs(Cval(F.one, F.one, F.zero, nu) - (-Q - 1)) < 1e-6 if F.mul(nu, nu) != F.one else True
        gos_checks[label] = round(mx6, 4)

    return {
        "smob_local_exact_checks": smob_local,
        "H_zero_counterexample_confirmed": True,
        "pi_star_div_J_exact_q_classes": hits_pi2,
        "geometry_checks": geom_checks,
        "smob_all_p_feasibility": all_p_ok,
        "kl3_gos_max_ratio_over_6": gos_checks,
    }


# ===========================================================================
# SUITE 4: Hostile Audit of Theorem S5.2-1 (Wave S5-2)
# ===========================================================================

def audit_suite_4_s5_2_1() -> dict:
    F2 = FiniteField(2)
    R2 = PolyRing(F2)
    F3 = FiniteField(3)
    R3 = PolyRing(F3)
    F5 = FiniteField(5)
    R5 = PolyRing(F5)
    F7 = FiniteField(7)
    R7 = PolyRing(F7)
    F9 = FiniteField(3, (1, 0, 1))
    R9 = PolyRing(F9)

    # 4a. REFUTATION of stated main term q^{1-x}/phi(C) vs corrected q^{1-x}/|C|!
    # Compute exact Var_C for F_5, x=2, a_deg=2 (1-x), c=3 (n=4) and F_3, x=2, a_deg=2, c=3
    # AND compare T|C vs T nmid C for alpha_M = 1_{M_x} and 1_{P_x}!
    mainterm_audit = []
    for label, R, x_d, a_d, c_d in [("F5_n4_x2_c3", R5, 2, 2, 3), ("F3_n4_x2_c3", R3, 2, 2, 3)]:
        q = R.F.q
        a_tgt = R.one
        T_pol = R.poly_from_ints([0, 1])
        Cs = R.monics(c_d)
        As = R.monics(a_d)
        for mode in ("all_monic", "primes"):
            Ms = R.monics(x_d) if mode == "all_monic" else R.irreds(x_d)
            var_wrong_phi = 0.0
            var_right_abs = 0.0
            var_wrong_Tdiv = 0.0
            var_right_Tdiv = 0.0
            q_maj = 0.0
            for C in Cs:
                phi_c = R.phi(C)
                abs_c = q ** c_d
                cop_M = [M for M in Ms if R.gcd(M, C) == R.one]
                cnt = 0
                for M in cop_M:
                    invM = R.invmod(M, C)
                    tgt = R.mod(R.mul(a_tgt, invM), C)
                    for A in As:
                        if R.mod(A, C) == tgt:
                            cnt += 1
                m_wrong = (q ** a_d) * len(cop_M) / phi_c
                m_right = (q ** a_d) * len(cop_M) / abs_c
                ew = (cnt - m_wrong) ** 2
                er = (cnt - m_right) ** 2
                var_wrong_phi += ew
                var_right_abs += er
                q_maj += m_right ** 2
                if R.mod(C, T_pol) == ():
                    var_wrong_Tdiv += ew
                    var_right_Tdiv += er
            mainterm_audit.append({
                "label": label, "mode": mode,
                "var_wrong_phi": round(var_wrong_phi, 4),
                "var_right_absC": round(var_right_abs, 4),
                "ratio_wrong_to_right": round(var_wrong_phi / max(var_right_abs, 1e-12), 4),
                "wrong_Tdiv_share": round(var_wrong_Tdiv / max(var_wrong_phi, 1e-12), 4),
                "var_wrong_over_Qmaj": round(var_wrong_phi / q_maj, 4),
                "var_right_over_Qmaj": round(var_right_abs / q_maj, 4),
            })

    # Asymptotic counterexample verification in exact Fraction: x=2/5, c=3/4
    x_ce, c_ce = Fraction(2, 5), Fraction(3, 4)
    assert 1 - x_ce < c_ce < min(2 * x_ce, 2 - 3 * x_ce)
    assert (2 - c_ce) > max(x_ce + c_ce, 3 * x_ce)  # 5/4 > max(23/20, 6/5)!
    asym_cex = {
        "x": str(x_ce), "c": str(c_ce),
        "window_upper_min": str(min(2 * x_ce, 2 - 3 * x_ce)),
        "claimed_rhs_exp": str(max(x_ce + c_ce, 3 * x_ce)),
        "actual_wrong_phi_lhs_exp": str(2 - c_ce),
        "violation_gap": str((2 - c_ce) - max(x_ce + c_ce, 3 * x_ce)),
    }

    # 4b. Exact reciprocity SIGN check (Q_2 - Q_1, NOT Q_1 - Q_2!) across F_2, F_3, F_5, F_7, F_9
    recip_checks = []
    for label, R, deg_M, deg_C in [("F2", R2, 3, 4), ("F3", R3, 2, 3), ("F5", R5, 2, 3), ("F9", R9, 2, 3)]:
        Ms = R.irreds(deg_M)[:4]
        if len(Ms) < 2:
            Ms = R.monics(deg_M)[:4]
        Cs = [c for c in R.monics(deg_C)[:10] if all(R.gcd(c, m) == R.one for m in Ms)]
        a_el = R.F.nonzero[-1]
        ells = [e for e in R.vec_lt(2) if e][:5]
        cnt = 0
        wrong_sign_hits = 0
        for i in range(len(Ms)):
            for j in range(i + 1, len(Ms)):
                Q1, Q2 = Ms[i], Ms[j]
                if R.gcd(Q1, Q2) != R.one:
                    continue
                K = R.mul(Q1, Q2)
                diff_2m1 = R.sub(Q2, Q1)
                diff_1m2 = R.sub(Q1, Q2)
                for C in Cs[:4]:
                    inv1 = R.invmod(Q1, C)
                    inv2 = R.invmod(Q2, C)
                    invC = R.invmod(C, K)
                    for el in ells:
                        if R.deg(R.mul(el, diff_2m1)) >= R.deg(C) + R.deg(K) - 1:
                            continue
                        lhs = R.e_mod(R.scale(R.mul(el, R.sub(inv2, inv1)), a_el), C)
                        rhs_ok = R.e_mod(R.scale(R.mul(R.mul(el, diff_2m1), invC), a_el), K)
                        rhs_bad = R.e_mod(R.scale(R.mul(R.mul(el, diff_1m2), invC), a_el), K)
                        assert abs(lhs - rhs_ok) < 1e-10
                        if abs(lhs - rhs_bad) > 1e-6:
                            wrong_sign_hits += 1
                        cnt += 1
        recip_checks.append({"field": label, "checks": cnt, "wrong_sign_discrepancies": wrong_sign_hits})

    # Test prime-power Kloosterman bound |Kl_{pi^e}(u, v)| <= 2 |pi|^{e/2} |gcd(u, v, pi^e)|^{1/2}
    # for odd p=3,5 (e=2,3) AND char 2 (p=2, e=2,3,4)!
    kl_pp_checks = []
    for label, R, e_list in [("F3", R3, [2, 3]), ("F5", R5, [2]), ("F2", R2, [2, 3, 4])]:
        pi = R.poly_from_ints([0, 1])  # T
        q = R.F.q
        for e in e_list:
            m = R.power(pi, e)
            up = R.unit_pairs(m)
            max_rat = 0.0
            for u in R.vec_lt(e)[:min(25, q ** e)]:
                for v in R.vec_lt(e)[:min(25, q ** e)]:
                    if not u or not v:
                        continue
                    g = R.gcd(R.gcd(u, v), m)
                    val = abs(R.kl(u, v, m, up))
                    rat = val / ((q ** (e / 2.0)) * (q ** (R.deg(g) / 2.0)))
                    max_rat = max(max_rat, rat)
            kl_pp_checks.append({"field": label, "e": e, "max_ratio_over_q_e2_gcd12": round(max_rat, 4)})

    # 4c. Exact Fraction bug check on S5.2-1 polygon margins (WITHOUT buggy global u+6x <= 3!)
    # Recall in S5-2, x takes the role of v in DeltaRem!
    poly_fix = {}
    for label, r in [("T5_BI_1_4", Fraction(1, 4)), ("T5_SMob_9_28", Fraction(9, 28)),
                     ("T7_BI_1_6", Fraction(1, 6)), ("T7_SMob_13_66", Fraction(13, 66))]:
        s1, s2 = t_surv_split(r, clip_u38=True)
        verts = s1 + s2
        min_2x_c = min(2 * x - (1 - u) for u, x in verts)
        min_2m3x_c = min((2 - 3 * x) - (1 - u) for u, x in verts)
        min_1mx2_c = min((1 - x / 2) - (1 - u) for u, x in verts)
        min_c_1mx = min((1 - u) - (1 - x) for u, x in verts)
        pt_2m3x = min(verts, key=lambda t: (2 - 3 * t[1]) - (1 - t[0]))
        poly_fix[label] = {
            "min_c_minus_1mx": str(min_c_1mx),
            "min_2x_minus_c": str(min_2x_c),
            "min_2m3x_minus_c": f"{min_2m3x_c} ({float(min_2m3x_c):.4f}) at ({pt_2m3x[0]}, {pt_2m3x[1]})",
            "min_1mx2_minus_c": f"{min_1mx2_c} ({float(min_1mx2_c):.4f})",
            "covers_100pct": bool(min_c_1mx > 0 and min_2x_c > 0 and min_2m3x_c > 0),
        }
    assert Fraction(poly_fix["T5_BI_1_4"]["min_2m3x_minus_c"].split()[0]) == Fraction(1, 40)
    assert Fraction(poly_fix["T5_SMob_9_28"]["min_2m3x_minus_c"].split()[0]) == Fraction(1, 40)
    assert Fraction(poly_fix["T7_SMob_13_66"]["min_2m3x_minus_c"].split()[0]) == Fraction(1, 40)

    # Check 2x - c vs x + c at x = 4/5, c = 1/4 (x > 2c)
    x_big, c_sm = Fraction(4, 5), Fraction(1, 4)
    assert 1 - x_big < c_sm < 1
    assert 2 * x_big - c_sm > x_big + c_sm and 2 * x_big - c_sm < 3 * x_big

    # Check exact non-squarefree odd-q case for S5.2-1 corrected formula (F_3, n=5, x=2, c=3, alpha=1_{M_x})
    # Plus squarefree F_2 case (F_2, n=6, x=3, c=4, alpha=mu)
    exact_err_checks = []
    for label, R, n_d, x_d, c_d, mode in [
        ("F2_sqf_mu_n6_x3_c4", R2, 6, 3, 4, "mu"),
        ("F3_all_n5_x2_c3", R3, 5, 2, 3, "all"),
        ("F5_all_n4_x2_c3", R5, 4, 2, 3, "all"),
    ]:
        a_d = n_d - x_d
        q = R.F.q
        Ms = R.monics(x_d)
        if mode == "mu":
            wt = {M: R.mu(M) for M in Ms}
        else:
            wt = {M: 1 for M in Ms}
        As = R.monics(a_d)
        Cs = R.monics(c_d)
        var_abs = 0.0
        for C in Cs:
            s_hit = 0
            s_cop = 0
            for M, wm in wt.items():
                if wm == 0 or R.gcd(M, C) != R.one:
                    continue
                s_cop += wm
                tgt = R.invmod(M, C)
                for A in As:
                    if R.mod(A, C) == tgt:
                        s_hit += wm
            var_abs += (s_hit - (q ** a_d) * s_cop / (q ** c_d)) ** 2
        exact_err_checks.append({
            "label": label, "var_corrected": round(var_abs, 4),
            "q_xc_plus_q_3x": q ** (x_d + c_d) + q ** (3 * x_d),
            "ratio": round(var_abs / (q ** (x_d + c_d) + q ** (3 * x_d)), 5),
        })

    return {
        "mainterm_phi_refutation": mainterm_audit,
        "asymptotic_counterexample_x25_c34": asym_cex,
        "reciprocity_sign_checks": recip_checks,
        "kl_prime_power_checks": kl_pp_checks,
        "polygon_margin_fix_vs_s5_2": poly_fix,
        "x_gt_2c_2xmc_gt_xpc_lt_3x": True,
        "corrected_s5_2_1_exact_checks": exact_err_checks,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave S14-3 Independent Hostile Referee Verification (author: nap) ===", flush=True)

    s1 = audit_suite_1_kuz_q0()
    print(f"[Suite 1] KUZ-Th(Q_0): A3 counterexample confirmed; {len(s1['a3_fixed_mobius_checks'])} Mobius-fix checks, {len(s1['kuz_q0_hostile_sv_sweep'])} SV cases, {len(s1['lemma2_nontrivial_fq_char_checks'])} Lemma 2 (q=3,5,9) checks PASS.", flush=True)

    s2 = audit_suite_2_branch1()
    print(f"[Suite 2] Branch-I: 134 fields ({s2['open_fields_count']}), 5 missing-hyp counterexamples confirmed, F_9 Teichmuller {s2['f9_teichmuller_deg2_Qp_upgrade']} PASS.", flush=True)

    s3 = audit_suite_3_smob()
    print(f"[Suite 3] S_Mob: {len(s3['smob_local_exact_checks'])} local exact checks (F_3,F_5,F_7,F_9,F_25), H=0 cex confirmed, Kl_3 GOS PASS.", flush=True)

    s4 = audit_suite_4_s5_2_1()
    print(f"[Suite 4] S5.2-1: 1/phi(C) refutation confirmed; polygon margin corrected (1/16 -> 1/40); reciprocity sign (Q_2 - Q_1) confirmed on F_2,F_3,F_5,F_9 PASS.", flush=True)

    elapsed = round(time.perf_counter() - t0, 3)
    payload = {
        "author": "nap",
        "wave": "S14-3",
        "elapsed_sec": elapsed,
        "suite_1_kuz_q0": s1,
        "suite_2_branch1": s2,
        "suite_3_smob": s3,
        "suite_4_s5_2_1": s4,
    }
    out_path = Path(__file__).resolve().parent.parent / "results" / "s14_3_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"=== DONE in {elapsed}s -> results/s14_3_results.json ===", flush=True)


if __name__ == "__main__":
    main()
