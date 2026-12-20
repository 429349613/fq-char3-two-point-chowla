#!/usr/bin/env python3
"""Wave S14-1: Deep attack on the single-abelian-group F_{q^n}^* twin master formula.

Author: nap
Pure Python 3 stdlib, deterministic, Zero-PII, UTF-8 no-BOM + LF.
Run: py -3 -B -I scripts/exp_s14_1_fqn_master.py
"""

from __future__ import annotations

import cmath
import json
import math
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

Poly = Tuple[int, ...]  # trimmed tuple of ints in 0..p-1 (low deg first); () = zero


# ---------------------------------------------------------------------------
# Basic arithmetic over F_p[T] and general finite fields F_q (q = p^r)
# ---------------------------------------------------------------------------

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


def prime_power_info(q: int) -> Tuple[int, int]:
    for p in range(2, q + 1):
        if is_prime(p) and q % p == 0:
            r = 0
            tmp = q
            while tmp % p == 0:
                tmp //= p
                r += 1
            if tmp == 1:
                return p, r
    raise ValueError(f"{q} is not a prime power")


def poly_trim(a: Sequence[int], p: int) -> Poly:
    b = [x % p for x in a]
    while b and b[-1] == 0:
        b.pop()
    return tuple(b)


def poly_deg(a: Poly) -> int:
    return len(a) - 1


def poly_add(a: Poly, b: Poly, p: int) -> Poly:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(out, p)


def poly_sub(a: Poly, b: Poly, p: int) -> Poly:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(out, p)


def poly_scale(a: Poly, c: int, p: int) -> Poly:
    c %= p
    if c == 0 or not a:
        return ()
    return tuple((x * c) % p for x in a)


def poly_mul(a: Poly, b: Poly, p: int) -> Poly:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] = (out[i + j] + x * y) % p
    return poly_trim(out, p)


def poly_divmod(a: Poly, b: Poly, p: int) -> Tuple[Poly, Poly]:
    if not b:
        raise ZeroDivisionError
    rem = list(a)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    if len(rem) - 1 < db:
        return (), a
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        coef = (rem[i] * inv_lc) % p
        if coef:
            q[i - db] = coef
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)


def poly_mod(a: Poly, b: Poly, p: int) -> Poly:
    return poly_divmod(a, b, p)[1]


def poly_gcd(a: Poly, b: Poly, p: int) -> Poly:
    while b:
        a, b = b, poly_mod(a, b, p)
    if not a:
        return ()
    return poly_scale(a, pow(a[-1], p - 2, p), p)


def poly_pow_mod(base: Poly, exp: int, mod: Poly, p: int) -> Poly:
    res: Poly = (1,)
    b = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        e >>= 1
    return res


def poly_deriv(a: Poly, p: int) -> Poly:
    if len(a) <= 1:
        return ()
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def is_irred_fp(f: Poly, p: int) -> bool:
    d = poly_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    x: Poly = (0, 1)
    h = x
    for k in range(1, d // 2 + 1):
        h = poly_pow_mod(h, p, f, p)
        if poly_deg(poly_gcd(poly_sub(h, x, p), f, p)) > 0:
            return False
    return True


def iter_irreds_fp(deg: int, p: int) -> List[Poly]:
    if deg == 1:
        return [poly_trim((c, 1), p) for c in range(p)]
    out: List[Poly] = []
    tot = p ** deg
    for idx in range(tot):
        v = idx
        coeffs = [0] * (deg + 1)
        coeffs[deg] = 1
        for k in range(deg):
            coeffs[k] = v % p
            v //= p
        f = tuple(coeffs)
        if f[0] == 0:
            continue
        if is_irred_fp(f, p):
            out.append(f)
    return out


def mobius_fp(f: Poly, p: int) -> int:
    """Exact Mobius function on monic polynomials over F_p."""
    d = poly_deg(f)
    if d <= 0:
        return 1 if f == (1,) else 0
    if poly_deg(poly_gcd(f, poly_deriv(f, p), p)) > 0:
        return 0
    # Count distinct irreducible factors by distinct-degree factorization
    omega = 0
    rem = f
    h: Poly = (0, 1)
    k = 1
    while 2 * k <= poly_deg(rem):
        h = poly_pow_mod(h, p, rem, p)
        g = poly_gcd(poly_sub(h, (0, 1), p), rem, p)
        dg = poly_deg(g)
        if dg > 0:
            omega += dg // k
            rem, _ = poly_divmod(rem, g, p)
            h = poly_mod(h, rem, p)
        k += 1
    if poly_deg(rem) > 0:
        omega += 1
    return -1 if (omega & 1) else 1


def psi_p(a: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (a % p) / p)


def singular_series_trunc(q: int, max_deg: int = 4) -> float:
    """S_q(1) = prod_{pi in P} (1 - 1/(|pi|-1)^2), truncated at deg <= max_deg.
    Uses exact necklace formula for |P_d(q)| so it works for any prime power q.
    """
    def mu_int(m: int) -> int:
        res = 1
        tmp = m
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                tmp //= d
                if tmp % d == 0:
                    return 0
                res = -res
            d += 1
        if tmp > 1:
            res = -res
        return res

    prod = 1.0
    for d in range(1, max_deg + 1):
        cnt = 0
        for e in range(1, d + 1):
            if d % e == 0:
                cnt += mu_int(d // e) * (q ** e)
        cnt //= d
        norm = q ** d
        prod *= (1.0 - 1.0 / ((norm - 1) ** 2)) ** cnt
    return prod


def prime_factors_int(m: int) -> List[int]:
    out = []
    tmp = m
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            out.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        out.append(tmp)
    return out


# ---------------------------------------------------------------------------
# General Galois tower F_q subset F_{q^n} (supports prime q AND proper q = p^r!)
# ---------------------------------------------------------------------------

class TowerField:
    """Represents F_q subset F_{q^n} where q = p^r, inside F_{p^{r*n}}."""

    def __init__(self, q: int, n: int) -> None:
        self.q = q
        self.p, self.r = prime_power_info(q)
        self.n = n
        self.qn = q ** n
        self.ord = self.qn - 1
        self.deg_total = self.r * n
        self.mod = iter_irreds_fp(self.deg_total, self.p)[0]

        # Enumerate F_{p^{r*n}} elements as trimmed Poly over F_p
        self.elems: List[Poly] = []
        for idx in range(self.qn):
            v = idx
            coeffs = []
            for _ in range(self.deg_total):
                coeffs.append(v % self.p)
                v //= self.p
            self.elems.append(poly_trim(coeffs, self.p))
        self.idx: Dict[Poly, int] = {e: i for i, e in enumerate(self.elems)}
        self.zero = self.idx[()]
        self.one = self.idx[(1,)]
        self.neg1 = self.idx[(self.p - 1,)]

        # Frobenius phi_p: x -> x^p, and relative Frobenius phi_q: x -> x^q
        self.frob_p = [self.idx[poly_pow_mod(e, self.p, self.mod, self.p)] for e in self.elems]
        frob_q = list(range(self.qn))
        for _ in range(self.r):
            frob_q = [self.frob_p[i] for i in frob_q]
        self.frob_q = frob_q

        # Find primitive element of F_{q^n}^*
        pfacs = prime_factors_int(self.ord)
        gen = None
        for e in self.elems:
            if not e or e == (1,):
                continue
            if all(poly_pow_mod(e, self.ord // pf, self.mod, self.p) != (1,) for pf in pfacs):
                gen = e
                break
        assert gen is not None
        self.gen = self.idx[gen]

        self.dlog = [-1] * self.qn
        self.exp = [0] * self.ord
        cur: Poly = (1,)
        for k in range(self.ord):
            ci = self.idx[cur]
            self.exp[k] = ci
            self.dlog[ci] = k
            cur = poly_mod(poly_mul(cur, gen, self.p), self.mod, self.p)
        self.exp2 = self.exp + self.exp

        # Identify F_q = {x : x^q == x} and primitive generator of F_q^*
        self.is_Fq = [self.frob_q[i] == i for i in range(self.qn)]
        self.Fq = [i for i in range(self.qn) if self.is_Fq[i]]
        assert len(self.Fq) == self.q
        self.fq_step = self.ord // (self.q - 1)
        self.gen_fq = self.exp[self.fq_step % self.ord]
        assert self.is_Fq[self.gen_fq]
        self.fq_dlog = {self.exp[(j * self.fq_step) % self.ord]: j for j in range(self.q - 1)}

        # Absolute trace Tr_{F_{q^n}/F_p} and relative trace Tr_{F_{q^n}/F_q}
        self.tr_p: List[int] = []
        for i in range(self.qn):
            c = i
            acc: Poly = ()
            for _ in range(self.deg_total):
                acc = poly_add(acc, self.elems[c], self.p)
                c = self.frob_p[c]
            assert poly_deg(acc) <= 0
            self.tr_p.append(acc[0] if acc else 0)

        self.tr_q: List[int] = []
        for i in range(self.qn):
            c = i
            acc_i = self.zero
            for _ in range(n):
                acc_i = self.add(acc_i, c)
                c = self.frob_q[c]
            assert self.is_Fq[acc_i]
            self.tr_q.append(acc_i)

        # Relative norm N_{F_{q^n}/F_q}
        self.norm_q: List[int] = [self.zero]
        for i in range(1, self.qn):
            c = i
            acc_i = i
            for _ in range(n - 1):
                c = self.frob_q[c]
                acc_i = self.mul(acc_i, c)
            assert self.is_Fq[acc_i]
            self.norm_q.append(acc_i)

        # Identify A_n = {x in F_{q^n} : orbit under frob_q has exact size n}
        self.is_An: List[bool] = []
        for i in range(self.qn):
            c = self.frob_q[i]
            k = 1
            while c != i:
                c = self.frob_q[c]
                k += 1
            self.is_An.append(k == n)
        self.An = [i for i in range(self.qn) if self.is_An[i]]

        # Precompute minimal polynomial over F_q (as tuple of F_q indices, low deg first)
        self.min_poly_cache: Dict[int, Tuple[int, ...]] = {}

        # Fast base-p addition table for F_q elements (only qn * q entries if small)
        self._add_fq_tab: Optional[List[List[int]]] = None

        # Precompute additive character psi_n(x) = psi_p(Tr_{F_{q^n}/F_p}(x))
        self.psi_x = [psi_p(self.tr_p[self.exp[dl]], self.p) for dl in range(self.ord)]

    def add(self, i: int, j: int) -> int:
        return self.idx[poly_add(self.elems[i], self.elems[j], self.p)]

    def sub(self, i: int, j: int) -> int:
        return self.idx[poly_sub(self.elems[i], self.elems[j], self.p)]

    def mul(self, i: int, j: int) -> int:
        if i == 0 or j == 0:
            return 0
        return self.exp2[self.dlog[i] + self.dlog[j]]

    def ensure_add_fq_tab(self) -> List[List[int]]:
        if self._add_fq_tab is None:
            fq_pos = {v: idx for idx, v in enumerate(self.Fq)}
            self.fq_pos = fq_pos
            self._add_fq_tab = [[self.add(i, fv) for fv in self.Fq] for i in range(self.qn)]
        return self._add_fq_tab

    def min_poly_q(self, a: int) -> Tuple[int, ...]:
        """Compute prod_{k=0}^{n-1} (T - a^{q^k}) in F_q[T] (entries are field indices in F_q)."""
        if a in self.min_poly_cache:
            return self.min_poly_cache[a]
        coeffs = [self.one]
        cur = a
        for _ in range(self.n):
            neg_cur = self.sub(self.zero, cur)
            nxt = [self.zero] * (len(coeffs) + 1)
            for k, c in enumerate(coeffs):
                nxt[k] = self.add(nxt[k], self.mul(c, neg_cur))
                nxt[k + 1] = self.add(nxt[k + 1], c)
            coeffs = nxt
            cur = self.frob_q[cur]
        for c in coeffs:
            assert self.is_Fq[c]
        res = tuple(coeffs)
        self.min_poly_cache[a] = res
        return res

    def eval_poly_q(self, P: Tuple[int, ...], b: int) -> int:
        acc = self.zero
        for c in reversed(P):
            acc = self.mul(acc, b)
            if c:
                acc = self.add(acc, c)
        return acc

    def fq_poly_reps(self) -> Tuple[List[Tuple[int, ...]], List[Tuple[Tuple[int, ...], int]], List[int]]:
        """Return (P_list, P_scaling_orbs, b_trans_reps)."""
        seen_a = [False] * self.qn
        P_list: List[Tuple[int, ...]] = []
        for a in self.An:
            if not seen_a[a]:
                P_list.append(self.min_poly_q(a))
                cur = a
                while not seen_a[cur]:
                    seen_a[cur] = True
                    cur = self.frob_q[cur]

        seen_P = set()
        P_orbs: List[Tuple[Tuple[int, ...], int]] = []
        for P in P_list:
            if P in seen_P:
                continue
            orb = set()
            ap = self.one
            for _ in range(self.q - 1):
                # a^n P(a^{-1} T): coeff of T^k multiplied by a^{n-k}
                Pa = tuple(self.mul(c, self.pow_elem(ap, self.n - k)) for k, c in enumerate(P))
                orb.add(Pa)
                seen_P.add(Pa)
                ap = self.mul(ap, self.gen_fq)
            P_orbs.append((P, len(orb)))

        # Build an explicit F_q-subspace complement W of F_q in F_{q^n}
        # so W cap A_n is EXACTLY closed under scaling by F_q^*.
        # (Guarantees scaling-orbit reduction is exact for proper q = p^r too!)
        span = set(self.Fq)
        w_basis: List[int] = []
        for cand in range(self.qn):
            if cand not in span:
                w_basis.append(cand)
                new_span = set(span)
                for c in self.Fq:
                    if c == 0:
                        continue
                    shift = self.mul(c, cand)
                    for s in span:
                        new_span.add(self.add(s, shift))
                span = new_span
                if len(span) == self.qn:
                    break
        assert len(w_basis) == self.n - 1
        W_elems = {self.zero}
        for eb in w_basis:
            nxt_w = set()
            for c in self.Fq:
                shift = self.mul(c, eb)
                for s in W_elems:
                    nxt_w.add(self.add(s, shift))
            W_elems = nxt_w
        assert len(W_elems) == self.q ** (self.n - 1)
        b_reps = [b for b in self.An if b in W_elems]
        assert len(b_reps) * self.q == len(self.An)
        return P_list, P_orbs, b_reps

    def pow_elem(self, i: int, e: int) -> int:
        if e == 0:
            return self.one
        if i == 0:
            return self.zero
        return self.exp[(self.dlog[i] * e) % self.ord]

    def fast_folded_hist(self) -> Tuple[List[int], List[int], int, int]:
        """Compute exact folded histogram of m_alpha(beta) on F_{q^n}^* / (F_q^*)^n.

        Returns (z_vals, fhist, g, fold_len) where z(x) = c(x) / (n * q * g).
        """
        g = math.gcd(self.n, self.q - 1)
        k_step = (self.q - 1) // g
        fold_len = self.ord // k_step
        _, P_orbs, b_reps = self.fq_poly_reps()
        add_fq = self.ensure_add_fq_tab()
        fq_pos = self.fq_pos
        dlog = self.dlog
        exp2 = self.exp2
        b_dl = [dlog[b] for b in b_reps]
        fhist = [0] * fold_len
        for P, mult in P_orbs:
            Pr_pos = [fq_pos[c] for c in reversed(P)]
            for db in b_dl:
                acc = self.one
                for cp in Pr_pos[1:]:
                    if acc:
                        acc = exp2[dlog[acc] + db]
                    if cp:
                        acc = add_fq[acc][cp]
                if acc:
                    fhist[dlog[acc] % fold_len] += mult
        div = k_step * g
        assert all(h % div == 0 for h in fhist), "n*q*g divisibility failed!"
        z_vals = [h // div for h in fhist]
        return z_vals, fhist, g, fold_len

    def full_hist_An(self) -> List[int]:
        """Exact histogram c(x) on all x in F_{q^n}^* (for small q^n)."""
        z_vals, _, g, fold_len = self.fast_folded_hist()
        scale = self.n * self.q * g
        return [z_vals[r % fold_len] * scale for r in range(self.ord)]

    def full_hist_all(self) -> List[int]:
        """Exact histogram of m_alpha(beta) over ALL (alpha, beta) in F_{q^n}^2."""
        hist = [0] * self.ord
        for a in range(self.qn):
            ma = self.min_poly_q(a)
            for b in range(self.qn):
                v = self.eval_poly_q(ma, b)
                if v:
                    hist[self.dlog[v]] += 1
        return hist

    def gauss_sums(self) -> List[complex]:
        """G(chi_k) = sum_{x != 0} chi_k(x) psi_n(x) for k = 0..ord-1."""
        two_pi = 2.0 * math.pi / self.ord
        psi_x = self.psi_x
        out = [-1.0 + 0j]
        for k in range(1, self.ord):
            wk = two_pi * k
            out.append(sum(psi_x[r] * cmath.exp(1j * wk * r) for r in range(self.ord)))
        return out


def dft_on_H(hist: Sequence[int], q: int, n: int) -> Tuple[Dict[int, complex], int, int]:
    """Compute S(chi_k) for all nontrivial k in H = {k : (q-1) | n*k}."""
    ord_m = len(hist)
    g = math.gcd(n, q - 1)
    k_step = (q - 1) // g
    fold_len = ord_m // k_step
    fhist = [0] * fold_len
    for r, h in enumerate(hist):
        fhist[r % fold_len] += h
    S_map: Dict[int, complex] = {}
    for k in range(k_step, ord_m, k_step):
        m = k // k_step
        wk = 2.0 * math.pi * m / fold_len
        S_map[k] = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(fhist) if cnt)
    return S_map, g, k_step


def count_N_n1_direct(K: TowerField) -> int:
    """Direct count of #{P in P_n(F_q) : P + 1 in P_n(F_q)}."""
    P_list, _, _ = K.fq_poly_reps()
    P_set = set(P_list)
    cnt = 0
    for P in P_list:
        P1 = (K.add(P[0], K.one),) + P[1:]
        if P1 in P_set:
            cnt += 1
    return cnt


# ---------------------------------------------------------------------------
# Suite 1: Exact symmetry group, vanishing subgroup H, n=2 closed form
# ---------------------------------------------------------------------------

def suite1_symmetry_and_subgroup() -> Dict:
    id_err = 0
    rows = []
    # Include prime powers q=9 (proper!) and primes 3, 5, 7, 11
    configs = [
        (3, 2), (3, 3), (3, 4), (3, 5),
        (5, 2), (5, 3),
        (7, 2), (7, 3),
        (9, 2),  # proper odd prime power q = 3^2!
    ]
    for q, n in configs:
        K = TowerField(q, n)
        hist = K.full_hist_An()
        g = math.gcd(n, q - 1)
        k_step = (q - 1) // g
        ord_m = K.ord
        two_pi = 2.0 * math.pi / ord_m
        neg1_dl = K.dlog[K.neg1]

        # 1. Exact master formula match against direct N_{n,1}(q; 1)
        N_dir = count_N_n1_direct(K)
        n2N = n * n * N_dir
        assert hist[neg1_dl] == n2N
        # Verify c(a^n x) = c(x), c(x^q) = c(x), and n*q*g | c(x)
        step_an = (n * K.fq_step) % ord_m
        sym_an = all(hist[(r + step_an) % ord_m] == hist[r] for r in range(ord_m))
        sym_frob = all(hist[(r * q) % ord_m] == hist[r] for r in range(ord_m))
        div_nqg = all(h % (n * q * g) == 0 for h in hist)
        if not (sym_an and sym_frob and div_nqg):
            id_err += 1

        # 2. Exact vanishing outside H = {k : (q-1) | n*k} and full DFT check
        vanish_tot = 0
        vanish_ok = 0
        max_vanish = 0.0
        S_H_sum = 0j
        chi_neg1_odd_ok = True
        chi_neg1_frob_ok = True
        frob_S_err = 0.0
        S_map: Dict[int, complex] = {}
        for k in range(1, ord_m):
            wk = two_pi * k
            s = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist) if cnt)
            S_map[k] = s
            if (n * k) % (q - 1) != 0:
                vanish_tot += 1
                max_vanish = max(max_vanish, abs(s))
                if abs(s) < 1e-6:
                    vanish_ok += 1
                else:
                    id_err += 1
            else:
                cn1 = cmath.exp(-1j * wk * neg1_dl)
                S_H_sum += cn1 * s
                if (n & 1) and abs(cn1 - 1.0) > 1e-10:
                    chi_neg1_odd_ok = False
                    id_err += 1
                cn1_q = cmath.exp(-1j * two_pi * ((k * q) % ord_m) * neg1_dl)
                if abs(cn1 - cn1_q) > 1e-10:
                    chi_neg1_frob_ok = False
                    id_err += 1
        for k, s in S_map.items():
            kq = (k * q) % ord_m
            if kq:
                frob_S_err = max(frob_S_err, abs(s - S_map[kq]))
        if frob_S_err > 1e-6:
            id_err += 1

        rec = (sum(hist) + S_H_sum) / ord_m
        master_err = abs(rec - n2N)
        if master_err > 1e-6:
            id_err += 1

        # 3. For g=1, check all c(h) for h in F_q^* are equal
        fq_vals = [hist[(j * K.fq_step) % ord_m] for j in range(q - 1)]
        g1_fq_eq = (len(set(fq_vals)) == 1) if g == 1 else None
        if g == 1 and not g1_fq_eq:
            id_err += 1

        # 4. Verify exact |A_n|^2 - n|A_n| == sum(hist)
        if sum(hist) != len(K.An) ** 2 - n * len(K.An):
            id_err += 1

        rows.append({
            "q": q, "n": n, "qn": K.qn, "g": g,
            "abs_H_minus_1": len(range(k_step, ord_m, k_step)),
            "N_direct": N_dir, "n2N": n2N,
            "master_err": master_err,
            "sym_an": sym_an, "sym_frob": sym_frob, "div_nqg": div_nqg,
            "vanish_ok": vanish_ok, "vanish_tot": vanish_tot,
            "max_vanish_abs": max_vanish,
            "frob_S_err": frob_S_err,
            "chi_neg1_odd_ok": chi_neg1_odd_ok,
            "chi_neg1_frob_ok": chi_neg1_frob_ok,
            "g1_fq_eq": g1_fq_eq,
        })

    # 5. Exact n = 2 closed form across odd prime powers q = 3, 5, 7, 9, 11
    n2_closed = []
    for q in [3, 5, 7, 9, 11]:
        K = TowerField(q, 2)
        ord_m = K.ord
        two_pi = 2.0 * math.pi / ord_m
        # S_{F_{q^2}}(chi) = (q-1) q^2 G(chi)/G(chibar) * 1_{chi in H}
        hist_f = K.full_hist_all()
        G = K.gauss_sums()
        max_cf_err = 0.0
        for k in range(1, ord_m):
            wk = two_pi * k
            lhs = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist_f) if cnt)
            rhs = ((q - 1) * K.qn * (G[k] / G[ord_m - k])) if (2 * k) % (q - 1) == 0 else 0j
            max_cf_err = max(max_cf_err, abs(lhs - rhs))
        if max_cf_err > 1e-6:
            id_err += 1
        # Exact quadratic reciprocity row sum: sum_{P in P_2} (P/Q) = -(q+1)/2 for ALL Q in P_2
        P_list, _, _ = K.fq_poly_reps()
        row_vals = set()
        for P in P_list:
            # Find one root beta of P in K.An
            b = next(x for x in K.An if K.min_poly_q(x) == P)
            s = 0
            for Q in P_list:
                v = K.eval_poly_q(Q, b)
                if v:
                    nv = K.norm_q[v]
                    # chi_2(nv) = (-1)^{fq_dlog[nv]}
                    s += -1 if (K.fq_dlog[nv] & 1) else 1
            row_vals.add(s)
        expected_row = -(q + 1) // 2
        if row_vals != {expected_row}:
            id_err += 1
        # S_{A_2}(chi_2 o N) = -q(q^2 - 1)
        S_chi2_val = 4 * len(P_list) * expected_row
        if S_chi2_val != -q * (q * q - 1):
            id_err += 1
        n2_closed.append({
            "q": q, "max_Sfull_cf_err": max_cf_err,
            "row_vals": sorted(row_vals), "expected_row": expected_row,
            "S_chi2_norm": S_chi2_val, "expected_neg_q_q2m1": -q * (q * q - 1),
        })

    return {
        "identity_errors": id_err,
        "configs": rows,
        "n2_exact_closed_form": n2_closed,
    }


# ---------------------------------------------------------------------------
# Suite 2: Exact Parseval scaling & Fano(z) correction of Spark D
# ---------------------------------------------------------------------------

def suite2_parseval_fano_correction() -> Dict:
    id_err = 0
    odd_rows = []
    configs = [
        (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8),
        (5, 2), (5, 3), (5, 4), (5, 5),
        (7, 2), (7, 3), (7, 4),
        (9, 2), (9, 3),  # proper odd prime power q = 9!
        (11, 2), (11, 3),
        (13, 2),
    ]
    for q, n in configs:
        K = TowerField(q, n)
        z, _, g, fold_len = K.fast_folded_hist()
        ord_m = K.ord
        qn = K.qn
        step_fq = fold_len // g
        z_fq = [z[j * step_fq] for j in range(g)]
        z_nf = [z[r] for r in range(fold_len) if r % step_fq != 0]

        mean_z = sum(z) / fold_len
        var_z = sum((x - mean_z) ** 2 for x in z) / fold_len
        fano_z = var_z / mean_z
        mean_nf = sum(z_nf) / len(z_nf)
        var_nf = sum((x - mean_nf) ** 2 for x in z_nf) / len(z_nf)
        fano_nf = var_nf / mean_nf
        std_nf = math.sqrt(var_nf)
        z_fq0_sigma = (z_fq[0] - mean_nf) / std_nf if std_nf > 0 else 0.0

        # Exact Parseval formulas on H \ {chi_0}
        # sum_{chi in H\{chi_0}} |S(chi)|^2 = (q^n - 1)^2 * (n*q*g)^2 * var_z
        scale = n * q * g
        sum_S2 = (ord_m ** 2) * (scale ** 2) * var_z
        abs_H_m1 = fold_len - 1
        rms_H_over_qn = math.sqrt(sum_S2 / abs_H_m1) / qn
        cs_L1_over_qn = (math.sqrt(abs_H_m1 * sum_S2) / ord_m) / qn
        pred_cs_over_qn = g * math.sqrt(fano_z * n * q / (q - 1))

        # Direct DFT check for fold_len <= 1100 (exact Parseval, L1, kurtosis!)
        parseval_err: Optional[float] = None
        L1_over_qn: Optional[float] = None
        kurt: Optional[float] = None
        if fold_len <= 1100:
            orb_seen = [False] * fold_len
            k_step = (q - 1) // g
            ssq = 0.0
            sl1 = 0.0
            sm4 = 0.0
            for k in range(1, fold_len):
                if orb_seen[k]:
                    continue
                sz = 0
                cur = k
                while not orb_seen[cur]:
                    orb_seen[cur] = True
                    cur = (cur * q) % fold_len
                    sz += 1
                wk = 2.0 * math.pi * k / fold_len
                s = sum(zr * cmath.exp(1j * wk * r) for r, zr in enumerate(z))
                mag = abs(s) * scale * k_step
                ssq += sz * (mag ** 2)
                sl1 += sz * mag
                sm4 += sz * (mag ** 4)
            parseval_err = abs(ssq - sum_S2) / max(1.0, sum_S2)
            if parseval_err > 1e-8:
                id_err += 1
            L1_over_qn = (sl1 / ord_m) / qn
            m2 = ssq / abs_H_m1
            m4 = sm4 / abs_H_m1
            kurt = m4 / (m2 * m2) if m2 > 0 else 0.0

        odd_rows.append({
            "q": q, "n": n, "qn": qn, "g": g, "fold_len": fold_len,
            "mean_z": round(mean_z, 3),
            "fano_z": round(fano_z, 4),
            "fano_nf": round(fano_nf, 4),
            "z_fq": z_fq,
            "z_fq0_zscore": round(z_fq0_sigma, 2),
            "rms_H_over_qn": round(rms_H_over_qn, 4),
            "cs_L1_over_qn": round(cs_L1_over_qn, 4),
            "pred_cs_over_qn": round(pred_cs_over_qn, 4),
            "L1_over_qn": round(L1_over_qn, 4) if L1_over_qn is not None else None,
            "L1_over_gsqrtn_qn": round(L1_over_qn / (g * math.sqrt(n)), 4) if L1_over_qn is not None else None,
            "kurtosis": round(kurt, 4) if kurt is not None else None,
            "parseval_rel_err": parseval_err,
        })

    # Control tower F_2 (g=1 throughout, n=3..11) to pin asymptotic Fano(z) -> 1.0!
    f2_rows = []
    for n in range(3, 12):
        K = TowerField(2, n)
        z, _, g, fold_len = K.fast_folded_hist()
        assert g == 1 and fold_len == K.ord
        z_nf = z[1:]
        mean_nf = sum(z_nf) / len(z_nf)
        var_nf = sum((x - mean_nf) ** 2 for x in z_nf) / len(z_nf)
        mean_z = sum(z) / fold_len
        var_z = sum((x - mean_z) ** 2 for x in z) / fold_len
        cs_L1_over_qn = math.sqrt(fold_len * var_z) * (2 * n) / K.qn
        f2_rows.append({
            "n": n, "qn": K.qn, "z_1": z[0],
            "mean_nf": round(mean_nf, 3),
            "fano_nf": round(var_nf / mean_nf, 4),
            "cs_L1_over_qn": round(cs_L1_over_qn, 4),
            "cs_L1_over_sqrtn_qn": round(cs_L1_over_qn / math.sqrt(n), 4),
        })

    return {
        "identity_errors": id_err,
        "odd_field_scaling": odd_rows,
        "f2_control_tower": f2_rows,
        "sqrt_q_over_qm1_at_q2": round(math.sqrt(2.0), 4),
    }


# ---------------------------------------------------------------------------
# Suite 3: Subfield-norm coherence S(eta o N) and F_7, F_13 row constancy
# ---------------------------------------------------------------------------

def suite3_subfield_norm_coherence() -> Dict:
    id_err = 0
    rows = []
    for q, n, d in [(3, 2, 2), (3, 4, 2), (3, 6, 2), (5, 2, 2), (5, 4, 2), (7, 2, 2), (7, 3, 3), (9, 2, 2)]:
        K = TowerField(q, n)
        # Primitive generator of F_q^* is K.gen_fq; eta(x) = exp(2pi i fq_dlog[x] / d)
        eta = lambda x: 0j if x == 0 else cmath.exp(2j * math.pi * K.fq_dlog[x] / d)
        P_list, _, _ = K.fq_poly_reps()
        # Pick one root b per Q in P_list
        seen = [False] * K.qn
        Q_reps: List[Tuple[int, Tuple[int, ...]]] = []
        for b in K.An:
            if not seen[b]:
                Q_reps.append((b, K.min_poly_q(b)))
                cur = b
                while not seen[cur]:
                    seen[cur] = True
                    cur = K.frob_q[cur]
        assert len(Q_reps) == len(P_list)

        # Precompute lower-degree irreducible polynomials over F_q for prime-power term
        # Using K.eval_poly_q on elements of proper divisors k | n (via roots in F_{q^k} subset F_{q^n})
        pp_by_k: Dict[int, List[Tuple[int, ...]]] = {}
        for k in range(1, n):
            if n % k != 0:
                continue
            # Elements with exact frob_q-orbit size k
            seen_k = [False] * K.qn
            Pk_list: List[Tuple[int, ...]] = []
            for a in range(K.qn):
                if seen_k[a]:
                    continue
                cur = a
                orb = []
                while not seen_k[cur]:
                    seen_k[cur] = True
                    orb.append(cur)
                    cur = K.frob_q[cur]
                if len(orb) == k:
                    # Minimal polynomial of degree k over F_q
                    coeffs = [K.one]
                    for r_a in orb:
                        neg_r = K.sub(K.zero, r_a)
                        nxt = [K.zero] * (len(coeffs) + 1)
                        for idx_c, cc in enumerate(coeffs):
                            nxt[idx_c] = K.add(nxt[idx_c], K.mul(cc, neg_r))
                            nxt[idx_c + 1] = K.add(nxt[idx_c + 1], cc)
                        coeffs = nxt
                    Pk_list.append(tuple(coeffs))
            pp_by_k[k] = Pk_list

        row_sums: List[complex] = []
        pp_parts: List[complex] = []
        for b, Q in Q_reps:
            s = sum(eta(K.norm_q[K.eval_poly_q(P, b)]) for P in P_list)
            row_sums.append(s)
            pp = 0j
            for k, Pk_list in pp_by_k.items():
                m = n // k
                for Pk in Pk_list:
                    pp += k * (eta(K.norm_q[K.eval_poly_q(Pk, b)]) ** m)
            pp_parts.append(-pp / n)

        S_val = n * n * sum(row_sums)
        pp_tot = n * n * sum(pp_parts)
        zero_tot = S_val - pp_tot
        zero_rows = [r - p for r, p in zip(row_sums, pp_parts)]
        mean_zr = sum(zero_rows) / len(zero_rows)
        rms_zr = math.sqrt(sum(abs(z) ** 2 for z in zero_rows) / len(zero_rows))
        row_spread = max(abs(r - row_sums[0]) for r in row_sums)
        # Cross-check S_val against exact DFT on H!
        if K.qn <= 350:
            hist = K.full_hist_An()
            k_sub = (K.ord // d)
            wk = 2.0 * math.pi * k_sub / K.ord
            s_dft = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist) if cnt)
            if abs(s_dft - S_val) > 1e-6:
                id_err += 1
        # Verify exact k = n/d coherent negative main term: -(1/d) * |P_{n/d}| * n^2 * |P_n|
        k_coh = n // d
        coh_term = -(n * n * len(P_list) * len(pp_by_k[k_coh])) / d
        rows.append({
            "q": q, "n": n, "d": d, "num_Pn": len(P_list),
            "S_real": round(S_val.real, 3), "S_imag": round(S_val.imag, 3),
            "abs_S_over_q_3n2": round(abs(S_val) / (K.qn ** 1.5), 4),
            "pp_real": round(pp_tot.real, 3),
            "coherent_k_nd_term": round(coh_term, 3),
            "zero_real": round(zero_tot.real, 3), "zero_imag": round(zero_tot.imag, 3),
            "zero_row_mean_abs": round(abs(mean_zr), 4),
            "zero_row_rms": round(rms_zr, 4),
            "row_max_spread": round(row_spread, 6),
        })

    # Additional check: F_13, n=3, d=3 across ALL 728? Test 100 spread-out Q's (fast!)
    K13 = TowerField(13, 3)
    eta13 = lambda x: 0j if x == 0 else cmath.exp(2j * math.pi * K13.fq_dlog[x] / 3)
    P13, _, _ = K13.fq_poly_reps()
    seen13 = [False] * K13.qn
    Q13: List[Tuple[int, Tuple[int, ...]]] = []
    for b in K13.An:
        if not seen13[b]:
            Q13.append((b, K13.min_poly_q(b)))
            cur = b
            while not seen13[cur]:
                seen13[cur] = True
                cur = K13.frob_q[cur]
    sample13 = Q13[:: max(1, len(Q13) // 24)]
    rs13 = []
    for b, _ in sample13:
        s = sum(eta13(K13.norm_q[K13.eval_poly_q(P, b)]) for P in P13)
        rs13.append((round(s.real, 4), round(s.imag, 4)))
    uniq13 = sorted(set(rs13))

    return {
        "identity_errors": id_err,
        "subfield_decompositions": rows,
        "F13_n3_d3_sample_count": len(sample13),
        "F13_n3_d3_unique_row_sums": uniq13,
        "F13_n3_d3_row_const": len(uniq13) == 1,
    }


# ---------------------------------------------------------------------------
# Suite 4: Exact dual t-sum, prime-n inclusion-exclusion, hyper-Kloosterman
# ---------------------------------------------------------------------------

def suite4_dual_tsum_and_kloosterman() -> Dict:
    id_err = 0
    dual_checks = []
    # 1. Exact full-field dual t-sum + prime-n inclusion-exclusion
    for q, n in [(3, 2), (3, 3), (5, 2), (5, 3), (7, 2), (7, 3), (9, 2)]:
        K = TowerField(q, n)
        qn = K.qn
        ord_m = K.ord
        two_pi = 2.0 * math.pi / ord_m
        G = K.gauss_sums()
        hist_f = K.full_hist_all()
        hist_An = K.full_hist_An()
        # Dual histogram for n=2 (t0 in F_q^*, t1 = -t0) and n=3 (t0 in F_{q^3}^*, s in F_q)
        dual_hist = [0] * ord_m
        if n == 2:
            for c in K.Fq:
                if c == 0:
                    continue
                t1 = K.sub(K.zero, c)
                dual_hist[K.dlog[K.mul(c, t1)]] += 1
        elif n == 3:
            q2_frob = [K.frob_q[K.frob_q[i]] for i in range(qn)]
            for t0 in range(1, qn):
                t0q = K.frob_q[t0]
                t0q2 = q2_frob[t0]
                tr = K.tr_q[t0]
                for s in K.Fq:
                    t1 = K.add(t0q2, s)
                    t2 = K.sub(K.sub(t0q, tr), s)
                    if t1 and t2:
                        dual_hist[K.dlog[K.mul(K.mul(t0, t1), t2)]] += 1
        # Verify on all k (or subset + all special k if qn > 200)
        step_sub = ord_m // (q - 1)
        test_ks = list(range(1, ord_m)) if qn <= 150 else (
            list(range(1, 25))
            + [k for k in range(step_sub, ord_m, step_sub)]
            + [k for k in range(q - 1, ord_m, q - 1)][:15]
        )
        max_dual_err = 0.0
        max_ie_err = 0.0
        for k in test_ks:
            wk = two_pi * k
            sf = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist_f) if cnt)
            sa = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist_An) if cnt)
            dsum = sum(cnt * cmath.exp(-1j * wk * r) for r, cnt in enumerate(dual_hist) if cnt)
            Gbar = G[ord_m - k]
            rhs = ((qn * qn) / (Gbar ** n)) * dsum
            max_dual_err = max(max_dual_err, abs(sf - rhs))
            # Prime-n inclusion-exclusion (holds for n = 2, 3!)
            ind_fq = 1 if (k % (q - 1) == 0) else 0
            ind_n = 1 if ((n * k) % ord_m == 0) else 0
            ind_H = 1 if ((n * k) % (q - 1) == 0) else 0
            ie_rhs = sa + q * ord_m * (ind_fq + ind_n) - q * (q - 1) * ind_H
            max_ie_err = max(max_ie_err, abs(sf - ie_rhs))
        if max_dual_err > 1e-6 or max_ie_err > 1e-6:
            id_err += 1
        # Also measure S_full rms/q^n on H \ {chi_0}
        S_f_H, g, _ = dft_on_H(hist_f, q, n)
        rms_f = math.sqrt(sum(abs(v) ** 2 for v in S_f_H.values()) / len(S_f_H)) / qn
        dual_checks.append({
            "q": q, "n": n, "qn": qn, "g": g,
            "tested_chars": len(test_ks),
            "dual_t_count": sum(dual_hist),
            "expected_dim_q_nm1_sq": q ** ((n - 1) ** 2),
            "max_dual_err": max_dual_err,
            "max_ie_err": max_ie_err,
            "S_full_rms_over_qn": round(rms_f, 4),
        })

    # 2. Exact prime-n inclusion-exclusion at n = 5 (F_3, n=5)
    K35 = TowerField(3, 5)
    hist_An35 = K35.full_hist_An()
    hist_f35 = K35.full_hist_all()
    two_pi35 = 2.0 * math.pi / K35.ord
    ie35_err = 0.0
    for k in range(1, K35.ord):
        wk = two_pi35 * k
        sf = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist_f35) if cnt)
        sa = sum(cnt * cmath.exp(1j * wk * r) for r, cnt in enumerate(hist_An35) if cnt)
        ind_fq = 1 if (k % 2 == 0) else 0
        ind_n = 1 if ((5 * k) % K35.ord == 0) else 0
        ind_H = 1 if ((5 * k) % 2 == 0) else 0
        rhs = sa + 3 * K35.ord * (ind_fq + ind_n) - 6 * ind_H
        ie35_err = max(ie35_err, abs(sf - rhs))
    if ie35_err > 1e-6:
        id_err += 1

    # 3. Exact hyper-Kloosterman dual identity on F_3 (n=2,3), F_5 (n=2), F_9 (n=2)
    kl_checks = []
    for q, n in [(3, 2), (3, 3), (5, 2), (9, 2)]:
        K = TowerField(q, n)
        qn = K.qn
        ord_m = K.ord
        g = math.gcd(n, q - 1)
        two_pi = 2.0 * math.pi / ord_m
        G = K.gauss_sums()
        # Kl_n(u) via multiplicative Fourier of G(chi)^n
        Kl = [
            sum((G[k] ** n) * cmath.exp(-1j * two_pi * k * u_dl) for k in range(ord_m)) / ord_m
            for u_dl in range(ord_m)
        ]
        # Direct verification of Kl_2(u) = sum_{y != 0} psi_n(y + u/y)
        kl_dir_err = 0.0
        if n == 2:
            for u_dl in range(ord_m):
                direct = sum(K.psi_x[y_dl] * K.psi_x[(u_dl - y_dl) % ord_m] for y_dl in range(ord_m))
                kl_dir_err = max(kl_dir_err, abs(Kl[u_dl] - direct))
            if kl_dir_err > 1e-6:
                id_err += 1
        # Compute exact LHS = #{(alpha, beta) in F_{q^n}^2 : m_alpha(beta) in -(F_q^*)^n}
        fq_n_dls = sorted({(n * j * K.fq_step) % ord_m for j in range(q - 1)})
        neg1_dl = K.dlog[K.neg1]
        tgt_dls = {(neg1_dl + cd) % ord_m for cd in fq_n_dls}
        hist_f = K.full_hist_all()
        lhs = sum(hist_f[d] for d in tgt_dls)
        # t-products
        t_prods: List[int] = []
        if n == 2:
            for c in K.Fq:
                if c:
                    t1 = K.sub(K.zero, c)
                    t_prods.append(K.dlog[K.mul(c, t1)])
        else:
            q2_frob = [K.frob_q[K.frob_q[i]] for i in range(qn)]
            for t0 in range(1, qn):
                t0q = K.frob_q[t0]
                t0q2 = q2_frob[t0]
                tr = K.tr_q[t0]
                for s in K.Fq:
                    t1 = K.add(t0q2, s)
                    t2 = K.sub(K.sub(t0q, tr), s)
                    if t1 and t2:
                        t_prods.append(K.dlog[K.mul(K.mul(t0, t1), t2)])
        S0 = sum(hist_f)
        abs_H = g * ord_m // (q - 1)
        kl_sum = sum(Kl[(neg1_dl + cd + pt) % ord_m] for pt in t_prods for cd in fq_n_dls)
        rhs = S0 / abs_H + ((qn * qn) / (qn ** n)) * (kl_sum - (((-1) ** n) / abs_H) * len(t_prods))
        kl_id_err = abs(lhs - rhs)
        if kl_id_err > 1e-6:
            id_err += 1
        # Compare Deligne bound n * q * q^{n(n-1)/2} vs q^n
        deligne_ratio = (n * q * (q ** (n * (n - 1) / 2.0))) / qn
        kl_checks.append({
            "q": q, "n": n, "lhs": lhs, "rhs_real": round(rhs.real, 6),
            "kl_identity_err": kl_id_err, "kl2_direct_err": kl_dir_err,
            "deligne_bound_over_qn": round(deligne_ratio, 2),
        })

    return {
        "identity_errors": id_err,
        "dual_tsum_and_ie": dual_checks,
        "F3_n5_prime_ie_err": ie35_err,
        "hyper_kloosterman_dual": kl_checks,
    }


# ---------------------------------------------------------------------------
# Suite 5: Additive-to-circle-method bridge, H0 SNR, Weil, Mobius parity check
# ---------------------------------------------------------------------------

def suite5_analytic_obstructions_and_bridges() -> Dict:
    id_err = 0
    rows = []
    for q, n in [(3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2), (7, 3), (9, 2)]:
        K = TowerField(q, n)
        qn = K.qn
        ord_m = K.ord
        two_pi = 2.0 * math.pi / ord_m
        neg1_dl = K.dlog[K.neg1]
        P_list, _, _ = K.fq_poly_reps()

        # 1. Additive-to-circle-method exact bridge identity (for prime q or general F_q!)
        # Using relative trace Tr_{F_{q^n}/F_q} and psi_q(a) = psi_p(Tr_{F_q/F_p}(a))!
        # Let f(xi) = sum_{P in P_n} psi_p(Tr_{F_q/F_p}(sum_{k=0}^{n-1} P[k] xi[k]))
        # Exact identity: (1/qn) sum_{gamma != 0} psi_n(gamma) T_add(gamma) == (n^2 / qn) sum_{xi != 0} psi_q(xi_0) |f(xi)|^2
        N_dir = count_N_n1_direct(K)
        n2N = n * n * N_dir
        main_add = (len(K.An) ** 2) / qn
        add_target = n2N - main_add

        # Compute f(xi) only if q^n <= 350
        # Build all n-tuples of F_q indices via recursion / base-q
        fq_pos = {v: i for i, v in enumerate(K.Fq)}
        psi_fq = [psi_p(K.tr_p[v], K.p) for v in K.Fq]  # wait: tr_p on F_q is n * Tr_{F_q/F_p}!
        # Better: compute Tr_{F_q/F_p} directly using frob_p!
        tr_fq_p = []
        for v in K.Fq:
            c = v
            acc: Poly = ()
            for _ in range(K.r):
                acc = poly_add(acc, K.elems[c], K.p)
                c = K.frob_p[c]
            assert poly_deg(acc) <= 0
            tr_fq_p.append(acc[0] if acc else 0)
        psi_fq = [psi_p(t, K.p) for t in tr_fq_p]

        # Fast circle-method sum using dual basis of one beta or all xi in F_q^n
        # Note: sum_{xi in F_q^n} psi_fq(xi_0) |f(xi)|^2 = q^n * N_dir
        # So sum_{xi != 0} psi_fq(xi_0) |f(xi)|^2 = q^n * N_dir - |P_n|^2!
        cm_sum = 0.0 + 0j
        cm_l1 = 0.0
        for idx_xi in range(1, qn):
            tmp = idx_xi
            xi = []
            for _ in range(n):
                xi.append(K.Fq[tmp % q])
                tmp //= q
            xi0_pos = fq_pos[xi[0]]
            s = 0j
            for P in P_list:
                dot = K.zero
                for k in range(n):
                    if P[k] and xi[k]:
                        dot = K.add(dot, K.mul(P[k], xi[k]))
                s += psi_fq[fq_pos[dot]]
            a2 = (s.real * s.real + s.imag * s.imag)
            cm_sum += psi_fq[xi0_pos] * a2
            cm_l1 += a2
        cm_val = (n * n / qn) * cm_sum
        cm_err = abs(cm_val - add_target)
        if cm_err > 1e-6:
            id_err += 1
        cm_l1_over_qn = ((n * n / qn) * cm_l1) / qn

        # 2. H_0 shift, H_1 mean, Gauss correlation, cross-chi ratio, Weil-in-alpha/beta
        hist = K.full_hist_An()
        S_map, g, _ = dft_on_H(hist, q, n)
        G = K.gauss_sums()
        H0_ks = [k for k in S_map if k % (q - 1) == 0]
        H1_ks = [k for k in S_map if k % (q - 1) != 0]
        step_sub = ord_m // (q - 1)
        ns_ks = [k for k in S_map if k % step_sub != 0]
        mean_H0 = sum((cmath.exp(-1j * two_pi * k * neg1_dl) * S_map[k]).real for k in H0_ks) / (len(H0_ks) * qn)
        mean_H1 = (
            sum((cmath.exp(-1j * two_pi * k * neg1_dl) * S_map[k]).real for k in H1_ks) / (len(H1_ks) * qn)
            if H1_ks else 0.0
        )
        S_hl = singular_series_trunc(q, 4)
        pred_H0 = -(1.0 - S_hl) * (q - 1)

        # Correlation with G(chibar) on non-subfield chars
        num_g = sum(S_map[k] * G[ord_m - k].conjugate() for k in ns_ks)
        den_g = math.sqrt(sum(abs(S_map[k]) ** 2 for k in ns_ks) * sum(abs(G[ord_m - k]) ** 2 for k in ns_ks))
        abs_corr_G = abs(num_g) / den_g if den_g > 0 else 0.0

        tot_signed = sum((cmath.exp(-1j * two_pi * k * neg1_dl) * S_map[k]).real for k in S_map)
        tot_abs = sum(abs(v) for v in S_map.values())
        cross_chi_ratio = abs(tot_signed) / tot_abs

        # Weil-in-beta and Weil-in-alpha check on first 4 non-subfield orbits
        seen_o = set()
        samp_ks = []
        for k in ns_ks:
            if k in seen_o:
                continue
            samp_ks.append(k)
            cur = k
            while cur not in seen_o:
                seen_o.add(cur)
                cur = (cur * q) % ord_m
            if len(samp_ks) >= 4:
                break
        # Precompute eval matrix on An x An
        m_of = {a: K.min_poly_q(a) for a in K.An}
        E = [[K.dlog[v] if (v := K.eval_poly_q(m_of[a], b)) else -1 for b in K.An] for a in K.An]
        nA = len(K.An)
        weil_b_max = 0.0
        weil_a_max = 0.0
        avg_b_list = []
        avg_a_list = []
        for k in samp_ks:
            wk = two_pi * k
            exps = [cmath.exp(1j * wk * r) for r in range(ord_m)]
            sb_vals = [abs(sum(exps[d] for d in E[ia] if d >= 0)) for ia in range(nA)]
            sa_vals = [abs(sum(exps[E[ia][ib]] for ia in range(nA) if E[ia][ib] >= 0)) for ib in range(nA)]
            weil_b_max = max(weil_b_max, max(sb_vals) / math.sqrt(qn))
            weil_a_max = max(weil_a_max, max(sa_vals) / math.sqrt(qn))
            avg_b_list.append(round((sum(sb_vals) / nA) / math.sqrt(qn), 3))
            avg_a_list.append(round((sum(sa_vals) / nA) / math.sqrt(qn), 3))
        if weil_b_max > (n - 1) + 1.0 + 1e-6:  # +1 allows subfield removal <= q <= sqrt(q^n)
            id_err += 1

        # Composite subfield check for F_3, n=4 (chi|_{F_9^*} == 1)
        comp_check = None
        if q == 3 and n == 4:
            sub_k = [k for k in ns_ks if k % (q * q + 1) == 0]
            oth_k = [k for k in ns_ks if k % (q * q + 1) != 0]
            comp_check = {
                "cnt_sub": len(sub_k),
                "rms_sub_over_qn": round(math.sqrt(sum(abs(S_map[k]) ** 2 for k in sub_k) / len(sub_k)) / qn, 4),
                "rms_oth_over_qn": round(math.sqrt(sum(abs(S_map[k]) ** 2 for k in oth_k) / len(oth_k)) / qn, 4),
            }

        rows.append({
            "q": q, "n": n, "qn": qn, "g": g,
            "circle_method_bridge_err": cm_err,
            "circle_method_L1_over_qn": round(cm_l1_over_qn, 4),
            "H0_mean_over_qn": round(mean_H0, 4),
            "H0_HL_pred_over_qn": round(pred_H0, 4),
            "H1_mean_over_qn": round(mean_H1, 4),
            "abs_corr_S_Gbar": round(abs_corr_G, 4),
            "cross_chi_cancel_ratio": round(cross_chi_ratio, 4),
            "avg_weil_b_over_qnhalf": avg_b_list,
            "avg_weil_a_over_qnhalf": avg_a_list,
            "max_weil_b_over_qnhalf": round(weil_b_max, 4),
            "max_weil_a_over_qnhalf": round(weil_a_max, 4),
            "composite_subfield_check": comp_check,
        })

    # 3. Mobius-weighted parity surrogate S_mu(chi) = sum_{F,G in M_n} mu(F) mu(G) sum_{G(beta)=0} chi(F(beta))
    # Compare directly to S_prime(chi) on F_3 (n=3, 4) and F_5 (n=2, 3) to test parity sensitivity!
    mob_rows = []
    for p, n in [(3, 3), (3, 4), (5, 2), (5, 3)]:
        K = TowerField(p, n)
        qn = K.qn
        ord_m = K.ord
        # Enumerate all monic F of degree n over F_p
        monics = []
        mu_tab = {}
        for idx in range(qn):
            v = idx
            coeffs = [0] * (n + 1)
            coeffs[n] = 1
            for k in range(n):
                coeffs[k] = v % p
                v //= p
            P = tuple(coeffs)
            mu_v = mobius_fp(P, p)
            if mu_v != 0:
                monics.append(P)
                mu_tab[P] = mu_v
        # Compute hist_mu[r] = sum_{F,G sqf : F(beta_G)=exp(r)} mu(F)*mu(G) (summed over all n roots beta of G!)
        # Note: for irreducible F, G, mu(F)*mu(G) = +1, so P_n^2 is inside!
        # Map F_p poly to K index tuple
        fp_idx = [K.idx[() if c == 0 else (c,)] for c in range(p)]
        # Precompute roots in F_{p^n} for each sqf G? Better: only count G with at least one root in F_{p^n}
        # WAIT: for F, G monic of deg n, to mimic the F_{q^n}^* twin master formula directly,
        # sum over (alpha, beta) in F_{q^n}^2 weighted by mu(m_alpha) * mu(m_beta) -- wait m_alpha is irred!
        # Better: for ALL F in M_n (sqf) and beta in A_n (so G = m_beta is irred, mu(G) = -1),
        # compare mu(F) vs 1_{F in P_n} inside the SAME F_{q^n}^* group!
        # Check: sum_{F sqf, beta in A_n} mu(F) * chi(F(beta))!
        # Also verify exact count at x = -1: sum_{beta in A_n} mu(m_beta - 1) = -n * sum_{Q in P_n} mu(Q - 1)!
        hist_mu_F = [0] * ord_m
        for F in monics:
            F_k = tuple(fp_idx[c] for c in F)
            mf = mu_tab[F]
            for b in K.An:
                v = K.eval_poly_q(F_k, b)
                if v:
                    hist_mu_F[K.dlog[v]] += mf
        # Direct verify at -1: sum_{Q in P_n} mu(Q - 1)
        P_fp = iter_irreds_fp(n, p)
        dir_mu_twin = sum(mobius_fp(poly_sub(Q, (1,), p), p) for Q in P_fp)
        neg1_dl = K.dlog[K.neg1]
        if hist_mu_F[neg1_dl] != n * dir_mu_twin:
            id_err += 1
        S_mu, g, _ = dft_on_H(hist_mu_F, p, n)
        rms_mu = math.sqrt(sum(abs(v) ** 2 for v in S_mu.values()) / len(S_mu)) / qn
        l1_mu = (sum(abs(v) for v in S_mu.values()) / ord_m) / qn
        mob_rows.append({
            "p": p, "n": n, "qn": qn, "g": g,
            "direct_n_sum_mu_Qminus1": n * dir_mu_twin,
            "hist_mu_at_neg1": hist_mu_F[neg1_dl],
            "S_mu_rms_over_qn": round(rms_mu, 4),
            "S_mu_L1_over_qn": round(l1_mu, 4),
        })

    return {
        "identity_errors": id_err,
        "bridge_and_obstruction_checks": rows,
        "mobius_parity_comparison": mob_rows,
    }


# ---------------------------------------------------------------------------
# Suite 6: End-state ceiling & 134 open odd finite fields census
# ---------------------------------------------------------------------------

def suite6_ceiling_census() -> Dict:
    id_err = 0
    # Census of odd prime powers 5 <= q < 1087, p >= 5, q != 625
    open_primes = []
    open_proper = []
    closed = []
    for q in range(5, 1087):
        try:
            p, r = prime_power_info(q)
        except ValueError:
            continue
        if p < 5 or q == 625:
            continue
        if q < 719:
            if r == 1:
                open_primes.append(q)
            else:
                open_proper.append(q)
        else:
            closed.append(q)
    expected_proper = [25, 49, 121, 125, 169, 289, 343, 361, 529]
    if len(open_primes) != 125 or open_proper != expected_proper or len(closed) != 55:
        id_err += 1

    # Gap ratios at q in [5, 7, 25, 49, 121, 529] and n in [10, 50, 100, 1000]
    gap_table = []
    for q in [5, 7, 25, 49, 121, 529]:
        S_hl = singular_series_trunc(q, 3)
        for n in [10, 50, 100, 1000]:
            g = math.gcd(n, q - 1)
            # 1. Exact Parseval/CS barrier (even under unproved F(z) = 1 oracle!)
            cs_oracle_over_main = (g * math.sqrt(n * q / (q - 1))) / S_hl
            # 2. Weil-in-beta / Weil-in-alpha barrier: g * (n-1) * q^{n/2} / S_hl (log10)
            log10_weil = math.log10(g * (n - 1) / S_hl) + (n / 2.0) * math.log10(q)
            # 3. Hyper-Kloosterman Deligne dual barrier: n * q * q^{n(n-3)/2} / S_hl (log10)
            log10_kl = math.log10(n * q / S_hl) + (n * (n - 3) / 2.0) * math.log10(q)
            # 4. H_0 coherent signal-to-noise ratio per character: (1 - S_q(1)) / sqrt(n)
            snr_H0 = abs(1.0 - S_hl) / math.sqrt(n)
            gap_table.append({
                "q": q, "n": n, "g": g, "S_q_1": round(S_hl, 4),
                "parseval_oracle_gap_factor": round(cs_oracle_over_main, 3),
                "log10_weil_gap": round(log10_weil, 2),
                "log10_kl_dual_gap": round(log10_kl, 2),
                "H0_per_char_snr": round(snr_H0, 5),
            })

    return {
        "identity_errors": id_err,
        "census": {
            "open_primes_lt_719": len(open_primes),
            "open_proper_powers_lt_719": open_proper,
            "total_open": len(open_primes) + len(open_proper),
            "closed_719_to_1086": len(closed),
        },
        "gap_table": gap_table,
    }


def main() -> None:
    t0 = time.perf_counter()
    s1 = suite1_symmetry_and_subgroup()
    s2 = suite2_parseval_fano_correction()
    s3 = suite3_subfield_norm_coherence()
    s4 = suite4_dual_tsum_and_kloosterman()
    s5 = suite5_analytic_obstructions_and_bridges()
    s6 = suite6_ceiling_census()
    elapsed = time.perf_counter() - t0
    tot_err = (
        s1["identity_errors"]
        + s2["identity_errors"]
        + s3["identity_errors"]
        + s4["identity_errors"]
        + s5["identity_errors"]
        + s6["identity_errors"]
    )
    assert tot_err == 0, f"Unexpected identity errors: {tot_err}"

    payload = {
        "author": "nap",
        "wave": "s14_1_fqn_master_breakout",
        "verdict": "RETIRE_FQN_MASTER",
        "elapsed_s": round(elapsed, 3),
        "identity_errors": tot_err,
        "suite1_symmetry_and_subgroup": s1,
        "suite2_parseval_fano_correction": s2,
        "suite3_subfield_norm_coherence": s3,
        "suite4_dual_tsum_and_kloosterman": s4,
        "suite5_analytic_obstructions_and_bridges": s5,
        "suite6_ceiling_census": s6,
    }
    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "s14_1_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(f"DONE elapsed={elapsed:.3f}s identity_errors={tot_err} verdict=RETIRE_FQN_MASTER")
    print(json.dumps({
        "s1_err": s1["identity_errors"],
        "s2_err": s2["identity_errors"],
        "s3_err": s3["identity_errors"],
        "s4_err": s4["identity_errors"],
        "s5_err": s5["identity_errors"],
        "s6_err": s6["identity_errors"],
        "census": s6["census"],
        "F13_n3_d3_unique_row_sums": s3["F13_n3_d3_unique_row_sums"],
    }, indent=2))


if __name__ == "__main__":
    main()
