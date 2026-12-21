#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Wave C1-2 first-principles probes for the Part II core lemmas (author: nap).

Independent finite-field verification of every statement formalized in
`lean_part2_core/` (and of the dual-basis degree claims that are NOT formalized).

Pure Python 3 stdlib, deterministic seeds, exact arithmetic only.
Run:  py -3 -B -I scripts/probe_c1_2_part2_core.py [results.json]
Exit code 0 iff zero violations.
"""
import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction


# ----------------------------------------------------------------------------
# Finite fields F_q (q = p or p^2) with table arithmetic, and polynomials.
# ----------------------------------------------------------------------------
class GF:
    def __init__(self, p, r=1):
        self.p, self.r, self.q = p, r, p ** r
        q = self.q
        if r == 1:
            self.addt = [[(a + b) % p for b in range(q)] for a in range(q)]
            self.mult = [[(a * b) % p for b in range(q)] for a in range(q)]
        else:
            assert r == 2
            # monic irreducible w^2 + s w + t over F_p (first one found)
            st = None
            for s in range(p):
                for t in range(p):
                    if all((x * x + s * x + t) % p for x in range(p)):
                        st = (s, t)
                        break
                if st:
                    break
            s, t = st
            self.modpoly = (t, s, 1)

            def enc(a0, a1):
                return a0 % p + p * (a1 % p)

            def dec(e):
                return e % p, e // p

            self.addt = [[0] * q for _ in range(q)]
            self.mult = [[0] * q for _ in range(q)]
            for a in range(q):
                a0, a1 = dec(a)
                for b in range(q):
                    b0, b1 = dec(b)
                    self.addt[a][b] = enc(a0 + b0, a1 + b1)
                    # (a0 + a1 w)(b0 + b1 w), w^2 = -s w - t
                    c0 = a0 * b0 - t * a1 * b1
                    c1 = a0 * b1 + a1 * b0 - s * a1 * b1
                    self.mult[a][b] = enc(c0, c1)
        self.negt = [next(b for b in range(q) if self.addt[a][b] == 0) for a in range(q)]
        self.invt = [None] + [next(b for b in range(q) if self.mult[a][b] == 1)
                              for a in range(1, q)]
        self.name = "F_%d" % q

    def add(self, a, b):
        return self.addt[a][b]

    def sub(self, a, b):
        return self.addt[a][self.negt[b]]

    def mul(self, a, b):
        return self.mult[a][b]

    def neg(self, a):
        return self.negt[a]

    def inv(self, a):
        return self.invt[a]

    def from_int(self, n):
        return n % self.p  # digit a0 = n mod p, a1 = 0

    def pw(self, a, n):
        r = 1
        while n:
            if n & 1:
                r = self.mult[r][a]
            a = self.mult[a][a]
            n >>= 1
        return r

    def frob_root(self, a):
        return self.pw(a, self.p ** (self.r - 1))


class P:
    """Polynomials over F as tuples (low -> high), trimmed."""

    def __init__(self, F):
        self.F = F

    @staticmethod
    def trim(f):
        f = list(f)
        while f and f[-1] == 0:
            f.pop()
        return tuple(f)

    @staticmethod
    def deg(f):
        return len(f) - 1  # -1 for zero

    def add(self, f, g):
        F, n = self.F, max(len(f), len(g))
        f = list(f) + [0] * (n - len(f))
        g = list(g) + [0] * (n - len(g))
        return self.trim(F.add(a, b) for a, b in zip(f, g))

    def neg(self, f):
        return tuple(self.F.neg(a) for a in f)

    def sub(self, f, g):
        return self.add(f, self.neg(g))

    def mul(self, f, g):
        if not f or not g:
            return ()
        F = self.F
        out = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            if a:
                row = F.mult[a]
                for j, b in enumerate(g):
                    if b:
                        out[i + j] = F.addt[out[i + j]][row[b]]
        return self.trim(out)

    def smul(self, c, f):
        return self.trim(self.F.mul(c, a) for a in f)

    def pw(self, f, n):
        r = (1,)
        for _ in range(n):
            r = self.mul(r, f)
        return r

    def der(self, f):
        F = self.F
        return self.trim(F.mul(F.from_int(i), f[i]) for i in range(1, len(f)))

    def der_n(self, f, n):
        for _ in range(n):
            f = self.der(f)
        return f

    def divmod(self, f, g):
        assert g
        F = self.F
        f = list(f)
        dg, lc_inv = len(g) - 1, F.inv(g[-1])
        qt = [0] * max(len(f) - dg, 0)
        for i in range(len(f) - 1, dg - 1, -1):
            c = F.mul(f[i], lc_inv)
            if c:
                qt[i - dg] = c
                for j, b in enumerate(g):
                    f[i - dg + j] = F.sub(f[i - dg + j], F.mul(c, b))
        return self.trim(qt), self.trim(f[:dg])

    def mod(self, f, g):
        return self.divmod(f, g)[1]

    def divides(self, g, f):
        return self.mod(f, g) == ()

    def monic(self, f):
        return self.smul(self.F.inv(f[-1]), f) if f else f

    def egcd(self, a, b):
        """(g, s, t) with s*a + t*b = g, g monic."""
        r0, r1, s0, s1, t0, t1 = a, b, (1,), (), (), (1,)
        while r1:
            qq, rr = self.divmod(r0, r1)
            r0, r1 = r1, rr
            s0, s1 = s1, self.sub(s0, self.mul(qq, s1))
            t0, t1 = t1, self.sub(t0, self.mul(qq, t1))
        c = self.F.inv(r0[-1])
        return self.smul(c, r0), self.smul(c, s0), self.smul(c, t0)

    def rand(self, rng, n):
        """Uniform polynomial of degree < n."""
        return self.trim(rng.randrange(self.F.q) for _ in range(n))

    def rand_monic(self, rng, d):
        return tuple(rng.randrange(self.F.q) for _ in range(d)) + (1,)

    def all_lt(self, n):
        for c in itertools.product(range(self.F.q), repeat=n):
            yield self.trim(c)

    def irreducible(self, f):
        d = self.deg(f)
        if d <= 0:
            return False
        for e in range(1, d // 2 + 1):
            for low in itertools.product(range(self.F.q), repeat=e):
                if self.divides(low + (1,), f):
                    return False
        return True

    def car(self, f):
        """Genuine Cartier operator: f = sum t^i x_i^p  |->  x_{p-1}."""
        F, p = self.F, self.F.p
        return self.trim(F.frob_root(f[k]) for k in range(p - 1, len(f), p))

    def wr(self, b, c):
        return self.sub(self.mul(b, self.der(c)), self.mul(self.der(b), c))


def rank_and_kernel(F, M, ncols):
    """Row-reduce M (list of rows); return (rank, pivot_cols, reduced_rows)."""
    M = [list(r) for r in M]
    piv, r = [], 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(M)) if M[i][c]), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = F.inv(M[r][c])
        M[r] = [F.mul(inv, x) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return r, piv, M[:r]


def det(F, M):
    n = len(M)
    if n == 0:
        return 1
    return 1 if rank_and_kernel(F, M, n)[0] == n else 0  # only (non)vanishing is used


class Tally:
    def __init__(self):
        self.suites, self.viol = {}, []

    def ok(self, suite, cond, info=None):
        s = self.suites.setdefault(suite, {"checks": 0, "violations": 0})
        s["checks"] += 1
        if not cond:
            s["violations"] += 1
            if len(self.viol) < 40:
                self.viol.append({"suite": suite, "info": repr(info)})


# ----------------------------------------------------------------------------
# Suite H: lem:odd-rec (finite Hankel rank recursion), sequence formulation.
#   a = (a_0, a_1, ...), a_n = coefficient of t^{-n-1};  H^{l1,l2} = (a_{i+j}).
#   res(t^i Q lambda) = sum_j Q_j a_{i+j}.
# ----------------------------------------------------------------------------
def hankel(a, l1, l2):
    return [[a[i + j] for j in range(l2)] for i in range(l1)]


def rec_val(F, Q, a, i):
    v = 0
    for j, c in enumerate(Q):
        v = F.add(v, F.mul(c, a[i + j]))
    return v


def suite_hankel(T, rng):
    for p, lmax, emax in ((2, 5, 5), (3, 4, 3), (5, 3, 2)):
        F = GF(p)
        R = P(F)
        monics = {e: [low + (1,) for low in itertools.product(range(p), repeat=e)]
                  for e in range(0, lmax + 1)}
        # ---- (A) rank < min(l1,l2)  ==>  reduced recurrence through l1+l2-1-(r-e) places
        for l1 in range(1, lmax + 1):
            for l2 in range(1, lmax + 1):
                n = l1 + l2 - 1
                for a in itertools.product(range(p), repeat=n):
                    r = rank_and_kernel(F, hankel(a, l1, l2), l2)[0]
                    if r >= min(l1, l2):
                        continue
                    found = False
                    for e in range(0, r + 1):
                        if det(F, hankel(a, e, e)) == 0:
                            continue
                        for Q in monics[e]:
                            if all(rec_val(F, Q, a, i) == 0 for i in range(n - r)):
                                found = True
                                break
                        if found:
                            break
                    T.ok("H_A_direct_%s" % F.name, found, (l1, l2, a))
        # ---- (B),(C),(D) converse / equality / kernel
        for l1 in range(1, lmax + 1):
            for l2 in range(1, lmax + 1):
                n = l1 + l2 - 1
                for e in range(0, min(emax, n) + 1):
                    for Q in monics[e]:
                        for t1 in range(0, max(min(l1, l2) - e + 1, 0) + 1):
                            m = max(n - t1, 0)          # positions governed by the recurrence
                            free_head = min(e, m)
                            for head in itertools.product(range(p), repeat=free_head):
                                a = list(head)
                                while len(a) < m:        # extend by the recurrence
                                    i = len(a) - e
                                    v = 0
                                    for j in range(e):
                                        v = F.add(v, F.mul(Q[j], a[i + j]))
                                    a.append(F.neg(v))
                                for tail in itertools.product(range(p), repeat=n - m):
                                    aa = a + list(tail)
                                    H = hankel(aa, l1, l2)
                                    r, piv, red = rank_and_kernel(F, H, l2)
                                    T.ok("H_B_rank_le_%s" % F.name, r <= e + t1, (l1, l2, Q, t1, aa))
                                    if e + t1 > min(l1, l2):
                                        continue
                                    if det(F, hankel(aa, e, e)) == 0:
                                        continue
                                    if t1 > 0 and rec_val(F, Q, aa, n - t1 - e) == 0:
                                        continue
                                    T.ok("H_C_rank_eq_%s" % F.name, r == e + t1, (l1, l2, Q, t1, aa))
                                    good = True
                                    for c in itertools.product(range(p), repeat=l2):
                                        in_ker = all(
                                            sum(F.mul(H[i][j], c[j]) for j in range(l2)) % p == 0
                                            for i in range(l1))
                                        g = R.trim(c)
                                        pred = R.divides(Q, g) and R.deg(g) < l2 - t1
                                        if in_ker != pred:
                                            good = False
                                            break
                                    T.ok("H_D_kernel_%s" % F.name, good, (l1, l2, Q, t1, aa))
        # ---- (K) general kernel lemma with first discrepancy index L'
        for _ in range(1500 if p < 5 else 600):
            e = rng.randrange(0, 3)
            Q = R.rand_monic(rng, e)
            l1 = rng.randrange(max(e, 1), 5)
            Lp = rng.randrange(0, 6)
            l2 = rng.randrange(1, min(Lp + 1, 4) + 1)
            N = max(l1 + l2 - 1, Lp + e + 1) + 1
            a = [rng.randrange(p) for _ in range(e)]
            while len(a) < Lp + e:
                i = len(a) - e
                v = 0
                for j in range(e):
                    v = F.add(v, F.mul(Q[j], a[i + j]))
                a.append(F.neg(v))
            a = a[:Lp + e]
            a.append(0)
            base = rec_val(F, Q, a, Lp)          # value with a_{L'+e} = 0
            a[Lp + e] = rng.choice([x for x in range(p) if F.add(base, x) != 0])
            while len(a) < N:
                a.append(rng.randrange(p))
            if det(F, hankel(a, e, e)) == 0:
                continue
            H = hankel(a, l1, l2)
            good = True
            for c in itertools.product(range(p), repeat=l2):
                in_ker = all(sum(F.mul(H[i][j], c[j]) for j in range(l2)) % p == 0
                             for i in range(l1))
                g = R.trim(c)
                pred = R.divides(Q, g) and (g == () or R.deg(g) + l1 <= Lp + e)
                if in_ker != pred:
                    good = False
                    break
            T.ok("H_K_kernel_general_%s" % F.name, good, (Q, l1, l2, Lp, a))


# ----------------------------------------------------------------------------
# Suite C: Cartier operator, lattices L(c0), integrality and exact duality.
# ----------------------------------------------------------------------------
def suite_cartier(T, rng):
    for (p, r) in ((2, 1), (2, 2), (3, 1), (3, 2), (5, 1), (5, 2), (7, 1)):
        F = GF(p, r)
        R = P(F)
        tag = F.name
        one = (1,)
        minus1 = (F.neg(1),)
        for _ in range(60):
            b = rng.randrange(1, 5)
            B = R.rand_monic(rng, b)
            G = R.rand(rng, rng.randrange(0, 9))
            f = R.rand(rng, rng.randrange(0, 4 * p + 3))
            # C1: derivative^[p] = 0; Car(f)^p = -f^{(p-1)}; Car(f') = 0
            T.ok("C1_iter_deriv_p_zero_" + tag, R.der_n(f, p) == (), (f,))
            T.ok("C1_car_pow_eq_neg_dp1_" + tag,
                 R.pw(R.car(f), p) == R.neg(R.der_n(f, p - 1)), (f,))
            T.ok("C1_car_of_derivative_zero_" + tag, R.car(R.der(f)) == (), (f,))
            # C1.4: (B^{p-1} G)^{(p-1)} = -B'^{p-1} G  (mod B), any B
            lhs = R.der_n(R.mul(R.pw(B, p - 1), G), p - 1)
            rhs = R.neg(R.mul(R.pw(R.der(B), p - 1), G))
            T.ok("C1_top_leibniz_wilson_" + tag, R.divides(B, R.sub(lhs, rhs)), (B, G))
            # p-linearity of Car
            a = R.rand(rng, 3)
            T.ok("C1_car_p_linear_" + tag,
                 R.car(R.mul(R.pw(a, p), f)) == R.mul(a, R.car(f)), (a, f))
            # separable B: exact decomposition and the residue formula
            g, U, V = R.egcd(R.der(B), B)
            if g != one:
                continue
            Z = R.rand(rng, rng.randrange(0, 2 * b + 4))
            dB, ddB = R.der(B), R.der(R.der(B))
            D = R.sub(R.mul(dB, R.der(Z)), R.mul(ddB, Z))
            W = R.neg(R.mul(Z, U))
            g0 = R.add(R.mul(R.mul(U, V), R.der(Z)),
                       R.mul(Z, R.sub(R.mul(R.add(R.der(U), V), V), R.mul(U, R.der(V)))))
            rhs = R.add(R.add(R.sub(R.mul(R.der(W), B), R.mul(W, dB)),
                              R.mul(R.mul(B, R.mul(U, U)), D)),
                        R.mul(R.mul(B, B), g0))
            T.ok("C3_exact_decomposition_" + tag, rhs == Z, (B, Z))
            th = R.der_n(R.mul(Z, R.pw(B, p - 2)), p - 1)
            pred = R.neg(R.mul(R.mul(R.pw(dB, p - 1), R.mul(U, U)), D))
            T.ok("C3_residue_formula_mod_B_" + tag, R.divides(B, R.sub(th, pred)), (B, Z))
            crit = R.divides(B, D)
            T.ok("C3_criterion_B_iff_Bp_" + tag,
                 (R.divides(B, th) == crit) and (R.divides(R.pw(B, p), th) == crit), (B, Z))
            # lattices: random X in L(c0), Y in L(c0*)
            c0 = R.rand(rng, b)
            c0s = R.mod(R.sub(R.mul(U, ddB), c0), B)
            x0, y0 = R.rand(rng, b), R.rand(rng, b)

            def lift(v0, cc):
                # X = v0 + B*S with X' = cc*X (mod B):  S = U*(cc*v0 - v0')
                S = R.mod(R.mul(U, R.sub(R.mul(cc, v0), R.der(v0))), B)
                return R.add(v0, R.mul(B, S))

            Xl, Yl = lift(x0, c0), lift(y0, c0s)
            T.ok("C2_lift_in_lattice_" + tag,
                 R.divides(B, R.sub(R.der(Xl), R.mul(c0, Xl))) and
                 R.divides(B, R.sub(R.der(Yl), R.mul(c0s, Yl))), (B, c0))
            pair = R.car(R.mul(R.mul(Xl, Yl), R.pw(B, p - 2)))
            T.ok("C3_integrality_car_" + tag, R.divides(B, pair), (B, c0, Xl, Yl))
            # G^2 | X for X in L(c0), G | gcd(X, B)
            Gd = R.egcd(Xl, B)[0]
            T.ok("C2_gcd_sq_dvd_" + tag, R.divides(R.mul(Gd, Gd), Xl) or Xl == (), (B, Xl))
        # exhaustive exact duality on small B
        plan = {"F_2": [(2, None), (3, None)], "F_4": [(2, 6)], "F_3": [(2, None), (3, 5)],
                "F_9": [(1, None)], "F_5": [(1, None), (2, 6)], "F_25": [(1, 6)],
                "F_7": [(1, None), (2, 2)]}[tag]
        for b, nc0 in plan:
            tries = 0
            while True:
                B = R.rand_monic(rng, b)
                g, U, V = R.egcd(R.der(B), B)
                tries += 1
                if g == one:
                    break
            dB, ddB = R.der(B), R.der(R.der(B))
            Bp = R.pw(B, p)
            Bp2 = R.pw(B, p - 2)
            box = list(R.all_lt(2 * b))
            c0s_all = list(R.all_lt(b))
            if nc0 is not None:
                c0s_all = rng.sample(c0s_all, min(nc0, len(c0s_all)))
            for c0 in c0s_all:
                c0s = R.mod(R.sub(R.mul(U, ddB), c0), B)
                L = [X for X in box if R.divides(B, R.sub(R.der(X), R.mul(c0, X)))]
                T.ok("C2_index_q_pow_b_" + tag, len(L) == F.q ** b, (B, c0, len(L)))
                XB = [R.mul(X, Bp2) for X in L]
                for Y in box:
                    lhs = all(R.divides(Bp, R.der_n(R.mul(XBp, Y), p - 1)) for XBp in XB)
                    rhs = R.divides(B, R.sub(R.der(Y), R.mul(c0s, Y)))
                    T.ok("C3_exact_duality_exhaustive_" + tag, lhs == rhs, (B, c0, Y))
        # dual monic bases and the degree law (prime fields only; NOT formalized in Lean)
        if r == 1 and p in (3, 5):
            for b in ((1, 2) if p == 3 else (1,)):
                for _ in range(6 if p == 3 else 3):
                    while True:
                        B = R.rand_monic(rng, b)
                        g, U, V = R.egcd(R.der(B), B)
                        if g == one:
                            break
                    ddB = R.der(R.der(B))
                    c0 = R.rand(rng, b)
                    c0s = R.mod(R.sub(R.mul(U, ddB), c0), B)
                    top = 2 * b + p - 1          # L(c0) contains B^2 R, so l_i <= 2b + p - 1
                    cand = [X for X in R.all_lt(top + 1)
                            if X and X[-1] == 1 and
                            R.divides(B, R.sub(R.der(X), R.mul(c0, X)))]
                    Us = []
                    for i in range(p):
                        Us.append(min((X for X in cand if R.deg(X) % p == i), key=R.deg))
                    ls = [R.deg(X) for X in Us]
                    T.ok("C5_sum_degrees_pb_plus_binom_" + tag,
                         sum(ls) == p * b + p * (p - 1) // 2, (B, c0, ls))
                    Bp2 = R.pw(B, p - 2)
                    for i in range(p):
                        dv = 2 * b + p - 1 - ls[i]
                        sols = []
                        if dv >= 0:
                            for low in itertools.product(range(p), repeat=dv):
                                Y = low + (1,)
                                if not R.divides(B, R.sub(R.der(Y), R.mul(c0s, Y))):
                                    continue
                                if all(R.car(R.mul(R.mul(Us[j], Y), Bp2)) ==
                                       (B if j == i else ()) for j in range(p)):
                                    sols.append(Y)
                        T.ok("C5_dual_basis_degree_law_" + tag, len(sols) == 1, (B, c0, i, ls))


# ----------------------------------------------------------------------------
# Suite W / L: Wronskian identities and the L3808-3812 replacement lemma.
# ----------------------------------------------------------------------------
def suite_wronskian(T, rng):
    for (p, r) in ((2, 2), (3, 1), (3, 2), (5, 1), (5, 2), (7, 1)):
        F = GF(p, r)
        R = P(F)
        tag = F.name
        for _ in range(50):
            E0, J, A, D, Rr, t1, z = (R.rand(rng, rng.randrange(1, 5)) for _ in range(7))
            C0 = R.rand(rng, 5)
            lam = rng.randrange(1, F.q)
            li = F.inv(lam)
            Fp = R.add(R.mul(E0, A), R.smul(lam, R.mul(J, C0)))
            E1 = R.add(E0, R.mul(J, t1))
            C1 = R.sub(C0, R.smul(li, R.mul(A, t1)))
            K = R.wr(R.mul(E1, D), R.mul(C1, Rr))
            K0 = R.wr(R.mul(E0, D), R.mul(C0, Rr))
            K1 = R.sub(R.wr(R.mul(J, D), R.mul(C0, Rr)),
                       R.smul(li, R.wr(R.mul(E0, D), R.mul(A, Rr))))
            Hh = R.wr(R.mul(J, D), R.mul(A, Rr))
            rhs = R.sub(R.sub(R.add(K0, R.mul(K1, t1)),
                              R.smul(li, R.mul(Hh, R.mul(t1, t1)))),
                        R.smul(li, R.mul(R.mul(R.mul(D, Rr), Fp), R.der(t1))))
            T.ok("W_L3800_identity_" + tag, K == rhs, (lam,))
            T.ok("W_row_relation_" + tag,
                 R.add(R.mul(E1, A), R.smul(lam, R.mul(J, C1))) == Fp, (lam,))
            Bb, Cc = R.mul(E0, D), C0
            T.ok("W_translation_invariance_" + tag,
                 R.wr(Bb, R.add(Cc, R.mul(Bb, R.pw(z, p)))) == R.wr(Bb, Cc), ())
            T.ok("W_mul_pow_pred_" + tag,
                 R.wr(R.mul(Bb, R.pw(Rr, p - 1)), Cc) ==
                 R.mul(R.pw(Rr, p - 2), R.wr(Bb, R.mul(Cc, Rr))), ())
            Kk = R.wr(Bb, Cc)
            dB, ddB = R.der(Bb), R.der(R.der(Bb))
            T.ok("W_twojets_second_" + tag,
                 R.sub(R.mul(dB, R.der(Kk)), R.mul(ddB, Kk)) ==
                 R.mul(Bb, R.sub(R.mul(dB, R.der(R.der(Cc))), R.mul(ddB, R.der(Cc)))), ())
            # third two-jet relation with EA + JC = F (lam = 1 form, any ring)
            Fq = R.add(R.mul(E0, A), R.mul(J, C0))
            Kq = R.wr(R.mul(E0, D), C0)
            T.ok("W_twojets_third_" + tag,
                 R.add(R.mul(J, Kq), R.mul(R.mul(R.der(E0), D), Fq)) ==
                 R.mul(E0, R.add(R.sub(R.mul(R.mul(J, D), R.der(C0)),
                                       R.mul(R.mul(J, R.der(D)), C0)),
                                 R.mul(R.mul(R.der(E0), D), A))), ())


def suite_l3810(T, rng):
    cases = [((2, 1), 4, 3), ((2, 2), 2, 2), ((3, 1), 3, 3), ((3, 2), 2, 2),
             ((5, 1), 2, 2), ((7, 1), 2, 2)]
    worst = Fraction(0)
    for (p, r), lmax, dmax in cases:
        F = GF(p, r)
        R = P(F)
        q = F.q
        tag = F.name
        irr = {d: [low + (1,) for low in itertools.product(range(q), repeat=d)
                   if R.irreducible(low + (1,))] for d in range(1, dmax + 1)}
        X = (0, 1)
        for d in range(1, dmax + 1):
            pis = irr[d] if len(irr[d]) <= 4 else rng.sample(irr[d], 4)
            if d == 1 and X not in pis:
                pis = [X] + pis[:3]
            for pi in pis:
                for ell in range(1, lmax + 1):
                    box = list(R.all_lt(ell))
                    yp = [R.mod(R.pw(Y, p), pi) for Y in box]
                    xzp = [R.mod(R.mul(X, v), pi) for v in yp]
                    m = min(ell, d)
                    for mode in ("generic", "H_zero", "sub2b", "K1_zero"):
                        for _ in range(3 if q ** (2 * ell) <= 1000 else 1):
                            K0, K1, Hh, G, t2 = (R.rand(rng, d + 2) for _ in range(5))
                            if R.divides(pi, G):
                                continue
                            if mode in ("H_zero", "sub2b"):
                                Hh = R.mul(pi, R.rand(rng, 2))
                            if mode == "sub2b":
                                if pi == X:
                                    continue
                                xin = R.egcd(X, pi)[1]          # X^{-1} mod pi
                                K1 = R.mod(R.mul(G, xin), pi)
                            if mode == "K1_zero":
                                K1 = ()
                            dt2 = R.der(t2)
                            cnt = 0
                            for iy in range(len(box)):
                                wy = R.add(t2, yp[iy])
                                for iz in range(len(box)):
                                    w = R.mod(R.add(wy, xzp[iz]), pi)
                                    dw = R.add(dt2, yp[iz])
                                    val = R.sub(R.sub(R.add(K0, R.mul(K1, w)),
                                                      R.mul(Hh, R.mul(w, w))), R.mul(G, dw))
                                    if R.divides(pi, val):
                                        cnt += 1
                            bound = 2 * q ** (2 * ell - m)
                            T.ok("L_count_le_2q_%s" % tag, cnt <= bound, (pi, ell, mode, cnt))
                            worst = max(worst, Fraction(cnt, bound))
                            if R.divides(pi, Hh) or pi == X:
                                T.ok("L_count_le_q_degenerate_%s" % tag,
                                     cnt <= q ** (2 * ell - m), (pi, ell, mode, cnt))
                    # Step 1: the shift keeps M_Delta (monic, degree Delta) when p*ell <= Delta
                    Delta = p * ell + rng.randrange(0, 2)
                    t2m = R.rand_monic(rng, Delta)
                    Y, Z = rng.choice(box), rng.choice(box)
                    sh = R.add(R.add(t2m, R.pw(Y, p)), R.mul(X, R.pw(Z, p)))
                    T.ok("L_shift_stays_monic_%s" % tag,
                         R.deg(sh) == Delta and sh[-1] == 1, (Delta, Y, Z))
                    T.ok("L_shift_derivative_%s" % tag,
                         R.der(sh) == R.add(R.der(t2m), R.pw(Z, p)), ())
    return worst


# ----------------------------------------------------------------------------
# Suite P: generalized L6674 deletion soundness (pattern level, exact Fractions).
# ----------------------------------------------------------------------------
def suite_l6674(T):
    for N in (20, 24, 31, 36, 40):
        for n in (1, 3, 5):
            def comps(total, parts, lo):
                if parts == 1:
                    if total >= lo:
                        yield (total,)
                    return
                for k in range(lo, total - lo * (parts - 1) + 1):
                    for rest in comps(total - k, parts - 1, k):
                        yield (k,) + rest
            for lo in range(N // 4 + 1, N + 1):          # every part >= lo/N > 1/4
                d = Fraction(lo, N)
                for c in comps(N, n, lo):
                    T.ok("P_card_le_three", n <= 3, (N, c))
                    for S in itertools.product((0, 1), repeat=n):
                        s = Fraction(sum(k for k, b in zip(c, S) if b), N)
                        # no subset mass in (max(0, 1 - 2d), 1/2]
                        bad = (s > 0) and (s > 1 - 2 * d) and (s <= Fraction(1, 2))
                        T.ok("P_no_mark_in_strip", not bad, (N, c, S))
    # S23-3 parameter instance: d_kill = (1 - a)/2 + eps/2  =>  1 - 2 d_kill = a - eps < a
    eps = Fraction(1, 10000)
    for i in range(240, 496):
        a = Fraction(i, 1000)
        dk = (1 - a) / 2 + eps / 2
        T.ok("P_s23_3_parameters", dk > Fraction(1, 4) and 1 - 2 * dk < a, (i,))
    T.ok("P_paper_L6674_instance",
         Fraction(26, 100) > Fraction(1, 4) and 1 - 2 * Fraction(26, 100) < Fraction(49, 100), ())

# ----------------------------------------------------------------------------
# Suite H+: complements to lem:odd-rec.
#   (R) Kronecker: for a = expansion of P/Q (Q monic of degree e, deg P < e),
#       det (a_{i+j})_{i,j<e} != 0  <=>  gcd(P, Q) = 1   ("P/Q is reduced").
#   (N) entropy: #{a in F^(l1+l2-1) : rank H^{l1,l2} = r} <= q^(2r+1), r < min(l1,l2).
#   (D2) kernel claim under e + t1 <= l1 only (l2 arbitrary, also l2 < e + t1).
# ----------------------------------------------------------------------------
def suite_hankel_extra(T, rng):
    for p, emax, lcount, lker, eker in ((2, 4, 5, 4, 3), (3, 3, 4, 3, 2), (5, 2, 3, 0, 0)):
        F = GF(p)
        R = P(F)
        one = (1,)
        for e in range(1, emax + 1):
            for low in itertools.product(range(p), repeat=e):
                Q = low + (1,)
                for Pc in itertools.product(range(p), repeat=e):
                    a = []
                    for n in range(e):
                        v = Pc[e - 1 - n]
                        for j in range(n):
                            v = F.sub(v, F.mul(a[j], Q[e - n + j]))
                        a.append(v)
                    while len(a) < 2 * e + 3:
                        i = len(a) - e
                        v = 0
                        for j in range(e):
                            v = F.add(v, F.mul(Q[j], a[i + j]))
                        a.append(F.neg(v))
                    Pt = R.trim(Pc)
                    coprime = (Pt != ()) and (R.egcd(Pt, Q)[0] == one)
                    T.ok("H_R_reduced_iff_det_%s" % F.name,
                         (det(F, hankel(a, e, e)) != 0) == coprime, (Q, Pc))
        for l1 in range(1, lcount + 1):
            for l2 in range(1, lcount + 1):
                n = l1 + l2 - 1
                counts = {}
                for a in itertools.product(range(p), repeat=n):
                    r = rank_and_kernel(F, hankel(a, l1, l2), l2)[0]
                    counts[r] = counts.get(r, 0) + 1
                for r, c in sorted(counts.items()):
                    if r < min(l1, l2):
                        T.ok("H_N_rank_count_%s" % F.name, c <= p ** (2 * r + 1), (l1, l2, r, c))
        for l1 in range(1, lker + 1):
            for l2 in range(1, lker + 1):
                n = l1 + l2 - 1
                for e in range(0, min(l1, eker) + 1):
                    for low in itertools.product(range(p), repeat=e):
                        Q = low + (1,)
                        for t1 in range(0, l1 - e + 1):
                            m = max(n - t1, 0)
                            N = max(n, 2 * e - 1, 0)
                            free = N - m
                            for head in itertools.product(range(p), repeat=min(e, m)):
                                a = list(head)
                                while len(a) < m:
                                    i = len(a) - e
                                    v = 0
                                    for j in range(e):
                                        v = F.add(v, F.mul(Q[j], a[i + j]))
                                    a.append(F.neg(v))
                                if p ** free <= 8:
                                    tails = list(itertools.product(range(p), repeat=free))
                                else:
                                    tails = [tuple(rng.randrange(p) for _ in range(free))
                                             for _ in range(8)]
                                for tail in tails:
                                    aa = a + list(tail)
                                    if det(F, hankel(aa, e, e)) == 0:
                                        continue
                                    if t1 > 0 and rec_val(F, Q, aa, n - t1 - e) == 0:
                                        continue
                                    H = hankel(aa, l1, l2)
                                    good = True
                                    for c in itertools.product(range(p), repeat=l2):
                                        in_ker = all(
                                            sum(F.mul(H[i][j], c[j]) for j in range(l2)) % p == 0
                                            for i in range(l1))
                                        g = R.trim(c)
                                        pred = R.divides(Q, g) and (g == () or R.deg(g) < l2 - t1)
                                        if in_ker != pred:
                                            good = False
                                            break
                                    T.ok("H_D2_kernel_only_l1_%s" % F.name, good,
                                         (l1, l2, Q, t1, aa))


def main():
    t0 = time.time()
    T = Tally()
    suite_hankel(T, random.Random(20261221))
    t1 = time.time()
    suite_cartier(T, random.Random(20261222))
    t2 = time.time()
    suite_wronskian(T, random.Random(20261223))
    worst = suite_l3810(T, random.Random(20261224))
    t3 = time.time()
    suite_l6674(T)
    t4 = time.time()
    suite_hankel_extra(T, random.Random(20261225))
    t5 = time.time()
    total = sum(s["checks"] for s in T.suites.values())
    viol = sum(s["violations"] for s in T.suites.values())
    out = {
        "script": "probe_c1_2_part2_core.py",
        "author": "nap",
        "total_checks": total,
        "total_violations": viol,
        "l3810_max_ratio_to_bound": str(worst),
        "seconds": {"hankel": round(t1 - t0, 2), "cartier": round(t2 - t1, 2),
                    "wronskian_l3810": round(t3 - t2, 2), "l6674": round(t4 - t3, 2),
                    "hankel_extra": round(t5 - t4, 2), "total": round(t5 - t0, 2)},
        "suites": T.suites,
        "first_violations": T.viol,
    }
    here = os.path.dirname(os.path.abspath(__file__))
    dst = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(here), "results", "probe_c1_2_results.json")
    with open(dst, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
        fh.write("\n")
    for k in sorted(T.suites):
        s = T.suites[k]
        print("%-44s checks=%7d violations=%d" % (k, s["checks"], s["violations"]))
    print("TOTAL checks=%d violations=%d  l3810_max_ratio=%s  time=%.1fs" %
          (total, viol, worst, t5 - t0))
    for v in T.viol[:10]:
        print("VIOLATION", v)
    sys.exit(0 if viol == 0 else 1)


if __name__ == "__main__":
    main()
