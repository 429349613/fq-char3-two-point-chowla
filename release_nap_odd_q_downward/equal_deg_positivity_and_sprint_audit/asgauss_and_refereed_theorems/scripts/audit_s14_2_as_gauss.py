#!/usr/bin/env python3
"""Hostile from-scratch audit of Theorem AS-Gauss and Round 5 Spark A lemmas.

Author: nap
Pure Python 3 stdlib, deterministic, zero-PII, UTF-8 LF.
Tests non-prime odd finite fields F_9, F_25, F_49 (plus F_3, F_5, F_7 cross-checks).
"""

import cmath
import json
import math
import time
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact odd prime-power field F_q = F_p[u]/(mod_poly) from scratch
# ---------------------------------------------------------------------------

class OddField:
    """F_q with q = p^r, p odd prime, represented as tuples of length r in F_p."""

    def __init__(self, p: int, mod_poly: tuple[int, ...], name: str):
        assert p >= 3 and p % 2 == 1
        assert mod_poly[-1] == 1
        self.p = p
        self.r = len(mod_poly) - 1
        self.mod_poly = tuple(c % p for c in mod_poly)
        self.q = p ** self.r
        self.name = name

        # Enumerate elements: index 0 is zero
        self.elems: list[tuple[int, ...]] = []
        for idx in range(self.q):
            x = idx
            coeffs = []
            for _ in range(self.r):
                coeffs.append(x % p)
                x //= p
            self.elems.append(tuple(coeffs))
        self.idx_of = {e: i for i, e in enumerate(self.elems)}
        self.zero = 0
        one_tup = (1,) + (0,) * (self.r - 1)
        self.one = self.idx_of[one_tup]

        # Build addition, negation, multiplication tables
        self.add_t = [[0] * self.q for _ in range(self.q)]
        self.sub_t = [[0] * self.q for _ in range(self.q)]
        self.neg_t = [0] * self.q
        self.mul_t = [[0] * self.q for _ in range(self.q)]
        for i, a in enumerate(self.elems):
            neg_a = tuple((-c) % p for c in a)
            self.neg_t[i] = self.idx_of[neg_a]
            for j, b in enumerate(self.elems):
                self.add_t[i][j] = self.idx_of[tuple((a[k] + b[k]) % p for k in range(self.r))]
                self.sub_t[i][j] = self.idx_of[tuple((a[k] - b[k]) % p for k in range(self.r))]
                self.mul_t[i][j] = self.idx_of[self._raw_mul(a, b)]

        # Inverses
        self.inv_t = [0] * self.q
        for i in range(1, self.q):
            for j in range(1, self.q):
                if self.mul_t[i][j] == self.one:
                    self.inv_t[i] = j
                    break
            assert self.inv_t[i] != 0, f"Field {name} is not a field (no inv for {i})"

        # Frobenius x -> x^p
        self.frob_t = [self.pow(i, p) for i in range(self.q)]
        self.frob_inv_t = [0] * self.q
        for i in range(self.q):
            self.frob_inv_t[self.frob_t[i]] = i

        # Trace to F_p: Tr(a) = sum_{k=0}^{r-1} a^{p^k}
        self.tr_p = []
        for i in range(self.q):
            acc = 0
            cur = i
            for _ in range(self.r):
                acc = self.add_t[acc][cur]
                cur = self.frob_t[cur]
            t_tup = self.elems[acc]
            assert all(t_tup[k] == 0 for k in range(1, self.r))
            self.tr_p.append(t_tup[0])

        # Quadratic character chi_2(a) = a^{(q-1)/2} in {-1, 0, +1}
        half = (self.q - 1) // 2
        self.chi2 = [0] * self.q
        self.chi2_neg1 = 0
        for i in range(1, self.q):
            v = self.pow(i, half)
            if v == self.one:
                self.chi2[i] = 1
            elif v == self.neg_t[self.one]:
                self.chi2[i] = -1
            else:
                raise AssertionError(f"Bad chi2 in {name}")
        self.chi2_neg1 = self.chi2[self.neg_t[self.one]]

        # Canonical additive character psi_0(a) = exp(2 pi i Tr(a) / p)
        self.zeta_p = [cmath.exp(2j * math.pi * k / p) for k in range(p)]
        self.psi_canon = [self.zeta_p[self.tr_p[i]] for i in range(self.q)]

        # Small integer embeddings
        self.from_int_t = []
        cur = 0
        for _ in range(p):
            self.from_int_t.append(cur)
            cur = self.add_t[cur][self.one]

        # 2, 4 inverses
        self.inv2 = self.inv_t[self.from_int_t[2 % p]]
        self.inv4 = self.inv_t[self.from_int_t[4 % p]]

    def _raw_mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p, r = self.p, self.r
        res = [0] * (2 * r - 1)
        for i in range(r):
            if a[i] == 0:
                continue
            for j in range(r):
                res[i + j] = (res[i + j] + a[i] * b[j]) % p
        for k in range(len(res) - 1, r - 1, -1):
            c = res[k]
            if c != 0:
                for j in range(r):
                    res[k - r + j] = (res[k - r + j] - c * self.mod_poly[j]) % p
                res[k] = 0
        return tuple(res[:r])

    def pow(self, a: int, e: int) -> int:
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul_t[res][base]
            base = self.mul_t[base][base]
            e >>= 1
        return res

    def make_psi(self, twist: int) -> list[complex]:
        """psi_twist(a) = psi_canon(twist * a)."""
        assert twist != 0
        return [self.psi_canon[self.mul_t[twist][a]] for a in range(self.q)]

    def gauss_sum(self, psi: list[complex]) -> complex:
        return sum(psi[self.mul_t[a][a]] for a in range(self.q))

    def find_nonsquare(self) -> int:
        for i in range(1, self.q):
            if self.chi2[i] == -1:
                return i
        raise AssertionError("No non-square found")

    def find_non_fp(self) -> int:
        for i in range(1, self.q):
            if any(self.elems[i][k] != 0 for k in range(1, self.r)):
                return i
        return 0


# ---------------------------------------------------------------------------
# 2. Polynomial arithmetic over OddField (lowest degree first, trimmed)
# ---------------------------------------------------------------------------

def p_trim(poly: list[int]) -> tuple[int, ...]:
    while poly and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def p_deg(poly: tuple[int, ...]) -> int:
    return len(poly) - 1


def p_add(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    m = max(len(a), len(b))
    res = [0] * m
    for i in range(m):
        ai = a[i] if i < len(a) else 0
        bi = b[i] if i < len(b) else 0
        res[i] = F.add_t[ai][bi]
    return p_trim(res)


def p_sub(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    m = max(len(a), len(b))
    res = [0] * m
    for i in range(m):
        ai = a[i] if i < len(a) else 0
        bi = b[i] if i < len(b) else 0
        res[i] = F.sub_t[ai][bi]
    return p_trim(res)


def p_mul(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        row = F.mul_t[ai]
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] = F.add_t[res[i + j]][row[bj]]
    return p_trim(res)


def p_pow(F: OddField, a: tuple[int, ...], e: int) -> tuple[int, ...]:
    res = (F.one,)
    base = a
    while e > 0:
        if e & 1:
            res = p_mul(F, res, base)
        base = p_mul(F, base, base)
        e >>= 1
    return res


def p_divmod(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    assert b, "Division by zero poly"
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return (), a
    rem = list(a)
    q = [0] * (da - db + 1)
    inv_lb = F.inv_t[b[-1]]
    for i in range(da, db - 1, -1):
        c = rem[i]
        if c != 0:
            f = F.mul_t[c][inv_lb]
            q[i - db] = f
            row = F.mul_t[f]
            for j in range(db + 1):
                rem[i - db + j] = F.sub_t[rem[i - db + j]][row[b[j]]]
    return p_trim(q), p_trim(rem)


def p_mod(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return p_divmod(F, a, b)[1]


def p_monic(F: OddField, a: tuple[int, ...]) -> tuple[int, ...]:
    if not a:
        return ()
    inv_l = F.inv_t[a[-1]]
    return tuple(F.mul_t[c][inv_l] for c in a)


def p_gcd(F: OddField, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    while b:
        a, b = b, p_mod(F, a, b)
    return p_monic(F, a)


def p_deriv(F: OddField, a: tuple[int, ...]) -> tuple[int, ...]:
    if len(a) <= 1:
        return ()
    res = [F.mul_t[F.from_int_t[i % F.p]][a[i]] for i in range(1, len(a))]
    return p_trim(res)


def p_powmod(F: OddField, a: tuple[int, ...], e: int, m: tuple[int, ...]) -> tuple[int, ...]:
    res = (F.one,)
    base = p_mod(F, a, m)
    while e > 0:
        if e & 1:
            res = p_mod(F, p_mul(F, res, base), m)
        base = p_mod(F, p_mul(F, base, base), m)
        e >>= 1
    return res


def p_factor_monic(F: OddField, f: tuple[int, ...]) -> list[tuple[tuple[int, ...], int]]:
    """Deterministic prime factorization of monic polynomial f over F_q."""
    assert f and f[-1] == F.one
    if len(f) == 1:
        return []
    out: dict[tuple[int, ...], int] = {}
    rem = f
    d = 1
    while len(rem) - 1 >= 2 * d:
        # Compute T^{q^d} - T mod rem
        # Enumerate irreducibles only via gcd against T^{q^d} - T
        # Better: check divisibility by splitting factor g = gcd(rem, T^{q^d} - T)
        x_qd = p_powmod(F, (0, F.one), F.q ** d, rem)
        g = p_gcd(F, rem, p_sub(F, x_qd, (0, F.one)))
        if len(g) > 1:
            # Find exact irreducibles of degree d dividing g by enumeration if small,
            # or deterministic Cantor-Zassenhaus using indexed seeds.
            irrs = _split_equal_deg(F, g, d)
            for pi in irrs:
                mult = 0
                while True:
                    q_part, r_part = p_divmod(F, rem, pi)
                    if r_part:
                        break
                    rem = q_part
                    mult += 1
                out[pi] = out.get(pi, 0) + mult
        d += 1
    if len(rem) > 1:
        # rem could still be a p-th power or squarefree irreducible?
        # Wait: if rem = pi^e with d = deg(pi) <= deg(rem)/2, loop would have caught it!
        # Wait: what if rem = pi^e? Since e >= 2, deg(rem) = e*d >= 2*d, so loop catches it!
        out[rem] = out.get(rem, 0) + 1
    return sorted(out.items(), key=lambda kv: (len(kv[0]), kv[0]))


def _split_equal_deg(F: OddField, g: tuple[int, ...], d: int) -> list[tuple[int, ...]]:
    """Deterministic split of product of distinct degree-d irreducibles."""
    dg = len(g) - 1
    if dg == d:
        return [g]
    # Remove any multiplicity first via gcd with T^{q^d} - T is already squarefree
    exp = (F.q ** d - 1) // 2
    # Deterministic sequence of trial polynomials a(T)
    state = 1
    stack = [g]
    res = []
    while stack:
        cur = stack.pop()
        if len(cur) - 1 == d:
            res.append(cur)
            continue
        while True:
            # Construct deterministic poly of degree < deg(cur)
            state = (state * 1103515245 + 12345) & 0x7FFFFFFF
            tmp = state
            deg_a = min(len(cur) - 2, max(1, (tmp % 3) + 1))
            a_coeffs = [0] * (deg_a + 1)
            for k in range(deg_a + 1):
                a_coeffs[k] = tmp % F.q
                tmp //= F.q
                if tmp == 0:
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    tmp = state
            a = p_trim(a_coeffs)
            if not a:
                continue
            h = p_gcd(F, cur, a)
            if 0 < len(h) - 1 < len(cur) - 1:
                stack.append(h)
                stack.append(p_divmod(F, cur, h)[0])
                break
            b = p_sub(F, p_powmod(F, a, exp, cur), (F.one,))
            h = p_gcd(F, cur, b)
            if 0 < len(h) - 1 < len(cur) - 1:
                stack.append(h)
                stack.append(p_divmod(F, cur, h)[0])
                break
    return sorted(set(res))


def p_is_sqf(F: OddField, f: tuple[int, ...]) -> bool:
    fac = p_factor_monic(F, f)
    return all(e == 1 for _, e in fac)


def p_mu(F: OddField, f: tuple[int, ...]) -> int:
    fac = p_factor_monic(F, f)
    if any(e >= 2 for _, e in fac):
        return 0
    return -1 if (len(fac) % 2 == 1) else 1


def p_legendre_irred(F: OddField, a: tuple[int, ...], pi: tuple[int, ...]) -> int:
    """Quadratic residue symbol (a/pi) over F_q[T]."""
    a = p_mod(F, a, pi)
    if not a:
        return 0
    d = len(pi) - 1
    v = p_powmod(F, a, (F.q ** d - 1) // 2, pi)
    if v == (F.one,):
        return 1
    if v == (F.neg_t[F.one],):
        return -1
    raise AssertionError("Bad Legendre symbol")


def p_jacobi(F: OddField, a: tuple[int, ...], c: tuple[int, ...]) -> int:
    fac = p_factor_monic(F, c)
    res = 1
    for pi, e in fac:
        leg = p_legendre_irred(F, a, pi)
        if leg == 0:
            return 0
        if e % 2 == 1:
            res *= leg
    return res


def p_res_coeff(F: OddField, num: tuple[int, ...], den: tuple[int, ...]) -> int:
    """[T^{-1}] (num(T) / den(T)) for monic den, exact Laurent expansion at infinity."""
    if not num:
        return 0
    d = len(den) - 1
    if d == 0:
        return 0
    # Compute modulo den: [T^{-1}](num/den) == [T^{-1}]((num mod den)/den) == [T^{d-1}](num mod den)
    rem = p_mod(F, num, den)
    if len(rem) < d:
        return 0
    return rem[d - 1]


def p_power_sums(F: OddField, f: tuple[int, ...], count: int) -> list[int]:
    """s_k(f) = [T^{-1}](T^k f'(T)/f(T)) for 0 <= k < count, monic f."""
    df = p_deriv(F, f)
    if not df or len(f) <= 1:
        return [0] * count
    # Also compute via direct division of T^k * df by f
    d = len(f) - 1
    rem = p_mod(F, df, f)
    out = []
    # Multiply by T mod f iteratively
    cur = rem
    for _ in range(count):
        out.append(cur[d - 1] if len(cur) >= d else 0)
        # cur = (T * cur) mod f
        if cur:
            nxt = [0] + list(cur)
            if len(nxt) - 1 >= d:
                lead = nxt[d]
                nxt.pop()
                if lead != 0:
                    row = F.mul_t[lead]
                    for j in range(d):
                        nxt[j] = F.sub_t[nxt[j]][row[f[j]]]
            cur = p_trim(nxt)
    return out


def p_tr_f(F: OddField, f: tuple[int, ...], p_in: tuple[int, ...]) -> int:
    """Tr_f(P) = [T^{-1}](P * f' / f)."""
    df = p_deriv(F, f)
    if not df or not p_in:
        return 0
    return p_res_coeff(F, p_mul(F, p_in, df), f)


def p_euler_tr(F: OddField, c_poly: tuple[int, ...], p_in: tuple[int, ...]) -> int:
    """tr_C(P) = [T^{-1}](P / C)."""
    return p_res_coeff(F, p_in, c_poly)


def p_f_char(F: OddField, psi: list[complex], x: tuple[int, ...], f: tuple[int, ...]) -> complex:
    return psi[p_tr_f(F, f, p_mul(F, x, x))]


def p_hankel(F: OddField, f: tuple[int, ...], dim: int | None = None) -> list[list[int]]:
    c = len(f) - 1 if dim is None else dim
    s = p_power_sums(F, f, 2 * c)
    return [[s[i + j] for j in range(c)] for i in range(c)]


def p_diff_log_hankel(F: OddField, f2: tuple[int, ...], f1: tuple[int, ...], w: int) -> list[list[int]]:
    """H_w(f2'/f2 - f1'/f1)_{i,j} = s_{i+j}(f2) - s_{i+j}(f1)."""
    s2 = p_power_sums(F, f2, 2 * w)
    s1 = p_power_sums(F, f1, 2 * w)
    return [[F.sub_t[s2[i + j]][s1[i + j]] for j in range(w)] for i in range(w)]


def p_eval_poly_list(F: OddField, deg: int) -> list[tuple[int, ...]]:
    """All polynomials in V_deg (deg < deg, size q^deg)."""
    out = []
    for idx in range(F.q ** deg):
        x = idx
        coeffs = []
        for _ in range(deg):
            coeffs.append(x % F.q)
            x //= F.q
        out.append(p_trim(coeffs))
    return out


def p_monics(F: OddField, deg: int) -> list[tuple[int, ...]]:
    """All monic polynomials in M_deg (size q^deg)."""
    out = []
    for idx in range(F.q ** deg):
        x = idx
        coeffs = []
        for _ in range(deg):
            coeffs.append(x % F.q)
            x //= F.q
        coeffs.append(F.one)
        out.append(tuple(coeffs))
    return out


# ---------------------------------------------------------------------------
# 3. Linear algebra over OddField (det, inv, rank, Schur complement)
# ---------------------------------------------------------------------------

def mat_det(F: OddField, mat: list[list[int]]) -> int:
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    det = F.one
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det = F.mul_t[det][pv]
        inv_pv = F.inv_t[pv]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = F.mul_t[a[r][col]][inv_pv]
                row_f = F.mul_t[fac]
                for j in range(col, n):
                    a[r][j] = F.sub_t[a[r][j]][row_f[a[col][j]]]
    if sign == -1:
        det = F.neg_t[det]
    return det


def mat_rank(F: OddField, mat: list[list[int]]) -> int:
    if not mat:
        return 0
    n = len(mat)
    m = len(mat[0])
    a = [row[:] for row in mat]
    rk = 0
    for col in range(m):
        piv = -1
        for r in range(rk, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            a[rk], a[piv] = a[piv], a[rk]
        inv_pv = F.inv_t[a[rk][col]]
        for r in range(rk + 1, n):
            if a[r][col] != 0:
                fac = F.mul_t[a[r][col]][inv_pv]
                row_f = F.mul_t[fac]
                for j in range(col, m):
                    a[r][j] = F.sub_t[a[r][j]][row_f[a[rk][j]]]
        rk += 1
    return rk


def mat_inv(F: OddField, mat: list[list[int]]) -> list[list[int]] | None:
    n = len(mat)
    a = [mat[i][:] + [F.one if j == i else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
        inv_pv = F.inv_t[a[col][col]]
        row_inv = F.mul_t[inv_pv]
        for j in range(col, 2 * n):
            a[col][j] = row_inv[a[col][j]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                row_f = F.mul_t[fac]
                for j in range(col, 2 * n):
                    a[r][j] = F.sub_t[a[r][j]][row_f[a[col][j]]]
    return [row[n:] for row in a]


def mat_mul(F: OddField, a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n, k, m = len(a), len(b), len(b[0])
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for t in range(k):
            ait = a[i][t]
            if ait == 0:
                continue
            row = F.mul_t[ait]
            for j in range(m):
                out[i][j] = F.add_t[out[i][j]][row[b[t][j]]]
    return out


def mat_sub(F: OddField, a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[F.sub_t[a[i][j]][b[i][j]] for j in range(len(a[0]))] for i in range(len(a))]


def mat_transpose(a: list[list[int]]) -> list[list[int]]:
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def quad_form(F: OddField, mat: list[list[int]], vec: list[int]) -> int:
    n = len(vec)
    acc = 0
    for i in range(n):
        vi = vec[i]
        if vi == 0:
            continue
        row = F.mul_t[vi]
        inner = 0
        for j in range(n):
            if vec[j] != 0 and mat[i][j] != 0:
                inner = F.add_t[inner][F.mul_t[mat[i][j]][vec[j]]]
        acc = F.add_t[acc][row[inner]]
    return acc


def block_diag_pair(F: OddField, h2: list[list[int]], h1: list[list[int]]) -> list[list[int]]:
    """M = diag(H_{C2}, -H_{C1}) of dimension 2c."""
    c = len(h2)
    m = [[0] * (2 * c) for _ in range(2 * c)]
    for i in range(c):
        for j in range(c):
            m[i][j] = h2[i][j]
            m[c + i][c + j] = F.neg_t[h1[i][j]]
    return m


# ---------------------------------------------------------------------------
# 4. Audit Suites
# ---------------------------------------------------------------------------

def exact_local_factor(F: OddField, g: complex, d: int, e: int) -> complex:
    if e % F.p == 0:
        return complex(F.q ** (e * d))
    e_fp = F.from_int_t[e % F.p]
    return (F.q ** ((e - 1) * d)) * (F.chi2[e_fp] ** d) * ((-1) ** (d - 1)) * (g ** d)


def audit_gauss_sum_and_hd(fields: list[OddField]) -> dict:
    """Check g^2 = chi_2(-1) q, twist sign, and Hasse-Davenport over F_{q^d}."""
    res = {}
    max_err = 0.0
    for F in fields:
        ns = F.find_nonsquare()
        twists = [("canon", F.one), ("nonsq_twist", ns)]
        non_fp = F.find_non_fp()
        if non_fp:
            twists.append(("non_fp_twist", non_fp))
        f_res = {}
        for label, tw in twists:
            psi = F.make_psi(tw)
            g = F.gauss_sum(psi)
            g2_err = abs(g * g - F.chi2_neg1 * F.q)
            tw_ratio_err = abs(g - F.chi2[tw] * F.gauss_sum(F.psi_canon))
            # Check Hasse-Davenport sign directly at d=2 using an irreducible quadratic
            hd_d2_err = None
            for a0 in range(1, F.q):
                poly = (a0, 0, F.one)
                if p_is_sqf(F, poly) and len(p_factor_monic(F, poly)) == 1:
                    # F_{q^2} = F_q[T]/(poly), Tr(x) = [T^{-1}](x * poly'/poly)
                    s = 0j
                    for c0 in range(F.q):
                        for c1 in range(F.q):
                            x = p_trim([c0, c1])
                            s += psi[p_tr_f(F, poly, p_mul(F, x, x))]
                    hd_target = (-1) * (g ** 2)  # (-1)^{2-1} g^2 = -g^2
                    hd_d2_err = abs(s - hd_target)
                    max_err = max(max_err, hd_d2_err)
                    break
            max_err = max(max_err, g2_err, tw_ratio_err)
            f_res[label] = {
                "twist": F.elems[tw],
                "g_real": round(g.real, 10),
                "g_imag": round(g.imag, 10),
                "g2_err": g2_err,
                "twist_ratio_err": tw_ratio_err,
                "hd_d2_err": hd_d2_err,
                "chi2_neg1": F.chi2_neg1,
            }
        res[F.name] = f_res
    return {"max_err": max_err, "by_field": res}


def audit_as_gauss_full(F: OddField, max_deg: int, twist: int = 1) -> dict:
    """Full V_c enumeration audit of AS-Gauss (sqf & non-sqf), mult, and Frobenius."""
    psi = F.make_psi(twist)
    g = F.gauss_sum(psi)
    neg_g = -g

    sqf_ok = sqf_tot = 0
    nsqf_ok = nsqf_tot = 0
    max_sqf_err = max_nsqf_err = 0.0
    max_nsqf_mag_ratio = 0.0
    nsqf_examples = []

    for c in range(1, max_deg + 1):
        xs = p_eval_poly_list(F, c)
        cs = p_monics(F, c)
        norm = neg_g ** (-c)
        for C in cs:
            s = sum(p_f_char(F, psi, x, C) for x in xs)
            val = norm * s
            fac = p_factor_monic(F, C)
            if all(e == 1 for _, e in fac):
                mu = -1 if len(fac) % 2 == 1 else 1
                err = abs(val - mu)
                max_sqf_err = max(max_sqf_err, err)
                sqf_tot += 1
                if err < 1e-10:
                    sqf_ok += 1
            else:
                pred = 1.0 + 0j
                for pi, e in fac:
                    d = len(pi) - 1
                    pred *= (neg_g ** (-e * d)) * exact_local_factor(F, g, d, e)
                err = abs(val - pred)
                max_nsqf_err = max(max_nsqf_err, err)
                nsqf_tot += 1
                if err < 1e-10:
                    nsqf_ok += 1
                max_nsqf_mag_ratio = max(max_nsqf_mag_ratio, abs(val))
                if len(nsqf_examples) < 5:
                    nsqf_examples.append({
                        "deg": c,
                        "fac_degs_mults": [(len(pi) - 1, e) for pi, e in fac],
                        "val_abs": round(abs(val), 8),
                        "pred_abs": round(abs(pred), 8),
                        "err": err,
                    })

    # Complete multiplicativity (including non-coprime and non-squarefree pairs)
    mult_ok = mult_tot = 0
    max_mult_err = 0.0
    x_samples = [
        (),
        (F.one,),
        (F.one, F.one),
        (0, F.one, F.one),
    ]
    polys_1 = p_monics(F, 1)
    polys_2 = p_monics(F, 2)[: min(12, F.q * F.q)]
    test_f = polys_1[: min(8, F.q)] + polys_2[:6]
    for x in x_samples:
        for f1 in test_f:
            for f2 in test_f:
                lhs = p_f_char(F, psi, x, p_mul(F, f1, f2))
                rhs = p_f_char(F, psi, x, f1) * p_f_char(F, psi, x, f2)
                err = abs(lhs - rhs)
                max_mult_err = max(max_mult_err, err)
                mult_tot += 1
                if err < 1e-11:
                    mult_ok += 1

    # Frobenius invariance: f_{x^p}(F) vs f_x(F), AND exact twisted law f_{x^p, psi_c} == f_{x, psi_{c^{1/p}}}
    frob_p_ok = frob_p_tot = 0
    frob_q_ok = frob_q_tot = 0
    frob_twist_ok = frob_twist_tot = 0
    max_frob_p_err = max_frob_q_err = max_frob_twist_err = 0.0
    psi_frob_inv = F.make_psi(F.frob_inv_t[twist])
    non_fp = F.find_non_fp()
    frob_xs = [(F.one, F.one)]
    if non_fp:
        frob_xs.extend([(non_fp, F.one), (F.one, non_fp), (0, non_fp, F.one)])
    else:
        frob_xs.extend([(0, F.one, F.one), (F.one, 0, F.one)])
    frob_cs = p_monics(F, 1)[: min(6, F.q)] + p_monics(F, 2)[: min(8, F.q * F.q)]
    # Also include non-squarefree C = T^2, (T - 1)^p (if small)
    frob_cs.append((0, 0, F.one))
    for x in frob_xs:
        xp = p_pow(F, x, F.p)
        xq = p_pow(F, x, F.q)
        for C in frob_cs:
            fx = p_f_char(F, psi, x, C)
            fxp = p_f_char(F, psi, xp, C)
            fxq = p_f_char(F, psi, xq, C)
            fx_adj = p_f_char(F, psi_frob_inv, x, C)

            ep = abs(fxp - fx)
            eq = abs(fxq - fx)
            et = abs(fxp - fx_adj)
            max_frob_p_err = max(max_frob_p_err, ep)
            max_frob_q_err = max(max_frob_q_err, eq)
            max_frob_twist_err = max(max_frob_twist_err, et)
            frob_p_tot += 1
            frob_q_tot += 1
            frob_twist_tot += 1
            if ep < 1e-11:
                frob_p_ok += 1
            if eq < 1e-11:
                frob_q_ok += 1
            if et < 1e-11:
                frob_twist_ok += 1

    return {
        "field": F.name,
        "twist": F.elems[twist],
        "sqf": f"{sqf_ok}/{sqf_tot}",
        "max_sqf_err": max_sqf_err,
        "nsqf": f"{nsqf_ok}/{nsqf_tot}",
        "max_nsqf_err": max_nsqf_err,
        "max_nsqf_abs": round(max_nsqf_mag_ratio, 8),
        "nsqf_examples": nsqf_examples,
        "mult": f"{mult_ok}/{mult_tot}",
        "max_mult_err": max_mult_err,
        "frob_p": f"{frob_p_ok}/{frob_p_tot}",
        "max_frob_p_err": max_frob_p_err,
        "frob_q": f"{frob_q_ok}/{frob_q_tot}",
        "max_frob_q_err": max_frob_q_err,
        "frob_twist_exact": f"{frob_twist_ok}/{frob_twist_tot}",
        "max_frob_twist_err": max_frob_twist_err,
    }


def audit_p_div_e_and_p_div_c(fields_nonprime: list[OddField]) -> dict:
    """Explicit tests of p|e (via exact CRT local ring summation AND full V_p for F_9)."""
    out = {}
    for F in fields_nonprime:
        g = F.gauss_sum(F.psi_canon)
        neg_g = -g
        p = F.p
        ns = F.find_nonsquare()
        # Local ring test for C = pi^e with e in {1, 2, p, p+1} (pi = T - ns, and deg-2 irred)
        pi1 = (F.neg_t[ns], F.one)
        pi2 = None
        for a0 in range(1, F.q):
            cand = (a0, 0, F.one)
            if len(p_factor_monic(F, cand)) == 1:
                pi2 = cand
                break
        assert pi2 is not None
        cases = []
        # Exact CRT: sum_{x in F_q[T]/(pi^e)} f_x(pi^e) = q^{(e-1)d} * sum_{a in K} psi_0(e * Tr_K(a^2))
        for pi in [pi1, pi2]:
            d = len(pi) - 1
            for e in [2, p, p + 1]:
                C = p_pow(F, pi, e)
                c_deg = e * d
                # Enumerate residue class a in K = F_q[T]/(pi) (size q^d <= 2401)
                if F.q ** d <= 2500:
                    xs_k = p_eval_poly_list(F, d)
                    local_sum = sum(p_f_char(F, F.psi_canon, a, C) for a in xs_k) * (F.q ** ((e - 1) * d))
                else:
                    local_sum = exact_local_factor(F, g, d, e)
                pred_local = exact_local_factor(F, g, d, e)
                normed = (neg_g ** (-c_deg)) * local_sum
                pred_normed = (neg_g ** (-c_deg)) * pred_local
                cases.append({
                    "pi_deg": d,
                    "e": e,
                    "p_div_e": (e % p == 0),
                    "p_div_degC": (c_deg % p == 0),
                    "crt_local_verified": (F.q ** d <= 2500),
                    "err": abs(local_sum - pred_local),
                    "normed_abs": round(abs(normed), 6),
                    "expected_abs_formula": (
                        round(F.q ** (c_deg / 2), 6) if (e % p == 0)
                        else round(F.q ** ((e - 1) * d / 2), 6)
                    ),
                    "pred_err": abs(normed - pred_normed),
                })
        # Also FULL V_c enumeration for F_9, c = 3 (p | c, size 729)
        full_p_div_c = None
        if F.q == 9:
            xs3 = p_eval_poly_list(F, 3)
            # Test T^3 (p|e and p|c), (T-ns)^3, and 25 squarefree monic cubics + 10 non-sqf
            sqf_ok = sqf_tot = nsqf_ok = nsqf_tot = 0
            max_err = 0.0
            norm3 = neg_g ** (-3)
            test_cs = [(0, 0, 0, F.one), p_pow(F, pi1, 3), p_mul(F, pi1, p_pow(F, (0, F.one), 2))]
            # Add deterministic mix of monic cubics (including irreducibles, 1+2, 1+1+1)
            for idx in range(0, 729, 17):
                c0 = idx % 9
                c1 = (idx // 9) % 9
                c2 = (idx // 81) % 9
                test_cs.append((c0, c1, c2, F.one))
            # Also explicitly include T^3 - T and T^3 - T + 1 (p=3 squarefree collision!)
            t3mt = (0, F.neg_t[F.one], 0, F.one)
            t3mtp1 = (F.one, F.neg_t[F.one], 0, F.one)
            test_cs.extend([t3mt, t3mtp1])
            seen = set()
            for C in test_cs:
                if C in seen:
                    continue
                seen.add(C)
                val = norm3 * sum(p_f_char(F, F.psi_canon, x, C) for x in xs3)
                fac = p_factor_monic(F, C)
                if all(e == 1 for _, e in fac):
                    mu = -1 if len(fac) % 2 == 1 else 1
                    err = abs(val - mu)
                    max_err = max(max_err, err)
                    sqf_tot += 1
                    if err < 1e-10:
                        sqf_ok += 1
                else:
                    pred = 1.0 + 0j
                    for pi_f, e_f in fac:
                        pred *= (neg_g ** (-e_f * (len(pi_f) - 1))) * exact_local_factor(F, g, len(pi_f) - 1, e_f)
                    err = abs(val - pred)
                    max_err = max(max_err, err)
                    nsqf_tot += 1
                    if err < 1e-10:
                        nsqf_ok += 1
            # Check H_{T^3 - T} == H_{T^3 - T + 1} collision!
            h_col1 = p_hankel(F, t3mt)
            h_col2 = p_hankel(F, t3mtp1)
            f9_col_ok = (h_col1 == h_col2) and p_is_sqf(F, t3mt) and p_is_sqf(F, t3mtp1)
            g_col = sum(
                p_f_char(F, F.psi_canon, x, t3mt) * p_f_char(F, F.psi_canon, x, t3mtp1).conjugate()
                for x in xs3
            ) / len(xs3)
            full_p_div_c = {
                "sqf": f"{sqf_ok}/{sqf_tot}",
                "nsqf": f"{nsqf_ok}/{nsqf_tot}",
                "max_err": max_err,
                "coprime_sqf_H_collision_T3_minus_T": {
                    "H_equal": f9_col_ok,
                    "gcd_deg": p_deg(p_gcd(F, t3mt, t3mtp1)),
                    "G_c": [round(g_col.real, 10), round(g_col.imag, 10)],
                },
            }
        # Also full V_3 for F_3, c=3 and V_5 for F_5, c=5 (C=T^5) done in caller
        out[F.name] = {"crt_local_cases": cases, "full_V3_p_div_c": full_p_div_c}
    return out


def audit_schur_compression(F: OddField, c: int, limit_pairs: int | None = None) -> dict:
    """Audit (F, F+1) Schur compression (dim 2c -> 2(c-w)) incl. det B = 0 frequency."""
    w = (c + 1) // 2
    monics = p_monics(F, c)
    ok = tot = det_b_zero = non_sqf_skipped = 0
    max_mu_err = 0
    # Wait: test ALL pairs where F and F+1 are squarefree (and also verify non-sqf!)
    nsqf_ok = nsqf_tot = 0
    checked = 0
    for f1 in monics:
        f2 = p_add(F, f1, (F.one,))
        if len(f2) - 1 != c:
            continue
        sqf1 = p_is_sqf(F, f1)
        sqf2 = p_is_sqf(F, f2)
        h1 = p_hankel(F, f1)
        h2 = p_hankel(F, f2)
        m = block_diag_pair(F, h2, h1)
        # Change basis: W = {(x, x) : x in V_w}, U = {(x, 0) : x in V_w}, R = {(e_k, 0), (0, e_k) : k >= w}
        # Build P of size 2c x 2c whose columns are the new basis vectors
        cols: list[list[int]] = []
        for k in range(w):
            v = [0] * (2 * c)
            v[k] = F.one
            v[c + k] = F.one
            cols.append(v)
        for k in range(w):
            v = [0] * (2 * c)
            v[k] = F.one
            cols.append(v)
        for k in range(w, c):
            v = [0] * (2 * c)
            v[k] = F.one
            cols.append(v)
        for k in range(w, c):
            v = [0] * (2 * c)
            v[c + k] = F.one
            cols.append(v)
        P = mat_transpose(cols)  # Wait: cols[j] as column j means entry (i, j) = cols[j][i]
        P_cols = [[cols[j][i] for j in range(2 * c)] for i in range(2 * c)]
        Pt = mat_transpose(P_cols)
        Mp = mat_mul(F, mat_mul(F, Pt, m), P_cols)
        # Verify upper-left w x w is identically zero
        for i in range(w):
            for j in range(w):
                assert Mp[i][j] == 0, f"W_diag not isotropic at {F.name}, c={c}"
        B = [Mp[i][w:2 * w] for i in range(w)]
        det_b = mat_det(F, B)
        if det_b == 0:
            if sqf1 and sqf2:
                det_b_zero += 1
            continue
        S = [Mp[i][:2 * w] for i in range(2 * w)]
        C_blk = [Mp[i][2 * w:] for i in range(2 * w)]
        F_blk = [Mp[i][2 * w:] for i in range(2 * w, 2 * c)]
        S_inv = mat_inv(F, S)
        assert S_inv is not None
        schur = mat_sub(F, F_blk, mat_mul(F, mat_mul(F, mat_transpose(C_blk), S_inv), C_blk))
        det_s = mat_det(F, schur)
        sign_cw = F.one if ((c + w) % 2 == 0) else F.neg_t[F.one]
        rhs = F.chi2[sign_cw] * F.chi2[det_s]
        lhs = p_mu(F, f1) * p_mu(F, f2)
        if sqf1 and sqf2:
            tot += 1
            if lhs == rhs:
                ok += 1
            else:
                max_mu_err = 1
        else:
            nsqf_tot += 1
            if lhs == rhs:
                nsqf_ok += 1
        checked += 1
        if limit_pairs is not None and checked >= limit_pairs:
            break
    return {
        "field": F.name,
        "c": c,
        "w": w,
        "dim_full": 2 * c,
        "dim_schur": 2 * (c - w),
        "sqf_pairs_ok": f"{ok}/{tot}",
        "det_B_zero_sqf_pairs": det_b_zero,
        "nsqf_pairs_ok": f"{nsqf_ok}/{nsqf_tot}",
        "max_mu_err": max_mu_err,
    }


def audit_s2r2_schur(F: OddField, n: int, u: int, x_deg: int, h_poly: tuple[int, ...]) -> dict:
    """Audit S2R-2 Schur compression: J C_i = lam M_i A + h, A = A_0 + J s."""
    c = n - u
    a_deg = n - x_deg
    w = (n // 2) + 1
    if w > c:
        return {"skipped": True, "reason": "w > c"}
    lam = F.one
    # Build deterministic sample of (J, M1, M2, A0) with M1 == M2 mod J, J C_i = lam M_i A0 + h
    ok = tot = det_hw_zero = non_deg_cancel_fail = 0
    max_iso_fail = 0
    # Find J monic of degree u coprime to h
    js = [J for J in p_monics(F, u) if len(p_gcd(F, J, h_poly)) == 1][:4]
    ms_all = [M for M in p_monics(F, x_deg) if len(p_gcd(F, M, h_poly)) == 1]
    a_all = p_monics(F, a_deg)
    for J in js:
        for M1 in ms_all[: min(8, len(ms_all))]:
            # Find A0 with lam * M1 * A0 + h == 0 mod J
            a0_found = None
            for A0 in a_all:
                num1 = p_add(F, p_mul(F, (lam,), p_mul(F, M1, A0)), h_poly)
                if not p_mod(F, num1, J):
                    a0_found = A0
                    break
            if a0_found is None:
                continue
            # Find M2 != M1 with M2 == M1 mod J
            m2_list = [M2 for M2 in ms_all if M2 != M1 and not p_mod(F, p_sub(F, M2, M1), J)][:3]
            for M2 in m2_list:
                num1 = p_add(F, p_mul(F, (lam,), p_mul(F, M1, a0_found)), h_poly)
                num2 = p_add(F, p_mul(F, (lam,), p_mul(F, M2, a0_found)), h_poly)
                C1, r1 = p_divmod(F, num1, J)
                C2, r2 = p_divmod(F, num2, J)
                assert not r1 and not r2
                if len(C1) - 1 != c or len(C2) - 1 != c:
                    continue
                if not (p_is_sqf(F, C1) and p_is_sqf(F, C2)):
                    continue
                Hw = p_diff_log_hankel(F, M2, M1, w)
                # Build M in basis W_diag = {(x, x) : x in V_w}, R = {(e_k, 0) : k>=w} U {(0, e_k) : k<c}
                h1 = p_hankel(F, C1)
                h2 = p_hankel(F, C2)
                m = block_diag_pair(F, h2, h1)
                cols: list[list[int]] = []
                for k in range(w):
                    v = [0] * (2 * c)
                    v[k] = F.one
                    v[c + k] = F.one
                    cols.append(v)
                for k in range(w, c):
                    v = [0] * (2 * c)
                    v[k] = F.one
                    cols.append(v)
                for k in range(c):
                    v = [0] * (2 * c)
                    v[c + k] = F.one
                    cols.append(v)
                P_cols = [[cols[j][i] for j in range(2 * c)] for i in range(2 * c)]
                Mp = mat_mul(F, mat_mul(F, mat_transpose(P_cols), m), P_cols)
                # Check upper-left w x w == Hw
                iso_ok = all(Mp[i][j] == Hw[i][j] for i in range(w) for j in range(w))
                if not iso_ok:
                    max_iso_fail += 1
                    continue
                det_hw = mat_det(F, Hw)
                if det_hw == 0:
                    det_hw_zero += 1
                    continue
                Hw_inv = mat_inv(F, Hw)
                assert Hw_inv is not None
                B = [Mp[i][w:] for i in range(w)]
                D = [Mp[i][w:] for i in range(w, 2 * c)]
                schur = mat_sub(F, D, mat_mul(F, mat_mul(F, mat_transpose(B), Hw_inv), B))
                det_s = mat_det(F, schur)
                sign_c = F.one if (c % 2 == 0) else F.neg_t[F.one]
                rhs = F.chi2[F.mul_t[sign_c][det_hw]] * F.chi2[det_s]
                lhs = p_mu(F, C1) * p_mu(F, C2)
                tot += 1
                if lhs == rhs:
                    ok += 1
                else:
                    non_deg_cancel_fail += 1
    return {
        "field": F.name,
        "n": n,
        "u": u,
        "c": c,
        "x_deg": x_deg,
        "h_deg": p_deg(h_poly),
        "w": w,
        "dim_full": 2 * c,
        "dim_schur": 2 * c - w,
        "ok": f"{ok}/{tot}",
        "det_Hw_zero": det_hw_zero,
        "iso_fail": max_iso_fail,
        "sign_fail": non_deg_cancel_fail,
    }


def audit_euler_trace_and_jacobi(F: OddField, c: int, twist: int = 1) -> dict:
    """Audit Euler-trace isotropy on V_{floor(c/2)} and Jacobi duality law."""
    psi = F.make_psi(twist)
    g = F.gauss_sum(psi)
    w = c // 2
    xs_w = p_eval_poly_list(F, w)
    xs_c = p_eval_poly_list(F, c)
    cs = p_monics(F, c)

    iso_ok = iso_tot = 0
    # Also test sharpness at deg = w (should fail when c >= 2)
    sharp_nonzero = 0
    for C in cs[: min(40, len(cs))]:
        for x in xs_w[: min(25, len(xs_w))]:
            iso_tot += 1
            if p_euler_tr(F, C, p_mul(F, x, x)) == 0:
                iso_ok += 1
        if w >= 1:
            xw = (0,) * w + (F.one,)  # T^w
            if p_euler_tr(F, C, p_mul(F, xw, xw)) != 0:
                sharp_nonzero += 1

    # Jacobi law: sum_{x in V_c} psi(tr_C(A x^2)) = g^c * chi2((-1)^{c(c-1)/2}) * (A/C)
    jac_ok = jac_tot = 0
    max_jac_err = 0.0
    sign_exp = (c * (c - 1) // 2) % 2
    sign_el = F.one if sign_exp == 0 else F.neg_t[F.one]
    pref = (g ** c) * F.chi2[sign_el]
    # Also test non-coprime failure and non-sqf failure!
    noncop_mismatch = 0
    nsqf_mismatch = 0
    a_samples = [(F.one,), (0, F.one), (F.one, F.one), (F.find_nonsquare(), F.one)]
    for C in cs[: min(30, len(cs))]:
        sqf = p_is_sqf(F, C)
        if sqf:
            # Test A = C' as well!
            for A in a_samples + [p_deriv(F, C)]:
                s = sum(psi[p_euler_tr(F, C, p_mul(F, A, p_mul(F, x, x)))] for x in xs_c)
                if len(p_gcd(F, A, C)) == 1:
                    rhs = pref * p_jacobi(F, A, C)
                    err = abs(s - rhs)
                    max_jac_err = max(max_jac_err, err)
                    jac_tot += 1
                    if err < 1e-9:
                        jac_ok += 1
                else:
                    if abs(s) > 1e-9:
                        noncop_mismatch += 1
        else:
            A = (F.one,)
            s = sum(psi[p_euler_tr(F, C, p_mul(F, A, p_mul(F, x, x)))] for x in xs_c)
            if abs(s) > 1e-9:
                nsqf_mismatch += 1

    return {
        "field": F.name,
        "c": c,
        "w_iso": w,
        "twist": F.elems[twist],
        "isotropy": f"{iso_ok}/{iso_tot}",
        "sharp_deg_w_nonzero": sharp_nonzero,
        "jacobi": f"{jac_ok}/{jac_tot}",
        "max_jacobi_err": max_jac_err,
        "noncop_nonzero_counterexamples": noncop_mismatch,
        "nsqf_nonzero_counterexamples": nsqf_mismatch,
    }


def audit_fourier_hankel_inverse(F: OddField, c: int, twist: int = 1) -> dict:
    psi = F.make_psi(twist)
    g = F.gauss_sum(psi)
    neg_g = -g
    xs = p_eval_poly_list(F, c)
    cs = [C for C in p_monics(F, c) if p_is_sqf(F, C)][: min(12, F.q ** c)]
    xis = xs[: min(10, len(xs))]

    ok = tot = 0
    max_err = 0.0
    inv_qc = 1.0 / (F.q ** c)
    for C in cs:
        h = p_hankel(F, C)
        h_inv = mat_inv(F, h)
        assert h_inv is not None
        mu_c = p_mu(F, C)
        pref = inv_qc * (neg_g ** c) * mu_c
        for xi in xis:
            xi_v = list(xi) + [0] * (c - len(xi))
            # LHS
            s = 0j
            for x in xs:
                xv = list(x) + [0] * (c - len(x))
                dot = 0
                for k in range(c):
                    dot = F.add_t[dot][F.mul_t[xi_v[k]][xv[k]]]
                arg = F.sub_t[p_tr_f(F, C, p_mul(F, x, x))][dot]
                s += psi[arg]
            lhs = inv_qc * s
            q_val = quad_form(F, h_inv, xi_v)
            neg_q4 = F.neg_t[F.mul_t[F.inv4][q_val]]
            rhs = pref * psi[neg_q4]
            err = abs(lhs - rhs)
            max_err = max(max_err, err)
            tot += 1
            if err < 1e-10:
                ok += 1
    return {
        "field": F.name,
        "c": c,
        "twist": F.elems[twist],
        "ok": f"{ok}/{tot}",
        "max_err": max_err,
    }


def audit_parseval_Gc(F: OddField, c: int, twist: int = 1, max_pairs_full: int = 400) -> dict:
    psi = F.make_psi(twist)
    xs = p_eval_poly_list(F, c)
    cs = p_monics(F, c)
    # Precompute f_x(C) table for fast evaluation
    m = len(cs)
    # Limit cs if huge (e.g. F_49 c=2 has 2401 monics!)
    if m > 90:
        # Take deterministic sample covering sqf, non-sqf, shared factors, and constants
        step = max(1, m // 40)
        sub_cs = cs[::step][:40]
        # Explicitly include T^c and (T-1)^c and T^{c-1}(T-1)
        sub_cs.append((0,) * c + (F.one,))
        t_m1 = (F.neg_t[F.one], F.one)
        sub_cs.append(p_pow(F, t_m1, c))
        if c >= 2:
            sub_cs.append(p_mul(F, (0,) * (c - 1) + (F.one,), t_m1))
        cs_used = list(dict.fromkeys(sub_cs))
    else:
        cs_used = cs

    # Precompute power sums / Hankel matrices
    h_map = {C: p_hankel(F, C) for C in cs_used}
    # Precompute f_x(C) vectors
    f_vecs: dict[tuple[int, ...], list[complex]] = {}
    for C in cs_used:
        h = h_map[C]
        vec = []
        for x in xs:
            xv = list(x) + [0] * (c - len(x))
            vec.append(psi[quad_form(F, h, xv)])
        f_vecs[C] = vec

    rk_ok = rk_tot = 0
    gcd_ok = gcd_tot = 0
    max_rk_err = max_gcd_err = 0.0
    non_sqf_gcd_ok = 0
    inv_qc = 1.0 / (F.q ** c)

    # Iterate pairs
    pair_cnt = 0
    for i, C1 in enumerate(cs_used):
        v1 = f_vecs[C1]
        h1 = h_map[C1]
        for j, C2 in enumerate(cs_used):
            if pair_cnt >= max_pairs_full and not (len(p_gcd(F, C1, C2)) - 1 >= (c + 1) // 2):
                continue
            pair_cnt += 1
            v2 = f_vecs[C2]
            g_val = sum(a * b.conjugate() for a, b in zip(v1, v2)) * inv_qc
            rk = mat_rank(F, mat_sub(F, h1, h_map[C2]))
            pred_abs = F.q ** (-rk / 2.0)
            err = abs(abs(g_val) - pred_abs)
            max_rk_err = max(max_rk_err, err)
            rk_tot += 1
            if err < 1e-10:
                rk_ok += 1

            D = p_gcd(F, C1, C2)
            gd = p_deg(D)
            if 2 * gd >= c:
                C1p = p_divmod(F, C1, D)[0]
                C2p = p_divmod(F, C2, D)[0]
                if p_is_sqf(F, C1p) and p_is_sqf(F, C2p):
                    dp = c - gd
                    pred_g = (F.q ** (-dp)) * p_mu(F, C1p) * p_mu(F, C2p)
                    g_err = abs(g_val - pred_g)
                    max_gcd_err = max(max_gcd_err, g_err)
                    gcd_tot += 1
                    if g_err < 1e-10:
                        gcd_ok += 1
                        if not p_is_sqf(F, D):
                            non_sqf_gcd_ok += 1
            if pair_cnt >= max_pairs_full * 2:
                break
        if pair_cnt >= max_pairs_full * 2:
            break

    return {
        "field": F.name,
        "c": c,
        "twist": F.elems[twist],
        "rank_law": f"{rk_ok}/{rk_tot}",
        "max_rank_err": max_rk_err,
        "gcd_law": f"{gcd_ok}/{gcd_tot}",
        "max_gcd_err": max_gcd_err,
        "non_sqf_gcd_verified_cases": non_sqf_gcd_ok,
    }


def audit_L_functional_eq(F: OddField, twist: int = 1) -> dict:
    """Audit S_m(f_x) FE for p nmid deg x AND deg collapse when p | deg x."""
    psi = F.make_psi(twist)
    tests = []
    # x = T, T^2 + T, and T^p (where p | deg x!)
    x_list = [(0, F.one), (0, F.one, F.one)]
    if F.p <= 5:
        x_list.append((0,) * F.p + (F.one,))
    if F.p == 3:
        x_list.append((0, 0, F.one, F.one))  # T^3 + T^2: deg=3 (3|deg), reduced deg=5 -> D=4
    max_fe_err = 0.0
    for x in x_list:
        dx = p_deg(x)
        max_m = 4 if F.q <= 9 else 3
        if F.q == 25:
            max_m = 2
        if F.q == 49:
            max_m = 2
        s_vals = []
        for m in range(max_m + 1):
            if F.q ** m > 6561:
                break
            ms = p_monics(F, m)
            s_m = sum(p_f_char(F, psi, x, fm) for fm in ms)
            s_vals.append(s_m)
        fe_err = None
        if dx >= 1 and (dx % F.p != 0):
            D = 2 * dx - 1
            if D < len(s_vals):
                eps = s_vals[D] / (F.q ** (D / 2.0))
                errs = [
                    abs(s_vals[m] - eps * (F.q ** (m - D / 2.0)) * s_vals[D - m].conjugate())
                    for m in range(D + 1)
                ]
                fe_err = max(errs)
                max_fe_err = max(max_fe_err, fe_err)
        tests.append({
            "x_deg": dx,
            "p_div_xdeg": (dx % F.p == 0),
            "S_abs": [round(abs(v), 6) for v in s_vals],
            "fe_err": fe_err,
        })
    return {"field": F.name, "twist": F.elems[twist], "max_fe_err": max_fe_err, "cases": tests}


def audit_operator_norm_U(F: OddField, c: int) -> dict:
    """Compute ||U||_{2->2} for U(x, F) = q^{-c/2} f_x(F) via deterministic power iteration."""
    xs = p_eval_poly_list(F, c)
    cs = p_monics(F, c)
    N = len(cs)
    scale = 1.0 / math.sqrt(N)
    # Build matrix rows
    rows = [[F.psi_canon[p_tr_f(F, C, p_mul(F, x, x))] * scale for C in cs] for x in xs]
    # Power iteration on U^* U with deterministic seed v0 (constant + ramp)
    v = [complex(math.cos(0.37 * j), math.sin(0.53 * j)) for j in range(N)]
    nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
    v = [z / nrm for z in v]

    sigma_prev = 0.0
    for it in range(120):
        # w = U v
        w = [sum(row[j] * v[j] for j in range(N)) for row in rows]
        sigma = math.sqrt(sum(abs(z) ** 2 for z in w))
        # v_new = U^* w
        v_new = [0j] * N
        for i in range(N):
            wi = w[i]
            row = rows[i]
            for j in range(N):
                v_new[j] += row[j].conjugate() * wi
        nrm2 = math.sqrt(sum(abs(z) ** 2 for z in v_new))
        v = [z / nrm2 for z in v_new]
        if abs(sigma - sigma_prev) < 1e-11:
            break
        sigma_prev = sigma

    # Also test constant-row lower bound sqrt(q) explicitly
    const_vec = [1.0 / math.sqrt(N)] * N
    wc = [sum(row[j] * const_vec[j] for j in range(N)) for row in rows]
    const_lb = math.sqrt(sum(abs(z) ** 2 for z in wc))

    return {
        "field": F.name,
        "c": c,
        "N_qc": N,
        "op_norm_U": round(sigma, 10),
        "sqrt_q": round(math.sqrt(F.q), 10),
        "const_row_lb": round(const_lb, 10),
        "ratio_to_sqrt_qc": round(sigma / math.sqrt(N), 10),
        "p_div_c": (c % F.p == 0),
        "iters": it + 1,
    }


def main() -> None:
    t0 = time.time()

    # Construct fields from scratch
    F3 = OddField(3, (0, 1), "F_3")
    F5 = OddField(5, (0, 1), "F_5")
    F7 = OddField(7, (0, 1), "F_7")
    # F_9 = F_3[u]/(u^2 + 1) (irred since -1 is non-square mod 3)
    F9 = OddField(3, (1, 0, 1), "F_9")
    # F_25 = F_5[u]/(u^2 - 2) (irred since 2 is non-square mod 5)
    F25 = OddField(5, (3, 0, 1), "F_25")
    # F_49 = F_7[u]/(u^2 + 1) (irred since -1 is non-square mod 7)
    F49 = OddField(7, (1, 0, 1), "F_49")

    nonprime = [F9, F25, F49]
    all_fields = [F3, F5, F7] + nonprime

    results: dict = {
        "author": "nap",
        "suite": "s14_2_as_gauss_hostile_audit",
        "fields": [F.name for F in all_fields],
    }

    # 1. Gauss sum & Hasse-Davenport
    results["gauss_sum_and_hd"] = audit_gauss_sum_and_hd(all_fields)

    # 2. AS-Gauss full V_c tests (canon AND non-Fp twisted psi!)
    as_full = []
    as_full.append(audit_as_gauss_full(F3, 3, twist=F3.one))
    as_full.append(audit_as_gauss_full(F5, 2, twist=F5.one))
    as_full.append(audit_as_gauss_full(F7, 2, twist=F7.one))
    for F in nonprime:
        as_full.append(audit_as_gauss_full(F, 2, twist=F.one))
        non_fp = F.find_non_fp()
        as_full.append(audit_as_gauss_full(F, 1, twist=non_fp))
        # Also test non-square twist in F_p^* (should keep frob_p == 100%!)
        # For F_9: 2 in F_3^* is a SQUARE in F_9^* (since (u)^2 = -1 = 2)! Test twist=2!
        as_full.append(audit_as_gauss_full(F, 1, twist=F.from_int_t[2]))
    results["as_gauss_full"] = as_full

    # 3. p | e and p | c explicit tests
    p_div_res = audit_p_div_e_and_p_div_c(nonprime)
    # Also full V_5 check on F_5 for C = T^5 (3125 vectors)
    xs5 = p_eval_poly_list(F5, 5)
    g5 = F5.gauss_sum(F5.psi_canon)
    s_t5 = sum(p_f_char(F5, F5.psi_canon, x, (0, 0, 0, 0, 0, F5.one)) for x in xs5)
    norm_t5 = ((-g5) ** (-5)) * s_t5
    p_div_res["F_5_full_V5_C_T5"] = {
        "sum_err_vs_q5": abs(s_t5 - (5 ** 5)),
        "normed_abs": round(abs(norm_t5), 6),
        "expected_abs_q5_half": round(5 ** 2.5, 6),
    }
    # Also check F_5 coprime sqf H-collision T^5 - T vs T^5 - T + 1
    f5_c1 = (0, F5.neg_t[F5.one], 0, 0, 0, F5.one)
    f5_c2 = (F5.one, F5.neg_t[F5.one], 0, 0, 0, F5.one)
    p_div_res["F_5_coprime_sqf_H_collision"] = {
        "sqf1": p_is_sqf(F5, f5_c1),
        "sqf2": p_is_sqf(F5, f5_c2),
        "gcd_deg": p_deg(p_gcd(F5, f5_c1, f5_c2)),
        "H_equal": (p_hankel(F5, f5_c1) == p_hankel(F5, f5_c2)),
    }
    results["p_div_e_and_p_div_c"] = p_div_res

    # 4. Schur compression: (F, F+1) and S2R-2
    schur_fp1 = [
        audit_schur_compression(F3, 3),
        audit_schur_compression(F5, 3),
        audit_schur_compression(F5, 4, limit_pairs=80),
        audit_schur_compression(F7, 3, limit_pairs=80),
        audit_schur_compression(F9, 3, limit_pairs=80),
        audit_schur_compression(F9, 2),
        audit_schur_compression(F25, 2, limit_pairs=120),
        audit_schur_compression(F49, 2, limit_pairs=120),
    ]
    results["schur_F_Fplus1"] = schur_fp1

    s2r2_res = [
        audit_s2r2_schur(F5, 7, 2, 3, (F5.one,)),
        audit_s2r2_schur(F5, 6, 2, 3, (F5.one,)),
        audit_s2r2_schur(F5, 6, 2, 3, (F5.from_int_t[2],)),  # constant h != 1
        audit_s2r2_schur(F5, 6, 2, 3, (F5.one, F5.one)),  # deg h = 1 (test hypothesis!)
        audit_s2r2_schur(F7, 6, 2, 3, (F7.one,)),
        audit_s2r2_schur(F9, 6, 2, 3, (F9.one,)),
        audit_s2r2_schur(F9, 5, 2, 2, (F9.one,)),
        audit_s2r2_schur(F25, 5, 2, 2, (F25.one,)),
    ]
    results["schur_S2R2"] = s2r2_res

    # 5. Euler-trace isotropy & Jacobi duality
    euler_res = [
        audit_euler_trace_and_jacobi(F9, 2, twist=F9.one),
        audit_euler_trace_and_jacobi(F9, 3, twist=F9.one),
        audit_euler_trace_and_jacobi(F9, 2, twist=F9.find_nonsquare()),
        audit_euler_trace_and_jacobi(F25, 2, twist=F25.one),
        audit_euler_trace_and_jacobi(F49, 2, twist=F49.one),
    ]
    results["euler_trace_and_jacobi"] = euler_res

    # 6. Fourier-Hankel inverse
    fh_res = [
        audit_fourier_hankel_inverse(F9, 2, twist=F9.one),
        audit_fourier_hankel_inverse(F9, 3, twist=F9.one),
        audit_fourier_hankel_inverse(F9, 2, twist=F9.find_non_fp()),
        audit_fourier_hankel_inverse(F25, 2, twist=F25.one),
        audit_fourier_hankel_inverse(F49, 2, twist=F49.one),
    ]
    results["fourier_hankel_inverse"] = fh_res

    # 7. Parseval kernel G_c(C_1, C_2)
    gc_res = [
        audit_parseval_Gc(F9, 2, twist=F9.one, max_pairs_full=400),
        audit_parseval_Gc(F9, 2, twist=F9.find_non_fp(), max_pairs_full=200),
        audit_parseval_Gc(F9, 3, twist=F9.one, max_pairs_full=200),
        audit_parseval_Gc(F25, 2, twist=F25.one, max_pairs_full=250),
        audit_parseval_Gc(F49, 2, twist=F49.one, max_pairs_full=200),
    ]
    results["parseval_Gc"] = gc_res

    # 8. L(z, f_x) functional equation & p | deg x collapse
    fe_res = [
        audit_L_functional_eq(F3, twist=F3.one),
        audit_L_functional_eq(F5, twist=F5.one),
        audit_L_functional_eq(F9, twist=F9.one),
        audit_L_functional_eq(F9, twist=F9.find_non_fp()),
        audit_L_functional_eq(F25, twist=F25.one),
        audit_L_functional_eq(F49, twist=F49.one),
    ]
    results["L_functional_eq"] = fe_res

    # 9. Operator norm ||U||_{2->2}
    op_res = [
        audit_operator_norm_U(F3, 3),
        audit_operator_norm_U(F5, 2),
        audit_operator_norm_U(F9, 2),
        audit_operator_norm_U(F9, 3),
    ]
    results["operator_norm_U"] = op_res

    # Summary checks
    elapsed = round(time.time() - t0, 3)
    results["elapsed_sec"] = elapsed

    # Print compact executive summary
    print(f"Elapsed: {elapsed}s")
    print(f"Gauss/HD max_err: {results['gauss_sum_and_hd']['max_err']:.3e}")
    print("--- AS-Gauss full ---")
    for r in as_full:
        print(
            f"  {r['field']} tw={r['twist']}: sqf={r['sqf']} (err={r['max_sqf_err']:.1e}) "
            f"nsqf={r['nsqf']} (err={r['max_nsqf_err']:.1e}, max_abs={r['max_nsqf_abs']}) "
            f"mult={r['mult']} frob_p={r['frob_p']} frob_q={r['frob_q']} frob_tw={r['frob_twist_exact']}"
        )
    print("--- Schur (F, F+1) ---")
    for r in schur_fp1:
        print(
            f"  {r['field']} c={r['c']} w={r['w']} ({r['dim_full']}->{r['dim_schur']}): "
            f"sqf={r['sqf_pairs_ok']} detB0={r['det_B_zero_sqf_pairs']} nsqf={r['nsqf_pairs_ok']}"
        )
    print("--- Schur S2R-2 ---")
    for r in s2r2_res:
        print(f"  {r}")
    print("--- Euler/Jacobi ---")
    for r in euler_res:
        print(f"  {r}")
    print("--- Fourier-Hankel ---")
    for r in fh_res:
        print(f"  {r}")
    print("--- Parseval G_c ---")
    for r in gc_res:
        print(f"  {r}")
    print("--- Op Norm U ---")
    for r in op_res:
        print(f"  {r}")
    print("--- p|e and p|c F_9 V3 ---")
    print(f"  {p_div_res['F_9']['full_V3_p_div_c']}")
    print(f"  F_5 V5 T^5: {p_div_res['F_5_full_V5_C_T5']}")
    print(f"  F_5 H-col: {p_div_res['F_5_coprime_sqf_H_collision']}")

    out_path = Path(__file__).resolve().parent.parent / "results" / "s14_2_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {out_path.name}")


if __name__ == "__main__":
    main()
