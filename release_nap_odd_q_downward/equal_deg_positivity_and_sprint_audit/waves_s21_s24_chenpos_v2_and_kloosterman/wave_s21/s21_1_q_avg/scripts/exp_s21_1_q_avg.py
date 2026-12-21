#!/usr/bin/env python3
"""Wave S21-1: Q-averaged Frobenius-fiber analysis over F_5[T] and F_7[T].

Attacks S_2(n) = sum_{Q in I_{n-1}} Sigma(Q) on the non-Theorem-1 sector
Q_0 = P_1 * R (deg P_1 = d_1 in [0.40n, n-1]) via:
  - Angle A: Bilinear (P_1, R, G) dispersion / reciprocity / fixed-R vs fixed-P_1
  - Angle B: Full Q-averaged moments M_{2k}(n), H-decomposition, Kloosterman dual T(xi)
  - Angle C: Hybrid q-VdC on smooth R + P_1-averaging
  - Rigidity audit: Exact distribution of tilde_r_0(Q) mod P_1
  - Gate-1 adversaries: A2_CHAR_REAL, A2_CHAR_COMPLEX, PARITY_LIOUVILLE, SELBERG_EVEN, ZERO_SHIFT

Author: nap
Pure Python 3 stdlib, deterministic seeds, UTF-8 no-BOM + LF, Zero-PII, relative paths only.
"""

from __future__ import annotations

import cmath
import json
import math
import pathlib
import random
import time
from collections import Counter, defaultdict


# ==============================================================================
# Polynomial arithmetic over F_p[T] (lists of ints mod p, low-to-high, trimmed)
# ==============================================================================

def p_trim(a: list[int], p: int) -> list[int]:
    out = [x % p for x in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_deg(a: list[int]) -> int:
    return -1 if (len(a) == 1 and a[0] == 0) else (len(a) - 1)


def p_is_zero(a: list[int]) -> bool:
    return len(a) == 1 and a[0] == 0


def p_add(a: list[int], b: list[int], p: int) -> list[int]:
    la, lb = len(a), len(b)
    m = la if la >= lb else lb
    out = [0] * m
    for i in range(m):
        v = (a[i] if i < la else 0) + (b[i] if i < lb else 0)
        out[i] = v % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    la, lb = len(a), len(b)
    m = la if la >= lb else lb
    out = [0] * m
    for i in range(m):
        v = (a[i] if i < la else 0) - (b[i] if i < lb else 0)
        out[i] = v % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if p_is_zero(a) or p_is_zero(b):
        return [0]
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    r = [x % p for x in r]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def p_scale(a: list[int], c: int, p: int) -> list[int]:
    c %= p
    if c == 0 or p_is_zero(a):
        return [0]
    return [(x * c) % p for x in a]


def p_monic(a: list[int], p: int) -> list[int]:
    if p_is_zero(a):
        return [0]
    if a[-1] == 1:
        return a[:]
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]


def p_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    r = a[:]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    db = len(b) - 1
    if db == 0 and b[0] == 0:
        raise ZeroDivisionError("poly div by zero")
    inv_lc = 1 if b[-1] == 1 else pow(b[-1], p - 2, p)
    dr = len(r) - 1
    if dr < db or (dr == 0 and r[0] == 0):
        return [0], r
    q = [0] * (dr - db + 1)
    while dr >= db and not (dr == 0 and r[0] == 0):
        d = dr - db
        c = (r[dr] * inv_lc) % p
        q[d] = c
        if c:
            for i in range(db + 1):
                r[d + i] = (r[d + i] - c * b[i]) % p
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        dr = len(r) - 1
    return q, r


def p_mod(a: list[int], b: list[int], p: int) -> list[int]:
    r = a[:]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    db = len(b) - 1
    inv_lc = 1 if b[-1] == 1 else pow(b[-1], p - 2, p)
    dr = len(r) - 1
    while dr >= db and not (dr == 0 and r[0] == 0):
        d = dr - db
        c = (r[dr] * inv_lc) % p
        if c:
            for i in range(db + 1):
                r[d + i] = (r[d + i] - c * b[i]) % p
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        dr = len(r) - 1
    return r


def p_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = p_trim(a, p), p_trim(b, p)
    while not p_is_zero(b):
        a, b = b, p_mod(a, b, p)
    return p_monic(a, p)


def p_xgcd(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int], list[int]]:
    old_r, r = p_trim(a, p), p_trim(b, p)
    old_s, s = [1], [0]
    old_t, t = [0], [1]
    while not p_is_zero(r):
        q, rem = p_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, p_sub(old_s, p_mul(q, s, p), p)
        old_t, t = t, p_sub(old_t, p_mul(q, t, p), p)
    if p_is_zero(old_r):
        return [0], [0], [0]
    inv = pow(old_r[-1], p - 2, p)
    return p_scale(old_r, inv, p), p_scale(old_s, inv, p), p_scale(old_t, inv, p)


def p_invmod(a: list[int], mod: list[int], p: int) -> list[int]:
    g, s, _ = p_xgcd(a, mod, p)
    if g != [1]:
        raise ZeroDivisionError("poly not invertible mod M")
    return p_mod(s, mod, p)


def p_deriv(a: list[int], p: int) -> list[int]:
    if len(a) <= 1:
        return [0]
    return p_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def p_antideriv_zero_p(Q: list[int], n: int, p: int) -> list[int]:
    """Canonical zero-p-power antiderivative I(Q) with leading term T^n."""
    out = [0] * (n + 1)
    out[n] = 1
    for j, c in enumerate(Q):
        if c and (j + 1) % p != 0:
            out[j + 1] = (c * pow(j + 1, p - 2, p)) % p
    return p_trim(out, p)


def p_powmod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = p_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = p_mod(p_mul(res, b, p), mod, p)
        b = p_mod(p_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def p_pow5(a: list[int], p: int) -> list[int]:
    """In F_p[T], a(T)^p = a(T^p) identically."""
    if p_is_zero(a):
        return [0]
    out = [0] * ((len(a) - 1) * p + 1)
    for i, c in enumerate(a):
        out[i * p] = c
    return out


def p_eval(a: list[int], x: int, p: int) -> int:
    v = 0
    for c in reversed(a):
        v = (v * x + c) % p
    return v


def chi2_fp(x: int, p: int) -> int:
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def p_jacobi(a: list[int], b: list[int], p: int) -> int:
    """Quadratic residue symbol (a / b) in F_p[T], b monic non-constant (or 1)."""
    b = p_trim(b, p)
    if b == [1]:
        return 1
    a = p_mod(a, b, p)
    sign = 1
    half_pm1 = (p - 1) // 2
    while True:
        db = len(b) - 1
        if db == 0:
            return sign
        if p_is_zero(a):
            return 0
        da = len(a) - 1
        lc_a = a[-1]
        if lc_a != 1:
            if db & 1:
                if pow(lc_a, half_pm1, p) != 1:
                    sign = -sign
            inv = pow(lc_a, p - 2, p)
            a = [(x * inv) % p for x in a]
        if da == 0:
            return sign
        if (half_pm1 & 1) and (da & 1) and (db & 1):
            sign = -sign
        a, b = p_mod(b, a, p), a


def p_res_inf(a: list[int], b: list[int], p: int) -> int:
    """[T^{-1}] (a(T) / b(T)) for monic b of degree d >= 1."""
    r = p_mod(a, b, p)
    db = len(b) - 1
    if len(r) - 1 == db - 1:
        return r[-1]
    return 0


def p_resultant(a: list[int], b: list[int], p: int) -> int:
    """Exact resultant Res(a, b) in F_p."""
    a, b = p_trim(a, p), p_trim(b, p)
    res = 1
    while True:
        da, db = p_deg(a), p_deg(b)
        if da < 0 or db < 0:
            return 0
        if db == 0:
            return (res * pow(b[0], da, p)) % p
        if da == 0:
            return (res * pow(a[0], db, p)) % p
        _, r = p_divmod(a, b, p)
        if p_is_zero(r):
            return 0
        dr = p_deg(r)
        if (da * db) & 1:
            res = (-res) % p
        res = (res * pow(b[-1], da - dr, p)) % p
        a, b = b, r


def p_disc(f: list[int], p: int) -> int:
    """Exact Disc(f) for monic f of degree n."""
    n = p_deg(f)
    fp = p_deriv(f, p)
    if p_is_zero(fp):
        return 0
    s = -1 if ((n * (n - 1)) // 2) & 1 else 1
    return (s * p_resultant(f, fp, p)) % p


def p_is_irred(f: list[int], p: int) -> bool:
    """Rabin irreducibility test for monic f in F_p[T]."""
    d = p_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    x_poly = [0, 1]
    # Check x^{p^k} - x for k = 1 .. d//2
    h = x_poly
    for k in range(1, d // 2 + 1):
        h = p_powmod(h, p, f, p)
        diff = p_sub(h, x_poly, p)
        if p_gcd(diff, f, p) != [1]:
            return False
    # Check x^{p^d} == x mod f
    for k in range(d // 2 + 1, d + 1):
        h = p_powmod(h, p, f, p)
    return h == x_poly


def p_factor_monic(f: list[int], p: int, rng: random.Random) -> list[tuple[list[int], int]]:
    """Deterministic Cantor-Zassenhaus factorization of monic f over F_p[T]."""
    f = p_monic(f, p)
    d = p_deg(f)
    if d <= 0:
        return []
    factors: list[tuple[list[int], int]] = []

    # Squarefree decomposition (Yun / char-p)
    def sqf_decomp(g: list[int]) -> list[tuple[list[int], int]]:
        out: list[tuple[list[int], int]] = []
        c = p_gcd(g, p_deriv(g, p), p)
        w = p_divmod(g, c, p)[0]
        i = 1
        while w != [1]:
            y = p_gcd(w, c, p)
            z = p_divmod(w, y, p)[0]
            if p_deg(z) > 0:
                out.append((z, i))
            w = y
            c = p_divmod(c, y, p)[0]
            i += 1
        if c != [1]:
            # c is a p-th power
            root = [0] * (p_deg(c) // p + 1)
            for idx in range(0, len(c), p):
                root[idx // p] = c[idx]
            for h, e in sqf_decomp(p_monic(root, p)):
                out.append((h, e * p))
        return out

    def edf(g: list[int], deg_irred: int) -> list[list[int]]:
        if p_deg(g) == deg_irred:
            return [g]
        q_exp = (pow(p, deg_irred) - 1) // 2
        while True:
            a = [rng.randrange(p) for _ in range(p_deg(g))]
            a = p_trim(a, p)
            if p_deg(a) <= 0:
                continue
            g1 = p_gcd(a, g, p)
            if 0 < p_deg(g1) < p_deg(g):
                return edf(g1, deg_irred) + edf(p_divmod(g, g1, p)[0], deg_irred)
            b = p_sub(p_powmod(a, q_exp, g, p), [1], p)
            g2 = p_gcd(b, g, p)
            if 0 < p_deg(g2) < p_deg(g):
                return edf(g2, deg_irred) + edf(p_divmod(g, g2, p)[0], deg_irred)

    for sqf, mult in sqf_decomp(f):
        # Distinct-degree factorization
        curr = sqf
        h = [0, 1]
        k = 1
        while p_deg(curr) >= 2 * k:
            h = p_powmod(h, p, curr, p)
            g = p_gcd(p_sub(h, [0, 1], p), curr, p)
            if p_deg(g) > 0:
                for ir in edf(g, k):
                    factors.append((p_monic(ir, p), mult))
                curr = p_divmod(curr, g, p)[0]
                h = p_mod(h, curr, p)
            k += 1
        if p_deg(curr) > 0:
            factors.append((p_monic(curr, p), mult))

    merged: dict[tuple[int, ...], int] = {}
    for ir, e in factors:
        key = tuple(ir)
        merged[key] = merged.get(key, 0) + e
    return sorted(((list(k), v) for k, v in merged.items()), key=lambda x: (len(x[0]), x[0]))


def p_mu_from_factors(factors: list[tuple[list[int], int]]) -> int:
    omega = 0
    for _, e in factors:
        if e >= 2:
            return 0
        omega += 1
    return -1 if (omega & 1) else 1


def p_mu(f: list[int], p: int) -> int:
    """Exact Mobius mu(f) for monic f via Stickelberger-Pellet."""
    d = p_disc(f, p)
    if d == 0:
        return 0
    s = -1 if (p_deg(f) & 1) else 1
    return s * chi2_fp(d, p)


def p_big_omega(f: list[int], p: int, rng: random.Random) -> int:
    return sum(e for _, e in p_factor_monic(f, p, rng))


def p_crt(pairs: list[tuple[list[int], list[int]]], p: int) -> list[int]:
    """CRT: find r mod prod(m_i) with r == a_i mod m_i."""
    res = [0]
    mod = [1]
    for a, m in pairs:
        if mod == [1]:
            res = p_mod(a, m, p)
            mod = m[:]
            continue
        inv_mod = p_invmod(mod, m, p)
        diff = p_mod(p_sub(a, res, p), m, p)
        t = p_mod(p_mul(diff, inv_mod, p), m, p)
        res = p_add(res, p_mul(mod, t, p), p)
        mod = p_mul(mod, m, p)
    return res


def p_poly_from_int(idx: int, length: int, p: int) -> list[int]:
    a = [0] * length
    for i in range(length):
        idx, rem = divmod(idx, p)
        a[i] = rem
    return a


def p_poly_to_int(a: list[int], p: int) -> int:
    v = 0
    for c in reversed(a):
        v = v * p + c
    return v


def all_V(dim: int, p: int) -> list[list[int]]:
    return [p_trim(p_poly_from_int(i, dim, p), p) for i in range(p ** dim)]


def all_I_monic(n: int, p: int) -> list[list[int]]:
    """All monic Q_0 of degree n-1 such that c*Q_0 in I_{n-1} (q_{pj+p-1} = 0)."""
    assert n % p != 0
    free_idx = [j for j in range(n - 1) if (j + 1) % p != 0]
    out: list[list[int]] = []
    for k in range(p ** len(free_idx)):
        q = [0] * n
        q[n - 1] = 1
        tmp = k
        for j in free_idx:
            tmp, rem = divmod(tmp, p)
            q[j] = rem
        out.append(q)
    return out


def random_I_monic(n: int, p: int, rng: random.Random) -> list[int]:
    free_idx = [j for j in range(n - 1) if (j + 1) % p != 0]
    q = [0] * n
    q[n - 1] = 1
    for j in free_idx:
        q[j] = rng.randrange(p)
    return q


def build_frob_data(q0: list[int], n: int, p: int, rng: random.Random) -> dict:
    """Compute exact factorization, odd/even parts, and tilde_r_0(Q) mod rad(Q_0)."""
    c = n % p
    Q = p_scale(q0, c, p)
    I_Q = p_antideriv_zero_p(Q, n, p)
    facs = p_factor_monic(q0, p, rng)
    odd_part = [1]
    even_rad = [1]
    rad_part = [1]
    crt_pairs: list[tuple[list[int], list[int]]] = []
    max_odd_deg = 0
    max_any_deg = 0
    for P, e in facs:
        dp = p_deg(P)
        if dp > max_any_deg:
            max_any_deg = dp
        rad_part = p_mul(rad_part, P, p)
        if e & 1:
            odd_part = p_mul(odd_part, P, p)
            if dp > max_odd_deg:
                max_odd_deg = dp
        else:
            even_rad = p_mul(even_rad, P, p)
        rp = p_powmod(I_Q, pow(p, dp - 1), P, p)
        crt_pairs.append((rp, P))
    r0 = p_crt(crt_pairs, p) if crt_pairs else [0]
    return {
        "q0": q0,
        "Q": Q,
        "I_Q": I_Q,
        "facs": facs,
        "odd_part": odd_part,
        "even_rad": even_rad,
        "rad_part": rad_part,
        "r0": r0,
        "sqf": all(e == 1 for _, e in facs),
        "max_odd_deg": max_odd_deg,
        "max_any_deg": max_any_deg,
        "is_prime": len(facs) == 1 and facs[0][1] == 1,
    }


def is_thm1_covered(facs: list[tuple[list[int], int]], kv: int) -> bool:
    """Finite-n exact Theorem 1 criterion for G in V_{kv}:
    peel all odd-mult primes with deg <= kv-1, leaving rem deg < 2*kv.
    """
    rem_deg = 0
    for P, e in facs:
        if e & 1:
            dp = p_deg(P)
            if dp >= kv:
                rem_deg += dp
    return rem_deg < 2 * kv


def sigma_from_data(fd: dict, V: list[list[int]], p: int, r_override: list[int] | None = None) -> int:
    odd_part = fd["odd_part"]
    even_rad = fd["even_rad"]
    r0 = fd["r0"] if r_override is None else r_override
    has_even = even_rad != [1]
    has_odd = odd_part != [1]
    s = 0
    for G in V:
        x = p_add(r0, G, p)
        x1 = p_add(x, [1], p)
        if has_even:
            if p_gcd(x, even_rad, p) != [1] or p_gcd(x1, even_rad, p) != [1]:
                continue
        if has_odd:
            prod = p_mul(x, x1, p)
            s += p_jacobi(prod, odd_part, p)
        else:
            s += 1
    return s


def linear_solve_affine_R(P1: list[int], n: int, p: int) -> tuple[list[int], list[list[int]]]:
    """Parametrize all monic R of deg d_R = n-1-d_1 such that [T^{pj+p-1}](P1*R) = 0."""
    d1 = p_deg(P1)
    dR = n - 1 - d1
    # Unknowns: r_0, ..., r_{dR-1}; r_{dR} = 1 fixed
    eq_rows = [k for k in range(n - 1) if (k + 1) % p == 0]
    m_eq = len(eq_rows)
    mat: list[list[int]] = []
    for k in eq_rows:
        row = [0] * (dR + 1)
        for j in range(dR):
            idx = k - j
            if 0 <= idx <= d1:
                row[j] = P1[idx]
        # RHS = - [T^k](P1 * T^{dR})
        idx_rhs = k - dR
        rhs = (-P1[idx_rhs]) % p if 0 <= idx_rhs <= d1 else 0
        row[dR] = rhs
        mat.append(row)
    return rref_affine_solutions(mat, dR, p)


def linear_solve_affine_P1(R: list[int], n: int, p: int) -> tuple[list[int], list[list[int]]]:
    """Parametrize all monic P1 of deg d1 = n-1-dR such that [T^{pj+p-1}](P1*R) = 0."""
    dR = p_deg(R)
    d1 = n - 1 - dR
    eq_rows = [k for k in range(n - 1) if (k + 1) % p == 0]
    mat: list[list[int]] = []
    for k in eq_rows:
        row = [0] * (d1 + 1)
        for j in range(d1):
            idx = k - j
            if 0 <= idx <= dR:
                row[j] = R[idx]
        idx_rhs = k - d1
        rhs = (-R[idx_rhs]) % p if 0 <= idx_rhs <= dR else 0
        row[d1] = rhs
        mat.append(row)
    return rref_affine_solutions(mat, d1, p)


def rref_affine_solutions(mat: list[list[int]], nvars: int, p: int) -> tuple[list[int], list[list[int]]]:
    """Return (particular_poly_monic, basis_vectors_for_nullspace)."""
    m = len(mat)
    A = [row[:] for row in mat]
    piv_cols: list[int] = []
    r = 0
    for c in range(nvars):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(nvars + 1)]
        piv_cols.append(c)
        r += 1
    for i in range(r, m):
        if A[i][nvars] != 0:
            return [], []  # inconsistent
    x0 = [0] * (nvars + 1)
    x0[nvars] = 1  # monic
    for i, c in enumerate(piv_cols):
        x0[c] = A[i][nvars]
    piv_set = set(piv_cols)
    basis: list[list[int]] = []
    for fcol in range(nvars):
        if fcol not in piv_set:
            v = [0] * (nvars + 1)
            v[fcol] = 1
            for i, c in enumerate(piv_cols):
                v[c] = (-A[i][fcol]) % p
            basis.append(v)
    return x0, basis


def gf_rank(vecs: list[list[int]], width: int, p: int) -> int:
    rows: list[list[int]] = []
    for v in vecs:
        row = v + [0] * (width - len(v))
        for pv in rows:
            # find leading nonzero
            lead = -1
            for j in range(width):
                if pv[j]:
                    lead = j
                    break
            if lead >= 0 and row[lead]:
                fac = row[lead]
                row = [(row[j] - fac * pv[j]) % p for j in range(width)]
        for j in range(width):
            if row[j]:
                inv = pow(row[j], p - 2, p)
                row = [(x * inv) % p for x in row]
                rows.append(row)
                break
    return len(rows)


def power_iteration_op_norm(M: list[list[float]], iters: int = 40) -> float:
    rows = len(M)
    cols = len(M[0])
    v = [1.0 / math.sqrt(cols)] * cols
    # Break symmetry deterministically
    for j in range(cols):
        v[j] = math.cos(j + 1.0)
    nrm = math.sqrt(sum(x * x for x in v))
    v = [x / nrm for x in v]
    s = 0.0
    for _ in range(iters):
        u = [sum(M[i][j] * v[j] for j in range(cols)) for i in range(rows)]
        unrm = math.sqrt(sum(x * x for x in u))
        if unrm == 0.0:
            return 0.0
        u = [x / unrm for x in u]
        w = [0.0] * cols
        for i in range(rows):
            ui = u[i]
            if ui:
                Mi = M[i]
                for j in range(cols):
                    w[j] += Mi[j] * ui
        wnrm = math.sqrt(sum(x * x for x in w))
        if wnrm == 0.0:
            return 0.0
        v = [x / wnrm for x in w]
        s = wnrm
    return s


def e_p(k: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (k % p) / p)


def _prime_factors_int(m: int) -> list[int]:
    facs = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    return facs


def _mul_mod_fixed(a: list[int], b: list[int], P: list[int], d: int, p: int) -> list[int]:
    r = [0] * (2 * d - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    for k in range(len(r) - 1, d - 1, -1):
        c = r[k] % p
        if c:
            off = k - d
            for i in range(d):
                r[off + i] -= c * P[i]
    return [r[i] % p for i in range(d)]


def _find_primitive_root(P: list[int], p: int) -> list[int]:
    d = p_deg(P)
    order = p ** d - 1
    pfs = _prime_factors_int(order)
    cand = [0, 1]  # start with T
    idx = p
    while True:
        g = p_trim(p_poly_from_int(idx, d, p), p)
        if not p_is_zero(g):
            ok = True
            for r in pfs:
                if p_powmod(g, order // r, P, p) == [1]:
                    ok = False
                    break
            if ok:
                return g
        idx += 1


def kl2_table_for_prime(P: list[int], p: int) -> list[list[int]]:
    """Precompute w + w^{-1} mod P for all nonzero w in F_p[T]/P via primitive root (~100x faster)."""
    d = p_deg(P)
    order = p ** d - 1
    g = _find_primitive_root(P, p)
    g_pad = g + [0] * (d - len(g))
    ginv = p_invmod(g, P, p)
    ginv_pad = ginv + [0] * (d - len(ginv))
    w = [1] + [0] * (d - 1)
    winv = [1] + [0] * (d - 1)
    counts: dict[tuple[int, ...], int] = defaultdict(int)
    for _ in range(order):
        s = tuple((w[i] + winv[i]) % p for i in range(d))
        counts[s] += 1
        w = _mul_mod_fixed(w, g_pad, P, d, p)
        winv = _mul_mod_fixed(winv, ginv_pad, P, d, p)
    return [[c] + list(k) for k, c in counts.items()]


def kl2_from_table(xi: list[int], P: list[int], table: list[list[int]], p: int) -> complex:
    """Evaluate Kl_2(xi, xi; P) using precomputed (mult, poly) histogram of w + w^{-1}."""
    # Even faster: dot product in dual basis! Res_inf(xi * s / P) is linear in s,
    # so compute vector v_j = Res_inf(xi * T^j / P) for j = 0 .. d-1 once!
    d = p_deg(P)
    v = [0] * d
    cur = p_mod(xi, P, p)
    for j in range(d):
        v[j] = cur[d - 1] if len(cur) == d else 0
        # Multiply cur by T mod P
        cur = [0] + cur
        if len(cur) - 1 == d:
            lc = cur[d]
            if lc:
                for i in range(d + 1):
                    cur[i] = (cur[i] - lc * P[i]) % p
            while len(cur) > 1 and cur[-1] == 0:
                cur.pop()
    bins = [0] * p
    for entry in table:
        mult = entry[0]
        dot = 0
        for j in range(len(entry) - 1):
            dot += entry[j + 1] * v[j]
        bins[dot % p] += mult
    # Note s = 0 entries were omitted (e_p(0) = 1), restore them!
    zero_mult = (p ** d - 1) - sum(bins)
    bins[0] += zero_mult
    tot = 0j
    for r in range(p):
        if bins[r]:
            tot += bins[r] * e_p(r, p)
    return tot


def random_irred(deg: int, p: int, rng: random.Random) -> list[int]:
    while True:
        f = [rng.randrange(p) for _ in range(deg)] + [1]
        if p_is_irred(f, p):
            return f


def chi2_uniformity_stat(counts: list[int]) -> float:
    total = sum(counts)
    k = len(counts)
    if total == 0:
        return 0.0
    exp = total / k
    return sum((c - exp) ** 2 / exp for c in counts)


def tv_distance(counts: list[int]) -> float:
    total = sum(counts)
    k = len(counts)
    if total == 0:
        return 0.0
    return 0.5 * sum(abs(c / total - 1.0 / k) for c in counts)


# ==============================================================================
# Suite 0: Exact identity self-checks
# ==============================================================================

def run_suite_0() -> dict:
    rng = random.Random(21000)
    violations = 0
    checks: dict[str, int] = {}

    # 1. Exact Frob_p^{-1} identity for ALL F in M_6(F_5) (15,625) and sample F_7, n=8
    p = 5
    n = 6
    kv = n // p + 1  # 2
    V = all_V(kv, p)
    Q_list = all_I_monic(n, p)
    mism_f5 = 0
    s2_direct = 0
    s2_frob = 0
    for q0 in Q_list:
        fd = build_frob_data(q0, n, p, rng)
        sig = sigma_from_data(fd, V, p)
        s2_frob += sig
        for G in V:
            F = p_add(fd["I_Q"], p_pow5(G, p), p)
            F1 = p_add(F, [1], p)
            direct = p_mu(F, p) * p_mu(F1, p)
            s2_direct += direct
            r = fd["r0"]
            x = p_add(r, G, p)
            x1 = p_add(x, [1], p)
            val = 1
            if fd["even_rad"] != [1]:
                if p_gcd(x, fd["even_rad"], p) != [1] or p_gcd(x1, fd["even_rad"], p) != [1]:
                    val = 0
            if val and fd["odd_part"] != [1]:
                val = p_jacobi(p_mul(x, x1, p), fd["odd_part"], p)
            if val != direct:
                mism_f5 += 1
    assert s2_direct == s2_frob
    violations += mism_f5
    checks["f5_n6_frob_mismatches"] = mism_f5
    checks["f5_n6_s2_exact"] = s2_direct

    # 2. Exact F_7, n=8 (sample 200 Q x 49 G = 9,800)
    p7, n7 = 7, 8
    V7 = all_V(n7 // p7 + 1, p7)
    mism_f7 = 0
    for _ in range(200):
        q0 = random_I_monic(n7, p7, rng)
        fd = build_frob_data(q0, n7, p7, rng)
        for G in V7:
            F = p_add(fd["I_Q"], p_pow5(G, p7), p7)
            direct = p_mu(F, p7) * p_mu(p_add(F, [1], p7), p7)
            r = fd["r0"]
            x = p_add(r, G, p7)
            x1 = p_add(x, [1], p7)
            val = 1
            if fd["even_rad"] != [1]:
                if p_gcd(x, fd["even_rad"], p7) != [1] or p_gcd(x1, fd["even_rad"], p7) != [1]:
                    val = 0
            if val and fd["odd_part"] != [1]:
                val = p_jacobi(p_mul(x, x1, p7), fd["odd_part"], p7)
            if val != direct:
                mism_f7 += 1
    violations += mism_f7
    checks["f7_n8_frob_mismatches"] = mism_f7

    # 3. Exact Euler / (A_0..A_4) & Quadratic Reciprocity identity on F_5, n=11 (500 random F)
    mism_qr = 0
    n11 = 11
    m11 = 2
    for _ in range(500):
        q0 = random_I_monic(n11, 5, rng)
        G = p_trim([rng.randrange(5) for _ in range(m11 + 1)], 5)
        I_Q = p_antideriv_zero_p(q0, n11, 5)  # c = 11 mod 5 = 1
        F = p_add(I_Q, p_pow5(G, 5), 5)
        H = p_sub(F, p_mul([0, 1], q0, 5), 5)  # F - T F'
        # Check H is independent of A_1 (q0[5j] coeffs)
        d1 = p_jacobi(p_mul(H, p_add(H, [1], 5), 5), q0, 5)
        direct = p_mu(F, 5) * p_mu(p_add(F, [1], 5), 5)
        # Note direct == d1 when q0 is sqf; otherwise check via rad/even
        q_facs = p_factor_monic(q0, 5, rng)
        if all(e == 1 for _, e in q_facs):
            if d1 != direct:
                mism_qr += 1
        # Also verify QR: (H(H+1) / q0) == (q0 / H)(q0 / (H+1)) (mod sign in F_5: (-1)^2=1, check lc!)
        # In F_5: (A / B) = chi2(lc(A))^{deg B} * chi2(lc(B))^{deg A} * (B / A)
        if p_deg(H) >= 1 and p_deg(p_add(H, [1], 5)) >= 1:
            Hm = p_monic(H, 5)
            H1m = p_monic(p_add(H, [1], 5), 5)
            lcH = H[-1]
            lcH1 = p_add(H, [1], 5)[-1]
            # deg q0 = 10 is even, so chi2(lcH)^10 = 1!
            lhs = p_jacobi(p_mul(H, p_add(H, [1], 5), 5), q0, 5)
            rhs = p_jacobi(q0, Hm, 5) * p_jacobi(q0, H1m, 5)
            # Check exact factor when deg q0 is even (10): lc factors are 1!
            if lhs != rhs:
                mism_qr += 1
            # Verify (A_1^5 + B) == (A_1 + B^{1/5})^5 mod Hm if Hm sqf
            A1 = [q0[5 * j] for j in range(m11 + 1)]
            B = p_sub(q0, p_pow5(A1, 5), 5)
            if p_add(p_pow5(A1, 5), B, 5) != p_trim(q0, 5):
                mism_qr += 1
            # Check H has zero T^{5j+1} coeffs
            for j in range(m11 + 1):
                idx = 5 * j + 1
                if idx < len(H) and H[idx] != 0:
                    mism_qr += 1
    violations += mism_qr
    checks["f5_n11_euler_qr_mismatches"] = mism_qr

    # 4. Exact Kloosterman dual identity on prime P in P_5 cap I_5 (n=6, d=5, kv=2)
    # Sigma(P) = -p^{kv-d} + p^{kv-d} sum_{xi in V^perp \ {0}} e_p(-Res_inf(xi*(2r_0+1)/P)) * Kl_2(xi, xi; P)
    primes_d5_I = []
    for q0 in Q_list:
        if p_is_irred(q0, 5):
            primes_d5_I.append(q0)
    mism_kl = 0
    mism_frob_tr = 0
    # V_kv^perp = F_p[T]_{< d - kv}
    d = 5
    xi_list = [p_trim(p_poly_from_int(i, d - kv, 5), 5) for i in range(1, 5 ** (d - kv))]
    for P in primes_d5_I[:25]:
        fd = build_frob_data(P, 6, 5, rng)
        sig_exact = sigma_from_data(fd, V, 5)
        r0 = fd["r0"]
        # Exact identity: u + u^{-1} = 4x + 2 has discriminant 16 x(x+1) = (4^2) x(x+1),
        # so #{u != 0 : u + u^{-1} = 4x + 2} = 1 + chi_P(x(x+1)) for ALL x (incl. 0, -1)!
        four_r_p2 = p_add(p_scale(r0, 4, 5), [2], 5)
        kl_tab = kl2_table_for_prime(P, 5)
        dual = -pow(5, kv - d)
        for xi in xi_list:
            ph = e_p(-p_res_inf(p_mul(xi, four_r_p2, 5), P, 5), 5)
            dual += pow(5, kv - d) * ph * kl2_from_table(xi, P, kl_tab, 5)
        if abs(dual.real - sig_exact) > 1e-6 or abs(dual.imag) > 1e-6:
            mism_kl += 1
        # Verify Frobenius-trace identity: Res_inf(xi * r0 / P) == Tr(xi^5 * I(P) / (P')^5)
        Pp = p_deriv(P, 5)
        Pp5 = p_powmod(Pp, 5, P, 5)
        inv_Pp5 = p_invmod(Pp5, P, 5)
        Pp4_inv = p_mod(p_mul(Pp, inv_Pp5, 5), P, 5)  # P' / (P')^5 = (P')^{-4}, so Tr(z) = Res_inf(z * P' / P)
        for xi in xi_list[:10]:
            lhs = p_res_inf(p_mul(xi, r0, 5), P, 5)
            xi5 = p_powmod(xi, 5, P, 5)
            num = p_mod(p_mul(p_mul(xi5, fd["I_Q"], 5), Pp4_inv, 5), P, 5)
            rhs = p_res_inf(num, P, 5)
            if lhs != rhs:
                mism_frob_tr += 1
    violations += mism_kl + mism_frob_tr
    checks["f5_n6_prime_I_count"] = len(primes_d5_I)
    checks["f5_n6_kl_dual_mismatches"] = mism_kl
    checks["f5_n6_frob_trace_mismatches"] = mism_frob_tr

    # 5. Exact Parseval & M_2(n) = sum_H sum_F mu(F)mu(F+1)mu(F+H^5)mu(F+1+H^5) identity at n=6
    phi = {}
    m2_q = 0
    for q0 in Q_list:
        fd = build_frob_data(q0, 6, 5, rng)
        sig = sigma_from_data(fd, V, 5)
        m2_q += sig * sig
        for G in V:
            F = p_add(fd["I_Q"], p_pow5(G, 5), 5)
            phi[p_poly_to_int(F, 5)] = p_mu(F, 5) * p_mu(p_add(F, [1], 5), 5)
    m2_H = 0
    m2_diag = 0
    m2_const_H = 0
    m2_gen_H = 0
    for H in V:
        H5 = p_pow5(H, 5)
        sH = 0
        for F_idx, val in phi.items():
            if val == 0:
                continue
            F = p_poly_from_int(F_idx, 7, 5)
            FH = p_add(F, H5, 5)
            v2 = phi.get(p_poly_to_int(FH, 5), 0)
            sH += val * v2
        m2_H += sH
        if p_is_zero(H):
            m2_diag += sH
        elif p_deg(H) == 0:
            m2_const_H += sH
        else:
            m2_gen_H += sH
    # Parseval over xi in (V^5)^perp = {xi_0 = xi_5 = 0}, |V^5|^perp = 5^4 = 625
    # Wait: F runs over M_6 (deg 6 monic), so difference F - F' has deg <= 5, and V^5 hits j=0,5
    free_xi = [1, 2, 3, 4]
    parseval_sum = 0.0
    for k in range(5 ** len(free_xi)):
        xi = [0] * 6
        tmp = k
        for j in free_xi:
            tmp, rem = divmod(tmp, 5)
            xi[j] = rem
        hat = 0j
        for F_idx, val in phi.items():
            if val == 0:
                continue
            F = p_poly_from_int(F_idx, 7, 5)
            dot = sum(xi[j] * F[j] for j in free_xi) % 5
            hat += val * e_p(dot, 5)
        parseval_sum += (hat.real * hat.real + hat.imag * hat.imag)
    parseval_m2 = parseval_sum / (5 ** len(free_xi))
    mism_m2 = 0 if (m2_q == m2_H and abs(parseval_m2 - m2_q) < 1e-6) else 1
    violations += mism_m2
    checks["f5_n6_m2_q"] = m2_q
    checks["f5_n6_m2_H"] = m2_H
    checks["f5_n6_m2_diag"] = m2_diag
    checks["f5_n6_m2_const_H"] = m2_const_H
    checks["f5_n6_m2_gen_H"] = m2_gen_H
    checks["f5_n6_m2_parseval"] = round(parseval_m2, 6)
    checks["f5_n6_m2_mismatches"] = mism_m2

    # 6. Sparse-vs-dense matrix decoupling exact check at n=6:
    # S_2 = <E, M>_F where E is block-diagonal of 5^{3m} blocks of size 5^{m+1} x 5^m
    # Here n=6, m=1: 5^3 = 125 blocks of size 25 x 5
    # Verify exact Frobenius norm and trace norm of E
    # Wait: E has 125 blocks of J_{25 x 5}; each block has singular value sqrt(25*5) = sqrt(125)
    # ||E||_F = sqrt(125 * 125) = 125 = 5^{n/2}, ||E||_1 = 125 * sqrt(125)
    # (For n=5m+1, |V_0|=5^{m+1}, |V_1|=5^m, #blocks=5^{3m}: ||E||_F = 5^{n/2}, ||E||_1 = 5^{4m+1/2})
    checks["f5_n6_E_frobenius"] = 5 ** (n / 2)
    checks["f5_n6_E_trace_norm_exact"] = round(125 * math.sqrt(125), 4)
    checks["violations"] = violations
    return checks


# ==============================================================================
# Suite 1: Exact S_2(n) decomposition by d_1 = max odd-mult prime factor deg
# ==============================================================================

def analyze_q_sample(p: int, n: int, q_list: list[list[int]], rng: random.Random, label: str, do_controls: bool = True) -> dict:
    kv = n // p + 1
    V = all_V(kv, p)
    vsize = len(V)
    by_d1: dict[str, list[int]] = defaultdict(list)
    by_d1_sqf: dict[str, list[int]] = defaultdict(list)
    thm1_vals: list[int] = []
    hard_vals: list[int] = []
    all_vals: list[int] = []
    all_rand_vals: list[int] = []
    all_zero_vals: list[int] = []
    prime_vals: list[int] = []
    sqf_vals: list[int] = []

    for q0 in q_list:
        fd = build_frob_data(q0, n, p, rng)
        sig = sigma_from_data(fd, V, p)
        all_vals.append(sig)
        if fd["sqf"]:
            sqf_vals.append(sig)
        if fd["is_prime"]:
            prime_vals.append(sig)
        if is_thm1_covered(fd["facs"], kv):
            thm1_vals.append(sig)
        else:
            hard_vals.append(sig)
        key = str(fd["max_odd_deg"])
        by_d1[key].append(sig)
        if fd["sqf"]:
            by_d1_sqf[key].append(sig)
        # Random-shift control (for same Q!) and zero-shift control
        if do_controls:
            dr = p_deg(fd["rad_part"])
            if dr >= 1:
                r_rand = p_trim([rng.randrange(p) for _ in range(dr)], p)
                all_rand_vals.append(sigma_from_data(fd, V, p, r_override=r_rand))
                all_zero_vals.append(sigma_from_data(fd, V, p, r_override=[0]))
            else:
                all_rand_vals.append(sig)
                all_zero_vals.append(sig)

    def summarize(vals: list[int]) -> dict:
        cnt = len(vals)
        if cnt == 0:
            return {"count": 0}
        s1 = sum(vals)
        s2 = sum(x * x for x in vals)
        s4 = sum(x ** 4 for x in vals)
        s6 = sum(x ** 6 for x in vals)
        mx = max(abs(x) for x in vals)
        # Normalized moments relative to (s2/cnt)^k
        v2 = s2 / cnt
        kurt = (s4 / cnt) / (v2 * v2) if v2 > 0 else 0.0
        m6_norm = (s6 / cnt) / (v2 ** 3) if v2 > 0 else 0.0
        # c2 density proxy (exact prod_{P} (1 - 2|P|^{-2}))
        return {
            "count": cnt,
            "sum": s1,
            "mean": round(s1 / cnt, 6),
            "mean_over_V": round(s1 / (cnt * vsize), 6),
            "abs_sum_over_sqrtN_sqrtV": round(abs(s1) / (math.sqrt(cnt) * math.sqrt(vsize)), 5),
            "m2_over_NV": round(s2 / (cnt * vsize), 6),
            "m4_norm_kurt": round(kurt, 5),
            "m6_norm": round(m6_norm, 4),
            "max_abs": mx,
            "max_over_V": round(mx / vsize, 5),
            "frac_gt_halfV": round(sum(1 for x in vals if abs(x) >= 0.5 * vsize) / cnt, 6),
        }

    d1_table = {}
    for k in sorted(by_d1.keys(), key=int):
        d1_table[k] = summarize(by_d1[k])
    return {
        "label": label,
        "p": p,
        "n": n,
        "kv": kv,
        "V_size": vsize,
        "N_Q": len(q_list),
        "all": summarize(all_vals),
        "sqf": summarize(sqf_vals),
        "prime": summarize(prime_vals),
        "thm1_covered": summarize(thm1_vals),
        "hard_non_thm1": summarize(hard_vals),
        "control_rand_r": summarize(all_rand_vals),
        "control_zero_r": summarize(all_zero_vals),
        "by_max_odd_deg": d1_table,
    }


def run_suite_1() -> dict:
    rng = random.Random(21001)
    out = {}
    # Exhaustive F_5, n=6, 7, 8 (controls omitted on n=8 for speed)
    for n in (6, 7):
        qs = all_I_monic(n, 5)
        out[f"F5_n{n}_exhaustive"] = analyze_q_sample(5, n, qs, rng, f"F5_n{n}_exhaustive", do_controls=True)
    qs8 = all_I_monic(8, 5)
    out["F5_n8_exhaustive"] = analyze_q_sample(5, 8, qs8, rng, "F5_n8_exhaustive", do_controls=False)
    # Stratified sample F_5, n=11 (kv=3, |V|=125, |I_10|=390,625)
    q11 = [random_I_monic(11, 5, rng) for _ in range(1000)]
    out["F5_n11_sample1000"] = analyze_q_sample(5, 11, q11, rng, "F5_n11_sample1000", do_controls=True)
    # Pure prime Q in I_10 (n=11, d_1=10)
    primes10: list[list[int]] = []
    while len(primes10) < 300:
        q0 = random_I_monic(11, 5, rng)
        if p_is_irred(q0, 5):
            primes10.append(q0)
    out["F5_n11_prime300"] = analyze_q_sample(5, 11, primes10, rng, "F5_n11_prime300", do_controls=True)
    # Stratified sample F_5, n=16 (kv=4, |V|=625, |I_15|=5^12)
    q16 = [random_I_monic(16, 5, rng) for _ in range(200)]
    out["F5_n16_sample200"] = analyze_q_sample(5, 16, q16, rng, "F5_n16_sample200", do_controls=True)
    # Pure prime Q in I_15 (n=16, d_1=15)
    primes15: list[list[int]] = []
    while len(primes15) < 60:
        q0 = random_I_monic(16, 5, rng)
        if p_is_irred(q0, 5):
            primes15.append(q0)
    out["F5_n16_prime60"] = analyze_q_sample(5, 16, primes15, rng, "F5_n16_prime60", do_controls=True)
    # F_7, n=8 sample 600
    q7 = [random_I_monic(8, 7, rng) for _ in range(600)]
    out["F7_n8_sample600"] = analyze_q_sample(7, 8, q7, rng, "F7_n8_sample600", do_controls=True)
    return out


# ==============================================================================
# Suite 2: Angle A — Bilinear (P_1, R, G) Dispersion (Fixed-R vs Fixed-P_1)
# ==============================================================================

def run_suite_2() -> dict:
    rng = random.Random(21002)
    p = 5
    out: dict = {"fixed_R_vary_P1": [], "fixed_P1_vary_R": [], "bilinear_matrix_P1_R": {}}

    # 2A. Fixed R, vary P_1 in P_{d1} cap A_R for n=11 (d1 in 5,6,7,8) and n=16 (d1 in 8,9,10,11)
    for n, d1_list, n_R_trials, max_P1 in [
        (11, [5, 6, 7, 8], 3, 150),
        (16, [8, 9, 10, 11], 2, 50),
    ]:
        kv = n // p + 1
        V = all_V(kv, p)
        vsize = len(V)
        for d1 in d1_list:
            dR = n - 1 - d1
            z_full_list = []
            z_p1only_list = []
            counts = []
            for _ in range(n_R_trials):
                R = random_irred(dR, p, rng) if dR >= 1 else [1]
                x0, basis = linear_solve_affine_P1(R, n, p)
                if not x0:
                    continue
                dim_A = len(basis)
                # Sample irreducibles P1 in A_R
                p1_list: list[list[int]] = []
                seen: set[tuple[int, ...]] = set()
                attempts = 0
                max_attempts = max_P1 * 30 if dim_A >= 4 else 5 ** dim_A
                if dim_A <= 4 and 5 ** dim_A <= 625:
                    for k in range(5 ** dim_A):
                        P1 = x0[:]
                        tmp = k
                        for b in basis:
                            tmp, c = divmod(tmp, p)
                            if c:
                                P1 = p_add(P1, p_scale(b, c, p), p)
                        if p_is_irred(P1, p) and p_gcd(P1, R, p) == [1]:
                            p1_list.append(P1)
                else:
                    while len(p1_list) < max_P1 and attempts < max_attempts:
                        attempts += 1
                        P1 = x0[:]
                        for b in basis:
                            c = rng.randrange(p)
                            if c:
                                P1 = p_add(P1, p_scale(b, c, p), p)
                        kt = tuple(P1)
                        if kt not in seen and p_is_irred(P1, p) and p_gcd(P1, R, p) == [1]:
                            seen.add(kt)
                            p1_list.append(P1)
                if len(p1_list) < 5:
                    continue
                sum_full = 0
                sum_p1only = 0
                for P1 in p1_list:
                    q0 = p_mul(P1, R, p)
                    I_Q = p_antideriv_zero_p(q0, n, p)
                    rP1 = p_powmod(I_Q, pow(p, d1 - 1), P1, p)
                    rR = p_powmod(I_Q, pow(p, dR - 1), R, p) if dR >= 1 else [0]
                    for G in V:
                        x1 = p_add(rP1, G, p)
                        c1 = p_jacobi(p_mul(x1, p_add(x1, [1], p), p), P1, p)
                        sum_p1only += c1
                        if dR >= 1:
                            x2 = p_add(rR, G, p)
                            c2 = p_jacobi(p_mul(x2, p_add(x2, [1], p), p), R, p)
                        else:
                            c2 = 1
                        sum_full += c1 * c2
                N1 = len(p1_list)
                counts.append(N1)
                z_full_list.append(abs(sum_full) / (math.sqrt(N1) * math.sqrt(vsize)))
                z_p1only_list.append(abs(sum_p1only) / (math.sqrt(N1) * math.sqrt(vsize)))
            if z_full_list:
                out["fixed_R_vary_P1"].append({
                    "n": n, "d1": d1, "dR": dR, "dim_A_R": d1 - (n // p),
                    "m_over_d1": round(kv / d1, 4),
                    "trials": len(z_full_list),
                    "avg_N1": round(sum(counts) / len(counts), 1),
                    "mean_z_full": round(sum(z_full_list) / len(z_full_list), 4),
                    "max_z_full": round(max(z_full_list), 4),
                    "mean_z_P1only": round(sum(z_p1only_list) / len(z_p1only_list), 4),
                    "max_z_P1only": round(max(z_p1only_list), 4),
                })

    # 2B. Fixed P_1, vary R in R_{P_1}: verify exact F_p-linearity, exact rank, and dim(im(r0) + V)
    for n, d1_list in [(11, [5, 6, 7, 8]), (16, [7, 8, 9, 10, 11, 12])]:
        kv = n // p + 1
        V = all_V(kv, p)
        vsize = len(V)
        for d1 in d1_list:
            dR = n - 1 - d1
            P1 = random_irred(d1, p, rng)
            x0, basis = linear_solve_affine_R(P1, n, p)
            if not x0:
                continue
            dim_R = len(basis)
            # Compute r_0(P1 * x0) and r_0(P1 * b) for each basis vector b
            def r_of_R(R_poly: list[int]) -> list[int]:
                q0 = p_mul(P1, R_poly, p)
                # Note I_Q(q0) = T^n + I_lin(q0)
                I_Q = p_antideriv_zero_p(q0, n, p)
                return p_powmod(I_Q, pow(p, d1 - 1), P1, p)

            def r_lin_of_B(B_poly: list[int]) -> list[int]:
                qB = p_mul(P1, B_poly, p)
                # Linear part without T^n
                IB = [0] * n
                for j, c in enumerate(qB):
                    if c and (j + 1) % p != 0:
                        IB[j + 1] = (c * pow(j + 1, p - 2, p)) % p
                IB = p_trim(IB, p)
                return p_powmod(IB, pow(p, d1 - 1), P1, p)

            r_base = r_of_R(x0)
            r_basis = [r_lin_of_B(b) for b in basis]
            # Verify exact affine linearity on 10 random combos
            lin_viol = 0
            for _ in range(10):
                coeffs = [rng.randrange(p) for _ in range(dim_R)]
                R_test = x0[:]
                r_pred = r_base[:]
                for c, b, rb in zip(coeffs, basis, r_basis):
                    if c:
                        R_test = p_add(R_test, p_scale(b, c, p), p)
                        r_pred = p_add(r_pred, p_scale(rb, c, p), p)
                r_true = r_of_R(R_test)
                if r_true != r_pred:
                    lin_viol += 1
            rank_im = gf_rank(r_basis, d1, p)
            V_basis = [[0] * j + [1] for j in range(kv)]
            rank_sum = gf_rank(r_basis + V_basis, d1, p)
            expected_sum = min(d1, dim_R + kv)
            # Also measure cancellation of sum_{R} Sigma(P1*R) on small sample (n=11)
            z_R = None
            if n == 11 and dim_R >= 1:
                sample_R = []
                if dim_R <= 3:
                    for k in range(5 ** dim_R):
                        Rt = x0[:]
                        tmp = k
                        for b in basis:
                            tmp, c = divmod(tmp, p)
                            if c:
                                Rt = p_add(Rt, p_scale(b, c, p), p)
                        sample_R.append(Rt)
                else:
                    for _ in range(125):
                        Rt = x0[:]
                        for b in basis:
                            c = rng.randrange(p)
                            if c:
                                Rt = p_add(Rt, p_scale(b, c, p), p)
                        sample_R.append(Rt)
                tot_s = 0
                for Rt in sample_R:
                    fd = build_frob_data(p_mul(P1, Rt, p), n, p, rng)
                    tot_s += sigma_from_data(fd, V, p)
                z_R = round(abs(tot_s) / (math.sqrt(len(sample_R)) * math.sqrt(vsize)), 4)
            out["fixed_P1_vary_R"].append({
                "n": n, "d1": d1, "dR": dR,
                "dim_R_P1": dim_R,
                "rank_im_r0": rank_im,
                "rank_im_r0_plus_V": rank_sum,
                "expected_min_d1_n_minus_d1": expected_sum,
                "linearity_violations": lin_viol,
                "z_sum_R_sample": z_R,
            })

    # 2C. Bilinear matrix M_{P1, R} = Sigma(P1 * R) for fixed G=0? No, for (P1, R) pairs subject to
    # P1 in A_0, R in R_0? Note constraint [T^{5j+4}](P1*R)=0 couples P1 and R, so build dense matrix
    # M_{A_0, A_1} for fixed (A_2, A_3, A_4) (the exact QR matrix) at n=11 (125 x 25) and check op_norm!
    n = 11
    m = 2
    A2 = [rng.randrange(p) for _ in range(m)]
    A3 = [rng.randrange(p) for _ in range(m)]
    A4 = [rng.randrange(p) for _ in range(m)]
    # H_0 = -T^2 A2^5 - 2 T^3 A3^5 - 3 T^4 A4^5, B = 2 T A2^5 + 3 T^2 A3^5 + 4 T^3 A4^5
    A2_5, A3_5, A4_5 = p_pow5(A2, p), p_pow5(A3, p), p_pow5(A4, p)
    H0 = p_add(p_add(p_scale([0, 0] + A2_5, -1, p), p_scale([0, 0, 0] + A3_5, -2, p), p),
               p_scale([0, 0, 0, 0] + A4_5, -3, p), p)
    B = p_add(p_add(p_scale([0] + A2_5, 2, p), p_scale([0, 0] + A3_5, 3, p), p),
              p_scale([0, 0, 0] + A4_5, 4, p), p)
    V3 = all_V(3, p)  # A_0 has deg <= 2 (125)
    M1_list = [p_trim(p_poly_from_int(k, 2, p) + [1], p) for k in range(25)]  # A_1 monic deg 2 (25)
    mat_qr = []
    nz = 0
    tot_sum = 0
    for A0 in V3:
        H = p_add(H0, p_pow5(A0, p), p)
        HH1 = p_mul(H, p_add(H, [1], p), p)
        row = []
        for A1 in M1_list:
            Q = p_add(B, p_pow5(A1, p), p)
            val = p_jacobi(HH1, Q, p)
            # Note for non-sqf Q, compare only sqf; still exact indicator for QR matrix
            row.append(float(val))
            if val != 0:
                nz += 1
            tot_sum += val
        mat_qr.append(row)
    op = power_iteration_op_norm(mat_qr, iters=50)
    rho = nz / (125 * 25)
    mp_edge = math.sqrt(rho) * (math.sqrt(125) + math.sqrt(25))
    out["bilinear_matrix_P1_R"] = {
        "n": 11, "shape": [125, 25], "density": round(rho, 4),
        "total_sum": tot_sum,
        "op_norm": round(op, 4), "mp_edge": round(mp_edge, 4),
        "op_over_mp": round(op / mp_edge, 4),
    }
    return out


# ==============================================================================
# Suite 3: Angle B — Kloosterman Dual T(xi) on prime Q in P_d cap I_d
# ==============================================================================

def run_suite_3() -> dict:
    rng = random.Random(21003)
    p = 5
    out: dict = {}

    for n, max_primes, max_xi in [(6, 1000, 124), (7, 40, 30)]:
        d = n - 1
        kv = n // p + 1
        if n == 6:
            primes = [q for q in all_I_monic(n, p) if p_is_irred(q, p)]
        else:
            primes = []
            while len(primes) < max_primes:
                q = random_I_monic(n, p, rng)
                if p_is_irred(q, p):
                    primes.append(q)
        N_P = len(primes)
        fds = [build_frob_data(P, n, p, rng) for P in primes]
        dim_xi = d - kv
        if n == 6:
            xis = [p_trim(p_poly_from_int(i, dim_xi, p), p) for i in range(1, p ** dim_xi)]
        else:
            xis = []
            for deg_x in range(min(dim_xi, 4)):
                xis.append([0] * deg_x + [1])
            seen_xi = {tuple(x) for x in xis}
            while len(xis) < max_xi:
                idx = rng.randrange(1, p ** dim_xi)
                xc = p_trim(p_poly_from_int(idx, dim_xi, p), p)
                if tuple(xc) not in seen_xi:
                    seen_xi.add(tuple(xc))
                    xis.append(xc)
        # Precompute w + w^{-1} histogram once per prime P (100x+ speedup!)
        kl_tabs = [kl2_table_for_prime(fd["q0"], p) for fd in fds]
        # Precompute random shifts once per prime P
        r_rands = [p_trim([rng.randrange(p) for _ in range(d)], p) for _ in fds]
        if d <= 6:
            z_vals = []
            z_rand_vals = []
            low_deg_z = {}
            for xi in xis:
                t_true = 0j
                t_rand = 0j
                for fd, tab, r_rand in zip(fds, kl_tabs, r_rands):
                    P = fd["q0"]
                    kl = kl2_from_table(xi, P, tab, p)
                    four_r_p2 = p_add(p_scale(fd["r0"], 4, p), [2], p)
                    ph = e_p(-p_res_inf(p_mul(xi, four_r_p2, p), P, p), p)
                    t_true += ph * kl
                    four_rr_p2 = p_add(p_scale(r_rand, 4, p), [2], p)
                    ph_r = e_p(-p_res_inf(p_mul(xi, four_rr_p2, p), P, p), p)
                    t_rand += ph_r * kl
                scale = math.sqrt(N_P) * (p ** (d / 2))
                z = abs(t_true) / scale
                zr = abs(t_rand) / scale
                z_vals.append(z)
                z_rand_vals.append(zr)
                if xi in ([1], [0, 1], [0, 0, 1]):
                    low_deg_z[str(xi)] = round(z, 4)
            out[f"F5_n{n}_d{d}_kl_dual"] = {
                "N_P": N_P,
                "num_xi": len(xis),
                "dim_xi": dim_xi,
                "rms_z_true": round(math.sqrt(sum(x * x for x in z_vals) / len(z_vals)), 4),
                "max_z_true": round(max(z_vals), 4),
                "rms_z_rand": round(math.sqrt(sum(x * x for x in z_rand_vals) / len(z_rand_vals)), 4),
                "max_z_rand": round(max(z_rand_vals), 4),
                "low_deg_z": low_deg_z,
                "sqrt_N_P_threshold_ratio": round((d / 2 - kv) / ((math.log(N_P, p)) / 2), 4),
            }
    # Also compute exact H-decomposition of M_2(n) at n=7 (exhaustive 3125 Q x 25 G = 78,125)
    n = 7
    kv = 2
    V = all_V(kv, p)
    Q7 = all_I_monic(n, p)
    phi7 = {}
    m2_q7 = 0
    for q0 in Q7:
        fd = build_frob_data(q0, n, p, rng)
        sig = sigma_from_data(fd, V, p)
        m2_q7 += sig * sig
        for G in V:
            F = p_add(fd["I_Q"], p_pow5(G, p), p)
            phi7[p_poly_to_int(F, p)] = p_mu(F, p) * p_mu(p_add(F, [1], p), p)
    m2_diag7 = 0
    m2_const7 = 0
    m2_gen7 = 0
    for H in V:
        H5 = p_pow5(H, p)
        sH = 0
        for F_idx, val in phi7.items():
            if val == 0:
                continue
            F = p_poly_from_int(F_idx, n + 1, p)
            v2 = phi7.get(p_poly_to_int(p_add(F, H5, p), p), 0)
            sH += val * v2
        if p_is_zero(H):
            m2_diag7 += sH
        elif p_deg(H) == 0:
            m2_const7 += sH
        else:
            m2_gen7 += sH
    out["F5_n7_M2_H_decomp"] = {
        "m2_total": m2_q7,
        "m2_check_sum": m2_diag7 + m2_const7 + m2_gen7,
        "m2_diag_H0": m2_diag7,
        "m2_const_H": m2_const7,
        "m2_gen_H": m2_gen7,
        "m2_over_5n": round(m2_q7 / (5 ** n), 6),
        "m2_diag_over_5n": round(m2_diag7 / (5 ** n), 6),
        "cs_bound_over_5n": round(math.sqrt(len(Q7) * m2_q7) / (5 ** n), 6),
        "cs_threshold_1_20n": 5 ** (1.20 * n),
    }
    return out


# ==============================================================================
# Suite 4: Exact distribution & algebraic rigidity audit of tilde_r_0(Q) mod P_1
# ==============================================================================

def run_suite_4() -> dict:
    rng = random.Random(21004)
    p = 5
    out: dict = {}

    for n, target_per_d1, d1_list in [
        (11, 250, [6, 7, 8, 9, 10]),
        (16, 80, [8, 9, 10, 11, 12, 13, 14, 15]),
    ]:
        kv = n // p + 1
        d_res = {}
        # Collect pairs (P1, r0 mod P1) from genuine random Q in I_{n-1}
        buckets: dict[int, list[tuple[list[int], list[int]]]] = {d: [] for d in d1_list}
        max_draws = 6000 if n == 11 else 3000
        draws = 0
        while draws < max_draws and any(len(buckets[d]) < target_per_d1 for d in d1_list):
            draws += 1
            q0 = random_I_monic(n, p, rng)
            facs = p_factor_monic(q0, p, rng)
            # largest odd prime factor
            P1 = None
            d1 = 0
            for P, e in facs:
                if (e & 1) and p_deg(P) > d1:
                    d1 = p_deg(P)
                    P1 = P
            if P1 is not None and d1 in buckets and len(buckets[d1]) < target_per_d1:
                I_Q = p_antideriv_zero_p(q0, n, p)  # c = 1 for both n=11 and n=16
                rP1 = p_powmod(I_Q, pow(p, d1 - 1), P1, p)
                buckets[d1].append((P1, rP1))
        for d1 in d1_list:
            pairs = buckets[d1]
            cnt = len(pairs)
            if cnt < 20:
                continue
            coeff_chi2 = []
            coeff_tv = []
            for j in range(d1):
                c = [0] * p
                for _, r in pairs:
                    c[r[j] if j < len(r) else 0] += 1
                coeff_chi2.append(round(chi2_uniformity_stat(c), 2))
                coeff_tv.append(round(tv_distance(c), 4))
            # Residue Res_inf(xi * r0 / P1) for xi = 1, T, T^2, T^3, T^4, T^5
            res_stats = {}
            for deg_x in range(min(d1, 6)):
                xi = [0] * deg_x + [1]
                c = [0] * p
                for P1, r in pairs:
                    c[p_res_inf(p_mul(xi, r, p), P1, p)] += 1
                res_stats[f"T^{deg_x}"] = {
                    "chi2": round(chi2_uniformity_stat(c), 2),
                    "tv": round(tv_distance(c), 4),
                    "counts": c,
                }
            # Degree distribution: fraction with deg r0 < kv (collision with V_{kv}!)
            hits_V = sum(1 for _, r in pairs if p_deg(r) < kv)
            hits_m1_V = sum(1 for _, r in pairs if p_deg(p_add(r, [1], p)) < kv)
            exp_hits_V = cnt * (p ** (kv - d1))
            # Correlation of r0(0) with Q(0) and P1(0) and P1'(0)
            eq_r0_P10 = sum(1 for P1, r in pairs if r[0] == P1[0]) / cnt
            # Linear-coeff check: r0[d1-1] == coeff of T^{d1-1} distribution
            d_res[str(d1)] = {
                "count": cnt,
                "max_coeff_chi2_df4": max(coeff_chi2),
                "mean_coeff_chi2_df4": round(sum(coeff_chi2) / len(coeff_chi2), 2),
                "max_coeff_tv": max(coeff_tv),
                "coeff_chi2_by_deg": coeff_chi2,
                "res_inf_stats": res_stats,
                "hits_V_kv": hits_V,
                "hits_minus1_V_kv": hits_m1_V,
                "expected_hits_V_kv": round(exp_hits_V, 5),
                "frac_r0_eq_P10": round(eq_r0_P10, 4),
            }
        # Also test fixed-P1 varying-R: check exact res_inf distribution of T^0..T^2
        out[f"F5_n{n}"] = {"draws": draws, "by_d1": d_res}
    return out


# ==============================================================================
# Suite 5: Angle C — Hybrid q-VdC on smooth R + P_1-averaging (d_1 in [0.40n, 0.79n])
# ==============================================================================

def run_suite_5() -> dict:
    rng = random.Random(21005)
    p = 5
    out: dict = {"cs_checks": [], "p1_averaged_vdc": []}

    # Case 1: n=11 (kv=3, |V|=125), R = R1*R2 (deg R1=2, deg R2=1 => dR=3, d1=7, m/d1 = 3/7 = 0.429 > 0.25)
    #   Peeling R1 (deg 2) leaves K1 = F_5[T]_{<1} (size 5). Peeling R2 (deg 1) leaves K2 = F_5[T]_{<2} (size 25).
    #   Here 2*kv = 6 < d1 = 7, so SINGLE-P1 Weil fails on d1=7!
    # Case 2: n=16 (kv=4, |V|=625), R = R1*R2 (deg R1=3, deg R2=3 => dR=6, d1=9, m/d1 = 4/9 = 0.444 > 0.25)
    #   2*kv = 8 < d1 = 9, so SINGLE-P1 Weil fails on d1=9!
    #   K1 = K2 = F_5[T]_{<1} (size 5 each).
    configs = [
        (11, 7, [2, 1], 160),
        (11, 6, [2, 2], 160),  # m/d1 = 3/6 = 0.50 (2*kv = 6 == d1 boundary)
        (16, 9, [3, 3], 60),   # m/d1 = 4/9 = 0.444, d1=9 > 2*kv=8 (single-P1 Weil fails!)
    ]
    for n, d1, r_degs, n_P1 in configs:
        kv = n // p + 1
        V = all_V(kv, p)
        vsize = len(V)
        R_factors = []
        used = set()
        for dr in r_degs:
            while True:
                rf = random_irred(dr, p, rng)
                kt = tuple(rf)
                if kt not in used:
                    used.add(kt)
                    R_factors.append(rf)
                    break
        R = [1]
        for rf in R_factors:
            R = p_mul(R, rf, p)
        R1, R2 = R_factors[0], R_factors[1]
        K1 = all_V(kv - p_deg(R1), p)
        K2 = all_V(kv - p_deg(R2), p)
        # Collect irreducibles P1 in A_R (enumerate if dim<=4, else capped random draw)
        x0, basis = linear_solve_affine_P1(R, n, p)
        p1_list: list[list[int]] = []
        seen: set[tuple[int, ...]] = set()
        if len(basis) <= 4:
            for k in range(p ** len(basis)):
                P1 = x0[:]
                tmp = k
                for b in basis:
                    tmp, c = divmod(tmp, p)
                    if c:
                        P1 = p_add(P1, p_scale(b, c, p), p)
                if p_is_irred(P1, p) and p_gcd(P1, R, p) == [1]:
                    p1_list.append(P1)
                if len(p1_list) >= n_P1:
                    break
        else:
            attempts = 0
            max_attempts = n_P1 * 50
            while len(p1_list) < n_P1 and attempts < max_attempts:
                attempts += 1
                P1 = x0[:]
                for b in basis:
                    c = rng.randrange(p)
                    if c:
                        P1 = p_add(P1, p_scale(b, c, p), p)
                kt = tuple(P1)
                if kt not in seen and p_is_irred(P1, p) and p_gcd(P1, R, p) == [1]:
                    seen.add(kt)
                    p1_list.append(P1)
        # Verify exact 1-step & 2-step CS inequality on first 3 primes
        cs_viol = 0
        rP1_map = []
        for P1 in p1_list:
            q0 = p_mul(P1, R, p)
            I_Q = p_antideriv_zero_p(q0, n, p)
            rP1_map.append(p_powmod(I_Q, pow(p, d1 - 1), P1, p))

        # Test 2-step VdC non-degenerate (h1 != 0, h2 != 0) and degenerate (h1=h2=0)
        # Psi_{h1,h2}(x) = prod_{e1,e2 in {0,1}} (x + e1 h1 R1 + e2 h2 R2)(x + 1 + e1 h1 R1 + e2 h2 R2)
        h_pairs = [([0], [0])]  # diagonal
        h1_nz = [h for h in K1 if not p_is_zero(h)]
        h2_nz = [h for h in K2 if not p_is_zero(h)]
        # Pick 6 deterministic non-degenerate pairs (h1, h2)
        for idx in range(6):
            h_pairs.append((h1_nz[idx % len(h1_nz)], h2_nz[(idx * 3 + 1) % len(h2_nz)]))
        # Also 1-step (h1 != 0, h2 == 0)
        h_pairs_1step = [(h1_nz[idx % len(h1_nz)], [0]) for idx in range(min(4, len(h1_nz)))]

        for P1, rP1 in list(zip(p1_list, rP1_map))[:3]:
            fd = build_frob_data(p_mul(P1, R, p), n, p, rng)
            sig = sigma_from_data(fd, V, p)
            # 1-step CS bound (still includes R2)
            s1_sum = 0
            for h1 in K1:
                sh1 = p_mul(h1, R1, p)
                for G in V:
                    x = p_add(rP1, G, p)
                    xh = p_add(x, sh1, p)
                    psi = p_mul(p_mul(x, p_add(x, [1], p), p), p_mul(xh, p_add(xh, [1], p), p), p)
                    s1_sum += p_jacobi(psi, P1, p) * p_jacobi(psi, R2, p)
            rhs1 = (vsize / len(K1)) * s1_sum
            if sig * sig > rhs1 + 1e-6:
                cs_viol += 1
            # 2-step CS bound (pure P1 modulus, deg Psi = 8)
            s2_sum = 0
            for h1 in K1:
                sh1 = p_mul(h1, R1, p)
                for h2 in K2:
                    sh2 = p_mul(h2, R2, p)
                    for G in V:
                        x = p_add(rP1, G, p)
                        poly = [1]
                        for e1 in (0, 1):
                            for e2 in (0, 1):
                                t = x
                                if e1:
                                    t = p_add(t, sh1, p)
                                if e2:
                                    t = p_add(t, sh2, p)
                                poly = p_mul(poly, p_mul(t, p_add(t, [1], p), p), p)
                        s2_sum += p_jacobi(poly, P1, p)
            rhs2 = (vsize ** 3 / (len(K1) * len(K2))) * s2_sum
            if sig ** 4 > rhs2 + 1e-6:
                cs_viol += 1
        out["cs_checks"].append({
            "n": n, "d1": d1, "r_degs": r_degs,
            "m_over_d1": round(kv / d1, 4),
            "single_P1_weil_2kv_gt_d1": (2 * kv > d1),
            "cs_violations": cs_viol,
        })

        # Precompute c_table[P1_idx][G_idx] = chi_{P1}((rP1 + G)(rP1 + 1 + G))
        # Using shift bijection inside V (since sh1, sh2 in V!), 50x faster!
        v_to_idx = {p_poly_to_int(G, p): gi for gi, G in enumerate(V)}
        c_tables: list[list[int]] = []
        for P1, rP1 in zip(p1_list, rP1_map):
            row = [0] * vsize
            for gi, G in enumerate(V):
                x = p_add(rP1, G, p)
                row[gi] = p_jacobi(p_mul(x, p_add(x, [1], p), p), P1, p)
            c_tables.append(row)

        # Now measure P1-averaged cancellation of sum_{P1} sum_{G in V} chi_{P1}(Psi_{h1,h2}(r_{P1} + G))
        nondeg_z = []
        nondeg_mean_abs_single = []
        diag_frac = 0.0
        for h1, h2 in h_pairs:
            sh1 = p_mul(h1, R1, p)
            sh2 = p_mul(h2, R2, p)
            # Precompute shifted indices in V once!
            idx00 = list(range(vsize))
            idx10 = [v_to_idx[p_poly_to_int(p_add(G, sh1, p), p)] for G in V]
            idx01 = [v_to_idx[p_poly_to_int(p_add(G, sh2, p), p)] for G in V]
            sh12 = p_add(sh1, sh2, p)
            idx11 = [v_to_idx[p_poly_to_int(p_add(G, sh12, p), p)] for G in V]
            per_p1 = []
            for row in c_tables:
                sp = 0
                for gi in idx00:
                    sp += row[gi] * row[idx10[gi]] * row[idx01[gi]] * row[idx11[gi]]
                per_p1.append(sp)
            tot = sum(per_p1)
            if p_is_zero(h1) and p_is_zero(h2):
                diag_frac = tot / (len(p1_list) * vsize)
            else:
                z = abs(tot) / (math.sqrt(len(p1_list)) * math.sqrt(vsize))
                nondeg_z.append(round(z, 4))
                nondeg_mean_abs_single.append(sum(abs(x) for x in per_p1) / (len(p1_list) * math.sqrt(vsize)))
        out["p1_averaged_vdc"].append({
            "n": n, "d1": d1, "r_degs": r_degs,
            "N_P1": len(p1_list), "V_size": vsize,
            "m_over_d1": round(kv / d1, 4),
            "diag_frac_of_V": round(diag_frac, 4),
            "nondeg_z_P1_avg": nondeg_z,
            "mean_nondeg_z": round(sum(nondeg_z) / len(nondeg_z), 4),
            "mean_single_P1_abs_over_sqrtV": round(sum(nondeg_mean_abs_single) / len(nondeg_mean_abs_single), 4),
            "single_P1_weil_bound_over_V": round((7 * (p ** (d1 / 2))) / vsize, 3),
        })
    return out


# ==============================================================================
# Suite 6: Gate-1 Adversary Check (A2_CHAR_REAL, A2_CHAR_COMPLEX, PARITY, SELBERG)
# ==============================================================================

def run_suite_6() -> dict:
    rng = random.Random(21006)
    p = 5
    n = 7  # exhaustive 3,125 Q x 25 G = 78,125 F (fast, exact!)
    kv = 2
    V = all_V(kv, p)
    vsize = len(V)
    Q_list = all_I_monic(n, p)
    N_Q = len(Q_list)

    # Precompute f values for every F in M_7
    # Adversaries:
    #   TRUE_MU: mu(F)
    #   A2_CHAR_REAL: cos(2*pi*a_2(F)/5)
    #   A2_CHAR_COMPLEX: e_5(a_2(F))
    #   PARITY_LIOUVILLE: (-1)^{Omega(F)}
    #   SELBERG_EVEN: (1_{deg>=2 rough}(F) * (1 + lambda(F))) centered to mean 0
    #   ZERO_SHIFT: mu(I(Q)+G^5) replaced by chi_Q(G(G+1)) (r=0)
    names = ["TRUE_MU", "A2_CHAR_REAL", "A2_CHAR_COMPLEX", "PARITY_LIOUVILLE", "SELBERG_EVEN", "ZERO_SHIFT"]
    sums: dict[str, complex] = {k: 0j for k in names}
    m2s: dict[str, float] = {k: 0.0 for k in names}

    # Precompute all monic irreducibles of deg <= 3 over F_5 for ultra-fast big_omega(deg 7)!
    small_irreds: list[list[int]] = []
    for deg_i in (1, 2, 3):
        for k in range(p ** deg_i):
            cand = p_poly_from_int(k, deg_i, p) + [1]
            if p_is_irred(cand, p):
                small_irreds.append(cand)

    def fast_big_omega_deg7(F: list[int]) -> tuple[int, bool]:
        """Exact (Omega(F), is_z1_rough) for monic deg-7 F over F_5."""
        rem = F[:]
        omega = 0
        z1_rough = True
        for ir in small_irreds:
            di = len(ir) - 1
            if di > (len(rem) - 1) // 2:
                break
            while len(rem) - 1 >= di:
                q_pol, r_pol = p_divmod(rem, ir, p)
                if p_is_zero(r_pol):
                    rem = q_pol
                    omega += 1
                    if di == 1:
                        z1_rough = False
                else:
                    break
        if len(rem) - 1 >= 1:
            omega += 1
        return omega, z1_rough

    sel_raw_sum = 0
    tot_F = 0
    fds = []
    cache_s_raw: dict[int, int] = {}
    cache_lam: dict[int, int] = {}
    for q0 in Q_list:
        fd = build_frob_data(q0, n, p, rng)
        fds.append(fd)
        for G in V:
            F = p_add(fd["I_Q"], p_pow5(G, p), p)
            fid = p_poly_to_int(F, p)
            tot_F += 1
            om, rough = fast_big_omega_deg7(F)
            lam = -1 if (om & 1) else 1
            cache_lam[fid] = lam
            v = (1 + lam) if rough else 0
            cache_s_raw[fid] = v
            sel_raw_sum += v
    sel_mean = sel_raw_sum / tot_F

    # Fixed-R sample on n=7 (d1=4, dR=2)
    R_fix = [2, 0, 1]  # T^2 + 2 is irred mod 5 (no roots: 2,3,1,1,3)
    assert p_is_irred(R_fix, p)
    p1_fix_set = set()
    x0, basis = linear_solve_affine_P1(R_fix, n, p)
    for k in range(p ** len(basis)):
        P1 = x0[:]
        tmp = k
        for b in basis:
            tmp, c = divmod(tmp, p)
            if c:
                P1 = p_add(P1, p_scale(b, c, p), p)
        if p_is_irred(P1, p) and p_gcd(P1, R_fix, p) == [1]:
            p1_fix_set.add(p_poly_to_int(p_mul(P1, R_fix, p), p))
    fix_R_sums: dict[str, complex] = {k: 0j for k in names}

    for fd in fds:
        q0 = fd["q0"]
        in_fix = p_poly_to_int(q0, p) in p1_fix_set
        sig_mu = sigma_from_data(fd, V, p)
        sig_zero = sigma_from_data(fd, V, p, r_override=[0])
        sig_a2r = 0.0
        sig_a2c = 0j
        sig_lam = 0
        sig_sel = 0.0
        for G in V:
            F = p_add(fd["I_Q"], p_pow5(G, p), p)
            F1 = p_add(F, [1], p)
            fid = p_poly_to_int(F, p)
            fid1 = p_poly_to_int(F1, p)
            a2 = F[2] if len(F) > 2 else 0
            a2_1 = F1[2] if len(F1) > 2 else 0
            sig_a2r += math.cos(2 * math.pi * a2 / p) * math.cos(2 * math.pi * a2_1 / p)
            sig_a2c += e_p(a2, p) * e_p(a2_1, p)
            sig_lam += cache_lam[fid] * cache_lam[fid1]
            sig_sel += (cache_s_raw[fid] - sel_mean) * (cache_s_raw[fid1] - sel_mean)

        vals = {
            "TRUE_MU": complex(sig_mu, 0),
            "A2_CHAR_REAL": complex(sig_a2r, 0),
            "A2_CHAR_COMPLEX": sig_a2c,
            "PARITY_LIOUVILLE": complex(sig_lam, 0),
            "SELBERG_EVEN": complex(sig_sel, 0),
            "ZERO_SHIFT": complex(sig_zero, 0),
        }
        for k, v in vals.items():
            sums[k] += v
            m2s[k] += (v.real * v.real + v.imag * v.imag)
            if in_fix:
                fix_R_sums[k] += v

    res = {"n": n, "p": p, "N_Q": N_Q, "V_size": vsize, "N_F": tot_F,
           "fixed_R_N_P1": len(p1_fix_set), "selberg_raw_mean": round(sel_mean, 5), "models": {}}
    for k in names:
        res["models"][k] = {
            "S2_over_NF": round(abs(sums[k]) / tot_F, 6),
            "S2_signed_real": round(sums[k].real, 3),
            "M2_over_NQ_V": round(m2s[k] / (N_Q * vsize), 5),
            "M2_over_NQ_V2": round(m2s[k] / (N_Q * vsize * vsize), 6),
            "fixed_R_mean_over_V": round(abs(fix_R_sums[k]) / (len(p1_fix_set) * vsize), 5),
        }
    return res


def main() -> None:
    t0 = time.time()
    s0 = run_suite_0()
    t1 = time.time()
    print(f"[Suite 0] violations={s0['violations']} ({t1 - t0:.2f}s)", flush=True)
    s1 = run_suite_1()
    t2 = time.time()
    print(f"[Suite 1] done ({t2 - t1:.2f}s)", flush=True)
    s2 = run_suite_2()
    t3 = time.time()
    print(f"[Suite 2] done ({t3 - t2:.2f}s)", flush=True)
    s3 = run_suite_3()
    t4 = time.time()
    print(f"[Suite 3] done ({t4 - t3:.2f}s)", flush=True)
    s4 = run_suite_4()
    t5 = time.time()
    print(f"[Suite 4] done ({t5 - t4:.2f}s)", flush=True)
    s5 = run_suite_5()
    t6 = time.time()
    print(f"[Suite 5] done ({t6 - t5:.2f}s)", flush=True)
    s6 = run_suite_6()
    t7 = time.time()
    print(f"[Suite 6] done ({t7 - t6:.2f}s) | total={t7 - t0:.2f}s", flush=True)

    total_viol = s0["violations"]
    for row in s2["fixed_P1_vary_R"]:
        total_viol += row["linearity_violations"]
    for row in s5["cs_checks"]:
        total_viol += row["cs_violations"]

    payload = {
        "meta": {
            "author": "nap",
            "wave": "S21-1",
            "runtime_sec": round(t7 - t0, 3),
            "total_violations": total_viol,
        },
        "suite0_identities": s0,
        "suite1_S2_by_d1": s1,
        "suite2_angle_A_bilinear": s2,
        "suite3_angle_B_moments_kl_dual": s3,
        "suite4_tilde_r0_distribution": s4,
        "suite5_angle_C_hybrid_vdc": s5,
        "suite6_gate1_adversaries": s6,
    }

    out_path = pathlib.Path(__file__).resolve().parent.parent / "results" / "s21_1_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Saved: {out_path.name} | total_violations={total_viol}")


if __name__ == "__main__":
    main()
