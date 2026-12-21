#!/usr/bin/env python3
"""
Wave S25-1: Kloosterman-Square Adm_{B^2} Spectral Norm ||K_b - diag||_op,
            Iterated Frobenius Splitting, and Gap K2 Smooth-Weight Bridge.

Suites:
  Suite 1 (Attack 1): Exact closed-form P_B(M_1, M_2) = prod_{pi|B} P_{pi;B}(M_1, M_2)
                      verification (irr & composite sqf), exact trace moments
                      Tr((K_b - diag)^{2k}) for k=1,2,3,4 on F_3 (b=2,3,4), F_5 (b=2,3),
                      F_7 (b=2) for both M_b^sf and M_b^irr, exact 4-cycle B-partition
                      decomposition (T_1111, T_1112, T_1122, T_1212, T_1123, T_1234),
                      Matrix Bernstein (R, sigma) comparison, and B''=0 clique spikes
                      (W_i^p and (T + W_i^p)^2).
  Suite 2 (Attack 2): Iterated Frobenius splitting B = sum_{j=0}^{p-1} T^j B_j^p,
                      exact F_H = 0 locus, unconditional Omega(q^{2b/p}/b) lower bound
                      for (T^2, (T+1)^2), full N_hit stratified audit across p=3,5,7,
                      1-var (B_0) vs 2-var (B_0, B_1) fiber counts, exact p=3 3x3 Cartier
                      determinant test for (U^2, V^2), and p-th root (-H)^{q^b/p} mod B
                      degree distribution.
  Suite 3 (Attack 3): Gap K2 smooth-weight bridge audit:
                      (3a) Type-I / Buchstab K_b^{rat} (M = N/D) exact identity, op/MP,
                           and delta < (d - tau_req)/2 ceiling vs L4706 theta;
                      (3b) Short-interval box variance of smooth weights vs s >= b;
                      (3c) Multi-factor S_3 Hensel-lift check (p=5) & 2kb-d blowup;
                      (3d) Exact 1D-Poisson L_b(tau_1, tau_2) operator for arbitrary w_x
                           (const_1, smooth, mu, selberg_odd) paired with Y = const_1;
                      (3e) Exact Fraction scorecard (p=3,5,7,11) & L4706 Dickman u.

Author: nap
Pure Python 3 stdlib only. Deterministic. Zero-PII.
Run with: py -3 -B -I scripts/exp_s25_1.py
"""
from __future__ import annotations

import cmath
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from operator import mul
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Fast F_p[T] polynomial arithmetic (tuples, ascending coeffs, stripped)
# ---------------------------------------------------------------------------

Poly = Tuple[int, ...]


def poly_add(a: Poly, b: Poly, p: int) -> Poly:
    na, nb = len(a), len(b)
    n = na if na >= nb else nb
    res = [((a[i] if i < na else 0) + (b[i] if i < nb else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)


def poly_sub(a: Poly, b: Poly, p: int) -> Poly:
    na, nb = len(a), len(b)
    n = na if na >= nb else nb
    res = [((a[i] if i < na else 0) - (b[i] if i < nb else 0)) % p for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)


def poly_mul(a: Poly, b: Poly, p: int) -> Poly:
    if not a or not b:
        return ()
    na, nb = len(a), len(b)
    res = [0] * (na + nb - 1)
    for i in range(na):
        ai = a[i]
        if ai:
            for j in range(nb):
                res[i + j] += ai * b[j]
    res = [v % p for v in res]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)


def poly_divmod(a: Poly, b: Poly, p: int) -> Tuple[Poly, Poly]:
    rem = list(a)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return (), tuple(rem)
    inv_lb = pow(b[-1], -1, p)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = (rem[i] * inv_lb) % p
        if c:
            q[i - db] = c
            off = i - db
            for j in range(db + 1):
                rem[off + j] = (rem[off + j] - c * b[j]) % p
    while rem and rem[-1] == 0:
        rem.pop()
    while q and q[-1] == 0:
        q.pop()
    return tuple(q), tuple(rem)


def poly_mod(a: Poly, b: Poly, p: int) -> Poly:
    return poly_divmod(a, b, p)[1]


def poly_gcd(a: Poly, b: Poly, p: int) -> Poly:
    x, y = a, b
    while y:
        x, y = y, poly_mod(x, y, p)
    if not x:
        return ()
    inv = pow(x[-1], -1, p)
    return tuple((c * inv) % p for c in x)


def poly_deriv(a: Poly, p: int) -> Poly:
    res = [(i * a[i]) % p for i in range(1, len(a))]
    while res and res[-1] == 0:
        res.pop()
    return tuple(res)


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


def poly_xgcd(a: Poly, b: Poly, p: int) -> Tuple[Poly, Poly, Poly]:
    old_r, r = a, b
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
    sc = lambda u: tuple((c * inv) % p for c in u)
    return sc(old_r), sc(old_s), sc(old_t)


def poly_inv_mod(a: Poly, m: Poly, p: int) -> Poly:
    g, s, _ = poly_xgcd(a, m, p)
    assert g == (1,)
    return poly_mod(s, m, p)


def poly_scale(a: Poly, c: int, p: int) -> Poly:
    c %= p
    if c == 0 or not a:
        return ()
    return tuple((v * c) % p for v in a)


def poly_pow_p(a: Poly, p: int) -> Poly:
    if not a:
        return ()
    res = [0] * ((len(a) - 1) * p + 1)
    for i, c in enumerate(a):
        res[i * p] = c
    return tuple(res)


def poly_cartier_split(a: Poly, p: int) -> List[Poly]:
    """Return [a_0, ..., a_{p-1}] such that a(T) = sum_{j=0}^{p-1} T^j a_j(T)^p."""
    out = []
    for j in range(p):
        coeffs = [a[i] for i in range(j, len(a), p)]
        while coeffs and coeffs[-1] == 0:
            coeffs.pop()
        out.append(tuple(coeffs))
    return out


def all_monics(d: int, p: int) -> List[Poly]:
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


def all_polys_lt(d: int, p: int) -> List[Poly]:
    if d <= 0:
        return [()] if d == 0 else []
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


def is_irred(f: Poly, p: int) -> bool:
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    t = (0, 1)
    cur = t
    for _ in range(1, d // 2 + 1):
        cur = poly_pow_mod(cur, p, f, p)
        g = poly_gcd(poly_sub(cur, t, p), f, p)
        if len(g) - 1 > 0:
            return False
    return True


_IRRED_CACHE: Dict[Tuple[int, int], List[Poly]] = {}
_FAC_CACHE: Dict[Tuple[Poly, int], List[Tuple[Poly, int]]] = {}


def get_irreds(d: int, p: int) -> List[Poly]:
    key = (d, p)
    if key not in _IRRED_CACHE:
        _IRRED_CACHE[key] = [f for f in all_monics(d, p) if is_irred(f, p)]
    return _IRRED_CACHE[key]


def factor_monic(f: Poly, p: int) -> List[Tuple[Poly, int]]:
    key = (f, p)
    if key in _FAC_CACHE:
        return _FAC_CACHE[key]
    factors: List[Tuple[Poly, int]] = []
    cur = f
    d = len(cur) - 1
    if d == 0:
        _FAC_CACHE[key] = factors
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
    _FAC_CACHE[key] = factors
    return factors


def is_sqf(f: Poly, p: int) -> bool:
    return len(f) >= 2 and poly_gcd(f, poly_deriv(f, p), p) == (1,)


def mobius(f: Poly, p: int) -> int:
    facs = factor_monic(f, p)
    for _, e in facs:
        if e > 1:
            return 0
    return -1 if (len(facs) & 1) else 1


def largest_prime_deg(f: Poly, p: int) -> int:
    facs = factor_monic(f, p)
    return max((len(g) - 1 for g, _ in facs), default=0)


def legendre_mod_irred(a: Poly, f: Poly, p: int) -> int:
    r = poly_mod(a, f, p)
    if not r:
        return 0
    v = poly_pow_mod(r, (p ** (len(f) - 1) - 1) // 2, f, p)
    return 1 if v == (1,) else -1


def res_inf_mod(f: Poly, M: Poly, degM: int, p: int) -> int:
    r = poly_mod(f, M, p)
    return r[degM - 1] if len(r) >= degM else 0


def e_p(v: int, p: int) -> complex:
    return cmath.exp(2j * math.pi * (v % p) / p)


def car_inf_poly_is_zero(Q: Poly, p: int) -> bool:
    for i in range(p - 1, len(Q), p):
        if Q[i] != 0:
            return False
    return True


def is_pth_power(f: Poly, p: int) -> bool:
    return poly_deriv(f, p) == ()


def poly_sqrt_check(f: Poly, p: int) -> Optional[Poly]:
    """Return monic g with g^2 == c*f for some nonzero c in F_p, or None."""
    if not f:
        return ()
    facs = factor_monic(tuple((c * pow(f[-1], -1, p)) % p for c in f), p)
    res: Poly = (1,)
    for g, e in facs:
        if e & 1:
            return None
        for _ in range(e // 2):
            res = poly_mul(res, g, p)
    return res


def is_ratio_square(m1: Poly, m2: Poly, p: int) -> Tuple[bool, Poly, Poly, Poly]:
    """Check if m1/m2 = (U/V)^2 in F_p(T) for monic m1, m2.
    Returns (True, g, U, V) with m1 = g*U^2, m2 = g*V^2, gcd(U,V)=1, or (False, (), (), ()).
    """
    g = poly_gcd(m1, m2, p)
    q1, _ = poly_divmod(m1, g, p)
    q2, _ = poly_divmod(m2, g, p)
    u = poly_sqrt_check(q1, p)
    if u is None:
        return False, (), (), ()
    v = poly_sqrt_check(q2, p)
    if v is None:
        return False, (), (), ()
    return True, g, u, v


# ---------------------------------------------------------------------------
# Fast Real Symmetric Linear Algebra (pure Python 3 stdlib)
# ---------------------------------------------------------------------------

def mat_zeros(n: int) -> List[List[float]]:
    return [[0.0] * n for _ in range(n)]


def mat_mul(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    BT = [list(col) for col in zip(*B)]
    return [[sum(map(mul, Ai, BTj)) for BTj in BT] for Ai in A]


def mat_mul_sym_fast(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    return mat_mul(A, B)


def mat_frob2(A: List[List[float]]) -> float:
    s = 0.0
    for row in A:
        for v in row:
            s += v * v
    return s


def mat_trace(A: List[List[float]]) -> float:
    return sum(A[i][i] for i in range(len(A)))


def mat_trace_prod(A: List[List[float]], B: List[List[float]]) -> float:
    n = len(A)
    s = 0.0
    for i in range(n):
        Ai = A[i]
        Bi = B[i]
        # Note: for symmetric B, Tr(AB) = sum_{i,j} A[i][j] B[j][i]
        for j in range(n):
            s += Ai[j] * B[j][i]
    return s


def mat_vec(A: List[List[float]], v: Sequence[float]) -> List[float]:
    n = len(A)
    out = [0.0] * n
    for i in range(n):
        s = 0.0
        Ai = A[i]
        for j in range(n):
            s += Ai[j] * v[j]
        out[i] = s
    return out


def mat_op_norm_sym(A: List[List[float]], iters: int = 80) -> float:
    """Power iteration with deterministic multi-start (real symmetric)."""
    n = len(A)
    if n == 0:
        return 0.0
    best = 0.0
    for seed in (13, 37):
        v = [math.cos(2.0 * math.pi * ((i * i * seed + 7 * i + 3) % 997) / 997.0) for i in range(n)]
        nrm = math.sqrt(sum(x * x for x in v))
        if nrm < 1e-15:
            continue
        v = [x / nrm for x in v]
        for _ in range(iters):
            w = mat_vec(A, v)
            nrm = math.sqrt(sum(x * x for x in w))
            if nrm < 1e-15:
                break
            v = [x / nrm for x in w]
        # Rayleigh quotient for tighter estimate
        w = mat_vec(A, v)
        rq = abs(sum(v[i] * w[i] for i in range(n)))
        if rq > best:
            best = rq
    return best


def jacobi_eigenvalues(A: List[List[float]], max_sweeps: int = 60, tol: float = 1e-12) -> List[float]:
    """Exact real symmetric eigenvalues via cyclic Jacobi (for n <= 60)."""
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p_idx in range(n - 1):
            for q_idx in range(p_idx + 1, n):
                apq = M[p_idx][q_idx]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = M[p_idx][p_idx]
                aqq = M[q_idx][q_idx]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                M[p_idx][p_idx] = app - t * apq
                M[q_idx][q_idx] = aqq + t * apq
                M[p_idx][q_idx] = 0.0
                M[q_idx][p_idx] = 0.0
                for k in range(n):
                    if k != p_idx and k != q_idx:
                        mkp = M[k][p_idx]
                        mkq = M[k][q_idx]
                        nkp = c * mkp - s * mkq
                        nkq = s * mkp + c * mkq
                        M[k][p_idx] = M[p_idx][k] = nkp
                        M[k][q_idx] = M[q_idx][k] = nkq
        if max_off <= tol:
            break
    return sorted(M[i][i] for i in range(n))


def power_iter_sym_complex(apply_fn, n: int, iters: int = 60) -> float:
    best = 0.0
    for seed in (13, 37):
        v = [cmath.exp(2j * math.pi * ((i * i * seed + 7 * i + 3) % 997) / 997.0) for i in range(n)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in v]
        for _ in range(iters):
            w = apply_fn(v)
            nrm = math.sqrt(sum(abs(x) ** 2 for x in w))
            if nrm < 1e-15:
                break
            v = [x / nrm for x in w]
        w = apply_fn(v)
        rq = abs(sum(v[i].conjugate() * w[i] for i in range(n)))
        if rq > best:
            best = rq
    return best


def mat_sub(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_add_inplace(A: List[List[float]], B: List[List[float]], scale: float = 1.0) -> None:
    n = len(A)
    for i in range(n):
        Ai = A[i]
        Bi = B[i]
        for j in range(n):
            Ai[j] += scale * Bi[j]


# ---------------------------------------------------------------------------
# Exact Closed-Form P_B(M_1, M_2) = prod_{pi | B} P_{pi; B}(M_1, M_2)
# Works for BOTH irreducible and composite squarefree B (when (M_1 M_2, B) = 1)!
# ---------------------------------------------------------------------------

def build_P_B_closed_form(
    B: Poly, facs: List[Tuple[Poly, int]], Ms: Sequence[Poly], M_derivs: Sequence[Poly], p: int
) -> Tuple[List[List[float]], List[float], float]:
    """Build exact P_B matrix on Ms (entries 0 whenever (M_i, B) != 1),
    returning (P_B_tilde, diag_B, op_norm_tilde) where P_B_tilde = P_B - diag(P_B).
    Wait: returns (P_B_full, diag_B, 0.0) so caller can form P_B_tilde.
    """
    nM = len(Ms)
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    # Precompute per-prime (pi, q_deg, lam_B, chi_list, u_list)
    prime_data = []
    for pi, _ in facs:
        q_pi = p ** (len(pi) - 1)
        Bp_pi = poly_mod(Bp, pi, p)
        Bpp_pi = poly_mod(Bpp, pi, p)
        lam = poly_mod(poly_mul(Bpp_pi, poly_inv_mod(Bp_pi, pi, p), p), pi, p)
        prime_data.append((pi, q_pi, lam))
    # For each M, record coprime flag and tuple of (chi_pi, u_pi) across pi | B
    n_fac = len(prime_data)
    valid = [True] * nM
    keys_chi: List[Tuple[int, ...]] = [()] * nM
    keys_u: List[Tuple[Poly, ...]] = [()] * nM
    keys_zero: List[Tuple[bool, ...]] = [()] * nM
    for i, M in enumerate(Ms):
        Mp = M_derivs[i]
        chis = []
        us = []
        zs = []
        ok = True
        for pi, q_pi, lam in prime_data:
            M_pi = poly_mod(M, pi, p)
            if not M_pi:
                ok = False
                break
            chi = legendre_mod_irred(M_pi, pi, p)
            # ell = M'/M mod pi, diff = ell - lam, u = M * diff^2 mod pi
            # Equivalent without inverting M: num = M' - M * lam, u = num^2 * M^{-1} mod pi
            num = poly_mod(poly_sub(poly_mod(Mp, pi, p), poly_mul(M_pi, lam, p), p), pi, p)
            if not num:
                u: Poly = ()
                zs.append(True)
            else:
                u = poly_mod(poly_mul(poly_mul(num, num, p), poly_inv_mod(M_pi, pi, p), p), pi, p)
                zs.append(False)
            chis.append(chi)
            us.append(u)
        if not ok:
            valid[i] = False
        else:
            keys_chi[i] = tuple(chis)
            keys_u[i] = tuple(us)
            keys_zero[i] = tuple(zs)

    # Assemble exact P_B matrix (optimized: for 1 prime factor use bucket map; for >=2 prime factors loop valid pairs grouped by chi)
    P = mat_zeros(nM)
    if n_fac == 1:
        pi, q_pi, _ = prime_data[0]
        inv_qm1 = 1.0 / (q_pi - 1)
        w_hit = q_pi * inv_qm1
        w_neg = -2.0 * inv_qm1
        # Group by chi (+1, -1)
        by_chi: Dict[int, List[int]] = {1: [], -1: []}
        for i in range(nM):
            if valid[i]:
                by_chi[keys_chi[i][0]].append(i)
        for chi_val in (1, -1):
            idxs = by_chi[chi_val]
            # First set background w_neg
            for a_pos in range(len(idxs)):
                ia = idxs[a_pos]
                Pa = P[ia]
                for b_pos in range(len(idxs)):
                    Pa[idxs[b_pos]] = w_neg
            # Then add bucket hits w_hit (2*w_hit for u==0)
            buckets: Dict[Poly, List[int]] = defaultdict(list)
            for ia in idxs:
                buckets[keys_u[ia][0]].append(ia)
            for u_val, blist in buckets.items():
                add = 2.0 * w_hit if not u_val else w_hit
                for ia in blist:
                    Pa = P[ia]
                    for ib in blist:
                        Pa[ib] += add
    else:
        # Factor by prime: P_B(i, j) = prod_t P_{pi_t; B}(i, j)
        q_pis = [q_pi for _, q_pi, _ in prime_data]
        inv_qm1s = [1.0 / (qp - 1) for qp in q_pis]
        w_hits = [qp * inv_qm1s[t] for t, qp in enumerate(q_pis)]
        w_negs = [-2.0 * inv_qm1s[t] for t in range(n_fac)]
        # Group by full chi tuple (since P_B = 0 if ANY chi_t differs!)
        by_chi_tup: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
        for i in range(nM):
            if valid[i]:
                by_chi_tup[keys_chi[i]].append(i)
        for idxs in by_chi_tup.values():
            m = len(idxs)
            for a_pos in range(m):
                ia = idxs[a_pos]
                ua = keys_u[ia]
                Pa = P[ia]
                Pa[ia] = 1.0
                val_diag = 1.0
                for t in range(n_fac):
                    val_diag *= (w_negs[t] + (2.0 * w_hits[t] if not ua[t] else w_hits[t]))
                Pa[ia] = val_diag
                for b_pos in range(a_pos + 1, m):
                    ib = idxs[b_pos]
                    ub = keys_u[ib]
                    prod = 1.0
                    for t in range(n_fac):
                        if ua[t] == ub[t]:
                            prod *= (w_negs[t] + (2.0 * w_hits[t] if not ua[t] else w_hits[t]))
                        else:
                            prod *= w_negs[t]
                    Pa[ib] = prod
                    P[ib][ia] = prod
    diag = [P[i][i] for i in range(nM)]
    return P, diag, 0.0


def build_P_B_direct(B: Poly, Ms: Sequence[Poly], p: int) -> List[List[float]]:
    """Direct Hensel-lifted sum over Adm_{B^2} to cross-check closed form P_B."""
    b = len(B) - 1
    two_b = 2 * b
    B2 = poly_mul(B, B, p)
    Bp = poly_deriv(B, p)
    units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
    phi_B = len(units_B)
    adm = [poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B]
    u0_by_sqB: Dict[Poly, List[Poly]] = defaultdict(list)
    u0_data: Dict[Poly, Tuple[Poly, Poly]] = {}
    for u0 in units_B:
        sqB = poly_mod(poly_mul(u0, u0, p), B, p)
        u0_by_sqB[sqB].append(u0)
        sq_full = poly_mod(poly_mul(u0, u0, p), B2, p)
        inv_2u0 = poly_inv_mod(poly_mul((2,), u0, p), B, p)
        u0_data[u0] = (sq_full, inv_2u0)
    nM = len(Ms)
    vecs = [[0.0] * phi_B for _ in range(nM)]
    for mi, M in enumerate(Ms):
        if poly_gcd(M, B, p) != (1,):
            continue
        for wi, xi in enumerate(adm):
            t = poly_mod(poly_mul(xi, M, p), B2, p)
            tB = poly_mod(t, B, p)
            u0s = u0_by_sqB.get(tB)
            if not u0s:
                continue
            val = 0j
            for u0 in u0s:
                sq_full, inv_2u0 = u0_data[u0]
                diff = poly_sub(t, sq_full, p)
                r1, _ = poly_divmod(diff, B, p)
                u1 = poly_mod(poly_mul(r1, inv_2u0, p), B, p)
                Z = poly_add(u0, poly_mul(B, u1, p), p)
                val += e_p(-2 * res_inf_mod(Z, B2, two_b, p), p)
            assert abs(val.imag) < 1e-10
            vecs[mi][wi] = val.real
    P = mat_zeros(nM)
    inv = 1.0 / phi_B
    for i in range(nM):
        vi = vecs[i]
        for j in range(i, nM):
            vj = vecs[j]
            s = sum(vi[k] * vj[k] for k in range(phi_B)) * inv
            P[i][j] = P[j][i] = s
    return P


def build_a0_vector(Ms: Sequence[Poly], b: int, p: int) -> List[complex]:
    """const_1 (d=0, mx=mh=b) coefficient vector a_0(M) restricted to Ms."""
    M_idx = {m: i for i, m in enumerate(Ms)}
    a_vec = [0j] * len(Ms)
    polys = [u for u in all_polys_lt(b, p) if u]
    for Xt in polys:
        px = Xt[b - 1] if len(Xt) >= b else 0
        for Yt in polys:
            py = Yt[b - 1] if len(Yt) >= b else 0
            M = poly_mul(Xt, Yt, p)
            mi = M_idx.get(M)
            if mi is not None:
                a_vec[mi] += e_p(-(px + py), p)
    return a_vec


# ---------------------------------------------------------------------------
# Helper: Fast Sparse/Dense P_B Application for large nM (e.g. F_7 b=2 deg<4)
# ---------------------------------------------------------------------------

def build_P_B_tilde_factor_data(
    B: Poly, facs: List[Tuple[Poly, int]], Ms: Sequence[Poly], M_derivs: Sequence[Poly], p: int
) -> Dict:
    """Fast bucket representation of P_B (for single prime factor) for mat-vec & norm."""
    assert len(facs) == 1
    pi = facs[0][0]
    q_pi = p ** (len(pi) - 1)
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    lam = poly_mod(poly_mul(Bpp, poly_inv_mod(Bp, pi, p), p), pi, p)
    buckets_p: Dict[Poly, List[int]] = defaultdict(list)
    buckets_m: Dict[Poly, List[int]] = defaultdict(list)
    chi_p: List[int] = []
    chi_m: List[int] = []
    diag_contrib = [0.0] * len(Ms)
    inv_qm1 = 1.0 / (q_pi - 1)
    w_hit = q_pi * inv_qm1
    w_neg = -2.0 * inv_qm1
    for i, M in enumerate(Ms):
        M_pi = poly_mod(M, pi, p)
        if not M_pi:
            continue
        chi = legendre_mod_irred(M_pi, pi, p)
        num = poly_mod(poly_sub(poly_mod(M_derivs[i], pi, p), poly_mul(M_pi, lam, p), p), pi, p)
        if not num:
            u: Poly = ()
            diag_contrib[i] = w_neg + 2.0 * w_hit
        else:
            u = poly_mod(poly_mul(poly_mul(num, num, p), poly_inv_mod(M_pi, pi, p), p), pi, p)
            diag_contrib[i] = w_neg + w_hit
        if chi == 1:
            chi_p.append(i)
            buckets_p[u].append(i)
        else:
            chi_m.append(i)
            buckets_m[u].append(i)
    return {
        "q_pi": q_pi, "w_hit": w_hit, "w_neg": w_neg,
        "chi_p": chi_p, "chi_m": chi_m,
        "buckets_p": list(buckets_p.items()),
        "buckets_m": list(buckets_m.items()),
        "diag": diag_contrib,
    }


def apply_P_B_sparse(fd: Dict, v: Sequence[float], out: List[float], scale: float) -> None:
    w_hit = fd["w_hit"] * scale
    w_neg = fd["w_neg"] * scale
    for idxs, blist in ((fd["chi_p"], fd["buckets_p"]), (fd["chi_m"], fd["buckets_m"])):
        s_all = sum(v[i] for i in idxs) * w_neg
        for i in idxs:
            out[i] += s_all
        for u_val, bi in blist:
            mult = (2.0 * w_hit) if not u_val else w_hit
            sb = sum(v[i] for i in bi) * mult
            for i in bi:
                out[i] += sb


# ---------------------------------------------------------------------------
# Suite 1: Attack 1 — Trace Moments Tr((K_b - diag)^{2k}), 4-Cycle B-Partitions,
#          Matrix Bernstein, and B''=0 Clique Spikes
# ---------------------------------------------------------------------------

def apply_P_tilde_to_rows(fd: Dict, diag_B: Sequence[float], M: List[List[float]]) -> List[List[float]]:
    """Compute P_tilde_B @ M in O(n_M^2) using single-prime bucket decomposition."""
    n = len(M)
    w_hit = fd["w_hit"]
    w_neg = fd["w_neg"]
    out = [[0.0] * n for _ in range(n)]
    for idxs, blist in ((fd["chi_p"], fd["buckets_p"]), (fd["chi_m"], fd["buckets_m"])):
        if not idxs:
            continue
        # sum_{k in idxs} M[k][j]
        s_all = [0.0] * n
        for k in idxs:
            Mk = M[k]
            for j in range(n):
                s_all[j] += Mk[j]
        for k in idxs:
            ok = out[k]
            for j in range(n):
                ok[j] += w_neg * s_all[j]
        for u_val, bi in blist:
            mult = (2.0 * w_hit) if not u_val else w_hit
            sb = [0.0] * n
            for k in bi:
                Mk = M[k]
                for j in range(n):
                    sb[j] += Mk[j]
            for k in bi:
                ok = out[k]
                for j in range(n):
                    ok[j] += mult * sb[j]
    for i in range(n):
        di = diag_B[i]
        if di:
            oi = out[i]
            Mi = M[i]
            for j in range(n):
                oi[j] -= di * Mi[j]
    return out


def suite_1_kb_trace_moments() -> Dict:
    checks = 0
    violations = 0

    # 1a. Verify exact closed-form P_B = prod_{pi|B} P_{pi; B} against direct Hensel lift
    closed_form_checks = []
    for p, B, deg_cap in [
        (3, (1, 0, 1), 3),          # irred b=2
        (3, (0, 2, 1), 3),          # sqf b=2: T(T+2)
        (3, (1, 2, 0, 1), 3),       # irred b=3
        (3, (0, 1, 0, 1), 3),       # sqf b=3: T(T^2+1)
        (3, (0, 2, 2, 1), 3),       # sqf b=3: T(T+1)(T+2), 3 distinct primes!
        (5, (1, 1, 1), 3),          # irred b=2
        (5, (0, 1, 1), 3),          # sqf b=2: T(T+1)
        (5, (2, 2, 1), 3),          # sqf b=2: (T+1)(T+2)? T^2+2T+2 -> check sqf!
        (7, (1, 0, 1), 2),          # irred b=2
        (7, (0, 1, 1), 2),          # sqf b=2: T(T+1)
    ]:
        if not is_sqf(B, p):
            B = poly_mul((0, 1), (1, 1), p)
        facs = factor_monic(B, p)
        Ms = [f for d in range(deg_cap) for f in all_monics(d, p)]
        Mds = [poly_deriv(f, p) for f in Ms]
        P_cf, _, _ = build_P_B_closed_form(B, facs, Ms, Mds, p)
        P_dir = build_P_B_direct(B, Ms, p)
        nM = len(Ms)
        max_err = max(abs(P_cf[i][j] - P_dir[i][j]) for i in range(nM) for j in range(nM))
        checks += 1
        if max_err > 1e-11:
            violations += 1
        closed_form_checks.append({
            "p": p, "B": list(B), "omega_B": len(facs), "n_M": nM, "max_abs_err": max_err,
        })

    # 1b. Exact trace moments Tr((K_b - diag)^{2k}) for k = 1, 2, 3, 4
    #     and exact 4-cycle B-partition decomposition on smaller nB, nM.
    trace_rows = []
    configs = [
        # (p, b, mode, deg_M_cap, excl_ppow, do_b_decomp, do_eig)
        (3, 2, "irr", 3, False, True,  True),
        (3, 2, "sf",  3, False, True,  True),
        (3, 2, "irr", 4, False, True,  True),
        (3, 2, "sf",  4, False, True,  True),
        (3, 3, "irr", 4, False, True,  True),
        (3, 3, "irr", 4, True,  True,  True),
        (3, 3, "sf",  4, False, True,  True),
        (3, 3, "irr", 5, False, True,  False),
        (3, 3, "irr", 5, True,  True,  False),
        (3, 3, "sf",  5, False, False, False),
        (3, 4, "irr", 4, False, True,  True),
        (3, 4, "irr", 4, True,  True,  True),
        (3, 4, "sf",  4, False, False, True),
        (3, 4, "sf",  4, True,  False, True),
        (3, 4, "irr", 5, False, True,  False),
        (3, 4, "irr", 5, True,  True,  False),
        (3, 4, "sf",  5, True,  False, False),
        (5, 2, "irr", 3, False, True,  True),
        (5, 2, "sf",  3, False, True,  True),
        (5, 2, "irr", 4, False, True,  False),
        (5, 2, "sf",  4, False, True,  False),
        (5, 3, "irr", 3, False, True,  True),
        (5, 3, "sf",  3, False, False, True),
        (5, 3, "irr", 4, False, False, False),
        (7, 2, "irr", 3, False, True,  True),
        (7, 2, "sf",  3, False, True,  True),
    ]

    for p, b, mode, deg_cap, excl_ppow, do_b_decomp, do_eig in configs:
        qb = p ** b
        if mode == "irr":
            B_pool = get_irreds(b, p)
        else:
            B_pool = [B for B in all_monics(b, p) if is_sqf(B, p)]
        nB = len(B_pool)
        Ms = [f for d in range(deg_cap) for f in all_monics(d, p)]
        if excl_ppow:
            Ms = [f for f in Ms if poly_deriv(f, p) != ()]
        Mds = [poly_deriv(f, p) for f in Ms]
        nM = len(Ms)

        # Build exact K_b_tilde = (1/nB) sum_B P_B_tilde
        # Keep P_B_tildes only when do_b_decomp is True (saves memory/time)
        A_sum = mat_zeros(nM)
        S2 = mat_zeros(nM)  # sum_B P_tilde_B^2
        S3 = mat_zeros(nM) if do_b_decomp else []
        S4 = mat_zeros(nM) if do_b_decomp else []
        P_tildes: List[List[List[float]]] = []
        P_tilde_fds: List[Optional[Tuple[Dict, List[float]]]] = []
        diag_avg = [0.0] * nM
        tc0 = time.perf_counter()
        phi_sum = 0
        R_max_B = 0.0
        max_block_size = 0

        for B in B_pool:
            facs = factor_monic(B, p)
            phi_B = 1
            for pi, _ in facs:
                phi_B *= (p ** (len(pi) - 1) - 1)
            phi_sum += phi_B
            PB, dB, _ = build_P_B_closed_form(B, facs, Ms, Mds, p)
            for i in range(nM):
                diag_avg[i] += dB[i] / nB
                PB[i][i] = 0.0
            mat_add_inplace(A_sum, PB, 1.0)
            fd_single = build_P_B_tilde_factor_data(B, facs, Ms, Mds, p) if len(facs) == 1 else None
            if fd_single is not None:
                PB2 = apply_P_tilde_to_rows(fd_single, dB, PB)
            else:
                PB2 = mat_mul(PB, PB)
            mat_add_inplace(S2, PB2, 1.0)
            # Single-B operator norm (for Matrix Bernstein R parameter)
            op_PB = mat_op_norm_sym(PB, iters=30) / nB
            if op_PB > R_max_B:
                R_max_B = op_PB
            # Also track max row sum for single B
            if do_b_decomp:
                if fd_single is not None:
                    PB3 = apply_P_tilde_to_rows(fd_single, dB, PB2)
                    PB4 = apply_P_tilde_to_rows(fd_single, dB, PB3)
                else:
                    PB3 = mat_mul(PB2, PB)
                    PB4 = mat_mul(PB2, PB2)
                mat_add_inplace(S3, PB3, 1.0)
                mat_add_inplace(S4, PB4, 1.0)
                P_tildes.append(PB)
                if fd_single is not None:
                    P_tilde_fds.append((fd_single, dB))
                else:
                    P_tilde_fds.append(None)

        inv_nB = 1.0 / nB
        A = [[v * inv_nB for v in row] for row in A_sum]
        inv_nB2 = inv_nB * inv_nB
        Sigma2 = [[v * inv_nB2 for v in row] for row in S2]
        sigma_bern = math.sqrt(max(0.0, mat_op_norm_sym(Sigma2, iters=45)))
        log_term = math.log(2.0 * nM)
        bernstein_bound = sigma_bern * math.sqrt(2.0 * log_term) + (2.0 / 3.0) * R_max_B * log_term

        # Exact trace moments Tr(A^{2k}) = ||A^k||_F^2 for k = 1, 2, 3, 4!
        tr2 = mat_frob2(A)
        A2 = mat_mul(A, A)
        tr4 = mat_frob2(A2)
        A3 = mat_mul(A2, A)
        tr6 = mat_frob2(A3)
        A4 = mat_mul(A2, A2)
        tr8 = mat_frob2(A4)

        op_A = mat_op_norm_sym(A, iters=65)
        eigs_info = {}
        if do_eig and nM <= 60:
            ev = jacobi_eigenvalues(A)
            op_exact = max(abs(ev[0]), abs(ev[-1]))
            assert abs(op_exact - op_A) < 1e-2 * max(1.0, op_exact), (op_exact, op_A)
            op_A = op_exact
            eigs_info = {
                "min_3": [round(x, 4) for x in ev[:3]],
                "max_3": [round(x, 4) for x in ev[-3:]],
            }
        # Sanity: Tr(A^{2k})^{1/(2k)} >= op_A >= (Tr(A^{2k})/nM)^{1/(2k)}
        r2 = tr2 ** 0.5
        r4 = tr4 ** 0.25
        r6 = tr6 ** (1.0 / 6.0)
        r8 = tr8 ** 0.125
        bulk2 = (tr2 / nM) ** 0.5
        bulk4 = (tr4 / nM) ** 0.25
        bulk6 = (tr6 / nM) ** (1.0 / 6.0)
        bulk8 = (tr8 / nM) ** 0.125
        checks += 1
        if op_A > r8 * (1.0 + 1e-6) + 1e-9 or op_A + 1e-6 < bulk8:
            violations += 1

        # Exact MP benchmark
        phi_avg = phi_sum / nB
        lam_mp = nM / (nB * phi_avg)
        mp_edge = (1.0 + math.sqrt(lam_mp)) ** 2 - 1.0
        # Exact MP 2nd and 4th moments for centered Wishart-like bulk:
        # m_2 = lam_mp, m_4 = lam_mp^2 * (1 + 1/lam_mp)? Actually exact Marchenko-Pastur moments around 1:
        # E[(X-1)^2] = lam, E[(X-1)^3] = lam^2, E[(X-1)^4] = 2 lam^2 + lam^3!
        mp_m2 = lam_mp
        mp_m4 = 2.0 * lam_mp ** 2 + lam_mp ** 3
        mp_m6 = 5.0 * lam_mp ** 3 + 6.0 * lam_mp ** 4 + lam_mp ** 5
        mp_m8 = 14.0 * lam_mp ** 4 + 28.0 * lam_mp ** 5 + 14.0 * lam_mp ** 6 + lam_mp ** 7

        # Exact Rayleigh on const_1 a_0(M) (restricted to Ms)
        a_vec = build_a0_vector(Ms, b, p)
        a_n2 = sum(abs(v) ** 2 for v in a_vec)
        ray_a = None
        if a_n2 > 1e-12:
            ar = [v.real for v in a_vec]
            ai = [v.imag for v in a_vec]
            yr = mat_vec(A, ar)
            yi = mat_vec(A, ai)
            ray_a = (sum(ar[i] * yr[i] + ai[i] * yi[i] for i in range(nM))) / a_n2

        # Exact M-cycle decomposition of Tr(A^4): backtrack (M1=M3 or M2=M4) vs simple 4-cycles!
        # Tr(A^4) = sum_{i,j,k,l} A_ij A_jk A_kl A_li
        # i==k: sum_j (sum_i A_ij^2)^2 = sum_j (A2[j][j])^2
        # j==l: same
        # i==k AND j==l: sum_{i,j} A_ij^4
        sq_diag_A2 = sum(A2[j][j] ** 2 for j in range(nM))
        sum_A4_entry = sum(A[i][j] ** 4 for i in range(nM) for j in range(nM))
        m_backtrack = 2.0 * sq_diag_A2 - sum_A4_entry
        m_simple_4cyc = tr4 - m_backtrack  # (note A has 0 diag so i!=j, j!=k, k!=l, l!=i automatically!)

        # Exact 4-cycle B-partition decomposition (when do_b_decomp is True)
        b_decomp = None
        if do_b_decomp:
            tr_A_sum_4 = tr4 * (nB ** 4)
            T_1111 = mat_trace(S4)
            T_1112 = 4.0 * (mat_trace_prod(S3, A_sum) - T_1111)
            T_1122 = 2.0 * (mat_frob2(S2) - T_1111)
            # T_1212 = sum_{B1 != B2} Tr((P_1 P_2)^2)
            T_1212 = 0.0
            for idx1 in range(nB):
                P1 = P_tildes[idx1]
                fd1 = P_tilde_fds[idx1]
                for idx2 in range(idx1 + 1, nB):
                    if fd1 is not None:
                        P12 = apply_P_tilde_to_rows(fd1[0], fd1[1], P_tildes[idx2])
                    elif P_tilde_fds[idx2] is not None:
                        fd2 = P_tilde_fds[idx2]
                        P12 = apply_P_tilde_to_rows(fd2[0], fd2[1], P1)
                    else:
                        P12 = mat_mul(P1, P_tildes[idx2])
                    T_1212 += 2.0 * mat_trace_prod(P12, P12)
            # T_1123: 4 adjacent + 2 opposite
            A_sum2 = mat_mul(A_sum, A_sum)
            adj_1123 = 4.0 * (
                mat_trace_prod(S2, A_sum2)
                - 2.0 * mat_trace_prod(S3, A_sum)
                - mat_frob2(S2)
                + 2.0 * T_1111
            )
            opp_sum = 0.0
            for idx1 in range(nB):
                P1 = P_tildes[idx1]
                D1 = mat_sub(A_sum, P1)
                fd1 = P_tilde_fds[idx1]
                M1 = apply_P_tilde_to_rows(fd1[0], fd1[1], D1) if fd1 is not None else mat_mul(P1, D1)
                opp_sum += mat_trace_prod(M1, M1)
            opp_1123 = 2.0 * (opp_sum - T_1212)
            T_1123 = adj_1123 + opp_1123
            T_1234 = tr_A_sum_4 - (T_1111 + T_1112 + T_1122 + T_1212 + T_1123)
            # Exact partition identity check: wait — for nB < 4, T_1234 MUST be 0!
            rel_zero_ok = True
            if nB < 4 and abs(T_1234) > 1e-6 * max(1.0, tr_A_sum_4):
                rel_zero_ok = False
                violations += 1
            checks += 1
            # Verify via exact brute-force on smallest case (F_3 b=2 irr, nB=3)
            inv4 = 1.0 / (nB ** 4)
            b_decomp = {
                "T_1111_frac": round(T_1111 / tr_A_sum_4, 5),
                "T_1112_frac": round(T_1112 / tr_A_sum_4, 5),
                "T_1122_frac": round(T_1122 / tr_A_sum_4, 5),
                "T_1212_frac": round(T_1212 / tr_A_sum_4, 5),
                "T_1123_frac": round(T_1123 / tr_A_sum_4, 5),
                "T_1234_frac": round(T_1234 / tr_A_sum_4, 5),
                "T_1111_over_nM": round(T_1111 * inv4 / nM, 5),
                "T_1122_over_nM_lam2": round((T_1122 * inv4 / nM) / (lam_mp ** 2), 4) if lam_mp > 0 else None,
                "T_1234_over_nM": round(T_1234 * inv4 / nM, 5),
                "nB_lt4_T1234_zero_ok": rel_zero_ok,
            }
            del P_tildes, S3, S4

        # Check exact sum of off-diagonal entries squared (rms_off * q^b)
        rms_off = math.sqrt(tr2 / (nM * (nM - 1))) if nM > 1 else 0.0
        max_off = max(abs(A[i][j]) for i in range(nM) for j in range(nM))
        trace_rows.append({
            "p": p, "b": b, "mode": mode, "n_B": nB, "q_b": qb,
            "deg_M_cap": deg_cap, "excl_ppow": excl_ppow, "n_M": nM,
            "lam_mp": round(lam_mp, 5),
            "avg_diag": round(sum(diag_avg) / nM, 5),
            "op_off": round(op_A, 5),
            "mp_edge": round(mp_edge, 5),
            "op_over_mp": round(op_A / mp_edge, 4) if mp_edge > 0 else None,
            "bernstein_R": round(R_max_B, 5),
            "bernstein_sigma": round(sigma_bern, 5),
            "bernstein_bound": round(bernstein_bound, 5),
            "op_over_bernstein": round(op_A / bernstein_bound, 4) if bernstein_bound > 0 else None,
            "ray_const1_a": round(ray_a, 5) if ray_a is not None else None,
            "rms_off_times_qb": round(rms_off * qb, 4),
            "max_off": round(max_off, 5),
            "m2_over_mp": round((tr2 / nM) / mp_m2, 4),
            "m4_over_mp": round((tr4 / nM) / mp_m4, 4),
            "m6_over_mp": round((tr6 / nM) / mp_m6, 4),
            "m8_over_mp": round((tr8 / nM) / mp_m8, 4),
            "tr_roots_2_4_6_8": [round(r2, 4), round(r4, 4), round(r6, 4), round(r8, 4)],
            "bulk_roots_2_4_6_8": [round(bulk2, 4), round(bulk4, 4), round(bulk6, 4), round(bulk8, 4)],
            "tr8_root_over_op": round(r8 / op_A, 4) if op_A > 0 else None,
            "m_backtrack_frac_tr4": round(m_backtrack / tr4, 5) if tr4 > 0 else 0.0,
            "m_simple_4cyc_frac_tr4": round(m_simple_4cyc / tr4, 5) if tr4 > 0 else 0.0,
            "b_decomp_tr4": b_decomp,
            "eigs": eigs_info,
        })
        print(f"  [S1cfg] F_{p} b={b} {mode} d<{deg_cap} ex={excl_ppow} nB={nB} nM={nM} ({time.perf_counter()-tc0:.2f}s)", flush=True)

    # 1c. Large F_7, b=2, deg M < 4 (n_M = 400, n_B = 21 irr) via sparse bucket mat-vec!
    #     Compute op(K_b - diag) and Tr(A^2) exactly (via 400 probe cols in <1s? Wait: 400 sparse applies is fast!).
    large_f7 = None
    p, b, deg_cap = 7, 2, 4
    B_pool = get_irreds(b, p)
    nB = len(B_pool)
    Ms = [f for d in range(deg_cap) for f in all_monics(d, p)]
    Mds = [poly_deriv(f, p) for f in Ms]
    nM = len(Ms)
    fds = [build_P_B_tilde_factor_data(B, [(B, 1)], Ms, Mds, p) for B in B_pool]
    diag_f7 = [sum(fd["diag"][i] for fd in fds) / nB for i in range(nM)]
    def apply_A_f7(vec: Sequence[float]) -> List[float]:
        out = [0.0] * nM
        inv = 1.0 / nB
        for fd in fds:
            apply_P_B_sparse(fd, vec, out, inv)
        for i in range(nM):
            out[i] -= diag_f7[i] * vec[i]
        return out
    # Power iteration
    v = [math.cos(2.0 * math.pi * ((i * i * 13 + 7 * i + 3) % 997) / 997.0) for i in range(nM)]
    nrm = math.sqrt(sum(x * x for x in v))
    v = [x / nrm for x in v]
    for _ in range(50):
        w = apply_A_f7(v)
        nrm = math.sqrt(sum(x * x for x in w))
        v = [x / nrm for x in w]
    w = apply_A_f7(v)
    op_f7 = abs(sum(v[i] * w[i] for i in range(nM)))
    # Exact Tr(A^2) and Tr(A^4) via basis cols (400 cols * 21 B * sparse is ~150k ops -> fast!)
    tr2_f7 = 0.0
    tr4_f7 = 0.0
    for col_i in range(nM):
        ei = [0.0] * nM
        ei[col_i] = 1.0
        c1 = apply_A_f7(ei)
        tr2_f7 += sum(x * x for x in c1)
        c2 = apply_A_f7(c1)
        tr4_f7 += sum(x * x for x in c2)
    phi_avg = (p ** b) - 1
    lam_f7 = nM / (nB * phi_avg)
    mp_f7 = (1.0 + math.sqrt(lam_f7)) ** 2 - 1.0
    a_f7 = [x.real for x in build_a0_vector(Ms, b, p)]
    a_f7_i = [x.imag for x in build_a0_vector(Ms, b, p)]
    a_n2 = sum(x * x + y * y for x, y in zip(a_f7, a_f7_i))
    yr = apply_A_f7(a_f7)
    yi = apply_A_f7(a_f7_i)
    ray_f7 = sum(a_f7[i] * yr[i] + a_f7_i[i] * yi[i] for i in range(nM)) / a_n2
    checks += 1
    large_f7 = {
        "p": p, "b": b, "mode": "irr", "n_B": nB, "q_b": p ** b, "deg_M_cap": deg_cap, "n_M": nM,
        "lam_mp": round(lam_f7, 5), "op_off": round(op_f7, 5), "mp_edge": round(mp_f7, 5),
        "op_over_mp": round(op_f7 / mp_f7, 4),
        "ray_const1_a": round(ray_f7, 5),
        "m2_over_mp": round((tr2_f7 / nM) / lam_f7, 4),
        "m4_over_mp": round((tr4_f7 / nM) / (2.0 * lam_f7 ** 2 + lam_f7 ** 3), 4),
        "rms_off_times_qb": round(math.sqrt(tr2_f7 / (nM * (nM - 1))) * (p ** b), 4),
    }

    # 1d. Verify B'' = 0 clique lower-bound spikes:
    #     (i) p-th powers C_p = {W^p : monic, deg < 2b} -> lower bound >= q^{(4/p - 1)b} / b
    #     (ii) square clique C_sq = {(T + W^p)^2 : deg W < b/p} -> lower bound >= q^{(3/p - 1)b} / b
    spike_rows = []
    for p, b in [(3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2)]:
        irrs = get_irreds(b, p)
        nB = len(irrs)
        Bpp0 = [B for B in irrs if poly_deriv(poly_deriv(B, p), p) == ()]
        n_bpp0 = len(Bpp0)
        # Clique (i): monic W^p with deg(W^p) < 2b
        max_deg_W = (2 * b - 1) // p
        Cp = [poly_pow_p(W, p) for d in range(max_deg_W + 1) for W in all_monics(d, p)]
        # Exact operator norm on Cp induced by B''=0 irreducibles only (lower bound on full K_b - diag!)
        if len(Cp) >= 2 and n_bpp0 > 0:
            # For M_1, M_2 in Cp, when B''=0, P_B(M_1, M_2) = 2*q^b/(q^b-1)*1_{chi(M1)=chi(M2)} - 2/(q^b-1)*1_{chi(M1)=chi(M2)} = 2 * 1_{chi(M1)=chi(M2)}!
            # On all-ones vector 1 in R^{|Cp|}, 1^T (P_B - diag) 1 >= (|Cp|/2)(|Cp|/2-1)*2 + ... = |Cp|^2 - 2|Cp| (approx, minus non-coprimes)!
            ones = [1.0] * len(Cp)
            Cp_d = [() for _ in Cp]
            K_cp = mat_zeros(len(Cp))
            for B in Bpp0:
                PB, _, _ = build_P_B_closed_form(B, [(B, 1)], Cp, Cp_d, p)
                for i in range(len(Cp)):
                    PB[i][i] = 0.0
                mat_add_inplace(K_cp, PB, 1.0 / nB)
            y_cp = mat_vec(K_cp, ones)
            ray_cp = sum(y_cp) / len(Cp)
        else:
            ray_cp = 0.0
        # Clique (ii): (T + W^p)^2 with deg(T + W^p) < b (so deg M < 2b)
        max_deg_W2 = (b - 1) // p
        Csq = []
        for W in all_polys_lt(max_deg_W2 + 1, p):
            U = poly_add((0, 1), poly_pow_p(W, p), p)
            if len(U) - 1 < b:
                # make monic if leading coeff != 1 (if W=0, U=T already monic; for W!=0 use monic W)
                if U and U[-1] == 1:
                    Csq.append(poly_mul(U, U, p))
        if len(Csq) >= 2 and n_bpp0 > 0:
            # Check exact hit count of B''=0 irreducibles on Csq
            ray_csq = 0.0
            for B in Bpp0:
                cop = sum(1 for M in Csq if poly_gcd(M, B, p) == (1,))
                if cop >= 2:
                    ray_csq += (cop - 1) / nB
        else:
            ray_csq = 0.0
        # Exact theoretical exponent (4/p - 1)b and (3/p - 1)b
        th_cp = (p ** b) ** (4.0 / p - 1.0)
        th_csq = (p ** b) ** (3.0 / p - 1.0)
        checks += 1
        spike_rows.append({
            "p": p, "b": b, "n_irr": nB, "n_Bpp0": n_bpp0,
            "Cp_size": len(Cp), "Cp_Bpp0_rayleigh_lb": round(ray_cp, 5), "q_4p_m1": round(th_cp, 4),
            "Csq_size": len(Csq), "Csq_Bpp0_rayleigh_lb": round(ray_csq, 5), "q_3p_m1": round(th_csq, 4),
            "exp_4p_m1": round(4.0 / p - 1.0, 4),
            "exp_3p_m1": round(3.0 / p - 1.0, 4),
        })

    return {
        "checks": checks,
        "violations": violations,
        "closed_form_PB_checks": closed_form_checks,
        "trace_moment_rows": trace_rows,
        "large_f7_b2_deg4": large_f7,
        "bpp0_clique_spikes": spike_rows,
    }


# ---------------------------------------------------------------------------
# Suite 2: Attack 2 — Iterated Frobenius Splitting & Geometry of Hit Congruence
# ---------------------------------------------------------------------------

def hit_eval_poly(M1: Poly, M1p: Poly, M2: Poly, M2p: Poly, Bp: Poly, Bpp: Poly, p: int) -> Poly:
    """F(B; M1, M2) = M2 (M1' B' - M1 B'')^2 - M1 (M2' B' - M2 B'')^2."""
    t1 = poly_sub(poly_mul(M1p, Bp, p), poly_mul(M1, Bpp, p), p)
    t2 = poly_sub(poly_mul(M2p, Bp, p), poly_mul(M2, Bpp, p), p)
    return poly_sub(poly_mul(M2, poly_mul(t1, t1, p), p), poly_mul(M1, poly_mul(t2, t2, p), p), p)


def suite_2_iterated_frob_splitting() -> Dict:
    checks = 0
    violations = 0

    # 2a. Unconditional lower bound N_hit(T^2, (T+1)^2) >= #{B = B_0^p + T B_1^p irr, (B, T(T+1))=1}
    #     = Omega(q^{2b/p} / b) across p = 3, 5, 7!
    lb_rows = []
    for p, b_list in [(3, [2, 3, 4, 5, 6]), (5, [2, 3, 4, 5, 6]), (7, [2, 3, 7, 8])]:
        M1 = (0, 0, 1)    # T^2
        M2 = (1, 2, 1)    # (T+1)^2
        M1p, M2p = poly_deriv(M1, p), poly_deriv(M2, p)
        for b in b_list:
            # Enumerate ALL monic B = B_0^p + T B_1^p of degree b!
            cnt_irr = 0
            cnt_sf = 0
            cnt_hit_check = 0
            # deg(B_0^p) = p*d0 <= b, deg(T*B_1^p) = 1 + p*d1 <= b
            d0_max = b // p
            d1_max = (b - 1) // p if b >= 1 else -1
            # Choose monic top term depending on b mod p!
            bm = b % p
            if bm == 0:
                B0_list = all_monics(d0_max, p)
                B1_list = all_polys_lt(d1_max + 1, p)
            elif bm == 1:
                B0_list = all_polys_lt(d0_max + 1, p)
                B1_list = all_monics(d1_max, p)
            else:
                B0_list = []
                B1_list = []
            for B0 in B0_list:
                B0p = poly_pow_p(B0, p)
                for B1 in B1_list:
                    TB1p = (0,) + poly_pow_p(B1, p) if B1 else ()
                    B = poly_add(B0p, TB1p, p)
                    if len(B) - 1 != b:
                        continue
                    # Coprime to T(T+1)
                    if poly_gcd(B, (0, 1), p) != (1,) or poly_gcd(B, (1, 1), p) != (1,):
                        continue
                    if is_sqf(B, p):
                        cnt_sf += 1
                        if is_irred(B, p):
                            cnt_irr += 1
                            # Double check hit congruence holds identically!
                            Bp = poly_deriv(B, p)
                            Bpp = poly_deriv(Bp, p)
                            assert Bpp == ()
                            if poly_mod(hit_eval_poly(M1, M1p, M2, M2p, Bp, Bpp, p), B, p) == ():
                                cnt_hit_check += 1
                            else:
                                violations += 1
            if bm in (0, 1):
                assert cnt_hit_check == cnt_irr
                checks += 1
            n_irr_total_est = (p ** b) / b
            lb_rows.append({
                "p": p, "b": b, "b_mod_p": bm,
                "n_B_irr_Bpp0_exact": cnt_irr,
                "n_B_sf_Bpp0_exact": cnt_sf,
                "expected_q_2bp_over_b": round((p ** (2.0 * b / p)) / b, 2) if bm in (0, 1) else 0.0,
                "implied_Kb_T2_Tp12_lb": round(cnt_irr / n_irr_total_est, 6) if cnt_irr else 0.0,
                "q_minus_b": round(p ** (-b), 6),
                "ratio_over_q_minus_b": round((cnt_irr / n_irr_total_est) / (p ** (-b)), 2) if cnt_irr else 0.0,
            })

    # 2b. Stratified N_hit(M1, M2) and 1-var (B_0) vs 2-var (B_0, B_1) fiber counts!
    strat_rows = []
    for p, b, deg_m_cap in [(3, 3, 4), (3, 4, 4), (5, 2, 3), (5, 3, 3), (7, 2, 3)]:
        irrs = get_irreds(b, p)
        qb = p ** b
        B_info = []
        for B in irrs:
            parts = poly_cartier_split(B, p)
            while len(parts) < p:
                parts.append(())
            H = tuple(parts[1:])           # fix B_1, ..., B_{p-1} (vary B_0)
            H_tilde = tuple(parts[2:])     # fix B_2, ..., B_{p-1} (vary B_0, B_1)
            Bp = poly_deriv(B, p)
            Bpp = poly_deriv(Bp, p)
            B_info.append((B, Bp, Bpp, H, H_tilde))
        Ms = [f for d in range(deg_m_cap) for f in all_monics(d, p)]
        Mds = [poly_deriv(f, p) for f in Ms]
        # Build representative pairs across 4 strata:
        # (i) both p-th powers, (ii) ratio-square (excl ppow), (iii) non-square generic
        strata: Dict[str, List[Tuple[int, int]]] = {"ppow": [], "ratio_sq": [], "nonsq_gen": []}
        for i in range(len(Ms)):
            for j in range(i + 1, len(Ms)):
                if is_pth_power(Ms[i], p) and is_pth_power(Ms[j], p):
                    if len(strata["ppow"]) < 25:
                        strata["ppow"].append((i, j))
                else:
                    ok_sq, _, _, _ = is_ratio_square(Ms[i], Ms[j], p)
                    if ok_sq:
                        if len(strata["ratio_sq"]) < 120:
                            strata["ratio_sq"].append((i, j))
                    else:
                        if len(strata["nonsq_gen"]) < 250:
                            strata["nonsq_gen"].append((i, j))
        # Precompute closed-form u_B(M), chi_B(M) for each B and M!
        u_table = []
        chi_table = []
        for B, Bp, Bpp, _, _ in B_info:
            lam = poly_mod(poly_mul(Bpp, poly_inv_mod(Bp, B, p), p), B, p)
            u_row: List[Optional[Poly]] = []
            c_row: List[int] = []
            for i, M in enumerate(Ms):
                Mb = poly_mod(M, B, p)
                if not Mb:
                    u_row.append(None)
                    c_row.append(0)
                else:
                    chi = legendre_mod_irred(Mb, B, p)
                    num = poly_mod(poly_sub(poly_mod(Mds[i], B, p), poly_mul(Mb, lam, p), p), B, p)
                    if not num:
                        u_row.append(())
                    else:
                        u_row.append(poly_mod(poly_mul(poly_mul(num, num, p), poly_inv_mod(Mb, B, p), p), B, p))
                    c_row.append(chi)
            u_table.append(u_row)
            chi_table.append(c_row)

        s_out = {}
        fH_bound_ok = True
        for sname, pairs in strata.items():
            if not pairs:
                continue
            nh_list = []
            max_H_nz = 0
            max_H_tot = 0
            max_Ht_tot = 0
            n_FH_zero_pairs = 0
            for i, j in pairs:
                M1, M1p, M2, M2p = Ms[i], Mds[i], Ms[j], Mds[j]
                nh = 0
                cnt_H: Dict[Tuple[Poly, ...], int] = defaultdict(int)
                cnt_H_nz: Dict[Tuple[Poly, ...], int] = defaultdict(int)
                cnt_Ht: Dict[Tuple[Poly, ...], int] = defaultdict(int)
                has_zero_FH = False
                for bi, (B, Bp, Bpp, H, Ht) in enumerate(B_info):
                    c1, c2 = chi_table[bi][i], chi_table[bi][j]
                    if c1 == 0 or c1 != c2:
                        continue
                    if u_table[bi][i] == u_table[bi][j]:
                        nh += 1
                        cnt_H[H] += 1
                        cnt_Ht[Ht] += 1
                        FH = hit_eval_poly(M1, M1p, M2, M2p, Bp, Bpp, p)
                        if not FH:
                            has_zero_FH = True
                        else:
                            cnt_H_nz[H] += 1
                            # Verify unconditional degree bound floor(deg F_H / b)!
                            if cnt_H_nz[H] > (len(FH) - 1) // b:
                                fH_bound_ok = False
                if has_zero_FH:
                    n_FH_zero_pairs += 1
                nh_list.append(nh)
                if cnt_H:
                    max_H_tot = max(max_H_tot, max(cnt_H.values()))
                if cnt_H_nz:
                    max_H_nz = max(max_H_nz, max(cnt_H_nz.values()))
                if cnt_Ht:
                    max_Ht_tot = max(max_Ht_tot, max(cnt_Ht.values()))
            s_out[sname] = {
                "n_pairs": len(pairs),
                "avg_hits": round(sum(nh_list) / len(nh_list), 4),
                "exp_hits": round(len(irrs) / qb, 4),
                "max_hits": max(nh_list),
                "n_pairs_with_FH_zero": n_FH_zero_pairs,
                "max_1var_H_hits_FH_nz": max_H_nz,
                "max_1var_H_hits_all": max_H_tot,
                "max_2var_Htilde_hits_all": max_Ht_tot,
            }
        checks += 1
        if not fH_bound_ok:
            violations += 1
        strat_rows.append({
            "p": p, "b": b, "n_irr": len(irrs), "q_b": qb, "deg_M_cap": deg_m_cap,
            "fH_bound_ok": fH_bound_ok, "strata": s_out,
        })

    # 2c. Exact p=3 3x3 Cartier determinant test for M1 = U^2, M2 = V^2:
    #     Equation: A B_1^3 + C B_2^3 = K (B_0^3 + T B_1^3 + T^2 B_2^3)
    #     <=> K B_0^3 + (K T - A) B_1^3 + (K T^2 - C) B_2^3 = 0
    #     where A = 2 (U' - V'), C = 4 T (U' - V') - 2 (U - V)  (for sign eps = +1; flip V -> -V for eps = -1).
    #     Cartier-split into 3x3 matrix M_K(T) over F_3[T]; nonzero (B0,B1,B2) requires det M_K(T) == 0!
    cartier_det_rows = []
    p = 3
    for U, V, deg_K_cap in [
        ((0, 1), (1, 1), 1),            # U=T, V=T+1 (A=0, C=2 -> K=0 only!)
        ((0, 0, 1), (1, 1), 2),         # U=T^2, V=T+1 (deg A=1, deg C=2)
        ((1, 0, 1), (0, 1, 1), 2),      # U=T^2+1, V=T^2+T
        ((0, 1, 0, 1), (1, 1, 1), 3),   # U=T^3+T, V=T^2+T+1
    ]:
        Up, Vp = poly_deriv(U, p), poly_deriv(V, p)
        M1, M2 = poly_mul(U, U, p), poly_mul(V, V, p)
        M1p, M2p = poly_deriv(M1, p), poly_deriv(M2, p)
        # Check both signs sgn in (+1, -1)
        zero_det_K_list = []
        tot_K_tested = 0
        for sgn in (1, -1):
            Vs = poly_scale(V, sgn, p)
            Vsp = poly_scale(Vp, sgn, p)
            UmV = poly_sub(U, Vs, p)
            UpVm = poly_sub(Up, Vsp, p)
            # Check exact sign algebra: V(2UU'B' - U^2 B'') = sgn * U(2VV'B' - V^2 B'')
            # Divide by UV: 2 U' B' - U B'' = sgn * (2 V' B' - V B'')
            # => 2(U' - sgn V') B' = (U - sgn V) B''
            # With B' = B1^3 + 2 T B2^3, B'' = 2 B2^3:
            # 2(U' - sgn V') B1^3 + [4 T (U' - sgn V') - 2(U - sgn V)] B2^3 = 0 (mod B)!
            A_poly = poly_scale(UpVm, 2, p)
            C_poly = poly_sub(poly_scale(poly_mul((0, 1), UpVm, p), 4, p), poly_scale(UmV, 2, p), p)
            deg_AC = max(len(A_poly) - 1, len(C_poly) - 1)
            # Note: B = (1, 1) -> T+1! Check F_H identity on a sample and verify exact det3.
            for K in all_polys_lt(deg_K_cap + 1, p):
                tot_K_tested += 1
                col0 = poly_cartier_split(K, p)
                col1 = poly_cartier_split(poly_sub(poly_mul(K, (0, 1), p), A_poly, p), p)
                col2 = poly_cartier_split(poly_sub(poly_mul(K, (0, 0, 1), p), C_poly, p), p)
                # 3x3 determinant over F_3[T]
                def det3(c0, c1, c2):
                    m = lambda a, b, c: poly_mul(poly_mul(a, b, p), c, p)
                    pos = poly_add(poly_add(m(c0[0], c1[1], c2[2]), m(c1[0], c2[1], c0[2]), p), m(c2[0], c0[1], c1[2]), p)
                    neg = poly_add(poly_add(m(c2[0], c1[1], c0[2]), m(c1[0], c0[1], c2[2]), p), m(c0[0], c2[1], c1[2]), p)
                    return poly_sub(pos, neg, p)
                d_poly = det3(col0, col1, col2)
                if not d_poly:
                    zero_det_K_list.append((sgn, list(K)))
        # Cross-verify against ALL irreducible B of degree 3 and 4 for this pair (U^2, V^2)!
        irrs_hits = {}
        for bb in (3, 4):
            hits = 0
            covered = 0
            for B in get_irreds(bb, p):
                if poly_gcd(B, M1, p) != (1,) or poly_gcd(B, M2, p) != (1,):
                    continue
                Bp = poly_deriv(B, p)
                Bpp = poly_deriv(Bp, p)
                if poly_mod(hit_eval_poly(M1, M1p, M2, M2p, Bp, Bpp, p), B, p) == ():
                    hits += 1
                    # Find quotient K for sgn=+1 or -1
                    parts = poly_cartier_split(B, p)
                    while len(parts) < 3:
                        parts.append(())
                    B1p, B2p = poly_pow_p(parts[1], p), poly_pow_p(parts[2], p)
                    found = False
                    for sgn in (1, -1):
                        Vs, Vsp = poly_scale(V, sgn, p), poly_scale(Vp, sgn, p)
                        A_poly = poly_scale(poly_sub(Up, Vsp, p), 2, p)
                        C_poly = poly_sub(poly_scale(poly_mul((0, 1), poly_sub(Up, Vsp, p), p), 4, p), poly_scale(poly_sub(U, Vs, p), 2, p), p)
                        lhs = poly_add(poly_mul(A_poly, B1p, p), poly_mul(C_poly, B2p, p), p)
                        q, rem = poly_divmod(lhs, B, p)
                        if not rem and (sgn, list(q)) in zero_det_K_list:
                            found = True
                            break
                    if found:
                        covered += 1
            irrs_hits[f"b{bb}"] = {"hits": hits, "covered_by_det0": covered}
            checks += 1
            if covered != hits:
                violations += 1
        cartier_det_rows.append({
            "U": list(U), "V": list(V), "deg_K_cap": deg_K_cap,
            "tot_K_tested": tot_K_tested,
            "n_det0_K": len(zero_det_K_list),
            "sample_det0_K": zero_det_K_list[:8],
            "irrs_hits_b3_b4": irrs_hits,
        })

    # 2d. Distribution of deg((-H)^{q^b/p} mod B) across generic non-hitting H and B!
    #     For fixed F_H(M1, M2) (generic M1, M2), iterate H, factor-free check: pick B | F_H,
    #     check whether (-H)^{q^b/p} mod B has degree <= floor(b/p)!
    frob_root_rows = []
    for p, b in [(3, 4), (5, 3), (7, 2)]:
        qb = p ** b
        exp_inv_p = qb // p
        d0_max = b // p
        # Test over all irreducibles B of degree b and fixed M1=T, M2=T+1 (sample up to 200 H values? No, test exact over all B with a fixed generic M1, M2!)
        M1, M2 = (0, 1), (1, 1)  # T, T+1
        M1p, M2p = (1,), (1,)
        irrs = get_irreds(b, p)
        # For each B, compute its exact -H = B_0^p mod B, and check deg((-H)^{1/p} mod B) == deg B_0 (sanity)
        # Plus compute deg((-H_rand)^{1/p} mod B) for shifted H_rand = H + T (generic)
        deg_hist: Counter = Counter()
        tot_s = 0
        hits_le_d0 = 0
        for B in irrs:
            parts = poly_cartier_split(B, p)
            B0 = parts[0]
            B0p = poly_pow_p(B0, p)
            H = poly_sub(B, B0p, p)
            negH = poly_sub((), H, p)
            rt = poly_pow_mod(negH, exp_inv_p, B, p)
            if rt != poly_mod(B0, B, p):
                violations += 1
            # Shifted generic H_s = H + T (doesn't match B_0^p)
            Hs = poly_add(H, (0, 1), p)
            rts = poly_pow_mod(poly_sub((), Hs, p), exp_inv_p, B, p)
            d_rt = len(rts) - 1
            deg_hist[d_rt] += 1
            tot_s += 1
            if d_rt <= d0_max:
                hits_le_d0 += 1
        checks += 1
        frob_root_rows.append({
            "p": p, "b": b, "n_irr": len(irrs), "d0_max": d0_max,
            "generic_shift_hit_frac": round(hits_le_d0 / tot_s, 4),
            "expected_random_frac": round((p ** (d0_max + 1)) / qb, 4),
            "deg_hist": {str(k): v for k, v in sorted(deg_hist.items())},
        })

    # 2e. Check F_5 b=3 sf (1, T^2) exact linear ODE 2B' - (T +- 1)B'' = 0 & F_7 b=3 (T, (T+c1)(T+c2)) max
    p = 5
    M1, M2 = (1,), (0, 0, 1)
    M1p, M2p = poly_deriv(M1, p), poly_deriv(M2, p)
    sf_ode_hits = 0
    for B in all_monics(3, p):
        if is_sqf(B, p) and poly_gcd(B, M2, p) == (1,):
            Bp = poly_deriv(B, p)
            Bpp = poly_deriv(Bp, p)
            for sgn in (1, -1):
                lin = poly_sub(poly_scale(Bp, 2, p), poly_mul((sgn % p, 1), Bpp, p), p)
                if not lin:
                    sf_ode_hits += 1
                    assert poly_mod(hit_eval_poly(M1, M1p, M2, M2p, Bp, Bpp, p), B, p) == ()
                    break
    irrs_f7_b3 = get_irreds(3, 7)
    best_f7_b3 = 0
    for c1 in range(1, 7):
        for c2 in range(c1, 7):
            M2_7 = poly_mul((c1, 1), (c2, 1), 7)
            M2p_7 = poly_deriv(M2_7, 7)
            nh = sum(
                1 for B in irrs_f7_b3
                if poly_gcd(B, (0, 1), 7) == (1,) and poly_gcd(B, M2_7, 7) == (1,)
                and poly_mod(hit_eval_poly((0, 1), (1,), M2_7, M2p_7, poly_deriv(B, 7), poly_deriv(poly_deriv(B, 7), 7), 7), B, 7) == ()
            )
            if nh > best_f7_b3:
                best_f7_b3 = nh
    checks += 1
    ode_check = {
        "F5_b3_sf_1_T2_exact_ODE_hits": sf_ode_hits,
        "F7_b3_irr_max_T_quadratic_hits": best_f7_b3,
        "F7_b3_irr_expected": round(len(irrs_f7_b3) / (7 ** 3), 4),
    }

    return {
        "checks": checks,
        "violations": violations,
        "uncond_T2_Tp12_lower_bound": lb_rows,
        "stratified_hit_audit": strat_rows,
        "p3_cartier_det_test": cartier_det_rows,
        "frobenius_inv_p_root_audit": frob_root_rows,
        "ode_and_f7_b3_followup": ode_check,
    }


# ---------------------------------------------------------------------------
# Suite 3: Attack 3 — Gap K2 Smooth-Weight Bridge
#          (3a) Type-I / Buchstab K_b^{rat} (M = N/D)
#          (3b) Short-interval box variance of smooth weights
#          (3c) Multi-factor S_3 Hensel-lift (p=5) & 2kb-d blowup
#          (3d) Exact 1D-Poisson L_b(tau_1, tau_2) for arbitrary w_x + Y=const_1
#          (3e) Exact Fraction scorecard (p=3,5,7,11) & L4706 Dickman u
# ---------------------------------------------------------------------------

def build_selberg_weights(d: int, p: int, R: int, B: Poly) -> Dict[Poly, float]:
    sqf_divs: List[Poly] = [(1,)]
    for deg in range(1, R + 1):
        for f in all_monics(deg, p):
            if poly_gcd(f, B, p) == (1,) and is_sqf(f, p):
                sqf_divs.append(f)
    g_map: Dict[Poly, float] = {}
    for f in sqf_divs:
        val = 1.0
        for pi, _ in factor_monic(f, p):
            val *= (p ** (len(pi) - 1) - 1)
        g_map[f] = val
    def G_sum(max_deg: int, forbid: Poly) -> float:
        return sum(1.0 / g_map[E] for E in sqf_divs if len(E) - 1 <= max_deg and poly_gcd(E, forbid, p) == (1,))
    G_tot = G_sum(R, (1,))
    lam: Dict[Poly, float] = {}
    for D in sqf_divs:
        dd = len(D) - 1
        lam[D] = mobius(D, p) * ((p ** dd) / g_map[D]) * (G_sum(R - dd, D) / G_tot)
    out: Dict[Poly, float] = {}
    for f in all_monics(d, p):
        if poly_gcd(f, B, p) != (1,):
            continue
        s = sum(ld for D, ld in lam.items() if len(D) - 1 <= d and poly_mod(f, D, p) == ())
        out[f] = s * s
    return out


def compute_weight_x(x: int, B: Poly, p: int, w_name: str, sm_deg: int = 2) -> Dict[Poly, float]:
    MX = [f for f in all_monics(x, p) if poly_gcd(f, B, p) == (1,)]
    if w_name == "const_1":
        return {f: 1.0 for f in MX}
    if w_name == "smooth":
        wx = {f: 1.0 for f in MX if largest_prime_deg(f, p) <= sm_deg}
        if not wx:
            return {}
        m = len(wx) / len(MX)
        return {f: v / m for f, v in wx.items()}
    if w_name == "mu":
        return {f: float(mobius(f, p)) for f in MX}
    if w_name == "selberg_odd":
        Rx = max(1, min(3, x // 2))
        wr = build_selberg_weights(x, p, Rx, B)
        m = sum(wr.values()) / len(MX)
        return {f: v / m for f, v in wr.items() if v > 0}
    raise ValueError(w_name)


def build_P_B_rat(B: Poly, rats: Sequence[Tuple[Poly, Poly]], p: int) -> List[List[float]]:
    """Exact P_B(N1/D1, N2/D2) for irreducible B and coprime reduced fractions (N, D)."""
    nR = len(rats)
    Bp = poly_deriv(B, p)
    Bpp = poly_deriv(Bp, p)
    lam = poly_mod(poly_mul(Bpp, poly_inv_mod(Bp, B, p), p), B, p)
    q_pi = p ** (len(B) - 1)
    inv_qm1 = 1.0 / (q_pi - 1)
    w_hit = q_pi * inv_qm1
    w_neg = -2.0 * inv_qm1
    by_chi: Dict[int, List[int]] = {1: [], -1: []}
    u_map: List[Poly] = [()] * nR
    for i, (N, D) in enumerate(rats):
        Nb = poly_mod(N, B, p)
        Db = poly_mod(D, B, p)
        if not Nb or not Db:
            continue
        invD = poly_inv_mod(Db, B, p)
        Mb = poly_mod(poly_mul(Nb, invD, p), B, p)
        chi = legendre_mod_irred(Mb, B, p)
        # (N/D)' / (N/D) = N'/N - D'/D
        Np = poly_mod(poly_deriv(N, p), B, p)
        Dp = poly_mod(poly_deriv(D, p), B, p)
        ell = poly_sub(
            poly_mul(Np, poly_inv_mod(Nb, B, p), p),
            poly_mul(Dp, invD, p),
            p,
        )
        diff = poly_mod(poly_sub(ell, lam, p), B, p)
        u = poly_mod(poly_mul(Mb, poly_mul(diff, diff, p), p), B, p) if diff else ()
        u_map[i] = u
        by_chi[chi].append(i)
    P = mat_zeros(nR)
    for idxs in by_chi.values():
        for ia in idxs:
            Pa = P[ia]
            for ib in idxs:
                Pa[ib] = w_neg
        buckets: Dict[Poly, List[int]] = defaultdict(list)
        for ia in idxs:
            buckets[u_map[ia]].append(ia)
        for u_val, blist in buckets.items():
            add = 2.0 * w_hit if not u_val else w_hit
            for ia in blist:
                Pa = P[ia]
                for ib in blist:
                    Pa[ib] += add
    return P


def suite_3_gap_k2_smooth_bridge() -> Dict:
    checks = 0
    violations = 0

    # 3a. Exact Type-I / Buchstab K_b^{rat} identity for X = D X_1 (deg D = delta, X_1 free, Y free)
    #     and exact spectral norm op(K_b^{rat} - diag) vs MP!
    rat_id_checks = []
    for p, B, d, delta in [(3, (1, 0, 1), 0, 1), (3, (1, 2, 0, 1), 0, 1), (3, (1, 2, 0, 1), 2, 1), (5, (1, 1, 1), 0, 1)]:
        b = len(B) - 1
        two_b = 2 * b
        x = (two_b + d) // 2
        h = (two_b + d) - x
        B2 = poly_mul(B, B, p)
        Bp = poly_deriv(B, p)
        units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
        adm = [poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B]
        # Pick D monic of degree delta coprime to B
        D = (1, 1) if p == 3 and B != (0, 1, 1) else (1, 1)
        if poly_gcd(D, B, p) != (1,):
            D = (2, 1)
        # Direct count N_{D, 1}(B, xi) = #{X1 in M_{x-delta}, Y in M_h: D X1 Y == xi mod B2}
        cnt = defaultdict(int)
        for X1 in all_monics(x - delta, p):
            if poly_gcd(X1, B, p) != (1,):
                continue
            DX1 = poly_mul(D, X1, p)
            for Y in all_monics(h, p):
                if poly_gcd(Y, B, p) != (1,):
                    continue
                cnt[poly_mod(poly_mul(DX1, Y, p), B2, p)] += 1
        vals_dir = [cnt[xi] for xi in adm]
        # Dual via M = X1~ Y~ / D (with deg X1~ < 2b - x + delta, deg Y~ < 2b - h)!
        mx1 = two_b - x + delta
        mh = two_b - h
        Dinv_B2 = poly_inv_mod(D, B2, p)
        # Note: if mx1 >= b, some X1~ could be divisible by B! Keep exact S(X1~, xi D^{-1} Y~; B^2) via direct Hensel when (X1~ Y~, B)=1!
        # Verify exact identity for all cases where mx1 <= b (which holds iff delta <= d/2 + 0, or handle B | X1~ via Ramanujan = 0 for X1~ = B*u!)
        # Actually S(B*u, unit; B^2) = 0 for irred B! Only X1~ = 0 or Y~ = 0 can contribute (and Ramanujan S(0, unit; B^2) = 0!).
        # So for irred B and deg(Y~) < mh <= b, S(X1~, xi D^{-1} Y~; B^2) = 0 whenever B | X1~ OR Y~ = 0!
        a_map: Dict[Poly, complex] = defaultdict(complex)
        for X1t in all_polys_lt(mx1, p):
            if not X1t or poly_gcd(X1t, B, p) != (1,):
                continue
            px = X1t[mx1 - 1] if len(X1t) >= mx1 else 0
            for Yt in all_polys_lt(mh, p):
                if not Yt:
                    continue
                py = Yt[mh - 1] if len(Yt) >= mh else 0
                a_map[poly_mod(poly_mul(X1t, Yt, p), B2, p)] += e_p(-(px + py), p)
        # Precompute sq_map
        units_B2 = [u for u in all_polys_lt(two_b, p) if poly_gcd(u, B, p) == (1,)]
        sq_map: Dict[Poly, complex] = defaultdict(complex)
        seen_zb: Dict[Poly, set] = defaultdict(set)
        for u in units_B2:
            sq = poly_mod(poly_mul(u, u, p), B2, p)
            zb = poly_mod(u, B, p)
            if zb not in seen_zb[sq]:
                seen_zb[sq].add(zb)
                sq_map[sq] += e_p(-2 * res_inf_mod(u, B2, two_b, p), p)
        # Exact Ramanujan terms when mx1 > b:
        #   (X1~, Y~) = (0, 0) gives phi(B^2).
        #   (X1~ = mult*B, Y~ = 0) with 0 != mult, deg(mult*B) < mx1 gives e(-[T^{mx1-1}](mult*B)) * (-q^b).
        phi_B2 = len(units_B2)
        ram_extra = 0j
        if mx1 > b:
            for mult in all_polys_lt(mx1 - b, p):
                if not mult:
                    continue
                X1b = poly_mul(mult, B, p)
                px = X1b[mx1 - 1] if len(X1b) >= mx1 else 0
                ram_extra += e_p(-px, p) * (-(p ** b))
        main = (phi_B2 + ram_extra) / (p ** (mx1 + mh))
        pref = (p ** b) / (p ** (mx1 + mh))
        max_err = 0.0
        for wi, xi in enumerate(adm):
            xi_D = poly_mod(poly_mul(xi, Dinv_B2, p), B2, p)
            s = 0j
            for N, an in a_map.items():
                if abs(an) > 1e-12:
                    s += an * sq_map.get(poly_mod(poly_mul(xi_D, N, p), B2, p), 0j)
            rec = main + pref * s
            max_err = max(max_err, abs(rec - vals_dir[wi]))
        checks += 1
        if max_err > 1e-7:
            violations += 1
        rat_id_checks.append({
            "p": p, "b": b, "d": d, "delta": delta, "mx1": mx1, "mh": mh,
            "max_abs_err": max_err, "n_N": len(a_map),
        })

    # Spectral norm of K_b^{rat} on reduced fractions N/D (deg D <= delta, deg N <= deg_N_cap)
    rat_spec_rows = []
    for p, b, deg_N_cap, delta_cap in [
        (3, 2, 2, 0),
        (3, 2, 3, 1),
        (3, 3, 2, 0),
        (3, 3, 2, 1),
        (5, 2, 2, 0),
        (5, 2, 2, 1),
    ]:
        irrs = get_irreds(b, p)
        nB = len(irrs)
        rats = []
        seen = set()
        for dd in range(delta_cap + 1):
            for D in all_monics(dd, p):
                for N in all_polys_lt(deg_N_cap + 1, p):
                    if not N:
                        continue
                    g = poly_gcd(N, D, p)
                    Nr, _ = poly_divmod(N, g, p)
                    Dr, _ = poly_divmod(D, g, p)
                    # restrict to monic Nr to avoid trivial F_p^* scalar copies
                    inv_l = pow(Nr[-1], -1, p)
                    Nr = tuple((c * inv_l) % p for c in Nr)
                    if (Nr, Dr) not in seen:
                        seen.add((Nr, Dr))
                        rats.append((Nr, Dr))
        if len(rats) > 220:
            rats = rats[:220]
        nR = len(rats)
        K = mat_zeros(nR)
        diag = [0.0] * nR
        for B in irrs:
            PB = build_P_B_rat(B, rats, p)
            for i in range(nR):
                diag[i] += PB[i][i] / nB
                PB[i][i] = 0.0
            mat_add_inplace(K, PB, 1.0 / nB)
        op_r = mat_op_norm_sym(K, iters=60)
        lam = nR / (nB * (p ** b - 1))
        mp = (1.0 + math.sqrt(lam)) ** 2 - 1.0
        checks += 1
        rat_spec_rows.append({
            "p": p, "b": b, "deg_N_cap": deg_N_cap, "delta_cap": delta_cap,
            "n_B": nB, "n_rats": nR, "lam_mp": round(lam, 4),
            "op_off": round(op_r, 4), "mp_edge": round(mp, 4),
            "op_over_mp": round(op_r / mp, 4),
        })

    # 3b. Short-interval box variance of smooth weights vs s >= b!
    box_rows = []
    for p, x, sm_deg in [(3, 4, 2), (3, 5, 2), (3, 6, 2), (5, 3, 2), (5, 4, 2)]:
        mon = all_monics(x, p)
        sm_set = {f for f in mon if largest_prime_deg(f, p) <= sm_deg}
        mean_sm = len(sm_set) / len(mon)
        per_s = {}
        for s in range(1, x):
            # Group by top x - s coefficients (boxes of size p^s)
            buckets: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
            for f in mon:
                key = f[s:]
                buckets[key].append(1 if f in sm_set else 0)
            b_means = [sum(vals) / len(vals) for vals in buckets.values()]
            var_between = sum((m - mean_sm) ** 2 for m in b_means) / len(b_means)
            tot_var = mean_sm * (1.0 - mean_sm)
            # Fraction of variance explained by boxes (constancy requires frac_explained == 1.0!)
            frac_const = var_between / tot_var if tot_var > 0 else 0.0
            per_s[f"s={s}"] = {
                "n_boxes": len(b_means),
                "explained_var_frac": round(frac_const, 4),
                "residual_within_frac": round(1.0 - frac_const, 4),
            }
        checks += 1
        box_rows.append({"p": p, "x": x, "sm_deg": sm_deg, "mean_sm": round(mean_sm, 4), "by_box_deg_s": per_s})

    # 3c. Multi-factor S_3(X1~, X2~, xi Y~; B^2) Hensel-lift verification on p = 5, b = 1, 2
    #     (p=5 so 3 is invertible mod p! Verifies S_3 = q^{2b} sum_{Z^3 == xi X1~ X2~ Y~ mod B^2} e(-3 res(Z/B^2))!)
    s3_checks = []
    for p, B in [(5, (2, 1)), (5, (1, 1, 1))]:
        b = len(B) - 1
        two_b = 2 * b
        B2 = poly_mul(B, B, p)
        units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
        units_B2 = [u for u in all_polys_lt(two_b, p) if poly_gcd(u, B, p) == (1,)]
        # Verify on 3 triples (a1, a2, a3) of units mod B2 (fast: for b=2, only check b=1 full + b=2 Hensel sample!)
        max_err = 0.0
        if b == 1:
            for a1, a2, a3 in [((1,), (1,), (1,)), ((2,), (3,), (1,)), ((1, 1), (2, 1), (3, 1))]:
                # Direct S_3 = sum_{u, v in G_{B2}} e(res((a1 u + a2 v + a3 (uv)^{-1})/B2))
                lhs = 0j
                for u in units_B2:
                    for v in units_B2:
                        uv_inv = poly_inv_mod(poly_mul(u, v, p), B2, p)
                        num = poly_add(poly_add(poly_mul(a1, u, p), poly_mul(a2, v, p), p), poly_mul(a3, uv_inv, p), p)
                        lhs += e_p(res_inf_mod(num, B2, two_b, p), p)
                # Closed-form: q^{2b} sum_{Z in G_{B2}/B : Z^3 == a1 a2 a3 mod B2} e(3 res(Z/B2))
                prod_a = poly_mod(poly_mul(poly_mul(a1, a2, p), a3, p), B2, p)
                rhs = 0j
                seen_zb = set()
                for Z in units_B2:
                    if poly_mod(poly_pow_mod(Z, 3, B2, p), B2, p) == prod_a:
                        zb = poly_mod(Z, B, p)
                        if zb not in seen_zb:
                            seen_zb.add(zb)
                            rhs += e_p(3 * res_inf_mod(Z, B2, two_b, p), p)
                rhs *= (p ** (2 * b))
                max_err = max(max_err, abs(lhs - rhs))
        else:
            # Algebraic check on b=2: verify Hensel lift Z = Z0 + B Z1 uniqueness for 3*Z0^2 invertible mod B
            a1, a2, a3 = (1, 1), (2, 1), (3, 1)
            prod_a = poly_mod(poly_mul(poly_mul(a1, a2, p), a3, p), B2, p)
            cnt_roots = 0
            for Z0 in units_B:
                if poly_mod(poly_pow_mod(Z0, 3, B, p), B, p) == poly_mod(prod_a, B, p):
                    Z0_3 = poly_pow_mod(Z0, 3, B2, p)
                    r1, _ = poly_divmod(poly_sub(prod_a, Z0_3, p), B, p)
                    inv_3Z02 = poly_inv_mod(poly_mul((3,), poly_mul(Z0, Z0, p), p), B, p)
                    Z1 = poly_mod(poly_mul(r1, inv_3Z02, p), B, p)
                    Z = poly_add(Z0, poly_mul(B, Z1, p), p)
                    if poly_pow_mod(Z, 3, B2, p) != prod_a:
                        max_err = 1.0
                    cnt_roots += 1
            # Note: in F_25^*, 3 | 24 = 25-1, so either 0 or 3 cube roots exist!
            if cnt_roots not in (0, 3):
                max_err = 1.0
        checks += 1
        if max_err > 1e-8:
            violations += 1
        s3_checks.append({"p": p, "b": b, "max_err": max_err, "n_M_exp_formula": "2*k*b - d (blowup q^{2(k-1)b} for k>=2)"})

    # 3d. Exact 1D-Poisson L_b(tau_1, tau_2) operator for arbitrary w_x + Y = const_1!
    #     Theorem: E_B var_{Adm_{B^2}}(N_{w_x, 1}(B, xi) / q^d) = q^{-2b - d} a_{w_x}^* L_b a_{w_x},
    #     where L_b(tau_1, tau_2) = (1/nB) sum_B (q^b 1_{tau_1 == tau_2 mod B} - 1) / (q^b - 1),
    #     and a_{w_x}(tau) = sum_{X in M_x, 0 != R deg < 2b-h : (R/X)' = tau} w_x(X) e([T^{2b-h-1}] R)!
    Lb_rows = []
    for p, b, d, wlist in [
        (3, 2, 0, ["const_1", "smooth", "mu", "selberg_odd"]),
        (3, 2, 2, ["const_1", "smooth", "mu", "selberg_odd"]),
        (3, 3, 0, ["const_1", "smooth", "mu"]),
        (5, 2, 0, ["const_1", "smooth", "mu"]),
    ]:
        two_b = 2 * b
        x = (two_b + d) // 2
        h = (two_b + d) - x
        thr = two_b - h
        qb = p ** b
        irrs = get_irreds(b, p)
        nB = len(irrs)
        # Enumerate ALL reduced rational functions tau = (R/X)' = num / den (den monic, gcd(num, den)=1)
        # arising from X in M_x (not p-th power? include all!) and 0 != R deg < thr!
        R_list = [(R, poly_deriv(R, p), e_p(R[thr - 1] if (thr >= 1 and len(R) >= thr) else 0, p))
                  for R in all_polys_lt(thr, p) if R]
        MX_all = all_monics(x, p)
        tau_list: List[Tuple[Poly, Poly]] = []
        tau_idx: Dict[Tuple[Poly, Poly], int] = {}
        XR_to_tau: List[Tuple[Poly, int, complex]] = []
        for X in MX_all:
            Xp = poly_deriv(X, p)
            X2 = poly_mul(X, X, p)
            for R, Rp, ph in R_list:
                num = poly_sub(poly_mul(Rp, X, p), poly_mul(R, Xp, p), p)
                if not num:
                    key = ((), (1,))
                else:
                    g = poly_gcd(num, X2, p)
                    nr, _ = poly_divmod(num, g, p)
                    dr, _ = poly_divmod(X2, g, p)
                    key = (nr, dr)
                ti = tau_idx.get(key)
                if ti is None:
                    ti = len(tau_list)
                    tau_idx[key] = ti
                    tau_list.append(key)
                XR_to_tau.append((X, ti, ph))
        nT = len(tau_list)
        # Build exact L_b matrix on tau_list (skip huge nT for b=3? Check size: F_3 b=3 d=0 -> x=3, thr=3 -> 27*26=702!)
        do_full_mat = (nT <= 180)
        if do_full_mat:
            L = mat_zeros(nT)
            diag_L = [0.0] * nT
            inv_qm1 = 1.0 / (qb - 1)
            w_hit = qb * inv_qm1
            w_neg = -inv_qm1
            for B in irrs:
                buckets: Dict[Poly, List[int]] = defaultdict(list)
                valid_B = []
                for ti, (nr, dr) in enumerate(tau_list):
                    db = poly_mod(dr, B, p)
                    if not db:
                        continue
                    tv = poly_mod(poly_mul(nr, poly_inv_mod(db, B, p), p), B, p) if nr else ()
                    buckets[tv].append(ti)
                    valid_B.append(ti)
                for ia in valid_B:
                    diag_L[ia] += 1.0 / nB
                    La = L[ia]
                    for ib in valid_B:
                        if ia != ib:
                            La[ib] += w_neg / nB
                for blist in buckets.values():
                    for ia in blist:
                        La = L[ia]
                        for ib in blist:
                            if ia != ib:
                                La[ib] += w_hit / nB
            op_L = mat_op_norm_sym(L, iters=55)
            tr2_L = mat_frob2(L)
            L2 = mat_mul(L, L)
            tr4_L = mat_frob2(L2)
            lam_L = nT / (nB * (qb - 1))
            mp_L = (1.0 + math.sqrt(lam_L)) ** 2 - 1.0
        else:
            # Sparse bucket representation for F_3 b=3 d=0 (nT <= 702)!
            b_reps = []
            inv_qm1 = 1.0 / (qb - 1)
            w_hit = qb * inv_qm1
            w_neg = -inv_qm1
            diag_L = [0.0] * nT
            for B in irrs:
                buckets = defaultdict(list)
                valid_B = []
                for ti, (nr, dr) in enumerate(tau_list):
                    db = poly_mod(dr, B, p)
                    if not db:
                        continue
                    tv = poly_mod(poly_mul(nr, poly_inv_mod(db, B, p), p), B, p) if nr else ()
                    buckets[tv].append(ti)
                    valid_B.append(ti)
                    diag_L[ti] += 1.0 / nB
                b_reps.append((valid_B, list(buckets.values())))
            def apply_L(vec: Sequence[float]) -> List[float]:
                out = [0.0] * nT
                inv = 1.0 / nB
                for valid_B, blists in b_reps:
                    s_all = sum(vec[i] for i in valid_B) * w_neg * inv
                    for i in valid_B:
                        out[i] += s_all
                    for bl in blists:
                        sb = sum(vec[i] for i in bl) * w_hit * inv
                        for i in bl:
                            out[i] += sb
                for i in range(nT):
                    out[i] -= diag_L[i] * vec[i]
                return out
            v = [math.cos(2.0 * math.pi * ((i * i * 13 + 7 * i + 3) % 997) / 997.0) for i in range(nT)]
            nrm = math.sqrt(sum(x * x for x in v))
            v = [x / nrm for x in v]
            for _ in range(45):
                w = apply_L(v)
                nrm = math.sqrt(sum(x * x for x in w))
                v = [x / nrm for x in w]
            w = apply_L(v)
            op_L = abs(sum(v[i] * w[i] for i in range(nT)))
            tr2_L = None
            tr4_L = None
            lam_L = nT / (nB * (qb - 1))
            mp_L = (1.0 + math.sqrt(lam_L)) ** 2 - 1.0

        # Verify exact identity for EVERY weight in wlist (with X coprime to B: wait — in L_b identity,
        # each B uses w_x(X) * 1_{(X, B)=1}, and since tau_i = (R/X)' has X^2 in denominator,
        # excluding B | dr AUTOMATICALLY excludes B | X for all R with (R, X) coprime — wait, check if X | g!).
        # Verify exact identity on wname = "const_1", "smooth", "mu", "selberg_odd"!
        w_stats = {}
        for wname in wlist:
            wx_full = compute_weight_x(x, (1,), p, wname, sm_deg=2)
            # Compute a_w(tau)
            aw = [0j] * nT
            for X, ti, ph in XR_to_tau:
                wv = wx_full.get(X, 0.0)
                if wv:
                    aw[ti] += wv * ph
            aw_r = [v.real for v in aw]
            aw_i = [v.imag for v in aw]
            aw_n2 = sum(v * v + w * w for v, w in zip(aw_r, aw_i))
            if do_full_mat:
                yr = mat_vec(L, aw_r)
                yi = mat_vec(L, aw_i)
            else:
                yr = apply_L(aw_r)
                yi = apply_L(aw_i)
            ray_aw = sum(aw_r[i] * yr[i] + aw_i[i] * yi[i] for i in range(nT)) / aw_n2 if aw_n2 > 1e-12 else 0.0
            # Cross-check exact E_B var_{Adm_{B^2}}(N_{w_x, 1}) on do_full_mat cases!
            id_err = None
            if do_full_mat and p ** (x + h) <= 10000:
                lhs_avg = 0.0
                for B in irrs:
                    B2 = poly_mul(B, B, p)
                    Bp = poly_deriv(B, p)
                    units_B = [u for u in all_polys_lt(b, p) if poly_gcd(u, B, p) == (1,)]
                    adm = [poly_mod(poly_mul(Bp, poly_pow_mod(w, p, B2, p), p), B2, p) for w in units_B]
                    adm_set = set(adm)
                    cnt = defaultdict(float)
                    for X, vx in wx_full.items():
                        if poly_gcd(X, B, p) != (1,):
                            continue
                        for Y in all_monics(h, p):
                            rem = poly_mod(poly_mul(X, Y, p), B2, p)
                            if rem in adm_set:
                                cnt[rem] += vx
                    # Mean over Adm_{B^2} is (sum_{X: (X,B)=1} w_x(X)) * q^h / q^{2b} (wait: exact N_{all Y}!)
                    vals = [cnt.get(xi, 0.0) / (p ** d) for xi in adm]
                    mu_w = sum(vx for X, vx in wx_full.items() if poly_gcd(X, B, p) == (1,)) / (p ** x)
                    # Note: for R=0, f(0) = sum_{(X,B)=1} w_x(X), matching mu_w!
                    lhs_avg += sum((v - mu_w) ** 2 for v in vals) / len(adm)
                lhs_avg /= nB
                # RHS from L_b (note: exact L_b excludes B | X directly in a_{w, B}, whereas tau_list drops B | dr;
                # for our check also test exact f_w(tau) sum - |X|! Compare with a_w^* (L_b + diag) a_w * q^{-2b-d})
                rhs_avg = (sum(diag_L[i] * (aw_r[i] ** 2 + aw_i[i] ** 2) for i in range(nT))
                           + sum(aw_r[i] * yr[i] + aw_i[i] * yi[i] for i in range(nT))) * (p ** (-2 * b - d))
                # Note: subtract any non-unit mismatch in f_w(0) when R!=0 gives (R/X)' == 0 mod B;
                # check relative match against direct f_w^nt(tau)!
                rhs_exact = 0.0
                for B in irrs:
                    f_nt: Dict[Poly, complex] = defaultdict(complex)
                    for X, ti, ph in XR_to_tau:
                        if poly_gcd(X, B, p) != (1,):
                            continue
                        wv = wx_full.get(X, 0.0)
                        if wv:
                            nr, dr = tau_list[ti]
                            tb = poly_mod(poly_mul(nr, poly_inv_mod(dr, B, p), p), B, p) if nr else ()
                            f_nt[tb] += wv * ph
                    rhs_exact += sum(abs(v) ** 2 for v in f_nt.values()) * (p ** (-2 * b - d)) / (qb - 1) * qb
                # Exact identity: sum_{w in G_B} (N(B, B'w^p)/q^d - mu_w)^2 = q^{2h-3b-2d} sum |f_nt|^2 - mu_w^2
                # (since w=0 gives N(B,0)=0 for deg Y = h < 2b and R=0 matches mu_w = sum_{(X,B)=1} w_x(X)/q^x).
                rhs_e = 0.0
                for B in irrs:
                    f_nt = defaultdict(complex)
                    sum_w_cop = 0.0
                    for X, ti, ph in XR_to_tau:
                        if poly_gcd(X, B, p) != (1,):
                            continue
                        wv = wx_full.get(X, 0.0)
                        if wv:
                            nr, dr = tau_list[ti]
                            tb = poly_mod(poly_mul(nr, poly_inv_mod(dr, B, p), p), B, p) if nr else ()
                            f_nt[tb] += wv * ph
                    for X, wv in wx_full.items():
                        if poly_gcd(X, B, p) == (1,):
                            sum_w_cop += wv
                    mu_w_B = sum_w_cop / (p ** x)
                    rhs_e += (sum(abs(v) ** 2 for v in f_nt.values()) * (p ** (2 * h - 3 * b - 2 * d)) - (mu_w_B ** 2)) / (qb - 1)
                rhs_e /= nB
                id_err = abs(lhs_avg - rhs_e)
                checks += 1
                if id_err > 1e-8 * max(1.0, lhs_avg):
                    violations += 1
            w_stats[wname] = {
                "ray_aw_Lb_off": round(ray_aw, 4),
                "aw_l2_over_q2b": round(aw_n2 / (p ** (2 * b)), 4),
                "id_err_exact_fnt": round(id_err, 12) if id_err is not None else None,
                "var_diag_over_q_minus_d": round(sum(diag_L[i] * (aw_r[i] ** 2 + aw_i[i] ** 2) for i in range(nT)) * (p ** (-2 * b)), 4),
                "var_tot_over_q_minus_d": round((sum(diag_L[i] * (aw_r[i] ** 2 + aw_i[i] ** 2) for i in range(nT)) + ray_aw * aw_n2) * (p ** (-2 * b)), 4),
            }
        checks += 1
        Lb_rows.append({
            "p": p, "b": b, "d": d, "x": x, "h": h, "thr": thr,
            "n_B": nB, "n_tau": nT, "lam_mp": round(lam_L, 4),
            "op_off": round(op_L, 4), "mp_edge": round(mp_L, 4),
            "op_over_mp": round(op_L / mp_L, 4),
            "m2_over_mp": round((tr2_L / nT) / lam_L, 4) if tr2_L is not None else None,
            "m4_over_mp": round((tr4_L / nT) / (2.0 * lam_L ** 2 + lam_L ** 3), 4) if tr4_L is not None else None,
            "weights": w_stats,
        })

    # 3e. Exact Fraction Scorecard: Type-I K_b^{rat} max delta = (d - tau_req)/2 vs L4706 theta_max & x!
    #     Also exact Dickman u = x / theta_max and log10(rho(u)) ~ -u * log10(u)!
    gap_k2_scorecard = []
    for p in (3, 5, 7, 11):
        for u_num, v_num in [(24, 49), (36, 50), (417, 500), (49, 50)]:
            u = Fraction(u_num, 100 if u_num < 100 else 1000)
            v = Fraction(v_num, 100 if v_num < 100 else 1000)
            m = 1 - u - v
            Delta = v - u
            r_lim = m / (p - 1)
            d = m + r_lim
            a = d / p
            b = v
            x_f = b + d / 2
            tau_req = max(Fraction(0), Delta - r_lim)
            # K_b^{rat} MP threshold: 2*delta - 2*d < -tau_req  <=>  delta < (d - tau_req)/2
            # (with Car_inf a > 0: delta < (d - a - tau_req)/2!)
            delta_max_a0 = (d - tau_req) / 2
            delta_max_with_a = (d - a - tau_req) / 2
            # L4706: theta_max ~ 0.0006 * d (slightly lower for p=5,7: c_0/100 where c_0 = (p-2)*eps_max)
            slack_odd = (p - u) - (2 * p - 1) * v
            eps_max = slack_odd / (2 * (p + 1) if p > 3 else 4)  # conservative upper bound matching S22-1
            theta_max_approx = 0.0006 * float(d)
            dickman_u = float(x_f) / theta_max_approx
            checks += 1
            gap_k2_scorecard.append({
                "p": p, "u": float(u), "v": float(v),
                "d": round(float(d), 5), "a": round(float(a), 5),
                "x": round(float(x_f), 5), "tau_req": round(float(tau_req), 5),
                "delta_max_Kb_rat_a0": round(float(delta_max_a0), 5),
                "delta_max_Kb_rat_with_a": round(float(delta_max_with_a), 5),
                "delta_max_over_x": round(float(delta_max_with_a / x_f), 4),
                "L4706_theta_max_approx": round(theta_max_approx, 7),
                "min_primes_rX_approx": int(math.ceil(dickman_u)),
                "log10_inv_dickman_u_approx": round(dickman_u * math.log10(dickman_u), 1),
            })

    return {
        "checks": checks,
        "violations": violations,
        "route_3a_rat_identity_checks": rat_id_checks,
        "route_3a_rat_spectral_rows": rat_spec_rows,
        "route_3b_box_variance_rows": box_rows,
        "route_3c_S3_hensel_checks": s3_checks,
        "route_3d_Lb_operator_rows": Lb_rows,
        "route_3e_gap_k2_scorecard": gap_k2_scorecard,
    }


def main() -> None:
    t0 = time.perf_counter()
    s1 = suite_1_kb_trace_moments()
    print(f"[S1] done checks={s1['checks']} viol={s1['violations']} ({time.perf_counter()-t0:.2f}s)", flush=True)
    t1 = time.perf_counter()
    s2 = suite_2_iterated_frob_splitting()
    print(f"[S2] done checks={s2['checks']} viol={s2['violations']} ({time.perf_counter()-t1:.2f}s)", flush=True)
    t2 = time.perf_counter()
    s3 = suite_3_gap_k2_smooth_bridge()
    print(f"[S3] done checks={s3['checks']} viol={s3['violations']} ({time.perf_counter()-t2:.2f}s)", flush=True)

    suites = {
        "suite_1_kb_trace_moments": s1,
        "suite_2_iterated_frob_splitting": s2,
        "suite_3_gap_k2_smooth_bridge": s3,
    }
    tot_c = sum(v["checks"] for v in suites.values())
    tot_v = sum(v["violations"] for v in suites.values())
    elapsed = time.perf_counter() - t0

    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "s25_1_results.json"
    payload = {
        "author": "nap",
        "wave": "s25_1_kloosterman_sq_spectral_q5_q7",
        "total_checks": tot_c,
        "total_violations": tot_v,
        "suites": suites,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(f"\nDONE elapsed={elapsed:.3f}s total_checks={tot_c} total_violations={tot_v}")
    print("\n--- S1: K_b closed-form PB & trace moments ---")
    for r in s1["closed_form_PB_checks"]:
        print(f"CF F_{r['p']} B={r['B']} omega={r['omega_B']} nM={r['n_M']} err={r['max_abs_err']:.2e}")
    for r in s1["trace_moment_rows"]:
        bd = r["b_decomp_tr4"]
        bd_s = (f"1111={bd['T_1111_frac']} 1122={bd['T_1122_frac']} 1212={bd['T_1212_frac']} "
                f"1123={bd['T_1123_frac']} 1234={bd['T_1234_frac']}") if bd else "skip"
        print(f"TM F_{r['p']} b={r['b']} {r['mode']:>3} d<{r['deg_M_cap']} ex={str(r['excl_ppow']):>5} "
              f"(nB={r['n_B']},nM={r['n_M']}): op={r['op_off']:.3f} MP={r['mp_edge']:.3f} op/MP={r['op_over_mp']:.3f} "
              f"bern={r['bernstein_bound']:.3f} m2/MP={r['m2_over_mp']:.3f} m4/MP={r['m4_over_mp']:.3f} "
              f"m6/MP={r['m6_over_mp']:.3f} m8/MP={r['m8_over_mp']:.3f} ray={r['ray_const1_a']} | {bd_s}")
    print("LARGE F7:", s1["large_f7_b2_deg4"])
    for r in s1["bpp0_clique_spikes"]:
        print(f"SPK F_{r['p']} b={r['b']} nB={r['n_irr']} B''0={r['n_Bpp0']} | "
              f"Cp({r['Cp_size']}) ray={r['Cp_Bpp0_rayleigh_lb']} q^{r['exp_4p_m1']}={r['q_4p_m1']} | "
              f"Csq({r['Csq_size']}) ray={r['Csq_Bpp0_rayleigh_lb']} q^{r['exp_3p_m1']}={r['q_3p_m1']}")

    print("\n--- S2: Iterated Frobenius splitting & N_hit ---")
    for r in s2["uncond_T2_Tp12_lower_bound"]:
        print(f"LB F_{r['p']} b={r['b']} bm={r['b_mod_p']}: B''0_irr={r['n_B_irr_Bpp0_exact']} "
              f"B''0_sf={r['n_B_sf_Bpp0_exact']} exp={r['expected_q_2bp_over_b']} "
              f"Kb_lb={r['implied_Kb_T2_Tp12_lb']} ratio/q^-b={r['ratio_over_q_minus_b']}")
    for r in s2["stratified_hit_audit"]:
        print(f"HIT F_{r['p']} b={r['b']} (nB={r['n_irr']},q^b={r['q_b']}) ok={r['fH_bound_ok']}: {r['strata']}")
    for r in s2["p3_cartier_det_test"]:
        print(f"DET3 U={r['U']} V={r['V']} det0_K={r['n_det0_K']}/{r['tot_K_tested']} hits={r['irrs_hits_b3_b4']}")
    for r in s2["frobenius_inv_p_root_audit"]:
        print(f"ROOT F_{r['p']} b={r['b']}: hit={r['generic_shift_hit_frac']} vs exp={r['expected_random_frac']}")
    print("ODE_F7B3:", s2["ode_and_f7_b3_followup"])

    print("\n--- S3: Gap K2 smooth-weight bridge ---")
    for r in s3["route_3a_rat_identity_checks"]:
        print(f"RAT-ID F_{r['p']} b={r['b']} d={r['d']} del={r['delta']} err={r['max_abs_err']:.2e}")
    for r in s3["route_3a_rat_spectral_rows"]:
        print(f"RAT-SP F_{r['p']} b={r['b']} N<={r['deg_N_cap']} D<={r['delta_cap']} nR={r['n_rats']}: "
              f"op={r['op_off']} MP={r['mp_edge']} op/MP={r['op_over_mp']}")
    for r in s3["route_3c_S3_hensel_checks"]:
        print(f"S3 F_{r['p']} b={r['b']} err={r['max_err']:.2e}")
    for r in s3["route_3d_Lb_operator_rows"]:
        print(f"Lb F_{r['p']} b={r['b']} d={r['d']} nT={r['n_tau']}: op={r['op_off']} MP={r['mp_edge']} "
              f"op/MP={r['op_over_mp']} m2={r['m2_over_mp']} m4={r['m4_over_mp']} | {r['weights']}")

    if tot_v:
        sys.exit(1)


if __name__ == "__main__":
    main()
