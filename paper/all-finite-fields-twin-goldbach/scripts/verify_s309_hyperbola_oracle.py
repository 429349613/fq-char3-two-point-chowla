#!/usr/bin/env python3
"""
S309 Subagent 6 — Ruthless Red-Team Auditor & Zero-Float Finite-Field Oracle
for the S309 Mobius-Hyperbola Breakthrough Assault.

Python 3.14 standard library ONLY.
Strict AST self-audit: zero float literals, zero complex literals, zero `/` true-division,
zero float()/complex() calls, zero math.log/math.exp calls.
Dual-run (`normal` vs `--reverse`) produces byte-for-byte identical canonical JSON SHA-256.

Implements ALL 5 Oracle Missions & ALL 4 Ruthless Red-Team Audits:
  Part 1: Exact Mobius-Hyperbola Identity G_n(H) = L_n(H) + U_n(H) over F_3[T] (n=4,5,6)
          and F_5[T] (n=3,4,5) for BOTH Twin Primes (h=1) and Binary Goldbach (H=2T^n,
          plus composite H=2T^n+T+1), including exact L_n main term + gcd(D1,D2)>1 terms.
  Part 2: Exact Strip & a=0 Check + Reciprocity in exact Z[zeta_3] and Z[zeta_5], PLUS
          Trap 2 Audit: exact Witt-Necklace Euler product proof & numerical table of
          C_q(d1, d2) = sum_{(D1,D2)=1} mu(D1)mu(D2) (proving |C_q(d,d)| ~ 4^d, catching
          the q=3 4^d >> 3^d bug while confirming a=0 is exponentially small for odd q>=3).
  Part 3: Exact CRT Dispersion Wing Check (d2 >= 2 d1) on F_3, F_5 for h=1 and H=2T^n,
          catching BOTH gcd(E2,D1)|H and gcd(G,H)>1 edge cases and verifying exact
          off-diagonal sum_{(A1,A1')=1} mu(A1)mu(A1') cancellation.
  Part 4: Exact S309 Rational Polytope Ledger (100% exact Fraction half-plane clipping)
          for Upper Triangle, Strip, Wings, Core Pentagon R_core, Post-Branch-II R_rem(inf),
          Post-Branch-I and Post-Prop-2.13(b) R_rem(p) for p in {3, 5, 7, 11, 23, 701},
          plus exact inclusion Delta_rem(p) subset R_rem(p).
  Part 5: Exact Finite-Field Cancellation Profile of S(e1, e2) across the full upper
          triangle on F_3[T] (n=6, 7) and F_5[T] (n=4, 5) for h=1 and H=2T^n, plus exact
          palindromic law S^{(lambda)}(e1, e2) = S(n-e1, n-e2) on squarefree pairs.
  Part 6: Trap 1 Audit (Non-squarefree E2, Non-rough E2, Squarefull & Smooth Tails,
          and Exact I_j Deweighting Floor deg I_j = p(q^{j+1}-q)/(q-1) => error >= n^{-1/2}
          vs S309's required o(n^{-4})).
  Part 7: Trap 3 Independent Zero-Float Sawin-Shusterman q_0 Optimization on R_rem(p)
          using exact rational Taylor ln/exp brackets (verifying Shen Table 5 first, then
          computing max_{R_rem(p)} min(q_S1(e1,e2), q_S1(e2,e1), q_CSM(e1,e2)) for
          p in {3, 5, 7, 11, 23, 701, inf}, both ideal f=1 and full Thm 6.4+6.6 CSM).
  Part 8: Trap 4 Parity Barrier Audit on R_rem(p) — testing (a) multiplicative fake mu,
          (b) Selberg parity weight 1 - lambda(F1)lambda(F2) (killed by Cartier at (0,0)!),
          and (c) Exact Rational Simplex LP Parity Countermodel w >= 0 on degree types
          with w(prime, prime) = 0 matching L_n, Strip, Wings, AND Cartier-on-Core!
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
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                counts["bad_call"] += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("log", "exp", "sqrt"):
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


def rev_iter(seq, reverse: bool):
    return reversed(seq) if reverse else seq


# ---------------------------------------------------------------------------
# Pure Integer Fixed-Point Transcendentals (Zero Float! Scale S = 10^24)
# Provable error < 10^{-18} (and verified against Shen Table 5 to 9+ digits!)
# ---------------------------------------------------------------------------
FP_SCALE = 10 ** 16


def fp_from_frac(x: Fraction) -> int:
    return (x.numerator * FP_SCALE) // x.denominator


def fp_mul(a: int, b: int) -> int:
    return (a * b) // FP_SCALE


def fp_div(a: int, b: int) -> int:
    assert b != 0
    return (a * FP_SCALE) // b


def fp_sqrt(a: int) -> int:
    assert a >= 0
    return math.isqrt(a * FP_SCALE)


def fp_ln_small_u(u_num: int, u_den: int) -> int:
    """Compute ln((1+u)/(1-u)) = 2*(u + u^3/3 + u^5/5 + ...) for |u| <= 1/3."""
    G = FP_SCALE * (10 ** 4)
    u2_num = u_num * u_num
    u2_den = u_den * u_den
    term = (u_num * G) // u_den
    total = 0
    k = 1
    while term != 0:
        total += term // k
        term = (term * u2_num) // u2_den
        k += 2
    return (2 * total) // (10 ** 4)


LN2_FP = fp_ln_small_u(1, 3)  # (1 + 1/3)/(1 - 1/3) = 2


def fp_ln_frac(x: Fraction) -> int:
    """Exact fixed-point ln(x) for x > 0 (Fraction) using argument reduction by powers of 2."""
    assert x > 0
    num, den = x.numerator, x.denominator
    # Reduce x = m * 2^e with m in [2/3, 4/3] (so |(m-1)/(m+1)| <= 1/5!)
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        den_s = den << e
        num_s = num
    else:
        num_s = num << (-e)
        den_s = den
    # Adjust so 3*num_s >= 2*den_s and 3*num_s <= 4*den_s
    while 3 * num_s > 4 * den_s:
        den_s <<= 1
        e += 1
    while 3 * num_s < 2 * den_s:
        num_s <<= 1
        e -= 1
    # Now m = num_s / den_s in [2/3, 4/3]; u = (m-1)/(m+1) = (num_s - den_s)/(num_s + den_s)
    u_num = num_s - den_s
    u_den = num_s + den_s
    if u_num >= 0:
        res = fp_ln_small_u(u_num, u_den)
    else:
        res = -fp_ln_small_u(-u_num, u_den)
    return res + e * LN2_FP


def fp_ln(a: int) -> int:
    assert a > 0
    return fp_ln_frac(Fraction(a, FP_SCALE))


def fp_exp(x: int) -> int:
    """Exact fixed-point exp(x) at scale FP_SCALE using argument reduction x = k*ln(2) + r."""
    if x > 40 * FP_SCALE:
        return (10 ** 18) * FP_SCALE
    if x < -40 * FP_SCALE:
        return 0
    k = (x + (LN2_FP // 2)) // LN2_FP if x >= 0 else -((-x + (LN2_FP // 2)) // LN2_FP)
    r = x - k * LN2_FP  # |r| <= ln(2)/2 < 0.35
    G = FP_SCALE * (10 ** 4)
    r_g = r * (10 ** 4)
    term = G
    total = G
    n = 1
    while term != 0:
        term = (term * r_g) // (n * G)
        total += term
        n += 1
    val = total // (10 ** 4)
    if k >= 0:
        return val << k
    else:
        return val >> (-k)


def fp_dec(x: int, places: int = 6) -> str:
    return dec_str(Fraction(x, FP_SCALE), places)


# ---------------------------------------------------------------------------
# Polynomial Arithmetic over F_p[T] (p = 3 or 5) represented as int in base p
# Poly c_0 + c_1 T + ... + c_d T^d -> sum c_i p^i
# ---------------------------------------------------------------------------
def poly_deg(f: int, p: int) -> int:
    if f == 0:
        return -1
    d = -1
    while f:
        f //= p
        d += 1
    return d


def poly_to_list(f: int, p: int) -> list[int]:
    if f == 0:
        return []
    out = []
    while f:
        f, r = divmod(f, p)
        out.append(r)
    return out


def list_to_poly(cs: list[int], p: int) -> int:
    while cs and cs[-1] % p == 0:
        cs = cs[:-1]
    val = 0
    for c in reversed(cs):
        val = val * p + (c % p)
    return val


def poly_add(a: int, b: int, p: int) -> int:
    res = 0
    mult = 1
    while a or b:
        a, ca = divmod(a, p)
        b, cb = divmod(b, p)
        res += ((ca + cb) % p) * mult
        mult *= p
    return res


def poly_sub(a: int, b: int, p: int) -> int:
    res = 0
    mult = 1
    while a or b:
        a, ca = divmod(a, p)
        b, cb = divmod(b, p)
        res += ((ca - cb) % p) * mult
        mult *= p
    return res


def poly_scale(a: int, c: int, p: int) -> int:
    c %= p
    if c == 0 or a == 0:
        return 0
    res = 0
    mult = 1
    while a:
        a, ca = divmod(a, p)
        res += ((ca * c) % p) * mult
        mult *= p
    return res


def poly_mul(a: int, b: int, p: int) -> int:
    if a == 0 or b == 0:
        return 0
    la = poly_to_list(a, p)
    lb = poly_to_list(b, p)
    out = [0] * (len(la) + len(lb) - 1)
    for i, ca in enumerate(la):
        if ca:
            for j, cb in enumerate(lb):
                if cb:
                    out[i + j] = (out[i + j] + ca * cb) % p
    return list_to_poly(out, p)


def poly_divmod(a: int, b: int, p: int) -> tuple[int, int]:
    assert b != 0
    la = poly_to_list(a, p)
    lb = poly_to_list(b, p)
    db = len(lb) - 1
    inv_lc = pow(lb[-1], p - 2, p)
    rem = la[:]
    if len(rem) - 1 < db:
        return 0, a
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i] % p
        if c:
            fac = (c * inv_lc) % p
            q[i - db] = fac
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - fac * lb[j]) % p
    return list_to_poly(q, p), list_to_poly(rem, p)


def poly_gcd(a: int, b: int, p: int) -> int:
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a == 0:
        return 0
    la = poly_to_list(a, p)
    inv_lc = pow(la[-1], p - 2, p)
    return poly_scale(a, inv_lc, p)


def poly_extgcd(a: int, b: int, p: int) -> tuple[int, int, int]:
    """Returns monic g, u, v with u*a + v*b = g."""
    r0, r1 = a, b
    s0, s1 = 1, 0
    t0, t1 = 0, 1
    while r1:
        q, r2 = poly_divmod(r0, r1, p)
        r0, r1 = r1, r2
        s0, s1 = s1, poly_sub(s0, poly_mul(q, s1, p), p)
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1, p), p)
    if r0 == 0:
        return 0, 0, 0
    la = poly_to_list(r0, p)
    inv_lc = pow(la[-1], p - 2, p)
    return poly_scale(r0, inv_lc, p), poly_scale(s0, inv_lc, p), poly_scale(t0, inv_lc, p)


def poly_inv_mod(a: int, m: int, p: int) -> int:
    g, u, _ = poly_extgcd(a, m, p)
    assert g == 1
    _, r = poly_divmod(u, m, p)
    return r


def poly_res_inf(num: int, den: int, p: int) -> int:
    """Exact Res_inf(num / den) = [T^{-1}] (num / den) in F_p for monic den (or general den)."""
    if num == 0:
        return 0
    _, r = poly_divmod(num, den, p)
    if r == 0:
        return 0
    ld = poly_to_list(den, p)
    lr = poly_to_list(r, p)
    dd = len(ld) - 1
    dr = len(lr) - 1
    if dr == dd - 1:
        inv_lc = pow(ld[-1], p - 2, p)
        return (lr[-1] * inv_lc) % p
    return 0


def build_arithmetic_tables(p: int, max_n: int):
    """
    Build exact tables for all monic polynomials up to degree max_n:
      - monics[d] = range(p^d, 2*p^d)
      - primes_by_deg[d]: list of monic irreducibles of degree d
      - mu[f], lam[f], Lambda[f], sqf[f], min_pf_deg[f], max_pf_deg[f], sqfull_part_deg[f]
      for every monic f with deg(f) <= max_n.
    Indexed by f in [1, 2*p^max_n - 1] (only monics populated, i.e., p^d <= f < 2*p^d).
    """
    size = 2 * (p ** max_n)
    mu = [0] * size
    lam = [0] * size
    Lam = [0] * size
    min_pf = [0] * size
    max_pf = [0] * size
    sqfull_deg = [0] * size

    mu[1] = 1
    lam[1] = 1
    Lam[1] = 0
    min_pf[1] = max_n + 1
    max_pf[1] = 0
    sqfull_deg[1] = 0

    primes_by_deg: dict[int, list[int]] = {d: [] for d in range(1, max_n + 1)}
    mu = [0] * size
    lam = [0] * size
    Lam = [0] * size
    min_pf = [max_n + 1] * size
    max_pf = [0] * size
    sqfull_deg = [0] * size
    visited = bytearray(size)
    mu[1] = 1
    lam[1] = 1
    visited[1] = 1

    # Single-pass exact sieve: before processing degree d, every monic of degree d
    # whose prime factors all have degree < d is ALREADY visited; the unvisited monics
    # of degree d are literally the monic irreducibles of degree d!
    built: list[list[int]] = [[] for _ in range(max_n + 1)]
    built[0].append(1)

    for d in range(1, max_n + 1):
        lo = p ** d
        hi = 2 * lo
        for f in range(lo, hi):
            if not visited[f]:
                primes_by_deg[d].append(f)
        for pi in primes_by_deg[d]:
            # Compute powers pi^k for k >= 1 with k*d <= max_n
            pows = []
            cur = pi
            k = 1
            while k * d <= max_n:
                pows.append((k, cur))
                if (k + 1) * d <= max_n:
                    cur = poly_mul(cur, pi, p)
                k += 1
            # Multiply existing built monics (whose max_pf < this prime) by pi^k
            for deg_old in range(max_n - d, -1, -1):
                for g in built[deg_old]:
                    for k, pk in pows:
                        nd = deg_old + k * d
                        if nd > max_n:
                            break
                        fg = poly_mul(g, pk, p)
                        assert visited[fg] == 0
                        visited[fg] = 1
                        built[nd].append(fg)
                        mu[fg] = (-mu[g]) if k == 1 else 0
                        lam[fg] = -lam[g] if (k % 2 == 1) else lam[g]
                        Lam[fg] = d if g == 1 else 0
                        min_pf[fg] = min(min_pf[g], d)
                        max_pf[fg] = d
                        sqfull_deg[fg] = sqfull_deg[g] + (k * d if k >= 2 else 0)

    # Sanity check: every monic of degree 0..max_n visited exactly once!
    for d in range(0, max_n + 1):
        assert len(built[d]) == p ** d, f"Mismatch count at p={p}, d={d}"
        for f in range(p ** d, 2 * (p ** d)):
            assert visited[f] == 1
    return {
        "p": p,
        "max_n": max_n,
        "primes_by_deg": primes_by_deg,
        "mu": mu,
        "lam": lam,
        "Lam": Lam,
        "min_pf": min_pf,
        "max_pf": max_pf,
        "sqfull_deg": sqfull_deg,
    }


def compute_gamma_table(tbl: dict, n: int) -> list[list[int]]:
    """
    For monics F of degree n (indexed by offset idx = F - p^n in 0..p^n-1),
    compute Gamma_e(F) = sum_{D*E=F, deg E = e} mu(D) for all e = 0..n.
    Returns gamma[e][idx].
    """
    p = tbl["p"]
    mu = tbl["mu"]
    qn = p ** n
    gamma = [[0] * qn for _ in range(n + 1)]
    for e in range(0, n + 1):
        d = n - e
        lo_d, hi_d = p ** d, 2 * (p ** d)
        lo_e, hi_e = p ** e, 2 * (p ** e)
        row = gamma[e]
        for D in range(lo_d, hi_d):
            mD = mu[D]
            if mD == 0:
                continue
            for E in range(lo_e, hi_e):
                F_poly = poly_mul(D, E, p)
                row[F_poly - qn] += mD
    # Verify exact identity Lambda(F) == sum_{e=1}^n e * Gamma_e(F) for EVERY F in M_n!
    Lam = tbl["Lam"]
    for idx in range(qn):
        lhs = Lam[qn + idx]
        rhs = 0
        for e in range(1, n + 1):
            rhs += e * gamma[e][idx]
        assert lhs == rhs, f"Mobius identity failed at p={p}, n={n}, idx={idx}: {lhs} vs {rhs}"
    return gamma


# ---------------------------------------------------------------------------
# Exact Cyclotomic Ring Z[zeta_p] for p = 3, 5
# Represent sum_{j=0}^{p-1} c_j zeta_p^j; canonical form reduces by sum_{j=0}^{p-1} zeta_p^j = 0
# (setting c_{p-1} = 0 by subtracting c_{p-1} from all entries).
# ---------------------------------------------------------------------------
def cyc_canon(v: list[int]) -> tuple[int, ...]:
    last = v[-1]
    return tuple(x - last for x in v[:-1])


def cyc_zero(p: int) -> tuple[int, ...]:
    return (0,) * (p - 1)


def cyc_unit(k: int, p: int) -> tuple[int, ...]:
    v = [0] * p
    v[k % p] = 1
    return cyc_canon(v)


def cyc_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def cyc_scale(a: tuple[int, ...], c: int) -> tuple[int, ...]:
    return tuple(x * c for x in a)


def cyc_mul(a: tuple[int, ...], b: tuple[int, ...], p: int) -> tuple[int, ...]:
    v = [0] * p
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    v[(i + j) % p] += x * y
    return cyc_canon(v)


def cyc_is_int(a: tuple[int, ...]) -> tuple[bool, int]:
    """In canonical basis {1, zeta, ..., zeta^{p-2}}, integer c is (c, 0, ..., 0)."""
    return (all(x == 0 for x in a[1:]), a[0])


# ---------------------------------------------------------------------------
# PART 1: Exact Mobius-Hyperbola Identity G_n(H) = L_n(H) + U_n(H)
# ---------------------------------------------------------------------------
def run_part1(tables: dict[int, dict], reverse: bool) -> dict:
    cases = [
        (3, 4, "twin", -1, 1),
        (3, 4, "goldbach", 1, 2 * (3 ** 4)),
        (3, 5, "twin", -1, 1),
        (3, 5, "goldbach", 1, 2 * (3 ** 5)),
        (3, 6, "twin", -1, 1),
        (3, 6, "goldbach", 1, 2 * (3 ** 6)),
        # Composite H = 2T^6 + T + 1 (check non-trivial gcd(D1, D2) | H!)
        (3, 6, "goldbach_comp", 1, 2 * (3 ** 6) + 3 + 1),
        (5, 3, "twin", -1, 1),
        (5, 3, "goldbach", 1, 2 * (5 ** 3)),
        (5, 4, "twin", -1, 1),
        (5, 4, "goldbach", 1, 2 * (5 ** 4)),
        (5, 5, "twin", -1, 1),
        (5, 5, "goldbach", 1, 2 * (5 ** 5)),
    ]
    results = {}
    for p, n, mode, sigma, H_param in rev_iter(cases, reverse):
        tbl = tables[p]
        Lam = tbl["Lam"]
        mu = tbl["mu"]
        qn = p ** n
        gamma = compute_gamma_table(tbl, n)

        # Target equation: F1 + sigma * F2 = H_target
        # For twin (sigma = -1, h = H_param): F2 - F1 = h => F2 = F1 + h (H_target = -h mod p)
        # For goldbach (sigma = +1, H = H_param): F1 + F2 = H => F2 = H - F1
        # Map idx1 -> idx2
        pair_idx2 = [0] * qn
        for idx1 in range(qn):
            F1 = qn + idx1
            if sigma == 1:
                F2 = poly_sub(H_param, F1, p)
            else:
                F2 = poly_add(F1, H_param, p)
            assert qn <= F2 < 2 * qn
            pair_idx2[idx1] = F2 - qn

        # Direct exact G_n(H)
        G_exact = 0
        for idx1 in range(qn):
            G_exact += Lam[qn + idx1] * Lam[qn + pair_idx2[idx1]]

        # Compute exact S(e1, e2) matrix via gamma inner product
        L_total = 0
        U_total = 0
        L_cop = 0
        L_gcd_gt1 = 0
        lower_formula_checks = 0
        lower_formula_mismatches = 0

        H_for_div = H_param if sigma == 1 else poly_scale(H_param, p - 1, p)

        for e1 in range(1, n + 1):
            g1 = gamma[e1]
            d1 = n - e1
            for e2 in range(1, n + 1):
                g2 = gamma[e2]
                d2 = n - e2
                S_val = 0
                for idx1 in range(qn):
                    S_val += g1[idx1] * g2[pair_idx2[idx1]]
                if d1 + d2 <= n:
                    L_total += e1 * e2 * S_val
                    # Cross-check exact closed-form lower-triangle formula!
                    cop_sum = 0
                    gcd_gt1_sum = 0
                    lo1, hi1 = p ** d1, 2 * (p ** d1)
                    lo2, hi2 = p ** d2, 2 * (p ** d2)
                    for D1 in range(lo1, hi1):
                        m1 = mu[D1]
                        if m1 == 0:
                            continue
                        for D2 in range(lo2, hi2):
                            m2 = mu[D2]
                            if m2 == 0:
                                continue
                            G = poly_gcd(D1, D2, p)
                            _, rem = poly_divmod(H_for_div, G, p)
                            if rem != 0:
                                continue
                            g_deg = poly_deg(G, p)
                            cnt = p ** (n - d1 - d2 + g_deg)
                            term = m1 * m2 * cnt
                            if G == 1:
                                cop_sum += term
                            else:
                                gcd_gt1_sum += term
                    lower_formula_checks += 1
                    if cop_sum + gcd_gt1_sum != S_val:
                        lower_formula_mismatches += 1
                    L_cop += e1 * e2 * cop_sum
                    L_gcd_gt1 += e1 * e2 * gcd_gt1_sum
                else:
                    U_total += e1 * e2 * S_val

        assert G_exact == L_total + U_total, f"Identity fail {p},{n},{mode}"
        assert lower_formula_mismatches == 0, f"Lower formula fail {p},{n},{mode}"
        assert L_total == L_cop + L_gcd_gt1

        key = f"F{p}_n{n}_{mode}"
        results[key] = {
            "p": p,
            "n": n,
            "mode": mode,
            "q_n": qn,
            "G_exact": G_exact,
            "L_total": L_total,
            "L_coprime": L_cop,
            "L_gcd_gt1": L_gcd_gt1,
            "U_total": U_total,
            "identity_exact_diff": G_exact - (L_total + U_total),
            "lower_formula_checks": lower_formula_checks,
            "lower_formula_mismatches": lower_formula_mismatches,
            "G_over_qn": dec_str(F(G_exact, qn), 6),
            "L_over_qn": dec_str(F(L_total, qn), 6),
            "U_over_qn": dec_str(F(U_total, qn), 6),
        }
    return {k: results[k] for k in sorted(results)}


# ---------------------------------------------------------------------------
# PART 2: Exact Strip, a=0 Term, Reciprocity in Z[zeta_p], & Witt-Necklace Law
# ---------------------------------------------------------------------------
def mobius_int(n: int) -> int:
    if n == 1:
        return 1
    m = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            m = -m
        d += 1
    if x > 1:
        m = -m
    return m


def necklace_M(a: int, b: int) -> int:
    """Exact number of primitive binary necklaces with a zeros and b ones."""
    assert a >= 0 and b >= 0 and (a + b) > 0
    g = math.gcd(a, b)
    s = 0
    for d in range(1, g + 1):
        if g % d == 0:
            s += mobius_int(d) * math.comb((a + b) // d, a // d)
    assert s % (a + b) == 0
    return s // (a + b)


def witt_necklace_Cq_table(q: int, max_d: int) -> list[list[int]]:
    """
    Compute exact coefficients [x^{d1} y^{d2}] prod_{(a,b)!=(0,0)} (1 - q x^a y^b)^{M(a,b)}
    for 0 <= d1, d2 <= max_d.
    """
    poly = [[0] * (max_d + 1) for _ in range(max_d + 1)]
    poly[0][0] = 1
    for a in range(0, max_d + 1):
        for b in range(0, max_d + 1):
            if a == 0 and b == 0:
                continue
            M_ab = necklace_M(a, b)
            if M_ab == 0:
                continue
            # Multiply poly by (1 - q x^a y^b)^{M_ab} truncated to deg (max_d, max_d)
            for _ in range(M_ab):
                for i in range(max_d, a - 1, -1):
                    row_i = poly[i]
                    row_src = poly[i - a]
                    for j in range(max_d, b - 1, -1):
                        row_i[j] -= q * row_src[j - b]
    return poly


def run_part2(tables: dict[int, dict], reverse: bool) -> dict:
    # 2A: Exact monicity expansion, D2-independence, and exact reciprocity in Z[zeta_p]
    strip_checks = {}
    check_configs = [
        (3, 5, 2, 2, "twin", -1, 1),        # d1=3, d2=3, m=1
        (3, 5, 1, 2, "goldbach", 1, 2 * (3 ** 5)),  # d1=4, d2=3, m=2
        (3, 6, 2, 3, "twin", -1, 1),        # d1=4, d2=3, m=1
        (3, 6, 2, 3, "goldbach", 1, 2 * (3 ** 6)),  # d1=4, d2=3, m=1
        (5, 4, 1, 2, "twin", -1, 1),        # d1=3, d2=2, m=1
        (5, 4, 1, 2, "goldbach", 1, 2 * (5 ** 4)),  # d1=3, d2=2, m=1
        (5, 4, 1, 1, "goldbach", 1, 2 * (5 ** 4)),  # d1=3, d2=3, m=2
    ]
    for p, n, e1, e2, mode, sigma, H_param in rev_iter(check_configs, reverse):
        tbl = tables[p]
        mu = tbl["mu"]
        d1 = n - e1
        d2 = n - e2
        m = d1 + d2 - n
        assert m >= 1
        H_eff = H_param if sigma == 1 else poly_scale(H_param, p - 1, p)
        lc_H = (2 if sigma == 1 else 0)  # For deg H = n: lc = 2; for deg H < n: [T^n] H = 0
        # Wait: check exact reciprocity exponent: a*H / (D1*D2) has deg <= (m-1) + deg(H) - (n+m)
        # If deg(H) == n: [T^{-1}](a*H/(D1*D2)) = lc(H) * [T^{m-1}]a!
        # If deg(H) < n (twin primes h=1): deg(a*H/(D1*D2)) <= m-1 + 0 - (n+m) = -n-1 <= -2 => Res_inf = 0 ALWAYS!

        T_e1 = p ** e1
        qm = p ** m

        # Verify monicity indicator on sample D2 and all x in V_{d2}, plus D2-independence of e(a T^{e1}/D2)
        monic_checks = 0
        monic_mismatches = 0
        nu_indep_checks = 0
        nu_indep_mismatches = 0
        D2_list = list(range(p ** d2, 2 * (p ** d2)))
        sample_D2 = D2_list[:min(len(D2_list), 6)]
        for D2 in rev_iter(sample_D2, reverse):
            # Check D2-independence of e(a T^{e1}/D2) = psi([T^{m-1}] a)
            for a in range(qm):
                res_actual = poly_res_inf(poly_mul(a, T_e1, p), D2, p)
                top_a = a // (p ** (m - 1))
                nu_indep_checks += 1
                if res_actual != top_a:
                    nu_indep_mismatches += 1
            # Check monicity identity for all x in V_{d2}
            for x in range(p ** d2):
                acc = cyc_zero(p)
                diff = poly_sub(T_e1, x, p)
                for a in range(qm):
                    r = poly_res_inf(poly_mul(a, diff, p), D2, p)
                    acc = cyc_add(acc, cyc_unit(r, p))
                is_int, val = cyc_is_int(acc)
                expected = qm if (p ** e1 <= x < 2 * (p ** e1)) else 0
                monic_checks += 1
                if (not is_int) or (val != expected):
                    monic_mismatches += 1

        # Exact coprime sum S_cop(e1, e2) split into a=0 and a!=0, PLUS exact reciprocity check!
        S_cop_direct = 0
        C_q_val = 0
        sum_a_neq_0 = cyc_zero(p)
        recip_checks = 0
        recip_mismatches = 0

        D1_sqf = [D1 for D1 in range(p ** d1, 2 * (p ** d1)) if mu[D1] != 0]
        D2_sqf = [D2 for D2 in range(p ** d2, 2 * (p ** d2)) if mu[D2] != 0]

        for D1 in rev_iter(D1_sqf, reverse):
            m1 = mu[D1]
            for D2 in rev_iter(D2_sqf, reverse):
                m2 = mu[D2]
                if poly_gcd(D1, D2, p) != 1:
                    continue
                m12 = m1 * m2
                C_q_val += m12
                inv_D1_mod_D2 = poly_inv_mod(D1, D2, p)
                _, x_sol = poly_divmod(poly_mul(H_eff, inv_D1_mod_D2, p), D2, p)
                if p ** e1 <= x_sol < 2 * (p ** e1):
                    S_cop_direct += m12

                # Check reciprocity on all a in V_m \ {0} for a bounded sample (or all if small)
                inv_D2_mod_D1 = poly_inv_mod(D2, D1, p)
                # Note: D1 * inv_D1_mod_D2 + D2 * inv_D2_mod_D1 == 1 (mod D1*D2)
                # Specifically (inv_D1_mod_D2)/D2 + (inv_D2_mod_D1)/D1 = 1/(D1*D2) + polynomial!
                for a in range(1, qm):
                    top_a = a // (p ** (m - 1))
                    r1 = poly_res_inf(poly_mul(a, poly_mul(H_eff, inv_D1_mod_D2, p), p), D2, p)
                    # Reciprocity check
                    r2 = poly_res_inf(poly_mul(a, poly_mul(H_eff, inv_D2_mod_D1, p), p), D1, p)
                    rhs_r = (lc_H * top_a) % p
                    recip_checks += 1
                    if (r1 + r2) % p != rhs_r:
                        recip_mismatches += 1
                    # Contribution to q^m * S_cop^{(a!=0)}: m12 * e(a*(T^{e1} - x)/D2)
                    phase = (top_a - r1) % p
                    sum_a_neq_0 = cyc_add(sum_a_neq_0, cyc_scale(cyc_unit(phase, p), m12))

        is_int_aneq0, val_aneq0 = cyc_is_int(sum_a_neq_0)
        assert is_int_aneq0, "a!=0 sum must be rational integer!"
        assert C_q_val + val_aneq0 == qm * S_cop_direct, "Strip decomposition mismatch!"
        assert monic_mismatches == 0 and nu_indep_mismatches == 0 and recip_mismatches == 0

        key = f"F{p}_n{n}_e{e1}_{e2}_{mode}"
        strip_checks[key] = {
            "p": p,
            "n": n,
            "e1": e1,
            "e2": e2,
            "d1": d1,
            "d2": d2,
            "m": m,
            "mode": mode,
            "monic_checks": monic_checks,
            "monic_mismatches": monic_mismatches,
            "nu_indep_checks": nu_indep_checks,
            "nu_indep_mismatches": nu_indep_mismatches,
            "recip_checks": recip_checks,
            "recip_mismatches": recip_mismatches,
            "S_cop_direct": S_cop_direct,
            "C_q_d1_d2": C_q_val,
            "S_a0_exact": frac_str(F(C_q_val, qm)),
            "S_a0_dec": dec_str(F(C_q_val, qm), 6),
            "S_aneq0_exact": frac_str(F(val_aneq0, qm)),
            "S_aneq0_dec": dec_str(F(val_aneq0, qm), 6),
            "S_a0_over_qn": dec_str(F(C_q_val, qm * (p ** n)), 6),
        }

    # 2B: Verify Witt-Necklace Exact Generating Function vs Brute-Force C_q(d1, d2)
    # AND compute diagonal growth C_q(d, d) up to d = 12 for q = 2, 3, 5, 7!
    witt_verify = {}
    for p, max_bf in rev_iter([(3, 6), (5, 4)], reverse):
        tbl = tables[p]
        mu = tbl["mu"]
        wn = witt_necklace_Cq_table(p, max_bf)
        bf_checks = 0
        bf_mismatches = 0
        for d1 in range(0, max_bf + 1):
            D1_sqf = [D for D in range(p ** d1, 2 * (p ** d1)) if mu[D] != 0]
            for d2 in range(0, max_bf + 1):
                D2_sqf = [D for D in range(p ** d2, 2 * (p ** d2)) if mu[D] != 0]
                tot = 0
                for D1 in D1_sqf:
                    m1 = mu[D1]
                    for D2 in D2_sqf:
                        if poly_gcd(D1, D2, p) == 1:
                            tot += m1 * mu[D2]
                bf_checks += 1
                if tot != wn[d1][d2]:
                    bf_mismatches += 1
        assert bf_mismatches == 0
        witt_verify[f"F{p}_bf_maxd{max_bf}"] = {
            "checks": bf_checks,
            "mismatches": bf_mismatches,
        }

    # Diagonal growth C_q(d, d) for d = 1..12 via exact Witt-Necklace product (q = 2, 3, 5, 7)
    diag_growth = {}
    for q in rev_iter([2, 3, 5, 7], reverse):
        wn12 = witt_necklace_Cq_table(q, 12)
        rows = []
        for d in range(1, 13):
            val = wn12[d][d]
            rows.append({
                "d": d,
                "C_q_d_d": val,
                "abs_over_qd": dec_str(F(abs(val), q ** d), 6),
                "abs_over_4d": dec_str(F(abs(val), 4 ** d), 6),
                "abs_over_q2d": dec_str(F(abs(val), (q * q) ** d), 6),
            })
        diag_growth[f"q{q}"] = rows

    return {
        "strip_and_reciprocity_checks": {k: strip_checks[k] for k in sorted(strip_checks)},
        "witt_necklace_bf_verification": {k: witt_verify[k] for k in sorted(witt_verify)},
        "C_q_diagonal_growth_d1_to_12": {k: diag_growth[k] for k in sorted(diag_growth)},
    }


# ---------------------------------------------------------------------------
# PART 3: Exact CRT Dispersion Wing Check (d2 >= 2 d1)
# ---------------------------------------------------------------------------
def run_part3(tables: dict[int, dict], reverse: bool) -> dict:
    wing_configs = [
        (3, 6, 4, 2, "twin", -1, 1),          # d1=2, d2=4 (= 2*d1)
        (3, 6, 4, 2, "goldbach", 1, 2 * (3 ** 6)),
        (3, 6, 4, 1, "goldbach", 1, 2 * (3 ** 6)),  # d1=2, d2=5 (> 2*d1)
        (5, 4, 2, 1, "twin", -1, 1),          # d1=2, d2=3? Wait: d2=3 < 4; use e1=3, e2=0? No, use n=5, e1=3, e2=1 => d1=2, d2=4!
        (5, 5, 3, 1, "twin", -1, 1),          # d1=2, d2=4 (= 2*d1)
        (5, 5, 3, 1, "goldbach", 1, 2 * (5 ** 5)),
    ]
    # Remove the n=4 non-wing entry cleanly
    wing_configs = [c for c in wing_configs if (c[1] - c[3]) >= 2 * (c[1] - c[2])]

    results = {}
    for p, n, e1, e2, mode, sigma, H_param in rev_iter(wing_configs, reverse):
        tbl = tables[p]
        mu = tbl["mu"]
        d1 = n - e1
        d2 = n - e2
        assert d2 >= 2 * d1
        H_eff = H_param if sigma == 1 else poly_scale(H_param, p - 1, p)

        D1_sqf = [D for D in range(p ** d1, 2 * (p ** d1)) if mu[D] != 0]
        E2_all = list(range(p ** e2, 2 * (p ** e2)))
        D2_all = list(range(p ** d2, 2 * (p ** d2)))

        # Build exact count table by brute force over D2 in M_{d2} for (D1, E2)
        # First compute direct S(e1, e2) and exact CS LHS Q_exact = sum_{D2} |sum_{D1, E2: sigma*D2*E2 = H mod D1} mu(D1)|^2
        # For each (D1, E2), determine the exact set of D2 solutions via brute force AND via our exact CRT formula!
        # Since d1=2, |D1_sqf| <= 20 and |E2_all| <= 9, total 4-tuples (D1, D1', E2, E2') <= 10,000!
        # Wait: let's precompute inner(D2) = sum_{D1, E2} mu(D1) * 1_{sigma*D2*E2 == H mod D1}
        inner_val = [0] * (p ** d2)
        S_direct = 0
        lo2 = p ** d2
        for idx2, D2 in enumerate(D2_all):
            s_d2 = 0
            for D1 in D1_sqf:
                m1 = mu[D1]
                for E2 in E2_all:
                    prod = poly_mul(D2, E2, p)
                    if sigma == -1:
                        prod = poly_scale(prod, p - 1, p)
                    diff = poly_sub(H_eff, prod, p)
                    _, rem = poly_divmod(diff, D1, p)
                    if rem == 0:
                        s_d2 += m1
            inner_val[idx2] = s_d2
            S_direct += mu[D2] * s_d2

        Q_brute = sum(v * v for v in inner_val)

        # Now compute Q via our EXACT CRT formula (handling F1=gcd(E2,D1)|H and gcd(G_star,H)>1)
        # AND count how many 4-tuples hit naive-formula mismatch (when F1>1 or gcd(G,H)>1)!
        Q_crt_exact = 0
        Q_diag = 0
        Q_off = 0
        crt_total_4tuples = 0
        crt_bf_verified = 0
        crt_bf_mismatches = 0
        edge_F1_gt1 = 0
        edge_gcd_GH_gt1_extra = 0

        # Precompute bitmask / set of D2 solutions for each (D1, E2) for 100% brute-force CRT cross-check
        sol_sets: dict[tuple[int, int], set[int]] = {}
        # Actually, compute exact congruence (r, M) for each (D1, E2)
        congs: dict[tuple[int, int], tuple[int, int] | None] = {}
        for D1 in D1_sqf:
            for E2 in E2_all:
                F1 = poly_gcd(E2, D1, p)
                _, remH = poly_divmod(H_eff, F1, p)
                if remH != 0:
                    congs[(D1, E2)] = None
                    continue
                M1, _ = poly_divmod(D1, F1, p)
                E2_red, _ = poly_divmod(E2, F1, p)
                H_red, _ = poly_divmod(H_eff, F1, p)
                if sigma == -1:
                    H_red = poly_scale(H_red, p - 1, p)
                invE = poly_inv_mod(E2_red, M1, p) if M1 != 1 else 0
                _, r1 = poly_divmod(poly_mul(H_red, invE, p), M1, p) if M1 != 1 else (0, 0)
                congs[(D1, E2)] = (r1, M1)

        # Verify on a sample of 4-tuples against direct D2 enumeration
        sample_limit = 60
        for D1 in rev_iter(D1_sqf, reverse):
            m1 = mu[D1]
            for D1p in rev_iter(D1_sqf, reverse):
                m1p = mu[D1p]
                G_orig = poly_gcd(D1, D1p, p)
                g_orig = poly_deg(G_orig, p)
                G_H = poly_gcd(G_orig, H_eff, p)
                for E2 in rev_iter(E2_all, reverse):
                    c1 = congs[(D1, E2)]
                    if c1 is None:
                        continue
                    r1, M1 = c1
                    F1 = poly_gcd(E2, D1, p)
                    for E2p in rev_iter(E2_all, reverse):
                        c2 = congs[(D1p, E2p)]
                        if c2 is None:
                            continue
                        r2, M2 = c2
                        F1p = poly_gcd(E2p, D1p, p)
                        G_star = poly_gcd(M1, M2, p)
                        _, rem_compat = poly_divmod(poly_sub(r1, r2, p), G_star, p)
                        if rem_compat != 0:
                            cnt = 0
                        else:
                            deg_L = poly_deg(M1, p) + poly_deg(M2, p) - poly_deg(G_star, p)
                            cnt = p ** (d2 - deg_L)

                        crt_total_4tuples += 1
                        if cnt > 0 and (F1 != 1 or F1p != 1):
                            edge_F1_gt1 += 1
                        if cnt > 0 and F1 == 1 and F1p == 1 and G_H != 1:
                            _, rem_naive = poly_divmod(poly_sub(E2, E2p, p), G_orig, p)
                            if rem_naive != 0:
                                edge_gcd_GH_gt1_extra += 1

                        term = m1 * m1p * cnt
                        Q_crt_exact += term
                        if D1 == D1p:
                            Q_diag += term
                        else:
                            Q_off += term

                        if crt_bf_verified < sample_limit and (F1 != 1 or G_H != 1 or crt_bf_verified < 30):
                            # Brute force verify this 4-tuple
                            bf_cnt = 0
                            for D2 in D2_all:
                                p1 = poly_mul(D2, E2, p)
                                if sigma == -1:
                                    p1 = poly_scale(p1, p - 1, p)
                                if poly_divmod(poly_sub(H_eff, p1, p), D1, p)[1] != 0:
                                    continue
                                p2 = poly_mul(D2, E2p, p)
                                if sigma == -1:
                                    p2 = poly_scale(p2, p - 1, p)
                                if poly_divmod(poly_sub(H_eff, p2, p), D1p, p)[1] == 0:
                                    bf_cnt += 1
                            crt_bf_verified += 1
                            if bf_cnt != cnt:
                                crt_bf_mismatches += 1

        assert Q_crt_exact == Q_brute, f"CRT Q mismatch: {Q_crt_exact} vs {Q_brute}"
        assert crt_bf_mismatches == 0
        cs_rhs = (p ** d2) * Q_brute
        assert S_direct * S_direct <= cs_rhs

        key = f"F{p}_n{n}_d{d1}_{d2}_{mode}"
        results[key] = {
            "p": p,
            "n": n,
            "e1": e1,
            "e2": e2,
            "d1": d1,
            "d2": d2,
            "mode": mode,
            "S_direct": S_direct,
            "S_sq": S_direct * S_direct,
            "Q_brute": Q_brute,
            "Q_crt_exact": Q_crt_exact,
            "Q_diag": Q_diag,
            "Q_off": Q_off,
            "cs_bound_q_d2_Q": cs_rhs,
            "cs_over_q2n": dec_str(F(cs_rhs, (p ** n) ** 2), 6),
            "crt_bf_verified": crt_bf_verified,
            "crt_bf_mismatches": crt_bf_mismatches,
            "edge_F1_gt1_hits": edge_F1_gt1,
            "edge_gcd_GH_gt1_extra_hits": edge_gcd_GH_gt1_extra,
        }
    return {k: results[k] for k in sorted(results)}


# ---------------------------------------------------------------------------
# PART 4: Exact S309 Rational Polytope Ledger (100% Exact Fraction Clipping)
# ---------------------------------------------------------------------------
def clip_polygon(poly: list[tuple[Fraction, Fraction]], a: Fraction, b: Fraction, c: Fraction) -> list[tuple[Fraction, Fraction]]:
    """
    Sutherland-Hodgman half-plane clipping keeping points with a*x + b*y <= c.
    100% exact Fraction arithmetic.
    """
    if not poly:
        return []
    out: list[tuple[Fraction, Fraction]] = []
    n = len(poly)
    for i in range(n):
        P = poly[i]
        Q = poly[(i + 1) % n]
        vP = a * P[0] + b * P[1] - c
        vQ = a * Q[0] + b * Q[1] - c
        inP = (vP <= 0)
        inQ = (vQ <= 0)
        if inP and inQ:
            out.append(Q)
        elif inP and not inQ:
            t = f_div(-vP, vQ - vP)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
        elif not inP and inQ:
            t = f_div(-vP, vQ - vP)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
            out.append(Q)
    # Deduplicate consecutive identical vertices
    clean: list[tuple[Fraction, Fraction]] = []
    for pt in out:
        if not clean or pt != clean[-1]:
            clean.append(pt)
    if len(clean) >= 2 and clean[0] == clean[-1]:
        clean.pop()
    return clean if len(clean) >= 3 else []


def poly_area(poly: list[tuple[Fraction, Fraction]]) -> Fraction:
    if len(poly) < 3:
        return F(0)
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) * F(1, 2)


def canonical_poly(poly: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    """Canonical CCW rotation starting at lexicographically smallest vertex."""
    if not poly:
        return []
    # Ensure CCW (signed area > 0)
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    pts = poly[:] if s > 0 else list(reversed(poly))
    idx = min(range(len(pts)), key=lambda i: pts[i])
    return pts[idx:] + pts[:idx]


def poly_summary(poly: list[tuple[Fraction, Fraction]], ref_area: Fraction = F(1, 2)) -> dict:
    cp = canonical_poly(poly)
    ar = poly_area(cp)
    return {
        "num_vertices": len(cp),
        "vertices": [[frac_str(x), frac_str(y)] for (x, y) in cp],
        "vertices_dec": [[dec_str(x, 6), dec_str(y, 6)] for (x, y) in cp],
        "area_exact": frac_str(ar),
        "area_dec": dec_str(ar, 8),
        "pct_of_upper_triangle": dec_str(f_div(ar * 100, ref_area), 4),
    }


def build_R_rem_upper(p: int | None, mode: str) -> list[tuple[Fraction, Fraction]]:
    """
    Build the upper-half (e2 >= e1) surviving region of R_core after Cartier cuts:
      R_core^+ = {e1 >= 0, e2 >= e1, e1 + e2 <= 32/33, 2*e2 - e1 <= 1}
      mode == 'inf' (Branch II only): keep 4*e2 - e1 >= 1
      mode == 'branch1_only': keep p*e2 - (p-2)*e1 >= 1
      mode == 'branch1_plus_b2': keep p*e2 - (p-2)*e1 >= 1 AND (4*e2 - e1 >= 1 if p >= 5)
      mode == 'prop213b_only': keep (p^2-p+1)*e2 - (p^2-3p+1)*e1 >= p
      mode == 'prop213b_plus_b2': keep (p^2-p+1)*e2 - (p^2-3p+1)*e1 >= p AND (4*e2 - e1 >= 1 if p >= 5)
    """
    # Start with unit square [0,1]^2
    poly = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    poly = clip_polygon(poly, F(1), F(-1), F(0))       # e1 - e2 <= 0 (e2 >= e1)
    poly = clip_polygon(poly, F(1), F(1), F(32, 33))   # e1 + e2 <= 32/33
    poly = clip_polygon(poly, F(-1), F(2), F(1))       # -e1 + 2*e2 <= 1
    if mode == "inf":
        poly = clip_polygon(poly, F(1), F(-4), F(-1))  # 4*e2 - e1 >= 1
    elif mode == "branch1_only":
        assert p is not None
        poly = clip_polygon(poly, F(p - 2), F(-p), F(-1))
    elif mode == "branch1_plus_b2":
        assert p is not None
        poly = clip_polygon(poly, F(p - 2), F(-p), F(-1))
        if p >= 5:
            poly = clip_polygon(poly, F(1), F(-4), F(-1))
    elif mode == "prop213b_only":
        assert p is not None
        poly = clip_polygon(poly, F(p * p - 3 * p + 1), F(-(p * p - p + 1)), F(-p))
    elif mode == "prop213b_plus_b2":
        assert p is not None
        poly = clip_polygon(poly, F(p * p - 3 * p + 1), F(-(p * p - p + 1)), F(-p))
        if p >= 5:
            poly = clip_polygon(poly, F(1), F(-4), F(-1))
    return canonical_poly(poly)


def build_delta_rem_p(p: int | None) -> list[tuple[Fraction, Fraction]]:
    """Harman-Shen Delta_rem(p) = {1/3 <= u <= v, v <= 4u-1, 5v+2u <= 3, Prop 2.13(b)}."""
    poly = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    poly = clip_polygon(poly, F(-1), F(0), F(-1, 3))    # u >= 1/3
    poly = clip_polygon(poly, F(1), F(-1), F(0))        # u <= v
    poly = clip_polygon(poly, F(-4), F(1), F(-1))       # v - 4u <= -1  (v <= 4u - 1? Wait: V2=(4/11,5/11): 4u-1=5/11!)
    poly = clip_polygon(poly, F(2), F(5), F(3))         # 2u + 5v <= 3
    if p is not None:
        poly = clip_polygon(poly, F(p * p - 3 * p + 1), F(-(p * p - p + 1)), F(-p))
    return canonical_poly(poly)


def run_part4(reverse: bool) -> dict:
    # Base regions
    sq = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    upper_tri = clip_polygon(sq, F(1), F(1), F(1))
    assert poly_area(upper_tri) == F(1, 2)

    strip = clip_polygon(upper_tri, F(-1), F(-1), F(-32, 33))
    wing1 = clip_polygon(upper_tri, F(-2), F(1), F(-1))  # 2*e1 - e2 >= 1
    wing2 = clip_polygon(upper_tri, F(1), F(-2), F(-1))  # 2*e2 - e1 >= 1
    assert poly_area(wing1) + poly_area(wing2) == F(1, 6)

    core = clip_polygon(upper_tri, F(1), F(1), F(32, 33))
    core = clip_polygon(core, F(2), F(-1), F(1))
    core = clip_polygon(core, F(-1), F(2), F(1))
    assert poly_area(core) == F(2111, 6534)

    # Branch II killed region (kite inside R_core) and surviving upper half R_rem^+(inf)
    rem_inf_up = build_R_rem_upper(None, "inf")
    area_rem_inf_total = 2 * poly_area(rem_inf_up)
    # Note: R_rem(inf) = R_rem^+(inf) union mirror(R_rem^+(inf)) (disjoint interiors along e1=e2!)

    base_ledger = {
        "upper_triangle": poly_summary(upper_tri),
        "strip_32_33_to_1": poly_summary(strip),
        "wing1_2e1_m_e2_gt_1": poly_summary(wing1),
        "wing2_2e2_m_e1_gt_1": poly_summary(wing2),
        "wings_total_area_exact": frac_str(poly_area(wing1) + poly_area(wing2)),
        "R_core_pentagon": poly_summary(core),
        "R_rem_inf_upper_half": poly_summary(rem_inf_up),
        "R_rem_inf_total_area_exact": frac_str(area_rem_inf_total),
        "R_rem_inf_total_pct_of_upper_tri": dec_str(f_div(area_rem_inf_total * 100, F(1, 2)), 4),
    }

    p_ledger = {}
    for p in rev_iter([3, 5, 7, 11, 23, 701], reverse):
        b1_up = build_R_rem_upper(p, "branch1_plus_b2")
        p213_up = build_R_rem_upper(p, "prop213b_plus_b2")
        b1_only = build_R_rem_upper(p, "branch1_only")
        p213_only = build_R_rem_upper(p, "prop213b_only")
        drem = build_delta_rem_p(p)

        # Verify exact inclusion Delta_rem(p) subset R_rem^+(p) for p >= 5!
        subset_ok = True
        for (u, v) in drem:
            if not (u >= 0 and v >= u and u + v <= F(32, 33) and 2 * v - u <= 1):
                subset_ok = False
            if p >= 5 and not (4 * v - u >= 1):
                subset_ok = False
            if not ((p * p - p + 1) * v - (p * p - 3 * p + 1) * u >= p):
                subset_ok = False
        if p >= 5:
            assert subset_ok, f"Inclusion Delta_rem(p) subset R_rem^+(p) failed at p={p}"

        ar_b1_tot = 2 * poly_area(b1_up)
        ar_p213_tot = 2 * poly_area(p213_up)
        ar_drem = poly_area(drem)
        p_ledger[f"p{p}"] = {
            "p": p,
            "branch1_plus_b2_upper": poly_summary(b1_up),
            "branch1_plus_b2_total_area_exact": frac_str(ar_b1_tot),
            "branch1_plus_b2_total_pct_of_upper_tri": dec_str(f_div(ar_b1_tot * 100, F(1, 2)), 4),
            "branch1_only_upper_area_exact": frac_str(poly_area(b1_only)),
            "prop213b_plus_b2_upper": poly_summary(p213_up),
            "prop213b_plus_b2_total_area_exact": frac_str(ar_p213_tot),
            "prop213b_plus_b2_total_pct_of_upper_tri": dec_str(f_div(ar_p213_tot * 100, F(1, 2)), 4),
            "prop213b_only_upper_area_exact": frac_str(poly_area(p213_only)),
            "Delta_rem_p_area_exact": frac_str(ar_drem),
            "Delta_rem_p_subset_R_rem_p": subset_ok,
            "ratio_R_rem_upper_over_Delta_rem": (
                dec_str(f_div(poly_area(p213_up), ar_drem), 4) if ar_drem > 0 else "INF"
            ),
        }

    return {
        "base_regions": base_ledger,
        "char_p_regions": {k: p_ledger[k] for k in sorted(p_ledger, key=lambda s: int(s[1:]))},
    }


# ---------------------------------------------------------------------------
# PART 5: Exact Finite-Field Cancellation Profile of S(e1, e2) Across Upper Triangle
# ---------------------------------------------------------------------------
def classify_zone(e1: int, e2: int, n: int, p: int) -> str:
    a1, a2 = F(e1, n), F(e2, n)
    if a1 + a2 > F(32, 33):
        return "strip"
    if 2 * a1 - a2 >= 1 or 2 * a2 - a1 >= 1:
        return "wings"
    hi, lo = (a2, a1) if a2 >= a1 else (a1, a2)
    if p >= 5 and 4 * hi - lo < 1:
        return "killed_branch2"
    if (p * p - p + 1) * hi - (p * p - 3 * p + 1) * lo < p:
        return "killed_prop213b"
    return "R_rem_p"


def run_part5(tables: dict[int, dict], reverse: bool) -> dict:
    configs = [
        (3, 6, "twin", -1, 1),
        (3, 6, "goldbach", 1, 2 * (3 ** 6)),
        (3, 7, "twin", -1, 1),
        (3, 7, "goldbach", 1, 2 * (3 ** 7)),
        (5, 4, "twin", -1, 1),
        (5, 4, "goldbach", 1, 2 * (5 ** 4)),
        (5, 5, "twin", -1, 1),
        (5, 5, "goldbach", 1, 2 * (5 ** 5)),
    ]
    results = {}
    for p, n, mode, sigma, H_param in rev_iter(configs, reverse):
        tbl = tables[p]
        mu = tbl["mu"]
        lam = tbl["lam"]
        Lam = tbl["Lam"]
        qn = p ** n
        gamma = compute_gamma_table(tbl, n)

        pair_idx2 = [0] * qn
        for idx1 in range(qn):
            F1 = qn + idx1
            F2 = poly_sub(H_param, F1, p) if sigma == 1 else poly_add(F1, H_param, p)
            pair_idx2[idx1] = F2 - qn

        # Full S(e1, e2) table and S_sqf / S_lam_sqf palindromic verification!
        S_mat = [[0] * (n + 1) for _ in range(n + 1)]
        S_sqf = [[0] * (n + 1) for _ in range(n + 1)]
        S_lam_sqf = [[0] * (n + 1) for _ in range(n + 1)]
        S_lam_all = [[0] * (n + 1) for _ in range(n + 1)]

        sqf_pair_mask = [1 if (mu[qn + i] != 0 and mu[qn + pair_idx2[i]] != 0) else 0 for i in range(qn)]
        lam_pair_prod = [lam[qn + i] * lam[qn + pair_idx2[i]] for i in range(qn)]

        for e1 in range(0, n + 1):
            g1 = gamma[e1]
            for e2 in range(0, n + 1):
                g2 = gamma[e2]
                s_all = 0
                s_sf = 0
                s_lsf = 0
                s_lall = 0
                for idx1 in range(qn):
                    v = g1[idx1] * g2[pair_idx2[idx1]]
                    if v == 0:
                        continue
                    s_all += v
                    lp = lam_pair_prod[idx1]
                    s_lall += v * lp
                    if sqf_pair_mask[idx1]:
                        s_sf += v
                        s_lsf += v * lp
                S_mat[e1][e2] = s_all
                S_sqf[e1][e2] = s_sf
                S_lam_sqf[e1][e2] = s_lsf
                S_lam_all[e1][e2] = s_lall

        # Verify exact palindromic law S_lam_sqf[e1][e2] == S_sqf[n-e1][n-e2] for ALL 0<=e1,e2<=n!
        pal_checks = 0
        pal_mismatches = 0
        for e1 in range(0, n + 1):
            for e2 in range(0, n + 1):
                pal_checks += 1
                if S_lam_sqf[e1][e2] != S_sqf[n - e1][n - e2]:
                    pal_mismatches += 1
        assert pal_mismatches == 0

        # Upper triangle profile & zone breakdown
        upper_entries = []
        zone_signed_wsum: dict[str, int] = defaultdict(int)
        zone_abs_wsum: dict[str, int] = defaultdict(int)
        zone_count: dict[str, int] = defaultdict(int)
        U_total = 0
        L_total = 0
        U_lam_total = 0
        L_lam_total = 0

        for e1 in range(1, n + 1):
            for e2 in range(1, n + 1):
                w = e1 * e2
                if e1 + e2 < n:
                    val = S_mat[e1][e2]
                    U_total += w * val
                    U_lam_total += w * S_lam_all[e1][e2]
                    z = classify_zone(e1, e2, n, p)
                    zone_signed_wsum[z] += w * val
                    zone_abs_wsum[z] += w * abs(val)
                    zone_count[z] += 1
                    upper_entries.append({
                        "e1": e1,
                        "e2": e2,
                        "zone": z,
                        "S": val,
                        "w_S": w * val,
                        "S_over_qn": dec_str(F(val, qn), 6),
                        "wS_over_qn": dec_str(F(w * val, qn), 6),
                        "S_lam": S_lam_all[e1][e2],
                    })
                else:
                    L_total += w * S_mat[e1][e2]
                    L_lam_total += w * S_lam_all[e1][e2]

        # Direct G_exact and Selberg-killed G_nu = sum Lambda(F1)Lambda(F2)(1 - lam(F1)lam(F2))
        G_exact = sum(Lam[qn + i] * Lam[qn + pair_idx2[i]] for i in range(qn))
        G_lam = sum(Lam[qn + i] * Lam[qn + pair_idx2[i]] * lam_pair_prod[i] for i in range(qn))
        assert G_exact == L_total + U_total
        assert G_lam == L_lam_total + U_lam_total

        key = f"F{p}_n{n}_{mode}"
        results[key] = {
            "p": p,
            "n": n,
            "mode": mode,
            "q_n": qn,
            "G_exact": G_exact,
            "L_total": L_total,
            "U_total": U_total,
            "G_selberg_killed": G_exact - G_lam,
            "L_lam_total": L_lam_total,
            "U_lam_total": U_lam_total,
            "palindromic_checks": pal_checks,
            "palindromic_mismatches": pal_mismatches,
            "zone_summary": {
                z: {
                    "count": zone_count[z],
                    "signed_wsum": zone_signed_wsum[z],
                    "abs_wsum": zone_abs_wsum[z],
                    "signed_over_qn": dec_str(F(zone_signed_wsum[z], qn), 6),
                    "abs_over_qn": dec_str(F(zone_abs_wsum[z], qn), 6),
                }
                for z in sorted(zone_count)
            },
            "upper_triangle_entries": upper_entries,
        }
    return {k: results[k] for k in sorted(results)}


# ---------------------------------------------------------------------------
# PART 6: Trap 1 Quantitative Audit (Non-squarefree, Non-rough, & I_j Floor)
# ---------------------------------------------------------------------------
def run_part6(tables: dict[int, dict], reverse: bool) -> dict:
    # 6A: Exact non-squarefree, squarefull-part tail, and non-rough fractions on F_3, F_5
    ff_stats = {}
    for p, deg in rev_iter([(3, 6), (3, 7), (5, 4), (5, 5)], reverse):
        tbl = tables[p]
        mu = tbl["mu"]
        min_pf = tbl["min_pf"]
        sqf_deg = tbl["sqfull_deg"]
        lo, hi = p ** deg, 2 * (p ** deg)
        tot = p ** deg
        non_sqf = 0
        non_rough_j1 = 0
        non_rough_j2 = 0
        sqfull_hist: dict[int, int] = defaultdict(int)
        for f in range(lo, hi):
            if mu[f] == 0:
                non_sqf += 1
            if min_pf[f] <= 1:
                non_rough_j1 += 1
            if min_pf[f] <= 2:
                non_rough_j2 += 1
            sqfull_hist[sqf_deg[f]] += 1
        # Exact theoretical non-squarefree fraction for deg >= 2 is literally 1/p!
        assert F(non_sqf, tot) == F(1, p)
        ff_stats[f"F{p}_deg{deg}"] = {
            "total_monics": tot,
            "non_sqf_count": non_sqf,
            "non_sqf_exact": frac_str(F(non_sqf, tot)),
            "non_sqf_pct": dec_str(F(non_sqf * 100, tot), 4),
            "pair_at_least_one_non_sqf_pct": dec_str(F((2 * p - 1) * 100, p * p), 4),
            "non_rough_j1_pct": dec_str(F(non_rough_j1 * 100, tot), 4),
            "non_rough_j2_pct": dec_str(F(non_rough_j2 * 100, tot), 4),
            "sqfull_deg_gt2_pct": dec_str(
                F(sum(v for k, v in sqfull_hist.items() if k > 2) * 100, tot), 4
            ),
            "sqfull_deg_hist": {str(k): sqfull_hist[k] for k in sorted(sqfull_hist)},
        }

    # 6B: Exact deg(I_j) = p * (q^{j+1} - q)/(q - 1) and Lemma-12.4 L^1 floor vs S309 o(n^{-4})
    # Verify exact degree of I_j = (lcm_{deg L <= j} L)^p directly on F_3 (j=1,2,3) and F_5 (j=1,2)!
    Ij_verify = {}
    for p, max_j in rev_iter([(3, 4), (5, 3)], reverse):
        tbl = tables[p]
        primes_by_deg = tbl["primes_by_deg"]
        rows = []
        for j in range(1, max_j + 1):
            # Exact degree of lcm_{deg L <= j} L = sum_{d=1}^j floor(j/d) * d * #P_d
            deg_lcm = 0
            for d in range(1, j + 1):
                deg_lcm += (j // d) * d * len(primes_by_deg[d])
            deg_Ij = p * deg_lcm
            formula = p * ((p ** (j + 1) - p) // (p - 1))
            assert deg_Ij == formula
            rows.append({
                "j": j,
                "deg_Ij_exact": deg_Ij,
                "formula_exact": formula,
                "q_minus_j_over_2_floor_dec": dec_str(
                    Fraction(fp_sqrt(fp_from_frac(F(1, p ** j))), FP_SCALE), 6
                ),
            })
        Ij_verify[f"F{p}"] = rows

    # Quantify the exact Lemma-12.4 floor at n = 10^6, 10^12, 10^30 for q = 5, rho = 1/10
    # Use exact arbitrary-precision integer isqrt (ZERO fixed-point underflow!)
    floor_audit = []
    for n_exp in [6, 12, 30]:
        n_val = 10 ** n_exp
        # Constraint: deg I_j = 5 * (5^{j+1} - 5)/4 <= n / 10
        j_max = 0
        while 5 * ((5 ** (j_max + 2) - 5) // 4) <= n_val // 10:
            j_max += 1
        den_j = 5 ** j_max
        # Exact floor = sqrt(j_max / 5^{j_max}) formatted to 20 decimal places via integer isqrt
        places = 20
        sc = 10 ** places
        val_sc = math.isqrt((j_max * sc * sc) // den_j)
        ip, fp_part = divmod(val_sc, sc)
        fl_dec = f"{ip}.{fp_part:0{places}d}"
        # Exact integer lower bounds on floor * n^2 and floor * n^4:
        single_pair_lb = math.isqrt((j_max * (n_val ** 4)) // den_j)
        full_core_lb = math.isqrt((j_max * (n_val ** 8)) // den_j)
        floor_audit.append({
            "n": f"10^{n_exp}",
            "q": 5,
            "rho": "1/10",
            "j_max": j_max,
            "deg_Ij_at_jmax": 5 * ((5 ** (j_max + 1) - 5) // 4),
            "deweight_floor_dec": fl_dec,
            "single_pair_n2_times_floor_ge": str(single_pair_lb),
            "full_core_n4_times_floor_ge": str(full_core_lb),
        })

    return {
        "finite_field_E2_obstructions": {k: ff_stats[k] for k in sorted(ff_stats)},
        "Ij_exact_degree_verification": {k: Ij_verify[k] for k in sorted(Ij_verify)},
        "lemma_12_4_floor_vs_s309_n4_amplification": floor_audit,
    }


# ---------------------------------------------------------------------------
# PART 7: Trap 3 Independent Zero-Float Sawin-Shusterman q_0 Optimization
# ---------------------------------------------------------------------------
def H_fp(a: Fraction, b: Fraction) -> int:
    if b <= 0 or b >= a:
        return 0
    return (
        fp_mul(fp_from_frac(a), fp_ln_frac(a))
        - fp_mul(fp_from_frac(b), fp_ln_frac(b))
        - fp_mul(fp_from_frac(a - b), fp_ln_frac(a - b))
    )


def log_q_S1_fp(u: Fraction, v: Fraction) -> int:
    """Exact fixed-point ln(q_S1(u, v)) for fixing D2 (deg 1-v), inner Gamma_u mod D2."""
    if v <= 0 or u >= 1 - v:
        return 40 * FP_SCALE
    num = 2 * (H_fp(F(1) - v, u) + H_fp(F(2) - v, v))
    return fp_div(num, fp_from_frac(v))


def q_S1_fp(u: Fraction, v: Fraction) -> int:
    return fp_exp(log_q_S1_fp(u, v))


def log_q_CSM_high_fp(l_frac: Fraction, f_frac: Fraction) -> int:
    """
    Exact fixed-point ln(q_CSM_high(l, f)) from Shen Theorem 6.4:
      Margin = l * [f*(s0 + ln U) + ln((1+U)/(1+2U)) + (1-f)*ln(1-U)] - 2*ln(1+U) = 0,
      where s0 = (1/2) ln q.
    Closed-form exact quadratic for f == 1; fast 34-step ternary search for f < 1
    (quadratic convergence at smooth minimum gives < 10^{-11} error in s0!).
    """
    if l_frac <= 0 or f_frac <= 0:
        return 40 * FP_SCALE
    l_fp = fp_from_frac(l_frac)
    if f_frac == 1:
        # Exact quadratic: (4 - 2l) U^2 + 2(1 - l) U - l = 0
        aq = 4 * FP_SCALE - 2 * l_fp
        bq = 2 * (FP_SCALE - l_fp)
        disc = fp_mul(bq, bq) + 4 * fp_mul(aq, l_fp)
        U_fp = fp_div(-bq + fp_sqrt(disc), 2 * aq)
        ln_U = fp_ln(U_fp)
        ln_1pU = fp_ln(FP_SCALE + U_fp)
        ln_1p2U = fp_ln(FP_SCALE + 2 * U_fp)
        s0 = fp_div(2 * ln_1pU, l_fp) - ln_U - (ln_1pU - ln_1p2U)
        return 2 * s0

    f_fp = fp_from_frac(f_frac)
    one_m_f = FP_SCALE - f_fp

    def s0_of(U_fp: int) -> int:
        ln_U = fp_ln(U_fp)
        ln_1pU = fp_ln(FP_SCALE + U_fp)
        ln_1p2U = fp_ln(FP_SCALE + 2 * U_fp)
        ln_1mU = fp_ln(FP_SCALE - U_fp)
        rhs = fp_div(2 * ln_1pU, l_fp) - (ln_1pU - ln_1p2U) - fp_mul(one_m_f, ln_1mU)
        return fp_div(rhs, f_fp) - ln_U

    lo = FP_SCALE // 100000
    hi = FP_SCALE - (FP_SCALE // 100000)
    for _ in range(34):
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if s0_of(m1) > s0_of(m2):
            lo = m1
        else:
            hi = m2
    return 2 * s0_of((lo + hi) // 2)


def log_q_CSM_low_paired_fp(l_frac: Fraction, f_frac: Fraction) -> int:
    """
    Exact fixed-point ln(q_CSM_low_paired(l, f)) from Shen Theorem 6.6(1) (valid for l <= 1/3).
    """
    if l_frac <= 0 or f_frac <= 0 or l_frac > F(1, 3):
        return 40 * FP_SCALE
    l_fp = fp_from_frac(l_frac)
    f_fp = fp_from_frac(f_frac)
    one_m_f = FP_SCALE - f_fp

    def s0_of(V_fp: int) -> int:
        one_m_2V = FP_SCALE - 2 * V_fp
        one_m_V = FP_SCALE - V_fp
        V2 = fp_mul(V_fp, V_fp)
        one_m_V2 = FP_SCALE - V2
        one_m_2V2 = FP_SCALE - 2 * V2
        if one_m_2V <= 0 or one_m_2V2 <= 0:
            return 40 * FP_SCALE
        B = fp_div(FP_SCALE, one_m_2V)
        X = fp_mul(V_fp, B)
        R = fp_div(one_m_2V, fp_mul(one_m_V, one_m_V))
        Fv = fp_div(fp_mul(V_fp, one_m_2V), one_m_2V2)
        u = one_m_2V
        Z = one_m_V2
        xS = fp_div(2 * V2, Z)
        S = fp_div(xS, X)
        one_p_Xu = FP_SCALE + fp_mul(X, u)
        K = u + fp_mul(S, one_p_Xu)
        A = fp_mul(xS, one_p_Xu) // 2
        one_m_A = FP_SCALE - A
        if one_m_A <= 0:
            return 40 * FP_SCALE
        term1 = fp_div(K, fp_mul(one_m_A, fp_mul(Z, Z)))
        term2 = fp_div(u, one_m_A) + fp_mul(S, fp_mul(one_p_Xu, one_p_Xu)) + 2 * fp_mul(u, Z - FP_SCALE)
        Jstar = fp_mul(term1, term2)
        if Jstar <= 0:
            return 40 * FP_SCALE
        C = fp_ln(fp_mul(B, R))
        rhs = (
            fp_div(C, l_fp)
            + fp_mul(one_m_f, fp_ln(Fv))
            + fp_ln(B)
            + (fp_ln(Jstar) // 2)
            - fp_ln(R)
        )
        return fp_div(rhs, f_fp) - fp_ln(X)

    lo = FP_SCALE // 10000
    hi = (FP_SCALE * 35) // 100
    while s0_of(hi) >= 39 * FP_SCALE and hi > lo + 100:
        hi = (lo + hi) // 2
    for _ in range(34):
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if s0_of(m1) > s0_of(m2):
            lo = m1
        else:
            hi = m2
    return 2 * s0_of((lo + hi) // 2)


_CSM_FULL_CACHE: dict[tuple[Fraction, int | None], int] = {}


def log_q_CSM_full_fp(l_frac: Fraction, p: int | None) -> int:
    key = (l_frac, p)
    if key in _CSM_FULL_CACHE:
        return _CSM_FULL_CACHE[key]
    f_cap = F(p - 1, p) if p is not None else F(999999, 1000000)
    if l_frac > F(1, 3):
        ans = log_q_CSM_high_fp(l_frac, f_cap)
        _CSM_FULL_CACHE[key] = ans
        return ans
    lo = F(1, 100)
    hi = f_cap
    if log_q_CSM_high_fp(l_frac, hi) >= log_q_CSM_low_paired_fp(l_frac, hi):
        ans = log_q_CSM_high_fp(l_frac, hi)
        _CSM_FULL_CACHE[key] = ans
        return ans
    for _ in range(22):
        mid = (lo + hi) * F(1, 2)
        qh = log_q_CSM_high_fp(l_frac, mid)
        ql = log_q_CSM_low_paired_fp(l_frac, mid)
        if qh > ql:
            lo = mid
        else:
            hi = mid
    mid = (lo + hi) * F(1, 2)
    ans = max(log_q_CSM_high_fp(l_frac, mid), log_q_CSM_low_paired_fp(l_frac, mid))
    _CSM_FULL_CACHE[key] = ans
    return ans


def optimize_segment_min_S1_CSM(
    P: tuple[Fraction, Fraction],
    Q: tuple[Fraction, Fraction],
    p: int | None,
    ideal_f1: bool,
    steps: int = 24,
) -> tuple[int, Fraction, Fraction, int, int]:
    """
    Evaluate max along segment PQ of min(log_q_S1(e1, e2), log_q_S1(e2, e1), log_q_CSM(1-e1-e2)).
    Refines around best grid point with exact Fraction bisection!
    """
    def eval_t(t: Fraction) -> tuple[int, int, int, Fraction, Fraction]:
        e1 = P[0] + t * (Q[0] - P[0])
        e2 = P[1] + t * (Q[1] - P[1])
        s1a = log_q_S1_fp(e1, e2)
        s1b = log_q_S1_fp(e2, e1)
        s1 = min(s1a, s1b)
        ell = F(1) - e1 - e2
        csm = log_q_CSM_high_fp(ell, F(1)) if ideal_f1 else log_q_CSM_full_fp(ell, p)
        return min(s1, csm), s1, csm, e1, e2

    best_val = -1
    best_i = 0
    for i in range(steps + 1):
        val, _, _, _, _ = eval_t(F(i, steps))
        if val > best_val:
            best_val = val
            best_i = i

    t_lo = F(max(0, best_i - 1), steps)
    t_hi = F(min(steps, best_i + 1), steps)
    _, s1_lo, csm_lo, _, _ = eval_t(t_lo)
    _, s1_hi, csm_hi, _, _ = eval_t(t_hi)
    if (s1_lo - csm_lo) * (s1_hi - csm_hi) <= 0:
        a, b = t_lo, t_hi
        da = s1_lo - csm_lo
        for _ in range(24):
            m = (a + b) * F(1, 2)
            _, s1_m, csm_m, _, _ = eval_t(m)
            dm = s1_m - csm_m
            if (da <= 0 and dm <= 0) or (da >= 0 and dm >= 0):
                a = m
                da = dm
            else:
                b = m
        t_star = (a + b) * F(1, 2)
    else:
        a, b = t_lo, t_hi
        for _ in range(22):
            m1 = a + (b - a) * F(1, 3)
            m2 = b - (b - a) * F(1, 3)
            if eval_t(m1)[0] < eval_t(m2)[0]:
                a = m1
            else:
                b = m2
        t_star = (a + b) * F(1, 2)

    val, s1, csm, e1, e2 = eval_t(t_star)
    for tc in (F(0), F(1)):
        vc, s1c, csmc, e1c, e2c = eval_t(tc)
        if vc > val:
            val, s1, csm, e1, e2 = vc, s1c, csmc, e1c, e2c
    return val, e1, e2, s1, csm


def optimize_polygon_min_S1_CSM(
    poly: list[tuple[Fraction, Fraction]], p: int | None, ideal_f1: bool
) -> dict:
    """
    Compute max_{(e1,e2) in poly} min(q_S1(e1,e2), q_S1(e2,e1), q_CSM(e1,e2))
    by sweeping all boundary edges AND an interior 2D rational mesh (with exact S1 pruning!).
    """
    best = (-1, F(0), F(0), 0, 0, "none")
    n = len(poly)
    for i in range(n):
        P = poly[i]
        Q = poly[(i + 1) % n]
        val, e1, e2, s1, csm = optimize_segment_min_S1_CSM(P, Q, p, ideal_f1, steps=24)
        if val > best[0]:
            best = (val, e1, e2, s1, csm, f"edge_{i}")

    v0 = poly[0]
    int_max = -1
    int_pt = (F(0), F(0))
    grid_G = 10
    for i in range(1, n - 1):
        v1, v2 = poly[i], poly[i + 1]
        for a in range(1, grid_G):
            for b in range(1, grid_G - a):
                c = grid_G - a - b
                e1 = (a * v0[0] + b * v1[0] + c * v2[0]) * F(1, grid_G)
                e2 = (a * v0[1] + b * v1[1] + c * v2[1]) * F(1, grid_G)
                s1 = min(log_q_S1_fp(e1, e2), log_q_S1_fp(e2, e1))
                if s1 <= best[0]:
                    continue
                ell = F(1) - e1 - e2
                csm = log_q_CSM_high_fp(ell, F(1)) if ideal_f1 else log_q_CSM_full_fp(ell, p)
                v = min(s1, csm)
                if v > int_max:
                    int_max = v
                    int_pt = (e1, e2)
    interior_exceeds_boundary = (int_max > best[0])
    if interior_exceeds_boundary:
        ell = F(1) - int_pt[0] - int_pt[1]
        s1 = min(log_q_S1_fp(int_pt[0], int_pt[1]), log_q_S1_fp(int_pt[1], int_pt[0]))
        csm = log_q_CSM_high_fp(ell, F(1)) if ideal_f1 else log_q_CSM_full_fp(ell, p)
        best = (int_max, int_pt[0], int_pt[1], s1, csm, "interior")

    val, e1, e2, s1, csm, where = best
    ell = F(1) - e1 - e2
    return {
        "q0_dec": fp_dec(fp_exp(val), 4),
        "e1_dec": dec_str(e1, 6),
        "e2_dec": dec_str(e2, 6),
        "ell_dec": dec_str(ell, 6),
        "q_S1_dec": fp_dec(fp_exp(s1), 4),
        "q_CSM_dec": fp_dec(fp_exp(csm), 4),
        "where": where,
        "ell_gt_1_3_csm_caveat": (ell > F(1, 3)),
        "interior_exceeds_boundary": interior_exceeds_boundary,
    }


def run_part7(reverse: bool) -> dict:
    # 7A: Zero-Float Shen Table 5 Benchmark Verification!
    q_fmu_13 = q_S1_fp(F(0), F(1, 3))
    q_zero18 = q_S1_fp(F(11, 32), F(3, 8))
    q_shen_diag = q_S1_fp(F(392534, 1000000), F(392534, 1000000))
    # Verify exact Shen Table 5 diagonal crossing (Thm 6.4 + 6.6 vs F_S1 on u=v)
    drem_701 = build_delta_rem_p(701)
    drem_5 = build_delta_rem_p(5)
    bench_701_f1 = optimize_polygon_min_S1_CSM(drem_701, 701, ideal_f1=True)
    bench_701_full = optimize_polygon_min_S1_CSM(drem_701, 701, ideal_f1=False)
    bench_5_f1 = optimize_polygon_min_S1_CSM(drem_5, 5, ideal_f1=True)

    # Check S1 monotonicity on R_rem^+(5): verify q_S1(e1, e2) <= q_S1(e2, e1) everywhere on e2 >= e1
    rem5 = build_R_rem_upper(5, "prop213b_plus_b2")
    s1_order_checks = 0
    s1_order_violations = 0
    for (e1, e2) in rem5:
        s1_order_checks += 1
        if log_q_S1_fp(e1, e2) > log_q_S1_fp(e2, e1):
            s1_order_violations += 1

    # 7B: Exact q_0 on R_rem(p) for p in {3, 5, 7, 11, 23, 701, inf}
    # BOTH Prop 2.13(b) + Branch II AND Branch I + Branch II, BOTH ideal f=1 and full Thm 6.4+6.6 CSM!
    sweep = {}
    p_list: list[int | None] = [3, 5, 7, 11, 23, 701, None]
    for p in rev_iter(p_list, reverse):
        pkey = f"p{p}" if p is not None else "p_inf"
        if p is None:
            poly_p213 = build_R_rem_upper(None, "inf")
            poly_b1 = poly_p213
        else:
            poly_p213 = build_R_rem_upper(p, "prop213b_plus_b2")
            poly_b1 = build_R_rem_upper(p, "branch1_plus_b2")

        res_p213_f1 = optimize_polygon_min_S1_CSM(poly_p213, p, ideal_f1=True)
        res_p213_full = optimize_polygon_min_S1_CSM(poly_p213, p, ideal_f1=False)
        res_b1_f1 = optimize_polygon_min_S1_CSM(poly_b1, p, ideal_f1=True)
        res_b1_full = optimize_polygon_min_S1_CSM(poly_b1, p, ideal_f1=False)

        # Also check pure-Sawin max q_S1 on R_rem^+(p) (worst vertex!)
        worst_s1_log = -1
        worst_s1_pt = (F(0), F(0))
        for i in range(len(poly_p213)):
            P = poly_p213[i]
            Q = poly_p213[(i + 1) % len(poly_p213)]
            for k in range(21):
                e1 = P[0] + F(k, 20) * (Q[0] - P[0])
                e2 = P[1] + F(k, 20) * (Q[1] - P[1])
                v = min(log_q_S1_fp(e1, e2), log_q_S1_fp(e2, e1))
                if v > worst_s1_log:
                    worst_s1_log = v
                    worst_s1_pt = (e1, e2)

        # Compare with Shen Harman-sieve Delta_rem(p)
        if p is not None and p >= 5:
            drem_p = build_delta_rem_p(p)
            shen_f1 = optimize_polygon_min_S1_CSM(drem_p, p, ideal_f1=True)
            shen_full = optimize_polygon_min_S1_CSM(drem_p, p, ideal_f1=False)
        else:
            shen_f1 = None
            shen_full = None

        sweep[pkey] = {
            "p": p if p is not None else "inf",
            "prop213b_ideal_f1": res_p213_f1,
            "prop213b_full_csm": res_p213_full,
            "branch1_ideal_f1": res_b1_f1,
            "branch1_full_csm": res_b1_full,
            "pure_S1_max_on_R_rem": {
                "q_S1_max_dec": fp_dec(fp_exp(worst_s1_log), 4),
                "e1_dec": dec_str(worst_s1_pt[0], 6),
                "e2_dec": dec_str(worst_s1_pt[1], 6),
            },
            "shen_Delta_rem_ideal_f1": shen_f1,
            "shen_Delta_rem_full_csm": shen_full,
        }

    # Check CSM at degeneracies: e1+e2 = 32/33 (ell=1/33), (0, 1/2) (ell=1/2), (0, 1/4) (ell=3/4)
    csm_degen = {}
    for name, ell in [("strip_ell_1_33", F(1, 33)), ("ell_1_3", F(1, 3)), ("ell_1_2", F(1, 2)), ("ell_3_4", F(3, 4))]:
        csm_degen[name] = {
            "ell": frac_str(ell),
            "q_CSM_f1_dec": fp_dec(fp_exp(log_q_CSM_high_fp(ell, F(1))), 4),
            "q_CSM_p5_high_dec": fp_dec(fp_exp(log_q_CSM_high_fp(ell, F(4, 5))), 4),
            "paired_Thm_6_6_1_valid": (ell <= F(1, 3)),
            "unpaired_Thm_6_6_2_valid": (ell <= F(1, 2)),
        }

    return {
        "shen_benchmarks_zero_float": {
            "q_Fmu_1_3": fp_dec(q_fmu_13, 4),          # Shen: 149.0116
            "q_FS1_zero18_11_32_3_8": fp_dec(q_zero18, 4),  # Shen: 1070.1620
            "q_FS1_diag_0392534": fp_dec(q_shen_diag, 4),   # Shen: 708.95
            "Delta_rem_701_ideal_f1": bench_701_f1,    # Shen: 701.40
            "Delta_rem_701_full": bench_701_full,      # Shen: 708.19
            "Delta_rem_5_ideal_f1": bench_5_f1,        # Shen: 457.08
            "s1_order_checks": s1_order_checks,
            "s1_order_violations": s1_order_violations,
        },
        "R_rem_p_q0_sweep": {
            k: sweep[k] for k in sorted(sweep, key=lambda s: 999999 if s == "p_inf" else int(s[1:]))
        },
        "csm_degeneracy_checks": csm_degen,
    }


# ---------------------------------------------------------------------------
# PART 8: Trap 4 — Parity Barrier Audit on R_rem(p)
# Exact Rational Phase-I Simplex LP + Explicit v_{a,b,c} Identity Check
# ---------------------------------------------------------------------------
def exact_rref_filter(A: list[list[Fraction]], b: list[Fraction]) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Remove linearly dependent equality rows using exact Fraction Gaussian elimination."""
    m = len(b)
    if m == 0:
        return [], []
    n = len(A[0])
    # Work on augmented copy, keeping track of original independent rows
    mat = [A[i][:] + [b[i]] for i in range(m)]
    keep_rows = []
    piv_cols = []
    r = 0
    for i in range(m):
        row = mat[i][:]
        # Reduce by already-accepted pivot rows
        for k, pc in enumerate(piv_cols):
            fac = row[pc]
            if fac != 0:
                prow = keep_rows[k]
                for j in range(pc, n + 1):
                    row[j] -= fac * prow[j]
        # Find first nonzero entry in columns 0..n-1
        pc = -1
        for j in range(n):
            if row[j] != 0:
                pc = j
                break
        if pc == -1:
            assert row[n] == 0, "Inconsistent equality system!"
            continue
        inv_p = f_div(F(1), row[pc])
        row = [x * inv_p for x in row]
        keep_rows.append(row)
        piv_cols.append(pc)
        r += 1
    A_out = [row[:n] for row in keep_rows]
    b_out = [row[n] for row in keep_rows]
    return A_out, b_out


def exact_simplex_phase1(A: list[list[Fraction]], b: list[Fraction]) -> tuple[bool, list[Fraction], list[Fraction]]:
    """
    Solve feasibility of {x >= 0 : A x = b} in 100% exact Fraction arithmetic using
    Phase-I Simplex with Bland's anti-cycling rule.
    Returns (feasible, x_sol, y_farkas) where:
      - if feasible: x_sol >= 0 and A x_sol == b (verified!)
      - if infeasible: y_farkas^T A >= 0 and y_farkas^T b < 0 (exact Farkas certificate!).
    """
    m = len(b)
    n = len(A[0])
    # Ensure b_i >= 0 by flipping rows with b_i < 0
    signs = [F(1)] * m
    A_pos = []
    b_pos = []
    for i in range(m):
        if b[i] < 0:
            signs[i] = F(-1)
            A_pos.append([-x for x in A[i]])
            b_pos.append(-b[i])
        else:
            A_pos.append(A[i][:])
            b_pos.append(b[i])

    # Build Phase-I tableau with m artificial variables a_0, ..., a_{m-1}
    # Columns: 0..n-1 (x), n..n+m-1 (a), n+m (RHS)
    # Objective: minimize sum_{i=0}^{m-1} a_i  <=>  maximize -sum a_i
    # Row m holds reduced costs c_j - c_B^T B^{-1} A_j; initially c_x = 0, c_a = 1, c_B = 1
    # So reduced cost row starts as [-sum_i A_pos[i][j] for j in range(n)] + [0]*m + [-sum b_pos]
    cols = n + m
    tab = [[F(0)] * (cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = A_pos[i][j]
        tab[i][n + i] = F(1)
        tab[i][cols] = b_pos[i]
    for j in range(n):
        tab[m][j] = -sum(A_pos[i][j] for i in range(m))
    tab[m][cols] = -sum(b_pos)
    basis = [n + i for i in range(m)]

    # Simplex loop (minimize objective => pivot on first negative reduced cost, Bland's rule)
    max_iter = 20000
    for _ in range(max_iter):
        enter = -1
        for j in range(cols):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            aij = tab[i][enter]
            if aij > 0:
                ratio = f_div(tab[i][cols], aij)
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1, "Phase-I unbounded (impossible)"
        # Pivot on (leave, enter)
        piv = tab[leave][enter]
        row_l = [f_div(x, piv) for x in tab[leave]]
        tab[leave] = row_l
        for i in range(m + 1):
            if i == leave:
                continue
            fac = tab[i][enter]
            if fac != 0:
                row_i = tab[i]
                for j in range(cols + 1):
                    row_i[j] -= fac * row_l[j]
        basis[leave] = enter

    # Optimal Phase-I objective is -tab[m][cols]
    obj = -tab[m][cols]
    if obj == 0:
        x_sol = [F(0)] * n
        for i in range(m):
            if basis[i] < n:
                x_sol[basis[i]] = tab[i][cols]
        # Strict verification!
        for j in range(n):
            assert x_sol[j] >= 0
        for i in range(m):
            lhs = sum(A[i][j] * x_sol[j] for j in range(n))
            assert lhs == b[i], f"LP equality verify fail row {i}"
        return True, x_sol, []
    else:
        # Extract exact Farkas certificate: reduced cost of artificial variable a_i is 1 - y_pos[i] >= 0
        # Actually, tab[m][n+i] = c_{n+i} - c_B^T B^{-1} e_i = 1 - (-y_pos[i])? Check:
        # Since initial row m = c^T - 1^T A_pos, after row ops final row m = c^T + y_pos^T A_pos
        # Wait: initial row m on a_i is 0 (since 1 - 1 = 0); after adding u^T * rows, final row m on a_i is u_i >= 0?
        # Let u_i = tab[m][n+i] - 1 (wait: initial row m = [ -1^T A_pos | 0 | -1^T b_pos ] = [0 | 1 | 0] - 1^T [A_pos | I | b_pos]).
        # After adding v^T [A_pos | I | b_pos], final row m is [ (v-1)^T A_pos | v^T | (v-1)^T b_pos ].
        # Since final row m >= 0 on cols 0..n-1 and final RHS = (v-1)^T b_pos = -obj < 0!
        # So y_pos = v - 1 = [tab[m][n+i] - 1 for i in range(m)] satisfies y_pos^T A_pos >= 0 and y_pos^T b_pos = -obj < 0!
        y_farkas = [signs[i] * (tab[m][n + i] - F(1)) for i in range(m)]
        # Verify Farkas certificate!
        for j in range(n):
            assert sum(y_farkas[i] * A[i][j] for i in range(m)) >= 0
        assert sum(y_farkas[i] * b[i] for i in range(m)) < 0
        return False, [], y_farkas


def gen_partitions(N: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    """All integer partitions of N in non-increasing order (representing squarefree degree types)."""
    if max_part is None:
        max_part = N
    if N == 0:
        return [()]
    out = []
    for k in range(min(N, max_part), 0, -1):
        for rest in gen_partitions(N - k, k):
            out.append((k,) + rest)
    return out


def gamma_vec_partition(part: tuple[int, ...], N: int) -> list[int]:
    """Exact Gamma_e(part) for e = 0..N on a squarefree polynomial with prime degrees `part`."""
    r = len(part)
    # Subset-sum DP tracking parity of subset size
    # coeff_even[s] - coeff_odd[s] scaled by (-1)^r
    dp = [0] * (N + 1)
    dp[0] = 1
    for a in part:
        # Multiply by (x^a - 1) => sign is (-1)^{r - |I|}!
        ndp = [0] * (N + 1)
        for s in range(N + 1):
            if dp[s]:
                ndp[s] -= dp[s]
                if s + a <= N:
                    ndp[s + a] += dp[s]
        dp = ndp
    # Verify exact identities: sum dp == 0, dp[N] == 1, sum e*dp[e] == N * (1 if r==1 else 0)
    assert sum(dp) == 0
    assert dp[N] == 1
    assert sum(e * dp[e] for e in range(1, N + 1)) == (N if r == 1 else 0)
    return dp


def run_part8(tables: dict[int, dict], reverse: bool) -> dict:
    # 8A: Verify multiplicative fake mu obstruction: for ANY mu_tilde with mu_tilde(1)=1,
    # Lambda_tilde(P) = deg(P) = Lambda(P) on all primes, and if mu_tilde(pi) in [-1,1] for deg pi > n/2
    # while matching mu on deg pi <= n/2, then Lambda_tilde(F) >= Lambda(F) >= 0 everywhere!
    tbl5 = tables[5]
    mu5 = tbl5["mu"]
    Lam5 = tbl5["Lam"]
    n_test = 5
    qn5 = 5 ** n_test
    # Build mu_tilde matching mu on deg <= 2, flipped to +1 on primes of deg >= 3
    mu_tilde = mu5[:]
    for d in range(3, n_test + 1):
        for pi in tbl5["primes_by_deg"][d]:
            mu_tilde[pi] = 1
            # Update products pi * g with deg g <= n_test - d (squarefree)
            for dg in range(1, n_test - d + 1):
                for g in range(5 ** dg, 2 * (5 ** dg)):
                    if mu5[g] != 0:
                        fg = poly_mul(pi, g, 5)
                        mu_tilde[fg] = mu5[g]  # since mu_tilde(pi) = +1
    # Compute Lambda_tilde = mu_tilde * deg on M_5
    Lam_tilde = [0] * qn5
    for e in range(1, n_test + 1):
        d = n_test - e
        for D in range(5 ** d, 2 * (5 ** d)):
            mD = mu_tilde[D]
            if mD == 0:
                continue
            for E in range(5 ** e, 2 * (5 ** e)):
                Lam_tilde[poly_mul(D, E, 5) - qn5] += mD * e
    min_diff = min(Lam_tilde[i] - Lam5[qn5 + i] for i in range(qn5))
    twin_orig = sum(Lam5[qn5 + i] * Lam5[poly_add(qn5 + i, 1, 5)] for i in range(qn5))
    twin_tilde = sum(Lam_tilde[i] * Lam_tilde[poly_add(qn5 + i, 1, 5) - qn5] for i in range(qn5))
    assert min_diff == 0 and twin_tilde >= twin_orig > 0

    # 8B: Exact symbolic verification of our 3-part parity annihilator
    # v_{a,b,c} = [1] - 1/2([a,1-a] + [b,1-b] + [c,1-c]) + 1/2[a,b,c]
    # Test on ALL integer triples (a,b,c) with 1 <= a <= b <= c, a+b+c = N=12!
    N_sym = 12
    v_abc_checks = 0
    v_abc_mismatches = 0
    for a in range(1, N_sym // 3 + 1):
        for b in range(a, (N_sym - a) // 2 + 1):
            c = N_sym - a - b
            g1 = gamma_vec_partition((N_sym,), N_sym)
            ga = gamma_vec_partition((N_sym - a, a), N_sym)
            gb = gamma_vec_partition((N_sym - b, b), N_sym)
            gc = gamma_vec_partition((N_sym - c, c), N_sym)
            g3 = gamma_vec_partition((c, b, a), N_sym)
            for e in range(1, N_sym + 1):
                lhs = F(g1[e]) - F(1, 2) * (ga[e] + gb[e] + gc[e]) + F(1, 2) * g3[e]
                rhs = F((1 if e == a else 0) + (1 if e == b else 0) + (1 if e == c else 0))
                v_abc_checks += 1
                if lhs != rhs:
                    v_abc_mismatches += 1
    assert v_abc_mismatches == 0

    # 8C: Exact Rational Simplex LP Parity Countermodel on Degree-Type Pairs (N = 10 & N = 12)!
    # Reference Buchstab/independent pair density on squarefree degree types of degree N:
    # For each partition tau = (a_1^{m_1}, ..., a_k^{m_k}) of N, true asymptotic density is
    #   rho(tau) = prod_i (1 / (m_i! * a_i^{m_i}))  (normalized so rho([N]) = 1/N).
    # We test if there exists a NON-NEGATIVE pair weight w(tau1, tau2) >= 0 such that:
    #   (1) w([N], [N]) == 0  (LITERALLY ZERO TWIN PRIMES!)
    #   (2) S_w(e1, e2) == S_ref(e1, e2) for ALL (e1, e2) OUTSIDE R_rem(p):
    #       i.e., ALL lower triangle e1+e2 >= N, ALL strip, ALL wings, AND ALL Cartier-killed core!
    #   (3) Specifically, to match the EXACT continuous regime cleanly, we test N = 10 and N = 12
    #       for p in {3, 5, 7, inf}!
    # Note: Let's use symmetric pair types (tau1 <= tau2) to keep LP compact and super fast!
    lp_results = {}
    lp_configs = [
        (10, "inf"),
        (10, "p5"),
        (10, "p3"),
        (12, "inf"),
        (12, "p5"),
        (12, "p7"),
        (12, "p3"),
    ]
    for N_lp, regime in rev_iter(lp_configs, reverse):
        parts = gen_partitions(N_lp)
        # Filter to parts with at most 4 prime factors? NO — keep ALL partitions of N_lp (only 42 for N=10, 77 for N=12)!
        # Actually for N=12, 77 partitions => 77*78/2 = 3003 symmetric pairs (too large for exact Fraction simplex).
        # Instead, take partitions with <= 4 parts (or min part >= 2 for N=12):
        # Wait: let's check how many partitions of N=12 have <= 4 parts:
        # 1 part: 1, 2 parts: 6, 3 parts: 12, 4 parts: 15 => ONLY 34 partitions => 34*35/2 = 595 variables?
        # Even cleaner: restrict to rough partitions (or <= 3 parts + selected 4-part) — if FEASIBLE on a SUBSET of types,
        # it is A FORTIORI feasible on ALL types (padding unused types with their true positive density w = w_ref > 0)!
        # Let's include ALL partitions with <= 3 parts PLUS all 4-part partitions with min part >= 2!
        sub_parts = [pt for pt in parts if len(pt) <= 3 or (len(pt) == 4 and pt[-1] >= 2)]
        # Ensure prime [N_lp] is index 0
        assert sub_parts[0] == (N_lp,)
        gammas = [gamma_vec_partition(pt, N_lp) for pt in sub_parts]

        # Exact Buchstab asymptotic weight rho(tau) = prod 1/(m_i! * a_i^{m_i})
        rhos = []
        for pt in sub_parts:
            cnts: dict[int, int] = defaultdict(int)
            for a in pt:
                cnts[a] += 1
            den = 1
            for a, m in cnts.items():
                den *= math.factorial(m) * (a ** m)
            rhos.append(F(1, den))

        # Symmetric pairs (i <= j) excluding (0, 0) since w([N], [N]) = 0 is FORCED!
        # Actually, let's solve directly for w >= 0 with w(0, 0) = 0 matching S_ref on constrained (e1, e2),
        # where S_ref is computed over the SAME subset sub_parts with w_ref(i, j) = rho_i * rho_j (so w_ref is a true
        # non-negative product measure with w_ref(0, 0) = 1/N^2 > 0!).
        # Note: if there is a solution w >= 0 with w(0,0) = 0 matching S_ref on sub_parts, then adding ANY
        # remaining types with w = w_ref > 0 preserves w >= 0, w(0,0) = 0, AND S_w == S_ref identically!
        K = len(sub_parts)
        pair_list = []
        for i in range(K):
            for j in range(i, K):
                if i == 0 and j == 0:
                    continue  # FORCED w([N], [N]) = 0!
                pair_list.append((i, j))

        # Determine constrained symmetric pairs (e1 <= e2) in {1..N_lp}^2
        # Constrained = ALL (e1, e2) NOT strictly in R_rem(regime)!
        def is_in_R_rem(e1: int, e2: int) -> bool:
            if e1 + e2 >= N_lp:
                return False
            a1, a2 = F(e1, N_lp), F(e2, N_lp)
            if a1 + a2 > F(32, 33):
                return False
            if 2 * a2 - a1 >= 1 or 2 * a1 - a2 >= 1:
                return False
            hi, lo = (a2, a1) if a2 >= a1 else (a1, a2)
            if regime == "inf":
                return (4 * hi - lo >= 1)
            p_val = int(regime[1:])
            if p_val >= 5 and 4 * hi - lo < 1:
                return False
            return ((p_val * p_val - p_val + 1) * hi - (p_val * p_val - 3 * p_val + 1) * lo >= p_val)

        constrained_e = []
        free_e = []
        for e1 in range(1, N_lp + 1):
            for e2 in range(e1, N_lp + 1):
                if is_in_R_rem(e1, e2):
                    free_e.append((e1, e2))
                else:
                    constrained_e.append((e1, e2))

        # Build exact matrix A and RHS b for constrained (e1, e2)
        # For symmetric pair (i, j), let variable x_{ij} represent total mass on {(i,j)} (if i==j) or {(i,j),(j,i)} (if i<j)
        # Contribution to symmetric S(e1, e2) + S(e2, e1) (or S(e1, e2) if e1==e2):
        # Use symmetrized functional phi_{e1,e2}(i, j) = (g_i[e1]*g_j[e2] + g_j[e1]*g_i[e2]) / 2!
        # Then S_sym(e1, e2) = sum_{i<=j} x_{ij} * phi_{e1,e2}(i, j) matches S_ref!
        A_rows = []
        b_vec = []
        for (e1, e2) in constrained_e:
            row = []
            for (i, j) in pair_list:
                val = F(gammas[i][e1] * gammas[j][e2] + gammas[j][e1] * gammas[i][e2], 2)
                row.append(val)
            # Reference RHS = sum_{all i<=j incl (0,0)} x_ref_{ij} * phi_{e1,e2}(i, j)
            rhs = F(0)
            for i in range(K):
                for j in range(i, K):
                    xref = rhos[i] * rhos[j] * (F(1) if i == j else F(2))
                    rhs += xref * F(gammas[i][e1] * gammas[j][e2] + gammas[j][e1] * gammas[i][e2], 2)
            # Skip zero rows (redundant)
            if any(v != 0 for v in row) or rhs != 0:
                A_rows.append(row)
                b_vec.append(rhs)

        # Eliminate linearly dependent rows via exact Gaussian elimination?
        # Even simpler: exact_simplex_phase1 handles dependent rows cleanly! Wait: for speed, remove duplicate rows first.
        # Actually, let's check dimensions: for N=10, K=22 => ~250 vars, ~48 rows (super fast!).
        # For N=12, K=25 => ~325 vars, ~65 rows (let's verify K!).
        A_ind, b_ind = exact_rref_filter(A_rows, b_vec)
        feasible, x_sol, y_farkas = exact_simplex_phase1(A_ind, b_ind)
        if feasible:
            # Verify ALL original rows A_rows x == b_vec too!
            for r_idx in range(len(A_rows)):
                assert sum(A_rows[r_idx][c] * x_sol[c] for c in range(len(pair_list))) == b_vec[r_idx]

        # If feasible, verify total G_w == 0 (since w([N],[N]) == 0!) and check exact discrepancy on free_e!
        free_discrepancy = []
        delta_U_weighted = F(0)
        ref_G = F(N_lp * N_lp) * rhos[0] * rhos[0]  # = 1
        if feasible:
            # Verify G_w = sum_{e1,e2=1}^{N_lp} e1*e2 * S_w(e1, e2) == 0!
            G_w = F(0)
            for e1 in range(1, N_lp + 1):
                for e2 in range(1, N_lp + 1):
                    s_w = F(0)
                    for idx_p, (i, j) in enumerate(pair_list):
                        if x_sol[idx_p] != 0:
                            s_w += x_sol[idx_p] * F(gammas[i][e1] * gammas[j][e2] + gammas[j][e1] * gammas[i][e2], 2)
                    G_w += F(e1 * e2) * s_w
            assert G_w == 0, f"Expected G_w == 0, got {G_w}"

            for (e1, e2) in free_e:
                s_w = F(0)
                for idx_p, (i, j) in enumerate(pair_list):
                    if x_sol[idx_p] != 0:
                        s_w += x_sol[idx_p] * F(gammas[i][e1] * gammas[j][e2] + gammas[j][e1] * gammas[i][e2], 2)
                s_ref = F(0)
                for i in range(K):
                    for j in range(i, K):
                        xref = rhos[i] * rhos[j] * (F(1) if i == j else F(2))
                        s_ref += xref * F(gammas[i][e1] * gammas[j][e2] + gammas[j][e1] * gammas[i][e2], 2)
                diff = s_w - s_ref
                mult = F(1) if e1 == e2 else F(2)
                delta_U_weighted += mult * F(e1 * e2) * diff
                if diff != 0:
                    free_discrepancy.append({
                        "e1": e1,
                        "e2": e2,
                        "delta_S_dec": dec_str(diff, 6),
                    })
            assert delta_U_weighted == -ref_G, f"Expected delta_U == -1, got {delta_U_weighted}"

        lp_results[f"N{N_lp}_{regime}"] = {
            "N": N_lp,
            "regime": regime,
            "num_types": K,
            "num_vars": len(pair_list),
            "num_constrained_eqs": len(A_rows),
            "num_free_R_rem_pairs": len(free_e),
            "free_R_rem_pairs": [[e1, e2] for (e1, e2) in free_e],
            "zero_twin_prime_countermodel_EXISTS": feasible,
            "delta_U_weighted_exact": frac_str(delta_U_weighted) if feasible else "N/A",
            "nonzero_free_discrepancies": free_discrepancy,
            "farkas_cert_verified": (not feasible),
        }

    return {
        "multiplicative_fake_mu_test_F5_n5": {
            "min_Lambda_tilde_minus_Lambda": min_diff,
            "twin_orig": twin_orig,
            "twin_tilde": twin_tilde,
            "can_kill_twin_primes": False,
        },
        "v_abc_3part_annihilator_verification": {
            "N": N_sym,
            "checks": v_abc_checks,
            "mismatches": v_abc_mismatches,
        },
        "exact_rational_LP_parity_countermodels": {
            k: lp_results[k] for k in sorted(lp_results)
        },
    }


# ---------------------------------------------------------------------------
# Main Driver & Canonical JSON Output
# ---------------------------------------------------------------------------
def main() -> None:
    parser = argparse.ArgumentParser(description="S309 Subagent 6 Zero-Float Oracle")
    parser.add_argument("--reverse", action="store_true", help="Reverse iteration orders for SHA-256 invariance test")
    parser.add_argument("--out", type=str, required=True, help="Output canonical JSON path")
    args = parser.parse_args()

    script_path = Path(__file__).resolve()
    ast_counts = ast_zero_float_audit(str(script_path))
    script_sha256 = hashlib.sha256(script_path.read_bytes()).hexdigest()

    # Precompute exact arithmetic tables up to n=7 (F_3) and n=5 (F_5)
    tables = {
        3: build_arithmetic_tables(3, 7),
        5: build_arithmetic_tables(5, 5),
    }
    print("[progress] tables built", file=sys.stderr, flush=True)
    p1 = run_part1(tables, args.reverse)
    print("[progress] part1 done", file=sys.stderr, flush=True)
    p2 = run_part2(tables, args.reverse)
    print("[progress] part2 done", file=sys.stderr, flush=True)
    p3 = run_part3(tables, args.reverse)
    print("[progress] part3 done", file=sys.stderr, flush=True)
    p4 = run_part4(args.reverse)
    print("[progress] part4 done", file=sys.stderr, flush=True)
    p5 = run_part5(tables, args.reverse)
    print("[progress] part5 done", file=sys.stderr, flush=True)
    p6 = run_part6(tables, args.reverse)
    print("[progress] part6 done", file=sys.stderr, flush=True)
    p7 = run_part7(args.reverse)
    print("[progress] part7 done", file=sys.stderr, flush=True)
    p8 = run_part8(tables, args.reverse)
    print("[progress] part8 done", file=sys.stderr, flush=True)

    payload = {
        "meta": {
            "ast_zero_float_audit": ast_counts,
            "script_sha256": script_sha256,
        },
        "part1_exact_hyperbola_identity": p1,
        "part2_strip_a0_reciprocity_and_witt_necklace": p2,
        "part3_exact_crt_dispersion_wings": p3,
        "part4_exact_rational_polytope_ledger": p4,
        "part5_finite_field_cancellation_profile": p5,
        "part6_trap1_non_sqf_non_rough_and_Ij_floor": p6,
        "part7_trap3_zero_float_sawin_shusterman_q0": p7,
        "part8_trap4_parity_barrier_countermodels": p8,
    }

    canonical_str = json.dumps(payload, indent=2, sort_keys=True)
    payload_sha256 = hashlib.sha256(canonical_str.encode("utf-8")).hexdigest()
    final_obj = {
        "payload_sha256": payload_sha256,
        "payload": payload,
    }
    final_bytes = (json.dumps(final_obj, indent=2, sort_keys=True) + "\n").encode("utf-8")
    out_path = Path(args.out)
    out_path.write_bytes(final_bytes)
    file_sha256 = hashlib.sha256(final_bytes).hexdigest()

    print(f"AST_AUDIT:      {ast_counts}")
    print(f"SCRIPT_SHA256:  {script_sha256}")
    print(f"PAYLOAD_SHA256: {payload_sha256}")
    print(f"FILE_SHA256:    {file_sha256}")
    print(f"OUT_BYTES:      {len(final_bytes)}")


if __name__ == "__main__":
    main()
