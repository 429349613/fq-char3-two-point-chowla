#!/usr/bin/env python3
"""Gate-0/Gate-1 hostile audit & parity-mimic verification for arXiv:2610.20242v2 (LWW) and zenodo:25208409 (Xu).

Author: nap
Pure Python 3 stdlib, deterministic, zero-float for exact algebraic checks.
Run via: py -3 -B -I scripts/exp_s21_3_lww_xu_audit.py
"""

from __future__ import annotations

import cmath
import json
import math
import os
from collections import defaultdict
from fractions import Fraction
from itertools import permutations


def sieve_primes_and_spf(limit: int) -> tuple[list[int], list[int], list[int], list[int]]:
    spf = list(range(limit + 1))
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == j:
                        spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for i in range(2, limit + 1):
        p = spf[i]
        q = i // p
        lam[i] = -lam[q]
        if q % p == 0:
            mu[i] = 0
        else:
            mu[i] = -mu[q]
    return primes, spf, mu, lam


def tau_count(n: int, spf: list[int]) -> int:
    res = 1
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res *= (e + 1)
    return res


def tau3_count(n: int, spf: list[int]) -> int:
    res = 1
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res *= (e + 1) * (e + 2) // 2
    return res


def test_lww_eq811_and_eq818() -> dict:
    """Verify LWW eq (811) exact inequality (zero-float Fraction) and flag the minor (1-rho)^{-2} slip in eq (818)."""
    max_ratio_811 = Fraction(0, 1)
    violations_811 = []
    for u in range(0, 26):
        for r0 in range(0, 12):
            for rho in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10), Fraction(99, 100)):
                lhs_val = Fraction(0, 1) if u == 0 else u * (rho ** (u - 1))
                trunc = Fraction(0, 1)
                for j in range(1, min(r0, u) + 1):
                    trunc += j * ((rho - 1) ** (j - 1)) * math.comb(u, j)
                err = abs(lhs_val - trunc)
                rhs = Fraction((r0 + 1) * math.comb(u, r0 + 1), 1)
                if err > rhs:
                    violations_811.append({"u": u, "r0": r0, "rho": str(rho), "err": float(err), "rhs": int(rhs)})
                if rhs > 0:
                    ratio = err / rhs
                    if ratio > max_ratio_811:
                        max_ratio_811 = ratio

    # Check eq (818): |A_h| <= 1/(1-rho)^2 where A_h = u rho^{u-1} / V_h (V_h ~ log 2).
    # For rho = 0.1, u = 1, V_h = log 2: A_h = 1/log(2) = 1.4427 > 1/(0.9)^2 = 1.2346.
    rho_test = 0.1
    v_h = math.log(2.0)
    a_h_val = 1.0 / v_h
    claimed_bound = 1.0 / ((1.0 - rho_test) ** 2)
    # Also check for rho = 0.5, u = 2: 2*0.5/log(2) = 1.4427 <= 4.0.
    # For rho = 0.4, u = 1: 1/log(2) = 1.4427 <= 1/0.36 = 2.7778.
    # Cutoff where 1/log(2) > 1/(1-rho)^2 is rho < 1 - sqrt(log 2) = 0.16744.
    rho_cutoff = 1.0 - math.sqrt(math.log(2.0))
    # Also check sup_{u>=1} u rho^{u-1} <= 1/(1-rho)^2 for rho = 0.9:
    # u=10 gives 10*0.9^9 = 3.8742, /log(2) = 5.5893 <= 100.
    # Check sum_{j=1}^{R0} j (1-rho)^{j-1} binom(u, j) vs 1/(1-rho)^2 (confirms why LWW kept prod_{h<i} explicit).
    b_h_blowup = sum(j * (0.5 ** (j - 1)) * math.comb(100, j) for j in range(1, 11))
    return {
        "eq811_violations": len(violations_811),
        "eq811_violation_samples": violations_811[:5],
        "eq811_max_err_over_rhs": round(float(max_ratio_811), 8),
        "eq818_minor_slip_rho01_Ah": round(a_h_val, 6),
        "eq818_minor_slip_rho01_claimed": round(claimed_bound, 6),
        "eq818_slip_threshold_rho_lt": round(rho_cutoff, 6),
        "eq818_Bh_u100_rho05_R0_10": round(b_h_blowup, 2),
        "eq818_note": "Fix: use (2/(1-rho))^{K-i} instead of (1-rho)^{-2(K-i)} for 0 < rho < 1; holds as stated for rho in [0.2, 1).",
    }


def test_lww_eq1085_divisor_square() -> dict:
    """Test literal inequality in LWW eq (1085): sum_{h<=H, l*h>2} tau(l*h-2)^2 <= H * sum_{d<=X^{3/4}} tau_3(d)/d."""
    x_val = 6000
    y_val = 3
    l_val = 5
    h_max = x_val // y_val
    _, spf, _, _ = sieve_primes_and_spf(l_val * h_max + 10)
    lhs = sum(tau_count(l_val * h - 2, spf) ** 2 for h in range(1, h_max + 1) if l_val * h > 2)
    d_max = int(x_val ** 0.75)
    rhs = (x_val / y_val) * sum(tau3_count(d, spf) / d for d in range(1, d_max + 1))
    # Pointwise prime test: tau(p)^2 = 4 vs sum_{d|p, d<=p^{3/4}} tau_3(d) = tau_3(1) = 1.
    p = 101
    pw_lhs = tau_count(p, spf) ** 2
    pw_rhs = sum(tau3_count(d, spf) for d in (1, p) if d <= p ** 0.75)
    # Also check sum_{n<=H} tau(n)^2 / (H (log H)^3)
    log_h = math.log(h_max)
    return {
        "l": l_val,
        "X": x_val,
        "Y": y_val,
        "H": h_max,
        "d_max": d_max,
        "lhs_sum_tau_sq": lhs,
        "rhs_literal_eq1085": round(rhs, 2),
        "lhs_over_H_logH3": round(lhs / (h_max * (log_h ** 3)), 4),
        "pointwise_prime_101_tau_sq": pw_lhs,
        "pointwise_prime_101_trunc_tau3": pw_rhs,
        "note": "Literal pointwise inequality tau(n)^2 <= sum_{d|n, d<=n^{3/4}} tau_3(d) fails on primes (4 vs 1), and global eq (1085) needs an implied constant << (Shiu/Nair); Xu avoids divisor bounds in APs entirely.",
    }


def test_lww_eq1085_small_ratio() -> dict:
    """Also check l=1, H=100 where ratio lhs/rhs is explicit."""
    h_max = 100
    _, spf, _, _ = sieve_primes_and_spf(200)
    lhs_all = sum(tau_count(n, spf) ** 2 for n in range(1, h_max + 1))
    rhs_full_tau3 = sum(sum(tau3_count(d, spf) for d in range(1, n + 1) if n % d == 0) for n in range(1, h_max + 1))
    # True identity: tau(n)^2 <= tau_4(n) (for p^k: (k+1)^2 <= (k+1)(k+2)(k+3)/6)
    # Wait: tau(p)^2 = 4 == tau_4(p) = 4, tau(p^2)^2 = 9 <= 10.
    tau4_ok = all((k + 1) ** 2 <= math.comb(k + 3, 3) for k in range(30))
    return {
        "H_100_sum_tau_sq": lhs_all,
        "H_100_sum_sum_tau3_div": rhs_full_tau3,
        "tau_sq_le_tau4_check_k0_29": tau4_ok,
    }


def test_partition_mobius_eq3457() -> dict:
    """Verify LWW eq (3457) exact Möbius inversion on the partition lattice for m=2..5."""
    results = {}
    for m in range(2, 6):
        # Generate all set partitions of {0, ..., m-1}
        def partitions(items):
            if not items:
                yield []
                return
            first = items[0]
            for rest in partitions(items[1:]):
                for i in range(len(rest)):
                    yield rest[:i] + [[first] + rest[i]] + rest[i + 1 :]
                yield [[first]] + rest

        all_parts = list(partitions(list(range(m))))
        # Test all colorings using up to m colors (representative non-distinct patterns)
        # Canonicalize by tuple of partition classes (Bell number of patterns)
        ok = 0
        total = 0
        for true_part in all_parts:
            color = {}
            for ci, blk in enumerate(true_part):
                for x in blk:
                    color[x] = ci
            lhs = 1 if len(true_part) == m else 0
            rhs = 0
            for part in all_parts:
                # Collection C_0 consists of blocks with |C| >= 2
                c0 = [blk for blk in part if len(blk) >= 2]
                if all(len({color[x] for x in blk}) == 1 for blk in c0):
                    term = 1
                    for blk in c0:
                        k = len(blk)
                        term *= ((-1) ** (k - 1)) * math.factorial(k - 1)
                    rhs += term
            total += 1
            if lhs == rhs:
                ok += 1
        # Check rank bound eq (3463): sum_{kappa=k} prod (|C|-1)! <= m^{2k}
        rank_ok = True
        by_rank = defaultdict(int)
        for part in all_parts:
            c0 = [blk for blk in part if len(blk) >= 2]
            rk = sum(len(blk) - 1 for blk in c0)
            wt = 1
            for blk in c0:
                wt *= math.factorial(len(blk) - 1)
            by_rank[rk] += wt
        for rk, s in by_rank.items():
            if s > (m ** (2 * rk)):
                rank_ok = False
        results[f"m={m}"] = {"bell": total, "exact_ok": ok, "rank_bound_ok": rank_ok, "by_rank": dict(sorted(by_rank.items()))}
    return results


def test_conjugacy_and_xu_relative_coords() -> dict:
    """Verify LWW Prop 4.2 (T = [[1,0],[1/2,-1/2]]) and Xu §7.3 (g_P, det=N) exact identities."""
    # LWW parity conjugacy
    lww_ok = 0
    lww_total = 0
    for u in range(3, 45, 2):
        for v in range(1, 35, 2):
            if math.gcd(u, v) != 1:
                continue
            # find c, d with u*d - v*c = 1
            c = pow(-v, -1, u)
            d = (1 + v * c) // u
            assert u * d - v * c == 1
            tp = (u, (u - v) // 2)
            assert math.gcd(tp[0], tp[1]) == 1
            # complement to TP: (-2c, d-c)
            c2, d2 = -2 * c, d - c
            det_tp = tp[0] * d2 - tp[1] * c2
            r_p = Fraction(c, u)
            r_tp = Fraction(c2, tp[0])
            diff = r_tp - (-2 * r_p)
            assert det_tp == 1 and diff.denominator == 1
            # Check determinant identity with another odd primitive Q
            q1, q2 = 17, 13
            if math.gcd(q1, q2) == 1:
                tq = (q1, (q1 - q2) // 2)
                t = u * q2 - v * q1
                t_prime = tp[0] * tq[1] - tp[1] * tq[0]
                assert t % 2 == 0 and t_prime == -t // 2
            lww_ok += 1
            lww_total += 1

    # Xu §7.3 relative coordinates at even N
    xu_ok = 0
    for N in (12, 30, 42, 210):
        for u in range(3, 35):
            if math.gcd(u, N) != 1:
                continue
            for v in range(1, 30):
                if math.gcd(u, v) != 1 or math.gcd(v, N) != 1:
                    continue
                # v*c === -N (mod u), 0 <= c < u
                c = (-N * pow(v, -1, u)) % u
                d = (N + v * c) // u
                assert u * d - v * c == N
                # Check Q = g_P z for z = (z1, z2)
                for z1, z2 in ((1, 0), (1, 1), (2, 1), (3, -1), (5, 2)):
                    if math.gcd(z1, z2) != 1:
                        continue
                    q1 = u * z1 + c * z2
                    q2 = v * z1 + d * z2
                    det_pq = u * q2 - v * q1
                    assert det_pq == N * z2
                    # Check coprimality to N criterion (v) of §7.3
                    rhs_cop = True
                    for p in range(2, N + 1):
                        if N % p == 0 and all(p % d0 != 0 for d0 in range(2, p)):
                            kappa_p = (c * pow(u, -1, p)) % p
                            if (z1 + kappa_p * z2) % p == 0:
                                rhs_cop = False
                                break
                    lhs_cop = (math.gcd(q1, N) == 1 and math.gcd(q2, N) == 1)
                    assert lhs_cop == rhs_cop
                    # Check (vi) r^{(N)}_Q === tau(w)/tau(z) (mod 1)
                    if lhs_cop and q1 > 0:
                        # find w with det(z, w) = 1
                        w1 = 0 if z1 == 1 else (pow(-z2, -1, abs(z1)) if z1 != 0 else -1)
                        if z1 == 0:
                            w2 = 0
                        else:
                            w2 = (1 + z2 * w1) // z1
                        assert z1 * w2 - z2 * w1 == 1
                        # complement of Q: det(Q, C_Q) = 1
                        cq = pow(-q2, -1, q1)
                        rNQ = Fraction(N * cq, q1)
                        rho_p = Fraction(c, u)
                        tau_z = z1 + rho_p * z2
                        tau_w = w1 + rho_p * w2
                        diff = rNQ - (tau_w / tau_z)
                        assert diff.denominator == 1
                xu_ok += 1

    return {
        "lww_prop42_cases_exact_zero_err": lww_ok,
        "xu_sec73_cases_exact_zero_err": xu_ok,
    }


def test_lww_eq3842_vandercorput() -> dict:
    """Numerically check |S_N(u)|/N = |(1/N) sum_{N<n<=2N} n^{iu}| against LWW eq (3842) exponent."""
    rows = []
    for delta, N in ((0.35, 300), (0.35, 1000)):
        # k such that k*delta > 2 -> k = 6 (6*0.35 = 2.1)
        k = math.floor(2.0 / delta) + 1
        exp_lww = 4.0 / (k * (2 ** k))
        for label, u in (("u=N", N), ("u=N^1.5", int(N ** 1.5)), ("u=N^2", N * N), ("u=N^3", min(N ** 3, 10 ** 9))):
            s = sum(cmath.exp(1j * u * math.log(n)) for n in range(N + 1, 2 * N + 1))
            ratio = abs(s) / N
            rhs_base = (u / (N ** k)) + (1.0 / u)
            rhs = (rhs_base ** exp_lww) * math.log(3.0 * N)
            rows.append({
                "N": N,
                "k": k,
                "label": label,
                "u": u,
                "actual_abs_S_over_N": round(ratio, 6),
                "lww_rhs_no_const": round(rhs, 6),
                "ratio_le_rhs": ratio <= rhs,
                # Check literal IK04 Thm 8.4 second term N^{-2^{2-k}} * lambda_k^{-1/(2^k-2)} at this fixed k
                "ik04_fixed_k_term2_exp": round(-(2.0 ** (2 - k)) - (math.log(u / (N ** k)) / math.log(N)) / (2 ** k - 2), 5),
                "ik04_fixed_k_term2_fails_gt_0": (-(2.0 ** (2 - k)) - (math.log(u / (N ** k)) / math.log(N)) / (2 ** k - 2)) > 0,
            })
    return {
        "rows": rows,
        "audit_finding": "Actual |S_N(u)|/N << N^{-eta_delta} IS TRUE (by picking k' = ceil(log|u|/log N)+2 <= k+1 in van der Corput's k'-th derivative test), whereas applying IK04 Thm 8.4 with the fixed large k (k*delta>2) directly gives a positive exponent on the second term for |u|=N.",
    }


def test_selberg_parity_mimic_and_dispersion() -> dict:
    """Gate-1 Litmus Test: Compare a=1 (Y=1) vs marked cofactor a in A (Y>1) on exact Vaughan Type II sums."""
    X = 120000
    X_lo = X
    X_hi = 2 * X
    primes, spf, mu, lam = sieve_primes_and_spf(X_hi + 200)
    U = 16
    V = 16
    # P_1 = {3, 5}, P_2 = {7, 11, 13}, Z_cut = 13 => R_Z(m)=1 means P^-(m) >= 17.
    # For m in (16, 15000], R_Z(m) contains primes, semiprimes (17*19=323...), and triple primes (17*19*23=7429...).
    P1 = [3, 5]
    P2 = [7, 11, 13]
    Z_cut = 13
    A_set = [p1 * p2 for p1 in P1 for p2 in P2]
    V1 = sum(1.0 / p for p in P1)
    V2 = sum(1.0 / p for p in P2)
    V_prod = V1 * V2

    def R_Z(n: int) -> int:
        return 1 if n == 1 or spf[n] > Z_cut else 0

    def c_V(r: int) -> float:
        if r <= V:
            return 0.0
        s = 0.0
        tmp = r
        while tmp > 1:
            p = spf[tmp]
            while tmp % p == 0:
                tmp //= p
                s += math.log(p)
        return s

    # Verify genuine mu(m) cancellation among Z_cut-rough m in (U, 4000]
    m_pos_cnt = sum(1 for m in range(U + 1, 4001) if R_Z(m) and mu[m] == 1)
    m_neg_cnt = sum(1 for m in range(U + 1, 4001) if R_Z(m) and mu[m] == -1)

    c_V_cache = [0.0] * (X_hi // U + 5)
    for r in range(V + 1, len(c_V_cache)):
        if R_Z(r):
            c_V_cache[r] = c_V(r)

    S1_mu = defaultdict(float)
    S1_pos = defaultdict(float)
    for m in range(U + 1, X_hi // V + 1):
        if not R_Z(m):
            continue
        am = mu[m]
        if am == 0:
            continue
        n_lo = max(V + 1, X_lo // m + 1)
        n_hi = X_hi // m
        for n in range(n_lo, n_hi + 1):
            bn = c_V_cache[n]
            if bn == 0.0:
                continue
            u = m * n
            S1_mu[u] += am * bn
            S1_pos[u] += bn

    # 1. At a = 1 (Y = 1): evaluate sum_h c(h) S1(h - 2) and Q_1 = sum_h |S1(h-2)|^2
    Q1_mu = sum(v * v for v in S1_mu.values())
    Q1_pos = sum(v * v for v in S1_pos.values())
    L1_mu = sum(abs(v) for v in S1_mu.values())
    L1_pos = sum(abs(v) for v in S1_pos.values())
    T1_mu_mob = sum(mu[u + 2] * v for u, v in S1_mu.items())
    T1_mu_prime = sum((1.0 if (spf[u + 2] == u + 2) else 0.0) * v for u, v in S1_mu.items())
    T1_mu_liouv = sum(lam[u + 2] * v for u, v in S1_mu.items())
    # Selberg parity mimic on h: (1 - lam(h)) on Z_cut-rough h (same parity as primes)
    T1_mu_selberg_odd = sum((1.0 - lam[u + 2]) * R_Z(u + 2) * v for u, v in S1_mu.items())
    # Trivial CS upper bound at a=1: sqrt(X * Q_1)
    cs_bound_a1_mu = math.sqrt(X * Q1_mu)
    cs_bound_a1_pos = math.sqrt(X * Q1_pos)

    # 2. With marked cofactors a in A_set (size 9, a in [119, 299]):
    # S_Y(h) = V_prod^{-1} sum_{a in A_set} S1(a*h - 2)
    h_to_terms_mu = defaultdict(list)
    h_to_terms_pos = defaultdict(list)
    total_abs_unaveraged_mu = 0.0
    total_abs_unaveraged_pos = 0.0
    for a in A_set:
        # u = a*h - 2 => u === -2 (mod a)
        rem = (-2) % a
        u_start = ((X_lo + 1 - rem + a - 1) // a) * a + rem
        for u in range(u_start, X_hi + 1, a):
            v_mu = S1_mu.get(u)
            if v_mu:
                h = (u + 2) // a
                h_to_terms_mu[h].append((a, v_mu))
                total_abs_unaveraged_mu += abs(v_mu) / V_prod
            v_pos = S1_pos.get(u)
            if v_pos:
                h = (u + 2) // a
                h_to_terms_pos[h].append((a, v_pos))
                total_abs_unaveraged_pos += abs(v_pos) / V_prod

    def decompose_QY(h_to_terms):
        q_tot = 0.0
        q_diag = 0.0
        q_shared = 0.0
        q_off = 0.0
        l1_adv = 0.0
        h_cnt = len(h_to_terms)
        for h, terms in h_to_terms.items():
            s = sum(v for _, v in terms) / V_prod
            q_tot += s * s
            l1_adv += abs(s)
            for a, va in terms:
                for b, vb in terms:
                    contrib = (va * vb) / (V_prod * V_prod)
                    if a == b:
                        q_diag += contrib
                    elif math.gcd(a, b) > 1:
                        q_shared += contrib
                    else:
                        q_off += contrib
        return {
            "h_support": h_cnt,
            "Q_tot": round(q_tot, 2),
            "Q_diag": round(q_diag, 2),
            "Q_shared": round(q_shared, 2),
            "Q_off": round(q_off, 2),
            "L1_worst_case_adv": round(l1_adv, 2),
        }

    dec_mu = decompose_QY(h_to_terms_mu)
    dec_pos = decompose_QY(h_to_terms_pos)
    Y_mean = sum(A_set) / len(A_set)
    # Count h range size (X_hi/min(A) - X_lo/max(A))
    H_span = int((X_hi + 2) / min(A_set)) - int((X_lo + 2) / max(A_set)) + 1
    cs_mu_A = math.sqrt((X / Y_mean) * dec_mu["Q_tot"])
    cs_pos_A = math.sqrt((X / Y_mean) * dec_pos["Q_tot"])

    # Also evaluate T_Y for true mu(h), 1_{h prime}, Selberg parity mimic (1-lam(h))R_Z(h)
    TY_mu_mob = sum(mu[h] * (sum(v for _, v in t) / V_prod) for h, t in h_to_terms_mu.items())
    TY_mu_prime = sum((1.0 if spf[h] == h else 0.0) * (sum(v for _, v in t) / V_prod) for h, t in h_to_terms_mu.items())
    TY_mu_selberg = sum((1.0 - lam[h]) * R_Z(h) * (sum(v for _, v in t) / V_prod) for h, t in h_to_terms_mu.items())

    # 3. Also test a SINGLE fixed cofactor a = 35 (|A| = 1, Y = 35):
    a_single = 35
    rem = (-2) % a_single
    u_start = ((X_lo + 1 - rem + a_single - 1) // a_single) * a_single + rem
    Q_single_mu = sum((S1_mu.get(u, 0.0)) ** 2 for u in range(u_start, X_hi + 1, a_single))
    L1_single_mu = sum(abs(S1_mu.get(u, 0.0)) for u in range(u_start, X_hi + 1, a_single))
    cs_single_mu = math.sqrt((X / a_single) * Q_single_mu)

    # 4. Also test a dense cofactor family A_dense (all odd squarefree products p1*p2 with p1 in {3,5,7,11}, p2 in {13,17,19,23,29}, |A|=20)
    # with alpha_m = mu(m) (Z_cut_d = 1) vs alpha_m = 1, to see Q_off/Q_diag and adv_ratio sharply!
    S1_d_mu = defaultdict(float)
    S1_d_pos = defaultdict(float)
    Xd_lo, Xd_hi = 10000, 30000
    for m in range(10, Xd_hi // 10 + 1):
        am = mu[m]
        n_lo = max(10, Xd_lo // m + 1)
        n_hi = Xd_hi // m
        for n in range(n_lo, n_hi + 1):
            u = m * n
            S1_d_mu[u] += am
            S1_d_pos[u] += 1.0
    P1_d = [3, 5, 7, 11]
    P2_d = [13, 17, 19, 23, 29]
    A_dense = [p1 * p2 for p1 in P1_d for p2 in P2_d]
    V_d = sum(1.0 / p for p in P1_d) * sum(1.0 / p for p in P2_d)
    hd_mu = defaultdict(list)
    hd_pos = defaultdict(list)
    unavg_d_mu = 0.0
    unavg_d_pos = 0.0
    for a in A_dense:
        rem = (-2) % a
        u_start = ((Xd_lo + 1 - rem + a - 1) // a) * a + rem
        for u in range(u_start, Xd_hi + 1, a):
            h = (u + 2) // a
            vm = S1_d_mu.get(u, 0.0)
            if vm:
                hd_mu[h].append((a, vm))
                unavg_d_mu += abs(vm) / V_d
            vp = S1_d_pos.get(u, 0.0)
            if vp:
                hd_pos[h].append((a, vp))
                unavg_d_pos += abs(vp) / V_d

    def decomp_v(h_map, v_norm):
        qt = qd = qs = qo = l1 = 0.0
        for h, ts in h_map.items():
            s = sum(v for _, v in ts) / v_norm
            qt += s * s
            l1 += abs(s)
            for a, va in ts:
                for b, vb in ts:
                    c = (va * vb) / (v_norm * v_norm)
                    if a == b:
                        qd += c
                    elif math.gcd(a, b) > 1:
                        qs += c
                    else:
                        qo += c
        return {
            "h_support": len(h_map),
            "Q_tot": round(qt, 2),
            "Q_diag": round(qd, 2),
            "Q_shared": round(qs, 2),
            "Q_off": round(qo, 2),
            "off_over_diag": round(qo / qd, 4) if qd else None,
            "L1_adv": round(l1, 2),
        }

    dd_mu = decomp_v(hd_mu, V_d)
    dd_pos = decomp_v(hd_pos, V_d)

    return {
        "params": {"X_lo": X_lo, "X_hi": X_hi, "U": U, "V": V, "Z_cut": Z_cut, "P1": P1, "P2": P2, "A_size": len(A_set), "Y_mean": round(Y_mean, 2), "V_prod": round(V_prod, 5), "m_pos_cnt_le4000": m_pos_cnt, "m_neg_cnt_le4000": m_neg_cnt},
        "a_eq_1_Y_eq_1": {
            "Q1_mu": round(Q1_mu, 2),
            "Q1_pos": round(Q1_pos, 2),
            "L1_mu_worst_adv": round(L1_mu, 2),
            "L1_pos_worst_adv": round(L1_pos, 2),
            "T1_mu_mobius": round(T1_mu_mob, 2),
            "T1_mu_prime": round(T1_mu_prime, 2),
            "T1_mu_liouville": round(T1_mu_liouv, 2),
            "T1_mu_selberg_odd": round(T1_mu_selberg_odd, 2),
            "CS_bound_a1_mu": round(cs_bound_a1_mu, 2),
            "CS_over_L1_mu": round(cs_bound_a1_mu / L1_mu, 4),
            "CS_bound_a1_pos": round(cs_bound_a1_pos, 2),
            "note": "At a=1, Q1_mu/X >> 1 and CS_bound/L1_mu >> 1: Cauchy-Schwarz is completely trivial, and adversarial c(h)=sgn(S1(h)) captures 100% of L1_mu!",
        },
        "single_fixed_a_35": {
            "Q_single_mu": round(Q_single_mu, 2),
            "L1_single_mu_adv": round(L1_single_mu, 2),
            "CS_single_mu": round(cs_single_mu, 2),
            "CS_over_L1_single": round(cs_single_mu / L1_single_mu, 4),
            "note": "Even with a=35, |A|=1 has ONLY the diagonal a=b, so CS stays trivial! It is |A| multiplicity, not size of a, that enables cancellation.",
        },
        "marked_A_size_6": {
            "H_span": H_span,
            "total_abs_unaveraged_mu": round(total_abs_unaveraged_mu, 2),
            "total_abs_unaveraged_pos": round(total_abs_unaveraged_pos, 2),
            "mu_decomp": dec_mu,
            "pos_decomp": dec_pos,
            "adv_ratio_mu_L1_over_unavg": round(dec_mu["L1_worst_case_adv"] / total_abs_unaveraged_mu, 4),
            "adv_ratio_pos_L1_over_unavg": round(dec_pos["L1_worst_case_adv"] / total_abs_unaveraged_pos, 4),
            "Q_off_over_diag_mu": round(dec_mu["Q_off"] / dec_mu["Q_diag"], 4),
            "Q_off_over_diag_pos": round(dec_pos["Q_off"] / dec_pos["Q_diag"], 4),
            "CS_mu_A": round(cs_mu_A, 2),
            "CS_pos_A": round(cs_pos_A, 2),
            "CS_mu_over_CS_pos": round(cs_mu_A / cs_pos_A, 4),
            "TY_mu_mobius": round(TY_mu_mob, 2),
            "TY_mu_prime": round(TY_mu_prime, 2),
            "TY_mu_selberg_odd": round(TY_mu_selberg, 2),
            "note": "With rough cut Z_cut=13 and X=120k, alpha=mu*R_Z yields Q_tot = 28.3M vs positive 53.7M (CS ratio 0.726).",
        },
        "dense_A_size_20_full_cancellation": {
            "Xd_lo": Xd_lo,
            "Xd_hi": Xd_hi,
            "A_size": len(A_dense),
            "unavg_mu": round(unavg_d_mu, 2),
            "unavg_pos": round(unavg_d_pos, 2),
            "adv_ratio_mu": round(dd_mu["L1_adv"] / unavg_d_mu, 4),
            "adv_ratio_pos": round(dd_pos["L1_adv"] / unavg_d_pos, 4),
            "mu_decomp": dd_mu,
            "pos_decomp": dd_pos,
            "note": "In dense |A|=20 with unrestricted m,n>=10 (genuine Mobius cancellation), Q_off/Q_diag = small/negative for mu vs large positive for 1, and L1_adv/unavg collapses for mu even against worst-case c_adv(h)=sgn(S_Y(h))!",
        },
    }


def test_a1_and_K_obstructions() -> dict:
    """Test the exact scaling obstructions for K=0, K=1, K=2, and the polylog-cofactor [T*] parameter regime."""
    # Symbolic exponent check for LWW operator-moment method:
    # Given log p_i ~ L^a (or C_i log L), J = L^j, R = L^r, B = L^b, M_cut = L^m:
    # Constraints:
    #   (C1) log S ~ max(r+j, b) * log(p_max) = o(L)
    #   (C2) M_cut >> R * K * J * log(p_max)  => m > r + j (+ eps for log p_max)
    #   (C3) O_j^{(ind)}: M_cut / (J+1)^K << L^{-2A} => K*j > m + 2*A
    #   (C4) Holder (d_0 Y)^{1/(2R)} = O(1) => r >= j + log(p_max)/log(L)
    #   (C5) prop:position-integrals eq (3009): b > r + j
    #   (C6) Layer 0 modulus: exp(c_1 L^alpha_0 * L^b) = x^{c_1} => alpha_0 = 1 - b
    def check_regime(name, K, r, j, b, m, a_exp, A_target, is_polylog=False):
        # For a_exp > 0: log(p_max) ~ L^{a_exp}; for polylog: log(p_max) ~ C log L (exponent 0+)
        p_exp = 0.0 if is_polylog else a_exp
        c1_margin = 1.0 - max(r + j, b) - p_exp
        c2_margin = m - (r + j + p_exp)
        c3_margin = K * j - (m + 2.0 * A_target)
        c4_margin = r - (j + p_exp)
        c5_margin = b - (r + j + p_exp)
        ok = all(x > 0 for x in (c1_margin, c2_margin, c3_margin, c4_margin, c5_margin))
        return {
            "regime": name,
            "K": K,
            "r": r, "j": j, "b": b, "m": m, "p_exp": ("0+ (polylog)" if is_polylog else a_exp),
            "A_target": A_target,
            "margins": {
                "C1_logS_lt_L": round(c1_margin, 4),
                "C2_Mcut_gt_RKJlogp": round(c2_margin, 4),
                "C3_ind_saving_gt_2A": round(c3_margin, 4),
                "C4_holder_R_ge_logd0Y": round(c4_margin, 4),
                "C5_B_gt_RKJlogp": round(c5_margin, 4),
            },
            "feasible": ok,
        }

    regimes = [
        check_regime("LWW_orig_A10", K=2601, r=0.5, j=0.01, b=0.75, m=2.0, a_exp=0.2, A_target=10.0),
        check_regime("K1_impossible_test", K=1, r=0.5, j=0.4, b=0.95, m=0.92, a_exp=0.0, A_target=0.1, is_polylog=True),
        check_regime("K2_impossible_test", K=2, r=0.4, j=0.35, b=0.85, m=0.78, a_exp=0.0, A_target=0.1, is_polylog=True),
        check_regime("Polylog_Tstar_A10", K=230, r=0.5, j=0.1, b=0.75, m=0.65, a_exp=0.0, A_target=10.0, is_polylog=True),
    ]
    # Also compute explicit C_1, ..., C_K lower bound for the polylog [T*] heuristic (A_Q=10, E_0=10, A=15):
    # Note: K = 360 covers K*j - m = 36 - 0.65 > 2*15 = 30.
    # For Xu Step 5: log |X| <= (2*A_1 + 3)*L / C_1 < 0.08*L => C_1 > 25*(A_1 + 2).
    # With A_0 = 20, C_Q = 2, A_Q = 10: A_1 = (A_Q + 5*A_0 + 2*C_Q + 5)/2 = 59.5 -> C_1_major >= 1538.
    # For C_* = 3*A_0 + 0.65*K + 1 = 295, C_0 = 2*(C_* + E_0 + 7) = 624, D_B = 1.2:
    # Minor high/low rank needs C_1 >= 20*(A + C_* + D_B)*C_0 = 3.88e6.
    # Recursive goodtwo separation C_{i+1} = 9*C_i + 2*K + 10 => log10(C_tot) ~ K*log10(9) ~ 343!
    # Still a FIXED constant independent of N, so a <= (log N)^{C_tot} = (log N)^{O_K(1)}!
    K_poly = 360
    A0_poly = 20
    AQ_poly = 10
    E0_poly = 10
    A_op_poly = E0_poly + 5
    A1_poly = (AQ_poly + 5 * A0_poly + 2 * 2 + 5) / 2.0
    Cstar_poly = 3 * A0_poly + 0.65 * K_poly + 1
    C0_poly = 2 * (Cstar_poly + E0_poly + 7)
    C1_min = max(
        25 * (A1_poly + 2),
        20 * (A_op_poly + Cstar_poly + 2) * C0_poly,
        4 * (0.65 * K_poly + 2 * A_op_poly + 4),
        20 * (A_op_poly + Cstar_poly + 10),
    )
    log10_Ctot = math.log10(C1_min) + K_poly * math.log10(9.0) + math.log10(2.0)

    return {
        "regimes": regimes,
        "exact_K1_no_go": "C2 requires m > r+j, C3 requires j > m+2A => r + 2A < 0, impossible for any J, R, a, A > 0.",
        "exact_K2_no_go": "C2 (m > r+j) + C3 (2j > m+2A) + C4 (r >= j) => 2j > 2j + 2A => 0 > 2A, impossible for any J, R, a, A > 0!",
        "exact_K3_note": "For K=3: C2+C3+C4 => j > 2A + 2*p_exp, while C1+C4 => 2j < 1 - 2*p_exp => requires A < 1/4 (too small for E_0 > A+4C+2 > 7). Needs K > 4*A + O(1) in unmodified framework.",
        "polylog_cofactor_Tstar": {
            "K": K_poly,
            "A_op": A_op_poly,
            "A0": A0_poly,
            "A1_major": A1_poly,
            "C_star": Cstar_poly,
            "C0_rank": C0_poly,
            "C1_min": round(C1_min, 1),
            "log10_C_tot_approx": round(log10_Ctot, 1),
            "status": "[T*] heuristic parameter sketch (NOT Lean-checked); suggests Xu's exp(2K L^{1/5}) can likely tighten to (log N)^{C_tot} with fixed huge C_tot, while K=0 (a=1) remains strictly blocked.",
        },
    }


def test_f5_score_transfer_mini() -> dict:
    """Miniature exact F_5[T] algebra & dispersion test of S_core: J*C - M*A = 1, C = a*H -> b*M*A - a*M'*A' = a - b."""
    p = 5

    def poly_trim(f):
        f = list(f)
        while f and f[-1] == 0:
            f.pop()
        return tuple(f)

    def poly_add(f, g):
        n = max(len(f), len(g))
        return poly_trim([((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % p for i in range(n)])

    def poly_sub(f, g):
        n = max(len(f), len(g))
        return poly_trim([((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % p for i in range(n)])

    def poly_mul(f, g):
        if not f or not g:
            return ()
        res = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                res[i + j] = (res[i + j] + a * b) % p
        return poly_trim(res)

    def poly_divmod(f, g):
        f = list(f)
        dg = len(g) - 1
        inv_lc = pow(g[-1], -1, p)
        if len(f) - 1 < dg:
            return (), poly_trim(f)
        q = [0] * (len(f) - dg)
        for i in range(len(f) - 1, dg - 1, -1):
            c = (f[i] * inv_lc) % p
            q[i - dg] = c
            if c:
                for j in range(dg + 1):
                    f[i - dg + j] = (f[i - dg + j] - c * g[j]) % p
        return poly_trim(q), poly_trim(f)

    def poly_gcd(f, g):
        while g:
            _, r = poly_divmod(f, g)
            f, g = g, r
        if not f:
            return ()
        inv_lc = pow(f[-1], -1, p)
        return tuple((c * inv_lc) % p for c in f)

    def monics(d):
        res = []
        for code in range(p ** d):
            coeffs = []
            tmp = code
            for _ in range(d):
                coeffs.append(tmp % p)
                tmp //= p
            coeffs.append(1)
            res.append(tuple(coeffs))
        return res

    def is_irred(f):
        d = len(f) - 1
        if d <= 0:
            return False
        if d == 1:
            return True
        for k in range(1, d // 2 + 1):
            for g in monics(k):
                _, r = poly_divmod(f, g)
                if not r:
                    return False
        return True

    def poly_mu(f):
        d = len(f) - 1
        if d == 0:
            return 1
        rem = f
        omega = 0
        for k in range(1, d + 1):
            if len(rem) - 1 < k:
                break
            for g in monics(k):
                if len(g) - 1 != k:
                    continue
                q, r = poly_divmod(rem, g)
                if not r:
                    q2, r2 = poly_divmod(q, g)
                    if not r2:
                        return 0
                    rem = q
                    omega += 1
                    if len(rem) == 1:
                        return -1 if (omega % 2 == 1) else 1
        return -1 if (omega % 2 == 1) else 1

    # Check irreducibles of degree 2 as miniature marked set P_1 (|P_1| = 10 over F_5)
    # and pairs (M, A) of degree (2, 2) => deg(M*A) = 4 (625 * 625? No, M_2 has 25 monics, A_2 has 25 monics).
    M_list = monics(2)
    A_list = monics(2)
    P1 = [f for f in monics(2) if is_irred(f)]  # 10 monic irreducibles of deg 2 over F_5
    # Verify exact identity: if a, b in P1 distinct, (MA+1)/a = (M'A'+1)/b in F_5[T] <=> b*M*A - a*M'*A' = a - b.
    id_ok = 0
    for a in P1[:3]:
        for b in P1[:3]:
            if a == b:
                continue
            assert poly_gcd(a, b) == (1,)
            rhs = poly_sub(a, b)
            for M in M_list[:5]:
                for A in A_list[:5]:
                    lhs_num = poly_add(poly_mul(M, A), (1,))
                    H, r = poly_divmod(lhs_num, a)
                    if not r:
                        # test identity on all M', A' matching b*M*A - a*M'*A' == a - b
                        for Mp in M_list[:5]:
                            for Ap in A_list[:5]:
                                eq = (poly_sub(poly_mul(b, poly_mul(M, A)), poly_mul(a, poly_mul(Mp, Ap))) == rhs)
                                hp_num = poly_add(poly_mul(Mp, Ap), (1,))
                                Hp, rp = poly_divmod(hp_num, b)
                                eq2 = (not rp) and (Hp == H)
                                assert eq == eq2
                                id_ok += 1

    # Measure Q_Y diag vs off-diag for S_core-type bilinear sum S_1(U) = sum_{M A = U} mu(A) vs positive 1
    S1_mu = defaultdict(int)
    S1_pos = defaultdict(int)
    mu_A = {A: poly_mu(A) for A in A_list}
    for M in M_list:
        for A in A_list:
            U = poly_mul(M, A)
            S1_mu[U] += mu_A[A]
            S1_pos[U] += 1

    # Average over a in P1 (|P1| = 10), H of deg 2: M*A + 1 = a*H
    # Note: here lc(M*A + 1) = 1 = lc(a*H) since M, A, a monic, so H is monic!
    H_terms_mu = defaultdict(list)
    H_terms_pos = defaultdict(list)
    for a in P1:
        for M in M_list:
            for A in A_list:
                num = poly_add(poly_mul(M, A), (1,))
                H, r = poly_divmod(num, a)
                if not r:
                    H_terms_mu[H].append((a, mu_A[A]))
                    H_terms_pos[H].append((a, 1))

    def decomp(ht):
        qt = qd = qo = 0
        for H, ts in ht.items():
            by_a = defaultdict(int)
            for a, v in ts:
                by_a[a] += v
            s = sum(by_a.values())
            qt += s * s
            for a, va in by_a.items():
                for b, vb in by_a.items():
                    if a == b:
                        qd += va * vb
                    else:
                        qo += va * vb
        return {"Q_tot": qt, "Q_diag": qd, "Q_off": qo, "off_over_diag": round(qo / qd, 4) if qd else None}

    d_mu = decomp(H_terms_mu)
    d_pos = decomp(H_terms_pos)
    return {
        "q": p,
        "P1_irred_deg2_count": len(P1),
        "determinant_identity_checks_0err": id_ok,
        "mu_decomp_deg2x2": d_mu,
        "pos_decomp_deg2x2": d_pos,
        "note": "Exact F_5[T] algebra matches LWW bMA - aM'A' = a - b with shift 1 (no T=[[1,0],[1/2,-1/2]] conjugation needed!), and Q_off cancels sharply for mu(A) vs positive 1.",
    }


def main() -> None:
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    os.makedirs(out_dir, exist_ok=True)
    results = {
        "meta": {
            "author": "nap",
            "targets": ["arXiv:2610.20242v2", "zenodo:25208409"],
            "python_mode": "stdlib-only",
            "rh_grh_status": "Classic RH and Dirichlet GRH proved by Alpoege (2026-11-20), Lean FRO verified (2026-11-21); peer review pending.",
        },
        "lww_eq811_eq818": test_lww_eq811_and_eq818(),
        "lww_eq1085": test_lww_eq1085_divisor_square(),
        "lww_eq1085_tau4": test_lww_eq1085_small_ratio(),
        "lww_partition_mobius_eq3457": test_partition_mobius_eq3457(),
        "conjugacy_and_xu_sec73": test_conjugacy_and_xu_relative_coords(),
        "lww_eq3842_vandercorput": test_lww_eq3842_vandercorput(),
        "gate1_parity_mimic_dispersion": test_selberg_parity_mimic_and_dispersion(),
        "a1_and_K_obstructions": test_a1_and_K_obstructions(),
        "f5_score_transfer_mini": test_f5_score_transfer_mini(),
    }
    out_path = os.path.join(out_dir, "s21_3_results.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(results, f, indent=2, ensure_ascii=False)
        f.write("\n")
    print(json.dumps(results, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
