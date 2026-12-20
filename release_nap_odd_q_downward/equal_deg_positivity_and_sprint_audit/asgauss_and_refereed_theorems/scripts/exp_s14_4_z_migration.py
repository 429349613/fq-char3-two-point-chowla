#!/usr/bin/env python3
"""
Wave S14-4: F_q[T] -> Z Binary Goldbach (1+1) Cross-Domain Migration
Author: nap
Pure Python 3 stdlib, deterministic, Zero-PII.
Run via: py -3 -B -I scripts/exp_s14_4_z_migration.py
"""
from __future__ import annotations

import cmath
import json
import math
import pathlib
import sys
import time
from collections import defaultdict
from fractions import Fraction
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Shared number-theory helpers (pure stdlib)
# ---------------------------------------------------------------------------

def sieve_primes(n: int) -> List[int]:
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if is_p[i]]


def spf_sieve(n: int) -> List[int]:
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize(m: int, spf: List[int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        out.append((p, e))
    return out


def mobius_and_liouville(n: int) -> Tuple[List[int], List[int], List[int]]:
    spf = spf_sieve(n)
    mu = [0] * (n + 1)
    lam = [0] * (n + 1)
    omega = [0] * (n + 1)
    mu[1] = 1
    lam[1] = 1
    omega[1] = 0
    for m in range(2, n + 1):
        p = spf[m]
        r = m // p
        omega[m] = omega[r] + 1
        lam[m] = -lam[r]
        if r % p == 0:
            mu[m] = 0
        else:
            mu[m] = -mu[r]
    return mu, lam, omega


def euler_phi(m: int) -> int:
    res = m
    x = m
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def jacobi_symbol(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def kloosterman_z(a: int, b: int, c: int) -> complex:
    if c == 1:
        return 1.0 + 0.0j
    twopi = 2.0 * math.pi / c
    acc = 0.0 + 0.0j
    for x in range(1, c):
        if math.gcd(x, c) == 1:
            inv = pow(x, -1, c)
            ang = twopi * ((a * x + b * inv) % c)
            acc += complex(math.cos(ang), math.sin(ang))
    return acc


def power_iteration_smax(mat: List[List[complex]], iters: int = 80) -> float:
    m = len(mat)
    n = len(mat[0])
    # Compute M^* M largest eigenvalue
    vec = [1.0 / math.sqrt(n) for _ in range(n)]
    # Break symmetry deterministically
    for j in range(n):
        vec[j] = (j + 1.0) / math.sqrt(n * (n + 1) * (2 * n + 1) / 6.0)
    lam_val = 0.0
    for _ in range(iters):
        y = [0.0j] * m
        for i in range(m):
            row = mat[i]
            s = 0.0j
            for j in range(n):
                s += row[j] * vec[j]
            y[i] = s
        z = [0.0j] * n
        for j in range(n):
            s = 0.0j
            for i in range(m):
                s += mat[i][j].conjugate() * y[i]
            z[j] = s
        norm = math.sqrt(sum(abs(v) ** 2 for v in z))
        if norm == 0.0:
            return 0.0
        vec = [v / norm for v in z]
        lam_val = norm
    return math.sqrt(max(0.0, lam_val))


# Dirichlet character table mod M via CRT of prime-power cyclic generators
def primitive_root_prime(p: int) -> int:
    if p == 2:
        return 1
    phi = p - 1
    facs = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"no primitive root for {p}")


def build_dirichlet_group(M: int) -> Tuple[List[int], List[List[complex]]]:
    """Return (coprime_units, chars) where chars[k][a] = chi_k(a) for 0 <= a < M."""
    spf = spf_sieve(M)
    pf = factorize(M, spf)
    # Build generators and discrete logs for each prime power p^e
    comp_orders: List[int] = []
    comp_dlogs: List[Tuple[int, List[Dict[int, int]]]] = []  # (mod, [dlog_per_cyclic_factor])
    for p, e in pf:
        pe = p ** e
        if p == 2:
            if e == 1:
                comp_orders.append(1)
                comp_dlogs.append((2, [{1: 0}]))
            elif e == 2:
                comp_orders.append(2)
                comp_dlogs.append((4, [{1: 0, 3: 1}]))
            else:
                half = 1 << (e - 2)
                dl_neg = {}
                dl_5 = {}
                cur = 1
                for k in range(half):
                    dl_5[cur] = k
                    dl_neg[cur] = 0
                    dl_5[(pe - cur) % pe] = k
                    dl_neg[(pe - cur) % pe] = 1
                    cur = (cur * 5) % pe
                comp_orders.append(2)
                comp_dlogs.append((pe, [dl_neg]))
                comp_orders.append(half)
                comp_dlogs.append((pe, [dl_5]))
        else:
            # Find primitive root mod p^e
            g = primitive_root_prime(p)
            if e >= 2 and pow(g, p - 1, p * p) == 1:
                g += p
            ord_pe = (p - 1) * (p ** (e - 1))
            dl = {}
            cur = 1
            for k in range(ord_pe):
                dl[cur] = k
                cur = (cur * g) % pe
            comp_orders.append(ord_pe)
            comp_dlogs.append((pe, [dl]))

    phi_M = math.prod(comp_orders)
    assert phi_M == euler_phi(M)
    units = [a for a in range(1, M) if math.gcd(a, M) == 1]
    assert len(units) == phi_M

    # Enumerate exponent tuples
    exps: List[Tuple[int, ...]] = [()]
    for ord_c in comp_orders:
        exps = [t + (j,) for t in exps for j in range(ord_c)]

    # Precompute component dlog indices for each residue a
    a_dlogs: List[Optional[List[int]]] = [None] * M
    for a in units:
        vec = []
        for pe, dl_list in comp_dlogs:
            vec.append(dl_list[0][a % pe])
        a_dlogs[a] = vec

    chars: List[List[complex]] = []
    for t in exps:
        row = [0.0j] * M
        for a in units:
            dv = a_dlogs[a]
            assert dv is not None
            ang = 0.0
            for j, dval, ord_c in zip(t, dv, comp_orders):
                if ord_c > 1:
                    ang += (2.0 * math.pi * j * dval) / ord_c
            row[a] = complex(math.cos(ang), math.sin(ang))
        chars.append(row)

    # Verify exact orthogonality on small M
    if M <= 80:
        for a in units[:min(5, len(units))]:
            for b in units[:min(5, len(units))]:
                s = sum(ch[a] * ch[b].conjugate() for ch in chars)
                exp_val = float(phi_M) if a == b else 0.0
                assert abs(s - exp_val) < 1e-9, f"orth fail M={M}, a={a}, b={b}: {s}"
    return units, chars


# ---------------------------------------------------------------------------
# Suite 1: Vector (a) -- KUZ-Th(Q_0) Kim-Sarnak vs theta=0 & S5.2-1 in Z
# ---------------------------------------------------------------------------

def linear_sieve_F_f(s: float) -> Tuple[float, float]:
    """Jurkat-Richert linear sieve functions F(s), f(s) for 1 <= s <= 4."""
    eg = math.exp(0.5772156649015329)
    if s <= 1.0:
        return (2.0 * eg / s if s > 0 else float("inf")), 0.0
    if s <= 2.0:
        return 2.0 * eg / s, 0.0
    if s <= 3.0:
        return 2.0 * eg / s, 2.0 * eg * math.log(s - 1.0) / s
    # For 3 <= s <= 4: exact single-step Buchstab recursion
    # f(s) = 2 e^gamma log(s-1) / s still holds on [2, 4]!
    f_val = 2.0 * eg * math.log(s - 1.0) / s
    # F(s) = (2 e^gamma / s) * (1 + int_2^{s-1} (log(t-1)/t) dt)
    steps = 4000
    a, b = 2.0, s - 1.0
    h = (b - a) / steps
    acc = 0.0
    for i in range(steps):
        t = a + (i + 0.5) * h
        acc += math.log(t - 1.0) / t
    F_val = (2.0 * eg / s) * (1.0 + acc * h)
    return F_val, f_val


def suite1_vector_a() -> Dict:
    id_err = 0
    theta_KS = Fraction(7, 64)
    theta_LRS = Fraction(5, 32)
    theta_Selb = Fraction(1, 4)

    # 1. Exact Fraction comparison of X^{-2*theta} across AP level milestones
    milestones = [
        ("BV_1965_uncond", Fraction(1, 2), "a=N"),
        ("Maynard_I_2020_fixed_a", Fraction(11, 21), "fixed_a"),
        ("BFI_1986_wf_fixed_a", Fraction(4, 7), "fixed_a"),
        ("MPZ_2015_7_12", Fraction(7, 12), "fixed_a"),
        ("Lichtman_aN_triply_wf", Fraction(153, 256), "a=N_triply_wf"),
        ("Maynard_III_2020_3_5", Fraction(3, 5), "fixed_a"),
        ("Lichtman_2023_uncond_66_107", Fraction(66, 107), "fixed_a_uncond"),
        ("Pascadi_2025_5_8", Fraction(5, 8), "fixed_a_uncond_and_aN_smooth"),
        ("HB3_target_2_3", Fraction(2, 3), "required_for_HB3_Lambda_mu"),
        ("EH_full_1", Fraction(1, 1), "full_Elliott_Halberstam"),
    ]
    spec_table = []
    for name, vartheta, scope in milestones:
        x_exp = Fraction(1, 2) - vartheta
        neg_x = max(Fraction(0), -x_exp)
        loss_KS_avg = 2 * theta_KS * neg_x
        loss_LRS_avg = 2 * theta_LRS * neg_x
        loss_Selb_avg = 2 * theta_Selb * neg_x
        # Linear sieve at z = N^{1/2}: s = 2 * vartheta
        s_half = float(2 * vartheta)
        F_val, f_val = linear_sieve_F_f(s_half)
        # Note: for Chen 1+2 with z = N^{1/2}, f(2*vartheta) == 0 for ALL vartheta <= 1!
        # Also evaluate s = 3 * vartheta (z = N^{1/3}, Chen/P_2 lower bound)
        F_3, f_3 = linear_sieve_F_f(float(3 * vartheta))
        spec_table.append({
            "milestone": name,
            "vartheta": str(vartheta),
            "vartheta_f": round(float(vartheta), 6),
            "scope": scope,
            "logX_of_X_param": str(x_exp),
            "single_pair_2theta_KS": str(2 * theta_KS),
            "spectral_avg_X_neg2theta_KS": str(loss_KS_avg),
            "spectral_avg_X_neg2theta_KS_f": round(float(loss_KS_avg), 6),
            "spectral_avg_X_neg2theta_LRS_f": round(float(loss_LRS_avg), 6),
            "spectral_avg_X_neg2theta_Selb_f": round(float(loss_Selb_avg), 6),
            "gap_to_5_8": str(Fraction(5, 8) - vartheta),
            "gap_to_2_3": str(Fraction(2, 3) - vartheta),
            "s_at_z_half": round(s_half, 6),
            "F_2vartheta": round(F_val, 5),
            "f_2vartheta": round(f_val, 5),
            "U1_minus_L1_norm_at_z_half": round(F_val - f_val, 5),
            "f_3vartheta_z_third": round(f_3, 5),
            "F_3vartheta_z_third": round(F_3, 5),
        })

    # Verify exact arithmetic identities
    assert Fraction(5, 8) - Fraction(153, 256) == Fraction(7, 256)
    assert (Fraction(1, 8)) * (2 * theta_KS) == Fraction(7, 256)
    assert Fraction(5, 8) - Fraction(66, 107) == Fraction(7, 856)
    assert Fraction(2, 3) - Fraction(5, 8) == Fraction(1, 24)
    # Check EH=1 linear sieve exact parity tie: f(2) == 0, F(2) == e^gamma
    F_eh, f_eh = linear_sieve_F_f(2.0)
    assert f_eh == 0.0 and abs(F_eh - math.exp(0.5772156649015329)) < 1e-12

    # 2. Exact Z KUZ-Th(Q_0) operator-norm test (coprime (r, s), incl. non-sqf Q_0)
    kuz_cases = [
        ("r1_s1_C5_M4_N4_h1", 1, 1, 1, 5, 4, 4, 1),
        ("r1_s2_C4_M5_N5_h1", 1, 2, 1, 4, 5, 5, 1),
        ("r1_s4_C4_M5_N5_h1_nsq", 1, 4, 1, 4, 5, 5, 1),
        ("r2_s3_C4_M5_N5_h1", 2, 3, 1, 4, 5, 5, 1),
        ("r4_s3_C4_M6_N6_h1_nsq", 4, 3, 1, 4, 6, 6, 1),
        ("r3_s5_C3_M6_N6_h1", 3, 5, 1, 3, 6, 6, 1),
        ("r2_s3_C5_M4_N4_h11", 2, 3, 11, 5, 4, 4, 1),
        ("r3_s4_C6_M4_N4_h13_nsq", 3, 4, 13, 6, 4, 4, 1),
    ]
    kuz_results = []
    for label, r, s, h, C_lo, M, N, dummy in kuz_cases:
        assert math.gcd(r, s) == 1 and math.gcd(h, r * s) == 1
        Q0 = r * s
        cs = [c for c in range(C_lo, 2 * C_lo) if math.gcd(c, r) == 1]
        C_hi = 2 * C_lo
        mat: List[List[complex]] = []
        for m in range(1, M + 1):
            row = []
            for n in range(1, N + 1):
                acc = 0.0j
                for c in cs:
                    sc = s * c
                    r_inv = pow(r, -1, sc)
                    acc += kloosterman_z((m * r_inv) % sc, (h * n) % sc, sc)
                row.append(acc)
            mat.append(row)
        smax = power_iteration_smax(mat)
        C_mid = 1.5 * C_lo
        C_mod = C_mid * s * math.sqrt(r)
        X_par = math.sqrt(M * N * h) / C_mod
        T_par = max(1.0, X_par)
        kuz_theta0 = C_mod * (1.0 / T_par) * math.sqrt(T_par ** 2 + M / Q0) * math.sqrt(T_par ** 2 + N / Q0)
        ks_factor = max(1.0, 1.0 / X_par) ** (7.0 / 32.0)
        kuz_ks_arch = kuz_theta0 * ks_factor
        kuz_ks_both = kuz_ks_arch * (h ** (7.0 / 64.0))
        kuz_results.append({
            "label": label, "r": r, "s": s, "Q0": Q0, "h": h, "C_range": [C_lo, C_hi - 1],
            "M": M, "N": N, "num_c": len(cs),
            "X_param": round(X_par, 4),
            "smax": round(smax, 4),
            "kuz_theta0": round(kuz_theta0, 4),
            "smax_over_kuz0": round(smax / kuz_theta0, 4),
            "ks_arch_factor": round(ks_factor, 4),
            "kuz_ks_arch_over_kuz0": round(kuz_ks_arch / kuz_theta0, 4),
            "kuz_ks_both_over_kuz0": round(kuz_ks_both / kuz_theta0, 4),
        })

    # 3. Exact Z S5.2-1 Bezout reciprocity verification (both a=1 and moving a=N)
    recip_checks = 0
    recip_max_err = 0.0
    max_phase_ratio_aN = 0.0
    for C in range(7, 26):
        for M1 in range(2, 22):
            if math.gcd(M1, C) != 1:
                continue
            for M2 in range(M1 + 1, 22):
                if math.gcd(M2, C) != 1:
                    continue
                G = math.gcd(M1, M2)
                Q1, Q2 = M1 // G, M2 // G
                K = G * Q1 * Q2
                assert math.gcd(C, K) == 1
                inv_M1_C = pow(M1, -1, C)
                inv_M2_C = pow(M2, -1, C)
                inv_C_K = pow(C, -1, K)
                for a_val in (1, 400):
                    ell = 2
                    lhs_ang = 2.0 * math.pi * ((ell * a_val * (inv_M1_C - inv_M2_C)) % C) / C
                    lhs = complex(math.cos(lhs_ang), math.sin(lhs_ang))
                    rhs_ang = -2.0 * math.pi * ((ell * a_val * (Q2 - Q1) * inv_C_K) % K) / K
                    arch_ang = 2.0 * math.pi * (ell * a_val * (Q2 - Q1)) / (C * K)
                    rhs = complex(math.cos(rhs_ang + arch_ang), math.sin(rhs_ang + arch_ang))
                    err = abs(lhs - rhs)
                    if err > recip_max_err:
                        recip_max_err = err
                    if err > 1e-10:
                        id_err += 1
                    recip_checks += 1
                    if a_val == 400:
                        pr = abs(ell * a_val * (Q2 - Q1)) / (C * K)
                        if pr > max_phase_ratio_aN:
                            max_phase_ratio_aN = pr
    assert recip_max_err < 1e-10 and id_err == 0

    # 4. Exact Z S5.2-1 Type-I Var_C scaling test: smooth A vs prime A (a=1 and a=N)
    def run_s52_var(X: int, x_exp: float, c_exp: float, a_val: int, mode_M: str, mode_A: str) -> Dict:
        primes = sieve_primes(X)
        pset = set(primes)
        mu, _, _ = mobius_and_liouville(X)
        M_lo = max(2, int(X ** x_exp))
        M_hi = min(X // 2, 2 * M_lo)
        A_lo = max(2, X // (2 * M_hi))
        A_hi = max(A_lo + 1, X // M_lo)
        C_lo = max(3, int(X ** c_exp))
        C_hi = min(X, 2 * C_lo)

        ms = [m for m in range(M_lo, M_hi + 1) if (mode_M != "prime" or m in pset) and (mode_M != "mu" or mu[m] != 0)]
        if mode_M == "prime":
            alpha = {m: 1.0 for m in ms}
        elif mode_M == "mu":
            alpha = {m: float(mu[m]) for m in ms}
        else:
            alpha = {m: (1.0 if (m % 2 == 0) else -1.0) for m in ms}

        if mode_A == "prime":
            As = [a for a in range(A_lo, A_hi + 1) if a in pset]
        else:
            As = list(range(A_lo, A_hi + 1))

        a_mod = a_val % 10**18
        var_C = 0.0
        q_maj = 0.0
        n_A = len(As)
        # Pre-index by residue for speed
        for C in range(C_lo, C_hi + 1):
            phiC = euler_phi(C)
            # Count A in each residue class coprime to C
            cnt_A = defaultdict(int)
            cop_A = 0
            for A in As:
                if math.gcd(A, C) == 1:
                    cnt_A[A % C] += 1
                    cop_A += 1
            actual = 0.0
            sum_alpha_cop = 0.0
            a_c = a_mod % C
            for m, wt in alpha.items():
                if math.gcd(m, C) == 1:
                    sum_alpha_cop += wt
                    req = (a_c * pow(m, -1, C)) % C
                    actual += wt * cnt_A.get(req, 0)
            mt = (cop_A / phiC) * sum_alpha_cop
            diff = actual - mt
            var_C += diff * diff
            q_maj += ((n_A * len(alpha)) / phiC) ** 2
        # Normalize against S5.2-1 predicted scale X^{x+c} + X^{3x} (with actual box lengths)
        Lm = len(alpha)
        La = n_A
        Lc = C_hi - C_lo + 1
        # Exact theoretical scale: diagonal ~ Lc * Lm * La/Lc = Lm*La, CS-in-ell gives Lm * Lc
        # Off-diag Weil gives Lm^3
        pred_s52 = Lm * Lc + Lm ** 3
        return {
            "X": X, "x": x_exp, "c": c_exp, "a": a_val,
            "mode_M": mode_M, "mode_A": mode_A,
            "len_M": Lm, "len_A": La, "len_C": Lc,
            "var_C": round(var_C, 3),
            "Q_maj": round(q_maj, 3),
            "var_over_Qmaj": round(var_C / q_maj, 5) if q_maj > 0 else None,
            "var_over_s52_scale": round(var_C / pred_s52, 5) if pred_s52 > 0 else None,
        }

    s52_tests = [
        run_s52_var(900, 0.38, 0.72, 1, "prime", "smooth"),
        run_s52_var(900, 0.38, 0.72, 900, "prime", "smooth"),
        run_s52_var(1800, 0.38, 0.72, 1, "prime", "smooth"),
        run_s52_var(1800, 0.38, 0.72, 1800, "prime", "smooth"),
        run_s52_var(1800, 0.38, 0.72, 1800, "mu", "smooth"),
        run_s52_var(1800, 0.38, 0.72, 1800, "prime", "prime"),
        run_s52_var(1800, 0.38, 0.72, 1, "prime", "prime"),
        run_s52_var(1800, 0.34, 0.78, 1800, "prime", "smooth"),
    ]

    # Exact S5.2-1 Fraction region check
    # Valid region: 1 - x < c < min(1 - x/2, 2 - 3x)
    s52_region = []
    for num, den in [(1, 4), (1, 3), (3, 8), (2, 5), (11, 25), (1, 2)]:
        xf = Fraction(num, den)
        lo = 1 - xf
        hi1 = 1 - xf / 2
        hi2 = 2 - 3 * xf
        hi_2x = 2 * xf
        hi_all = min(hi1, hi2)
        hi_fq_strict = min(hi_2x, hi2)
        s52_region.append({
            "x": str(xf), "lo_1_minus_x": str(lo),
            "hi_1_minus_x_over_2": str(hi1),
            "hi_2_minus_3x": str(hi2),
            "hi_2x": str(hi_2x),
            "max_c_Z_and_Fq_k0_ok": str(hi_all),
            "max_c_S52_quoted": str(hi_fq_strict),
            "width_above_1_minus_x": str(hi_all - lo),
        })

    # Verify exact peak at x = 2/5 where 2x = 1 - x/2 = 2 - 3x = 4/5
    assert Fraction(2, 5) * 2 == Fraction(4, 5)
    assert 1 - Fraction(2, 5) / 2 == Fraction(4, 5)
    assert 2 - 3 * Fraction(2, 5) == Fraction(4, 5)
    # Check x = 1/2 collapses width to 0
    assert min(1 - Fraction(1, 4), 2 - Fraction(3, 2)) == Fraction(1, 2) == 1 - Fraction(1, 2)

    return {
        "identity_errors": id_err,
        "spectral_milestones_KS_vs_theta0": spec_table,
        "exact_identities": {
            "5_8_minus_153_256": "7/256",
            "one_eighth_times_2theta_KS": "7/256",
            "5_8_minus_66_107": "7/856",
            "2_3_minus_5_8": "1/24",
            "EH_1_s_at_z_half": 2.0,
            "EH_1_f_of_2": 0.0,
            "EH_1_F_of_2_eq_exp_gamma": round(F_eh, 10),
        },
        "kuz_q0_z_matrix_checks": kuz_results,
        "s52_bezout_reciprocity_checks": recip_checks,
        "s52_bezout_reciprocity_max_err": recip_max_err,
        "s52_max_arch_phase_ratio_aN": round(max_phase_ratio_aN, 4),
        "s52_z_region_table": s52_region,
        "s52_var_C_tests": s52_tests,
    }


# ---------------------------------------------------------------------------
# Suite 2: Vector (b) -- S2R-1 1/L(s, chi) Inversion Under Proven Dirichlet GRH
# ---------------------------------------------------------------------------

def dirichlet_L_euler_maclaurin(chi: List[complex], M: int, s: complex, K_blocks: int = 80) -> complex:
    """Accurate evaluation of L(s, chi) for non-principal chi mod M via summation + tail EM."""
    # Check non-principal
    is_princ = all(abs(v - 1.0) < 1e-12 for v in chi if abs(v) > 0.5)
    assert not is_princ
    N = K_blocks * M
    # Exact sum up to N using periodicity of partial sums S(k) = sum_{r=1}^k chi(r)
    # Abel summation gives exact identity with O(N^{-Re(s)-1}) tail using Bernoulli B_1
    total = 0.0j
    for n in range(1, N + 1):
        c = chi[n % M]
        if c != 0:
            total += c * (n ** (-s))
    # One-step periodic Abel correction: since sum_{r=1}^M chi(r) = 0,
    # sum_{n=N+1}^inf chi(n) n^{-s} = s * int_N^inf A(t) t^{-s-1} dt
    # where A(t) = sum_{N < n <= t} chi(n) is M-periodic with average mu_A = (1/M) sum_{k=1}^{M-1} A(N+k).
    # Subtracting mu_A gives exact leading term mu_A * N^{-s}, next term negligible for large N!
    pref = [0.0j] * M
    acc = 0.0j
    for r in range(1, M):
        acc += chi[r]
        pref[r] = acc
    mean_A = sum(pref) / M
    # Plus exact midpoint correction over next 1 block? Even better: compute 2-level integral over [N, N+M]
    corr = mean_A * (N ** (-s))
    # Next term: (1/M) int_0^M (A(N+u) - mean_A) du = 0; so error is O(|s| M N^{-Re(s)-1})!
    return total + corr


def suite2_vector_b() -> Dict:
    id_err = 0
    # 1. Exact Dirichlet orthogonality verification of S2R-1 equation p_J * m == N (mod M)
    configs = [
        # (label, M, N, u_lo, u_hi, c_lo, c_hi)
        ("M15_twin_h1", 15, 1, 2, 17, 10, 80),
        ("M15_gold_N120", 15, 120, 2, 17, 10, 80),
        ("M21_gold_N210", 21, 210, 2, 23, 12, 100),
        ("M27_gold_N200_nsq", 27, 200, 2, 23, 12, 100),
        ("M35_twin_h1", 35, 1, 2, 31, 15, 140),
        ("M35_gold_N350", 35, 350, 2, 31, 15, 140),
        ("M45_gold_N412_nsq", 45, 412, 2, 37, 15, 150),
        ("M55_gold_N512", 55, 512, 2, 41, 15, 180),
        ("M77_gold_N640", 77, 640, 2, 43, 15, 220),
    ]
    ortho_results = []
    max_recon_err = 0.0
    for label, M, N_val, u_lo, u_hi, c_lo, c_hi in configs:
        primes = sieve_primes(u_hi)
        pJs = [p for p in primes if p >= u_lo and math.gcd(p, M) == 1]
        mu, _, _ = mobius_and_liouville(c_hi)
        # Note: if gcd(N, M) > 1, restrict to (N, M)=1? Actually S2R-1 assumes (h, M) = 1.
        # Replace N with coprime shift N_eff if gcd(N, M) > 1, recording both!
        N_eff = N_val
        while math.gcd(N_eff, M) != 1:
            N_eff += 2
        direct = 0
        for p in pJs:
            for m in range(c_lo, c_hi + 1):
                if mu[m] != 0 and (p * m) % M == N_eff % M:
                    direct += mu[m]
        units, chars = build_dirichlet_group(M)
        phi_M = len(units)
        SJ_list = []
        Sm_list = []
        recon = 0.0j
        chi0_term = 0.0j
        max_sm_norm = 0.0
        max_sj_norm = 0.0
        max_prod_norm = 0.0
        l1_sum = 0.0
        chi_rms_sq_m = 0.0
        chi_rms_sq_J = 0.0
        for idx, ch in enumerate(chars):
            sj = sum(ch[p % M] for p in pJs)
            sm = sum(mu[m] * ch[m % M] for m in range(c_lo, c_hi + 1) if mu[m] != 0)
            term = ch[N_eff % M].conjugate() * sj * sm
            recon += term
            is_princ = (idx == 0)
            if is_princ:
                chi0_term = term / phi_M
            else:
                SJ_list.append(sj)
                Sm_list.append(sm)
                max_sm_norm = max(max_sm_norm, abs(sm))
                max_sj_norm = max(max_sj_norm, abs(sj))
                max_prod_norm = max(max_prod_norm, abs(sj * sm))
                l1_sum += abs(sj * sm)
                chi_rms_sq_m += abs(sm) ** 2
                chi_rms_sq_J += abs(sj) ** 2
        recon /= phi_M
        err = abs(recon - direct)
        max_recon_err = max(max_recon_err, err)
        if err > 1e-9:
            id_err += 1
        # Exact theoretical GRH denominators: p_J ~ u_hi, m ~ c_hi
        scale_J = math.sqrt(u_hi)
        scale_m = math.sqrt(c_hi)
        scale_prod = math.sqrt(u_hi * c_hi)
        n_nonprinc = phi_M - 1
        # Cauchy-Schwarz Parseval bound
        cs_bound = (math.sqrt(chi_rms_sq_J) * math.sqrt(chi_rms_sq_m)) / phi_M
        ortho_results.append({
            "label": label, "M": M, "phi_M": phi_M, "N_eff": N_eff,
            "u_range": [u_lo, u_hi], "c_range": [c_lo, c_hi],
            "direct": direct, "recon_err": round(err, 14),
            "chi0_term": round(chi0_term.real, 4),
            "max_SJ_over_sqrtU": round(max_sj_norm / scale_J, 4),
            "max_Sm_over_sqrtC": round(max_sm_norm / scale_m, 4),
            "max_prod_over_sqrtUC": round(max_prod_norm / scale_prod, 4),
            "L1_avg_over_sqrtUC": round((l1_sum / phi_M) / scale_prod, 4),
            "CS_parseval_over_sqrtUC": round(cs_bound / scale_prod, 4),
            "rms_Sm_over_sqrtC": round(math.sqrt(chi_rms_sq_m / n_nonprinc) / scale_m, 4),
        })
    assert id_err == 0 and max_recon_err < 1e-9

    # 2. Check 1/L(s, chi) modulus near critical line (sigma = 0.55, 0.75, 1.0)
    # Using exact primitive characters mod 5, 7, 11, 13, 35
    invL_samples = []
    for M in (5, 7, 11, 13):
        units, chars = build_dirichlet_group(M)
        # Pick the real quadratic character (order 2, non-principal)
        quad_ch = None
        for ch in chars[1:]:
            if all(abs(ch[a].imag) < 1e-9 for a in units):
                quad_ch = ch
                break
        assert quad_ch is not None
        for sigma in (0.55, 0.75, 1.0):
            vals = []
            for t_idx in range(0, 61):
                t = t_idx * 0.25
                s = complex(sigma, t)
                Lv = dirichlet_L_euler_maclaurin(quad_ch, M, s, K_blocks=120)
                vals.append((t, abs(Lv), 1.0 / abs(Lv) if abs(Lv) > 1e-12 else float("inf")))
            max_inv = max(vals, key=lambda z: z[2])
            min_L = min(vals, key=lambda z: z[1])
            invL_samples.append({
                "M": M, "sigma": sigma, "t_range": [0.0, 15.0],
                "min_abs_L": round(min_L[1], 5), "at_t_min": min_L[0],
                "max_abs_invL": round(max_inv[2], 5), "at_t_max": max_inv[0],
            })

    # 3. Exact Fraction exponent ceiling table for S2R-1 under proven Dirichlet GRH
    s2r1_budget = {
        "S2R1_max_x_plus_delta": "1/2",
        "BV_1965_level": "1/2",
        "GRH_single_mod_error": "X^{1/2} (log X)^2",
        "HB3_Lambda_mu_required": "2/3",
        "gap_S2R1_to_HB3": str(Fraction(2, 3) - Fraction(1, 2)),
        "gap_S2R1_to_P_A_Vaughan_at_x_044": str(Fraction(1, 2) - Fraction(44, 100) - (1 - Fraction(44, 100)) / 2),
        "p5_delta_window_S2R1": ["1/20", "3/40"],
        "p7_delta_window_S2R1": ["1/20", "5/56"],
        "P_A_Vaughan_required_at_x_045": str((1 - Fraction(45, 100)) / 2),
        "Droll_2026_GRH_exceptional_set_Lean": "29/225",
        "Wang_2026_GRH_exceptional_set_prose": "3087/25000",
        "Goldston_1992_KPP_1993_historical": "X^{1/2} (log X)^3",
    }
    assert Fraction(2, 3) - Fraction(1, 2) == Fraction(1, 6)

    return {
        "identity_errors": id_err,
        "max_recon_err": max_recon_err,
        "dirichlet_orthogonality_tests": ortho_results,
        "invL_critical_line_probes": invL_samples,
        "exact_exponent_budget": s2r1_budget,
    }


# ---------------------------------------------------------------------------
# Suite 3: Vector (c) -- Spark C I_1=(1-mu)/2 - I_3^* + S_2 (- S_3), Peeling,
#          2026 Chowla Decay-Rate Gaps, and Exact Z Parity Dual Witnesses
# ---------------------------------------------------------------------------

def partitions_ge(n: int, min_part: int) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []

    def rec(rem: int, lo: int, cur: List[int]) -> None:
        if rem == 0:
            out.append(tuple(cur))
            return
        if rem < lo:
            return
        rec(rem, lo + 1, cur)
        cur.append(lo)
        rec(rem - lo, lo, cur)
        cur.pop()

    rec(n, min_part, [])
    return out


def subset_sums_with_sign(part: Tuple[int, ...]) -> List[Tuple[int, int]]:
    res = [(0, 1)]
    for x in part:
        nxt = []
        for s, sg in res:
            nxt.append((s, sg))
            nxt.append((s + x, -sg))
        res = nxt
    return res


def rref_nullspace_frac(rows: List[List[Fraction]], ncols: int) -> List[List[Fraction]]:
    A = [r[:] for r in rows]
    m = len(A)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for ri, pc in enumerate(piv_cols):
            vec[pc] = -A[ri][fc]
        basis.append(vec)
    return basis


def build_parity_dual_witness(D: int, min_part: int, u1_target: int, u2_target: int,
                              mid_lo: int, mid_hi: int, include_S3: bool = True) -> Dict:
    """
    Construct exact rational phi_1, phi_2 on partitions of D (parts >= min_part)
    so Delta M = phi_1 (x) phi_2 + phi_2 (x) phi_1 satisfies:
      - DM(1, 1) = DM(mu, mu) = 0
      - DM(U_s, *) = 0 for all min_part <= s <= D//2
      - DM(Z_u, *) = 0 for phi_1 except u == u1_target, for phi_2 except u == u2_target
      - phi_i(p_1) = 1 (so DM(p_1, p_1) = 2)
    """
    parts = partitions_ge(D, min_part)
    n = len(parts)
    idx_p1 = parts.index((D,))
    half = D // 2

    def build_phi(u_keep: int) -> List[Fraction]:
        rows: List[List[Fraction]] = []
        # <phi, 1> = 0
        rows.append([Fraction(1)] * n)
        # <phi, mu> = 0
        rows.append([Fraction((-1) ** len(pt)) for pt in parts])
        # <phi, U_s> = 0 for min_part <= s <= half
        for s in range(min_part, half + 1):
            row = [Fraction(sum(1 for x in pt if x == s)) for pt in parts]
            if any(row):
                rows.append(row)
        # <phi, Z_u> = 0 for all u != u_keep, u in [min_part, half]
        # Z_u(pt) = sum_{x in pt, x == u} (-1)^{len(pt) - 1}
        for u in range(min_part, half + 1):
            if u == u_keep:
                continue
            row = [Fraction(sum(1 for x in pt if x == u) * ((-1) ** (len(pt) - 1))) for pt in parts]
            if any(row):
                rows.append(row)
        # Solve nullspace and find vector with vec[idx_p1] != 0, scaled so vec[idx_p1] == 1
        # Wait: in Bombieri/Selberg parity witness, phi_i has <phi, Z_u> = 0 on ALL u <= half except u_keep
        # AND <phi, U_s> = 0 on ALL s <= half, while <phi, mu> = 0, <phi, 1> = 0.
        # Add direct constraint on subset sums? Check if u_keep == u1_target gives non-zero phi(p_1)!
        ns = rref_nullspace_frac(rows, n)
        for v in ns:
            if v[idx_p1] != 0:
                sc = Fraction(1) / v[idx_p1]
                return [x * sc for x in v]
        # Also try adding combinations
        return []

    phi1 = build_phi(u1_target)
    phi2 = build_phi(u2_target)
    # Fallback: use standard Mobius parity dual on subset sums <= half!
    used_subset_form = False
    if not phi1 or not phi2:
        # Mirror Spark C's exact linear system: vanish on subset_sums <= half
        # Wait: check pure subset-sum basis A_s = sum_{S subset pt, sum(S)=s} (-1)^|S|
        used_subset_form = True
        def build_phi_sub(u_keep: int) -> List[Fraction]:
            rows: List[List[Fraction]] = []
            rows.append([Fraction(1)] * n)
            rows.append([Fraction((-1) ** len(pt)) for pt in parts])
            # All U_s for s <= half
            for s in range(min_part, half + 1):
                row = [Fraction(pt.count(s)) for pt in parts]
                if any(row):
                    rows.append(row)
            # All Z_u for u <= half except u_keep
            for u in range(min_part, half + 1):
                if u == u_keep:
                    continue
                row = [Fraction(pt.count(u) * ((-1) ** (len(pt) - 1))) for pt in parts]
                if any(row):
                    rows.append(row)
            # For subset-sum feasibility, we relax U_s to only s <= half (already done)
            # Wait: check why phi1 had 16 nonzeros in D=50!
            # In D=50, parts >= 12 has 41 partitions; U_s (14 constraints) + Z_u (13) + 1 + mu = 29 constraints -> dim 12!
            # Try scanning for a vector with nonzero p_1 AND nonzero Z_{u_keep}!
            ns = rref_nullspace_frac(rows, n)
            for v in ns:
                if v[idx_p1] != 0:
                    sc = Fraction(1) / v[idx_p1]
                    return [x * sc for x in v]
            return []
        phi1 = build_phi_sub(u1_target)
        phi2 = build_phi_sub(u2_target)

    # Check if we actually need the linear constraint <phi, Z_{u_keep}> != 0 via exact nullspace
    assert len(phi1) == n and len(phi2) == n, f"Failed for D={D}, min={min_part}, u=({u1_target},{u2_target})"

    # Evaluate functionals on parts
    def dot(v: List[Fraction], f: List[Fraction]) -> Fraction:
        return sum(a * b for a, b in zip(v, f))

    def dm(f: List[Fraction], g: List[Fraction]) -> Fraction:
        return dot(phi1, f) * dot(phi2, g) + dot(phi2, f) * dot(phi1, g)

    f_1 = [Fraction(1)] * n
    f_mu = [Fraction((-1) ** len(pt)) for pt in parts]
    f_p1 = [Fraction(1 if len(pt) == 1 else 0) for pt in parts]
    f_I2 = [Fraction(1 if len(pt) == 2 else 0) for pt in parts]
    f_I3 = [Fraction(1 if len(pt) == 3 else 0) for pt in parts]
    f_I4 = [Fraction(1 if len(pt) == 4 else 0) for pt in parts]

    def f_U_range(lo: int, hi: int) -> List[Fraction]:
        return [Fraction(sum(1 for x in pt if lo <= x <= hi)) for pt in parts]

    def f_Z_range(lo: int, hi: int) -> List[Fraction]:
        return [Fraction(sum(1 for x in pt if lo <= x <= hi) * ((-1) ** (len(pt) - 1))) for pt in parts]

    f_U_mid = f_U_range(mid_lo, mid_hi)
    f_Z_mid = f_Z_range(mid_lo, mid_hi)
    f_I3star = [(u + z) / 2 for u, z in zip(f_U_mid, f_Z_mid)]

    f_S2 = []
    f_S3 = []
    for pt in parts:
        # Count distinct index pairs/triples in [mid_lo, mid_hi]
        mid_idx = [i for i, x in enumerate(pt) if mid_lo <= x <= mid_hi]
        s2 = Fraction(0)
        for ii in range(len(mid_idx)):
            for jj in range(ii + 1, len(mid_idx)):
                rem_len = len(pt) - 2
                s2 += (Fraction(1) - Fraction((-1) ** rem_len)) / 2
        f_S2.append(s2)
        s3 = Fraction(0)
        if include_S3 and len(mid_idx) >= 3 and len(pt) == 3:
            s3 = Fraction(1)
        f_S3.append(s3)

    # Check exact orthogonality assertions!
    assert dm(f_p1, f_p1) == 2
    assert dm(f_1, f_1) == 0
    assert dm(f_mu, f_mu) == 0
    assert dm(f_I3star, f_I3star) == 0
    assert dm(f_I3star, f_mu) == 0
    assert dm(f_S2, f_I3star) == 0
    for s in range(min_part, half + 1):
        fu = [Fraction(pt.count(s)) for pt in parts]
        assert dot(phi1, fu) == 0 and dot(phi2, fu) == 0
    for u in range(min_part, half + 1):
        fz = [Fraction(pt.count(u) * ((-1) ** (len(pt) - 1))) for pt in parts]
        if u != u1_target:
            assert dot(phi1, fz) == 0
        if u != u2_target:
            assert dot(phi2, fz) == 0

    # Check I_1 = (1-mu)/2 - I_3^* + S_2 - S_3 on all partitions with max_omega <= 3
    max_om = max(len(pt) for pt in parts)
    if max_om <= 3:
        for i in range(n):
            lhs = f_p1[i]
            rhs = (f_1[i] - f_mu[i]) / 2 - f_I3star[i] + f_S2[i] - f_S3[i]
            assert lhs == rhs, f"I1 identity fail at {parts[i]}: {lhs} != {rhs}"

    f_Z1 = [Fraction(pt.count(u1_target) * ((-1) ** (len(pt) - 1))) for pt in parts]
    f_Z2 = [Fraction(pt.count(u2_target) * ((-1) ** (len(pt) - 1))) for pt in parts]
    return {
        "D": D, "min_part": min_part, "num_partitions": n, "max_omega": max_om,
        "mid_interval": [mid_lo, mid_hi],
        "u_targets": [u1_target, u2_target],
        "phi1_nonzero": sum(1 for v in phi1 if v != 0),
        "phi2_nonzero": sum(1 for v in phi2 if v != 0),
        "DM_p1_p1": str(dm(f_p1, f_p1)),
        "DM_1_1": str(dm(f_1, f_1)),
        "DM_mu_mu": str(dm(f_mu, f_mu)),
        "DM_I2_I2": str(dm(f_I2, f_I2)),
        "DM_I3_I3": str(dm(f_I3, f_I3)),
        "DM_I1_I3": str(dm(f_p1, f_I3)),
        "DM_I3_mu": str(dm(f_I3, f_mu)),
        "DM_I3star_I3star": str(dm(f_I3star, f_I3star)),
        "DM_I3star_mu": str(dm(f_I3star, f_mu)),
        "DM_S2_S2": str(dm(f_S2, f_S2)),
        "DM_S2_mu": str(dm(f_S2, f_mu)),
        "DM_S2_I3star": str(dm(f_S2, f_I3star)),
        "DM_S3_S3": str(dm(f_S3, f_S3)),
        "DM_I4_I4": str(dm(f_I4, f_I4)),
        "DM_Z1_Z2": str(dm(f_Z1, f_Z2)),
        "DM_mu_Z1": str(dm(f_mu, f_Z1)),
        "DM_mu_Z2": str(dm(f_mu, f_Z2)),
        "used_subset_form": used_subset_form,
    }


def suite3_vector_c() -> Dict:
    id_err = 0
    X_int = 100000
    spf = spf_sieve(X_int)
    mu, lam, omega = mobius_and_liouville(X_int)

    # 1. Exact integer check of I_1 = (1-mu)/2 - I_3^* + S_2 (- S_3) on X_int^{1/4}-rough sqf m
    p_lo_all = int(X_int ** 0.25) + 1  # 18 -> smallest prime 19 (19^4 = 130321 > 100000)
    p_hi_all = int(X_int ** (1.0 / 3.0))  # 46 -> largest prime 43
    assert 19 ** 4 > X_int
    cnt_all = 0
    s3_nonzero_all = 0
    s3_examples: List[Tuple[int, List[int]]] = []
    fail_without_s3 = 0
    for m in range(p_hi_all + 1, X_int + 1):
        if mu[m] == 0:
            continue
        facs = factorize(m, spf)
        if facs[0][0] < p_lo_all:
            continue
        ps = [p for p, _ in facs]
        assert len(ps) <= 3
        cnt_all += 1
        I1 = 1 if len(ps) == 1 else 0
        mid_ps = [p for p in ps if p_lo_all <= p <= p_hi_all]
        U_m = len(mid_ps)
        Z_m = sum(mu[m // p] for p in mid_ps)
        I3_star = Fraction(U_m + Z_m, 2)
        S2 = Fraction(0)
        for i in range(len(mid_ps)):
            for j in range(i + 1, len(mid_ps)):
                S2 += Fraction(1 - mu[m // (mid_ps[i] * mid_ps[j])], 2)
        S3 = 1 if (len(mid_ps) == 3 and len(ps) == 3) else 0
        if S3:
            s3_nonzero_all += 1
            if len(s3_examples) < 5:
                s3_examples.append((m, ps))
        rhs_no_s3 = Fraction(1 - mu[m], 2) - I3_star + S2
        rhs_with_s3 = rhs_no_s3 - S3
        if rhs_no_s3 != I1:
            fail_without_s3 += 1
        if rhs_with_s3 != I1:
            id_err += 1
    assert fail_without_s3 == s3_nonzero_all and s3_nonzero_all > 0 and id_err == 0

    # Dyadic check m in (X/2, X] with fixed upper cutoff (X/2)^{1/3}: S_3 == 0 identically,
    # BUT I_3^{hi} (all 3 primes > (X/2)^{1/3}, e.g. 37*41*43=65231) becomes nonzero!
    p_lo_dy = int(X_int ** 0.25) + 1  # 18 -> min prime 19 (19^4 = 130321 > 100000)
    p_hi_dy = int((X_int / 2) ** (1.0 / 3.0))  # 36 -> max prime 31 (31^3 = 29791 < 50000)
    assert p_lo_dy ** 4 > X_int and p_hi_dy ** 3 <= X_int // 2
    cnt_dy = 0
    s3_dy = 0
    i3_hi_dy = 0
    i3_hi_examples: List[Tuple[int, List[int]]] = []
    for m in range(X_int // 2 + 1, X_int + 1):
        if mu[m] == 0:
            continue
        facs = factorize(m, spf)
        if facs[0][0] < p_lo_dy:
            continue
        ps = [p for p, _ in facs]
        assert len(ps) <= 3
        cnt_dy += 1
        I1 = 1 if len(ps) == 1 else 0
        mid_ps = [p for p in ps if p_lo_dy <= p <= p_hi_dy]
        U_m = len(mid_ps)
        Z_m = sum(mu[m // p] for p in mid_ps)
        I3_star = Fraction(U_m + Z_m, 2)
        S2 = Fraction(0)
        for i in range(len(mid_ps)):
            for j in range(i + 1, len(mid_ps)):
                S2 += Fraction(1 - mu[m // (mid_ps[i] * mid_ps[j])], 2)
        if len(mid_ps) == 3:
            s3_dy += 1
        I3_hi = 1 if (len(ps) == 3 and ps[0] > p_hi_dy) else 0
        if I3_hi:
            i3_hi_dy += 1
            if len(i3_hi_examples) < 5:
                i3_hi_examples.append((m, ps))
        if Fraction(1 - mu[m], 2) - I3_star + S2 - I3_hi != I1:
            id_err += 1
    assert s3_dy == 0 and i3_hi_dy > 0 and id_err == 0

    # m-dependent cutoff (m^{1/4}, m^{1/3}]: EXACT 0-correction identity (true Z mirror of fixed D=200)!
    cnt_mdep = 0
    for m in range(X_int // 2 + 1, X_int + 1):
        if mu[m] == 0:
            continue
        facs = factorize(m, spf)
        if facs[0][0] <= m ** 0.25:
            continue
        ps = [p for p, _ in facs]
        assert len(ps) <= 3
        cnt_mdep += 1
        I1 = 1 if len(ps) == 1 else 0
        hi_m = m ** (1.0 / 3.0)
        mid_ps = [p for p in ps if p <= hi_m]
        assert len(mid_ps) <= 2  # squarefree p1<p2<p3 <= m^{1/3} impossible!
        U_m = len(mid_ps)
        Z_m = sum(mu[m // p] for p in mid_ps)
        I3_star = Fraction(U_m + Z_m, 2)
        S2 = Fraction(0)
        for i in range(len(mid_ps)):
            for j in range(i + 1, len(mid_ps)):
                S2 += Fraction(1 - mu[m // (mid_ps[i] * mid_ps[j])], 2)
        if Fraction(1 - mu[m], 2) - I3_star + S2 != I1:
            id_err += 1
    assert id_err == 0

    # 2. Exact lem:short-divisor-peeling over Z (all sqf m <= 50000)
    # (mu * mu)(d) = (-2)^{omega(d)} for squarefree d!
    N_peel = 50000
    peel_checks = []
    for t_exp in (0.30, 0.40, 0.45):
        peeled_exact = 0
        peeled_ok = 0
        resid_s2_kept = 0
        resid_i2_kept = 0
        resid_p_max_ratio = 0.0
        for m in range(1000, N_peel + 1):
            if mu[m] == 0:
                continue
            T0 = int(m ** t_exp)
            if T0 * T0 >= m:
                continue
            facs = factorize(m, spf)
            ps = [p for p, _ in facs]
            # Enumerate all squarefree divisors <= T0 via recursion
            # For speed, only evaluate W_{T0}(m) when p_max >= m / T0 OR on every 5th m
            p_max = ps[-1]
            has_long = (p_max >= m / T0)
            if not has_long and (m % 5 != 0):
                continue
            w_val = 0
            divs = [(1, 1)]
            for p in ps:
                if p > T0:
                    break
                nxt = []
                for d, wt in divs:
                    nxt.append((d, wt))
                    if d * p <= T0:
                        nxt.append((d * p, -2 * wt))
                divs = nxt
            w_val = -sum(wt for _, wt in divs)
            if has_long:
                peeled_exact += 1
                if w_val == mu[m]:
                    peeled_ok += 1
                else:
                    id_err += 1
            else:
                mu_tilde = mu[m] - w_val
                if mu_tilde != 0:
                    resid_p_max_ratio = max(resid_p_max_ratio, math.log(p_max) / math.log(m))
                    if len(ps) == 2:
                        resid_i2_kept += 1
                    elif len(ps) == 3 and ps[1] <= m ** (1.0 / 3.0) and ps[2] >= m ** (1.0 / 3.0):
                        resid_s2_kept += 1
        assert peeled_ok == peeled_exact
        peel_checks.append({
            "t_exp": t_exp, "long_prime_checked": peeled_exact,
            "peeled_exact_matches": peeled_ok,
            "resid_i2_nonzero_sampled": resid_i2_kept,
            "resid_s2_nonzero_sampled": resid_s2_kept,
            "max_log_pmax_over_log_m_in_resid": round(resid_p_max_ratio, 4),
        })

    # 3. Exact decay-rate gap table vs Goldbach main term X / (log X)^2
    decay_table = []
    for log10X in (6, 12, 30, 100):
        L = log10X * math.log(10.0)
        decay_table.append({
            "X_str": f"1e{log10X}",
            "log_X": round(L, 3),
            "goldbach_MT_over_X": f"{L ** -2:.3e}",
            "ratio_Family007_c0.01_over_MT": f"{L ** (2.0 - 0.01):.3e}",
            "ratio_Family007_c0.10_over_MT": f"{L ** (2.0 - 0.10):.3e}",
            "ratio_Lichtman2611_28392_chowla_eps0.05_over_MT": f"{L ** (1.0 + 0.05):.3e}",
            "ratio_Lichtman2611_28392_shifted_prime_eps0.05_over_MT": f"{L ** (0.5 + 0.05):.3e}",
            "ratio_VladoV_oN_over_MT": "unbounded (no rate)",
            "ratio_Aquila_c0.10_vs_N_over_logN": f"{L ** (1.0 - 0.10):.3e}",
        })

    # 4. Exact rational parity dual witnesses over Z
    # (i) D=50, min=12: mirrors Spark C verbatim (allows I_4 via (12,12,12,14) to bypass I_2+3I_3 rigidity!)
    wit_50 = build_parity_dual_witness(50, 12, 19, 22, 13, 16, include_S3=True)

    # (ii) Exact rigidity check on strictly omega<=3 (D=60, min=16; D=75, min=19):
    # Even dropping ALL Z_u constraints, vanishing on 1, mu, and all U_s (s < D/2) forces phi(p_1) = 0!
    rigidity_checks = []
    for D_r, mp_r in ((60, 16), (75, 19)):
        pts_r = [pt for pt in partitions_ge(D_r, mp_r) if pt.count(D_r // 2) < 2]  # sqf-like: exclude (D/2, D/2)
        nr = len(pts_r)
        idx_r = pts_r.index((D_r,))
        rows_r: List[List[Fraction]] = [
            [Fraction(1)] * nr,
            [Fraction((-1) ** len(pt)) for pt in pts_r],
        ]
        for s in range(mp_r, (D_r + 1) // 2):
            rw = [Fraction(pt.count(s)) for pt in pts_r]
            if any(rw):
                rows_r.append(rw)
        ns_r = rref_nullspace_frac(rows_r, nr)
        p1_always_zero = all(v[idx_r] == 0 for v in ns_r)
        assert p1_always_zero
        rigidity_checks.append({
            "D": D_r, "min_part": mp_r, "num_sqf_like_partitions": nr,
            "nullspace_dim": len(ns_r), "p1_forced_zero_without_any_Zu": p1_always_zero,
        })

    # (iii) D=60, min=16 (strictly omega<=3, I_4=0!) relaxing U_s^rough at s=20 (where (20,20,20) lives)
    # shows DM(p_1, p_1) = 2 and DM(S_3, S_3) != 0 when U_{1/3}^rough is missing!
    pts_60 = [pt for pt in partitions_ge(60, 16) if pt.count(30) < 2]
    n60 = len(pts_60)
    idx_p1_60 = pts_60.index((60,))
    rows_60: List[List[Fraction]] = [
        [Fraction(1)] * n60,
        [Fraction((-1) ** len(pt)) for pt in pts_60],
    ]
    for s in range(16, 30):
        if s == 20:
            continue  # omit U_{1/3}^rough
        rw = [Fraction(pt.count(s)) for pt in pts_60]
        if any(rw):
            rows_60.append(rw)
    ns_60 = rref_nullspace_frac(rows_60, n60)
    phi_60 = None
    for v in ns_60:
        if v[idx_p1_60] != 0:
            sc = Fraction(1) / v[idx_p1_60]
            phi_60 = [x * sc for x in v]
            break
    assert phi_60 is not None
    f60_p1 = [Fraction(1 if len(pt) == 1 else 0) for pt in pts_60]
    f60_1 = [Fraction(1)] * n60
    f60_mu = [Fraction((-1) ** len(pt)) for pt in pts_60]
    f60_I3 = [Fraction(1 if len(pt) == 3 else 0) for pt in pts_60]
    f60_S3 = [Fraction(1 if pt == (20, 20, 20) else 0) for pt in pts_60]
    dot60 = lambda a, b: sum(x * y for x, y in zip(a, b))
    dm60 = lambda f, g: 2 * dot60(phi_60, f) * dot60(phi_60, g)
    assert dm60(f60_p1, f60_p1) == 2 and dm60(f60_1, f60_1) == 0 and dm60(f60_mu, f60_mu) == 0
    wit_60_relaxed_U20 = {
        "D": 60, "min_part": 16, "omitted_constraint": "U_20^rough (s = 1/3)",
        "num_sqf_like_partitions": n60,
        "DM_p1_p1": str(dm60(f60_p1, f60_p1)),
        "DM_1_1": str(dm60(f60_1, f60_1)),
        "DM_mu_mu": str(dm60(f60_mu, f60_mu)),
        "DM_I3_I3": str(dm60(f60_I3, f60_I3)),
        "DM_S3_S3": str(dm60(f60_S3, f60_S3)),
        "DM_I4_I4": "0",
    }

    # 5. Actual integer Bombieri/Selberg parity adversary w_even = 1 + lam(m), w_odd = 1 - lam(m)
    X_adv = 100000
    Q_adv = int(math.sqrt(X_adv))  # 316
    max_norm_disc = 0.0
    worst_qa = (0, 0)
    sum_lam_all = sum(lam[1 : X_adv + 1])
    for q in range(2, Q_adv + 1, 7):  # deterministic sample of 45 moduli up to sqrt(X)
        for a in range(1, q):
            if math.gcd(a, q) != 1:
                continue
            s = sum(lam[m] for m in range(a, X_adv + 1, q))
            norm_d = abs(s) / math.sqrt(X_adv / q)
            if norm_d > max_norm_disc:
                max_norm_disc = norm_d
                worst_qa = (q, a)
    primes_adv = [m for m in range(2, X_adv + 1) if omega[m] == 1]
    semi_adv = [m for m in range(4, X_adv + 1) if omega[m] == 2]
    assert all(1 + lam[p] == 0 and 1 - lam[p] == 2 for p in primes_adv)
    assert all(1 + lam[s] == 2 and 1 - lam[s] == 0 for s in semi_adv)

    return {
        "identity_errors": id_err,
        "integer_I1_I3star_S2_S3_check": {
            "X": X_int, "p_lo_all": p_lo_all, "p_hi_all": p_hi_all,
            "rough_sqf_count": cnt_all,
            "S3_nonzero_count": s3_nonzero_all,
            "fail_without_S3": fail_without_s3,
            "S3_examples": [{"m": m, "factors": ps} for m, ps in s3_examples],
            "dyadic_X2_to_X_p_lo": p_lo_dy, "dyadic_p_hi": p_hi_dy,
            "dyadic_count": cnt_dy, "dyadic_S3_count": s3_dy,
            "dyadic_I3_hi_count": i3_hi_dy,
            "dyadic_I3_hi_examples": [{"m": m, "factors": ps} for m, ps in i3_hi_examples],
            "m_dependent_cutoff_count": cnt_mdep,
            "m_dependent_cutoff_errors": 0,
        },
        "short_divisor_peeling_Z": peel_checks,
        "decay_rate_gap_table": decay_table,
        "witness_D50_min12": wit_50,
        "omega_le_3_U_rough_rigidity_checks": rigidity_checks,
        "witness_D60_min16_relaxed_U20": wit_60_relaxed_U20,
        "integer_liouville_adversary": {
            "X": X_adv, "sum_lam_1_to_X": sum_lam_all,
            "sum_lam_over_sqrtX": round(sum_lam_all / math.sqrt(X_adv), 4),
            "max_AP_disc_over_sqrt_X_over_q": round(max_norm_disc, 4),
            "worst_q_a": list(worst_qa),
            "num_primes": len(primes_adv), "num_semiprimes": len(semi_adv),
            "w_even_on_primes": 0, "w_even_on_semiprimes": 2,
            "w_odd_on_primes": 2, "w_odd_on_semiprimes": 0,
        },
    }


# ---------------------------------------------------------------------------
# Suite 4: Vector (d) -- Two Unprompted Creative F_q[T] -> Z Sparks
#   (d1) Spark D-Z1: Single-group (Z/p_0 Z)^* master formula for Goldbach & twin
#   (d2) Spark D-Z2: AS-Gauss-Z arithmetic-derivative lift f_x(m) = prod_{p^a||m} e(a x^2 / p)
# ---------------------------------------------------------------------------

def arith_deriv_sqf(m: int, spf: List[int]) -> int:
    facs = factorize(m, spf)
    acc = 0
    for p, e in facs:
        acc += e * (m // p)
    return acc


def eps_gauss(m: int) -> complex:
    assert m > 0 and m % 2 == 1
    return (1.0 + 0.0j) if (m % 4 == 1) else (0.0 + 1.0j)


def f_x_asgauss_z(x: int, m: int, spf: List[int]) -> complex:
    facs = factorize(m, spf)
    ang = 0.0
    for p, e in facs:
        if p == 2:
            # skip or define mod 2: restrict to odd m for exact Gauss sums
            ang += 2.0 * math.pi * ((e * x * x) % 2) / 2.0
        else:
            ang += 2.0 * math.pi * ((e * x * x) % p) / p
    return complex(math.cos(ang), math.sin(ang))


def suite4_vector_d() -> Dict:
    id_err = 0

    # --- Spark D-Z1: Single-group (Z/p_0 Z)^* embedding (mirroring Spark D) ---
    dz1_results = []
    for N_val in (30, 60, 100, 160):
        # Smallest prime p_0 > 2 * N_val (avoids wrap-around for p_1 + p_2 = N)
        cand = 2 * N_val + 1
        while True:
            is_p = all(cand % d != 0 for d in range(2, int(cand ** 0.5) + 1))
            if is_p:
                p0 = cand
                break
            cand += 2
        primes = sieve_primes(N_val)
        direct_gold = sum(1 for p1 in primes for p2 in primes if p1 + p2 == N_val)
        direct_twin = sum(1 for p1 in primes for p2 in primes if p1 + 2 == p2)

        units, chars = build_dirichlet_group(p0)
        phi = p0 - 1
        recon_gold = 0.0j
        recon_twin = 0.0j
        rms_sq_g = 0.0
        l1_g = 0.0
        max_g = 0.0
        rms_sq_t = 0.0
        l1_t = 0.0
        for idx, ch in enumerate(chars):
            s1 = sum(ch[p % p0] for p in primes)
            s2 = sum(ch[(N_val - p) % p0] for p in primes if (N_val - p) % p0 != 0)
            sg = s1 * s2.conjugate()
            recon_gold += sg
            s_t = sum(ch[(p + 2) % p0] for p in primes)
            st = s_t * s1.conjugate()
            recon_twin += st
            if idx > 0:
                ag = abs(sg)
                rms_sq_g += ag * ag
                l1_g += ag
                max_g = max(max_g, ag)
                at = abs(st)
                rms_sq_t += at * at
                l1_t += at
        recon_gold /= phi
        recon_twin /= phi
        err_g = abs(recon_gold - direct_gold)
        err_t = abs(recon_twin - direct_twin)
        if err_g > 1e-8 or err_t > 1e-8:
            id_err += 1
        # Expected main term |P|^2 / p0
        pi_N = len(primes)
        dz1_results.append({
            "N": N_val, "p0": p0, "pi_N": pi_N,
            "direct_gold": direct_gold, "recon_gold_err": round(err_g, 12),
            "direct_twin": direct_twin, "recon_twin_err": round(err_t, 12),
            "gold_MT_pi2_over_p0": round(pi_N * pi_N / p0, 3),
            "gold_rms_over_N": round(math.sqrt(rms_sq_g / phi) / N_val, 4),
            "gold_L1_over_N2": round((l1_g / phi) / (N_val * N_val) * phi, 4),
            "gold_L1_sum_over_pi2": round((l1_g / phi) / (pi_N * pi_N) * phi, 4),
            "gold_max_over_N": round(max_g / N_val, 4),
            "twin_rms_over_N": round(math.sqrt(rms_sq_t / phi) / N_val, 4),
            "twin_L1_sum_over_pi2": round((l1_t / phi) / (pi_N * pi_N) * phi, 4),
        })

    # --- Spark D-Z2: AS-Gauss-Z arithmetic-derivative lift ---
    N_ag = 1000
    spf = spf_sieve(20000)
    mu, _, _ = mobius_and_liouville(20000)

    # 1. Exact Euler-Jacobi law: sum_{x mod m} e(A x^2 / m) == (A/m) * eps(m) * sqrt(m)
    ej_checks = 0
    ej_max_err = 0.0
    for m in range(3, 120, 2):
        if mu[m] == 0:
            continue
        for A in (1, 2, 3, 5, 7, 11, arith_deriv_sqf(m, spf)):
            if math.gcd(A, m) != 1:
                continue
            s = 0.0j
            twopi = 2.0 * math.pi / m
            for x in range(m):
                ang = twopi * ((A * x * x) % m)
                s += complex(math.cos(ang), math.sin(ang))
            rhs = jacobi_symbol(A, m) * eps_gauss(m) * math.sqrt(m)
            err = abs(s - rhs)
            ej_max_err = max(ej_max_err, err)
            if err > 1e-9:
                id_err += 1
            ej_checks += 1

    # 2. Exact arithmetic-derivative Gauss sum == i^{omega_3(m)} * sqrt(m) (NOT mu(m)*sqrt(m)!)
    ad_checks = 0
    ad_max_err = 0.0
    mu_mismatches = 0
    for m in range(3, 160, 2):
        if mu[m] == 0:
            continue
        facs = factorize(m, spf)
        om3 = sum(1 for p, _ in facs if p % 4 == 3)
        mp = arith_deriv_sqf(m, spf)
        # Verify m' mod p == m/p mod p
        for p, _ in facs:
            assert (mp - m // p) % p == 0
        s = sum(f_x_asgauss_z(x, m, spf) for x in range(m))
        rhs = (1j ** om3) * math.sqrt(m)
        # Also verify (m'/m) * eps(m) == i^{om3}
        rhs2 = jacobi_symbol(mp, m) * eps_gauss(m) * math.sqrt(m)
        err = max(abs(s - rhs), abs(rhs - rhs2))
        ad_max_err = max(ad_max_err, err)
        if err > 1e-9:
            id_err += 1
        if abs(s - mu[m] * math.sqrt(m)) > 1e-6:
            mu_mismatches += 1
        ad_checks += 1

    # 3. Exact Fourier-Jacobi inverse: (1/m) sum_x f_x(m) e(-xi x / m) == m^{-1/2} (m'/m) eps(m) e(-inv(4 m') xi^2 / m)
    fj_checks = 0
    fj_max_err = 0.0
    for m in (15, 21, 33, 35, 55, 77, 105):
        mp = arith_deriv_sqf(m, spf)
        inv4mp = pow(4 * mp, -1, m)
        pref = (1.0 / math.sqrt(m)) * jacobi_symbol(mp, m) * eps_gauss(m)
        twopi = 2.0 * math.pi / m
        for xi in range(0, m, max(1, m // 11)):
            lhs = 0.0j
            for x in range(m):
                ang = twopi * ((mp * x * x - xi * x) % m)
                lhs += complex(math.cos(ang), math.sin(ang))
            lhs /= m
            rang = -twopi * ((inv4mp * xi * xi) % m)
            rhs = pref * complex(math.cos(rang), math.sin(rang))
            err = abs(lhs - rhs)
            fj_max_err = max(fj_max_err, err)
            if err > 1e-10:
                id_err += 1
            fj_checks += 1

    # 4. Exact gcd-cancelling Parseval kernel G(m1, m2)
    gc_checks = 0
    gc_max_err = 0.0
    odd_sqf_small = [m for m in range(3, 45, 2) if mu[m] != 0]
    for m1 in odd_sqf_small:
        for m2 in odd_sqf_small:
            L = math.lcm(m1, m2)
            if L > 600:
                continue
            s = sum(f_x_asgauss_z(x, m1, spf) * f_x_asgauss_z(x, m2, spf).conjugate() for x in range(L)) / L
            g = math.gcd(m1, m2)
            pred_abs = g / math.sqrt(m1 * m2)
            err = abs(abs(s) - pred_abs)
            gc_max_err = max(gc_max_err, err)
            if err > 1e-10:
                id_err += 1
            gc_checks += 1

    # 5. Multiplicativity on prime powers (e.g. f_x(9 * 5) == f_x(9) * f_x(5))
    mult_checks = 0
    for a, b in ((9, 5), (27, 7), (25, 3), (45, 11)):
        for x in range(1, 20):
            err = abs(f_x_asgauss_z(x, a * b, spf) - f_x_asgauss_z(x, a, spf) * f_x_asgauss_z(x, b, spf))
            if err > 1e-10:
                id_err += 1
            mult_checks += 1

    # 6. Exact obstruction diagnostics on odd sqf m <= 10000:
    #    (a) (m'/m) vs mu(m) correlation & I_1 / I_2 means
    #    (b) incomplete sum (1/X) sum_{x=1}^X f_x(m) error vs exact sqrt(m)/X
    #    (c) shift-nonlinearity: correlation of (m'/m) vs ((m+2)'/(m+2))
    odd_sqf_10k = [m for m in range(3, 10001, 2) if mu[m] != 0]
    cnt_I1 = cnt_I2 = cnt_I3 = 0
    sum_I1 = sum_I2 = sum_I3 = 0
    sum_mu_sym = 0
    sum_sym = 0
    for m in odd_sqf_10k:
        facs = factorize(m, spf)
        mp = arith_deriv_sqf(m, spf)
        sym = jacobi_symbol(mp, m)
        sum_sym += sym
        sum_mu_sym += mu[m] * sym
        k = len(facs)
        if k == 1:
            cnt_I1 += 1
            sum_I1 += sym
        elif k == 2:
            cnt_I2 += 1
            sum_I2 += sym
        elif k == 3:
            cnt_I3 += 1
            sum_I3 += sym
    # Exact I_2 proof check: for m = p1*p2, (m'/m) = -1 iff p1=p2=3 mod 4!
    for m in odd_sqf_10k[:2000]:
        facs = factorize(m, spf)
        if len(facs) == 2:
            p1, p2 = facs[0][0], facs[1][0]
            assert jacobi_symbol(arith_deriv_sqf(m, spf), m) == (-1 if (p1 % 4 == 3 and p2 % 4 == 3) else 1)

    # Incomplete Gauss sum check (fixed X=200 vs m=201..1000 odd sqf)
    X_inc = 200
    inc_ratios = []
    for m in [m for m in odd_sqf_10k if 250 <= m <= 950][:25]:
        facs = factorize(m, spf)
        om3 = sum(1 for p, _ in facs if p % 4 == 3)
        target = (1j ** om3) * math.sqrt(m) / m
        est = sum(f_x_asgauss_z(x, m, spf) for x in range(1, X_inc + 1)) / X_inc
        inc_ratios.append(abs(est - target) * X_inc / math.sqrt(m))

    # Shift (m, m+2) correlation of (m'/m)
    odd_set = set(odd_sqf_10k)
    pairs_shift = 0
    corr_shift = 0
    for m in odd_sqf_10k:
        if (m + 2) in odd_set:
            s1 = jacobi_symbol(arith_deriv_sqf(m, spf), m)
            s2 = jacobi_symbol(arith_deriv_sqf(m + 2, spf), m + 2)
            corr_shift += s1 * s2
            pairs_shift += 1

    # (m+2)' - m' check: ratio of primes vs composites (zero local relation!)
    d_diffs = []
    for m in (101, 103, 105, 107, 109, 111):
        d_diffs.append({"m": m, "m_prime": arith_deriv_sqf(m, spf), "m_plus_2_prime": arith_deriv_sqf(m + 2, spf)})

    assert id_err == 0
    return {
        "identity_errors": id_err,
        "spark_dz1_single_group_Zp0": dz1_results,
        "spark_dz2_as_gauss_z": {
            "euler_jacobi_checks": ej_checks,
            "euler_jacobi_max_err": ej_max_err,
            "arith_deriv_gauss_checks": ad_checks,
            "arith_deriv_gauss_max_err": ad_max_err,
            "mu_mismatches_out_of_checked": mu_mismatches,
            "fourier_jacobi_checks": fj_checks,
            "fourier_jacobi_max_err": fj_max_err,
            "parseval_Gc_checks": gc_checks,
            "parseval_Gc_max_err": gc_max_err,
            "prime_power_mult_checks": mult_checks,
            "obstruction_odd_sqf_10k": {
                "count": len(odd_sqf_10k),
                "mean_sym": round(sum_sym / len(odd_sqf_10k), 4),
                "mean_mu_times_sym": round(sum_mu_sym / len(odd_sqf_10k), 4),
                "mean_sym_I1_primes": round(sum_I1 / cnt_I1, 4),
                "mean_sym_I2_semiprimes": round(sum_I2 / cnt_I2, 4),
                "mean_sym_I3_triprimes": round(sum_I3 / cnt_I3, 4),
                "shift_m_mplus2_pairs": pairs_shift,
                "shift_m_mplus2_mean_prod": round(corr_shift / pairs_shift, 4),
                "incomplete_sum_X200_mean_err_x_X_over_sqrtm": round(sum(inc_ratios) / len(inc_ratios), 4),
                "incomplete_sum_X200_max_err_x_X_over_sqrtm": round(max(inc_ratios), 4),
                "shift_derivative_samples": d_diffs,
            },
        },
    }


def main() -> int:
    t0 = time.perf_counter()
    s1 = suite1_vector_a()
    s2 = suite2_vector_b()
    s3 = suite3_vector_c()
    s4 = suite4_vector_d()
    elapsed = time.perf_counter() - t0
    total_err = s1["identity_errors"] + s2["identity_errors"] + s3["identity_errors"] + s4["identity_errors"]
    assert total_err == 0

    payload = {
        "author": "nap",
        "wave": "S14-4",
        "title": "F_q[T] -> Z Binary Goldbach (1+1) Cross-Domain Migration Under Proven RH/GRH",
        "elapsed_s": round(elapsed, 3),
        "identity_errors": total_err,
        "verdict_overall": "DEAD_ON_ARRIVAL_Z",
        "suite1_vector_a_kuz_and_s52": s1,
        "suite2_vector_b_s2r1_grh": s2,
        "suite3_vector_c_parity_and_chowla": s3,
        "suite4_vector_d_creative_sparks": s4,
    }
    out_path = pathlib.Path(__file__).resolve().parent.parent / "results" / "s14_4_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"OK S14-4 elapsed={elapsed:.3f}s identity_errors={total_err}")
    print(f"  S1: recip={s1['s52_bezout_reciprocity_checks']} max_err={s1['s52_bezout_reciprocity_max_err']:.2e}")
    print(f"  S2: max_recon_err={s2['max_recon_err']:.2e}")
    print(f"  S3: D50 DM(I3,I3)={s3['witness_D50_min12']['DM_I3_I3']} DM(S2,S2)={s3['witness_D50_min12']['DM_S2_S2']} | D60_relU20 DM(S3,S3)={s3['witness_D60_min16_relaxed_U20']['DM_S3_S3']}")
    print(f"  S4: DZ2 EJ={s4['spark_dz2_as_gauss_z']['euler_jacobi_checks']} AD={s4['spark_dz2_as_gauss_z']['arith_deriv_gauss_checks']} mu_mm={s4['spark_dz2_as_gauss_z']['mu_mismatches_out_of_checked']} FJ={s4['spark_dz2_as_gauss_z']['fourier_jacobi_checks']} Gc={s4['spark_dz2_as_gauss_z']['parseval_Gc_checks']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
