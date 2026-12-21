#!/usr/bin/env python3
# Author: nap
# Wave S24-3: Ruthless hostile audit of Wave S23-2 Track 2A (Z, GRH) and Track 2B (F_q[T], Weil RH).
# Pure Python stdlib; deterministic; Zero-PII; UTF-8 LF.

from __future__ import annotations

import hashlib
import json
import math
import random
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Basic arithmetic helpers
# ---------------------------------------------------------------------------

def sieve_spf(limit: int) -> List[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def euler_phi(n: int, spf: List[int]) -> int:
    res = n
    x = n
    while x > 1:
        p = spf[x]
        res -= res // p
        while x % p == 0:
            x //= p
    return res


def is_squarefree(n: int, spf: List[int]) -> bool:
    x = n
    last = 0
    while x > 1:
        p = spf[x]
        if p == last:
            return False
        last = p
        x //= p
    return True


def cV_exact(n: int, V: float, spf: List[int]) -> float:
    """Exact c_V(n) = sum_{l | n, l > V} Lambda(l) (matching Weighted/Defs.lean:25)."""
    total = 0.0
    x = n
    while x > 1:
        p = spf[x]
        pk = p
        lp = math.log(p)
        while x % p == 0:
            if pk > V:
                total += lp
            x //= p
            pk *= p
    return total


# ---------------------------------------------------------------------------
# Part 1: Track 3A — Selberg sieve, nnA_le_rough, E1 Rankin Euler product,
#         MainTerm, TypeI/Final failure & fix
# ---------------------------------------------------------------------------

def audit_selberg_and_nnA() -> Dict:
    limit = 200_000
    spf = sieve_spf(limit)

    # 1. Exact check of G(Z) = sum_{d <= Z, sqf} 1/phi(d) >= log Z
    g_checks = []
    g_val = 0.0
    h_val = 0.0
    z_targets = {10, 50, 200, 1000, 5000}
    for d in range(1, 5001):
        h_val += 1.0 / d
        if is_squarefree(d, spf):
            g_val += 1.0 / euler_phi(d, spf)
        if d in z_targets:
            assert g_val >= h_val >= math.log(d), f"Failed at Z={d}"
            g_checks.append({
                "Z": d,
                "G_Z_sqf_inv_phi": round(g_val, 6),
                "H_Z": round(h_val, 6),
                "log_Z": round(math.log(d), 6),
                "ratio_G_over_logZ": round(g_val / math.log(d), 6),
            })

    # 2. Exact check of Z-rough count, mu^2 sum, and c_V(n)^2 sum on (M, 2M]
    # Including Z = exp((log M)^0.999) and Z = floor(M^{1/4})!
    rough_checks = []
    for M in (2_000, 10_000, 50_000, 100_000):
        z_sub = max(2, int(math.exp((math.log(M)) ** 0.999)))
        z_qtr = max(2, int(M ** 0.25))
        for label, Z in (("exp_logM_0.999", z_sub), ("M_pow_0.25", z_qtr)):
            V = M ** 0.2
            cnt_rough = 0
            sum_mu2 = 0
            sum_cv2 = 0.0
            max_cv_over_logn = 0.0
            for n in range(M + 1, 2 * M + 1):
                if spf[n] > Z:
                    cnt_rough += 1
                    if is_squarefree(n, spf):
                        sum_mu2 += 1
                    cv = cV_exact(n, V, spf)
                    ln = math.log(n)
                    if ln > 0:
                        max_cv_over_logn = max(max_cv_over_logn, cv / ln)
                    sum_cv2 += cv * cv
            logZ = math.log(Z)
            log2M = math.log(2 * M)
            assert max_cv_over_logn <= 1.0 + 1e-12
            rough_checks.append({
                "M": M,
                "Z_label": label,
                "Z": Z,
                "logZ": round(logZ, 4),
                "rough_count": cnt_rough,
                "rough_over_M_div_logZ": round(cnt_rough / (M / logZ), 6),
                "selberg_upper_2M_div_logZ": round(2.0 * M / logZ, 2),
                "selberg_ok": cnt_rough <= 2.0 * M / logZ,
                "mu2_over_M_div_logZ": round(sum_mu2 / (M / logZ), 6),
                "cV2_over_M_log2M2_div_logZ": round(sum_cv2 / (M * log2M * log2M / logZ), 6),
                "max_cV_over_logn": round(max_cv_over_logn, 6),
            })

    # 3. Exact check of E1 Rankin Euler product at Z = exp(L^0.999) (small Z test + asymptotic)
    primes_small = [p for p in range(2, 5001) if spf[p] == p]
    rankin_checks = []
    for Z in (100, 500, 2000, 5000):
        eta = 1.0 / math.log(Z + 1.0)
        prod_exact = 1.0  # prod_{p <= Z} (1 - p^{eta-1})^{-1}
        prod_s23_typo = 1.0  # prod_{p <= Z} (1 + p^{eta-1})
        for p in primes_small:
            if p > Z:
                break
            x = p ** (eta - 1.0)
            prod_exact *= 1.0 / (1.0 - x)
            prod_s23_typo *= (1.0 + x)
        logZ_e = math.log(Z) ** math.e
        rankin_checks.append({
            "Z": Z,
            "eta": round(eta, 6),
            "exact_rankin_prod": round(prod_exact, 4),
            "s23_plus_prod": round(prod_s23_typo, 4),
            "exact_over_logZ_e": round(prod_exact / logZ_e, 6),
            "ratio_exact_over_plus": round(prod_exact / prod_s23_typo, 6),
        })

    # 4. E1 threshold & TypeI/Final.lean failure check at Z = exp(L^0.999)
    # In E1: saving exp(-L^0.001 / 140) vs L^{0.999 e} => beat exp(-L^0.001 / 280) when
    # L^0.001 / 280 >= 0.999 * e * log L + C_M (taking C_M ~ 4).
    # In Major/Final.lean:113: L^{7 A0 + 3 + AQ} * exp(-2 c L^0.001) <= 1 with c = 1/280,
    # 7*4.738 + 3 + 4.005 = 40.171 => need L^0.001 >= 140 * 40.171 * log L = 5623.94 * log L.
    def find_log10_L_thresh(coeff: float, const_add: float = 0.0) -> float:
        # Solve L^0.001 >= coeff * log L + const_add via bisection on u = log10(L)
        lo, hi = 1.0, 20000.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            logL = mid * math.log(10.0)
            lhs = math.exp(0.001 * logL)
            rhs = coeff * logL + const_add
            if lhs >= rhs:
                hi = mid
            else:
                lo = mid
        return round(hi, 2)

    e1_log10_L = find_log10_L_thresh(280.0 * 0.999 * math.e, 280.0 * 4.0)
    maj_log10_L = find_log10_L_thresh(140.0 * (7 * 4.738 + 3 + 4.005), 0.0)

    # Check TypeI/Final.lean:436-437, 508, 648-658 at L = 10^10 and 10^100:
    typeI_checks = []
    for log10_L in (6, 12, 100):
        logL = log10_L * math.log(10.0)
        L = 10.0 ** log10_L if log10_L <= 12 else None
        log_Z = math.exp(0.999 * logL)
        R_xu = math.exp(0.5 * logL)  # ceil(sqrt(L))
        log_ZR_xu = R_xu * log_Z  # exp(1.499 * logL)
        log_J_xu = math.exp(0.8 * logL)
        log_Z3 = 3.0 * log_Z
        log_2R_xu = (R_xu + 1.0) * math.log(2.0)
        # Fixed Bonferroni: R_fix = ceil(10 * log L), Z^R_fix vs X^{1/20} = exp(0.05 L)
        R_fix = math.ceil(10.0 * logL)
        log_ZR_over_L = (R_fix * log_Z) / math.exp(logL)
        e_loglogZ_over_R = math.e * (0.999 * logL) / R_fix
        # MainTerm/Final.lean: K = 20, A = 1.001 => R_mt = ceil((A+K+6)*logL/log2)
        R_mt = (1.001 + 20 + 6) * logL / math.log(2.0)
        mt_ratio = math.e * (0.999 * logL) / R_mt
        typeI_checks.append({
            "log10_L": log10_L,
            "xu_typeI_logZ3_gt_log2R": log_Z3 > log_2R_xu,  # TRUE = FAILS!
            "xu_typeI_logZR_gt_logJ": log_ZR_xu > log_J_xu,  # TRUE = FAILS!
            "xu_typeI_exp_ratio_Z3_over_2R": "exp(0.999*logL) / sqrt(L) -> +inf",
            "fix_bonferroni_R_fix": R_fix,
            "fix_bonferroni_log_ZR_over_L": round(log_ZR_over_L, 8),
            "fix_bonferroni_e_loglogZ_over_R": round(e_loglogZ_over_R, 6),
            "mainTerm_e_loglogZ_over_R": round(mt_ratio, 6),
            "mainTerm_log_ZR_over_L": round((R_mt * log_Z) / math.exp(logL), 8),
        })

    return {
        "G_Z_ge_logZ_checks": g_checks,
        "rough_and_cV2_checks": rough_checks,
        "rankin_euler_product_checks": rankin_checks,
        "e1_threshold_log10_L": e1_log10_L,
        "major_final_l113_threshold_log10_L": maj_log10_L,
        "typeI_final_and_mainTerm_checks": typeI_checks,
    }


# ---------------------------------------------------------------------------
# Part 2: Exact Parameter Audit Matrix (S23-2 reproduced + Catch B, C, E, F)
# ---------------------------------------------------------------------------

def log10_geom_sum(gamma: float, K: int) -> float:
    if abs(gamma - 1.0) < 1e-12:
        return math.log10(K)
    lg = K * math.log10(gamma)
    if lg > 30:
        return lg - math.log10(gamma - 1.0)
    return math.log10((gamma ** K - 1.0) / (gamma - 1.0))


def evaluate_chain(
    *,
    name: str,
    eps: float,
    r: float,
    j: float,
    m: float,
    Aw: float,
    A_T3: float,
    A_Q: float,
    E0: float,
    delta_op: float,
    A0_gap: float,
    maj_pR_factor: float,
    maj_pR_const: float,
    maj_pL_num: float,
    maj_E2_margin: float,
    log_q_base: float,  # 1.0 for Z (natural log), math.log(q) for F_q[T]
    arc_Q_mult: float,
    alpha1: float,
    low_term_factor: float,  # 1.0 = S23-2 buggy slack, 2.0 = exact Lean 2*delta_op
    include_E_bad_in_E_base: bool,
    delta_slack: float = 1e-4,
    bad2_slack: float = 1e-4,
    force_K: int | None = None,
) -> Dict:
    assert j < r and r < m and r + j < 1.0
    A_op = E0 + delta_op
    A0 = A_op + A0_gap
    E_maj = 8.0 * A0 + 3.0 + A_Q
    K_min_float = (m + 2.0 * A_op + delta_slack) / j
    K = force_K if force_K is not None else math.ceil(K_min_float)
    assert K * j >= m + 2.0 * A_op, f"{name}: Schur failed {K*j} < {m + 2*A_op}"

    gamma = 3.0 + 2.0 * eps + bad2_slack
    A_G = A_Q + j + delta_slack
    E_bad = 3.0 * A0 + 2.0 + A_G + delta_slack

    if include_E_bad_in_E_base:
        E_theta = K * m + 2.0 * A_op + delta_slack
        E_base = E_theta + E_bad + 2.0 * K * j + delta_slack
    else:
        E_theta = max(K * m + 2.0 * A_op + delta_slack, 3.0 * A0 + 2.0 + A_op + delta_slack)
        E_base = E_theta + 2.0 * K * j + delta_slack

    c0_maj = maj_pL_num * (maj_pR_factor * E_maj + maj_pR_const) / (maj_E2_margin * log_q_base)
    c0_arc = 2.0 * (arc_Q_mult * A0 + m * K) + 2.0 * A_op + delta_slack
    Cs = arc_Q_mult * A0 + m * K + delta_slack
    nu_Nt = 2.0 * (r + m) + delta_slack
    M0 = (nu_Nt + Cs + A_op) / (low_term_factor * delta_op - delta_slack)
    c0_item3 = (nu_Nt + M0 * (2.0 * Cs + 2.0 * E0 + delta_slack)) / alpha1

    constraints = {
        "Bad2_E_base": round(E_base, 4),
        "Major_ev_count": round(c0_maj, 4),
        "ArcTable": round(c0_arc, 4),
        "Item3_high_term": round(c0_item3, 4),
    }
    dominant = max(constraints, key=lambda k: constraints[k])
    C0 = max(E_base, c0_maj, c0_arc, c0_item3)

    gf = Fraction(str(round(gamma, 8)))
    c0_int = Fraction(math.ceil(C0) + 1)
    eb_int = Fraction(math.ceil(E_base) + 1)
    s = c0_int
    for _ in range(K - 1):
        s = eb_int + gf * s
    ctot = Fraction(str(1.0 + eps)) * s
    ctot_int = (ctot.numerator + ctot.denominator - 1) // ctot.denominator

    return {
        "name": name,
        "eps": eps,
        "A_op": round(A_op, 6),
        "A0": round(A0, 6),
        "E_maj": round(E_maj, 6),
        "K_min_float": round(K_min_float, 6),
        "K": K,
        "gamma": round(gamma, 6),
        "Cs": round(Cs, 6),
        "nu_Nt": round(nu_Nt, 6),
        "M0": round(M0, 6),
        "E_bad": round(E_bad, 4),
        "E_base": round(E_base, 4),
        "C0_constraints": constraints,
        "dominant": dominant,
        "C0": round(C0, 4),
        "C_tot_int": str(ctot_int),
        "digits": len(str(ctot_int)),
        "log10_C_tot": round(math.log10(float(ctot_int)), 4),
    }


def run_parameter_matrix() -> Dict:
    rows = []
    # Exact reproduction of S23-2 S4 and S5
    rows.append(evaluate_chain(
        name="S23_2_S4_Z_reproduced", eps=0.01, r=0.5, j=0.499, m=0.501,
        Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
        maj_pR_factor=6.0, maj_pR_const=3.0, maj_pL_num=1.001, maj_E2_margin=0.098,
        log_q_base=1.0, arc_Q_mult=3.0, alpha1=0.499,
        low_term_factor=1.0, include_E_bad_in_E_base=False,
    ))
    rows.append(evaluate_chain(
        name="S23_2_S5_Fq_arcQ2_reproduced", eps=0.01, r=0.5, j=0.499, m=0.501,
        Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
        maj_pR_factor=2.0, maj_pR_const=0.01, maj_pL_num=1.001, maj_E2_margin=0.099,
        log_q_base=1.0, arc_Q_mult=2.0, alpha1=0.499,
        low_term_factor=1.0, include_E_bad_in_E_base=False,
    ))

    # Track 3A corrected: Catch B (2*delta_op) + Catch C (+E_bad), arcQ=3 (verbatim arcBd)
    for eps in (0.01, 0.05, 1.0):
        rows.append(evaluate_chain(
            name=f"S24_3_Z_corr_arcQ3_eps{eps}", eps=eps, r=0.5, j=0.499, m=0.501,
            Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
            maj_pR_factor=6.0, maj_pR_const=3.0, maj_pL_num=1.001, maj_E2_margin=0.098,
            log_q_base=1.0, arc_Q_mult=3.0, alpha1=0.499,
            low_term_factor=2.0, include_E_bad_in_E_base=True,
        ))

    # Track 3A corrected + Ramanujan x=0/x!=0 split (arcQ=2.001)
    for eps in (0.01, 0.05, 1.0):
        rows.append(evaluate_chain(
            name=f"S24_3_Z_corr_arcQ2_eps{eps}", eps=eps, r=0.5, j=0.499, m=0.501,
            Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
            maj_pR_factor=6.0, maj_pR_const=3.0, maj_pL_num=1.001, maj_E2_margin=0.098,
            log_q_base=1.0, arc_Q_mult=2.001, alpha1=0.499,
            low_term_factor=2.0, include_E_bad_in_E_base=True,
        ))

    # Track 3B corrected (F_q[T], unconditional Weil RH):
    # Catch B (2*delta_op) + Catch C (+E_bad) + Catch F (maj_pR_const=1.0, log q)
    # Conservative arcQ=3 (verbatim) and sharp arcQ=2.001 (proven via Carlitz-Ramanujan x=0 split!)
    for arc_q, tag in ((3.0, "arcQ3"), (2.001, "arcQ2")):
        for eps in (0.01, 0.05, 1.0):
            rows.append(evaluate_chain(
                name=f"S24_3_Fq_corr_{tag}_eps{eps}", eps=eps, r=0.5, j=0.499, m=0.501,
                Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
                maj_pR_factor=2.0, maj_pR_const=1.0, maj_pL_num=1.001, maj_E2_margin=0.099,
                log_q_base=math.log(2.0),  # worst-case q=2 covers ALL q>=2!
                arc_Q_mult=arc_q, alpha1=0.499,
                low_term_factor=2.0, include_E_bad_in_E_base=True,
            ))

    # Verify V_lo constant blowup in IndArc/Shape + Rows/IndTable at eps=0.01, 0.05, 1.0
    vlo_checks = {}
    for eps in (0.01, 0.05, 1.0):
        v_lo = 0.5 * math.log(1.0 + eps)
        K = 20
        # rhoSI_le: V_lo^{-K}, sqrt gives V_lo^{-K/2}
        # gSum_le (i*): V_lo^{-1}
        # sum_damp_le (T): V_lo^{-(K-1)}
        # total V_lo exponent in opBound_table: -(K/2 + 1 + K - 1) = -3K/2 (conservative -(3K/2+1))
        exp_vlo = 1.5 * K
        s23_2_est = K * math.log10(4.0 / math.sqrt(math.log(1.0 + eps)))
        true_est = exp_vlo * math.log10(1.0 / v_lo) + K * math.log10(12.0 * 4.0 * math.sqrt(3.0))
        vlo_checks[f"eps={eps}"] = {
            "V_lo": round(v_lo, 6),
            "log10_Vlo_factor": round(exp_vlo * math.log10(1.0 / v_lo), 2),
            "log10_s23_2_estimate": round(s23_2_est, 2),
            "log10_true_ind_const_order": round(true_est, 2),
        }

    # Check K=19 impossibility even with zero slack
    k19_check = {
        "max_19j_at_j04999": round(19 * 0.4999, 6),
        "min_m_plus_2E0_at_AT3_20001": round(0.5001 + 2 * (4.5004), 6),
        "K19_impossible": (19 * 0.4999) < (0.5001 + 2 * 4.5004),
    }

    return {
        "scenarios": rows,
        "V_lo_constant_blowup": vlo_checks,
        "K19_impossibility": k19_check,
        "exact_delta_op_max_for_K20": round((20 * 0.499 - 0.501 - 2 * 4.507 - 1e-4) / 2.0, 6),
    }


# ---------------------------------------------------------------------------
# Part 3: F_q[T] Exact Polynomial & Additive Character Arithmetic (q=2,3,5,7)
# ---------------------------------------------------------------------------

def p_trim(a: List[int], q: int) -> List[int]:
    res = [c % q for c in a]
    while res and res[-1] == 0:
        res.pop()
    return res


def p_deg(a: List[int]) -> int:
    return len(a) - 1


def p_add(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)], q)


def p_sub(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)], q)


def p_mul(a: List[int], b: List[int], q: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % q
    return p_trim(res, q)


def p_pow_mod(a: List[int], e: int, mod: List[int], q: int) -> List[int]:
    res = [1]
    base = p_divmod(a, mod, q)[1]
    while e > 0:
        if e & 1:
            res = p_divmod(p_mul(res, base, q), mod, q)[1]
        base = p_divmod(p_mul(base, base, q), mod, q)[1]
        e >>= 1
    return res


def p_divmod(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int]]:
    a = p_trim(a, q)
    b = p_trim(b, q)
    db = p_deg(b)
    inv_lb = pow(b[-1], -1, q)
    rem = list(a)
    quot = [0] * max(0, p_deg(a) - db + 1)
    while rem and p_deg(rem) >= db:
        shift = p_deg(rem) - db
        coeff = (rem[-1] * inv_lb) % q
        quot[shift] = coeff
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - coeff * b[i]) % q
        rem = p_trim(rem, q)
    return p_trim(quot, q), rem


def p_xgcd(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int], List[int]]:
    r0, r1 = p_trim(a, q), p_trim(b, q)
    u0, u1 = [1], []
    v0, v1 = [], [1]
    while r1:
        quot, rem = p_divmod(r0, r1, q)
        r0, r1 = r1, rem
        u0, u1 = u1, p_sub(u0, p_mul(quot, u1, q), q)
        v0, v1 = v1, p_sub(v0, p_mul(quot, v1, q), q)
    if r0:
        inv_l = pow(r0[-1], -1, q)
        r0 = [(c * inv_l) % q for c in r0]
        u0 = [(c * inv_l) % q for c in u0]
        v0 = [(c * inv_l) % q for c in v0]
    return r0, u0, v0


def p_gcd(a: List[int], b: List[int], q: int) -> List[int]:
    return p_xgcd(a, b, q)[0]


def all_monic(d: int, q: int) -> List[List[int]]:
    res = []
    for code in range(q ** d):
        g = []
        x = code
        for _ in range(d):
            g.append(x % q)
            x //= q
        g.append(1)
        res.append(g)
    return res


def all_deg_lt(d: int, q: int) -> List[List[int]]:
    if d <= 0:
        return [[]]
    res = []
    for code in range(q ** d):
        g = []
        x = code
        for _ in range(d):
            g.append(x % q)
            x //= q
        res.append(p_trim(g, q))
    return res


def p_is_irred(f: List[int], q: int) -> bool:
    d = p_deg(f)
    if d < 1:
        return False
    for k in range(1, d // 2 + 1):
        for g in all_monic(k, q):
            if not p_divmod(f, g, q)[1]:
                return False
    return True


def p_factor_von_mangoldt(f: List[int], q: int, irreds_by_deg: Dict[int, List[List[int]]]) -> int:
    """Return Lambda_q(f) = deg(varpi) if f = varpi^k, else 0."""
    d = p_deg(f)
    for k_deg in range(1, d + 1):
        if d % k_deg != 0:
            continue
        exp = d // k_deg
        for P in irreds_by_deg[k_deg]:
            if exp == 1:
                if f == P:
                    return k_deg
            else:
                cur = [1]
                for _ in range(exp):
                    cur = p_mul(cur, P, q)
                if cur == f:
                    return k_deg
    return 0


def fq_phi(M: List[int], q: int, irreds_all: List[List[int]]) -> int:
    res = q ** p_deg(M)
    for P in irreds_all:
        if p_deg(P) > p_deg(M):
            break
        if not p_divmod(M, P, q)[1]:
            norm = q ** p_deg(P)
            res = (res // norm) * (norm - 1)
    return res


def fq_tau(f: List[int], q: int, irreds_all: List[List[int]]) -> int:
    res = 1
    rem = list(f)
    for P in irreds_all:
        if p_deg(P) > p_deg(rem):
            break
        e = 0
        while True:
            quot, r = p_divmod(rem, P, q)
            if r:
                break
            e += 1
            rem = quot
        if e:
            res *= (e + 1)
    return res


def res_infty_coeff(num: List[int], den: List[int], q: int) -> int:
    """Coefficient of T^{-1} in num/den in F_q((T^{-1}))."""
    _, rem = p_divmod(num, den, q)
    if not rem:
        return 0
    dd = p_deg(den)
    if p_deg(rem) == dd - 1:
        return (rem[-1] * pow(den[-1], -1, q)) % q
    return 0


def carlitz_ramanujan(k: List[int], x: List[int], q: int) -> complex:
    dk = p_deg(k)
    res = 0j
    omega = complex(math.cos(2.0 * math.pi / q), math.sin(2.0 * math.pi / q))
    for c in all_deg_lt(dk, q):
        if p_deg(p_gcd(c, k, q)) == 0:
            coeff = res_infty_coeff(p_mul(c, x, q), k, q)
            res += omega ** coeff
    return res


def audit_fq_bv_and_ramanujan() -> Dict:
    bv_results = {}
    for q, d in ((2, 8), (3, 6), (5, 4)):
        R = d // 2
        irreds_by_deg = {k: [f for f in all_monic(k, q) if p_is_irred(f, q)] for k in range(1, d + 1)}
        irreds_all = [P for k in range(1, d + 1) for P in irreds_by_deg[k]]

        # Precompute Lambda_q on monic polys of degree d
        mon_d = all_monic(d, q)
        vm = [(f, p_factor_von_mangoldt(f, q, irreds_by_deg)) for f in mon_d]
        vm = [(f, lv) for f, lv in vm if lv > 0]

        max_err_ratio = 0.0
        total_err = 0.0
        total_pp_err = 0.0
        max_char_p_sols = 0
        worst_case = None

        for r_deg in range(1, R + 1):
            for M in all_monic(r_deg, q):
                phiM = fq_phi(M, q, irreds_all)
                psi_by_A: Dict[Tuple[int, ...], int] = {}
                pp_by_A: Dict[Tuple[int, ...], int] = {}
                for f, lv in vm:
                    _, rem = p_divmod(f, M, q)
                    if p_deg(p_gcd(rem, M, q)) == 0:
                        key = tuple(rem)
                        psi_by_A[key] = psi_by_A.get(key, 0) + lv
                        if lv < d:
                            pp_by_A[key] = pp_by_A.get(key, 0) + lv
                # Check all coprime residues
                max_m_err = 0.0
                max_m_pp = 0
                exp_main = (q ** d) / phiM
                for A in all_deg_lt(r_deg, q):
                    if p_deg(p_gcd(A, M, q)) == 0:
                        key = tuple(A)
                        err = abs(psi_by_A.get(key, 0) - exp_main)
                        if err > max_m_err:
                            max_m_err = err
                        pp_e = pp_by_A.get(key, 0)
                        if pp_e > max_m_pp:
                            max_m_pp = pp_e
                bnd = r_deg * (q ** (d / 2.0))
                ratio = max_m_err / bnd
                if ratio > max_err_ratio:
                    max_err_ratio = ratio
                    worst_case = {"degM": r_deg, "M": M, "max_err": round(max_m_err, 4), "bound": round(bnd, 4)}
                total_err += max_m_err
                total_pp_err += max_m_pp
                if max_m_pp > max_char_p_sols:
                    max_char_p_sols = max_m_pp

        bv_bnd = (q / (q - 1.0)) * R * (q ** (R + d / 2.0))
        bv_results[f"q={q}_d={d}"] = {
            "R": R,
            "max_pointwise_err_over_degM_qd2": round(max_err_ratio, 6),
            "pointwise_ok": max_err_ratio <= 1.0 + 1e-12,
            "worst_case": worst_case,
            "sum_err": round(total_err, 4),
            "bv_bound": round(bv_bnd, 4),
            "bv_ok": total_err <= bv_bnd + 1e-9,
            "sum_prime_power_err": round(total_pp_err, 4),
            "max_prime_power_err_one_M": max_char_p_sols,
            "pp_over_qd2_d2": round(total_pp_err / ((q ** (d / 2.0)) * d * d), 6),
        }

    # Exact Carlitz-Ramanujan sum check: |c_k(x)| <= |gcd(k, x)| and sum_{|k|<=Q} |c_k(x)| <= (q/(q-1)) Q tau_q(x)
    rng = random.Random(20261221)
    ram_results = {}
    for q in (2, 3, 5):
        degQ = 3 if q <= 3 else 2
        Q = q ** degQ
        irreds_all = [f for k in range(1, 7) for f in all_monic(k, q) if p_is_irred(f, q)]
        moduli = [M for r in range(0, degQ + 1) for M in all_monic(r, q)]
        # Verify c_k(0) = phi(k) => exact meas(M_1) factor = sum phi(k) >= Q^2
        sum_phi = sum(fq_phi(M, q, irreds_all) for M in moduli)
        max_ck_ratio = 0.0
        max_sum_ratio = 0.0
        for _ in range(12):
            dx = rng.randint(1, 5)
            x = [rng.randrange(q) for _ in range(dx)] + [rng.randrange(1, q)]
            tx = fq_tau(x, q, irreds_all)
            s_abs = 0.0
            for M in moduli:
                ck = carlitz_ramanujan(M, x, q)
                g_norm = q ** p_deg(p_gcd(M, x, q))
                assert abs(ck) <= g_norm + 1e-9, f"Ramanujan failed q={q}, M={M}, x={x}, |ck|={abs(ck)}, g={g_norm}"
                max_ck_ratio = max(max_ck_ratio, abs(ck) / g_norm)
                s_abs += abs(ck)
            rhs = (q / (q - 1.0)) * Q * tx
            assert s_abs <= rhs + 1e-9
            max_sum_ratio = max(max_sum_ratio, s_abs / rhs)
        ram_results[f"q={q}"] = {
            "degQ": degQ,
            "Q": Q,
            "sum_phi_k_over_Q2": round(sum_phi / (Q * Q), 6),
            "max_abs_ck_over_gcd": round(max_ck_ratio, 6),
            "max_sum_abs_ck_over_bound": round(max_sum_ratio, 6),
        }

    return {"typeI_bv_exact": bv_results, "carlitz_ramanujan_exact": ram_results}


# ---------------------------------------------------------------------------
# Part 4: Track 3B — SL_2 identity check at q=2,3,5,7 (incl. q=2 parity!)
#         + C_2(q) tail verification
# ---------------------------------------------------------------------------

def mobius_int(n: int) -> int:
    mu = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            mu = -mu
        d += 1
    if x > 1:
        mu = -mu
    return mu


def necklace_I(q: int, d: int) -> int:
    tot = sum(mobius_int(e) * (q ** (d // e)) for e in range(1, d + 1) if d % e == 0)
    assert tot % d == 0
    return tot // d


def r_trim(num: List[int], den: List[int], q: int) -> Tuple[List[int], List[int]]:
    num, den = p_trim(num, q), p_trim(den, q)
    g = p_gcd(num, den, q)
    if p_deg(g) > 0:
        num, _ = p_divmod(num, g, q)
        den, _ = p_divmod(den, g, q)
    inv_l = pow(den[-1], -1, q)
    return [(c * inv_l) % q for c in num], [(c * inv_l) % q for c in den]


def r_add(x, y, q):
    return r_trim(p_add(p_mul(x[0], y[1], q), p_mul(y[0], x[1], q), q), p_mul(x[1], y[1], q), q)


def r_sub(x, y, q):
    return r_trim(p_sub(p_mul(x[0], y[1], q), p_mul(y[0], x[1], q), q), p_mul(x[1], y[1], q), q)


def r_mul(x, y, q):
    return r_trim(p_mul(x[0], y[0], q), p_mul(x[1], y[1], q), q)


def r_div(x, y, q):
    return r_trim(p_mul(x[0], y[1], q), p_mul(x[1], y[0], q), q)


def r_deg(x) -> int:
    return -10**9 if not x[0] else p_deg(x[0]) - p_deg(x[1])


def r_floor(x, q):
    return p_divmod(x[0], x[1], q)[0]


def r_frac_deg(x, q) -> int:
    _, rem = p_divmod(x[0], x[1], q)
    return -10**9 if not rem else p_deg(rem) - p_deg(x[1])


def audit_fq_sl2_and_c2() -> Dict:
    rng = random.Random(20261223)
    sl2_out = {}
    for q in (2, 3, 5, 7):
        ok_tau = 0
        ok_det = 0
        ok_core = 0
        trials = 15
        u0, w0, n_deg = 4, 2, 4
        for _ in range(trials):
            if q == 2:
                # Enforce parity T(T+1) | F: F = T(T+1) * h, deg h = n_deg - 2
                h = [rng.randrange(q) for _ in range(n_deg - 2)] + [1]
                F = p_mul([0, 1, 1], h, q)  # T^2 + T = T(T+1)
            else:
                F = [rng.randrange(q) for _ in range(n_deg)] + [1]
            while True:
                P1 = [rng.randrange(q) for _ in range(u0)] + [1]
                P2 = [rng.randrange(q) for _ in range(w0)] + [1]
                g1, u1, v1 = p_xgcd(P1, P2, q)
                g2 = p_gcd(P1, F, q)
                if p_deg(g1) == 0 and p_deg(g2) == 0:
                    break
            C1 = [(-c) % q for c in v1]
            C2 = u1
            assert p_sub(p_mul(P1, p_mul(F, C2, q), q), p_mul(P2, p_mul(F, C1, q), q), q) == F
            rho_full = r_trim(p_mul(F, C1, q), P1, q)
            A = r_floor(rho_full, q)
            rho = r_trim(p_divmod(p_mul(F, C1, q), P1, q)[1], P1, q)

            zs = []
            for z2 in ([], [1], [0, 1]):
                t1 = p_sub([1], r_floor(r_mul(rho, (z2, [1]), q), q), q)
                z1 = p_sub(t1, p_mul(A, z2, q), q)
                tz = r_add((z1, [1]), r_mul(rho_full, (z2, [1]), q), q)
                assert r_deg(r_sub(tz, ([1], [1]), q)) <= -1
                zs.append((z1, z2, tz))
            tz0 = zs[0][2]
            if all(r_deg(r_sub(r_div(tz, tz0, q), ([1], [1]), q)) <= -1 for _, _, tz in zs[1:]):
                ok_tau += 1
            # Test card_det=1 on z0=(zs[1][0], zs[1][1]) with z2=[1]
            z0 = (zs[1][0], zs[1][1])
            gz, uz, vz = p_xgcd(z0[0], z0[1], q)
            assert p_deg(gz) == 0
            w = ([(-c) % q for c in vz], uz)
            tz_a = zs[1][2]
            tw = r_add((w[0], [1]), r_mul(rho_full, (w[1], [1]), q), q)
            r_val = r_div(tw, tz_a, q)
            j_poly = [rng.randrange(q), 1]
            k_ex = p_sub([1], r_floor(r_mul((j_poly, [1]), r_val, q), q), q)
            assert r_deg(r_sub(r_add((k_ex, [1]), r_mul((j_poly, [1]), r_val, q), q), ([1], [1]), q)) <= -1
            ok_det += 1
            # core_center on irred p* of deg 2
            irreds2 = [f for f in all_monic(2, q) if p_is_irred(f, q)]
            p_star = rng.choice(irreds2)
            # Pick j1=1, j2=1 + p* -> wait need k1==k2 mod p*; pigeonhole over deg<5
            seen = {}
            found = False
            for jp in all_deg_lt(5, q):
                if not jp:
                    continue
                _, jr = p_divmod(jp, p_star, q)
                if not jr:
                    continue
                kp = p_sub([1], r_floor(r_mul((jp, [1]), r_val, q), q), q)
                _, kr = p_divmod(kp, p_star, q)
                key = (tuple(jr), tuple(kr))
                if key in seen:
                    ja, _ = seen[key]
                    lhs = r_div(r_sub(r_mul((ja, [1]), r_val, q), r_mul((jp, [1]), r_val, q), q), (p_star, [1]), q)
                    assert r_frac_deg(lhs, q) <= -1 - p_deg(p_star)
                    found = True
                    break
                seen[key] = (jp, kp)
            if found:
                ok_core += 1

        sl2_out[f"q={q}"] = {"trials": trials, "tau_ok": ok_tau, "det_card1_ok": ok_det, "core_center_ok": ok_core}

    # C_2(q) lower bounds with rigorous tail bound: sum_{d>=13} I_q(d)/(q^d - 1)^2 <= sum_{d>=13} 2/(d q^d)
    c2_out = {}
    for q in (2, 3, 5, 7):
        prod = 1.0
        for d in range(1, 13):
            if q == 2 and d == 1:
                continue
            iq = necklace_I(q, d)
            prod *= (1.0 - 1.0 / ((q ** d - 1) ** 2)) ** iq
        tail_sum = 2.0 / (13.0 * (q ** 12) * (q - 1.0))
        c2_out[f"q={q}"] = {
            "C2_trunc_d12": round(prod, 8),
            "tail_upper_bound": f"{tail_sum:.3e}",
            "C2_rigorous_lower": round(prod * math.exp(-2.0 * tail_sum), 8),
        }

    return {"sl2_q2357": sl2_out, "C2_rigorous_bounds": c2_out}


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    results_dir = root / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    payload = {
        "author": "nap",
        "part1_track3a_selberg_nnA_e1_typeI": audit_selberg_and_nnA(),
        "part2_parameter_audit_matrix": run_parameter_matrix(),
        "part3_track3b_fq_bv_and_ramanujan": audit_fq_bv_and_ramanujan(),
        "part4_track3b_sl2_and_c2": audit_fq_sl2_and_c2(),
    }

    text = json.dumps(payload, indent=2, sort_keys=False) + "\n"
    out_path = results_dir / "s24_3_results.json"
    out_path.write_bytes(text.encode("utf-8"))
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()

    print(f"Wrote results/s24_3_results.json sha256={digest}")
    print("\n--- Parameter Audit Matrix ---")
    for r in payload["part2_parameter_audit_matrix"]["scenarios"]:
        print(
            f"  {r['name']:32s} K={r['K']:2d} M0={r['M0']:7.3f} E_base={r['E_base']:6.2f} "
            f"C0={r['C0']:10.2f} ({r['dominant']:15s}) C_tot={r['C_tot_int']} (10^{r['log10_C_tot']:.4f})"
        )
    print("\n--- TypeI/Final & E1 Thresholds ---")
    p1 = payload["part1_track3a_selberg_nnA_e1_typeI"]
    print(f"  E1 log10(L0)={p1['e1_threshold_log10_L']}, Major/Final:113 log10(L0)={p1['major_final_l113_threshold_log10_L']}")
    for t in p1["typeI_final_and_mainTerm_checks"]:
        print(f"  L=10^{t['log10_L']}: xu_Z3>2R={t['xu_typeI_logZ3_gt_log2R']}, xu_ZR>J={t['xu_typeI_logZR_gt_logJ']}, fix_e_llZ/R={t['fix_bonferroni_e_loglogZ_over_R']}, mt_llZ/R={t['mainTerm_e_loglogZ_over_R']}")
    print("\n--- Rough & cV^2 Checks (last 4) ---")
    for rc in p1["rough_and_cV2_checks"][-4:]:
        print(f"  M={rc['M']} {rc['Z_label']} Z={rc['Z']}: rough/(M/logZ)={rc['rough_over_M_div_logZ']} cV2/(M L^2/logZ)={rc['cV2_over_M_log2M2_div_logZ']} max_cV/logn={rc['max_cV_over_logn']}")
    print("\n--- Fq[T] Type-I BV & Carlitz-Ramanujan ---")
    for k, v in payload["part3_track3b_fq_bv_and_ramanujan"]["typeI_bv_exact"].items():
        print(f"  BV {k}: max_pw_ratio={v['max_pointwise_err_over_degM_qd2']} ok={v['pointwise_ok']} bv_ok={v['bv_ok']} sum_err={v['sum_err']} <= {v['bv_bound']} pp_err={v['sum_prime_power_err']}")
    for k, v in payload["part3_track3b_fq_bv_and_ramanujan"]["carlitz_ramanujan_exact"].items():
        print(f"  RAM {k}: sum_phi/Q2={v['sum_phi_k_over_Q2']} max|ck|/gcd={v['max_abs_ck_over_gcd']} max_sum/bnd={v['max_sum_abs_ck_over_bound']}")
    print("\n--- Fq[T] SL_2 (q=2,3,5,7) & C2 ---")
    print(" ", payload["part4_track3b_sl2_and_c2"]["sl2_q2357"])
    print(" ", payload["part4_track3b_sl2_and_c2"]["C2_rigorous_bounds"])


if __name__ == "__main__":
    main()
