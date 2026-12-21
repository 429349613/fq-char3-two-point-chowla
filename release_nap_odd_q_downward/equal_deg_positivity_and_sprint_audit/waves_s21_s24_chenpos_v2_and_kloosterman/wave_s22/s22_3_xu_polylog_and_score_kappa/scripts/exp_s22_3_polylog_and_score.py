#!/usr/bin/env python3
"""Wave S22-3 exact parameter, Mertens-band, and quantifier-order verifier.

Author: nap
Tracks:
  3A: Z (under established Dirichlet GRH, Alpoege 2026-11 Lean FRO verified)
      Hostile audit of polylog cofactor bands P_i = (L^{C_i}, L^{(1+eps)C_i}]
      and (L^{C_i}, 2 L^{C_i}] inside Xu zenodo:25208409 (Lean 4.36.0 Target2).
  3B: F_5[T] S_core (429349613/fq-char3-two-point-chowla, hexagon:2612.03481v3)
      Quantifier-order No-Go Theorem for y = floor(kappa n) with fixed kappa > 0,
      plus escape-hatch audit for y = floor(n^{0.1}).

Pure Python 3 stdlib only. Intended execution: py -3 -B -I scripts/exp_s22_3_polylog_and_score.py
"""

from __future__ import annotations

import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "results" / "s22_3_results.json"


# ---------------------------------------------------------------------------
# Track 3A: Exact prime sieve for Mertens band tests
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit via bytearray sieve of Eratosthenes."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0:2] = b"\x00\x00"
    r = int(math.isqrt(limit))
    for p in range(2, r + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i in range(2, limit + 1) if is_prime[i]]


def verify_mertens_bands(primes: list[int]) -> dict:
    """Compare sum_{p in band} 1/p for three band types over Z."""
    # Prefix sum of 1/p indexed by integer value? Faster: binary search via bisect.
    import bisect

    prefix = [0.0] * (len(primes) + 1)
    for i, p in enumerate(primes):
        prefix[i + 1] = prefix[i] + 1.0 / p

    def sum_inv(lo: float, hi: float) -> tuple[int, float]:
        # primes strictly > lo and <= hi
        lo_i = math.floor(lo) + 1
        hi_i = math.floor(hi)
        i0 = bisect.bisect_left(primes, lo_i)
        i1 = bisect.bisect_right(primes, hi_i)
        return (i1 - i0), (prefix[i1] - prefix[i0])

    log2 = math.log(2.0)

    # 1. (L^C, L^{2C}] (eps = 1.0)
    poly_eps1 = []
    for L, C in [(10.0, 2.0), (10.0, 3.0), (20.0, 2.0), (50.0, 1.5), (100.0, 1.5)]:
        lo, hi = L**C, L ** (2.0 * C)
        cnt, s = sum_inv(lo, hi)
        drop_worst = (L / log2) / lo  # upper bound on sum_{p in P_i, p | N} 1/p
        poly_eps1.append({
            "L": L,
            "C": C,
            "lo": round(lo, 2),
            "hi": round(hi, 2),
            "prime_count": cnt,
            "V_i": round(s, 6),
            "target_log2": round(log2, 6),
            "abs_err": round(abs(s - log2), 6),
            "worst_p_div_N_drop_bound": round(drop_worst, 6),
        })

    # 2. (L^C, L^{(1+eps)C}] (eps = 0.2, 0.5)
    poly_eps_small = []
    for eps, L, C in [(0.5, 100.0, 2.0), (0.2, 100.0, 2.0), (0.2, 100.0, 2.5), (0.5, 50.0, 2.0)]:
        lo, hi = L**C, L ** ((1.0 + eps) * C)
        cnt, s = sum_inv(lo, hi)
        target = math.log(1.0 + eps)
        poly_eps_small.append({
            "eps": eps,
            "L": L,
            "C": C,
            "lo": round(lo, 2),
            "hi": round(hi, 2),
            "prime_count": cnt,
            "V_i": round(s, 6),
            "target_log_1_plus_eps": round(target, 6),
            "abs_err": round(abs(s - target), 6),
        })

    # 3. (L^C, 2 L^C] (fixed ratio 2 -> collapses as log2 / (C log L))
    fixed_ratio_2 = []
    for L, C in [(10.0, 2.0), (10.0, 3.0), (10.0, 4.0), (20.0, 3.0), (50.0, 3.0), (100.0, 2.5), (100.0, 2.8)]:
        lo, hi = L**C, 2.0 * (L**C)
        cnt, s = sum_inv(lo, hi)
        asymp = log2 / (C * math.log(L))
        fixed_ratio_2.append({
            "L": L,
            "C": C,
            "lo": round(lo, 2),
            "hi": round(hi, 2),
            "prime_count": cnt,
            "V_i": round(s, 6),
            "asymp_log2_over_ClogL": round(asymp, 6),
            "ratio_V_to_asymp": round(s / asymp, 5) if asymp > 0 else None,
            "ratio_V_to_1_over_C": round(s * C, 5),
        })

    return {
        "sieve_limit": primes[-1],
        "num_primes": len(primes),
        "poly_eps1": poly_eps1,
        "poly_eps_small": poly_eps_small,
        "fixed_ratio_2": fixed_ratio_2,
    }


# ---------------------------------------------------------------------------
# Track 3A: Xu Lean Target2 inequality checker & C_tot optimizer (log-space)
# ---------------------------------------------------------------------------

def log10_geom_sum(c1: float, gamma: float, K: int) -> float:
    """Return log10(c1 * sum_{i=0}^{K-1} gamma^i) without overflow."""
    if K <= 0:
        return -math.inf
    if gamma <= 1.0:
        return math.log10(c1 * K)
    # c1 * (gamma^K - 1) / (gamma - 1)
    log10_gK = K * math.log10(gamma)
    if log10_gK > 30.0:
        return math.log10(c1) + log10_gK - math.log10(gamma - 1.0)
    return math.log10(c1 * (gamma**K - 1.0) / (gamma - 1.0))


def eval_polylog_scenario(
    name: str,
    eps: float,
    r: float,
    j: float,
    m: float,
    A_w: float,
    B: float,
    A_Q: float,
    A_op: float,
    A_0: float,
    K: int,
    gamma: float,
    use_pdf_step5: bool = False,
    use_tight_nt: bool = True,
    alpha_override: float | None = None,
    c1_safety: float = 1.01,
) -> dict:
    """Evaluate every inequality of Xu Target2 with P_i = (L^{C_i}, L^{(1+eps)C_i}]."""
    assert eps > 0.0 and gamma > 1.0 and K >= 1
    # Bad2 exponent balance:
    # eps2 <= 100 (J+1)^{2K} L^{-(1 - alpha - 2(1+eps)/(gamma - 1)) C_i}
    # IndSum / Bad2 tail: L^{-alpha C_i}
    bad2_gap_term = 2.0 * (1.0 + eps) / (gamma - 1.0)
    slack = 1.0 - bad2_gap_term
    if slack <= 0.0:
        return {"name": name, "feasible": False, "reason": f"Bad2 gamma={gamma} <= 3+2*eps={3+2*eps}"}
    alpha = alpha_override if alpha_override is not None else slack / 2.0
    eta2 = slack - alpha
    alpha_eff = min(alpha, eta2)
    if alpha_eff <= 0.0:
        return {"name": name, "feasible": False, "reason": f"Bad2 alpha_eff={alpha_eff} <= 0"}

    # Structural exponent inequalities (independent of C_1 once C_1 is large)
    conds = {
        "LayMain_Class5_r_plus_j_lt_1": (r + j < 1.0, 1.0 - (r + j)),
        "Minor_ccl_pow_le_j_lt_r": (j < r, r - j),
        "MemCut_Item4_m_gt_r": (m > r, m - r),
        "IndTable_Kj_gt_m_plus_Aop": (K * j > m + A_op, K * j - (m + A_op)),
        "OPart2_A0_gt_Aop": (A_0 > A_op, A_0 - A_op),
        "Memory_low_term_j_le_r": (j <= r, r - j),
        "Bad2_gamma_gt_3_plus_2eps": (gamma > 3.0 + 2.0 * eps, gamma - (3.0 + 2.0 * eps)),
        "Assembly_AQ_ge_3Aw_plus_4": (A_Q >= 3.0 * A_w + 4.0 - 1e-9, A_Q - (3.0 * A_w + 4.0)),
        "Minor_Aop_ge_AQ_plus_4": (A_op >= A_Q + 4.0 - 1e-9, A_op - (A_Q + 4.0)),
    }
    if not all(ok for ok, _ in conds.values()):
        failed = [k for k, (ok, _) in conds.items() if not ok]
        return {"name": name, "feasible": False, "failed_structural": failed}

    # Item 2: Cs = 3 A_0 + m K + 1 (ArcTable actual exponent is 3 A_0 + m K)
    Cs = 3.0 * A_0 + m * K + 1.0
    # Ntof = K(J+1) + 2R(K cut + K) + K cut <= L^{r + m + 0.01} for large L
    nu_Nt = 2.0 * (r + m + 0.01) if use_tight_nt else 7.0
    M_0 = 2.0 * (nu_Nt + Cs + A_op)
    E_mem = nu_Nt + M_0 * (3.0 * Cs + 2.0 * A_op + 6.0)

    # Lower bounds on C_1
    if use_pdf_step5:
        A_1 = (A_Q + 5.0 * A_0 + 9.0) / 2.0
        c1_step5 = 25.0 * (A_1 + 2.0)
        step5_detail = {"formula": "PDF_S21_3", "A_1": A_1}
    else:
        E_maj = 8.0 * A_0 + 3.0 + A_Q
        # Params.lean line 158: (216 L^{6E+3})^ell => log|X| <= (2(6E+3)/C_1)L + o(L)
        # Need + 0.02 L < 0.10 L => C_1 > 25(6E+3)
        c1_step5 = 25.0 * (6.0 * E_maj + 3.0)
        step5_detail = {"formula": "Lean_Params_6E_plus_3", "E_maj": E_maj}

    c1_bounds = {
        "Step5_major_X": c1_step5,
        "Prop61_3A0": 3.0 * A_0,
        "OPart2_3A0_plus_Aop": 3.0 * A_0 + A_op,
        "ArcTable_3A0_plus_mK_plus_Aop": 3.0 * A_0 + m * K + A_op,
        "IndTable_exc_alpha": (m * K + A_op) / alpha_eff,
        "BadAsym_eps2_alpha": (2.0 * K * j + A_Q + 3.0 * A_0 + 5.0) / alpha_eff,
        "Item3_high_term_alpha": E_mem / alpha_eff,
    }
    # Lower bounds on C_sum (from Y = L^{C_sum})
    csum_bounds = {
        "Equi_Scales_B": B,
        "Prop61_3A0": 3.0 * A_0,
        "OPart2_Y_minus_02": A_op / 0.2,
        "ArcTable_Y_minus_01": (3.0 * A_0 + m * K + A_op) / 0.1,
        "BadAsym_eps1_Y_minus_03": (K * j + A_Q + 3.0 * A_0 + 5.0) / 0.3,
    }
    c1_min = max(c1_bounds.values())
    c1_dom = max(c1_bounds, key=lambda k: c1_bounds[k])
    c1 = c1_min * c1_safety

    # Compute log10(C_sum) and log10(C_tot = (1+eps)*C_sum)
    log10_csum = log10_geom_sum(c1, gamma, K)
    # Check C_sum lower bounds (always hugely satisfied when K >= 20)
    csum_req = max(csum_bounds.values())
    csum_ok = log10_csum > math.log10(csum_req)
    log10_ctot = log10_csum + math.log10(1.0 + eps)

    return {
        "name": name,
        "feasible": csum_ok,
        "eps": eps,
        "V_i_asymp": round(math.log(1.0 + eps), 6),
        "r": r,
        "j": j,
        "m": m,
        "A_w": A_w,
        "B": B,
        "A_Q": A_Q,
        "A_op": A_op,
        "A_0": A_0,
        "K": K,
        "gamma": gamma,
        "alpha_bad2": round(alpha, 6),
        "eta2_bad2": round(eta2, 6),
        "alpha_eff": round(alpha_eff, 6),
        "use_pdf_step5": use_pdf_step5,
        "use_tight_nt": use_tight_nt,
        "nu_Nt": round(nu_Nt, 4),
        "Cs": round(Cs, 4),
        "M_0": round(M_0, 4),
        "E_mem": round(E_mem, 2),
        "step5_detail": step5_detail,
        "c1_bounds": {k: round(v, 2) for k, v in c1_bounds.items()},
        "c1_dominant": c1_dom,
        "c1_min": round(c1_min, 2),
        "c1_chosen": round(c1, 2),
        "csum_required": round(csum_req, 2),
        "log10_C_sum": round(log10_csum, 3),
        "log10_C_tot": round(log10_ctot, 3),
        "margins": {k: round(mg, 6) for k, (_, mg) in conds.items()},
    }


def optimize_gamma_and_K(
    name: str,
    eps: float,
    r: float,
    j: float,
    m: float,
    A_w: float,
    B: float,
    A_Q: float,
    A_op: float,
    A_0: float,
    use_tight_nt: bool = True,
) -> dict:
    """Grid-search optimal (K, gamma) minimizing log10(C_tot)."""
    k_min = math.floor((m + A_op) / j) + 1
    best = None
    g_lo = 3.0 + 2.0 * eps + 0.02
    for K in range(k_min, k_min + 6):
        for step in range(0, 600):
            gamma = g_lo + step * 0.01
            res = eval_polylog_scenario(
                name=name, eps=eps, r=r, j=j, m=m,
                A_w=A_w, B=B, A_Q=A_Q, A_op=A_op, A_0=A_0,
                K=K, gamma=gamma, use_pdf_step5=False, use_tight_nt=use_tight_nt,
            )
            if res.get("feasible"):
                if best is None or res["log10_C_tot"] < best["log10_C_tot"]:
                    best = res
    assert best is not None
    return best


def verify_track_3a() -> dict:
    # 1. S21-3 sketch baseline (uses PDF A_1=59.5, alpha=1/4, gamma=9, K=360, j=0.1, r=0.5, m=0.65)
    # Note: S21-3 had K*j = 36 > m + 2*A_op = 30.65, and quoted C_1 = 3.89e6 (let's record both formula & exact S21-3 log10)
    s21_3 = eval_polylog_scenario(
        "S21_3_sketch_baseline",
        eps=1.0, r=0.5, j=0.1, m=0.65,
        A_w=2.0, B=4.0, A_Q=10.0, A_op=15.0, A_0=20.0,
        K=360, gamma=9.0, use_pdf_step5=True, use_tight_nt=True,
    )
    # Also compute S21-3's exact quoted C_tot = 2 * 3.89e6 * sum_{i=0}^{359} 9^i
    s21_3_quoted_log10 = log10_geom_sum(3.89e6, 9.0, 360) + math.log10(2.0)

    # 2. Verbatim Xu Lean hgap (C_{i+1} >= 16 K C_i), r=0.5, j=0.01, m=2.0, A_w=2.0
    # Need K * 0.01 > 2 + 15 = 17 => K = 1701
    xu_hgap_K = 1701
    xu_hgap_gamma = 16.0 * xu_hgap_K
    xu_hgap = eval_polylog_scenario(
        "Xu_Lean_verbatim_hgap16K",
        eps=1.0, r=0.5, j=0.01, m=2.0,
        A_w=2.0, B=4.0, A_Q=10.0, A_op=15.0, A_0=15.01,
        K=xu_hgap_K, gamma=xu_hgap_gamma, use_pdf_step5=False, use_tight_nt=False,
    )

    # 3. Tightened Xu Lean eps=1.0, A_w=2.0 (A_Q=10, B=4, A_op=15, A_0=15.01), verbatim nu_Nt=7
    opt_eps1_aw2_nt7 = optimize_gamma_and_K(
        "Xu_Lean_opt_eps1_Aw2_nt7",
        eps=1.0, r=0.499, j=0.49, m=0.505,
        A_w=2.0, B=4.0, A_Q=10.0, A_op=15.0, A_0=15.01, use_tight_nt=False,
    )

    # 4. Tightened Xu Lean eps=1.0, A_w=2.0, tight nu_Nt = 2(r+m+0.01)
    opt_eps1_aw2 = optimize_gamma_and_K(
        "Xu_Lean_opt_eps1_Aw2_tightNt",
        eps=1.0, r=0.499, j=0.49, m=0.505,
        A_w=2.0, B=4.0, A_Q=10.0, A_op=15.0, A_0=15.01, use_tight_nt=True,
    )

    # 5. Tightened Xu Lean eps=1.0, A_w=1.01 (A_Q=7.03, B=3.01, A_op=11.03, A_0=11.04)
    opt_eps1_aw101 = optimize_gamma_and_K(
        "Xu_Lean_opt_eps1_Aw101_tightNt",
        eps=1.0, r=0.499, j=0.49, m=0.505,
        A_w=1.01, B=3.01, A_Q=7.03, A_op=11.03, A_0=11.04, use_tight_nt=True,
    )

    # 6. Tightened Xu Lean eps=0.05, A_w=1.01
    opt_eps005_aw101 = optimize_gamma_and_K(
        "Xu_Lean_opt_eps005_Aw101_tightNt",
        eps=0.05, r=0.499, j=0.49, m=0.505,
        A_w=1.01, B=3.01, A_Q=7.03, A_op=11.03, A_0=11.04, use_tight_nt=True,
    )

    # 7. Tightened Xu Lean eps=0.01, A_w=1.01
    opt_eps001_aw101 = optimize_gamma_and_K(
        "Xu_Lean_opt_eps001_Aw101_tightNt",
        eps=0.01, r=0.499, j=0.49, m=0.505,
        A_w=1.01, B=3.01, A_Q=7.03, A_op=11.03, A_0=11.04, use_tight_nt=True,
    )

    # 8. Also check eps=1.0 with fixed Xu alpha=1/4 (gamma=9.0) at optimal K, r, j, m
    opt_eps1_gamma9_aw101 = eval_polylog_scenario(
        "Xu_Lean_eps1_gamma9_Aw101_tightNt",
        eps=1.0, r=0.499, j=0.49, m=0.505,
        A_w=1.01, B=3.01, A_Q=7.03, A_op=11.03, A_0=11.04,
        K=24, gamma=9.0, use_pdf_step5=False, use_tight_nt=True,
    )

    # 9. Hard lower bound without modifying Bad2 union bound (gamma > 3) and O_j^(ind)
    # j < r, r + j < 1 => j < 0.5; m > r > j;
    # A_w > 1 => A_Q = 3 A_w + 4 > 7 => A_op >= A_Q + 4 > 11
    # K j > m + A_op > 0.5 + 11 = 11.5 => K > 11.5 / 0.5 = 23 => K >= 24
    # Even ignoring Item 3 completely (C_1 >= 1), gamma > 3 => C_tot > 3^{23} = 9.4e10
    # Including Step 5 alone (E = 8*11 + 3 + 7 = 98, C_1 > 25*(6*98+3) = 14775):
    lb_step5_c1 = 25.0 * (6.0 * (8.0 * 11.0 + 3.0 + 7.0) + 3.0)
    lb_geom_only = log10_geom_sum(1.0, 3.0, 24)
    lb_with_step5 = log10_geom_sum(lb_step5_c1, 3.0, 24)
    # Also even if someone removed Assembly's 3 A_w + 4 and used absolute minimum A_Q > 2 (for B=0)
    # and A_op > 6 => K > 13 => K >= 14: 3^13 * 1 = 1.59e6, with Step 5 C_1 > 13325 => 2.13e10
    lb_hyp_b0_c1 = 25.0 * (6.0 * (8.0 * 6.0 + 3.0 + 2.0) + 3.0)
    lb_hyp_b0 = log10_geom_sum(lb_hyp_b0_c1, 3.0, 14)

    # 10. Fixed-ratio (L^{C_i}, 2 L^{C_i}] No-Go witness across K = 1..1000
    fixed_ratio_nogo = []
    for K in [1, 2, 5, 10, 24, 50, 100, 360, 1000]:
        a_w_req = K + 1.0
        a_q_req = 3.0 * a_w_req + 4.0      # Assembly: A_Q = 3 A_w + 4
        a_q_req_b0 = 2.0 * a_w_req         # Even if B = 0 in Cauchy-Schwarz
        max_kj = 0.5 * K                   # ccl_pow_le (j < r) + LayMain (r + j < 1) => j < 0.5
        a_op_req = a_q_req + 4.0
        a_op_req_b0 = a_q_req_b0 + 4.0
        fixed_ratio_nogo.append({
            "K": K,
            "A_w_gt": a_w_req,
            "A_Q_gt_assembly": a_q_req,
            "A_op_gt_assembly": a_op_req,
            "max_Kj_sup": max_kj,
            "gap_Kj_minus_Aop_assembly": max_kj - a_op_req,
            "gap_Kj_minus_Aop_even_B0": max_kj - a_op_req_b0,
            "feasible": (max_kj > a_op_req_b0),
        })
    assert all(not row["feasible"] for row in fixed_ratio_nogo)

    return {
        "s21_3_quoted_log10_C_tot": round(s21_3_quoted_log10, 3),
        "scenarios": [
            s21_3,
            xu_hgap,
            opt_eps1_aw2_nt7,
            opt_eps1_aw2,
            opt_eps1_aw101,
            opt_eps1_gamma9_aw101,
            opt_eps005_aw101,
            opt_eps001_aw101,
        ],
        "lower_bounds_unmodified_bad2": {
            "K_min_assembly_Aw_gt_1": 24,
            "gamma_inf_eps_to_0": 3.0,
            "log10_3_pow_23_ignoring_C1": round(lb_geom_only, 3),
            "step5_C1_floor_Aw_gt_1": round(lb_step5_c1, 1),
            "log10_C_tot_floor_step5_only": round(lb_with_step5, 3),
            "lt_1e6_possible": False,
            "lt_1e3_possible": False,
            "even_hypothetical_B0_K14_step5_log10": round(lb_hyp_b0, 3),
            "note": "Exact Lean Item 3 + Bad2 minimum at eps=0.01 is log10(C_tot) = "
                    f"{opt_eps001_aw101['log10_C_tot']}; dropping Item 3 and taking eps->0+ "
                    f"still leaves log10(C_tot) > {round(lb_with_step5, 3)} >> 6.",
        },
        "fixed_ratio_2_nogo": fixed_ratio_nogo,
    }


# ---------------------------------------------------------------------------
# Track 3B: F_5[T] prime-polynomial Mertens & Quantifier-Order No-Go
# ---------------------------------------------------------------------------

def mobius(n: int) -> int:
    if n == 1:
        return 1
    mu = 1
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            temp //= d
            if temp % d == 0:
                return 0
            mu = -mu
        d += 1
    if temp > 1:
        mu = -mu
    return mu


def count_monic_irred(q: int, d: int) -> int:
    """Exact necklace formula I_q(d) = (1/d) sum_{k | d} mu(d/k) q^k."""
    total = 0
    for k in range(1, d + 1):
        if d % k == 0:
            total += mobius(d // k) * (q**k)
    assert total % d == 0
    return total // d


def verify_track_3b() -> dict:
    q = 5
    logq = math.log(q)
    log2 = math.log(2.0)

    # 1. Exact V_y = sum_{d = y+1}^{2y} I_5(d) / 5^d -> log 2
    max_d = 160
    inv_terms = [count_monic_irred(q, d) / (q**d) for d in range(1, max_d + 1)]
    vy_checks = []
    for y in [4, 8, 16, 32, 64, 80]:
        s = sum(inv_terms[y : 2 * y])  # indices y..2y-1 correspond to degrees y+1..2y
        vy_checks.append({
            "y": y,
            "band_deg": f"({y}, {2 * y}]",
            "V_y_exact": round(s, 8),
            "target_log2": round(log2, 8),
            "abs_err": round(abs(s - log2), 8),
        })

    # 2. Quantifier-order No-Go table for fixed kappa > 0, n -> inf
    # Most generous conceivable constants: K = 26, c_1 = 1, c_sum = 26 (IGNORING Bad2 gap!),
    # deg D = K * J * kappa * n <= 0.20 * n => J_max = floor(0.20 / (K * kappa)).
    # Also report realistic Bad2-gapped c_K = 3.5^25 to show J_max = 0 unless kappa < 2e-16!
    K_gen = 26
    gamma_real = 3.5
    cK_real = gamma_real ** (K_gen - 1)
    kappa_max_for_J1_real = 0.20 / (K_gen * cK_real)

    # Also test c_K = 1 (absurdly optimistic) across kappa and n
    nogo_table = []
    for kappa in [1e-3, 1e-6, 1e-12]:
        J_max = math.floor(0.20 / (K_gen * kappa))
        denom_log10 = K_gen * math.log10(J_max + 1)
        for log10_n in [6, 12, 24, 48]:
            n = 10.0**log10_n
            # Holder: (d_0 Y)^{1/(2R)} <= e => 2 R >= deg(d_0 Y) * log q
            # Wait: d_0 Y >= q^{K (J_max + 1) kappa n} (even at c_i = 1!)
            # Actually if J_max = floor(0.20/(K*kappa)), K*(J_max+1)*kappa ~ 0.20!
            deg_d0Y = K_gen * (J_max + 1) * kappa * n
            R_min = 0.5 * deg_d0Y * logq

            # Model A: information-theoretic Markov walk mean: M_cut >= R * K * v (take v = 1/3)
            log10_M_walk = math.log10(R_min * K_gen / 3.0)
            # Model B: minimal chain-length cap cb = 2 R K in MemCut: M_cut >= (2R+1) * K * log2(6RK)
            log10_M_cb2RK = math.log10((2.0 * R_min + 1.0) * K_gen * math.log2(6.0 * R_min * K_gen))
            # Model C: Xu unmodified cb = |allP| ~ q^{2 kappa n}: M_cut >= (2R+1) * K * 2 kappa n * log2(q)
            log10_M_xu = math.log10((2.0 * R_min + 1.0) * K_gen * 2.0 * kappa * n * math.log2(q))

            # (C1) counting modulus ratio deg(S)/n ~ R_min * J_max * kappa (since deg S = R * J * deg p)
            log10_C1_ratio = math.log10(R_min * J_max * kappa)

            nogo_table.append({
                "kappa": kappa,
                "n": f"1e{log10_n}",
                "J_max_cK1": J_max,
                "log10_Jplus1_pow_K": round(denom_log10, 3),
                "log10_R_min": round(math.log10(R_min), 3),
                "log10_Oj_ind_walk": round(log10_M_walk - denom_log10, 3),
                "log10_Oj_ind_cb2RK": round(log10_M_cb2RK - denom_log10, 3),
                "log10_Oj_ind_xu_allP": round(log10_M_xu - denom_log10, 3),
                "log10_C1_degS_over_n": round(log10_C1_ratio, 3),
            })

    # Verify strict divergence of log10_Oj_ind as n grows at fixed kappa
    for kappa in [1e-3, 1e-6, 1e-12]:
        rows = [r for r in nogo_table if r["kappa"] == kappa]
        for key in ["log10_Oj_ind_walk", "log10_Oj_ind_cb2RK", "log10_Oj_ind_xu_allP", "log10_C1_degS_over_n"]:
            diffs = [rows[i + 1][key] - rows[i][key] for i in range(len(rows) - 1)]
            assert all(d > 5.5 for d in diffs), f"Expected divergence for {kappa} {key}: {diffs}"

    # 3. Also evaluate actual realistic Bad2-gapped kappa = 1e-18 (where J_max >= 1)
    kappa_real = 1e-18
    J_max_real = math.floor(0.20 / (K_gen * cK_real * kappa_real))
    real_rows = []
    denom_real = K_gen * math.log10(J_max_real + 1)
    for log10_n in [24, 36, 48, 60]:
        n = 10.0**log10_n
        c_sum_real = (gamma_real**K_gen - 1.0) / (gamma_real - 1.0)
        deg_d0Y_real = (J_max_real + 1) * c_sum_real * kappa_real * n
        R_min_real = 0.5 * deg_d0Y_real * logq
        log10_M_walk_r = math.log10(R_min_real * K_gen / 3.0)
        real_rows.append({
            "kappa": kappa_real,
            "K": K_gen,
            "gamma": gamma_real,
            "c_K": f"{cK_real:.3e}",
            "J_max": J_max_real,
            "n": f"1e{log10_n}",
            "log10_R_min": round(math.log10(R_min_real), 3),
            "log10_Jplus1_pow_K": round(denom_real, 3),
            "log10_Oj_ind_walk": round(log10_M_walk_r - denom_real, 3),
        })

    # 4. Escape-hatch D: y = floor(n^{0.1}), bands inside (n^{0.1}, n^{0.2}]
    # Fixed-ratio bands (V_i = log 2): missing-band mass = 1 - 2^{-K}
    missing_fixed_ratio = {str(K): 1.0 - 2.0 ** (-K) for K in [24, 26, 40, 360]}
    # Wide gapped bands inside (n^{0.1}, n^{0.2}], gamma = 3.5, K = 26:
    # u_i / l_i equalized => sum V_i = 0.1 * log(n) - (K-1) * log(gamma)
    # min V_i = (0.1 * log(n) - 25 * log(3.5)) / 26
    # => e^{-V_i} = 3.5^{25/26} * n^{-0.1/26}
    exp_gap_coeff = gamma_real ** ((K_gen - 1) / K_gen)
    exp_gap_power = 0.1 / K_gen
    n_crossover_below_1 = math.exp(math.log(exp_gap_coeff) / exp_gap_power)
    wide_band_n_samples = []
    for log10_n in [6, 12, 24, 150, 500]:
        log_n = log10_n * math.log(10.0)
        V_each = (0.1 * log_n - (K_gen - 1) * math.log(gamma_real)) / K_gen
        log10_e_minus_V = -V_each / math.log(10.0)
        wide_band_n_samples.append({
            "n": f"1e{log10_n}",
            "V_each": round(V_each, 4),
            "log10_e_minus_V": round(log10_e_minus_V, 4),
            "log10_times_n_1p8_gap": round(log10_e_minus_V + 1.8 * log10_n, 4),
            "log10_times_n_3p6_2Dbox": round(log10_e_minus_V + 3.6 * log10_n, 4),
        })

    # Even unrestricted y = 0: sum_{i=1}^K V_i <= log(n) => max(min V_i) <= log(n)/K => e^{-V_i} >= n^{-1/K}
    # To beat n^{-2} (2D-box unsigned mass q^n vs q^n / n^2) requires 1/K > 2 => K < 0.5 (impossible!).
    return {
        "field": "F_5[T]",
        "V_y_exact_checks": vy_checks,
        "realistic_Bad2_kappa_threshold": {
            "K": K_gen,
            "gamma": gamma_real,
            "c_K": f"{cK_real:.6e}",
            "kappa_max_for_J_ge_1": f"{kappa_max_for_J1_real:.6e}",
        },
        "quantifier_order_nogo_optimistic_cK1": nogo_table,
        "quantifier_order_nogo_realistic_Bad2": real_rows,
        "escape_hatch_y_n01": {
            "missing_band_prob_fixed_ratio_V_log2": missing_fixed_ratio,
            "wide_gapped_band_K26_gamma3p5": {
                "prefactor": round(exp_gap_coeff, 6),
                "decay_exponent": round(exp_gap_power, 6),
                "log10_n_where_e_minus_V_lt_1": round(math.log10(n_crossover_below_1), 2),
                "samples": wide_band_n_samples,
            },
            "unrestricted_y0_obstruction": "sum V_i <= log n => max(min V_i) <= (log n)/K => e^{-V_i} >= n^{-1/K} >> n^{-2} for all K >= 1.",
        },
    }


def main() -> None:
    primes = sieve_primes(2_000_000)
    mertens = verify_mertens_bands(primes)
    track_3a = verify_track_3a()
    track_3b = verify_track_3b()

    payload = {
        "author": "nap",
        "track_3a_mertens_bands": mertens,
        "track_3a_polylog_cofactor": track_3a,
        "track_3b_f5_score_kappa": track_3b,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    # Compact summary stdout
    print(f"Wrote {OUT_JSON.name} ({OUT_JSON.stat().st_size} bytes)")
    print("\n--- Track 3A: Mertens (L^C, L^{2C}] vs (L^C, 2 L^C] ---")
    print("eps=1.0 (L=100, C=1.5):", mertens["poly_eps1"][-1])
    print("eps=0.2 (L=100, C=2.5):", mertens["poly_eps_small"][2])
    print("fixed-2 (L=100, C=2.8):", mertens["fixed_ratio_2"][-1])

    print("\n--- Track 3A: Polylog C_tot scenarios ---")
    print(f"S21-3 quoted log10(C_tot) = {track_3a['s21_3_quoted_log10_C_tot']}")
    for sc in track_3a["scenarios"]:
        if sc.get("feasible"):
            print(
                f"  {sc['name']:34s} | eps={sc['eps']:<4} K={sc['K']:<4} "
                f"gamma={sc['gamma']:<7.2f} alpha={sc['alpha_eff']:.4f} "
                f"C1={sc['c1_chosen']:<12.1f} log10(C_tot)={sc['log10_C_tot']:.3f} "
                f"dom={sc['c1_dominant']}"
            )
        else:
            print(f"  {sc['name']:34s} | INFEASIBLE: {sc.get('failed_structural') or sc.get('reason')}")
    print("Lower bounds (unmodified Bad2):", track_3a["lower_bounds_unmodified_bad2"])

    print("\n--- Track 3B: F_5[T] V_y checks ---")
    print("  y=80:", track_3b["V_y_exact_checks"][-1])
    print("  Realistic Bad2 kappa_max for J>=1:", track_3b["realistic_Bad2_kappa_threshold"]["kappa_max_for_J_ge_1"])
    print("  Sample nogo (kappa=1e-6, cK=1):")
    for row in track_3b["quantifier_order_nogo_optimistic_cK1"]:
        if row["kappa"] == 1e-6:
            print("   ", row)
    print("  Escape hatch y=n^{0.1}, K=26, gamma=3.5:")
    print("    log10(n) where e^{-V} < 1:", track_3b["escape_hatch_y_n01"]["wide_gapped_band_K26_gamma3p5"]["log10_n_where_e_minus_V_lt_1"])
    print("    n=1e150:", track_3b["escape_hatch_y_n01"]["wide_gapped_band_K26_gamma3p5"]["samples"][3])


if __name__ == "__main__":
    main()
