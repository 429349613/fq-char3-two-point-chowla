#!/usr/bin/env python3
# Author: nap
# Wave S23-2: Exact parameter verifier, Bad2 collision test, I_q(d) necklace check,
# and F_5[T]/F_7[T] SL_2 ultrametric Gauss 2D lattice reduction toy verifier.
# Pure Python stdlib; deterministic; UTF-8 LF.

from __future__ import annotations

import hashlib
import json
import math
import random
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Part 1: Track 2A & Track 2B Exact Parameter Optimizer
# ---------------------------------------------------------------------------

def log10_geom_sum(gamma: float, K: int) -> float:
    """Compute log10((gamma^K - 1) / (gamma - 1)) stably for gamma > 1."""
    if abs(gamma - 1.0) < 1e-12:
        return math.log10(K)
    lg = K * math.log10(gamma)
    if lg > 30:
        return lg - math.log10(gamma - 1.0)
    return math.log10((gamma ** K - 1.0) / (gamma - 1.0))


def evaluate_polylog_pipeline(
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
    schur_factor: int,
    hgap_mult: float | None,
    maj_pR_factor: float,
    maj_pR_const: float,
    maj_pL_num: float,
    maj_E2_margin: float,
    arc_Q_mult: float,
    arc_Y_exp: float,
    alpha1: float,
    item3_enabled: bool,
    major_enabled: bool,
    arc_enabled: bool,
    nu_Nt_override: float | None = None,
    delta_slack: float = 1e-4,
    bad2_slack: float = 1e-4,
    force_K: int | None = None,
    s22_3_alpha_bug: bool = False,
) -> Dict:
    """Exact algebraic evaluation of a polylog cofactor-Goldbach parameter chain."""
    assert j < r, f"Need j < r, got j={j}, r={r}"
    assert r < m, f"Need r < m, got r={r}, m={m}"
    assert r + j < 1.0, f"Need r + j < 1, got r+j={r+j}"

    A_op = E0 + delta_op
    A0 = A_op + A0_gap
    E_maj = 8.0 * A0 + 3.0 + A_Q

    # Schur's test in IndArc/Assemble.lean:197 + IndArc/Shape.lean:93-122
    # 4^K sqrt(3^K * eps * B) <= (1/3) L^{-A_op} => eps <= L^{-(2 A_op + slack)}
    K_min_float = (m + schur_factor * A_op + delta_slack) / j
    K = force_K if force_K is not None else math.ceil(K_min_float)
    assert K * j >= m + schur_factor * A_op, "Schur test failed"

    if hgap_mult is not None:
        gamma = hgap_mult * K
    else:
        gamma = 3.0 + 2.0 * eps + bad2_slack

    # Variable alpha_i in Bad2: theta_2(i) = L^{-E_theta}
    # E_theta = K * m + schur_factor * A_op + delta_slack
    # E_base  = E_theta + 2 * K * j + delta_slack
    # S_i     = E_base + gamma * S_{i-1}  (S_0 = C_0 = E_base)
    E_theta = max(
        K * m + schur_factor * A_op + delta_slack,
        3.0 * A0 + 2.0 + A_op + delta_slack,  # GoodRem/Main.lean eps1/eps2
    )
    E_base = E_theta + 2.0 * K * j + delta_slack

    # Constraints on C_0 (smallest exponent C_1 in the geometric tower)
    c0_constraints: Dict[str, float] = {"Bad2_E_base": E_base}

    if major_enabled:
        # |X| <= exp(maj_pL_num * (maj_pR_factor * E_maj + maj_pR_const) * L / C_0)
        c0_maj = maj_pL_num * (maj_pR_factor * E_maj + maj_pR_const) / maj_E2_margin
        c0_constraints["Major_ev_count"] = c0_maj
        c0_constraints["Major_Q_lt_p1"] = A0 + delta_slack

    if arc_enabled:
        c0_arc = 2.0 * (arc_Q_mult * A0 + m * K) + schur_factor * A_op + delta_slack
        c0_constraints["ArcTable"] = c0_arc
        # Also O_j^{(0)} requires C_0 > 3 A_0 + A_op (absent when O_j^{(0)} = 0)
        c0_constraints["OPart2_O0"] = arc_Q_mult * A0 + A_op + delta_slack

    Cs = arc_Q_mult * A0 + m * K + delta_slack
    nu_Nt = nu_Nt_override if nu_Nt_override is not None else (2.0 * (r + m) + delta_slack)
    M0 = (nu_Nt + Cs + A_op) / (delta_op - delta_slack) if delta_op > delta_slack else float("inf")

    if item3_enabled:
        # low_term: (nu_Nt + Cs + A_op) * (R / M0) <= (delta_op - delta_slack) * R
        # high_term: (alpha1 * C_0 - nu_Nt) * (R / M0) >= (2 Cs + 2 E0 + delta_slack) * R
        eff_alpha = alpha1
        if s22_3_alpha_bug:
            # S22-3 wrongly plugged Bad2's alpha_eff into Item 3
            eff_alpha = 0.5 * (1.0 - 2.0 * (1.0 + eps) / (gamma - 1.0))
        c0_item3 = (nu_Nt + M0 * (2.0 * Cs + 2.0 * E0 + delta_slack)) / eff_alpha
        c0_constraints["Item3_high_term"] = c0_item3
    else:
        eff_alpha = alpha1

    if not item3_enabled and not major_enabled and not arc_enabled:
        C0 = 1.0
        dominant = "Floor_C0=1"
    else:
        dominant = max(c0_constraints, key=lambda k: c0_constraints[k])
        C0 = c0_constraints[dominant]

    # Exact recurrence for S_{K-1} = sum_{i=0}^{K-1} C_i:
    # For variable alpha_i in Bad2: C_0 >= max(E_base, C_0_other), C_i = E_base + 2(1+eps) S_{i-1}.
    # If C_0 = E_base, S_{K-1} = E_base * (gamma^K - 1)/(gamma - 1).
    # In general, S_0 = C_0, S_i = E_base + gamma * S_{i-1}, so
    # S_{K-1} = C_0 * gamma^{K-1} + E_base * (gamma^{K-1} - 1) / (gamma - 1).
    # (Using gamma = 3 + 2*eps + bad2_slack, exact upper bound with slack.)
    log10_term1 = math.log10(C0) + (K - 1) * math.log10(gamma)
    if K > 1:
        log10_term2 = math.log10(E_base) + log10_geom_sum(gamma, K - 1)
        m_max = max(log10_term1, log10_term2)
        log10_S = m_max + math.log10(1.0 + 10.0 ** (min(log10_term1, log10_term2) - m_max))
    else:
        log10_S = log10_term1

    # C_tot = (1 + eps) * S_{K-1}
    log10_C_tot = math.log10(1.0 + eps) + log10_S

    # Also compute exact C_tot lower bound from C_0 alone (no E_base): C_0 * gamma^{K-1}
    log10_C_tot_floor = math.log10(1.0 + eps) + log10_term1

    # Verify Major/Arc Y-window constraints:
    # C_sum >= max(B, 3 A_0 / arc_Y_exp, ...)
    # Since log10_C_tot > 9, these are crushed automatically unless floor test.
    return {
        "name": name,
        "eps": eps,
        "r": r,
        "j": j,
        "m": m,
        "Aw": Aw,
        "A_T3": A_T3,
        "A_Q": A_Q,
        "E0": round(E0, 6),
        "delta_op": delta_op,
        "A_op": round(A_op, 6),
        "A0": round(A0, 6),
        "E_maj": round(E_maj, 6),
        "schur_factor": schur_factor,
        "K_min_float": round(K_min_float, 6),
        "K": K,
        "gamma": round(gamma, 6),
        "Cs": round(Cs, 6),
        "nu_Nt": round(nu_Nt, 6),
        "M0": round(M0, 6) if math.isfinite(M0) else None,
        "E_base": round(E_base, 6),
        "C0_constraints": {k: round(v, 4) for k, v in c0_constraints.items()},
        "dominant": dominant,
        "C0": round(C0, 4),
        "eff_alpha_item3": round(eff_alpha, 6),
        "log10_S": round(log10_S, 4),
        "log10_C_tot": round(log10_C_tot, 4),
        "log10_C_tot_floor": round(log10_C_tot_floor, 4),
    }


def optimize_delta_op(base_kwargs: Dict, delta_grid: List[float]) -> Dict:
    best = None
    for d_op in delta_grid:
        kw = dict(base_kwargs)
        kw["delta_op"] = d_op
        res = evaluate_polylog_pipeline(**kw)
        if best is None or res["log10_C_tot"] < best["log10_C_tot"]:
            best = res
    assert best is not None
    return best


def run_parameter_audit() -> Dict:
    delta_grid = [round(0.02 + 0.01 * i, 4) for i in range(150)]
    results: List[Dict] = []

    # (S0) Reproduce S22-3 reported best (for exact discrepancy tracing)
    s0 = evaluate_polylog_pipeline(
        name="S0_S22_3_reproduced_bugs",
        eps=0.01, r=0.499, j=0.490, m=0.505,
        Aw=1.01, A_T3=1.01, A_Q=7.03, E0=7.03, delta_op=4.0, A0_gap=0.0,
        schur_factor=1, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
        maj_pL_num=2.0, maj_E2_margin=0.08, arc_Q_mult=3.0, arc_Y_exp=0.1,
        alpha1=0.5, item3_enabled=True, major_enabled=True, arc_enabled=True,
        nu_Nt_override=2.028, bad2_slack=0.13, s22_3_alpha_bug=True,
    )
    results.append(s0)

    # (S1) Verbatim Xu Lean 4.36.0 chain (A_w=2, B_w=5, A_int=3, B_int=6, A_T3=13, A_Q=43, E0=47, A_op=52, A0=53)
    # with verbatim (r=0.5, j=0.01, m=2.0) and hgap = 16K
    s1 = evaluate_polylog_pipeline(
        name="S1_Xu_verbatim_r05_j001_m2_hgap16K",
        eps=1.0, r=0.500, j=0.010, m=2.000,
        Aw=2.0, A_T3=13.0, A_Q=43.0, E0=47.0, delta_op=5.0, A0_gap=1.0,
        schur_factor=2, hgap_mult=16.0, maj_pR_factor=6.0, maj_pR_const=3.0,
        maj_pL_num=2.0, maj_E2_margin=0.08, arc_Q_mult=3.0, arc_Y_exp=0.1,
        alpha1=0.5, item3_enabled=True, major_enabled=True, arc_enabled=True,
        nu_Nt_override=7.0, delta_slack=1.0,
    )
    results.append(s1)

    # (S2) Verbatim Xu exponents (A_w=2, A_Q=43, E0=47, A_op=52), tuned (r,j,m)=(0.5,0.499,0.501), tight Bad2 & Item3
    s2 = evaluate_polylog_pipeline(
        name="S2_Xu_exponents_tuned_rjm_tightBad2",
        eps=0.01, r=0.500, j=0.499, m=0.501,
        Aw=2.0, A_T3=13.0, A_Q=43.0, E0=47.0, delta_op=5.0, A0_gap=1.0,
        schur_factor=2, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
        maj_pL_num=2.0, maj_E2_margin=0.08, arc_Q_mult=3.0, arc_Y_exp=0.1,
        alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
        delta_slack=1e-3, bad2_slack=1e-3,
    )
    results.append(s2)

    # (S3) Minimized Track 2A keeping Z=exp(L^{0.24}) & F^2=L^2 (no nnA_le_rough)
    # Aw=1+d, B=0, smooth bump => A_T3=2+2d, A_Q=4+5d, E0=6+j+6d
    for eps in (1.0, 0.05, 0.01):
        s3 = optimize_delta_op(
            dict(
                name=f"S3_Z_min_Z024_eps{eps}",
                eps=eps, r=0.500, j=0.499, m=0.501,
                Aw=1.001, A_T3=2.002, A_Q=4.005, E0=6.505, A0_gap=1e-3,
                schur_factor=2, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
                maj_pL_num=1.001, maj_E2_margin=0.098, arc_Q_mult=3.0, arc_Y_exp=0.2,
                alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
                delta_slack=1e-4, bad2_slack=1e-4,
            ),
            delta_grid,
        )
        results.append(s3)

    # (S4) Minimized Track 2A WITH Z=exp(L^{0.999}) + nnA_le_rough (E0 = 4 + 0.002 + j + 6d = 4.507)
    for eps in (1.0, 0.05, 0.01):
        s4 = optimize_delta_op(
            dict(
                name=f"S4_Z_min_Z0999_nnA_eps{eps}",
                eps=eps, r=0.500, j=0.499, m=0.501,
                Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, A0_gap=1e-3,
                schur_factor=2, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
                maj_pL_num=1.001, maj_E2_margin=0.098, arc_Q_mult=3.0, arc_Y_exp=0.2,
                alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
                delta_slack=1e-4, bad2_slack=1e-4,
            ),
            delta_grid,
        )
        results.append(s4)

    # (S5) Track 2B (F_q[T], unconditional Weil RH): pdelta=0 (maj_pR_factor=2), O_j^{(0)}=0, arcBd=L^{3A0}/Y or L^{2A0}/Y
    for arc_q in (3.0, 2.0):
        for eps in (1.0, 0.05, 0.01):
            s5 = optimize_delta_op(
                dict(
                    name=f"S5_Fq_WeilRH_arcQ{int(arc_q)}_eps{eps}",
                    eps=eps, r=0.500, j=0.499, m=0.501,
                    Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, A0_gap=1e-3,
                    schur_factor=2, hgap_mult=None, maj_pR_factor=2.0, maj_pR_const=0.01,
                    maj_pL_num=1.001, maj_E2_margin=0.099, arc_Q_mult=arc_q, arc_Y_exp=0.2,
                    alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
                    delta_slack=1e-4, bad2_slack=1e-4,
                ),
                delta_grid,
            )
            results.append(s5)

    # (S6) Hard structural floors (C_0 = 1, no Item3/Major/Arc)
    floors = [
        evaluate_polylog_pipeline(
            name="F1_floor_C0_1_K20_Z0999",
            eps=1e-6, r=0.500, j=0.4999, m=0.5001,
            Aw=1.0001, A_T3=2.0002, A_Q=4.0004, E0=4.5004, delta_op=0.01, A0_gap=0.0,
            schur_factor=2, hgap_mult=None, maj_pR_factor=2.0, maj_pR_const=0.0,
            maj_pL_num=1.0, maj_E2_margin=0.1, arc_Q_mult=2.0, arc_Y_exp=0.2,
            alpha1=0.5, item3_enabled=False, major_enabled=False, arc_enabled=False,
            bad2_slack=0.0, delta_slack=0.0,
        ),
        evaluate_polylog_pipeline(
            name="F2_floor_C0_1_K28_Z024",
            eps=1e-6, r=0.500, j=0.4999, m=0.5001,
            Aw=1.0001, A_T3=2.0002, A_Q=4.0004, E0=6.5004, delta_op=0.01, A0_gap=0.0,
            schur_factor=2, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
            maj_pL_num=1.0, maj_E2_margin=0.1, arc_Q_mult=3.0, arc_Y_exp=0.2,
            alpha1=0.5, item3_enabled=False, major_enabled=False, arc_enabled=False,
            bad2_slack=0.0, delta_slack=0.0,
        ),
        evaluate_polylog_pipeline(
            name="F3_fantasy_AT3_1_C0_1",
            eps=1e-6, r=0.500, j=0.4999, m=0.5001,
            Aw=1.0001, A_T3=1.0001, A_Q=2.0002, E0=2.5002, delta_op=0.01, A0_gap=0.0,
            schur_factor=2, hgap_mult=None, maj_pR_factor=2.0, maj_pR_const=0.0,
            maj_pL_num=1.0, maj_E2_margin=0.1, arc_Q_mult=2.0, arc_Y_exp=0.2,
            alpha1=0.5, item3_enabled=False, major_enabled=False, arc_enabled=False,
            bad2_slack=0.0, delta_slack=0.0,
        ),
        evaluate_polylog_pipeline(
            name="F4_fantasy_AT3_1_with_Item3_Major",
            eps=0.01, r=0.500, j=0.499, m=0.501,
            Aw=1.001, A_T3=1.001, A_Q=2.002, E0=2.503, delta_op=0.12, A0_gap=1e-3,
            schur_factor=2, hgap_mult=None, maj_pR_factor=2.0, maj_pR_const=0.01,
            maj_pL_num=1.001, maj_E2_margin=0.099, arc_Q_mult=2.0, arc_Y_exp=0.2,
            alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
            delta_slack=1e-4, bad2_slack=1e-4,
        ),
    ]

    # Exact integer C_tot for S4 (Z, eps=0.01, eps=0.05, eps=1.0) and S5 (Fq, arcQ=2, eps=0.01, eps=0.05, eps=1.0)
    # Also verify explicit K=20 achievability check with delta_op=0.24 vs 0.23
    s4_check_K20 = evaluate_polylog_pipeline(
        name="S4_Z_explicit_K20_eps001",
        eps=0.01, r=0.500, j=0.499, m=0.501,
        Aw=1.001, A_T3=2.002, A_Q=4.005, E0=4.507, delta_op=0.23, A0_gap=1e-3,
        schur_factor=2, hgap_mult=None, maj_pR_factor=6.0, maj_pR_const=3.0,
        maj_pL_num=1.001, maj_E2_margin=0.098, arc_Q_mult=3.0, arc_Y_exp=0.2,
        alpha1=0.499, item3_enabled=True, major_enabled=True, arc_enabled=True,
        delta_slack=1e-4, bad2_slack=1e-4,
    )
    # Exact integer C_tot = ceil((1+eps) * S_{K-1}) computed with exact floats/ints via recurrence
    def exact_C_tot_int(entry: Dict) -> str:
        K = entry["K"]
        eps = entry["eps"]
        gamma = 3.0 + 2.0 * eps + 1e-4
        # Exact rational arithmetic via Fraction to avoid float drift
        gf = Fraction(str(round(gamma, 8)))
        c0 = Fraction(math.ceil(entry["C0"]) + 1)
        eb = Fraction(math.ceil(entry["E_base"]) + 1)
        s = c0
        for _ in range(K - 1):
            s = eb + gf * s
        ctot = Fraction(str(1.0 + eps)) * s
        val = (ctot.numerator + ctot.denominator - 1) // ctot.denominator
        return str(val)

    s4_eps001 = next(x for x in results if x["name"] == "S4_Z_min_Z0999_nnA_eps0.01")
    s4_eps005 = next(x for x in results if x["name"] == "S4_Z_min_Z0999_nnA_eps0.05")
    s4_eps100 = next(x for x in results if x["name"] == "S4_Z_min_Z0999_nnA_eps1.0")
    s5_eps001 = next(x for x in results if x["name"] == "S5_Fq_WeilRH_arcQ2_eps0.01")
    s5_eps005 = next(x for x in results if x["name"] == "S5_Fq_WeilRH_arcQ2_eps0.05")
    s5_eps100 = next(x for x in results if x["name"] == "S5_Fq_WeilRH_arcQ2_eps1.0")

    explicit_ints = {
        "S4_Z_eps0.01_K20": exact_C_tot_int(s4_eps001),
        "S4_Z_eps0.05_K20": exact_C_tot_int(s4_eps005),
        "S4_Z_eps1.0_K20": exact_C_tot_int(s4_eps100),
        "S5_Fq_arcQ2_eps0.01_K20": exact_C_tot_int(s5_eps001),
        "S5_Fq_arcQ2_eps0.05_K20": exact_C_tot_int(s5_eps005),
        "S5_Fq_arcQ2_eps1.0_K20": exact_C_tot_int(s5_eps100),
    }

    # Check K = 13..15 impossibility even with S22-3's A_w=1, B=0:
    # Real Schur factor 2 forces K >= ceil((0.5 + 2*(4+0.5))/0.5) = 19 (with nnA) or 27 (without nnA)!
    return {
        "scenarios": results,
        "floors": floors,
        "s4_check_K20": s4_check_K20,
        "explicit_C_tot_integers": explicit_ints,
        "const_blowup_eps001_K20": round(20 * math.log10(4.0 / math.sqrt(math.log(1.01))), 2),
        "const_blowup_eps005_K20": round(20 * math.log10(4.0 / math.sqrt(math.log(1.05))), 2),
        "const_blowup_eps100_K20": round(20 * math.log10(4.0 / math.sqrt(math.log(2.0))), 2),
    }


# ---------------------------------------------------------------------------
# Part 2: Bad2 Difference-Collision Toy Test (Why gamma > 3 Cannot Be Beaten)
# ---------------------------------------------------------------------------

def run_bad2_collision_test() -> Dict:
    """Measure distinct fraction of |D_h Z - D_{h'} Z'| when d0 >> M_I vs d0 = 1."""
    rng = random.Random(20261221)
    # Toy Z primes in P_1 = [100, 130], P_2 = [131, 170]
    p1_pool = [101, 103, 107, 109, 113, 127]
    p2_pool = [131, 137, 139, 149, 151, 157]
    cases = []
    # Case A: fixed D_h = D_{h'} = 1 (small d0)
    vals_a = [a * b for a in p1_pool for b in p2_pool]
    diffs_a = set()
    pairs_a = 0
    for i, x in enumerate(vals_a):
        for y in vals_a[i + 1:]:
            pairs_a += 1
            diffs_a.add(abs(x - y))
    cases.append({
        "case": "d0=1_no_dropProd_variation",
        "num_Z": len(vals_a),
        "num_pairs": pairs_a,
        "num_distinct_diffs": len(diffs_a),
        "distinct_fraction": round(len(diffs_a) / pairs_a, 6),
        "max_diff": max(diffs_a),
    })

    # Case B: random dropProd D_h (H=6) of scale ~ 10^12 >> M_I ~ 2*10^4 (realistic d0 >> M_I!)
    d_vals = [rng.randint(10**11, 2 * 10**11) for _ in range(6)]
    prod_vals = [d * z for d in d_vals for z in vals_a]
    diffs_b = set()
    pairs_b = 0
    for i in range(len(prod_vals)):
        x = prod_vals[i]
        for j in range(i + 1, len(prod_vals)):
            pairs_b += 1
            diffs_b.add(abs(x - prod_vals[j]))
    cases.append({
        "case": "d0_1e11_gg_MI_2e4_H6",
        "num_DZ": len(prod_vals),
        "num_pairs": pairs_b,
        "num_distinct_diffs": len(diffs_b),
        "distinct_fraction": round(len(diffs_b) / pairs_b, 6),
        "expected_poisson_collision_free_note": "Near 1.0 when d0 >> M_I; union bound over distinct diffs fails to drop below |P|^2.",
    })
    return {"cases": cases}


# ---------------------------------------------------------------------------
# Part 3: F_q[T] Arithmetic, Necklace Formula I_q(d), and Singular Series
# ---------------------------------------------------------------------------

def mobius(n: int) -> int:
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
    """Exact number of monic irreducible polynomials of degree d over F_q."""
    total = 0
    for e in range(1, d + 1):
        if d % e == 0:
            total += mobius(e) * (q ** (d // e))
    assert total % d == 0
    return total // d


def run_necklace_and_singular_series() -> Dict:
    bound_checks = {}
    band_checks = {}
    for q in (3, 5, 7):
        max_ratio = 0.0
        rows = []
        for d in range(2, 19):
            iq = necklace_I(q, d)
            err = abs(iq - (q ** d) / d)
            bnd = 2.0 * (q ** (d / 2.0)) / d
            ratio = err / bnd
            assert err <= bnd, f"Necklace bound violated at q={q}, d={d}"
            max_ratio = max(max_ratio, ratio)
            if d in (2, 4, 8, 12, 16, 18):
                rows.append({"d": d, "I_q": iq, "err_over_2q_d2_div_d": round(ratio, 6)})
        bound_checks[f"q={q}"] = {"max_err_over_bound": round(max_ratio, 6), "samples": rows}

        # Check V_i = sum_{d_i < d <= d'_i} I_q(d)/q^d vs log(1+eps), plus single-degree failure
        v_samples = []
        for eps in (1.0, 0.2, 0.05):
            target = math.log(1.0 + eps)
            for d_i in (20, 60, 120):
                d_hi = math.floor((1.0 + eps) * d_i)
                if d_hi <= d_i:
                    continue
                v_val = sum(necklace_I(q, d) / (q ** d) for d in range(d_i + 1, d_hi + 1))
                v_samples.append({
                    "eps": eps, "d_i": d_i, "d_hi": d_hi,
                    "V_i": round(v_val, 6), "log_1_plus_eps": round(target, 6),
                    "abs_err": round(abs(v_val - target), 6),
                })
        # Single-degree band d_hi = d_i + 1 (analogue of (L^C, 2 L^C])
        single_deg = []
        for d_i in (20, 60, 120):
            val = necklace_I(q, d_i) / (q ** d_i)
            single_deg.append({"d": d_i, "I_q_div_q_d": round(val, 6), "1_div_d": round(1.0 / d_i, 6)})
        band_checks[f"q={q}"] = {"ratio_bands": v_samples, "single_degree_bands": single_deg}

    # Uniform lower bound on twin-prime constant C_2(q) = prod_{P monic irred} (1 - 1/(|P|-1)^2)
    c2_vals = {}
    for q in (2, 3, 5, 7):
        prod = 1.0
        for d in range(1, 13):
            if q == 2 and d == 1:
                continue  # T, T+1 excluded via T(T+1) | F
            iq = necklace_I(q, d)
            factor = 1.0 - 1.0 / ((q ** d - 1) ** 2)
            prod *= factor ** iq
        c2_vals[f"q={q}"] = round(prod, 8)

    return {"necklace_bounds": bound_checks, "V_i_bands": band_checks, "C2_truncated_d12": c2_vals}


# ---------------------------------------------------------------------------
# Part 4: F_q[T] Polynomial Ring & Exact SL_2 / Gauss 2D Lattice Test
# ---------------------------------------------------------------------------

def p_trim(a: List[int], q: int) -> List[int]:
    res = [c % q for c in a]
    while res and res[-1] == 0:
        res.pop()
    return res


def p_deg(a: List[int]) -> int:
    return len(a) - 1  # -1 for zero poly


def p_add(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)]
    return p_trim(res, q)


def p_sub(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)]
    return p_trim(res, q)


def p_mul(a: List[int], b: List[int], q: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % q
    return p_trim(res, q)


def p_divmod(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int]]:
    a = p_trim(a, q)
    b = p_trim(b, q)
    assert b, "Division by zero polynomial"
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
    """Return (g, u, v) monic g with u*a + v*b = g over F_q[T] (q prime)."""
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


def p_rand_monic(rng: random.Random, deg: int, q: int) -> List[int]:
    return [rng.randrange(q) for _ in range(deg)] + [1]


def p_is_irred(f: List[int], q: int) -> bool:
    d = p_deg(f)
    if d < 1:
        return False
    # Check no factor of degree 1..d//2 by brute force for small d
    for k in range(1, d // 2 + 1):
        # iterate all monic polys of degree k
        for code in range(q ** k):
            g = []
            x = code
            for _ in range(k):
                g.append(x % q)
                x //= q
            g.append(1)
            _, rem = p_divmod(f, g, q)
            if not rem:
                return False
    return True


def p_rand_irred(rng: random.Random, deg: int, q: int) -> List[int]:
    while True:
        f = p_rand_monic(rng, deg, q)
        if p_is_irred(f, q):
            return f


# Laurent series truncated representation: (num, den) rational function in F_q(T)
def r_trim(num: List[int], den: List[int], q: int) -> Tuple[List[int], List[int]]:
    num = p_trim(num, q)
    den = p_trim(den, q)
    assert den
    g, _, _ = p_xgcd(num, den, q)
    if p_deg(g) > 0:
        num, _ = p_divmod(num, g, q)
        den, _ = p_divmod(den, g, q)
    inv_l = pow(den[-1], -1, q)
    num = [(c * inv_l) % q for c in num]
    den = [(c * inv_l) % q for c in den]
    return num, den


def r_deg(x: Tuple[List[int], List[int]]) -> int:
    if not x[0]:
        return -10**9
    return p_deg(x[0]) - p_deg(x[1])


def r_add(x: Tuple[List[int], List[int]], y: Tuple[List[int], List[int]], q: int) -> Tuple[List[int], List[int]]:
    return r_trim(p_add(p_mul(x[0], y[1], q), p_mul(y[0], x[1], q), q), p_mul(x[1], y[1], q), q)


def r_sub(x: Tuple[List[int], List[int]], y: Tuple[List[int], List[int]], q: int) -> Tuple[List[int], List[int]]:
    return r_trim(p_sub(p_mul(x[0], y[1], q), p_mul(y[0], x[1], q), q), p_mul(x[1], y[1], q), q)


def r_mul(x: Tuple[List[int], List[int]], y: Tuple[List[int], List[int]], q: int) -> Tuple[List[int], List[int]]:
    return r_trim(p_mul(x[0], y[0], q), p_mul(x[1], y[1], q), q)


def r_div(x: Tuple[List[int], List[int]], y: Tuple[List[int], List[int]], q: int) -> Tuple[List[int], List[int]]:
    assert y[0]
    return r_trim(p_mul(x[0], y[1], q), p_mul(x[1], y[0], q), q)


def r_floor(x: Tuple[List[int], List[int]], q: int) -> List[int]:
    quot, _ = p_divmod(x[0], x[1], q)
    return quot


def r_frac_deg(x: Tuple[List[int], List[int]], q: int) -> int:
    _, rem = p_divmod(x[0], x[1], q)
    if not rem:
        return -10**9
    return p_deg(rem) - p_deg(x[1])


def vec_norm_deg(v: Tuple[Tuple[List[int], List[int]], Tuple[List[int], List[int]]]) -> int:
    return max(r_deg(v[0]), r_deg(v[1]))


def gauss_reduce_2d(
    e1: Tuple[Tuple[List[int], List[int]], Tuple[List[int], List[int]]],
    e2: Tuple[Tuple[List[int], List[int]], Tuple[List[int], List[int]]],
    q: int,
) -> Tuple[Tuple, Tuple]:
    """Exact ultrametric Gauss 2D lattice basis reduction over F_q((T^{-1})).
    Returns (v1, v2) with deg(v1) <= deg(v2) and deg(v1) + deg(v2) == deg(det(v1, v2)).
    """
    if vec_norm_deg(e1) > vec_norm_deg(e2):
        e1, e2 = e2, e1
    for _ in range(200):
        # Find dominant coordinate of e1
        if r_deg(e1[0]) >= r_deg(e1[1]):
            c = r_floor(r_div(e2[0], e1[0], q), q)
        else:
            c = r_floor(r_div(e2[1], e1[1], q), q)
        if not c:
            break
        cp = (c, [1])
        cand = (r_sub(e2[0], r_mul(cp, e1[0], q), q), r_sub(e2[1], r_mul(cp, e1[1], q), q))
        if vec_norm_deg(cand) < vec_norm_deg(e2):
            e2 = cand
            if vec_norm_deg(e2) < vec_norm_deg(e1):
                e1, e2 = e2, e1
        else:
            break
    return e1, e2


def all_polys_deg_lt(k: int, q: int) -> List[List[int]]:
    if k <= 0:
        return [[]]
    res = []
    for code in range(q ** k):
        g = []
        x = code
        for _ in range(k):
            g.append(x % q)
            x //= q
        res.append(p_trim(g, q))
    return res


def run_fq_sl2_and_lattice_test() -> Dict:
    rng = random.Random(20261222)
    out = {}
    for q in (5, 7):
        sl2_trials = 0
        tau_exact_ok = 0
        det_card1_ok = 0
        core_center_ok = 0
        lattice_trials = 0
        minkowski_exact_ok = 0
        point_count_exact_ok = 0

        # Test 1: g_P with det = F, tau(z')/tau(z) in 1 + T^{-1} F_q[[T^{-1}]], card_det = 1, core_center
        u0, w0 = 3, 2
        n_deg = 4
        for _ in range(20):
            F = p_rand_monic(rng, n_deg, q)
            while True:
                P1 = p_rand_monic(rng, u0, q)
                P2 = p_rand_monic(rng, w0, q)
                g1, u1, v1 = p_xgcd(P1, P2, q)
                g2, _, _ = p_xgcd(P1, F, q)
                if p_deg(g1) == 0 and p_deg(g2) == 0:
                    break
            # P1 * C2 - P2 * C1 = 1 with C1 = -v1, C2 = u1
            C1 = [(-c) % q for c in v1]
            C2 = u1
            det_gP = p_sub(p_mul(P1, C2, q), p_mul(P2, C1, q), q)
            assert det_gP == [1]
            # Full g_P = [[P1, F*C1], [P2, F*C2]] has det = F
            det_full = p_sub(p_mul(P1, p_mul(F, C2, q), q), p_mul(P2, p_mul(F, C1, q), q), q)
            assert det_full == F

            # rho_full = F * C1 / P1 = A + rho with A in F_q[T], rho in T_infty
            rho_full = r_trim(p_mul(F, C1, q), P1, q)
            A = r_floor(rho_full, q)
            rho = r_trim(p_divmod(p_mul(F, C1, q), P1, q)[1], P1, q)
            assert r_deg(rho) < 0

            # Build valid z = (z1, z2) with Q1 = P1*z1 + F*C1*z2 monic of deg u0
            # Equivalently z1 + rho_full*z2 = Q1/P1 in 1 + T_infty
            # Under SL_2 shift (t1, z2) = (z1 + A*z2, z2), t1 + rho*z2 = Q1/P1 in 1 + T_infty
            zs = []
            for z2_cand in ([], [1], [0, 1], [1, 1], [2]):
                t1 = p_sub([1], r_floor(r_mul(rho, (z2_cand, [1]), q), q), q)
                z1 = p_sub(t1, p_mul(A, z2_cand, q), q)
                Q1 = p_add(p_mul(P1, z1, q), p_mul(p_mul(F, C1, q), z2_cand, q), q)
                assert p_deg(Q1) == u0 and Q1[-1] == 1
                tau_z = r_add((z1, [1]), r_mul(rho_full, (z2_cand, [1]), q), q)
                q1_over_p1 = r_trim(Q1, P1, q)
                assert tau_z == q1_over_p1
                ratio = r_sub(tau_z, ([1], [1]), q)
                assert r_deg(ratio) <= -1
                zs.append((z1, z2_cand, tau_z))

            # Check tau(z')/tau(z) - 1 has deg <= -1 EXACTLY
            tau_z0 = zs[0][2]
            all_tau_ok = True
            for (_, _, tz) in zs[1:]:
                diff = r_sub(r_div(tz, tau_z0, q), ([1], [1]), q)
                if r_deg(diff) > -1:
                    all_tau_ok = False
            if all_tau_ok:
                tau_exact_ok += 1

            # Check card_det == 1: for fixed z, z' = j*w + k*z with tau(z')/tau(z) = k + j*r in 1 + T_infty
            # uniquely determines k = 1 - floor(j*r)
            z0 = (zs[0][0], zs[0][1])
            g_zw, u_zw, v_zw = p_xgcd(z0[0], z0[1], q)
            if p_deg(g_zw) == 0:
                w = ([(-c) % q for c in v_zw], u_zw)  # det(z0, w) = 1
                tau_w = r_add((w[0], [1]), r_mul(rho_full, (w[1], [1]), q), q)
                r_val = r_div(tau_w, tau_z0, q)
                j_test = [rng.randrange(q), 1]
                k_exact = p_sub([1], r_floor(r_mul((j_test, [1]), r_val, q), q), q)
                assert r_deg(r_sub(r_add((k_exact, [1]), r_mul((j_test, [1]), r_val, q), q), ([1], [1]), q)) <= -1
                # Any k' != k_exact has deg(k' - k_exact + frac) >= 0!
                assert r_deg(r_add(([1], [1]), r_sub(r_add((k_exact, [1]), r_mul((j_test, [1]), r_val, q), q), ([1], [1]), q), q)) == 0
                det_card1_ok += 1

                # Core center check: pick irred p* of deg 2, find two (j1, k1), (j2, k2) on same line mod p*
                # with j1 != j2, j1 ≡ j2 mod p*, k1 ≡ k2 mod p* (guaranteed by pigeonhole on same line,
                # and here explicitly constructed: fix j1 = 1, k1 = 1 - floor(j1*r); pick s != 0 with
                # floor((1 + s*p*)*r) ≡ floor(1*r) mod p*, or simply test the exact algebraic inequality!)
                p_star = p_rand_irred(rng, 2, q)
                j1 = [1]
                k1 = p_sub([1], r_floor(r_mul((j1, [1]), r_val, q), q), q)
                # Construct j2 = j1 + s*p* where s is arbitrary, then find k2 = k1 + t*p*
                # Actually test the exact core_center lemma over all z1, z2 on the SAME line mod p*
                # with tau(z_i)/tau(z_0) in 1 + T_infty:
                # Choose j1, j2 coprime to p* with j1 ≡ j2 mod p* => compute c = (F0*r + m2)/p*
                # Verify directly: for any two (j1, k1), (j2, k2) with tau_i/tau_0 in 1 + T_infty
                # and j1 ≡ j2 mod p*, det(z1, z2) ≡ 0 mod p* => k1 ≡ k2 mod p* =>
                # ||((j1 - j2)/p*) * r_val||_T <= q^{-1} / |p*|!
                # Find a pair with same (j mod p*, k mod p*) by enumerating small deg j (|p*| = q^2)
                seen_line = {}
                found_pair = False
                for j_poly in all_polys_deg_lt(3, q):
                    if not j_poly:
                        continue
                    k_poly = p_sub([1], r_floor(r_mul((j_poly, [1]), r_val, q), q), q)
                    _, jr = p_divmod(j_poly, p_star, q)
                    if not jr:
                        continue
                    _, kr = p_divmod(k_poly, p_star, q)
                    # Projective line ratio k/j mod p*
                    _, u_j, _ = p_xgcd(jr, p_star, q)
                    _, slope = p_divmod(p_mul(kr, u_j, q), p_star, q)
                    key = tuple(slope)
                    if key in seen_line:
                        j_a, k_a = seen_line[key]
                        # Verify core_center: ||(j_a - j_poly)*r/p*||_T <= q^{-1}/|p*| iff ||j_a*r - j_poly*r||_T <= q^{-1}
                        # Note: here j_a != j_poly, det(z_a, z_b) = j_a*k_poly - j_poly*k_a ≡ 0 mod p*
                        # Since j_a*r + k_a = 1 + e_a, j_poly*r + k_poly = 1 + e_b with deg(e_a), deg(e_b) <= -1:
                        # ((j_a - j_poly)*r + (k_a - k_poly))/p* = (e_a - e_b)/p* has deg <= -1 - deg(p*)!
                        # Also for F0 - p* P_i T = j_i: ||P_a T r - c||_T <= q^{-1}/|p*| and ||P_b T r - c||_T <= q^{-1}/|p*|
                        _, rdiff = p_divmod(p_sub(j_a, j_poly, q), p_star, q)
                        if not rdiff:
                            # Same j mod p* and same slope => same k mod p*!
                            assert not p_divmod(p_sub(k_a, k_poly, q), p_star, q)[1]
                            lhs_val = r_div(r_sub(r_mul((j_a, [1]), r_val, q), r_mul((j_poly, [1]), r_val, q), q), (p_star, [1]), q)
                            assert r_frac_deg(lhs_val, q) <= -1 - p_deg(p_star)
                            found_pair = True
                            break
                    else:
                        seen_line[key] = (j_poly, k_poly)
                if found_pair:
                    core_center_ok += 1
                else:
                    # Fallback direct check using deg 3 (always pigeonholes q^2 classes in q^3 polys):
                    # Verify same j mod p* and k mod p* directly
                    by_jk = {}
                    for j_poly in all_polys_deg_lt(5, q):
                        if not j_poly:
                            continue
                        k_poly = p_sub([1], r_floor(r_mul((j_poly, [1]), r_val, q), q), q)
                        _, jr = p_divmod(j_poly, p_star, q)
                        if not jr:
                            continue
                        _, kr = p_divmod(k_poly, p_star, q)
                        jk = (tuple(jr), tuple(kr))
                        if jk in by_jk:
                            j_a, k_a = by_jk[jk]
                            lhs_val = r_div(r_sub(r_mul((j_a, [1]), r_val, q), r_mul((j_poly, [1]), r_val, q), q), (p_star, [1]), q)
                            assert r_frac_deg(lhs_val, q) <= -1 - p_deg(p_star)
                            core_center_ok += 1
                            break
                        by_jk[jk] = (j_poly, k_poly)

            sl2_trials += 1

        # Test 2: Exact Gauss 2D lattice reduction & exact polydisk point count!
        for _ in range(25):
            p_star = p_rand_irred(rng, 2, q)  # deg = 2
            y_deg = 2  # Y = T^2, |Y| = q^2
            # Random D, r = num_r / den_r in T_infty
            den_r = p_rand_monic(rng, 3, q)
            num_r = [rng.randrange(q) for _ in range(3)]
            Dr = r_trim(num_r, den_r, q)
            # Lattice Lambda' = {(l, k) in F_q[T]^2 : alpha*l + beta*k == 0 mod p*}
            # Take alpha = random coprime to p*, beta = 1 => k == -alpha*l mod p*
            alpha_p = [rng.randrange(q), rng.randrange(q)]
            if not p_trim(alpha_p, q):
                alpha_p = [1]
            # Basis of Lambda': b1 = (1, -alpha_p), b2 = (0, p_star)
            b1_lk = ([1], [(-c) % q for c in alpha_p])
            b2_lk = ([], p_star)
            # Map T(l, k) = (T^{-y_deg} * l, k + Dr * l)
            inv_Y = ([1], [0] * y_deg + [1])
            def T_map(lk):
                l, k = lk
                return (r_mul(inv_Y, (l, [1]), q), r_add((k, [1]), r_mul(Dr, (l, [1]), q), q))

            e1, e2 = gauss_reduce_2d(T_map(b1_lk), T_map(b2_lk), q)
            d1, d2 = vec_norm_deg(e1), vec_norm_deg(e2)
            det_v = r_sub(r_mul(e1[0], e2[1], q), r_mul(e1[1], e2[0], q), q)
            expected_det_deg = p_deg(p_star) - y_deg
            assert r_deg(det_v) == expected_det_deg
            # Exact ultrametric Minkowski equality!
            assert d1 + d2 == expected_det_deg
            minkowski_exact_ok += 1

            # Brute-force count of Lambda cap B (B = O_infty^2, i.e., max deg <= 0)
            # Since e1, e2 are orthogonal over R_infty, a1*e1 + a2*e2 in B iff deg(a1) <= -d1 and deg(a2) <= -d2!
            # Wait: verify with brute force over all l with deg(l) <= y_deg and k = -floor(Dr * l) + delta!
            k_l = max(0, y_deg + 1)
            bf_count = 0
            for l in all_polys_deg_lt(k_l, q):
                # Find unique k with deg(k + Dr*l) <= 0 and k ≡ -alpha*l mod p*
                base_k = [(-c) % q for c in r_floor(r_mul(Dr, (l, [1]), q), q)]
                # Check all k = base_k + c_const (deg c_const <= 0)
                for c0 in range(q):
                    k = p_add(base_k, [c0] if c0 else [], q)
                    _, rem = p_divmod(p_add(p_mul(alpha_p, l, q), k, q), p_star, q)
                    if not rem:
                        v = T_map((l, k))
                        if vec_norm_deg(v) <= 0:
                            bf_count += 1
            # Exact formula from orthogonal basis:
            c1 = q ** (1 - d1) if d1 <= 0 else 1
            c2 = q ** (1 - d2) if d2 <= 0 else 1
            assert bf_count == c1 * c2, f"Mismatch q={q}: bf={bf_count}, formula={c1*c2}, d1={d1}, d2={d2}"
            point_count_exact_ok += 1
            lattice_trials += 1

        out[f"q={q}"] = {
            "sl2_trials": sl2_trials,
            "tau_exact_ok": tau_exact_ok,
            "det_card1_ok": det_card1_ok,
            "core_center_ok": core_center_ok,
            "lattice_trials": lattice_trials,
            "minkowski_exact_ok": minkowski_exact_ok,
            "point_count_exact_ok": point_count_exact_ok,
        }
    return out


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    results_dir = root / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    param_audit = run_parameter_audit()
    bad2_test = run_bad2_collision_test()
    necklace_ss = run_necklace_and_singular_series()
    fq_lattice = run_fq_sl2_and_lattice_test()

    payload = {
        "author": "nap",
        "track2a_and_2b_parameters": param_audit,
        "bad2_collision_test": bad2_test,
        "track2b_necklace_and_singular_series": necklace_ss,
        "track2b_sl2_and_gauss_lattice": fq_lattice,
    }

    text = json.dumps(payload, indent=2, sort_keys=False) + "\n"
    out_path = results_dir / "s23_2_results.json"
    out_path.write_bytes(text.encode("utf-8"))
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()

    # Concise stdout summary
    print(f"Wrote results/s23_2_results.json sha256={digest}")
    for row in param_audit["scenarios"]:
        print(
            f"  {row['name']:36s} K={row['K']:5d} C0={row['C0']:12.2f} "
            f"({row['dominant']:16s}) log10_Ctot={row['log10_C_tot']:9.4f}"
        )
    for row in param_audit["floors"]:
        print(
            f"  {row['name']:36s} K={row['K']:5d} C0={row['C0']:12.2f} "
            f"({row['dominant']:16s}) log10_Ctot={row['log10_C_tot']:9.4f}"
        )
    for k, v in param_audit["explicit_C_tot_integers"].items():
        print(f"  EXACT_INT {k}: {v} (digits={len(v)})")
    print(f"  Bad2 collision: {bad2_test['cases']}")
    print(f"  Fq SL2/Lattice: {fq_lattice}")


if __name__ == "__main__":
    main()
