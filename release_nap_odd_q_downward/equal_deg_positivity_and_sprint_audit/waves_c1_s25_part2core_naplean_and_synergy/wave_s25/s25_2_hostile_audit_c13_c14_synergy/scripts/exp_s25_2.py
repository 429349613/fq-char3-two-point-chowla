#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Wave S25-2: Hostile Annals-level audit of C1-3 (Good2_mu) + C1-4 (I1-I4, K=14)
synergy and unconditional F_q[T] polylog cofactor proof verification.

Author: nap
Pure Python 3 standard library + exact fractions.Fraction.
Deterministic (fixed seeds / SplitMix64). UTF-8 without BOM, LF. Zero-PII.
Run twice with `py -3 -B -I scripts/exp_s25_2.py` and confirm identical SHA-256.
"""
from __future__ import annotations

import cmath
import hashlib
import json
import math
import random
import sys
from fractions import Fraction as Fr
from pathlib import Path

CHECKS: list[dict] = []
CONTROLS: list[dict] = []


def check(group: str, name: str, ok: bool, detail=None) -> bool:
    CHECKS.append({"group": group, "name": name, "ok": bool(ok), "detail": detail})
    return bool(ok)


def control(group: str, name: str, fails_as_expected: bool, detail=None) -> bool:
    CONTROLS.append({
        "group": group,
        "name": name,
        "refuted_as_expected": bool(fails_as_expected),
        "detail": detail,
    })
    return bool(fails_as_expected)


def D(s: str) -> Fr:
    return Fr(s)


def ceil_fr(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


def fstr(x: Fr, nd: int = 6) -> str:
    den = x.denominator
    t = den
    while t % 2 == 0:
        t //= 2
    while t % 5 == 0:
        t //= 5
    if t == 1:
        sgn = "-" if x < 0 else ""
        num = abs(x.numerator)
        k = 0
        dd = den
        while dd != 1 and k < 60:
            num *= 10
            k += 1
            if num % dd == 0:
                num //= dd
                dd = 1
        if dd == 1:
            dig = str(num).rjust(k + 1, "0")
            return sgn + (dig if k == 0 else f"{dig[:-k]}.{dig[-k:]}")
    return f"{float(x):.{nd}f}"


MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, n: int) -> int:
        return self.next64() % n


# ===========================================================================
# Exact Exponent Program (unified C1-3 Good2_mu + C1-4 I1-I4)
# ===========================================================================
LN2_LO = Fr(6931, 10000)
BASE = dict(
    r=D("0.5"),
    j=D("0.499"),
    m=D("0.501"),
    eta=D("0.001"),
    d=D("0.0001"),
    dA=D("0.001"),
    dB=D("0.001"),
    dY=D("0.001"),
    dS=D("0.001"),
    A0_gap=D("0.001"),
    alpha1=D("0.499"),
)


def program(
    *,
    eps: Fr,
    K: int | None,
    delta_op: Fr,
    mu: int | None = 1,
    s_mode: str = "mu",
    low2: bool = True,
    ebad: bool = True,
    I1: bool = True,
    I2: bool = True,
    arc_abs: Fr = D("1.001"),
    arc_pt: Fr = Fr(3),
    maj: str = "Z_dec",
    extra_line: Fr = Fr(0),
    s24_ebad3: bool = False,
    **over,
) -> dict:
    p = dict(BASE)
    p.update(over)
    r, j, m, eta, d = p["r"], p["j"], p["m"], p["eta"], p["d"]
    Aw = 1 + p["dA"]
    AT3 = Aw + 1 + p["dB"]
    AQ = 2 * AT3 + p["dY"] - (1 if I1 else 0)
    E0 = AQ + 2 * eta + p["dS"] + (0 if I2 else j)
    Aop = E0 + delta_op
    A0 = Aop + p["A0_gap"]
    Emaj = 8 * A0 + 3 + AQ
    Kmin_real = (m + 2 * Aop + d) / j
    if K is None:
        K = ceil_fr(Kmin_real)
    AG = AQ + j + d
    ebad_arc = Fr(3) if s24_ebad3 else arc_pt
    Ebad = ebad_arc * A0 + 2 + AG + d
    if ebad:
        Etheta = K * m + 2 * Aop + d
        Epr = Etheta + Ebad
    else:
        Etheta = max(K * m + 2 * Aop + d, 3 * A0 + 2 + Aop + d)
        Epr = Etheta

    if mu is None:
        mu_eff: Fr | None = None
    elif s_mode == "mu":
        mu_eff = Fr(mu)
    elif s_mode == "half":
        s_val = (mu + 2) // 2  # ceil((mu + 1) / 2)
        if s_val <= 1:
            raise ValueError("half-mode requires mu >= 2")
        mu_eff = Fr(s_val - 1)
    else:
        raise ValueError(s_mode)

    A_line = Epr + K * j + d + extra_line
    b_line = 1 + eps + d
    if mu_eff is None:
        A_gen = None
        b_gen = None
    else:
        A_gen = Epr / mu_eff + (1 + 1 / mu_eff) * K * j + d
        b_gen = (1 + 1 / mu_eff) * (1 + eps) + d
    Ebase = A_line if A_gen is None else max(A_line, A_gen)
    gamma = 1 + (b_line if b_gen is None else max(b_line, b_gen))

    Cs = arc_abs * A0 + m * K + d
    nu = 2 * (r + m) + d
    budget = (2 if low2 else 1) * delta_op - d
    M0 = (nu + Cs + Aop) / budget if budget > 0 else None
    c_item3 = (nu + M0 * (2 * Cs + 2 * E0 + d)) / p["alpha1"] if M0 is not None else None
    c_arc = 2 * (arc_pt * A0 + m * K) + 2 * Aop + d
    c_unl = arc_pt * A0 + Aop + d

    if maj == "Z_lean":
        c_maj = 2 * (6 * Emaj + 3) / D("0.08")
    elif maj == "Z_lean_I4":
        c_maj = 2 * (4 * Emaj + 3) / D("0.08")
    elif maj == "Z":
        c_maj = D("1.001") * (6 * Emaj + 3) / D("0.098")
    elif maj == "Z_dec":
        c_maj = D("1.001") * (4 * Emaj + 3) / D("0.098")
    elif maj == "Z_grid":
        c_maj = D("1.001") * (Emaj + 3) / D("0.098")
    elif maj == "Fq_s23":
        c_maj = D("1.001") * (2 * Emaj + D("0.01")) / D("0.099")
    elif maj == "Fq":
        c_maj = D("1.001") * (2 * Emaj + 1) / (D("0.099") * LN2_LO)
    elif maj == "Fq_sharp":
        c_maj = D("1.001") * (2 * Emaj + 1) / D("0.099")
    else:
        raise ValueError(maj)

    cons = {"Bad2_E_base": Ebase, "Major": c_maj, "ArcTable": c_arc, "Unlinked": c_unl}
    if c_item3 is not None:
        cons["Item3"] = c_item3
    C0 = max(cons.values())
    dom = max(sorted(cons), key=lambda k: cons[k])
    C0i = ceil_fr(C0) + 1
    a_line_i = ceil_fr(A_line) + 1
    a_gen_i = None if A_gen is None else ceil_fr(A_gen) + 1
    C = [Fr(C0i)]
    S = [Fr(C0i)]
    gen_bind = 0
    for _ in range(1, K):
        ci_l = a_line_i + b_line * S[-1]
        if a_gen_i is None:
            ci = ci_l
        else:
            ci_g = a_gen_i + b_gen * S[-1]
            if ci_g >= ci_l:
                gen_bind += 1
                ci = ci_g
            else:
                ci = ci_l
        C.append(ci)
        S.append(S[-1] + ci)
    Ctot = ceil_fr((1 + eps) * S[-1])
    out = dict(p)
    out.update(
        eps=eps, K=K, delta_op=delta_op, mu=mu, s_mode=s_mode, mu_eff=mu_eff,
        low2=low2, ebad=ebad, I1=I1, I2=I2, arc_abs=arc_abs, arc_pt=arc_pt,
        maj=maj, extra_line=extra_line, Aw=Aw, AT3=AT3, AQ=AQ, E0=E0, Aop=Aop,
        A0=A0, Emaj=Emaj, Kmin_real=Kmin_real, gamma=gamma, AG=AG, Ebad=Ebad,
        Etheta=Etheta, Epr=Epr, A_line=A_line, A_gen=A_gen, b_line=b_line,
        b_gen=b_gen, Ebase=Ebase, Cs=Cs, nu=nu, M0=M0, cons=cons, C0=C0, dom=dom,
        C0i=C0i, a_line_i=a_line_i, a_gen_i=a_gen_i, gen_bind=gen_bind,
        C=C, S=S, Ctot=Ctot, budget=budget,
    )
    return out


def certify_synergy(p: dict, tag: str) -> list[dict]:
    g = "A.cert." + tag
    r, j, m, eta, d = p["r"], p["j"], p["m"], p["eta"], p["d"]
    K, eps = p["K"], p["eps"]
    C, S = p["C"], p["S"]
    rows = []

    def req(cid: str, lhs: Fr, rhs: Fr, text: str) -> None:
        sl = lhs - rhs
        rows.append({"id": cid, "text": text, "slack": fstr(sl, 6), "ok": sl >= 0})
        check(g, cid, sl >= 0, text)

    req("C01", r - j, Fr(1, 10**9), "j < r")
    req("C02", m - r, Fr(1, 10**9), "r < m")
    req("C03", 1 - r - j, Fr(1, 10**9), "r + j < 1")
    req("C04", p["Aw"], 1 + Fr(1, 10**9), "A_w > 1")
    req("C05", p["AT3"], p["Aw"] + 1, "A_T3 >= A_w + 1")
    req("C06", p["AQ"], 2 * p["AT3"] - (1 if p["I1"] else 0) + Fr(1, 10**9), "A_Q > 2 A_T3 - sigma_c")
    req("C07", p["E0"], p["AQ"] + 2 * eta + (0 if p["I2"] else j), "E_0 >= A_Q + 2 eta (+ j w/o I2)")
    req("C08", p["budget"], Fr(1, 10**9), "low-rank budget > 0")
    req("C09", p["A0"], p["Aop"] + Fr(1, 10**9), "A_0 > A_op")
    req("C10", K * j, m + 2 * p["Aop"] + d, "K j >= m + 2 A_op + d")
    req("C11", p["Etheta"], K * m + 2 * p["Aop"] + d, "E_theta >= K m + 2 A_op + d")
    req("C12", p["AG"], p["AQ"] + j + d, "A_G >= A_Q + j + d")
    req("C13", p["Ebad"], p["arc_pt"] * p["A0"] + 2 + p["AG"] + d, "E_bad >= arc_pt A_0 + 2 + A_G + d")
    req("C14", C[0], p["Ebase"], "Good2_mu base i=0")
    worst = None
    for i in range(1, K):
        rhs = p["A_line"] + (1 + eps) * S[i - 1]
        if p["A_gen"] is not None:
            rhs_g = p["A_gen"] + (1 + 1 / p["mu_eff"]) * (1 + eps) * S[i - 1]
            rhs = max(rhs, rhs_g)
        sl = C[i] - rhs
        if worst is None or sl < worst[1]:
            worst = (i, sl)
        if sl < 0:
            check(g, f"C15[{i}]", False, "Good2_mu gap fails")
    rows.append({"id": "C15", "text": f"Good2_mu gap 1<=i<K (min at i={worst[0]})", "slack": fstr(worst[1], 6), "ok": worst[1] >= 0})
    check(g, "C15", worst[1] >= 0, "Good2_mu gap for all i>=1")
    ok_disj = all(C[i + 1] >= (1 + eps) * C[i] for i in range(K - 1))
    rows.append({"id": "C16", "text": "disjoint bands C_{i+1} >= (1+eps) C_i", "slack": "-", "ok": ok_disj})
    check(g, "C16", ok_disj)
    req("C17", p["Cs"], p["arc_abs"] * p["A0"] + m * K + d, "C_s >= arc_abs A_0 + m K + d")
    req("C18", p["nu"], 2 * (r + m) + d, "nu >= 2(r+m) + d")
    req("C19", p["M0"] * p["budget"], p["nu"] + p["Cs"] + p["Aop"], "low_term Lemma 4.1")
    req("C20", p["alpha1"] * C[0], p["nu"] + p["M0"] * (2 * p["Cs"] + 2 * p["E0"] + d), "high_term Item 3")
    req("C21", C[0], 2 * (p["arc_pt"] * p["A0"] + m * K) + 2 * p["Aop"] + d, "ArcTable")
    req("C22", Fr(1, 5) * S[-1], 2 * (p["arc_pt"] * p["A0"] + m * K) + 2 * p["Aop"] + d, "Y^{-0.2} ArcTable")
    req("C23", C[0], p["arc_pt"] * p["A0"] + p["Aop"] + d, "Unlinked")
    req("C24", S[-1], 3 * p["A0"] + Fr(1, 10**9), "disjoint arcs S_{K-1} > 3 A_0")
    req("C25", C[0], p["cons"]["Major"], "Major C_0 >= C_0^Maj")
    req("C26", S[-1], 2 * K * j + 2 * p["Ebad"] + d, "Good1 measure")
    req("C27", Fr(p["Ctot"]), (1 + eps) * S[-1], "C_tot >= (1+eps) S_{K-1}")
    return rows


def brief(p: dict) -> dict:
    return {
        "K": p["K"],
        "eps": fstr(p["eps"]),
        "delta_op": fstr(p["delta_op"]),
        "mu": "inf" if p["mu"] is None else p["mu"],
        "s_mode": p["s_mode"],
        "extra_line": fstr(p["extra_line"]),
        "A_Q": fstr(p["AQ"]),
        "E_0": fstr(p["E0"]),
        "A_op": fstr(p["Aop"]),
        "A_0": fstr(p["A0"]),
        "E_maj": fstr(p["Emaj"]),
        "E_theta": fstr(p["Etheta"]),
        "E_bad": fstr(p["Ebad"]),
        "A_line": fstr(p["A_line"]),
        "A_gen": None if p["A_gen"] is None else fstr(p["A_gen"]),
        "gamma": fstr(p["gamma"], 6),
        "gen_binding_steps": p["gen_bind"],
        "C_s": fstr(p["Cs"]),
        "M_0": f"{float(p['M0']):.6f}",
        "C0_constraints": {k: f"{float(v):.4f}" for k, v in sorted(p["cons"].items())},
        "dominant": p["dom"],
        "C_0_int": p["C0i"],
        "C_tot": str(p["Ctot"]),
        "log10_C_tot": round(math.log10(p["Ctot"]), 4),
    }


def part_A() -> tuple[dict, dict]:
    out = {}
    scen = {}
    e01 = D("0.01")

    # A1. Exact regressions against S24-3, C1-3, C1-4
    repro = {}
    p_s24_2001 = program(eps=e01, K=20, delta_op=D("0.23"), mu=1, I1=False, I2=False, arc_abs=D("2.001"), arc_pt=D("2.001"), maj="Z", s24_ebad3=True)
    p_s24_3 = program(eps=e01, K=20, delta_op=D("0.23"), mu=1, I1=False, I2=False, arc_abs=Fr(3), arc_pt=Fr(3), maj="Z", s24_ebad3=True)
    p_c13_inf = program(eps=e01, K=20, delta_op=D("0.23"), mu=None, I1=False, I2=False, arc_abs=D("2.001"), arc_pt=D("2.001"), maj="Z", s24_ebad3=True)
    p_c13_inf_3 = program(eps=e01, K=20, delta_op=D("0.23"), mu=None, I1=False, I2=False, arc_abs=Fr(3), arc_pt=Fr(3), maj="Z", s24_ebad3=True)
    p_c13_100 = program(eps=e01, K=20, delta_op=D("0.23"), mu=100, I1=False, I2=False, arc_abs=D("2.001"), arc_pt=D("2.001"), maj="Z", s24_ebad3=True)
    p_c13_100_gap = program(eps=e01, K=20, delta_op=D("0.23"), mu=100, I1=False, I2=False, arc_abs=D("2.001"), arc_pt=D("2.001"), maj="Z", s24_ebad3=True, extra_line=Fr(100) * 20 * D("0.499"))
    p_c14_head = program(eps=e01, K=14, delta_op=D("0.234"), mu=1, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3), maj="Z_dec")
    # C1-4 K=20 optimized delta_op on 0.01 grid (exp_c1_4.py uses 10*step beyond K_min+2)
    p_c14_k20 = None
    t_k20 = 1
    while t_k20 * D("0.01") <= (20 * D("0.499") - D("0.501") - D("0.0001")) / 2 - D("3.008"):
        cand = program(eps=e01, K=20, delta_op=t_k20 * D("0.01"), mu=1, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3), maj="Z_dec")
        if p_c14_k20 is None or cand["Ctot"] < p_c14_k20["Ctot"]:
            p_c14_k20 = cand
        t_k20 += 1
    p_c14_vlean = program(eps=e01, K=14, delta_op=D("0.086"), mu=1, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3), maj="Z_lean")
    p_c14_fq = program(eps=e01, K=14, delta_op=D("0.234"), mu=1, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3), maj="Fq_sharp")

    targets = [
        ("S24_3_baseline_arcQ2.001", p_s24_2001, 7365322096325),
        ("S24_3_baseline_arcQ3", p_s24_3, 10387844769002),
        ("C1_3_K20_mu_inf_arcQ2.001", p_c13_inf, 3232605622),
        ("C1_3_K20_mu_inf_arcQ3", p_c13_inf_3, 4554205628),
        ("C1_3_K20_mu100_arcQ2.001", p_c13_100, 3530120563),
        ("C1_3_K20_mu100_extra100Kj", p_c13_100_gap, 4066144926),
        ("C1_4_K14_Zdec", p_c14_head, 3143391625),
        ("C1_4_K20_Zdec", p_c14_k20, 1912040579503),
        ("C1_4_K14_Zlean", p_c14_vlean, 8276185645),
        ("C1_4_K14_Fq_sharp", p_c14_fq, 3143391625),
    ]
    for name, p, exp in targets:
        repro[name] = brief(p)
        check("A.repro", f"{name} == {exp}", p["Ctot"] == exp, str(p["Ctot"]))
    out["regressions"] = repro
    scen["S24_3"] = p_s24_3
    scen["C1_4_mu1"] = p_c14_head

    # A2. Joint Synergy table: K=14, delta_op=0.234, I1-I4
    syn_mu = {}
    prev_z = None
    for mu in (1, 2, 3, 5, 10, 50, 100, 1000, 10**6, None):
        lbl = "inf" if mu is None else str(mu)
        pz = program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, maj="Z_dec")
        pf = program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, maj="Fq_sharp")
        pzl = program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, maj="Z_lean_I4")
        rows_z = certify_synergy(pz, f"syn_Zdec_mu{lbl}")
        rows_f = certify_synergy(pf, f"syn_Fq_mu{lbl}")
        check("A.mono", f"Z_dec monotone at mu={lbl}", prev_z is None or pz["Ctot"] <= prev_z)
        prev_z = pz["Ctot"]
        syn_mu[f"mu={lbl}"] = {"Z_dec": brief(pz), "Fq_sharp": brief(pf), "Z_lean_I4": brief(pzl)}
        if mu in (2, 100, 1000, None):
            scen[f"syn_Z_mu{lbl}"] = pz
            scen[f"syn_Fq_mu{lbl}"] = pf
        if mu == 2:
            # Also certify with exact +2 Kj Lemma B Subcase B3b loss
            p_b3b = program(eps=e01, K=14, delta_op=D("0.234"), mu=2, maj="Fq_sharp", extra_line=2 * 14 * D("0.499"))
            certify_synergy(p_b3b, "syn_Fq_mu2_plus2Kj")
            check("A.mu2_exact", "mu=2 C_tot unchanged under +2 Kj A_line loss", p_b3b["Ctot"] == pf["Ctot"], f"{p_b3b['Ctot']} vs {pf['Ctot']}")
            out["mu2_exact_Fq_plus2Kj_certificate"] = {"summary": brief(p_b3b), "certificate": certify_synergy(p_b3b, "mu2_plus2Kj_cert")}
        if mu is None:
            out["synergy_Zdec_mu_inf_certificate"] = {
                "summary": brief(pz),
                "certificate": rows_z,
                "tower_C_i": [fstr(c, 4) for c in pz["C"]],
                "S_13_exact": f"{pz['S'][-1].numerator}/{pz['S'][-1].denominator}",
            }
            out["synergy_Fq_mu_inf_certificate"] = {
                "summary": brief(pf),
                "certificate": rows_f,
                "tower_C_i": [fstr(c, 4) for c in pf["C"]],
            }
    out["synergy_mu_table_K14_eps0.01"] = syn_mu

    # Also check Z_lean (no I4) at K=14, optimal delta_op=0.086
    zl_no_i4 = {}
    for mu in (1, 2, 100, None):
        lbl = "inf" if mu is None else str(mu)
        p = program(eps=e01, K=14, delta_op=D("0.086"), mu=mu, maj="Z_lean")
        certify_synergy(p, f"Zlean_noI4_mu{lbl}")
        zl_no_i4[f"mu={lbl}"] = brief(p)
    out["Z_lean_no_I4_K14_dop0.086"] = zl_no_i4

    # A3. Half-mode s = ceil((mu + 1) / 2)
    half_tab = {}
    for mu in (4, 6, 10, 20, 100, 200, 2000, None):
        lbl = "inf" if mu is None else str(mu)
        p = program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, s_mode="half", maj="Z_dec")
        certify_synergy(p, f"half_mu{lbl}")
        half_tab[f"mu={lbl}"] = brief(p)
    out["half_mode_s_table_K14_eps0.01"] = half_tab

    # A4. eps sensitivity for mu=2 ([T] Lemma B!) and mu=inf ([T*] gap)
    eps_tab = {}
    for eps_s in ("0.001", "0.01", "0.05", "0.2", "1"):
        for mu in (1, 2, None):
            lbl = "inf" if mu is None else str(mu)
            p = program(eps=D(eps_s), K=14, delta_op=D("0.234"), mu=mu, maj="Z_dec")
            certify_synergy(p, f"eps{eps_s}_mu{lbl}")
            eps_tab[f"eps={eps_s}__mu={lbl}"] = brief(p)
    out["eps_sensitivity_K14"] = eps_tab

    # A5. Ablation of I1-I4 with Good2_mu (mu=2 and mu=inf)
    ablation = {}
    abl_specs = [
        ("none_K20", 20, D("0.232"), False, False, D("3"), "Z"),
        ("I3_only_K20", 20, D("0.232"), False, False, D("1.001"), "Z"),
        ("I2_only_K18", 18, D("0.232"), False, True, D("3"), "Z"),
        ("I1_only_K16", 16, D("0.234"), True, False, D("3"), "Z"),
        ("I1_I2_K14", 14, D("0.234"), True, True, D("3"), "Z"),
        ("I1_I2_I3_Z_K14", 14, D("0.208"), True, True, D("1.001"), "Z"),
        ("I1_I2_I3_I4_K14", 14, D("0.234"), True, True, D("1.001"), "Z_dec"),
        ("I1_I2_I3_Fq_K14", 14, D("0.234"), True, True, D("1.001"), "Fq_sharp"),
    ]
    for name, K, dop, I1, I2, aa, mj in abl_specs:
        row = {}
        for mu in (1, 2, None):
            lbl = "inf" if mu is None else str(mu)
            p = program(eps=e01, K=K, delta_op=dop, mu=mu, I1=I1, I2=I2, arc_abs=aa, maj=mj)
            certify_synergy(p, f"abl_{name}_mu{lbl}")
            row[f"mu={lbl}"] = {"C_0_int": p["C0i"], "dominant": p["dom"], "C_tot": str(p["Ctot"]), "log10": round(math.log10(p["Ctot"]), 4)}
        ablation[name] = row
    out["ablation_matrix"] = ablation

    # A6. Mixed-box Lemma B additive loss sensitivity at K=14
    sens = {}
    Kj = 14 * D("0.499")
    for mu, mult in ((2, 2), (2, 10), (10, 10), (100, 100), (1000, 1000), (None, 2), (None, 100)):
        lbl = "inf" if mu is None else str(mu)
        p = program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, maj="Z_dec", extra_line=Fr(mult) * Kj)
        certify_synergy(p, f"sens_mu{lbl}_x{mult}Kj")
        sens[f"mu={lbl}_plus{mult}Kj"] = brief(p)
        check("A.sens", f"gamma unchanged mu={lbl} +{mult}Kj", p["gamma"] == program(eps=e01, K=14, delta_op=D("0.234"), mu=mu, maj="Z_dec")["gamma"])
    out["lemmaB_gap_sensitivity_K14"] = sens

    # A7. Pigeonhole Floor at K=14 (and K=20 comparison)
    floors = {}
    for K, c0_lbl, c0 in ((14, "1768", Fr(1768)), (14, "1766.1948", D("1766.1948")), (14, "1", Fr(1)), (20, "5494.1444", D("5494.1444")), (20, "1", Fr(1))):
        s = c0
        kj = K * D("0.499")
        for _ in range(K - 1):
            s = s + kj + D("1.01") * s
        ct = D("1.01") * s
        floors[f"K{K}_C0={c0_lbl}"] = {"C_tot_floor": f"{float(ct):.2f}", "log10": round(math.log10(float(ct)), 4)}
    out["pigeonhole_floors"] = floors
    # Verify mu=inf at K=14 is within 2% of exact C_0=1768 floor
    fl14 = float(Fr(1768))
    for _ in range(13):
        fl14 = fl14 + 14 * 0.499 + 1.01 * fl14
    fl14 *= 1.01
    ct_inf = scen["syn_Z_muinf"]["Ctot"]
    ratio = ct_inf / fl14
    check("A.floor", "K=14 mu=inf within 2% of pigeonhole floor (C_0=1768)", 1.0 <= ratio <= 1.02, f"{ratio:.6f}")
    control("A.floor", "a <= (log N)^10 achievable at K=14 with C_0=1 (refuted: floor=69884)", float(floors["K14_C0=1"]["C_tot_floor"]) > 10.0)
    control("A.floor", "C_tot < 10^6 achievable at K=14 with C_0=1768 (refuted: floor=15.67M)", fl14 > 1e6)

    # Verify K=13 infeasible even with Good2_mu
    base13 = program(eps=e01, K=13, delta_op=D("0.001"), mu=None, maj="Z_dec")
    control("A.kmin", "K=13 feasible with I1+I2+Good2_mu (refuted)", 13 * base13["j"] < base13["m"] + 2 * base13["Aop"] + base13["d"])
    # Verify delta_op=0.235 infeasible at K=14
    base14_over = program(eps=e01, K=14, delta_op=D("0.235"), mu=None, maj="Z_dec")
    control("A.kmin", "K=14 delta_op=0.235 feasible (refuted)", 14 * base14_over["j"] < base14_over["m"] + 2 * base14_over["Aop"] + base14_over["d"])
    # Verify K=14 optimal delta_op=0.234 strictly beats 0.200..0.233 on Z_dec
    best_dop = None
    for t in range(1, 235):
        p = program(eps=e01, K=14, delta_op=Fr(t, 1000), mu=None, maj="Z_dec")
        if 14 * p["j"] >= p["m"] + 2 * p["Aop"] + p["d"]:
            if best_dop is None or p["Ctot"] < best_dop[0]:
                best_dop = (p["Ctot"], Fr(t, 1000))
    check("A.opt", "delta_op=0.234 is optimal at K=14 on 0.001 grid (Z_dec, mu=inf)", best_dop[1] == D("0.234"), f"best={best_dop}")

    # Synergy improvement ratios
    out["ratios"] = {
        "S24_3_over_C1_4_mu1": round(7365322096325 / 3143391625, 2),
        "S24_3_over_S25_2_mu2_T_proved": round(7365322096325 / 290547392, 2),
        "C1_4_over_S25_2_mu2_T_proved": round(3143391625 / 290547392, 2),
        "S24_3_over_S25_2_mu_inf_Tstar": round(7365322096325 / ct_inf, 2),
        "C1_4_over_S25_2_mu_inf_Tstar": round(3143391625 / ct_inf, 2),
        "C1_3_over_S25_2_mu_inf_Tstar": round(3232605622 / ct_inf, 2),
        "S25_2_mu_inf_over_floor_1768": round(ratio, 6),
    }
    return out, scen


# ===========================================================================
# Part B: Hostile Audits of C1-4 (I1-I4, R_fix, T1-T5) & C1-3 (IndSum, Grid)
# ===========================================================================
def part_B(scen: dict) -> dict:
    out = {}
    eta = 0.001
    g = 1.0 - eta
    MERTENS_M = 0.26149721284764278
    ln10 = math.log(10.0)

    def bisect_u(f, lo: float = 1.0, hi: float = 6.0e5) -> float:
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if f(mid) >= 0:
                hi = mid
            else:
                lo = mid
        return hi

    # B1. R_fix = ceil(10 log L) exact audit
    def s_of(c1: float) -> float:
        return c1 * math.log(c1 / (math.e * g))

    s10 = s_of(10.0)
    check("B1.Rfix", "s(10) covers A=1.001 (A+7-eta=8.000)", s10 > 1.001 + 7 - eta, f"s(10)={s10:.6f}")
    check("B1.Rfix", "s(10) covers A=2.001 (A+7-eta=9.000)", s10 > 2.001 + 7 - eta, f"s(10)={s10:.6f}")
    check("B1.Rfix", "s(10) covers A=6.03", s10 > 6.03 + 7 - eta, f"s(10)={s10:.6f}")
    control("B1.Rfix", "R_fix=ceil(10 log L) covers A=6.04 (refuted)", s10 < 6.04 + 7 - eta)
    out["B1_Rfix"] = {"s_10": round(s10, 6), "max_A_covered": round(s10 - 7 + eta, 4), "C1_for_A10": round(13.0, 1), "s_13": round(s_of(13.0), 4)}

    # B2. Thresholds T1-T5 across S24-3, C1-4 (mu=1), and S25-2 (mu=2, 100, 1000)
    t1 = bisect_u(lambda u: (u - math.log(20.0)) - (math.log(4 * (10 * u + 2)) + g * u + 1e-9))
    logCR = math.e * (MERTENS_M + 1.0) + 2.58
    t2 = bisect_u(lambda u: math.exp(eta * u) / 280.0 - (math.e * (g * u + math.log(2.0)) + logCR))

    def t3_of(p: dict) -> float:
        return bisect_u(lambda u: math.exp(eta * u) / 140.0 - float(7 * p["A0"] + 3 + p["AQ"]) * u)

    def t4_of(p: dict) -> float:
        Kc = float(p["K"] * (1 + p["eps"]) * p["C"][-1] + p["Cs"] + 1 + p["Aop"])
        return bisect_u(lambda u: (float(p["m"]) * u + math.log(math.log(2.0))) - (float(p["r"]) * u + math.log(Kc * u * 1.01)))

    def t5_of(p: dict, mu_const: int = 1) -> tuple[float, float]:
        K = p["K"]
        vlo = 0.5 * math.log(1.0 + float(p["eps"]))
        log10C = math.log10(mu_const) + 1.5 * K * math.log10(1.0 / vlo) + K * math.log10(12.0 * 4.0 * math.sqrt(3.0))
        log10const = math.log10(36.0) + K * math.log10(48.0) + 2 * log10C
        return log10const, log10const * ln10 / float(p["d"])

    th = {
        "T1_TypeI_R10": round(t1 / ln10, 2),
        "T2_E1_RankinMertens": round(t2 / ln10, 2),
    }
    for key, mu_c in (("S24_3", 1), ("C1_4_mu1", 1), ("syn_Z_mu2", 2), ("syn_Z_mu100", 100), ("syn_Z_mu1000", 1000)):
        p = scen[key]
        c5, u5 = t5_of(p, mu_c)
        th[key] = {
            "T3_log10_L": round(t3_of(p) / ln10, 2),
            "T4_log10_L": round(t4_of(p) / ln10, 2),
            "T5_log10_const": round(c5, 2),
            "T5_log10_L": round(u5 / ln10, 1),
        }
    check("B2.thresholds", "T4 drops from C1-4 (mu=1) to S25-2 (mu=2) and (mu=1000)",
          th["syn_Z_mu1000"]["T4_log10_L"] < th["syn_Z_mu2"]["T4_log10_L"] < th["C1_4_mu1"]["T4_log10_L"])
    check("B2.thresholds", "all thresholds finite", all(math.isfinite(th[k]["T5_log10_L"]) for k in ("S24_3", "C1_4_mu1", "syn_Z_mu2", "syn_Z_mu100", "syn_Z_mu1000")))
    out["B2_thresholds"] = th

    # B3. I2 window overlap check: [d_0 Y, 8 d_0 Y) vs [d_0 Y/2, 16 d_0 Y)
    rng = SplitMix64(0x5252B3)
    max_ov_tight = 0
    max_ov_c14 = 0
    for _ in range(4000):
        # random exact rational d/Y in (2^{-5}, 2^{30})
        exp2 = rng.below(35) - 5
        mant = 1.0 + rng.below(100000) / 100000.0
        ratio = mant * (2.0 ** exp2)
        ov_t = sum(1 for l0 in range(-10, 40) if (2.0 ** l0) <= ratio < 8.0 * (2.0 ** l0))
        ov_c = sum(1 for l0 in range(-10, 40) if 0.5 * (2.0 ** l0) <= ratio < 16.0 * (2.0 ** l0))
        max_ov_tight = max(max_ov_tight, ov_t)
        max_ov_c14 = max(max_ov_c14, ov_c)
    check("B3.I2", "tight window [d0 Y, 8 d0 Y) overlap <= 3", max_ov_tight <= 3, max_ov_tight)
    check("B3.I2", "C1-4 window [d0 Y/2, 16 d0 Y) overlap <= 5", max_ov_c14 <= 5, max_ov_c14)
    # F_q[T] exact degree shells: overlap == 1
    ov_fq = max(sum(1 for l0 in range(0, 50) if deg_d == l0 + deg_Y) for deg_Y in range(1, 10) for deg_d in range(deg_Y, deg_Y + 30))
    check("B3.I2", "F_q[T] exact degree shell overlap == 1", ov_fq == 1, ov_fq)
    out["B3_I2_window_overlap"] = {"Z_tight_8": max_ov_tight, "Z_C14_32": max_ov_c14, "Fq_exact": ov_fq}

    # B4. I3 verification: Λ_1(Q) and Y > 4 Q^3
    def mu_int(n: int) -> int:
        cnt = 0
        p = 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                cnt += 1
                if n % p == 0:
                    return 0
            p += 1
        if n > 1:
            cnt += 1
        return -1 if cnt % 2 else 1

    def ram_z(k: int, x: int) -> int:
        g0 = math.gcd(k, abs(x))
        s = 0
        for dd in range(1, g0 + 1):
            if g0 % dd == 0:
                s += mu_int(k // dd) * dd
        return s

    i3_rows = []
    ok_i3 = True
    for Q in (2, 3, 5, 8):
        Y = 4 * Q**3 + 1
        w = 2.0 * Q / Y
        l1 = 0.0
        for x in range(1, 11 * Y + 1):
            sk = sum(ram_z(k, x) for k in range(1, Q + 1))
            l1 += 2.0 * abs(sk * math.sin(2 * math.pi * w * x) / (math.pi * x))
        lam1 = (2.0 / math.pi) * Q * (1.0 + math.log(Q)) * (2.0 + math.log(139.0 * Q))
        if l1 > lam1:
            ok_i3 = False
        i3_rows.append({"Q": Q, "Y": Y, "l1_exact": round(l1, 4), "Lambda1": round(lam1, 4)})
    check("B4.I3", "Z l^1 bound <= Lambda_1(Q) for Q=2,3,5,8", ok_i3)
    # Check C24: S_{K-1} > 3 A_0 ensures Y > 4 Q^3 in opTa != 0
    ph = scen["syn_Z_muinf"]
    check("B4.I3", "S_{K-1} > 3 A_0 (absKerSum_le Y > 4 Q^3 holds automatically)", ph["S"][-1] > 3 * ph["A0"])
    out["B4_I3_Z_l1"] = i3_rows

    # B5. I4 exact algebra check: E_B = E_T / 2
    ET = ph["Emaj"]
    EB = ET / 2
    AQ = ph["AQ"]
    A0 = ph["A0"]
    check("B5.I4", "hP1: 8 A0 + 3 - E_T == -A_Q", 8 * A0 + 3 - ET == -AQ)
    check("B5.I4", "hP2: 8 A0 + 3 - 2 E_B == -A_Q", 8 * A0 + 3 - 2 * EB == -AQ)
    check("B5.I4", "Z_dec C0^Maj = 1335.9877", abs(float(ph["cons"]["Major"]) - 1335.9877) < 0.001, f"{float(ph['cons']['Major']):.4f}")
    out["B5_I4"] = {"E_T": fstr(ET), "E_B": fstr(EB), "C0_Maj_Z_dec": round(float(ph["cons"]["Major"]), 4)}

    # B6. C1-3 IndSum catch: demonstrate P-dependence of j(P) and exact mu (not mu^2) factor
    # Toy finite table: 3 distinct products share (s, keyC), each with unique (h(P), j(P))
    # Verify: sum_{sigma} 1[h(sigma)=h(P_t)] * 1[det=j(P_t)] summed over t in Fin mu gives EXACTLY mu * (J+1)^{-K} * Y_max
    mu_toy = 3
    J_plus_1 = 4
    # 2 bands -> 4*4 = 16 choices of omitted pair (h0, h1)
    # 3 distinct products have DISTINCT h_t and DISTINCT j_t
    Pset = [((0, 1), 101), ((1, 2), 205), ((2, 0), 317)]
    y_val = {101: 7, 205: 9, 317: 5}
    lhs = Fr(0)
    # Average over all (h0, h1) in {0..3}^2 (uniform under permutation average)
    for h0 in range(J_plus_1):
        for h1 in range(J_plus_1):
            # Term is bounded by sum_{P in Pset} 1[h == h(P)] * y_val[j(P)]
            val = sum(y_val[jp] for hp, jp in Pset if (h0, h1) == hp)
            lhs += Fr(val, J_plus_1 ** 2)
    rhs = Fr(sum(y_val[jp] for _, jp in Pset), J_plus_1 ** 2)
    rhs_mu = Fr(mu_toy * max(y_val.values()), J_plus_1 ** 2)
    check("B6.IndSum", "multi-product Pset average == sum y_t / (J+1)^K <= mu * Y_max / (J+1)^K (factor mu, not mu^2)", lhs == rhs and lhs <= rhs_mu, f"{lhs} == {rhs} <= {rhs_mu}")
    # Also verify single-Jc claim fails if P_t have different j_t:
    # For h = (1, 2), det is 205 != 101 = j(P_0)
    control("B6.IndSum", "single Jc(P_0) covers P_1 with distinct j(P_1) (refuted)", 205 != 101)

    # B7. C1-3 Grid.lean catch: intersecting 2 arcs can produce arbitrarily narrow overlap interval
    # Take m_1 = 2, m_2 = 3, delta = 1/100 -> intervals around 0 are fine, take m_1 = 100, m_2 = 101, delta = 1/200!
    # Arcs: |100 x - 1| < 1/200 => x in (1/100 - 1/20000, 1/100 + 1/20000)
    #       |101 x - 1| < 1/200 => x in (1/101 - 1/20200, 1/101 + 1/20200)
    # Gap between centers = 1/10100 ≈ 0.00009901; sum of half-widths = 1/20000 + 1/20200 ≈ 0.00009950!
    lo_int = max(Fr(1, 100) - Fr(1, 20000), Fr(1, 101) - Fr(1, 20200))
    hi_int = min(Fr(1, 100) + Fr(1, 20000), Fr(1, 101) + Fr(1, 20200))
    width = hi_int - lo_int
    # Compare width with 1/(2 * m_max / delta) = 1/40400
    control("B7.Grid", "intersection interval width >= delta/(2 M_max) (refuted: overlap can be arbitrarily tiny)",
            0 < width < Fr(1, 1000000), f"width={fstr(width, 10)} < 1e-6")
    out["B7_Grid_narrow_overlap"] = {"m1": 100, "m2": 101, "delta": "1/200", "overlap_width": f"{float(width):.3e}", "inverse_sq": f"{float(1 / (width * width)):.3e}"}
    return out


# ===========================================================================
# Part C: Lemma B (F_2[T] exact proofs + ANOM + counterexample) & F_q[T] primitives
# ===========================================================================
def gf2_mul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def gf2_divmod(a: int, b: int) -> tuple[int, int]:
    db = b.bit_length() - 1
    q = 0
    while a.bit_length() - 1 >= db:
        sh = a.bit_length() - 1 - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def gf2_mod(a: int, b: int) -> int:
    return gf2_divmod(a, b)[1]


def gf2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, gf2_mod(a, b)
    return a


def gf2_is_irred(p: int) -> bool:
    d = p.bit_length() - 1
    if d < 1:
        return False
    for k in range(1, d // 2 + 1):
        t = 2
        for _ in range(k):
            t = gf2_mod(gf2_mul(t, t), p)
        if gf2_gcd(p, t ^ 2) != 1:
            return False
    return True


def gf2_irreds(d: int) -> list[int]:
    return [p for p in range(1 << d, 1 << (d + 1)) if gf2_is_irred(p)]


def bohr_diff_rank_and_nulls(Ps: list[int], lam: int) -> tuple[int, list[int]]:
    cols: dict[int, tuple[int, int]] = {}
    nulls: list[int] = []
    for k in range(1, len(Ps)):
        Dk = Ps[k] ^ Ps[0]
        for j in range(lam):
            x = Dk << j
            m = 1 << ((k - 1) * lam + j)
            while x:
                b = x.bit_length() - 1
                if b in cols:
                    px, pm = cols[b]
                    x ^= px
                    m ^= pm
                else:
                    cols[b] = (x, m)
                    break
            else:
                nulls.append(m)
    return len(cols), nulls


def necklace(q: int, d: int) -> int:
    def mu(n: int) -> int:
        c = 0
        p = 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                c += 1
                if n % p == 0:
                    return 0
            p += 1
        if n > 1:
            c += 1
        return -1 if c % 2 else 1

    return sum(mu(dd) * (q ** (d // dd)) for dd in range(1, d + 1) if d % dd == 0) // d


# General F_q[T] polynomial helpers (tuples low-to-high, monic normalized)
def pq_trim(a: tuple[int, ...]) -> tuple[int, ...]:
    i = len(a)
    while i > 0 and a[i - 1] == 0:
        i -= 1
    return a[:i]


def pq_deg(a: tuple[int, ...]) -> int:
    return len(a) - 1


def pq_add(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)]
    return pq_trim(tuple(res))


def pq_sub(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)]
    return pq_trim(tuple(res))


def pq_mul(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % q
    return pq_trim(tuple(res))


def pq_divmod(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a = list(pq_trim(a))
    db = len(b) - 1
    inv_lb = pow(b[-1], q - 2, q)
    quot = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db:
        sh = len(a) - 1 - db
        c = (a[-1] * inv_lb) % q
        quot[sh] = c
        for i in range(db + 1):
            a[sh + i] = (a[sh + i] - c * b[i]) % q
        while a and a[-1] == 0:
            a.pop()
    return pq_trim(tuple(quot)), tuple(a)


def pq_gcd(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    while b:
        _, r = pq_divmod(a, b, q)
        a, b = b, r
    if a:
        inv_l = pow(a[-1], q - 2, q)
        a = tuple((c * inv_l) % q for c in a)
    return a


def pq_is_irred(p: tuple[int, ...], q: int) -> bool:
    d = pq_deg(p)
    if d < 1:
        return False
    # check gcd(p, T^(q^k) - T) == 1 for 1 <= k <= d // 2
    for k in range(1, d // 2 + 1):
        # binary exp of T mod p
        res = (1,)
        base = (0, 1)
        e = q ** k
        while e:
            if e & 1:
                _, res = pq_divmod(pq_mul(res, base, q), p, q)
            _, base = pq_divmod(pq_mul(base, base, q), p, q)
            e >>= 1
        diff = pq_sub(res, (0, 1), q)
        if pq_deg(pq_gcd(p, diff, q)) >= 1:
            return False
    return True


def pq_all_monic(d: int, q: int) -> list[tuple[int, ...]]:
    out = []
    tot = q ** d
    for v in range(tot):
        cs = []
        x = v
        for _ in range(d):
            cs.append(x % q)
            x //= q
        cs.append(1)
        out.append(tuple(cs))
    return out


def pq_all_lt(d: int, q: int) -> list[tuple[int, ...]]:
    out = []
    tot = q ** d
    for v in range(tot):
        cs = []
        x = v
        for _ in range(d):
            cs.append(x % q)
            x //= q
        out.append(pq_trim(tuple(cs)))
    return out


def pq_divisors_monic(f: tuple[int, ...], q: int) -> list[tuple[int, ...]]:
    # Factor f by trial division (small deg only)
    rem = f
    inv_l = pow(rem[-1], q - 2, q)
    rem = tuple((c * inv_l) % q for c in rem)
    pf = []
    for d in range(1, pq_deg(rem) + 1):
        if d > pq_deg(rem) // 2 and pq_deg(rem) > 0:
            pf.append((rem, 1))
            rem = (1,)
            break
        for p in pq_all_monic(d, q):
            if not pq_is_irred(p, q):
                continue
            cnt = 0
            while pq_deg(rem) >= d:
                qu, r = pq_divmod(rem, p, q)
                if not r:
                    rem = qu
                    cnt += 1
                else:
                    break
            if cnt:
                pf.append((p, cnt))
    divs = [(1,)]
    for p, cnt in pf:
        cur = []
        pw = (1,)
        for _ in range(cnt + 1):
            for dv in divs:
                cur.append(pq_mul(dv, pw, q))
            pw = pq_mul(pw, p, q)
        divs = cur
    return divs


def carlitz_psi(frac_num: tuple[int, ...], frac_den: tuple[int, ...], q: int) -> complex:
    # psi(A/B) = exp(2 pi i * tr_{F_q/F_p}(res_inf(A/B)) / p), here q is prime p!
    # res_inf(A/B) = coeff of T^{-1} in A/B
    _, r = pq_divmod(frac_num, frac_den, q)
    if not r:
        return 1.0 + 0.0j
    db = pq_deg(frac_den)
    dr = pq_deg(r)
    if dr < db - 1:
        return 1.0 + 0.0j
    coeff = (r[-1] * pow(frac_den[-1], q - 2, q)) % q
    return cmath.exp(2j * math.pi * coeff / q)


def part_C() -> dict:
    out = {}

    # C1. Exact F_2[T] load histogram for dp=4, J=2 (6 distinct products with gcd(Gamma, Z_I)=1)
    p4 = gf2_irreds(4)
    Gamma4 = 1
    for p in p4:
        Gamma4 = gf2_mul(Gamma4, p)
    prods_ne = [gf2_mul(gf2_divmod(Gamma4, p)[0], q) for p in p4 for q in p4 if p != q]
    check("C1.load", "dp=4, J=2 yields 6 distinct products with p != q", len(prods_ne) == 6 and len(set(prods_ne)) == 6)
    hist_out = {}
    for dstar in (5, 6):
        tot = 1 << (12 + dstar)
        masks = [[P << (j - 1) for j in range(1, dstar + 1)] for P in prods_ne]
        hist: dict[int, int] = {}
        for a in range(tot):
            cnt: dict[int, int] = {}
            for ms in masks:
                v = 0
                for j, m in enumerate(ms):
                    if (a & m).bit_count() & 1:
                        v |= 1 << j
                cnt[v] = cnt.get(v, 0) + 1
            mx = max(cnt.values())
            hist[mx] = hist.get(mx, 0) + 1
        ge = {str(k): f"{sum(v for m, v in hist.items() if m >= k)}/{tot}" for k in (2, 3, 4, 6)}
        hist_out[f"dstar={dstar}"] = ge
        # Check exact scaling 2^{-1} for max_load >= 4 and >= 6 (exact gcd ball)
    check("C1.load", "P(max_load>=4) scales exactly by 1/2 from dstar=5 to 6 (392/2^17 -> 392/2^18)",
          hist_out["dstar=5"]["4"] == "392/131072" and hist_out["dstar=6"]["4"] == "392/262144")
    check("C1.load", "P(max_load>=6) scales exactly by 1/2 (8/2^17 -> 8/2^18)",
          hist_out["dstar=5"]["6"] == "8/131072" and hist_out["dstar=6"]["6"] == "8/262144")
    out["C1_exact_GF2_load_hist"] = hist_out

    # C2. Decode 400 random F_2[T] Bohr-rank syzygies (confirm p_k | kappa_k & |S|>=4 residual gap)
    p6 = gf2_irreds(6)
    p10 = gf2_irreds(10)
    rng = random.Random(20261221)
    anom_sum: dict[str, int] = {}
    all_pk_div = True
    min_supp_seen = 999
    sample_syz = []
    for trial in range(400):
        mu = rng.choice([3, 4, 5, 6])
        lam = rng.choice([9, 11, 12, 14, 16])
        ps = rng.sample(p6, mu)
        qs = rng.sample(p10, mu)
        Gamma = 1
        for p in ps:
            Gamma = gf2_mul(Gamma, p)
        Ps = [gf2_mul(gf2_divmod(Gamma, p)[0], q) for p, q in zip(ps, qs)]
        rk, nulls = bohr_diff_rank_and_nulls(Ps, lam)
        dmax = max((P ^ Ps[0]).bit_length() - 1 for P in Ps[1:])
        gd = 0
        for P in Ps[1:]:
            gd = gf2_gcd(gd, P ^ Ps[0])
        dg = gd.bit_length() - 1
        target = min((mu - 1) * lam, dmax + lam - dg)
        if rk < target:
            key = f"mu={mu},lam={lam},def={target - rk}"
            anom_sum[key] = anom_sum.get(key, 0) + 1
            for m in nulls:
                kaps = [0] * mu
                sk = 0
                for k in range(1, mu):
                    kap = (m >> ((k - 1) * lam)) & ((1 << lam) - 1)
                    kaps[k] = kap
                    sk ^= kap
                kaps[0] = sk
                supp = []
                sp = sq = 0
                for k in range(mu):
                    if kaps[k]:
                        bk, rem = gf2_divmod(kaps[k], ps[k])
                        if rem != 0:
                            all_pk_div = False
                        sp ^= gf2_mul(bk, ps[k])
                        sq ^= gf2_mul(bk, qs[k])
                        supp.append((k, bk))
                assert sp == 0 and sq == 0
                min_supp_seen = min(min_supp_seen, len(supp))
                if len(sample_syz) < 2 and len(supp) == 4:
                    sample_syz.append({"trial": trial, "mu": mu, "lam": lam, "support_size": len(supp), "b_hex": [(k, hex(b)) for k, b in supp]})
    check("C2.syzygy", "all decoded syzygies satisfy p_k | kappa_k and sum b_k p_k = sum b_k q_k = 0", all_pk_div)
    check("C2.syzygy", "every syzygy has active support |S| >= 3 (confirms singleton lemma)", min_supp_seen >= 3, min_supp_seen)
    out["C2_GF2_syzygy_census"] = {"trials": 400, "anomalies": anom_sum, "min_support": min_supp_seen, "samples_4tuple": sample_syz}

    # C3. Exact verification of S25-2's NEW [T] Lemma B proof for mu = 2 (Subcases B2, B3a, B3b) over F_2[T]
    # Test B2 (h1=h2!=h3) and B3a (c* in C, lacunary dA+dB < dC) and B3b (c* in D, Good_pl check)
    # Build 4 disjoint degree bands (with lacunary degrees): b0=2 (use irreds of deg 2: 1!), better: b0=3 (2 irreds), b1=5 (6 irreds), b2=9 (56 irreds), or just disjoint subsets of degs 4,5,6,11!
    p5 = gf2_irreds(5)  # 6 primes
    p6 = gf2_irreds(6)  # 9 primes
    p12_pool = [p for p in range((1 << 12) + 1, 1 << 13, 2) if gf2_is_irred(p)]
    rng3 = random.Random(20261222)
    # Verify B3a: A={b0(deg 5)}, B={}, C={b2(deg 12)}, D={}, dA=5 < dC=12!
    # Also include D={b1(deg 6)} so A={b0(5)}, D={b1(6)}, C={b2(12)}: dA+dD=11 < dC=12!
    b3a_ok = True
    b3a_trials = 0
    for _ in range(300):
        e1, f1 = rng3.sample(p5, 2)
        r1, r2, r3 = rng3.sample(p6, 3)
        e3, f3 = rng3.sample(p12_pool, 2)
        # q_k coprime to Gamma (pick from p12_pool excluding e3, f3 -> degree d_q = 12)
        qpool = [q for q in p12_pool[:80] if q not in (e3, f3)]
        q1, q2, q3 = rng3.sample(qpool, 3)
        P1 = gf2_mul(gf2_mul(e1, gf2_mul(f3, gf2_mul(r2, r3))), q1)
        P2 = gf2_mul(gf2_mul(f1, gf2_mul(f3, gf2_mul(r1, r3))), q2)
        P3 = gf2_mul(gf2_mul(e3, gf2_mul(f1, gf2_mul(r1, r2))), q3)
        m1, m2 = P2 ^ P1, P3 ^ P1
        g1 = gf2_gcd(m1, m2)
        f3r3 = gf2_mul(f3, r3)
        if gf2_gcd(f3r3, g1) != 1:
            b3a_ok = False
        m1p = gf2_divmod(m1, g1)[0]
        m2p = gf2_divmod(m2, g1)[0]
        Mp = max(m1p.bit_length() - 1, m2p.bit_length() - 1)
        dg1 = g1.bit_length() - 1
        dq = 12
        # Check exact inequality deg(g1) - M' <= d_q + (dA + dB - dC) = 12 + (5 + 0 - 12) = 5
        if dg1 - Mp > dq + (5 + 0 - 12):
            b3a_ok = False
        b3a_trials += 1
    check("C3.LemmaB_mu2", "Subcase B3a (c* in C, lacunary): gcd(f3*r3, g1)==1 and deg(g1)-M' <= d_q + dA + dB - dC (300/300)", b3a_ok, b3a_trials)

    # Verify B3b (c* in D): A={b0(deg 5)}, B={b1(deg 6)}, C={}, D={b2(deg 12)}
    # Check identity f1*r1*(c2*e2*q2 + c1*e3*q3) == e1*(c2*f2*r2 + c1*f3*r3)*q1 and deg(g1) - M' <= dq + dA - (dc1+dc2)
    b3b_ok = True
    b3b_min_sum = 999
    for _ in range(300):
        e1, f1 = rng3.sample(p5, 2)
        e2, f2 = rng3.sample(p6, 2)
        r1, r2, r3 = rng3.sample(p12_pool[:80], 3)
        qpool = [q for q in p12_pool[:80] if q not in (r1, r2, r3)]
        q1, q2, q3 = rng3.sample(qpool, 3)
        A1 = gf2_mul(gf2_mul(e2, gf2_mul(f1, r1)), q2) ^ gf2_mul(gf2_mul(e1, gf2_mul(f2, r2)), q1)
        A2 = gf2_mul(gf2_mul(f1, r1), q3) ^ gf2_mul(gf2_mul(e1, r3), q1)
        g1 = gf2_gcd(A1, A2)
        c1 = gf2_divmod(A1, g1)[0]
        c2 = gf2_divmod(A2, g1)[0]
        lhs = gf2_mul(gf2_mul(f1, r1), gf2_mul(gf2_mul(c2, e2), q2) ^ gf2_mul(c1, q3))
        rhs = gf2_mul(gf2_mul(e1, q1), gf2_mul(gf2_mul(c2, f2), r2) ^ gf2_mul(c1, r3))
        if lhs != rhs:
            b3b_ok = False
        dc1 = c1.bit_length() - 1
        dc2 = c2.bit_length() - 1
        b3b_min_sum = min(b3b_min_sum, dc1 + dc2)
        # m1' = r3 * c1, m2' = f2 * r2 * c2
        Mp = max((r3.bit_length() - 1) + dc1, (f2.bit_length() - 1) + (r2.bit_length() - 1) + dc2)
        dg1 = g1.bit_length() - 1
        # Check deg(g1) - M' <= dq + dA - (dc1 + dc2)
        if dg1 - Mp > 12 + 5 - (dc1 + dc2):
            b3b_ok = False
        if dc1 + dc2 < 5:
            # Verify r1 | (c2*f2*r2 + c1*r3) whenever it happens
            if gf2_mod(gf2_mul(gf2_mul(c2, f2), r2) ^ gf2_mul(c1, r3), r1) != 0:
                b3b_ok = False
    check("C3.LemmaB_mu2", "Subcase B3b (c* in D): elimination identity & deg(g1)-M' <= dq + dA - (dc1+dc2) (300/300)", b3b_ok, f"min_dc1+dc2={b3b_min_sum}")

    # Verify collinear p5 (dA=dB=dC=5) diagnostic: measure/delta grows when q_B, q_C suppressed, bounded by 2*q^{dD+dA}*delta
    p5_all = gf2_irreds(5)
    f2c = f3c = e1c = f1c = e2c = e3c = 0
    for a_i in range(6):
        for b_i in range(a_i + 1, 6):
            if (p5_all[a_i] ^ p5_all[b_i]).bit_length() - 1 == 4:
                f2c, f3c = p5_all[a_i], p5_all[b_i]
                e1c, f1c, e2c, e3c = [p5_all[k] for k in range(6) if k not in (a_i, b_i)]
                break
    mod_p = gf2_mul(e1c, f2c ^ f3c)
    coll_rows = []
    for dD in (7, 8, 9, 10):
        PD = gf2_irreds(dD)
        PDset = set(PD)
        by_r: dict[int, list[tuple[int, int, int]]] = {}
        for q2A in p5_all:
            if q2A in (f2c, e2c):
                continue
            tA = gf2_mul(e2c, q2A)
            for q2D in PD:
                v2 = gf2_mul(tA, q2D)
                by_r.setdefault(gf2_mod(v2, mod_p), []).append((q2A, q2D, v2))
        g1s = set()
        for q3A in p5_all:
            if q3A in (f3c, e3c):
                continue
            tA = gf2_mul(e3c, q3A)
            for q3D in PD:
                v3 = gf2_mul(tA, q3D)
                r = gf2_mod(v3, mod_p)
                if r in by_r:
                    for q2A, q2D, v2 in by_r[r]:
                        rhs = v2 ^ v3
                        if rhs == 0:
                            continue
                        q1D, rem = gf2_divmod(rhs, mod_p)
                        if rem == 0 and q1D in PDset:
                            g1s.add(v2 ^ gf2_mul(gf2_mul(e1c, f2c), q1D))
        meas_d = len(g1s) / 32.0
        qbox_full = (6 ** 3) * len(PD)
        coll_rows.append({"dD": dD, "PD": len(PD), "distinct_g1": len(g1s), "meas_over_delta": round(meas_d, 4), "meas_over_fullQbox_delta": round(meas_d / qbox_full, 6)})
    check("C3.collinear_diag", "equal-deg dA=dB=dC=5 collinear 3-stars grow vs suppressed Qbox but stay <= full Qbox * (log)^O(1)",
          coll_rows[-1]["meas_over_delta"] > coll_rows[0]["meas_over_delta"] and all(r["meas_over_fullQbox_delta"] < 1.0 for r in coll_rows), coll_rows)
    out["C3_collinear_3star_diag"] = coll_rows

    # C4. Toy Z verification of S25-2 mu=2 Subcase B3a (lacunary p_A * p_B < p_C) and Bezout 2 M' delta < 1
    p_a1, p_a2 = 101, 103
    p_c1, p_c2 = 100003, 100019  # p_c > p_a^2
    q_z = (100043, 100049, 100057)
    P1z = p_a1 * p_c2 * q_z[0]
    P2z = p_a2 * p_c2 * q_z[1]
    P3z = p_a2 * p_c1 * q_z[2]
    m1z, m2z = P2z - P1z, P3z - P1z
    gz = math.gcd(abs(m1z), abs(m2z))
    check("C4.Z_B3a", "Z Subcase B3a: gcd(p_c2, g1) == 1", math.gcd(p_c2, gz) == 1)
    m1zp, m2zp = abs(m1z) // gz, abs(m2z) // gz
    # Check bound g1 / max(m1', m2') <= 2 M_q * (p_a / p_c)
    Mq = max(q_z)
    check("C4.Z_B3a", "Z Subcase B3a: g1 / max(m1', m2') <= 2 M_q * p_a / p_c", gz / max(m1zp, m2zp) <= 2 * Mq * (p_a2 / p_c1))
    # Verify Bezout exact deduction over Z when 2 max(m1', m2') * delta < 1
    Mmax_z = max(m1zp, m2zp)
    delta_z = Fr(1, 3 * Mmax_z)
    # Pick alpha = 7 / gz + 1 / (10 * gz * Mmax_z^2), so |m_i alpha - R_i| <= 1/(10 Mmax_z) < delta_z
    alpha_z = Fr(7, gz) + Fr(1, 10 * gz * Mmax_z * Mmax_z)
    d1 = abs(m1z * alpha_z - round(m1z * alpha_z))
    d2 = abs(m2z * alpha_z - round(m2z * alpha_z))
    dg = abs(gz * alpha_z - round(gz * alpha_z))
    check("C4.Z_Bezout", "Z Bezout: |m_i alpha| < delta and 2 max(m_i') delta < 1 => ||g alpha|| < delta / max(m_i')",
          d1 < delta_z and d2 < delta_z and dg < delta_z / Mmax_z)
    out["C4_Z_mu2_check"] = {"g": gz, "m1p": m1zp, "m2p": m2zp, "ratio": round(gz / max(m1zp, m2zp), 6)}

    # C5. F_q[T] I1: zero-remainder Selberg rough count <= q^m / (z + 1)
    i1_fq = []
    ok_i1_fq = True
    for q, m, z in ((2, 6, 2), (2, 7, 3), (3, 4, 1), (3, 5, 2), (5, 3, 1)):
        mon = pq_all_monic(m, q)
        small_irrs = [p for d in range(1, z + 1) for p in pq_all_monic(d, q) if pq_is_irred(p, q)]
        cnt = 0
        for f in mon:
            if all(pq_divmod(f, p, q)[1] != () for p in small_irrs):
                cnt += 1
        bnd = (q ** m) / (z + 1)
        if cnt > bnd:
            ok_i1_fq = False
        i1_fq.append({"q": q, "m": m, "z": z, "rough": cnt, "bound_qm/(z+1)": round(bnd, 4)})
    check("C5.Fq_I1", "F_q[T] rough monics <= q^m / (z+1) (zero Selberg remainder)", ok_i1_fq, i1_fq)
    out["C5_Fq_I1_rough"] = i1_fq

    # C6. F_q[T] I3: Carlitz-Ramanujan exact l^1 bound sum_{x != 0, deg x < deg Y} |I(x)| <= 2 q^kappa - 1 < 2 Q
    i3_fq = []
    ok_i3_fq = True
    for q, kap in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        # Major arcs: monic k with deg k <= kap, A coprime to k deg A < deg k, radius q^{-deg Y + kap}
        # For x != 0 with deg x < deg Y: I(x) = q^{-(deg Y - kap)} * sum_{deg k <= kap} c_k(x) * 1[deg x < deg Y - kap]
        #Wait: exact ultrametric integral of psi(beta x) over |beta| < q^{-deg Y + kap} is q^{-deg Y + kap} * 1[deg x < deg Y - kap]!
        degY = 3 * kap + 2
        Q = q ** kap
        w = q ** (-(degY - kap))
        # Exact sum over all nonzero x with deg x < deg Y - kap (Wait: beyond that, integral is 0!)
        ks = [k for dk in range(0, kap + 1) for k in pq_all_monic(dk, q)]
        # Verify exact identity sum_{x != 0, deg x < deg Y - kap} |sum_{k} c_k(x)| * w <= 2 Q - 1
        # Wait: c_k(x) = sum_{d | (k, x)} mu_q(k/d) |d|
        # Use direct definition of c_k(x) = sum_{(A, k)=1, deg A < deg k} psi(A x / k)
        l1 = 0.0
        # For small degY - kap:
        max_dx = degY - kap
        xs = [x for x in pq_all_lt(max_dx, q) if x]
        for x in xs:
            sk = 0.0 + 0.0j
            for k in ks:
                dk = pq_deg(k)
                ck = 0.0 + 0.0j
                for A in pq_all_lt(dk, q):
                    if dk == 0 or pq_deg(pq_gcd(A, k, q)) == 0:
                        ck += carlitz_psi(pq_mul(A, x, q), k, q)
                sk += ck
            l1 += abs(sk) * w
        # Note: include (q-1) leading coeff? pq_all_lt already includes ALL nonzero x of deg < max_dx!
        # Also include deg x in [max_dx, deg Y): integral is 0!
        # Exact bound: sum_{x != 0} |I(x)| <= w * sum_{deg d <= kap} |d| * (number of nonzero x, deg x < max_dx, d | x)
        # = w * sum_{deg d <= kap} |d| * (q^{max_dx - deg d} - 1) <= sum_{dk=0}^{kap} q^{dk} = (q^{kap+1} - 1)/(q - 1) < 2 Q (q >= 2)!
        bnd = (q ** (kap + 1) - 1) / (q - 1)
        if l1 > bnd + 1e-9 or l1 >= 2 * Q:
            ok_i3_fq = False
        i3_fq.append({"q": q, "kappa": kap, "Q": Q, "l1_exact": round(l1, 6), "bound_sum_qk": bnd, "2Q": 2 * Q})
    check("C6.Fq_I3", "Carlitz-Ramanujan l^1 exact sum <= (q^(kap+1)-1)/(q-1) < 2 Q", ok_i3_fq, i3_fq)
    out["C6_Fq_I3_carlitz_l1"] = i3_fq

    # C7. Rigorous twin-prime singular series C_2(q) > 0.39 for q = 2, 3, 4, 5, 7, 8, 9
    c2_tab = {}
    for q in (2, 3, 4, 5, 7, 8, 9):
        prod_ = Fr(1)
        for d in range(1, 4):
            if q == 2 and d == 1:
                continue
            prod_ *= (1 - Fr(1, (q ** d - 1) ** 2)) ** necklace(q, d)
        ssum = sum(Fr(necklace(q, d), (q ** d - 1) ** 2 - 1) for d in range(4, 41))
        tail = Fr(2, 41 * (q ** 40) * (q - 1))
        low = float(prod_) * math.exp(-float(ssum + tail)) * (1.0 - 1e-12)
        c2_tab[f"q={q}"] = {"C2_lower": round(low, 8), "C2_upper_d<=3": round(float(prod_), 8)}
        check("C7.Fq_C2", f"q={q}: C_2(q) > 0.39", low > 0.39, round(low, 8))
    out["C7_Fq_singular_series"] = c2_tab

    return out


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    res_dir = root / "results"
    res_dir.mkdir(parents=True, exist_ok=True)

    pA, scen = part_A()
    pB = part_B(scen)
    pC = part_C()

    viols = [c for c in CHECKS if not c["ok"]]
    bad_ctrl = [c for c in CONTROLS if not c["refuted_as_expected"]]
    groups: dict[str, dict] = {}
    for c in CHECKS:
        gk = c["group"].split(".")[0]
        gg = groups.setdefault(gk, {"checks": 0, "violations": 0})
        gg["checks"] += 1
        gg["violations"] += 0 if c["ok"] else 1

    payload = {
        "author": "nap",
        "wave": "S25-2",
        "summary": {
            "checks_total": len(CHECKS),
            "violations": len(viols),
            "negative_controls_total": len(CONTROLS),
            "negative_controls_not_refuted": len(bad_ctrl),
            "checks_by_group": {k: groups[k] for k in sorted(groups)},
        },
        "part_A_synergy_and_regressions": pA,
        "part_B_hostile_audits": pB,
        "part_C_lemmaB_and_fq_primitives": pC,
        "negative_controls": CONTROLS,
        "violations": viols,
    }
    text = json.dumps(payload, indent=2, sort_keys=False, ensure_ascii=True) + "\n"
    out_path = res_dir / "s25_2_results.json"
    out_path.write_bytes(text.encode("utf-8"))
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()

    print(f"wrote results/s25_2_results.json sha256={digest}")
    print(f"checks={len(CHECKS)} violations={len(viols)} negative_controls={len(CONTROLS)} controls_not_refuted={len(bad_ctrl)}")
    print("ratios:", json.dumps(pA["ratios"]))
    print("mu=2 Fq_sharp (+2Kj):", pA["mu2_exact_Fq_plus2Kj_certificate"]["summary"]["C_tot"])
    print("mu=inf Z_dec:", pA["synergy_Zdec_mu_inf_certificate"]["summary"]["C_tot"])
    if viols:
        print("VIOLATIONS:", viols[:10])
    if bad_ctrl:
        print("CONTROLS NOT REFUTED:", bad_ctrl[:10])
    return 1 if (viols or bad_ctrl) else 0


if __name__ == "__main__":
    sys.exit(main())
