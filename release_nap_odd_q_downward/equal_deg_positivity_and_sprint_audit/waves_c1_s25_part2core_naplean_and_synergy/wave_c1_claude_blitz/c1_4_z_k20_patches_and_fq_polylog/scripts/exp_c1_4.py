#!/usr/bin/env python3
# Author: nap
# Wave C1-4: exact certificates for
#   (A) the three Z-patches (Type I at Z = exp(L^0.999), Rankin-Mertens, operator numerics)
#       of the polylog cofactor-Goldbach blueprint, and
#   (B) the unconditional (Weil RH) F_q[T] analogue,
# plus four tightenings of the exponent program found in this wave:
#   I1 = sparse Cauchy-Schwarz (l^2-sparsity of the cofactor weight c),
#   I2 = weighted sum over the dyadic scales d_0,
#   I3 = l^1 bound for the major-arc integral (Ramanujan / Carlitz-Ramanujan sums),
#   I4 = decoupled threshold exponent for the exceptional characters (major arcs over Z).
# Exit status 0 means: every check holds and every negative control is refuted as expected.
# Pure Python 3 standard library. Deterministic. Exact fractions.Fraction for every exponent
# and every C_tot. Run:  py -3 -B -I scripts/exp_c1_4.py   (twice; the SHA-256 must agree).
# UTF-8 without BOM, LF line endings, no personal data.

from __future__ import annotations

import cmath
import hashlib
import json
import math
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

# ---------------------------------------------------------------------------
# Check registry
# ---------------------------------------------------------------------------

CHECKS = []      # every asserted inequality: must hold (a failure is a "violation")
CONTROLS = []    # negative controls: statements that are EXPECTED to fail (refuted claims)


def check(group: str, name: str, ok: bool, detail=None) -> bool:
    CHECKS.append({"group": group, "name": name, "ok": bool(ok), "detail": detail})
    return bool(ok)


def control(group: str, name: str, fails_as_expected: bool, detail=None) -> bool:
    """A negative control passes when the tested (false) statement really fails."""
    CONTROLS.append({"group": group, "name": name, "refuted_as_expected": bool(fails_as_expected),
                     "detail": detail})
    return bool(fails_as_expected)


def D(s: str) -> Fr:
    return Fr(s)


def ceil_fr(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


def fstr(x: Fr, nd: int = 6) -> str:
    """Exact decimal string when the denominator is a power of 10, else a rounded decimal."""
    den = x.denominator
    t = den
    while t % 2 == 0:
        t //= 2
    while t % 5 == 0:
        t //= 5
    if t == 1:
        s = "-" if x < 0 else ""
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
            digits = str(num).rjust(k + 1, "0")
            if k == 0:
                return s + digits
            return s + digits[:-k] + "." + digits[-k:]
    return f"{float(x):.{nd}f}"


# ===========================================================================
# PART A.  The exact exponent program
# ===========================================================================
#
# Notation (L = log N over Z;  L <-> n = deg F over F_q[T]).
#   eps            band width:  P_i = { L^{C_i} < p <= L^{(1+eps) C_i} }
#   r, j, m        R = L^r / 2 (moment order), J = L^j (list length), cut = L^m (memory cutoff)
#   eta            roughness deficit: Z = exp(L^{1-eta})
#   A_w            saving needed in the weighted asymptotic            (A_w  > 1)
#   A_T3           saving needed per Type II box                        (O(L) boxes)
#   A_Q            saving needed in Q_Y << X Y L^{-A_Q}
#   E_0            trace exponent (7.1):  trace <= U W L^{-2 R E_0}
#   A_op = E_0 + Delta_op   per-operator signed bound L^{-A_op}
#   A_0            major-arc parameter  Q = L^{A_0}
#   C_s            exponent of the absolute operator bound L^{C_s}
#   M_0            rank threshold s_0 = ceil(R / M_0)
#   C_0 < C_1 < ... < C_{K-1}   band exponents;  S_i = C_0 + ... + C_i;  C_tot = ceil((1+eps) S_{K-1})
#
# Levers (flags):
#   low2   exact low_term budget 2*Delta_op*R  (S24-3 catch B)            [S23-2 used Delta_op*R]
#   ebad   E_base includes E_bad               (S24-3 catch C)
#   I1     sparse Cauchy-Schwarz:      A_Q = 2 A_T3 - 1 + dY               (new, this wave)
#   I2     weighted d_0-sum:           E_0 = A_Q + 2 eta + dS              (new, this wave)
#   arc_abs  exponent multiplier of A_0 in C_s:   3 (verbatim sup x count), 2.001 (S24-3, Wigert),
#            1.001 (I3, l^1 bound; new, this wave)
#   arc_pt   multiplier of A_0 in the pointwise arc table / E_bad / unlinked part (3 = verbatim)

LN2_LO = Fr(6931, 10000)   # rational lower bound for ln 2 (only used for a conservative constant)

BASE = dict(r=D("0.5"), j=D("0.499"), m=D("0.501"), eta=D("0.001"), d=D("0.0001"),
            dA=D("0.001"), dB=D("0.001"), dY=D("0.001"), dS=D("0.001"),
            A0_gap=D("0.001"), alpha1=D("0.499"))


def program(*, eps: Fr, K, delta_op: Fr, low2: bool, ebad: bool, I1: bool, I2: bool,
            arc_abs: Fr, arc_pt: Fr, maj: str, etheta_legacy: bool = False, **over):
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
    gamma = 3 + 2 * eps + d
    AG = AQ + j + d
    Ebad = arc_pt * A0 + 2 + AG + d
    if ebad:
        Etheta = K * m + 2 * Aop + d
        Ebase = Etheta + Ebad + 2 * K * j + d
    else:  # S23-2 (incorrect) bookkeeping, reproduced only for the record
        Etheta = max(K * m + 2 * Aop + d, 3 * A0 + 2 + Aop + d)
        Ebase = Etheta + 2 * K * j + d
    Cs = arc_abs * A0 + m * K + d
    nu = 2 * (r + m) + d
    budget = (2 if low2 else 1) * delta_op - d
    M0 = (nu + Cs + Aop) / budget if budget > 0 else None
    c_item3 = (nu + M0 * (2 * Cs + 2 * E0 + d)) / p["alpha1"] if M0 is not None else None
    c_arc = 2 * (arc_pt * A0 + m * K) + 2 * Aop + d
    c_unl = arc_pt * A0 + Aop + d
    if maj == "Z_lean":       # verbatim pinned Lean: l = ceil(2L/log y0), eps = 1/100 in (E2)
        c_maj = 2 * (6 * Emaj + 3) / D("0.08")
    elif maj == "Z":          # S23-2/S24-3 blueprint: l = ceil(log(QN)/log y0), eps = 1/1000 in (E2)
        c_maj = D("1.001") * (6 * Emaj + 3) / D("0.098")
    elif maj == "Z_dec":      # I4 (this wave): threshold exponent E/2 (off-X term enters squared), blocks
        c_maj = D("1.001") * (4 * Emaj + 3) / D("0.098")
    elif maj == "Z_grid":     # informal notes, Steps 4-5 (Mellin + tau-grid), threshold exponent E/2
        c_maj = D("1.001") * (Emaj + 3) / D("0.098")
    elif maj == "Fq_s23":     # S23-2 constant (refuted by S24-3: l! contributes +1)
        c_maj = D("1.001") * (2 * Emaj + D("0.01")) / D("0.099")
    elif maj == "Fq":         # S24-3 conservative constant (with an extra 1/ln 2)
        c_maj = D("1.001") * (2 * Emaj + 1) / (D("0.099") * LN2_LO)
    elif maj == "Fq_sharp":   # this wave: no 1/ln q is needed (see PROOF_FQ, Prop. G3)
        c_maj = D("1.001") * (2 * Emaj + 1) / D("0.099")
    else:
        raise ValueError(maj)
    cons = {"Bad2_E_base": Ebase, "Major": c_maj, "ArcTable": c_arc, "Unlinked": c_unl}
    if c_item3 is not None:
        cons["Item3"] = c_item3
    C0 = max(cons.values())
    dom = max(sorted(cons), key=lambda k: cons[k])
    C0i = ceil_fr(C0) + 1
    Ebi = ceil_fr(Ebase) + 1
    C = [Fr(C0i)]
    S = [Fr(C0i)]
    for _ in range(1, K):
        Ci = Ebi + (gamma - 1) * S[-1]
        C.append(Ci)
        S.append(S[-1] + Ci)
    Ctot = ceil_fr((1 + eps) * S[-1])
    out = dict(p)
    out.update(eps=eps, K=K, delta_op=delta_op, low2=low2, ebad=ebad, I1=I1, I2=I2,
               arc_abs=arc_abs, arc_pt=arc_pt, maj=maj, Aw=Aw, AT3=AT3, AQ=AQ, E0=E0, Aop=Aop,
               A0=A0, Emaj=Emaj, Kmin_real=Kmin_real, gamma=gamma, AG=AG, Ebad=Ebad,
               Etheta=Etheta, Ebase=Ebase, Cs=Cs, nu=nu, M0=M0, cons=cons, C0=C0, dom=dom,
               C0i=C0i, Ebi=Ebi, C=C, S=S, Ctot=Ctot, budget=budget)
    return out


def certify(p, tag: str):
    """Exact (Fraction) verification of every constraint of the program for the tower in p.
    Returns the list of (id, slack) and registers each as a check."""
    g = "A.cert." + tag
    r, j, m, eta, d = p["r"], p["j"], p["m"], p["eta"], p["d"]
    K, eps = p["K"], p["eps"]
    C, S = p["C"], p["S"]
    rows = []

    def req(cid, lhs, rhs, text):
        slack = lhs - rhs
        rows.append({"id": cid, "text": text, "slack": fstr(slack, 6), "ok": slack >= 0})
        check(g, cid, slack >= 0, text)

    req("C01", r - j, Fr(0) + Fr(1, 10**9), "j < r   (class count / 2^{K(J+1)} absorbed)")
    req("C02", m - r, Fr(1, 10**9), "r < m   (memory cutoff)")
    req("C03", 1 - r - j, Fr(1, 10**9), "r + j < 1   (equidistribution, list primes)")
    req("C04", p["Aw"], 1 + Fr(1, 10**9), "A_w > 1   (main term N/L)")
    req("C05", p["AT3"], p["Aw"] + 1, "A_T3 >= A_w + 1   (O(L) Type II boxes)")
    req("C06", p["AQ"], 2 * p["AT3"] - (1 if p["I1"] else 0) + Fr(1, 10**9),
        "A_Q > 2 A_T3 - sigma_c   (Cauchy-Schwarz; sigma_c = 1 with I1, 0 without)")
    req("C07", p["E0"], p["AQ"] + 2 * eta + (0 if p["I2"] else j),
        "E_0 >= A_Q + 2 eta (+ j without I2)   (Hoelder + sum over d_0)")
    req("C08", p["budget"], Fr(1, 10**9), "low-rank budget (2 Delta_op - d) > 0")
    req("C09", p["A0"], p["Aop"] + Fr(1, 10**9), "A_0 > A_op   (unlinked part)")
    req("C10", K * j, m + 2 * p["Aop"] + d, "K j >= m + 2 A_op + d   (Schur table, linked part)")
    req("C11", p["Etheta"], K * m + 2 * p["Aop"] + d, "E_theta >= K m + 2 A_op + d   (Good2 threshold)")
    req("C12", p["AG"], p["AQ"] + j + d, "A_G >= A_Q + j + d   (good-state removal, sum over d_0)")
    req("C13", p["Ebad"], p["arc_pt"] * p["A0"] + 2 + p["AG"] + d, "E_bad >= arc_pt A_0 + 2 + A_G + d")
    req("C14", C[0], p["Etheta"] + p["Ebad"] + 2 * K * j + d, "gap, i = 0:  C_0 >= E_theta + E_bad + 2 K j + d")
    worst = None
    for i in range(1, K):
        sl = C[i] - (p["Etheta"] + p["Ebad"] + 2 * K * j + d + 2 * (1 + eps) * S[i - 1])
        if worst is None or sl < worst[1]:
            worst = (i, sl)
        if sl < 0:
            check(g, f"C15[{i}]", False, "gap condition fails")
    if worst is not None:
        rows.append({"id": "C15", "text": "gap, 1 <= i < K:  C_i >= E_theta + E_bad + 2 K j + d + 2(1+eps) S_{i-1}"
                     f"  (min slack at i = {worst[0]})", "slack": fstr(worst[1], 6), "ok": worst[1] >= 0})
        check(g, "C15", worst[1] >= 0, "gap condition for all i >= 1")
    ok_disj = all(C[i + 1] >= (1 + eps) * C[i] for i in range(K - 1))
    rows.append({"id": "C16", "text": "disjoint bands: C_{i+1} >= (1+eps) C_i", "slack": "-", "ok": ok_disj})
    check(g, "C16", ok_disj)
    req("C17", p["Cs"], p["arc_abs"] * p["A0"] + m * K + d, "C_s >= arc_abs A_0 + m K + d   (absolute operator bound)")
    req("C18", p["nu"], 2 * (r + m) + d, "nu >= 2(r+m) + d   ((Nt^2)^s <= L^{nu s})")
    req("C19", p["M0"] * p["budget"], p["nu"] + p["Cs"] + p["Aop"], "M_0 (2 Delta_op - d) >= nu + C_s + A_op   (low rank)")
    req("C20", p["alpha1"] * C[0], p["nu"] + p["M0"] * (2 * p["Cs"] + 2 * p["E0"] + d),
        "alpha_1 C_0 >= nu + M_0 (2 C_s + 2 E_0 + d)   (high rank, Item 3)")
    req("C21", C[0], 2 * (p["arc_pt"] * p["A0"] + m * K) + 2 * p["Aop"] + d, "C_0 >= 2(arc_pt A_0 + m K) + 2 A_op + d   (arc table)")
    req("C22", Fr(1, 5) * S[-1], 2 * (p["arc_pt"] * p["A0"] + m * K) + 2 * p["Aop"] + d, "0.2 S_{K-1} >= same   (Y^{-0.2} in the arc table)")
    req("C23", C[0], p["arc_pt"] * p["A0"] + p["Aop"] + d, "C_0 >= arc_pt A_0 + A_op + d   (unlinked part)")
    req("C24", S[-1], 3 * p["A0"] + Fr(1, 10**9), "S_{K-1} > 3 A_0   (disjoint arcs, Y > 32 Q^3)")
    req("C25", C[0], p["cons"]["Major"], "C_0 >= C_0^{Maj}   (exceptional characters)")
    req("C26", S[-1], 2 * K * j + 2 * p["Ebad"] + d, "S_{K-1} >= 2 K j + 2 E_bad + d   (Good1 measure)")
    req("C27", Fr(p["Ctot"]), (1 + eps) * S[-1], "C_tot >= (1+eps) S_{K-1}")
    return rows


def brief(p):
    return {
        "K": p["K"], "eps": fstr(p["eps"]), "delta_op": fstr(p["delta_op"]),
        "A_w": fstr(p["Aw"]), "A_T3": fstr(p["AT3"]), "A_Q": fstr(p["AQ"]), "E_0": fstr(p["E0"]),
        "A_op": fstr(p["Aop"]), "A_0": fstr(p["A0"]), "E_maj": fstr(p["Emaj"]),
        "gamma": fstr(p["gamma"]), "E_theta": fstr(p["Etheta"]), "E_bad": fstr(p["Ebad"]),
        "E_base": fstr(p["Ebase"]), "C_s": fstr(p["Cs"]), "nu_Nt": fstr(p["nu"]),
        "M_0": f"{float(p['M0']):.6f}",
        "C0_constraints": {k: f"{float(v):.4f}" for k, v in sorted(p["cons"].items())},
        "dominant": p["dom"], "C_0_int": p["C0i"], "E_base_int": p["Ebi"],
        "K_min_real": f"{float(p['Kmin_real']):.6f}",
        "C_tot": str(p["Ctot"]), "digits": len(str(p["Ctot"])),
        "log10_C_tot": round(math.log10(p["Ctot"]), 4),
    }


def best_over_grid(*, eps, K_range, flags, step=Fr(1, 1000)):
    """Minimise C_tot over K and Delta_op (grid of step 0.001), for fixed flags."""
    best = None
    per_K = {}
    first_feasible = None
    for K in K_range:
        base = program(eps=eps, K=K, delta_op=step, **flags)
        dmax = (K * base["j"] - base["m"] - base["d"]) / 2 - base["E0"]
        if dmax < step:
            per_K[K] = None
            continue
        if first_feasible is None:
            first_feasible = K
        # fine grid (0.001) for the three smallest feasible K, coarse grid (0.01) beyond:
        # C_tot grows by a factor ~ gamma per extra level, so the optimum is never far from K_min
        stp = step if K <= first_feasible + 2 else 10 * step
        bK = None
        t = 1
        while t * stp <= dmax:
            p = program(eps=eps, K=K, delta_op=t * stp, **flags)
            if p["M0"] is not None and K * p["j"] >= p["m"] + 2 * p["Aop"] + p["d"]:
                if bK is None or p["Ctot"] < bK["Ctot"]:
                    bK = p
            t += 1
        per_K[K] = bK
        if bK is not None and (best is None or bK["Ctot"] < best["Ctot"]):
            best = bK
    return best, per_K


def part_A():
    out = {}
    e01 = D("0.01")
    # ---- A1. bit-for-bit reproduction of the published integers --------------------------------
    legacy = dict(low2=False, ebad=False, I1=False, I2=False, arc_abs=Fr(3), arc_pt=Fr(3), maj="Z")
    s4 = program(eps=e01, K=None, delta_op=D("0.23"), **legacy)
    s5 = program(eps=e01, K=None, delta_op=D("0.23"), low2=False, ebad=False, I1=False, I2=False,
                 arc_abs=Fr(2), arc_pt=Fr(2), maj="Fq_s23")
    repro = {"S23_2_S4_Z": brief(s4), "S23_2_S5_Fq_arcQ2": brief(s5)}
    check("A.repro", "S23-2 S4 Z = 20717595199788", s4["Ctot"] == 20717595199788, str(s4["Ctot"]))
    check("A.repro", "S23-2 S5 Fq = 14665886444662", s5["Ctot"] == 14665886444662, str(s5["Ctot"]))
    published = {("Z", "3", "0.01"): 10387844769002, ("Z", "3", "0.05"): 17744405204688,
                 ("Z", "3", "1"): 296877149755116468, ("Z", "2.001", "0.01"): 7365322096325,
                 ("Z", "2.001", "0.05"): 12580589805220, ("Z", "2.001", "1"): 210326933265371025}
    for (mj, arc, eps), val in sorted(published.items()):
        for mj2 in ("Z", "Fq"):
            # S24-3 used one multiplier for C_s and the arc table, and 3 A_0 inside E_bad.
            p = program(eps=D(eps), K=None, delta_op=D("0.23"), low2=True, ebad=True, I1=False,
                        I2=False, arc_abs=D(arc), arc_pt=D(arc), maj=mj2)
            # E_bad in S24-3 always used 3 A_0: recompute with that convention
            p = _s24_convention(D(eps), D(arc), mj2)
            repro[f"S24_3_{mj2}_arcQ{arc}_eps{eps}"] = brief(p)
            check("A.repro", f"S24-3 {mj2} arcQ={arc} eps={eps} = {val}", p["Ctot"] == val, str(p["Ctot"]))
    for mj2 in ("Z", "Fq"):
        # the S24-3 headline only needs the exponent 2.001 inside C_s; every sup-times-count
        # use of the arc integral (arc table, E_bad, unlinked collisions) may keep the verbatim 3
        p = program(eps=e01, K=20, delta_op=D("0.23"), low2=True, ebad=True, I1=False, I2=False,
                    arc_abs=D("2.001"), arc_pt=Fr(3), maj=mj2)
        repro[f"S24_3_{mj2}_Cs2.001_arcpt3_eps0.01"] = brief(p)
        check("A.repro", f"S24-3 integer unchanged with arc_abs = 2.001, arc_pt = 3 ({mj2})",
              p["Ctot"] == 7365322096325, str(p["Ctot"]))
        certify(p, f"S24_3_{mj2}_Cs2.001_arcpt3")
    out["reproduction"] = repro

    # ---- A2. the patched programs ---------------------------------------------------------------
    scen = {}
    lever_sets = [
        ("P0_S24_3_arcQ3_verbatim", dict(low2=True, ebad=True, I1=False, I2=False, arc_abs=Fr(3), arc_pt=Fr(3))),
        ("P1_I3_only", dict(low2=True, ebad=True, I1=False, I2=False, arc_abs=D("1.001"), arc_pt=Fr(3))),
        ("P2_I1_only", dict(low2=True, ebad=True, I1=True, I2=False, arc_abs=Fr(3), arc_pt=Fr(3))),
        ("P3_I2_only", dict(low2=True, ebad=True, I1=False, I2=True, arc_abs=Fr(3), arc_pt=Fr(3))),
        ("P4_I1_I2", dict(low2=True, ebad=True, I1=True, I2=True, arc_abs=Fr(3), arc_pt=Fr(3))),
        ("P5_I1_I2_I3", dict(low2=True, ebad=True, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3))),
    ]
    best_tab = {}
    for name, fl in lever_sets:
        for mj in ("Z_lean", "Z", "Z_dec", "Z_grid", "Fq", "Fq_sharp"):
            flags = dict(fl)
            flags["maj"] = mj
            best, per_K = best_over_grid(eps=e01, K_range=range(10, 22), flags=flags)
            key = f"{name}__{mj}"
            best_tab[key] = brief(best)
            best_tab[key]["per_K_C_tot"] = {str(K): (str(v["Ctot"]) if v is not None else "infeasible")
                                             for K, v in per_K.items()}
            scen[key] = best
    out["best_by_lever_set_eps0.01"] = best_tab

    # headline towers and their certificates
    heads = {}
    for key in ("P5_I1_I2_I3__Z_dec", "P5_I1_I2_I3__Z", "P5_I1_I2_I3__Fq_sharp", "P5_I1_I2_I3__Fq",
                "P4_I1_I2__Z", "P0_S24_3_arcQ3_verbatim__Z"):
        p = scen[key]
        rows = certify(p, key)
        heads[key] = {"summary": brief(p), "certificate": rows,
                      "tower_C_i": [fstr(c, 4) for c in p["C"]],
                      "tower_C_i_exact": [f"{c.numerator}/{c.denominator}" for c in p["C"]],
                      "S_K_minus_1_exact": f"{p['S'][-1].numerator}/{p['S'][-1].denominator}"}
    out["headline_certificates"] = heads

    # eps-dependence of the headline program
    eps_tab = {}
    for eps in ("0.001", "0.01", "0.05", "0.2", "1"):
        for mj in ("Z_dec", "Fq_sharp"):
            fl = dict(low2=True, ebad=True, I1=True, I2=True, arc_abs=D("1.001"), arc_pt=Fr(3), maj=mj)
            best, _ = best_over_grid(eps=D(eps), K_range=range(13, 17), flags=fl)
            certify(best, f"eps{eps}_{mj}")
            eps_tab[f"eps={eps}__{mj}"] = brief(best)
    out["headline_eps_dependence"] = eps_tab

    # ---- A3. minimal K (exact) -----------------------------------------------------------------
    kmin = {}
    for name, I1, I2 in (("legacy (no I1, no I2)", False, False), ("I1 only", True, False),
                         ("I2 only", False, True), ("I1 + I2", True, True)):
        base = program(eps=e01, K=30, delta_op=Fr(1, 1000), low2=True, ebad=True, I1=I1, I2=I2,
                       arc_abs=Fr(3), arc_pt=Fr(3), maj="Z")
        # smallest K with K j >= m + 2 (E0 + d/2) + d  (Delta_op > d/2 is forced by the low-rank budget)
        need = base["m"] + 2 * (base["E0"] + base["d"] / 2) + base["d"]
        Kstar = ceil_fr(need / base["j"])
        if Kstar * base["j"] == need:
            Kstar += 1
        infeasible_below = (Kstar - 1) * base["j"] < need
        # slack-free statement: j < 1/2 < m and all slacks > 0  =>  K > (1/2 + 2 E0_floor)/(1/2)
        E0_floor = (3 if I1 else 4) + (0 if I2 else Fr(1, 2))   # limit of E0 as slacks -> 0, eta -> 0, j -> 1/2
        K_floor = 1 + 4 * E0_floor                                # K > K_floor  (strict)
        kmin[name] = {"E_0": fstr(base["E0"]), "K_min": Kstar, "K_min_minus_1_infeasible": infeasible_below,
                      "limit_E0_floor": fstr(Fr(E0_floor)), "structural_bound": f"K > {fstr(Fr(K_floor))}",
                      "structural_K_min": int(K_floor) + 1}
        check("A.kmin", f"{name}: K = {Kstar} feasible, K = {Kstar - 1} infeasible", infeasible_below)
        check("A.kmin", f"{name}: structural floor agrees", int(K_floor) + 1 == Kstar,
              f"floor {int(K_floor) + 1} vs program {Kstar}")
    out["minimal_K"] = kmin
    control("A.kmin", "K = 19 feasible in the legacy program (refuted)",
            kmin["legacy (no I1, no I2)"]["K_min"] == 20)
    control("A.kmin", "K = 13 feasible with I1 + I2 (refuted)", kmin["I1 + I2"]["K_min"] == 14)

    # ---- A4. floor: C_tot with C_0 deleted (only the Bad2 gap recursion) -------------------------
    floors = {}
    for K in (14, 16, 18, 20):
        g = 3 + 2 * e01 + D("0.0001")
        s = Fr(1)
        for _ in range(K - 1):
            s = g * s
        floors[str(K)] = {"gamma^(K-1)": f"{float(s):.6e}", "log10": round(math.log10(float(s)), 4)}
    out["gap_recursion_floor_gamma_pow"] = floors
    return out, scen


def _s24_convention(eps, arc, mj):
    """S24-3's evaluate_chain: C_s and the arc table use `arc`, E_bad uses 3 A_0, no 'Unlinked' row."""
    p = program(eps=eps, K=None, delta_op=D("0.23"), low2=True, ebad=True, I1=False, I2=False,
                arc_abs=arc, arc_pt=arc, maj=mj)
    # rebuild E_bad / E_base with 3 A_0 exactly as in S24-3
    Ebad = 3 * p["A0"] + 2 + p["AG"] + p["d"]
    Etheta = p["K"] * p["m"] + 2 * p["Aop"] + p["d"]
    Ebase = Etheta + Ebad + 2 * p["K"] * p["j"] + p["d"]
    cons = dict(p["cons"])
    cons["Bad2_E_base"] = Ebase
    cons.pop("Unlinked", None)
    C0 = max(cons.values())
    C0i = ceil_fr(C0) + 1
    Ebi = ceil_fr(Ebase) + 1
    C = [Fr(C0i)]
    S = [Fr(C0i)]
    for _ in range(1, p["K"]):
        Ci = Ebi + (p["gamma"] - 1) * S[-1]
        C.append(Ci)
        S.append(S[-1] + Ci)
    q = dict(p)
    q.update(Ebad=Ebad, Etheta=Etheta, Ebase=Ebase, cons=cons, C0=C0, C0i=C0i, Ebi=Ebi, C=C, S=S,
             dom=max(sorted(cons), key=lambda k: cons[k]), Ctot=ceil_fr((1 + eps) * S[-1]))
    return q


# ===========================================================================
# PART B.  Integer-side numerical tests of every inequality used by the patches
# ===========================================================================

def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    i = 2
    while i * i <= limit:
        if spf[i] == i:
            for k in range(i * i, limit + 1, i):
                if spf[k] == k:
                    spf[k] = i
        i += 1
    return spf


MERTENS_M = 0.2614972128476428
EULER_GAMMA = 0.5772156649015329


def tau_int(n: int, spf) -> int:
    t = 1
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        t *= e + 1
    return t


def phi_int(n: int, spf) -> int:
    res = n
    x = n
    while x > 1:
        p = spf[x]
        res -= res // p
        while x % p == 0:
            x //= p
    return res


def mobius_int(n: int) -> int:
    mu, x, p = 1, n, 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            mu = -mu
        p += 1
    if x > 1:
        mu = -mu
    return mu


def part_B(scen):
    out = {}
    LIM = 1_000_000
    spf = sieve_spf(LIM)
    primes = [p for p in range(2, LIM + 1) if spf[p] == p]

    # ---- B1. Bonferroni (Brun's pure sieve), exact -------------------------------------------
    worst = 0
    okB = True
    for n in range(0, 61):
        partial = 0
        for R in range(0, 61):
            partial += (-1) ** R * math.comb(n, R)
            lhs = abs((1 if n == 0 else 0) - partial)
            rhs = math.comb(n, R + 1)
            if lhs > rhs:
                okB = False
            if n >= 1 and lhs != math.comb(n - 1, R):
                okB = False
            worst = max(worst, lhs - rhs)
    check("B1", "|1[n=0] - sum_{k<=R} (-1)^k C(n,k)| <= C(n,R+1) for 0<=n,R<=60 (exact)", okB)
    out["B1_bonferroni"] = {"range": "0<=n<=60, 0<=R<=60", "ok": okB,
                            "identity": "sum_{k<=R}(-1)^k C(n,k) = (-1)^R C(n-1,R) for n>=1"}

    # ---- B2. e_j(1/p : p <= Z) <= G^j / j!  (exact Fractions) and comparison with Rankin ------
    b2 = []
    for Z in (30, 100, 300):
        ps = [p for p in primes if p <= Z]
        JMAX = 8
        e = [Fr(1)] + [Fr(0)] * JMAX
        for p in ps:
            x = Fr(1, p)
            for jj in range(JMAX, 0, -1):
                e[jj] += e[jj - 1] * x
        G = sum(Fr(1, p) for p in ps)
        rank_prod = Fr(1)
        for p in ps:
            rank_prod *= 1 + Fr(2, p)
        fact = 1
        for jj in range(1, JMAX + 1):
            fact *= jj
            ok = e[jj] <= G ** jj / fact
            ok2 = e[jj] <= rank_prod / 2 ** jj
            check("B2", f"e_{jj}(1/p, p<={Z}) <= G^{jj}/{jj}!", ok)
            check("B2", f"e_{jj}(1/p, p<={Z}) <= 2^-{jj} prod(1+2/p)  (Rankin, pinned Lean)", ok2)
        b2.append({"Z": Z, "G": round(float(G), 6),
                   "e_8": f"{float(e[8]):.6e}", "G^8/8!": f"{float(G ** 8 / math.factorial(8)):.6e}",
                   "rankin_2^-8_prod(1+2/p)": f"{float(rank_prod / 256):.6e}"})
    out["B2_esym"] = b2

    # ---- B3. Type I: saving exponent of R_fix = ceil(C1 log L) --------------------------------
    eta = 0.001
    g = 1.0 - eta
    tab = []
    for C1 in (6, 7, 8, 9, 10, 11, 12, 14, 16, 20):
        s = C1 * math.log(C1 / (math.e * g))
        tab.append({"C1": C1, "saving_exponent_C1*ln(C1/(e*(1-eta)))": round(s, 4),
                    "covers_A_up_to": round(s - (6 + g), 4)})
    need_101 = 1.001 + 6 + g       # A = A_w
    need_201 = 2.001 + 6 + g       # A = A_w + 1 (if the lemma is invoked at A + 1)
    s10 = 10 * math.log(10 / (math.e * g))
    check("B3", "C1 = 10: saving 13.036 > A + 6.999 for A = 1.001", s10 > need_101 + 0.01, round(s10, 4))
    check("B3", "C1 = 10: saving 13.036 > A + 6.999 for A = 2.001", s10 > need_201 + 0.01, round(s10, 4))
    control("B3", "'R = ceil(10 log L) suffices for every A' (false for A >= 6.04)",
            not (s10 > 6.04 + 6 + g), {"s10": round(s10, 4), "needed_at_A=6.04": round(6.04 + 6 + g, 4)})
    # finite-L verification of sigma_{R+1} <= G^{R+1}/(R+1)! <= L^{-(A+6.999)} / (64 C_V)
    fin = []
    for u in (2.0e4, 5.0e4, 2.0e5):       # u = log L
        R1 = math.ceil(10 * u) + 1         # R + 1
        Gs = g * u + MERTENS_M + 1.0 / (g * u) ** 2 + 1e-9   # sum_{p<=Z} 1/p + sum_{p|N,p>Z} 1/p
        log_sigma = R1 * math.log(Gs) - math.lgamma(R1 + 1)
        need = -(2.001 + 6 + g) * u - math.log(64 * 2.0)
        fin.append({"log_L": u, "R+1": R1, "log_sigma_bound": round(log_sigma, 2), "needed_at_most": round(need, 2),
                    "ok": log_sigma <= need})
        check("B3", f"finite check at log L = {u:g}", log_sigma <= need)
    out["B3_typeI_exponent"] = {"table": tab, "needed": {"A=1.001": round(need_101, 4), "A=2.001": round(need_201, 4)},
                                "finite_L": fin}
    # Xu's verbatim conditions at Z = exp(L^0.999): g1 and g3 fail for every large L
    ctl = []
    for u in (20.0, 200.0, 2.0e4):
        # everything in the log domain:  log Z = L^(1-eta) = exp(g u),  R = ceil(sqrt L) ~ exp(u/2)
        ll_logZ = g * u                                            # log log Z
        ll_R1 = 0.5 * u + math.log1p(math.exp(-0.5 * u))           # log (R + 1)
        g1_fails = math.log(3.0) + ll_logZ > ll_R1 + math.log(math.log(2.0))   # Z^3 <= 2^(R+1) fails
        g3_fails = ll_R1 + ll_logZ > 0.8 * u                       # (Z+..)^(R+1) <= exp(L^0.8) fails
        bv_dead = 0.5 * u + ll_logZ > u                            # Z^R > N
        ctl.append({"log_L": u, "g1_fails": g1_fails, "g3_fails": g3_fails, "Z^R>N": bv_dead})
        control("B3", f"verbatim TypeI/Final g1, g3 at Z=exp(L^0.999), log L={u:g}", g1_fails and g3_fails and bv_dead)
    out["B3_verbatim_failure"] = ctl

    # ---- B4. thresholds (log10 L) ---------------------------------------------------------------
    def bisect_u(f, lo=1.0, hi=6.0e5):
        # smallest u with f(u) >= 0, assuming f is eventually increasing through 0 on [lo, hi]
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if f(mid) >= 0:
                hi = mid
            else:
                lo = mid
        return hi

    ln10 = math.log(10.0)
    # T1: Type I BV range   4 (R+1) log(Z + 2L + 2) + c2 log L <= L/20,  R = ceil(10 log L)
    #     log-domain:  u - log 20  >=  log( 4 (10u + 2) ) + (1-eta) u + log(1 + small)
    t1 = bisect_u(lambda u: (u - math.log(20.0)) - (math.log(4 * (10 * u + 2)) + g * u + 1e-9))
    # T2: E1 Rankin-Mertens  L^eta / 280 >= e log(2 L^{1-eta}) + log C_R,  C_R = exp(e*(M+1) + 2.58)
    logCR = math.e * (MERTENS_M + 1.0) + 2.58
    t2 = bisect_u(lambda u: math.exp(eta * u) / 280.0 - (math.e * (g * u + math.log(2.0)) + logCR))
    hp = scen["P5_I1_I2_I3__Z_dec"]
    hq = scen["P0_S24_3_arcQ3_verbatim__Z"]
    # T3: Major/Final  exp(-2 c L^eta) L^{7 A0 + 3 + AQ} <= 1 with c = 1/280
    t3_new = bisect_u(lambda u: math.exp(eta * u) / 140.0 - float(7 * hp["A0"] + 3 + hp["AQ"]) * u)
    t3_old = bisect_u(lambda u: math.exp(eta * u) / 140.0 - float(7 * hq["A0"] + 3 + hq["AQ"]) * u)
    # T4: memory cutoff  (cut+1) log 2 >= (2R+1) (K (1+eps) C_{K-1} + C_s + 1) log L + 2 R A_op log L
    def t4f(p):
        Kc = float(p["K"] * (1 + p["eps"]) * p["C"][-1] + p["Cs"] + 1 + p["Aop"])
        return lambda u: (float(p["m"]) * u + math.log(math.log(2.0))) - (float(p["r"]) * u + math.log(Kc * u * 1.01))
    t4_new = bisect_u(t4f(hp))
    t4_old = bisect_u(t4f(hq))
    # T5: absorbing the L-independent constant 36 * 48^K * C^2 into L^d,  C ~ V_lo^{-3K/2} (12*4*sqrt 3)^K
    def t5(p):
        K = p["K"]
        vlo = 0.5 * math.log(1.0 + float(p["eps"]))
        log10C = 1.5 * K * math.log10(1.0 / vlo) + K * math.log10(12.0 * 4.0 * math.sqrt(3.0))
        log10const = math.log10(36.0) + K * math.log10(48.0) + 2 * log10C
        return log10const, log10const * ln10 / float(p["d"])
    c5n, u5n = t5(hp)
    c5o, u5o = t5(hq)
    out["B4_thresholds_log10_L"] = {
        "T1_typeI_BV_range_R=ceil(10 log L)": round(t1 / ln10, 2),
        "T2_E1_rankin_mertens": round(t2 / ln10, 2),
        "T3_major_final_new_program": round(t3_new / ln10, 2),
        "T3_major_final_S24_3_program": round(t3_old / ln10, 2),
        "T4_memory_cutoff_new_program": round(t4_new / ln10, 2),
        "T4_memory_cutoff_S24_3_program": round(t4_old / ln10, 2),
        "T5_constant_absorption_new_program": {"log10_const": round(c5n, 2), "log10_L": round(u5n / ln10, 1)},
        "T5_constant_absorption_S24_3_program": {"log10_const": round(c5o, 2), "log10_L": round(u5o / ln10, 1)},
        "note": "all thresholds are of the form L^(small slack) >= (constant) * log L; "
                "T5 (slack d = 1e-4 absorbing a K-dependent constant) dominates",
    }
    check("B4", "thresholds finite", all(math.isfinite(x) for x in (t1, t2, t3_new, t3_old, t4_new, t4_old, u5n, u5o)))

    # ---- B5. Mertens, sieve product, Rankin-Mertens Euler product -----------------------------
    s1 = 0.0
    logprod = 0.0
    okM = True
    okV = True
    worstM = -1e9
    maxV = 0.0
    marks = {10 ** k for k in range(1, 7)}
    b5 = []
    idx = 0
    for x in range(2, LIM + 1):
        if spf[x] == x:
            s1 += 1.0 / x
            logprod += -math.log1p(-1.0 / x)
        lx = math.log(x)
        if x >= 3:
            bound = math.log(lx) + MERTENS_M + 1.0 / (lx * lx)
            if s1 > bound + 1e-12:
                okM = False
            worstM = max(worstM, s1 - bound)
        if x >= 17:
            ratio = math.exp(logprod) / (2.0 * lx)
            maxV = max(maxV, ratio)
            if ratio > 1.0:
                okV = False
        if x in marks:
            b5.append({"x": x, "sum_1/p": round(s1, 6), "loglog+M+1/log^2": round(math.log(lx) + MERTENS_M + 1 / lx ** 2, 6),
                       "1/V(x)": round(math.exp(logprod), 4), "e^gamma*log x": round(math.exp(EULER_GAMMA) * lx, 4),
                       "2*log x": round(2 * lx, 4)})
    check("B5", "sum_{p<=x} 1/p <= log log x + M + 1/log^2 x for 3 <= x <= 10^6", okM, round(worstM, 8))
    check("B5", "prod_{p<=Z}(1-1/p)^{-1} <= 2 log Z for 17 <= Z <= 10^6", okV, round(maxV, 6))
    rk = []
    for Zr in (100, 1000, 10_000, 100_000, 1_000_000):
        eta_r = 1.0 / math.log(Zr + 1.0)
        lp = 0.0
        s2 = 0.0
        for p in primes:
            if p > Zr:
                break
            xx = p ** (eta_r - 1.0)
            lp += -math.log1p(-xx)
            s2 += xx * xx
        lz = math.log(Zr)
        new_bound = math.e * (math.log(lz) + MERTENS_M + 1.0 / lz ** 2) + 2.58
        old_bound = 4 * math.e * (1.0 + math.log(Zr + 1.0))
        rk.append({"Z": Zr, "eta": round(eta_r, 6), "log_exact_product": round(lp, 4),
                   "log_new_bound_e(loglogZ+M+1/log^2Z)+2.58": round(new_bound, 4),
                   "log_verbatim_bound_4e(1+logN0)": round(old_bound, 4),
                   "sum_x_p^2": round(s2, 4), "exact/(logZ)^e": round(math.exp(lp) / lz ** math.e, 6)})
        check("B5", f"Rankin-Mertens: prod_(p<=Z)(1-p^(eta-1))^-1 <= C_R (log Z)^e at Z={Zr}", lp <= new_bound)
        check("B5", f"sum_p p^(2 eta - 2) <= 1.5066 at Z={Zr}", s2 <= 1.5066)
    out["B5_mertens_rankin"] = {"mertens": b5, "rankin": rk, "max_1/V_over_2logZ": round(maxV, 6)}
    # negative control: the verbatim bound exp(4e(1+log N0)) cannot be beaten by the Rankin saving at Z=exp(L^0.999)
    for u in (50.0, 2.0e4, 2.0e6):
        # log domain: log of the verbatim exponent 4e(1 + log N0) ~ log(4e) + (1-eta) u, against
        # log of the Rankin saving L^eta/140 = eta u - log 140.  The verbatim bound always loses.
        control("B5", f"verbatim Rankin.lean:38 bound suffices at Z=exp(L^0.999), log L={u:g}",
                math.log(4 * math.e) + g * u > eta * u - math.log(140.0))

    # ---- B6. low_term / high_term (exact) --------------------------------------------------------
    b6 = {}
    for key in ("P0_S24_3_arcQ3_verbatim__Z", "P5_I1_I2_I3__Z", "P5_I1_I2_I3__Z_dec", "P5_I1_I2_I3__Fq_sharp"):
        p = scen[key]
        nu, Cs, Aop, E0, d, M0, a1 = p["nu"], p["Cs"], p["Aop"], p["E0"], p["d"], p["M0"], p["alpha1"]
        C0 = Fr(p["C0i"])
        rows = []
        for R in (10 ** 5, 10 ** 6, 10 ** 8):
            s0 = ceil_fr(Fr(R) / M0)
            # low rank, s < s0: exponent nu s + (d/2) R + (Cs + Aop) s - 2 Aop R  <=  -2 R E0 - 5
            worst_low = None
            for s in (0, max(s0 - 1, 0)):
                ex = nu * s + (d / 2) * R + (Cs + Aop) * s - 2 * Aop * R
                sl = (-2 * R * E0 - 5) - ex
                worst_low = sl if worst_low is None else min(worst_low, sl)
            # high rank, s >= s0: exponent nu s + Cs (2R+1) - a1 C0 s  <=  -2 R E0 - 5
            worst_high = None
            for s in (s0, s0 + 1, 2 * R, 10 * R):
                ex = nu * s + Cs * (2 * R + 1) - a1 * C0 * s
                sl = (-2 * R * E0 - 5) - ex
                worst_high = sl if worst_high is None else min(worst_high, sl)
            rows.append({"R": R, "s0": s0, "min_slack_low": f"{float(worst_low):.4f}", "min_slack_high": f"{float(worst_high):.4f}"})
            check("B6", f"{key}: low_term at R={R}", worst_low >= 0)
            check("B6", f"{key}: high_term at R={R}", worst_high >= 0)
        # controls: halving M0 breaks the low-rank bound; lowering C0 by 10% breaks the high-rank bound
        R = 10 ** 6
        s0b = ceil_fr(Fr(R) / (M0 / 2))
        s = s0b - 1
        ex = nu * s + (d / 2) * R + (Cs + Aop) * s - 2 * Aop * R
        control("B6", f"{key}: M_0/2 still satisfies low_term (refuted)", ex > -2 * R * E0 - 5)
        s0 = ceil_fr(Fr(R) / M0)
        C0b = C0 * Fr(9, 10)
        ex = nu * s0 + Cs * (2 * R + 1) - a1 * C0b * s0
        control("B6", f"{key}: 0.9*C_0 still satisfies high_term (refuted)", ex > -2 * R * E0 - 5)
        b6[key] = rows
    # S23-2's M_0 (budget Delta_op R) is merely slack: twice the needed value
    p = scen["P0_S24_3_arcQ3_verbatim__Z"]
    M0_s23 = (p["nu"] + p["Cs"] + p["Aop"]) / (p["delta_op"] - p["d"])
    b6["S23_2_M0_over_exact_M0"] = round(float(M0_s23 / p["M0"]), 6)
    check("B6", "S23-2 M_0 is about twice the exact M_0", 1.99 < float(M0_s23 / p["M0"]) < 2.01)
    out["B6_low_high_term"] = b6

    # ---- B7. Ramanujan sums and the major-arc integral over Z ---------------------------------
    def ram_formula(k, x):
        gcd = math.gcd(k, abs(x)) if x != 0 else k
        tot = 0
        for dd in range(1, gcd + 1):
            if gcd % dd == 0:
                tot += mobius_int(k // dd) * dd
        return tot

    okR = True
    maxdiff = 0.0
    for k in range(1, 41):
        for x in range(-60, 61):
            direct = sum(cmath.exp(2j * math.pi * h * x / k) for h in range(k) if math.gcd(h, k) == 1)
            f = ram_formula(k, x)
            maxdiff = max(maxdiff, abs(direct - f))
            gcd = math.gcd(k, abs(x)) if x != 0 else k
            if abs(f) > gcd:
                okR = False
    check("B7", "c_k(x) = sum_{d|(k,x)} mu(k/d) d (direct vs formula), k<=40, |x|<=60", maxdiff < 1e-8, f"{maxdiff:.2e}")
    check("B7", "|c_k(x)| <= gcd(k,x)", okR)
    arc_rows = []
    for Q, Ymult in ((2, 1), (3, 1), (5, 1), (8, 1), (12, 1), (5, 7), (8, 3)):
        Y = 4 * Q ** 3 * Ymult + 1
        w = 2.0 * Q / Y
        X0 = 11 * Y
        ck = {}
        l1 = 0.0
        ok_pt = True
        sup_nonzero = 0.0
        for x in range(1, X0 + 1):
            ssum = 0
            tq = 0
            for k in range(1, Q + 1):
                ssum += ram_formula(k, x)
                if x % k == 0:
                    tq += 1
            val = abs(ssum * math.sin(2 * math.pi * w * x) / (math.pi * x))
            bound_pt = Q * tq * min(2 * w, 1.0 / (math.pi * x))
            if val > bound_pt + 1e-12:
                ok_pt = False
            l1 += 2 * val
            sup_nonzero = max(sup_nonzero, val)
        I0 = 2 * w * sum(phi_int(k, spf) for k in range(1, Q + 1))
        lam1 = (2 / math.pi) * Q * (1 + math.log(Q)) * (2 + math.log(139.0 * Q))
        verb = (2 * X0 + 1) * 12.0 * Q ** 3 / Y
        arc_rows.append({"Q": Q, "Y": Y, "I(0)": round(I0, 6), "4Q^3/Y": round(4.0 * Q ** 3 / Y, 6),
                         "l1_norm_x!=0": round(l1, 4), "Lambda_1(Q)": round(lam1, 4),
                         "verbatim_count_x_sup": round(verb, 2), "ratio_l1/verbatim": round(l1 / verb, 6),
                         "sup_x!=0 * Y / Q^2": round(sup_nonzero * Y / Q ** 2, 4)})
        check("B7", f"pointwise |I(x)| <= Q tau_Q(x) min(2w, 1/(pi|x|)) at Q={Q}, Y={Y}", ok_pt)
        check("B7", f"l^1: sum_(0<|x|<=11Y) |I(x)| <= Lambda_1(Q) at Q={Q}, Y={Y}", l1 <= lam1)
        check("B7", f"I(0) <= 4 Q^3 / Y at Q={Q}, Y={Y}", I0 <= 4.0 * Q ** 3 / Y + 1e-12)
    # direct numerical integration cross-check of the closed form for I(x)
    Q, Y = 5, 4 * 125 + 1
    w = 2.0 * Q / Y
    okI = True
    for x in (0, 1, 2, 3, 7, 12, 60, 250, 499):
        tot = 0j
        for k in range(1, Q + 1):
            for h in range(k):
                if math.gcd(h, k) == 1:
                    c = h / k
                    nst = 400
                    for t in range(nst):
                        th = c - w + (t + 0.5) * (2 * w / nst)
                        tot += cmath.exp(2j * math.pi * th * x) * (2 * w / nst)
        if x == 0:
            closed = 2 * w * sum(phi_int(k, spf) for k in range(1, Q + 1))
        else:
            closed = sum(ram_formula(k, x) for k in range(1, Q + 1)) * math.sin(2 * math.pi * w * x) / (math.pi * x)
        if abs(tot - closed) > 1e-5:
            okI = False
    check("B7", "closed form I(x) = (sum_k c_k(x)) sin(2 pi w x)/(pi x) vs direct integration (Q=5)", okI)
    # control: an unsplit pointwise bound of size Q^2/Y fails at x = 0 (I(0) ~ (6/pi^2) 2 Q^3 / Y)
    r0 = [(row["Q"], round(row["I(0)"] * row["Y"] / row["Q"] ** 2, 4)) for row in arc_rows[:5]]
    control("B7", "'|I(x)| <= 2 Q^2 / Y for all x incl. x = 0' (refuted: I(0) Y / Q^2 grows like 1.2 Q)",
            r0[-1][1] > 2.0 and r0[-1][1] > r0[0][1], r0)
    out["B7_arc_integral"] = arc_rows

    # ---- B8. I1: l^2-sparsity of the cofactor weights ------------------------------------------
    b8 = {}
    # (a) G(Z) = sum_{q<=Z} mu^2(q)/phi(q) >= log Z
    gval = 0.0
    okG = True
    gm = []
    for q in range(1, 20001):
        x = q
        sqf = True
        last = 0
        while x > 1:
            pp = spf[x]
            if pp == last:
                sqf = False
                break
            last = pp
            x //= pp
        if sqf:
            gval += 1.0 / phi_int(q, spf)
        if q >= 2 and gval < math.log(q):
            okG = False
        if q in (10, 100, 1000, 10000, 20000):
            gm.append({"Z": q, "G(Z)": round(gval, 6), "log Z": round(math.log(q), 6)})
    check("B8", "G(Z) = sum_{q<=Z} mu^2(q)/phi(q) >= log Z for 2 <= Z <= 20000", okG)
    b8["G_Z"] = gm
    # (b) rough numbers in intervals: #{n in (M0, M0+T]: P^-(n) > Z} <= 2T/log Z for Z <= sqrt T
    rr = []
    okRough = True
    for T in (10_000, 100_000, 400_000):
        for M0 in (0, T, LIM - T):
            for Zr in (7, 17, 31, 100, int(math.isqrt(T))):
                cnt = sum(1 for n in range(M0 + 1, M0 + T + 1) if n > 1 and spf[n] > Zr) + (1 if M0 == 0 else 0)
                bound = 2.0 * T / math.log(Zr)
                if cnt > bound:
                    okRough = False
                if M0 == T:
                    rr.append({"T": T, "M0": M0, "Z": Zr, "rough": cnt, "2T/logZ": round(bound, 1), "ratio": round(cnt / bound, 4)})
    check("B8", "#{n in (M0,M0+T]: P^-(n)>Z} <= 2T/log Z (large sieve), Z <= sqrt T", okRough)
    b8["rough_in_intervals"] = rr
    # (c) pi(T) <= 1.25506 T / log T
    okPi = True
    cntp = 0
    for x in range(2, LIM + 1):
        if spf[x] == x:
            cntp += 1
        if x >= 17 and cntp > 1.25506 * x / math.log(x):
            okPi = False
    check("B8", "pi(T) <= 1.25506 T / log T for 17 <= T <= 10^6", okPi)
    # (d) l^2 mass of c_P and c* on q <= T, against the bound kappa T / L
    sp = []
    for N, Zr in ((10 ** 12, 31), (10 ** 12, 100), (10 ** 10, 17)):
        Lg = math.log(N)
        T = LIM
        sqrtN = math.isqrt(N)
        if sqrtN >= T:
            sqrtN = T // 10          # toy: keep the support nonempty; only the l^2 bookkeeping is tested
        V = 1.0
        for p in primes:
            if p > Zr:
                break
            V *= 1.0 - 1.0 / p
        cP2 = sum(1 for q in range(sqrtN + 1, T + 1) if spf[q] == q)
        cS2 = 0.0
        cS1 = 0.0
        for q in range(sqrtN + 1, T + 1):
            if spf[q] > Zr:
                v = 1.0 / (V * math.log(q))
                cS2 += v * v
                cS1 += v
        logq_min = math.log(sqrtN + 1)
        bound_star = (2.0 * T / math.log(Zr)) * (2.0 * math.log(Zr) / logq_min) ** 2
        sp.append({"N": N, "Z": Zr, "T": T, "sum_cP^2 / T": round(cP2 / T, 6), "sum_cstar^2 / T": round(cS2 / T, 6),
                   "sum_cstar / T": round(cS1 / T, 6), "bound (2T/logZ)(2logZ/log q_min)^2 / T": round(bound_star / T, 6),
                   "trivial bound / T": 1.0})
        check("B8", f"sum c*(q)^2 <= (2T/log Z)(2 log Z / log q_min)^2  (N={N}, Z={Zr})", cS2 <= bound_star)
        check("B8", f"sum c_P(q)^2 = pi(T)-pi(sqrt N) <= 1.25506 T/log T (N={N})", cP2 <= 1.25506 * T / math.log(T))
    b8["l2_sparsity"] = sp
    # (e) the Cauchy-Schwarz step itself on random data: |sum c S|^2 <= (sum |c|^2)(sum |S|^2)
    rng = random.Random(20261221)
    okCS = True
    for _ in range(200):
        n = rng.randint(5, 60)
        c = [1.0 if rng.random() < 0.15 else 0.0 for _ in range(n)]
        S = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)]
        lhs = abs(sum(ci * si for ci, si in zip(c, S))) ** 2
        rhs = sum(ci * ci for ci in c) * sum(abs(si) ** 2 for si in S)
        if lhs > rhs + 1e-9:
            okCS = False
    check("B8", "Cauchy-Schwarz with l^2 norm of c (random data)", okCS)
    out["B8_I1_sparsity"] = b8

    # ---- B9. I2: weighted sum over dyadic d_0 ---------------------------------------------------
    b9 = {}
    okW = True
    maxcount = 0
    rng = random.Random(7)
    for _ in range(4000):
        Y = Fr(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 3))
        dd = Fr(rng.randint(1, 10 ** 12))
        cnt = 0
        for l0 in range(0, 80):
            lo = Fr(2 ** l0) * Y / 2
            hi = 16 * Fr(2 ** l0) * Y
            if lo <= dd < hi:
                cnt += 1
        maxcount = max(maxcount, cnt)
        if cnt > 5:
            okW = False
    check("B9", "each d lies in at most 5 windows [2^l0 Y/2, 16 * 2^l0 Y)  (exact, random d, Y)", okW, maxcount)
    # toy lists: bands of primes, exact nu(l0) = wA * sum_{pl: d(pl) in window} 1/d(pl)
    bands = [[p for p in primes if 11 <= p <= 47], [p for p in primes if 53 <= p <= 199]]
    Jp1 = 2
    Vb = [sum(Fr(1, p) for p in b) for b in bands]
    wA = Fr(1)
    for v in Vb:
        wA /= v ** Jp1
    prods = []
    for a1 in bands[0]:
        for a2 in bands[0]:
            for b1 in bands[1]:
                for b2 in bands[1]:
                    prods.append(a1 * a2 * b1 * b2)
    tot = wA * sum(Fr(1, dv) for dv in prods)
    check("B9", "wA * sum_pl 1/d(pl) = 1 (exact)", tot == 1)
    Yt = Fr(1000)
    nus = []
    for l0 in range(0, 40):
        lo = Fr(2 ** l0) * Yt / 2
        hi = 16 * Fr(2 ** l0) * Yt
        nu = wA * sum(Fr(1, dv) for dv in prods if lo <= dv < hi)
        nus.append(nu)
    active = [x for x in nus if x > 0]
    check("B9", "sum_l0 nu(l0) <= 5 (exact, toy lists)", sum(nus) <= 5, fstr(sum(nus), 6))
    theta = 1.0 / 200.0
    lhs = sum(float(x) ** (1 - theta) for x in active)
    rhs = len(active) ** theta * float(sum(active)) ** (1 - theta)
    check("B9", "Hoelder: sum nu^(1-theta) <= n^theta (sum nu)^(1-theta)", lhs <= rhs + 1e-12)
    b9["toy"] = {"number_of_lists": len(prods), "active_scales": len(active), "sum_nu": fstr(sum(nus), 6),
                 "legacy_bound_(#scales x 1)": len(active), "new_bound": 5,
                 "sum_nu^(1-theta)": round(lhs, 6), "hoelder_rhs": round(rhs, 6)}
    out["B9_I2_weighted_d0"] = b9

    # ---- B10. exceptional characters over Z: log|X| / L at finite L (block method) -------------
    #   |X| <= R Q l! (2^l + 1) theta^(-2l),  l = ceil(log(QN)/log y0),  y0 = L^C0,
    #   rho - 1 = L^-(E_T+E_B)/2,  R = ceil(eps C0 log L / log rho),  theta = L^-E_B/(R+1).
    #   blueprint: E_B = E_T = E (per unit of l: 6E+1+o(1));  I4: E_B = E/2 (4E+1+o(1)).
    b10 = []
    hp = scen["P5_I1_I2_I3__Z_dec"]
    E = float(hp["Emaj"])
    A0f = float(hp["A0"])
    epsf = float(hp["eps"])
    for label, EB, c1 in (("blueprint_EB=E", E, 6), ("I4_EB=E/2", E / 2.0, 4)):
        C0b = 1.001 * (c1 * E + 3) / 0.098          # the boundary value of the constraint
        for u in (50.0, 200.0, 2.0e4, 2.0e6):       # u = log L
            log_rho_m1 = -(E + EB) * u - math.log(2.0)
            logR = math.log(epsf * C0b * u) - log_rho_m1 + math.log(1.01)   # R <= 1.01 eps C0 log L/(rho-1)
            log_inv_theta = EB * u + logR + math.log(1.01)
            # l = (L + A0 log L)/(C0 log L) + 1; work with l/L (L = e^u is far beyond float range)
            l_over_L = 1.0 / (C0b * u) + (A0f * u / (C0b * u) + 1.0) * math.exp(-u)
            log_l = u - math.log(C0b * u) + 1e-9
            per_l = 2 * log_inv_theta + log_l + math.log(4.0)       # l!(2^l+1) <= (4l)^l
            ratio = l_over_L * per_l + (logR + A0f * u) * math.exp(-u)
            b10.append({"variant": label, "C_0": round(C0b, 3), "log_L": u, "log|X|/L": round(ratio, 6),
                        "budget": 0.098})
            check("B10", f"{label}: log|X| <= 0.098 L at C_0 = 1.001({c1}E+3)/0.098, log L = {u:g}", ratio <= 0.098)
    out["B10_exceptional_set_Z"] = b10
    return out


# ===========================================================================
# PART C.  F_q[T]: exact arithmetic (q prime) and tests of every function-field lemma
# ===========================================================================
# Polynomials over F_q are tuples of ints, little-endian, without trailing zeros; () is 0.

def ptrim(a, q):
    a = [c % q for c in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def pdeg(a):
    return len(a) - 1


def padd(a, b, q):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)], q)


def psub(a, b, q):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], q)


def pmul(a, b, q):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                res[i + k] += x * y
    return ptrim(res, q)


def pdivmod(a, b, q):
    db = pdeg(b)
    inv = pow(b[-1], -1, q)
    rem = list(a)
    quo = [0] * max(0, len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = (rem[i] * inv) % q
        if c:
            quo[i - db] = c
            for k in range(db + 1):
                rem[i - db + k] = (rem[i - db + k] - c * b[k]) % q
    return ptrim(quo, q), ptrim(rem[:db] if db > 0 else [], q)


def pmod(a, b, q):
    return pdivmod(a, b, q)[1]


def pmonic(a, q):
    if not a:
        return a
    inv = pow(a[-1], -1, q)
    return tuple((c * inv) % q for c in a)


def pgcd(a, b, q):
    """Monic gcd.  Coprimality is always tested by degree (never by '== 1' on a raw gcd)."""
    while b:
        a, b = b, pmod(a, b, q)
    return pmonic(a, q)


def coprime(a, b, q):
    return pdeg(pgcd(a, b, q)) == 0


def monics(d, q):
    for low in product(range(q), repeat=d):
        yield tuple(low) + (1,)


def polys_lt(d, q):
    for low in product(range(q), repeat=d):
        yield ptrim(low, q)


def necklace(q, d):
    tot = sum(mobius_int(e) * q ** (d // e) for e in range(1, d + 1) if d % e == 0)
    assert tot % d == 0
    return tot // d


class FqTables:
    """Factorisation tables for all monic polynomials of degree <= dmax (brute force)."""

    def __init__(self, q, dmax):
        self.q, self.dmax = q, dmax
        self.irr = {d: [] for d in range(1, dmax + 1)}
        self.fact = {(1,): {}}
        for d in range(1, dmax + 1):
            for f in monics(d, q):
                found = None
                for dd in range(1, d // 2 + 1):
                    for p in self.irr[dd]:
                        quo, rem = pdivmod(f, p, q)
                        if not rem:
                            found = (p, quo)
                            break
                    if found:
                        break
                if found is None:
                    self.irr[d].append(f)
                    self.fact[f] = {f: 1}
                else:
                    p, quo = found
                    fa = dict(self.fact[quo])
                    fa[p] = fa.get(p, 0) + 1
                    self.fact[f] = fa
            assert len(self.irr[d]) == necklace(q, d)

    def mu(self, f):
        fa = self.fact[f]
        if any(e > 1 for e in fa.values()):
            return 0
        return -1 if len(fa) % 2 else 1

    def phi(self, f):
        res = 1
        for p, e in self.fact[f].items():
            n = self.q ** pdeg(p)
            res *= (n - 1) * n ** (e - 1)
        return res

    def tau(self, f):
        res = 1
        for e in self.fact[f].values():
            res *= e + 1
        return res

    def divisors(self, f):
        divs = [(1,)]
        for p, e in self.fact[f].items():
            cur = []
            pk = (1,)
            for _ in range(e + 1):
                cur.extend(pmul(dv, pk, self.q) for dv in divs)
                pk = pmul(pk, p, self.q)
            divs = cur
        return divs

    def Lam(self, f):
        fa = self.fact[f]
        if len(fa) == 1:
            (p, _), = fa.items()
            return pdeg(p)
        return 0

    def minprimedeg(self, f):
        return min((pdeg(p) for p in self.fact[f]), default=10 ** 9)


def psi_add(c, q):
    return cmath.exp(2j * math.pi * (c % q) / q)


def frac_digits(num, den, q, P):
    """(c_1..c_P) with {num/den} = sum_i c_i T^{-i}."""
    rem = pmod(num, den, q)
    out = []
    for _ in range(P):
        rem = pmul(rem, (0, 1), q)
        quo, rem = pdivmod(rem, den, q)
        out.append(quo[0] if quo else 0)
    return tuple(out)


def res_theta_x(theta, x, q):
    """Residue (coefficient of T^{-1}) of theta * x, theta = sum theta_i T^{-i} given by digits."""
    s = 0
    for i, c in enumerate(x):       # x_i T^i pairs with theta_{i+1}
        if i < len(theta):
            s += c * theta[i]
    return s % q


def frac_theta_times_u(theta, u, q, ndig):
    """First ndig digits of the fractional part of theta*u (theta given by digits, u a polynomial)."""
    out = []
    for i in range(1, ndig + 1):
        s = 0
        for jj, c in enumerate(u):
            idx = i + jj          # coefficient of T^{-i} in theta*u is sum_j u_j theta_{i+j}
            if idx - 1 < len(theta):
                s += c * theta[idx - 1]
        out.append(s % q)
    return tuple(out)


def durand_kerner(coeffs):
    """Roots of sum_k coeffs[k] u^k (coeffs[-1] != 0)."""
    n = len(coeffs) - 1
    if n <= 0:
        return []
    a = [c / coeffs[-1] for c in coeffs]
    roots = [complex(0.4, 0.9) ** k for k in range(n)]
    for _ in range(4000):
        delta = 0.0
        for i in range(n):
            val = 0j
            for c in reversed(a):
                val = val * roots[i] + c
            den = 1 + 0j
            for k in range(n):
                if k != i:
                    den *= roots[i] - roots[k]
            if den == 0:
                den = 1e-30
            step = val / den
            roots[i] -= step
            delta = max(delta, abs(step))
        if delta < 1e-15:
            break
    return roots


def part_C():
    out = {}

    # ---- C1. prime polynomial theorem, Mertens, band weights (exact) ---------------------------
    c1 = {}
    for q in (2, 3, 4, 5, 7, 8, 9):
        ok1 = ok2 = ok3 = True
        H = Fr(0)
        Ssum = Fr(0)
        for d in range(1, 61):
            I = necklace(q, d)
            if sum(e * necklace(q, e) for e in range(1, d + 1) if d % e == 0) != q ** d:
                ok1 = False
            if not (Fr(q ** d) / d - Fr(2 * math.isqrt(q ** d) + 2, d) <= I <= Fr(q ** d, d)):
                ok2 = False
            H += Fr(1, d)
            Ssum += Fr(I, q ** d)
            if Ssum > H:
                ok3 = False
        check("C1", f"q={q}: sum_(e|d) e I_q(e) = q^d, d<=60", ok1)
        check("C1", f"q={q}: q^d/d - 2 q^(d/2)/d - 2/d <= I_q(d) <= q^d/d, d<=60", ok2)
        check("C1", f"q={q}: sum_(deg P<=z) 1/|P| <= H_z, z<=60 (exact)", ok3)
        c1[f"q={q}"] = {"sum_{deg P<=60} 1/|P|": round(float(Ssum), 6), "H_60": round(float(H), 6)}
    bands = []
    for q in (3, 5, 7):
        for (dlo, dhi) in ((120, 121), (120, 126), (120, 144), (120, 240)):
            V = sum(Fr(necklace(q, d), q ** d) for d in range(dlo + 1, dhi + 1))
            Hd = sum(Fr(1, d) for d in range(dlo + 1, dhi + 1))
            low = Hd - sum(Fr(2 * (math.isqrt(q ** d) + 1), d * q ** d) for d in range(dlo + 1, dhi + 1))
            check("C1", f"band q={q} ({dlo},{dhi}]: H - tail <= V <= H", low <= V <= Hd)
            bands.append({"q": q, "d_lo": dlo, "d_hi": dhi, "V": round(float(V), 8),
                          "H_hi - H_lo": round(float(Hd), 8), "ln(d_hi/d_lo)": round(math.log(dhi / dlo), 8)})
    c1["bands"] = bands
    out["C1_ppt_mertens"] = c1

    # ---- C2. rough polynomials: exact counts and the zero-remainder Selberg bound ---------------
    def rough_counts(q, mmax, z):
        # r(m) = #{monic f of degree m with every prime factor of degree > z}
        # generating function prod_{d>z} (1-u^d)^{-I_q(d)}:  m r(m) = sum_{k=1}^m s(k) r(m-k),
        # s(k) = sum_{d | k, d > z} d I_q(d).
        s = [0] * (mmax + 1)
        for k in range(1, mmax + 1):
            s[k] = sum(dd * necklace(q, dd) for dd in range(1, k + 1) if k % dd == 0 and dd > z)
        rr = [0] * (mmax + 1)
        rr[0] = 1
        for mm in range(1, mmax + 1):
            tot = sum(s[k] * rr[mm - k] for k in range(1, mm + 1))
            assert tot % mm == 0
            rr[mm] = tot // mm
        return rr

    c2 = {}
    # brute-force validation of the recursion
    for q, dmax in ((2, 10), (3, 6), (5, 4)):
        tb = FqTables(q, dmax)
        okb = True
        for z in range(0, dmax):
            rr = rough_counts(q, dmax, z)
            for mm in range(1, dmax + 1):
                brute = sum(1 for f in monics(mm, q) if tb.minprimedeg(f) > z)
                if brute != rr[mm]:
                    okb = False
        check("C2", f"q={q}: rough-count recursion = brute force (deg <= {dmax})", okb)
    worst = {}
    for q in (2, 3, 4, 5, 7, 9):
        okr = True
        wr = Fr(0)
        for z in range(1, 41):
            rr = rough_counts(q, 80, z)
            for mm in range(1, 81):
                zz = min(z, mm // 2)
                bound = Fr(q ** mm, zz + 1)
                if rr[mm] > bound:
                    okr = False
                wr = max(wr, Fr(rr[mm]) / bound)
        check("C2", f"q={q}: #rough(m,z) <= q^m/(min(z,floor(m/2))+1) for z<=40, m<=80 (exact)", okr)
        worst[f"q={q}"] = round(float(wr), 6)
    c2["max_ratio_rough/(q^m/(z'+1))"] = worst
    sample = []
    for q, mm, z in ((3, 60, 10), (3, 60, 30), (5, 80, 20), (7, 80, 40), (2, 80, 40)):
        rr = rough_counts(q, mm, z)
        sample.append({"q": q, "m": mm, "z": z, "rough*(z+1)/q^m": round(float(Fr(rr[mm] * (min(z, mm // 2) + 1), q ** mm)), 6)})
    c2["samples"] = sample
    # identity mu(m) 1[m z-rough] = sum_{a | m, a z-smooth} mu(m/a)
    tb2 = FqTables(2, 8)
    okid = True
    for z in (1, 2, 3):
        for mm in range(1, 9):
            for f in monics(mm, 2):
                lhs = tb2.mu(f) if tb2.minprimedeg(f) > z else 0
                rhs = 0
                for a in tb2.divisors(f):
                    if all(pdeg(p) <= z for p in tb2.fact[a]):
                        rhs += tb2.mu(pdivmod(f, a, 2)[0])
                if lhs != rhs:
                    okid = False
    check("C2", "mu(m) 1[rough] = sum_(a|m, a smooth) mu(m/a)  (q=2, deg<=8, z<=3)", okid)
    out["C2_rough"] = c2

    # ---- C3. Bonferroni / elementary symmetric sums in F_q[T] (exact) --------------------------
    c3 = []
    for q, z in ((2, 10), (3, 8), (5, 6), (7, 5)):
        JMAX = 10
        e = [Fr(1)] + [Fr(0)] * JMAX          # coefficients of prod_{deg P <= z} (1 + x/|P|)
        G = Fr(0)
        for d in range(1, z + 1):
            I = necklace(q, d)
            G += Fr(I, q ** d)
            w = Fr(1, q ** d)
            # multiply by (1 + w x)^I truncated at degree JMAX
            binom = [Fr(math.comb(I, t)) * w ** t for t in range(0, JMAX + 1)]
            ne = [Fr(0)] * (JMAX + 1)
            for a in range(JMAX + 1):
                if e[a] == 0:
                    continue
                for t in range(0, JMAX + 1 - a):
                    ne[a + t] += e[a] * binom[t]
            e = ne
        Hz = sum(Fr(1, d) for d in range(1, z + 1))
        ok = all(e[t] <= G ** t / math.factorial(t) <= Hz ** t / math.factorial(t) for t in range(1, JMAX + 1))
        check("C3", f"q={q}, z={z}: e_j(1/|P|) <= G^j/j! <= H_z^j/j!, j<=10 (exact)", ok)
        c3.append({"q": q, "z": z, "G": round(float(G), 6), "H_z": round(float(Hz), 6),
                   "e_10": f"{float(e[10]):.4e}", "H_z^10/10!": f"{float(Hz ** 10 / math.factorial(10)):.4e}"})
    out["C3_bonferroni_fq"] = c3
    # brute force: truncated sieve identity on all monic f
    tb = FqTables(2, 9)
    okS = True
    for z in (1, 2, 3):
        for mm in range(1, 10):
            for f in monics(mm, 2):
                small = [p for p in tb.fact[f] if pdeg(p) <= z]
                n = len(small)
                for R in range(0, 4):
                    partial = sum((-1) ** k * math.comb(n, k) for k in range(0, R + 1))
                    if abs((1 if n == 0 else 0) - partial) > math.comb(n, R + 1):
                        okS = False
    check("C3", "truncated sieve identity for all monic f, q=2, deg<=9, z<=3, R<=3", okS)

    # ---- C4. Type I: pointwise Bombieri-Vinogradov from Weil (exhaustive) -----------------------
    c4 = {}
    for q, d in ((2, 8), (3, 6), (5, 4), (7, 4)):
        tb = FqTables(q, d)
        Rr = d // 2
        vm = [(f, tb.Lam(f)) for f in monics(d, q)]
        vm = [(f, l) for f, l in vm if l > 0]
        check("C4", f"q={q}, d={d}: sum_(deg f = d) Lambda(f) = q^d", sum(l for _, l in vm) == q ** d)
        maxratio = 0.0
        tot_err = Fr(0)
        okp = True
        for rdeg in range(1, Rr + 1):
            for Mo in monics(rdeg, q):
                phiM = tb.phi(Mo)
                acc = {}
                for f, l in vm:
                    rem = pmod(f, Mo, q)
                    if coprime(rem if rem else Mo, Mo, q) and rem:
                        acc[rem] = acc.get(rem, 0) + l
                main = Fr(q ** d, phiM)
                bound = Fr((rdeg - 1) * math.isqrt(q ** d) if (q ** d == math.isqrt(q ** d) ** 2) else 0)
                # exact comparison with (r-1) q^{d/2} + r: square both sides when q^d is not a square
                merr = Fr(0)
                for A in polys_lt(rdeg, q):
                    if A and coprime(A, Mo, q):
                        err = abs(Fr(acc.get(A, 0)) - main)
                        merr = max(merr, err)
                # (err - r)^2 <= (r-1)^2 q^d   <=>   err <= (r-1) q^{d/2} + r   (when err >= r)
                lhs = merr - rdeg
                okb = (lhs <= 0) or (lhs * lhs <= (rdeg - 1) ** 2 * q ** d)
                if not okb:
                    okp = False
                bnd = (rdeg - 1) * q ** (d / 2.0) + rdeg
                maxratio = max(maxratio, float(merr) / bnd)
                tot_err += merr
        bv = (q / (q - 1.0)) * Rr * q ** (Rr + d / 2.0)
        check("C4", f"q={q}, d={d}: |psi(d;M,A) - q^d/phi(M)| <= (deg M - 1) q^(d/2) + deg M for all M, A", okp)
        check("C4", f"q={q}, d={d}: sum_(deg M <= d/2) max_A |...| <= (q/(q-1)) R q^(R + d/2)", float(tot_err) <= bv)
        c4[f"q={q}_d={d}"] = {"R": Rr, "max_ratio_to_pointwise_bound": round(maxratio, 6),
                              "sum_err": round(float(tot_err), 4), "bv_bound": round(bv, 4)}
    out["C4_typeI_BV"] = c4

    # ---- C5. Carlitz-Ramanujan sums ----------------------------------------------------------------
    c5 = {}
    for q, kmax, xmax in ((2, 4, 6), (3, 3, 4), (5, 2, 3), (7, 2, 2)):
        tb = FqTables(q, max(kmax, xmax))
        maxdiff = 0.0
        okg = True
        okclosed = True
        oksum = True
        xs = [x for dx in range(0, xmax + 1) for x in monics(dx, q)]
        for kd in range(0, kmax + 1):
            for k in monics(kd, q):
                for x in xs:
                    # direct definition
                    direct = 0j
                    for h in polys_lt(kd, q):
                        hh = h if h else ()
                        if kd == 0 or (hh and coprime(hh, k, q)) or (not hh and kd == 0):
                            num = pmul(hh, x, q) if hh else ()
                            rem = pmod(num, k, q) if num else ()
                            c = (rem[-1] * pow(k[-1], -1, q)) % q if rem and pdeg(rem) == kd - 1 else 0
                            direct += psi_add(c, q)
                    if kd == 0:
                        direct = 1 + 0j
                    gk = pgcd(k, x, q)
                    formula = sum(tb.mu(pdivmod(k, dv, q)[0]) * q ** pdeg(dv) for dv in tb.divisors(gk))
                    maxdiff = max(maxdiff, abs(direct - formula))
                    if abs(formula) > q ** pdeg(gk):
                        okg = False
        for x in xs:
            for kap in range(0, kmax + 1):
                S = 0
                for kd in range(0, kap + 1):
                    for k in monics(kd, q):
                        gk = pgcd(k, x, q)
                        S += sum(tb.mu(pdivmod(k, dv, q)[0]) * q ** pdeg(dv) for dv in tb.divisors(gk))
                taus = [0] * (kap + 1)
                for dv in tb.divisors(x):
                    if pdeg(dv) <= kap:
                        taus[pdeg(dv)] += 1
                closed = q ** kap * taus[kap] - (q - 1) * sum(q ** i * taus[i] for i in range(kap))
                if S != closed:
                    okclosed = False
                if abs(S) > q ** kap * sum(taus):
                    oksum = False
        okzero = True
        for kap in range(0, kmax + 1):
            s0 = sum(tb.phi(k) for kd in range(0, kap + 1) for k in monics(kd, q))
            if Fr(s0) != 1 + Fr(q * (q ** (2 * kap) - 1), q + 1):
                okzero = False
        check("C5", f"q={q}: c_k(x) direct = sum_(d|(k,x)) mu(k/d)|d|", maxdiff < 1e-8, f"{maxdiff:.2e}")
        check("C5", f"q={q}: |c_k(x)| <= |gcd(k,x)|", okg)
        check("C5", f"q={q}: S_kappa(x) = q^kappa tau_kappa(x) - (q-1) sum_(i<kappa) q^i tau_i(x)  (exact)", okclosed)
        check("C5", f"q={q}: |S_kappa(x)| <= q^kappa tau_(<=kappa)(x)", oksum)
        check("C5", f"q={q}: S_kappa(0) = 1 + q (q^(2 kappa) - 1)/(q+1)", okzero)
        c5[f"q={q}"] = {"deg_k<=": kmax, "deg_x<=": xmax, "max_abs_direct_minus_formula": f"{maxdiff:.2e}"}
    out["C5_carlitz_ramanujan"] = c5

    # ---- C6. the major-arc integral: brute force on the grid vs the closed form ------------------
    c6 = []
    for q, P, kap, lam in ((2, 9, 1, 2), (2, 9, 1, 3), (2, 9, 2, 4), (2, 10, 2, 5), (3, 6, 1, 2), (3, 6, 1, 3),
                           (3, 7, 2, 4), (5, 4, 1, 2), (5, 4, 1, 3)):
        tb = FqTables(q, max(kap, P - 1) if q ** (P - 1) <= 3000 else kap)
        # prefixes of reduced fractions h/k, k monic, deg k <= kap
        pref = set()
        nfrac = 0
        for kd in range(0, kap + 1):
            for k in monics(kd, q):
                for h in polys_lt(kd, q):
                    if kd == 0 or (h and coprime(h, k, q)):
                        pref.add(frac_digits(h, k, q, lam))
                        nfrac += 1
        disjoint = len(pref) == nfrac
        check("C6", f"q={q}, kappa={kap}, lambda={lam}: arcs pairwise disjoint (lambda >= 2 kappa)", disjoint)
        grid = [th for th in product(range(q), repeat=P) if th[:lam] in pref]
        meas = Fr(len(grid), q ** P)
        check("C6", f"q={q}, kappa={kap}, lambda={lam}: meas(M) = q^-lambda (1 + q(q^(2kappa)-1)/(q+1))",
              meas == Fr(1, q ** lam) * (1 + Fr(q * (q ** (2 * kap) - 1), q + 1)))
        maxdiff = 0.0
        l1 = Fr(0)
        okl1 = True
        xdeg_max = min(P - 1, 5 if q == 2 else (4 if q == 3 else 3))
        for dx in range(0, xdeg_max + 1):
            for xm in monics(dx, q):
                brute = sum(psi_add(res_theta_x(th, xm, q), q) for th in grid) / q ** P
                if dx < lam:
                    taus = [0] * (kap + 1)
                    for dv in tb.divisors(xm):
                        if pdeg(dv) <= kap:
                            taus[pdeg(dv)] += 1
                    Sk = q ** kap * taus[kap] - (q - 1) * sum(q ** i * taus[i] for i in range(kap))
                    closed = Fr(Sk, q ** lam)
                else:
                    closed = Fr(0)
                maxdiff = max(maxdiff, abs(brute - float(closed)))
                l1 += (q - 1) * abs(closed)        # I(c x) = I(x) for c in F_q^*: all scalar multiples
        l1_bound = Fr(2 * q ** kap)
        if l1 > l1_bound:
            okl1 = False
        check("C6", f"q={q}, kappa={kap}, lambda={lam}: I(x) brute force = q^-lambda 1[deg x<lambda] S_kappa(x)", maxdiff < 1e-9, f"{maxdiff:.2e}")
        if xdeg_max >= lam - 1:
            check("C6", f"q={q}, kappa={kap}, lambda={lam}: sum_(x!=0) |I(x)| < 2 q^kappa", okl1, fstr(l1, 6))
        c6.append({"q": q, "P": P, "kappa": kap, "lambda": lam, "meas": fstr(meas, 8), "max_diff": f"{maxdiff:.2e}",
                   "l1_x!=0": fstr(l1, 6), "2q^kappa": int(l1_bound),
                   "I(0)*q^lambda/q^(2kappa)": round(float(meas * q ** lam / q ** (2 * kap)), 6)})
    out["C6_arc_integral_fq"] = c6
    # control: the unsplit bound |I(x)| <= q^(2 kappa - lambda)/q... fails at x = 0 only through meas(M) ~ Q^3/Y scale
    control("C6", "'I(0) <= q^(kappa - lambda) tau(0)-type bound' (refuted: I(0) = meas(M) ~ q^(2kappa - lambda))",
            all(float(row["I(0)*q^lambda/q^(2kappa)"]) > 0.6 for row in c6))

    # ---- C7. Dirichlet approximation, minor arcs, and the phase-kernel norm (Catch E) -------------
    c7 = []
    rng = random.Random(20261222)
    for q, P, AB_list in ((2, 12, ((2, 2), (3, 2), (3, 3), (2, 4), (4, 4))), (3, 8, ((1, 2), (2, 2), (2, 3), (3, 3))),
                          (5, 6, ((1, 1), (1, 2), (2, 2)))):
        okD = okN = okNorm = okGram = True
        trials = 0
        for _ in range(60 if q == 2 else 40):
            theta = tuple(rng.randrange(q) for _ in range(P))
            for (Ab, Bb) in AB_list:
                if Ab + Bb > P:
                    continue
                Dl = max(Ab, Bb)
                # Dirichlet: k monic, deg k <= Dl, |{k theta}| < q^-Dl ; take minimal degree
                kbest = None
                for kd in range(0, Dl + 1):
                    for k in monics(kd, q):
                        if kd + Dl > P:
                            continue
                        if all(c == 0 for c in frac_theta_times_u(theta, k, q, Dl)):
                            kbest = k
                            break
                    if kbest is not None:
                        break
                if kbest is None:
                    if 2 * Dl <= P:
                        okD = False
                    continue
                dk = pdeg(kbest)

                def Ncount(Bx, Ax):
                    cnt = 0
                    for u in polys_lt(Bx, q):
                        if all(c == 0 for c in frac_theta_times_u(theta, u, q, Ax)):
                            cnt += 1
                    return cnt

                nBA = Ncount(Bb, Ab)
                nAB = Ncount(Ab, Bb)
                if nBA > max(1, q ** (Bb - dk)) * max(1, q ** (dk - Ab)):
                    okN = False
                if nAB > max(1, q ** (Ab - dk)) * max(1, q ** (dk - Bb)):
                    okN = False
                # exact norm: ||M||^2 = q^(A+B) N(B;A) N(A;B); verify via the extremal vector 1_H
                box = [(k1, k2) for k1 in polys_lt(Ab, q) for k2 in polys_lt(Bb, q)]
                if len(box) <= 64:
                    Hset = [(w1, w2) for (w1, w2) in box
                            if all(c == 0 for c in frac_theta_times_u(theta, w1, q, Bb))
                            and all(c == 0 for c in frac_theta_times_u(theta, w2, q, Ab))]
                    if len(Hset) != nBA * nAB:
                        okNorm = False
                    # ||M 1_H||^2 = sum_k | sum_{k' in H} e(theta det(k,k')) |^2
                    tot = 0.0
                    for (k1, k2) in box:
                        s = 0j
                        for (w1, w2) in Hset:
                            det = psub(pmul(k1, w2, q), pmul(k2, w1, q), q)
                            s += psi_add(res_theta_x(theta, det, q), q)
                        tot += abs(s) ** 2
                    expect = q ** (Ab + Bb) * len(Hset) * len(Hset)
                    if abs(tot - expect) > 1e-6 * max(1.0, expect):
                        okNorm = False
                    # Gram entries on a sample
                    for _t in range(6):
                        ka = rng.choice(box)
                        kb = rng.choice(box)
                        gsum = 0j
                        for (k1, k2) in box:
                            da = psub(pmul(k1, ka[1], q), pmul(k2, ka[0], q), q)
                            db = psub(pmul(k1, kb[1], q), pmul(k2, kb[0], q), q)
                            gsum += psi_add(res_theta_x(theta, db, q) - res_theta_x(theta, da, q), q)
                        w1 = psub(kb[0], ka[0], q)
                        w2 = psub(kb[1], ka[1], q)
                        inH = (all(c == 0 for c in frac_theta_times_u(theta, w1, q, Bb))
                               and all(c == 0 for c in frac_theta_times_u(theta, w2, q, Ab)))
                        if abs(gsum - (q ** (Ab + Bb) if inH else 0)) > 1e-7:
                            okGram = False
                trials += 1
        check("C7", f"q={q}: Dirichlet approximation exists (deg k <= Delta, |{{k theta}}| < q^-Delta)", okD)
        check("C7", f"q={q}: N(B;A) <= max(1,q^(B-d)) max(1,q^(d-A))", okN)
        check("C7", f"q={q}: ||M||^2 = q^(A+B) N(B;A) N(A;B)  (extremal vector)", okNorm)
        check("C7", f"q={q}: Gram matrix M*M = q^(A+B) 1_H", okGram)
        c7.append({"q": q, "P": P, "trials": trials})
    out["C7_minor_arc_phase_kernel"] = c7
    # exact Fourier expansion of the ball: 1[deg t < lam] = q^lam * int_{|beta|<q^-lam} e(beta t) d beta
    okBall = True
    for q, P, lam in ((2, 8, 3), (3, 6, 2), (5, 4, 2)):
        ball = [th for th in product(range(q), repeat=P) if all(c == 0 for c in th[:lam])]
        for dx in range(0, P):
            xm = tuple([1] * (dx + 1))
            val = sum(psi_add(res_theta_x(th, xm, q), q) for th in ball) / q ** P * q ** lam
            if abs(val - (1 if dx < lam else 0)) > 1e-9:
                okBall = False
    check("C7", "1[deg t < lambda] = q^lambda * int_(|beta|<q^-lambda) e(beta t) d beta  (no Fourier tail)", okBall)

    # ---- C8. Hayes characters, the zero-sum law, and Weil's bound (numerical) -------------------
    c8 = []

    def top2(f, n):
        a1 = f[n - 1] if n >= 1 else 0
        a2 = f[n - 2] if n >= 2 else 0
        return a1, a2

    def hayes_chars(q, ell):
        if ell == 0:
            return [("triv", lambda a1, a2: 1 + 0j)]
        if ell == 1:
            return [(f"l1:{c}", (lambda a1, a2, c=c: psi_add(c * a1, q))) for c in range(q)]
        if q == 2:
            # G_2 = <1+x> = Z/4 : (a1,a2) -> exponent
            ex = {(0, 0): 0, (1, 0): 1, (0, 1): 2, (1, 1): 3}
            return [(f"l2:{t}", (lambda a1, a2, t=t: (1j) ** (t * ex[(a1, a2)]))) for t in range(4)]
        inv2 = pow(2, -1, q)
        return [(f"l2:{c},{e}", (lambda a1, a2, c=c, e=e: psi_add(c * a1 + e * (a2 - a1 * a1 * inv2), q)))
                for c in range(q) for e in range(q)]

    for q, Mo, ell in ((2, (1, 1, 1), 2), (2, (1, 1, 0, 1), 2), (2, (1, 1, 0, 0, 1), 1), (3, (1, 0, 1), 2),
                       (3, (2, 2, 1), 1), (3, (1, 2, 0, 1), 1), (5, (2, 0, 1), 2), (5, (3, 0, 1), 1),
                       (7, (1, 0, 1), 1), (3, (0, 1), 2), (5, (0, 1), 2)):
        e = pdeg(Mo)
        order = q ** e - 1
        # generator of (A/M)^*
        units = [u for u in polys_lt(e, q) if u]
        gen = None
        for cand in units:
            x = (1,)
            ordc = 0
            while True:
                x = pmod(pmul(x, cand, q), Mo, q)
                ordc += 1
                if x == (1,):
                    break
            if ordc == order:
                gen = cand
                break
        assert gen is not None
        dlog = {}
        x = (1,)
        for t in range(order):
            dlog[x] = t
            x = pmod(pmul(x, gen, q), Mo, q)
        nmax = e + ell + 1
        data = []     # (deg, dlog or None, a1, a2)
        for n in range(0, nmax + 1):
            for f in monics(n, q):
                rem = pmod(f, Mo, q)
                dl = dlog.get(rem) if rem else None
                a1, a2 = top2(f, n)
                data.append((n, dl, a1, a2))
        hch = hayes_chars(q, ell)
        # multiplicativity of the Hayes characters
        okmult = True
        rngm = random.Random(5)
        for _ in range(200):
            n1 = rngm.randint(0, 3)
            n2 = rngm.randint(0, 3)
            f1 = tuple(rngm.randrange(q) for _ in range(n1)) + (1,)
            f2 = tuple(rngm.randrange(q) for _ in range(n2)) + (1,)
            f3 = pmul(f1, f2, q)
            for _, xi in hch:
                if abs(xi(*top2(f3, n1 + n2)) - xi(*top2(f1, n1)) * xi(*top2(f2, n2))) > 1e-9:
                    okmult = False
        check("C8", f"q={q}, M={Mo}, ell={ell}: Hayes characters are multiplicative on monic polynomials", okmult)
        okzero = True
        okweil = True
        nchar = 0
        maxdev = 0.0
        degs = {}
        for a in range(order):
            for name, xi in hch:
                trivial = (a == 0 and (name == "triv" or name.endswith(":0") or name.endswith(":0,0")))
                coef = [0j] * (nmax + 1)
                for (n, dl, a1, a2) in data:
                    if dl is None:
                        continue
                    coef[n] += cmath.exp(2j * math.pi * a * dl / order) * xi(a1, a2)
                if trivial:
                    continue
                nchar += 1
                for n in range(e + ell, nmax + 1):
                    if abs(coef[n]) > 1e-7:
                        okzero = False
                top = e + ell - 1
                while top > 0 and abs(coef[top]) < 1e-9:
                    top -= 1
                degs[top] = degs.get(top, 0) + 1
                if top >= 1:
                    roots = durand_kerner(coef[: top + 1])
                    for rt in roots:
                        al = 1.0 / abs(rt)
                        dev = min(abs(al - 1.0), abs(al - math.sqrt(q)))
                        maxdev = max(maxdev, dev)
                        if dev > 1e-5:
                            okweil = False
        check("C8", f"q={q}, M={Mo}, ell={ell}: sum_(deg f = n) Psi(f) = 0 for n >= deg M + ell (nontrivial Psi)", okzero)
        check("C8", f"q={q}, M={Mo}, ell={ell}: inverse roots of L(u,Psi) have modulus 1 or sqrt(q)", okweil, f"{maxdev:.2e}")
        c8.append({"q": q, "M": list(Mo), "ell": ell, "nontrivial_characters": nchar,
                   "degree_histogram": {str(k): v for k, v in sorted(degs.items())}, "max_modulus_deviation": f"{maxdev:.2e}"})
    out["C8_hayes_weil"] = c8

    # ---- C9. Lindeloef-type bound on |u| = q^(-1/2-delta) -----------------------------------------
    c9 = []
    okL = True
    for q in (2, 3, 5, 7, 9):
        for dl in (0.01, 0.05, 0.1, 0.25):
            for Dg in (10, 100, 10 ** 3, 10 ** 4, 10 ** 6, 10 ** 9):
                # exact majorant: sum_m min(q^m, D q^{m/2}) q^{-(1/2+dl) m} / m
                tot = 0.0
                mm = 1
                while True:
                    # min(q^m, D q^(m/2)) q^(-(1/2+dl) m) / m, evaluated in the log domain
                    lq = math.log(q)
                    term = math.exp(min((0.5 - dl) * mm * lq, math.log(Dg) - dl * mm * lq)) / mm
                    tot += term
                    if mm > 50 and term < 1e-18 * max(tot, 1e-300):
                        break
                    mm += 1
                    if mm > 200000:
                        break
                rho = q ** (0.5 - dl)
                mstar = math.ceil(2 * math.log(Dg) / math.log(q))
                lam = (rho / (rho - 1)) * (2 * rho ** mstar / mstar + rho ** (mstar / 2.0)) + Dg * q ** (-dl * mstar) / (mstar * (1 - q ** (-dl)))
                if tot > lam * (1 + 1e-9):
                    okL = False
                if Dg in (10 ** 3, 10 ** 6, 10 ** 9) and dl in (0.05, 0.25) and q in (2, 5):
                    c9.append({"q": q, "delta": dl, "D": Dg, "log|L|_majorant": round(tot, 4), "Lambda(q,D,delta)": round(lam, 4),
                               "Lambda / (D ln q)": f"{lam / (Dg * math.log(q)):.3e}"})
    check("C9", "sum_m min(q^m, D q^(m/2)) q^(-(1/2+delta)m)/m <= Lambda(q,D,delta) on the grid", okL)
    out["C9_lindelof"] = c9

    # ---- C10. Rankin product in F_q[T] and the large-sieve identity ------------------------------
    c10 = []
    for q in (2, 3, 5, 7):
        for z in (5, 20, 80):
            etaR = 1.0 / (z * math.log(q))
            lp = 0.0
            for d in range(1, z + 1):
                x = q ** (d * (etaR - 1.0))
                lp += -necklace(q, d) * math.log1p(-x)
            Hz = sum(1.0 / d for d in range(1, z + 1))
            xmax = q ** (etaR - 1.0)
            bound = math.e * Hz + math.e ** 2 * math.log(q / (q - 1.0)) / (2 * (1 - xmax))
            check("C10", f"q={q}, z={z}: log prod_(deg P<=z)(1-|P|^(eta-1))^-1 <= e H_z + e^2 ln(q/(q-1))/(2(1-x_max))", lp <= bound)
            c10.append({"q": q, "z": z, "log_product": round(lp, 4), "bound": round(bound, 4), "e*ln z": round(math.e * math.log(z), 4)})
    out["C10_rankin_fq"] = c10
    okLS = True
    rngl = random.Random(11)
    for q, Mo, ell, Dg in ((2, (1, 1, 1), 1, 4), (3, (1, 0, 1), 1, 3), (3, (1, 0, 1), 0, 3), (2, (1, 1, 0, 1), 0, 4)):
        e = pdeg(Mo)
        fs = [f for f in monics(Dg, q)]
        cf = [complex(rngl.gauss(0, 1), rngl.gauss(0, 1)) for _ in fs]
        # sum over the full dual group of (A/M)^* x G_ell = |group| * sum over classes |class sum|^2
        cls = {}
        for f, c in zip(fs, cf):
            rem = pmod(f, Mo, q)
            if not rem or not coprime(rem, Mo, q):
                continue
            key = (rem, f[Dg - 1] if ell >= 1 else 0)
            cls[key] = cls.get(key, 0j) + c
        grp = (q ** e - 1) * q ** ell
        lhs = grp * sum(abs(v) ** 2 for v in cls.values())
        rhs = q ** Dg * sum(abs(c) ** 2 for c in cf)
        if lhs > rhs + 1e-9:
            okLS = False
    check("C10", "large sieve identity: sum_Psi |sum_(deg g = D) c_g Psi(g)|^2 <= q^D sum |c_g|^2  (D >= deg M + ell)", okLS)

    # ---- C11. singular series: rigorous lower bounds for the twin-prime constant ------------------
    c11 = {}
    for q in (2, 3, 4, 5, 7, 8, 9):
        # C_2(q) = prod_P (1 - 1/(|P|-1)^2) over monic irreducibles P (deg P >= 2 when q = 2).
        # d <= 3: exact rational product.  d >= 4: log(1-x) >= -x/(1-x), i.e. each factor is
        # >= exp(-I_q(d)/((q^d-1)^2-1)); exact rational sum for 4 <= d <= 40, and for d > 40
        # I_q(d)/((q^d-1)^2-1) <= 2/(d q^d), so the tail is <= 2/(41 q^40 (q-1)).
        prod_ = Fr(1)
        for d in range(1, 4):
            if q == 2 and d == 1:
                continue
            prod_ *= (1 - Fr(1, (q ** d - 1) ** 2)) ** necklace(q, d)
        ssum = sum(Fr(necklace(q, d), (q ** d - 1) ** 2 - 1) for d in range(4, 41))
        tail = Fr(2, 41 * q ** 40 * (q - 1))
        low = float(prod_) * math.exp(-float(ssum + tail)) * (1.0 - 1e-12)
        up = float(prod_)
        c11[f"q={q}"] = {"exact_product_d<=3": round(float(prod_), 10), "sum_4<=d<=40": f"{float(ssum):.6e}",
                         "tail_bound": f"{float(tail):.3e}", "C2_lower": round(low, 8), "C2_upper": round(up, 8)}
        check("C11", f"q={q}: twin-prime constant C_2(q) > 0.39", low > 0.39)
    out["C11_singular_series"] = c11

    # ---- C12. exceptional-set bookkeeping in F_q[T]: exponents of q^n -----------------------------
    #   |X| <= (#d) * theta^{-2 l} l! d^l ,  l = ceil((n + O(log n))/d),  d ~ C_0 log_q n
    #   log_q:  2 E l log_q n + l log_q l + l log_q d  <=  (2E + 1) n / C_0 * (1 + o(1))
    c12 = []
    okX = True
    for q in (2, 3, 5, 7):
        for C0 in (700, 1800, 3000):
            for n in (10 ** 6, 10 ** 9):
                E = 32.0
                dd = math.ceil(C0 * math.log(n) / math.log(q))
                ell = math.ceil((n + 40 * math.log(n) / math.log(q)) / dd)
                lg = (2 * E * ell * math.log(n) + math.lgamma(ell + 1) + ell * math.log(dd)) / math.log(q)
                main = (2 * E + 1) * n / C0
                c12.append({"q": q, "C_0": C0, "n": n, "log_q|X|_bound / n": round(lg / n, 6), "(2E+1)/C_0": round((2 * E + 1) / C0, 6)})
                if lg > 1.02 * main:
                    okX = False
    check("C12", "log_q of theta^(-2l) l! d^l <= 1.02 (2E+1) n / C_0  (no factor 1/ln q is needed)", okX)
    out["C12_exceptional_set_fq"] = c12[:8]

    # ---- C13. the 2l-th moment of a prime polynomial over the Hayes group (exact) ---------------
    #   sum_Psi | sum_{deg P = d, (P,M)=1} Psi(P)/|P| |^(2l)  <=  l! / d^l   whenever d l >= deg M + ell
    c13 = []
    for q, Mo, ell, cases in ((2, (1, 1, 1), 1, ((3, 1), (2, 2), (3, 2), (4, 1), (4, 2), (3, 3))),
                              (2, (1, 1, 0, 1), 2, ((5, 1), (3, 2), (4, 2), (2, 3))),
                              (3, (1, 0, 1), 1, ((3, 1), (2, 2), (3, 2))),
                              (3, (1, 0, 1), 2, ((4, 1), (2, 2), (3, 2))),
                              (5, (2, 0, 1), 1, ((3, 1), (2, 2)))):
        e = pdeg(Mo)
        tb = FqTables(q, max(dd for dd, _ in cases))
        grp = len([u for u in polys_lt(e, q) if u and coprime(u, Mo, q)]) * q ** ell
        for dd, ll in cases:
            assert dd * ll >= e + ell
            prs = [P for P in tb.irr[dd] if coprime(P, Mo, q)]
            cls = {}
            for tup in product(prs, repeat=ll):
                g = (1,)
                for P in tup:
                    g = pmul(g, P, q)
                n = pdeg(g)
                key = (pmod(g, Mo, q), tuple(g[n - i] for i in range(1, ell + 1)))
                cls[key] = cls.get(key, 0) + 1
            lhs = Fr(grp * sum(v * v for v in cls.values()), q ** (2 * dd * ll))
            rhs = Fr(math.factorial(ll), dd ** ll)
            check("C13", f"q={q}, M={Mo}, ell={ell}, d={dd}, l={ll}: 2l-th moment <= l!/d^l (exact)", lhs <= rhs,
                  f"{fstr(lhs, 6)} <= {fstr(rhs, 6)}")
            c13.append({"q": q, "M": list(Mo), "ell": ell, "d": dd, "l": ll, "moment": round(float(lhs), 8),
                        "l!/d^l": round(float(rhs), 8)})
    out["C13_moment_hayes"] = c13
    return out


# ===========================================================================
# main
# ===========================================================================

def main() -> int:
    root = Path(__file__).resolve().parent.parent
    results_dir = root / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    partA, scen = part_A()
    t1 = time.perf_counter()
    partB = part_B(scen)
    t2 = time.perf_counter()
    partC = part_C()
    t3 = time.perf_counter()
    # timings go to stderr only (they are not part of the hashed results)
    sys.stderr.write(f"[timing] part A {t1 - t0:.1f}s, part B {t2 - t1:.1f}s, part C {t3 - t2:.1f}s" + chr(10))

    violations = [c for c in CHECKS if not c["ok"]]
    bad_controls = [c for c in CONTROLS if not c["refuted_as_expected"]]
    groups = {}
    for c in CHECKS:
        gkey = c["group"].split(".")[0] if c["group"].startswith("A.") else c["group"]
        gg = groups.setdefault(gkey, {"checks": 0, "violations": 0})
        gg["checks"] += 1
        gg["violations"] += 0 if c["ok"] else 1

    payload = {
        "author": "nap",
        "wave": "C1-4",
        "summary": {
            "checks_total": len(CHECKS),
            "violations": len(violations),
            "negative_controls_total": len(CONTROLS),
            "negative_controls_not_refuted": len(bad_controls),
            "checks_by_group": {k: groups[k] for k in sorted(groups)},
        },
        "part_A_exponent_program": partA,
        "part_B_integer_side_tests": partB,
        "part_C_function_field_tests": partC,
        "negative_controls": CONTROLS,
        "violations": violations,
    }
    text = json.dumps(payload, indent=2, sort_keys=False, ensure_ascii=True) + "\n"
    out_path = results_dir / "c1_4_results.json"
    out_path.write_bytes(text.encode("utf-8"))
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()

    print(f"wrote results/c1_4_results.json  sha256={digest}")
    print(f"checks={len(CHECKS)}  violations={len(violations)}  negative_controls={len(CONTROLS)}  "
          f"controls_not_refuted={len(bad_controls)}")
    print("--- reproduction of published integers ---")
    for k, v in partA["reproduction"].items():
        print(f"  {k:34s} K={v['K']} C_tot={v['C_tot']} (10^{v['log10_C_tot']})")
    print("--- best program per lever set (eps = 0.01) ---")
    for k, v in partA["best_by_lever_set_eps0.01"].items():
        print(f"  {k:36s} K={v['K']:2d} dop={v['delta_op']:6s} E0={v['E_0']:6s} C0={v['C_0_int']:5d} ({v['dominant']:11s}) "
              f"C_tot={v['C_tot']} (10^{v['log10_C_tot']})")
    print("--- headline eps dependence ---")
    for k, v in partA["headline_eps_dependence"].items():
        print(f"  {k:18s} K={v['K']} C_tot={v['C_tot']} (10^{v['log10_C_tot']})")
    print("--- minimal K ---")
    for k, v in partA["minimal_K"].items():
        print(f"  {k:24s} K_min={v['K_min']}  ({v['structural_bound']})")
    print("--- thresholds (log10 L) ---")
    print(" ", json.dumps(partB["B4_thresholds_log10_L"]))
    if violations:
        print("VIOLATIONS:")
        for v in violations[:40]:
            print("  ", v)
    if bad_controls:
        print("CONTROLS NOT REFUTED:")
        for v in bad_controls[:40]:
            print("  ", v)
    return 1 if (violations or bad_controls) else 0


if __name__ == "__main__":
    sys.exit(main())
