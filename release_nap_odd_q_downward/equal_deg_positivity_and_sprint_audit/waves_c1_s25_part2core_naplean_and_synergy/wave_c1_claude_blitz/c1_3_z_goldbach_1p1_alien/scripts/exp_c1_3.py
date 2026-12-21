#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Wave C1-3 experiments (author: nap).

Front A  -- the Bad2 (LWW (4.27)) wall in the polylog cofactor theorem
            2n = p + a q (zenodo:25208409 Target2 + S24-3 patches):
  A1  exact exponent chain: pair-separation Bad2 (gamma = 3 + 2 eps, reproduces
      S24-3 bit-for-bit) versus the max-load / Bohr-cluster Good2_mu
      (gamma -> 2 + eps) and the pigeonhole floor;
  A2  max-load thresholds of the point sets {P * alpha mod 1} for LWW-shaped
      product sets P = Dtilde_h * q_0 * q_1 versus random control sets,
      including the pigeonhole check w_k <= (k-1)/X on every trial and a
      census of the coordinate pattern of the tightest k-cluster;
  A3  union-bound tightness of the pair events (multiplicative-energy /
      overlap coupling kill test).
Front B  -- alien 1+1 mechanisms:
  B1  representation-label lifts (residue / Bohr / quadratic-phase labels):
      sandwich R^2/|Gamma| <= M_2 <= R^2 and the locus identity
      p^2 - q^2 = N (2p - N);
  B2  Moebius dispersion D(A) = sum_q |sum_{a in A} mu(N - a q)|^2 /(#q |A|^2)
      for genuine cofactor sets (1, 2 or 3 bands) versus a = 1 and the
      dilation lift;
  B3  multiplicative energy of the semiprime part of {N - p} and the
      unique-factorisation cap.

Pure Python standard library, deterministic (SplitMix64, exact integers for
all event tests).  Run:  py -3 -B -I exp_c1_3.py
Writes ../results/c1_3_results.json (UTF-8, no BOM, LF) and prints its SHA-256.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from fractions import Fraction

MASK64 = (1 << 64) - 1
B_MOD = (1 << 127) - 1  # Mersenne prime M127: alpha = a / B_MOD


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------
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
        """Exactly uniform integer in [0, n) (rejection sampling), n < 2^128."""
        top = 1 << 128
        limit = (top // n) * n
        while True:
            x = (self.next64() << 64) | self.next64()
            if x < limit:
                return x % n


def fl(x: float, digits: int = 10) -> float:
    return float(f"{x:.{digits}g}")


def prime_sieve(n: int) -> bytearray:
    s = bytearray([1]) * (n + 1)
    s[0] = 0
    s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return s


def primes_from_sieve(s: bytearray) -> list:
    return [i for i in range(len(s)) if s[i]]


def lsq_slope(xs: list, ys: list) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / sxx


# ---------------------------------------------------------------------------
# A1: exponent chain (S24-3 conventions; Item 3 dominates C_0)
# ---------------------------------------------------------------------------
def chain(eps: float, arc_q: float, mu, extra_line: float = 0.0) -> dict:
    """mu = 1: pair-separation Bad2 (S24-3).  mu = int >= 2: max-load Good2_mu.
    mu = None: mu -> infinity (line/sub-box clusters only).  Same core
    exponents as S24-3 (r, j, m) = (0.5, 0.499, 0.501), E0 = 4.507,
    Delta_op = 0.23, A_Q = 4.005, low_term factor 2, +E_bad in the Bad2 base."""
    r, j, m = 0.5, 0.499, 0.501
    E0, delta_op, A0_gap, A_Q = 4.507, 0.23, 1e-3, 4.005
    delta = 1e-4
    A_op = E0 + delta_op
    A0 = A_op + A0_gap
    E_maj = 8.0 * A0 + 3.0 + A_Q
    K = math.ceil((m + 2.0 * A_op + delta) / j)
    A_G = A_Q + j + delta
    E_bad = 3.0 * A0 + 2.0 + A_G + delta
    E_theta = K * m + 2.0 * A_op + delta
    E_pr = E_theta + E_bad
    c0_maj = 1.001 * (6.0 * E_maj + 3.0) / (0.098 * 1.0)
    c0_arc = 2.0 * (arc_q * A0 + m * K) + 2.0 * A_op + delta
    Cs = arc_q * A0 + m * K + delta
    nu_Nt = 2.0 * (r + m) + delta
    M0 = (nu_Nt + Cs + A_op) / (2.0 * delta_op - delta)
    c0_item3 = (nu_Nt + M0 * (2.0 * Cs + 2.0 * E0 + delta)) / 0.499

    A_line = E_pr + K * j + delta + extra_line
    b_line = Fraction(str(round(1.0 + eps + 1e-4, 8)))
    if mu is None:
        A_gen = None
        b_gen = None
    else:
        A_gen = E_pr / mu + (1.0 + 1.0 / mu) * K * j + delta
        b_gen = Fraction(str(round((1.0 + 1.0 / mu) * (1.0 + eps) + 1e-4, 8)))
    base_req = A_line if A_gen is None else max(A_line, A_gen)
    C0 = max(base_req, c0_maj, c0_arc, c0_item3)

    s = Fraction(math.ceil(C0) + 1)
    a_line = Fraction(math.ceil(A_line) + 1)
    a_gen = None if A_gen is None else Fraction(math.ceil(A_gen) + 1)
    gen_binding = 0
    for _ in range(K - 1):
        c_line = a_line + b_line * s
        if a_gen is None:
            c_i = c_line
        else:
            c_g = a_gen + b_gen * s
            if c_g >= c_line:
                gen_binding += 1
                c_i = c_g
            else:
                c_i = c_line
        s = s + c_i
    ctot = Fraction(str(1.0 + eps)) * s
    ctot_int = (ctot.numerator + ctot.denominator - 1) // ctot.denominator
    gamma_asym = float(1 + (b_line if b_gen is None else max(b_line, b_gen)))
    return {
        "eps": eps,
        "arcQ": arc_q,
        "mu": "inf" if mu is None else mu,
        "extra_line": extra_line,
        "K": K,
        "E_theta": round(E_theta, 4),
        "E_bad": round(E_bad, 4),
        "A_line": round(A_line, 4),
        "A_gen": None if A_gen is None else round(A_gen, 4),
        "C0": round(C0, 4),
        "C0_item3": round(c0_item3, 4),
        "gamma_asymptotic": round(gamma_asym, 6),
        "generic_binding_steps": gen_binding,
        "C_tot_int": str(ctot_int),
        "log10_C_tot": round(math.log10(ctot_int), 4),
    }


def floor_chain(eps: float, C0: float, K: int = 20, Kj: float = 20 * 0.499) -> dict:
    """Pigeonhole floor: C_i >= K j + (1 + eps) S_{i-1} (no E', no slack)."""
    s = C0
    for _ in range(K - 1):
        s = s + Kj + (1.0 + eps) * s
    ctot = (1.0 + eps) * s
    return {"eps": eps, "C0": C0, "C_tot_floor": fl(ctot, 8), "log10": round(math.log10(ctot), 4)}


# ---------------------------------------------------------------------------
# A2/A3: max-load experiments
# ---------------------------------------------------------------------------
LIST_BANDS = ((101, 103, 107), (1009, 1013, 1019), (10007, 10009, 10037))
COORD_NAMES = ("h0", "h1", "h2", "q0", "q1")


def structured_set(n0: int, n1: int, plist: list):
    """LWW-shaped candidate set for I = {0,1,2}, i* = 2:
    P = Dtilde_h * q_0 * q_1, Dtilde_h = Pi / (p_{0,h0} p_{1,h1} p_{2,h2})."""
    q0s = [p for p in plist if p > 107][:n0]
    q1s = [p for p in plist if p > 1019][:n1]
    pi_all = 1
    for band in LIST_BANDS:
        for p in band:
            pi_all *= p
    prods = []
    coords = []
    for h0 in range(3):
        for h1 in range(3):
            for h2 in range(3):
                w = LIST_BANDS[0][h0] * LIST_BANDS[1][h1] * LIST_BANDS[2][h2]
                dt = pi_all // w
                for i0, q0 in enumerate(q0s):
                    for i1, q1 in enumerate(q1s):
                        prods.append(dt * q0 * q1)
                        coords.append((h0, h1, h2, i0, i1))
    return prods, coords, q0s, q1s


def windows(res_sorted: list, k: int, X: int):
    ext = res_sorted + [v + B_MOD for v in res_sorted[: k - 1]]
    diffs = [ext[i + k - 1] - ext[i] for i in range(X)]
    w = min(diffs)
    return w, diffs.index(w)


def varying(coords_list: list) -> tuple:
    out = []
    for c in range(5):
        if len({cc[c] for cc in coords_list}) > 1:
            out.append(COORD_NAMES[c])
    return tuple(out)


def maxload_experiment(plist: list, rng: SplitMix64, checks: dict) -> dict:
    sizes = ((3, 4), (5, 6), (10, 10), (15, 20))
    ks = (2, 3, 4, 6)
    census_ks = (3, 6)
    thetas = (0.05, 0.25, 0.5)
    trials = 600
    out = {"sizes": [], "trials_per_size": trials, "ks": list(ks), "thetas": list(thetas)}
    pigeon_viol = 0
    pigeon_total = 0
    series = {}
    for (n0, n1) in sizes:
        prods, coords, q0s, q1s = structured_set(n0, n1, plist)
        X = len(prods)
        distinct = len(set(prods)) == X
        checks[f"A2_structured_products_distinct_X{X}"] = distinct
        row = {"n0": n0, "n1": n1, "X": X, "q0_range": [q0s[0], q0s[-1]], "q1_range": [q1s[0], q1s[-1]]}
        for kind in ("structured", "random"):
            wk = {k: [] for k in ks}
            census = {k: {} for k in census_ks}
            dims = {k: [0] * 6 for k in census_ks}
            for _ in range(trials):
                if kind == "structured":
                    a = 1 + rng.below(B_MOD - 1)
                    res = [(P * a) % B_MOD for P in prods]
                    order = sorted(range(X), key=res.__getitem__)
                    rs = [res[i] for i in order]
                else:
                    rs = sorted(rng.below(B_MOD) for _ in range(X))
                    order = None
                for k in ks:
                    w, idx = windows(rs, k, X)
                    wk[k].append(w)
                    pigeon_total += 1
                    if w * X > (k - 1) * B_MOD:
                        pigeon_viol += 1
                    if kind == "structured" and k in census_ks:
                        members = [coords[order[(idx + t) % X]] for t in range(k)]
                        pat = varying(members)
                        key = "+".join(pat)
                        census[k][key] = census[k].get(key, 0) + 1
                        dims[k][len(pat)] += 1
            block = {}
            for k in ks:
                ws = sorted(wk[k])
                qd = {}
                for th in thetas:
                    v = ws[int(th * trials)] / B_MOD
                    qd[str(th)] = {
                        "delta": fl(v),
                        "X_delta": fl(X * v),
                        "X2_delta": fl(X * X * v),
                        "X_pow_1p1_over_km1_delta": fl(X ** (1.0 + 1.0 / (k - 1)) * v),
                    }
                    series.setdefault((kind, k, th), []).append((X, v))
                block[f"k{k}"] = qd
            if kind == "structured":
                block["tightest_cluster_census"] = {
                    f"k{k}": {
                        "dim_hist_1to5": dims[k][1:],
                        "top_patterns": sorted(census[k].items(), key=lambda kv: (-kv[1], kv[0]))[:6],
                        "low_dim_patterns_dim_le_2": sorted(
                            (kv for kv in census[k].items() if kv[0].count("+") <= 1),
                            key=lambda kv: (-kv[1], kv[0])),
                    }
                    for k in census_ks
                }
                # baseline: uniformly random k-subsets of the same index set
                base = {}
                for k in census_ks:
                    hist = [0] * 6
                    for _ in range(trials):
                        picked = set()
                        while len(picked) < k:
                            picked.add(rng.below(X))
                        hist[len(varying([coords[i] for i in sorted(picked)]))] += 1
                    base[f"k{k}"] = hist[1:]
                block["random_subset_dim_hist_1to5"] = base
            row[kind] = block
        out["sizes"].append(row)
    slopes = {}
    for (kind, k, th), pts in sorted(series.items()):
        xs = [math.log(x) for x, _ in pts]
        ys = [math.log(v) for _, v in pts]
        slopes[f"{kind}|k{k}|theta{th}"] = round(lsq_slope(xs, ys), 4)
    out["loglog_slopes_delta_vs_X"] = slopes
    out["pigeonhole_checks"] = {"total": pigeon_total, "violations": pigeon_viol}
    checks["A2_pigeonhole_w_k_le_(k-1)/X_all_trials"] = pigeon_viol == 0
    return out


def line_experiment(isp: bytearray, rng: SplitMix64, checks: dict) -> dict:
    """A2b: one 'line' {q alpha mod 1 : q prime in (Y, Y + H]} versus random points.
    Theory: random sets give P(w_k < delta) ~ delta^(k-1); a line gives
    P(w_k < delta) ~ delta^1 for every k (rational alignment / prime APs), which
    is the mechanism that pins the max-load threshold at the pigeonhole scale."""
    Y, H = 1_000_000, 4_200
    line = [q for q in range(Y + 1, Y + H + 1) if isp[q]]
    n = len(line)
    dif = {line[jdx] - line[i] for i in range(n) for jdx in range(i + 1, n)}
    ks = (2, 3, 4, 6)
    trials = 4000
    # log-uniform grid 1e-6 .. 1e-1, ratio 10^(1/4); exact rationals 10^(j/4) via
    # integer thresholds below
    grid = tuple(float(f"{10.0 ** (-6 + jj / 4.0):.6g}") for jj in range(21))
    w = {("line", k): [] for k in ks}
    w.update({("random", k): [] for k in ks})
    pig = 0
    for _ in range(trials):
        a = 1 + rng.below(B_MOD - 1)
        rs = sorted((q * a) % B_MOD for q in line)
        rr = sorted(rng.below(B_MOD) for _ in range(n))
        for k in ks:
            for kind, arr in (("line", rs), ("random", rr)):
                wk = windows(arr, k, n)[0]
                if wk * n > (k - 1) * B_MOD:
                    pig += 1
                w[(kind, k)].append(wk)
    table = {}
    exps = {}
    for kind in ("line", "random"):
        for k in ks:
            vals = w[(kind, k)]
            probs = []
            for dlt in grid:
                thr = int(Fraction(str(dlt)) * B_MOD)
                probs.append(sum(1 for v in vals if v < thr) / trials)
            table[f"{kind}|k{k}"] = [fl(p) for p in probs]
            # small-P tail fit: all grid points with 1/trials <= P <= 0.05
            pts = [(math.log(dl), math.log(p)) for dl, p in zip(grid, probs) if 0.0 < p <= 0.05]
            exps[f"{kind}|k{k}"] = round(lsq_slope([x for x, _ in pts], [y for _, y in pts]), 4) if len(pts) >= 3 else None
    p2 = table["line|k2"]
    pair_law = [fl(p / (2.0 * dl * len(dif))) for p, dl in zip(p2, grid) if 0.005 <= p <= 0.3]
    # random-set theory for the tail: n (n delta)^(k-1) / (k-1)!
    theory = {f"k{k}": [fl(n * (n * dl) ** (k - 1) / math.factorial(k - 1)) for dl in grid] for k in ks}
    out = {"Y": Y, "H": H, "n_primes": n, "distinct_differences": len(dif),
           "pairs": n * (n - 1) // 2, "trials": trials, "delta_grid": list(grid),
           "P_w_k_lt_delta": table, "random_tail_theory_n(n delta)^(k-1)/(k-1)!": theory,
           "fitted_tail_exponent_(0<P<=0.05)": exps,
           "line_pair_law_P_over_2delta_Ddistinct": pair_law,
           "pigeonhole_violations": pig}
    checks["A2b_pigeonhole_line_and_random"] = pig == 0
    # the random tail law is delta^(k-1) (empirically confirmed where the grid
    # resolves it); the line tail must be at least one full power shallower
    for k in (4, 6):
        lk = exps.get(f"line|k{k}")
        checks[f"A2b_line_tail_exponent_le_k-2_(random_law_k-1)_k{k}"] = lk is not None and lk < (k - 1) - 1.0
    lk2 = table["line|k2"][0]
    rk2 = table["random|k2"][0]
    checks["A2b_line_pairs_rarer_than_random_at_delta_1e-6"] = lk2 * 10 < rk2
    return out


def pair_union_experiment(plist: list, rng: SplitMix64, checks: dict) -> dict:
    prods, _, _, _ = structured_set(5, 6, plist)
    X = len(prods)
    diffs = set()
    for i in range(X):
        pi = prods[i]
        for jdx in range(i + 1, X):
            diffs.add(abs(pi - prods[jdx]))
    n_pairs = X * (X - 1) // 2
    D_m = len(diffs)
    trials = 3000
    cs = (0.05, 0.1, 0.2)
    out = {"X": X, "pairs": n_pairs, "distinct_abs_differences": D_m,
           "distinct_fraction": fl(D_m / n_pairs), "trials": trials, "rows": []}
    w_struct = []
    w_rand = []
    for _ in range(trials):
        a = 1 + rng.below(B_MOD - 1)
        rs = sorted((P * a) % B_MOD for P in prods)
        w_struct.append(windows(rs, 2, X)[0])
        rr = sorted(rng.below(B_MOD) for _ in range(X))
        w_rand.append(windows(rr, 2, X)[0])
    for c in cs:
        t_s = int(Fraction(str(c)) * B_MOD / (2 * D_m))
        t_r = int(Fraction(str(c)) * B_MOD / (2 * n_pairs))
        ps = sum(1 for w in w_struct if w < t_s) / trials
        pr = sum(1 for w in w_rand if w < t_r) / trials
        out["rows"].append({
            "union_bound_value_c": c,
            "structured_P_emp": fl(ps),
            "structured_ratio_P_over_c": fl(ps / c),
            "random_P_emp": fl(pr),
            "random_ratio_P_over_c": fl(pr / c),
            "poisson_ratio_(1-e^-c)/c": fl((1.0 - math.exp(-c)) / c),
        })
    worst = max(abs(r["structured_ratio_P_over_c"] - r["random_ratio_P_over_c"]) for r in out["rows"])
    out["max_abs_ratio_gap_struct_vs_random"] = fl(worst)
    checks["A3_union_bound_tight_(ratio_gap<0.2)"] = worst < 0.2
    return out


# ---------------------------------------------------------------------------
# B1: representation-label lifts
# ---------------------------------------------------------------------------
SQRT2_NUM = math.isqrt(2 * 10 ** 40)  # sqrt(2) * 10^20
SQRT3_NUM = math.isqrt(3 * 10 ** 40)
SCALE = 10 ** 20


def bohr_bin(x: int, num: int, bins: int) -> int:
    return ((x * num) % SCALE) * bins // SCALE


def label_lift_experiment(isp: bytearray, checks: dict) -> dict:
    Ns = (100_000, 300_030, 1_048_576, 1_999_998)
    labelings = {
        "res_mod_3": lambda p: p % 3,
        "res_mod_4": lambda p: p % 4,
        "res_mod_5": lambda p: p % 5,
        "res_mod_7": lambda p: p % 7,
        "res_mod_8": lambda p: p % 8,
        "res_mod_11": lambda p: p % 11,
        "res_mod_30": lambda p: p % 30,
        "res_mod_210": lambda p: p % 210,
        "legendre_mod_11_subgroup": lambda p: pow(p % 11, 5, 11) if p % 11 else 0,
        "bohr_sqrt2_8bins": lambda p: bohr_bin(p, SQRT2_NUM, 8),
        "bohr2d_sqrt2_sqrt3_4x4": lambda p: 4 * bohr_bin(p, SQRT2_NUM, 4) + bohr_bin(p, SQRT3_NUM, 4),
        "quadratic_phase_sqrt2_p2_8bins": lambda p: bohr_bin(p * p, SQRT2_NUM, 8),
    }
    out = {"N": [], "labelings": sorted(labelings)}
    sandwich_ok = True
    locus_ok = True
    for N in Ns:
        reps = [p for p in range(2, N - 1) if isp[p] and isp[N - p]]
        R = len(reps)
        for p in reps:
            q = N - p
            if p * p - q * q != N * (2 * p - N):
                locus_ok = False
        row = {"N": N, "R_ordered": R, "labels": {}}
        for name in sorted(labelings):
            f = labelings[name]
            cnt = {}
            for p in reps:
                g = f(p)
                cnt[g] = cnt.get(g, 0) + 1
            M2 = sum(v * v for v in cnt.values())
            nz = len(cnt)
            ok = (R * R <= nz * M2) and (M2 <= R * R)
            sandwich_ok = sandwich_ok and ok
            row["labels"][name] = {
                "nonempty_labels": nz,
                "M2": M2,
                "kappa=|G|M2/R^2-1": fl(nz * M2 / (R * R) - 1.0),
                "sandwich_holds": ok,
            }
        out["N"].append(row)
    checks["B1_sandwich_R2/|G|<=M2<=R2_all"] = sandwich_ok
    checks["B1_locus_identity_p2-q2=N(2p-N)_all_reps"] = locus_ok
    return out


# ---------------------------------------------------------------------------
# B2: Moebius dispersion for genuine cofactor sets vs zero-entropy lifts
# ---------------------------------------------------------------------------
def mu_on_line(N: int, a: int, q_lo: int, q_hi: int, sp: list) -> list:
    L = q_hi - q_lo + 1
    rem = [N - a * (q_lo + t) for t in range(L)]
    sign = [1] * L
    for l in sp:
        am = a % l
        nm = N % l
        if am == 0:
            if nm != 0:
                continue
            start, step = 0, 1  # l | a and l | N: every N - a q is divisible by l
        else:
            q0 = (nm * pow(am, -1, l)) % l
            start, step = (q0 - q_lo) % l, l
        for t in range(start, L, step):
            v = rem[t]
            if v == 0:
                continue
            v //= l
            if v % l == 0:
                rem[t] = 0
                sign[t] = 0
            else:
                rem[t] = v
                sign[t] = -sign[t]
    out = []
    for t in range(L):
        if sign[t] == 0:
            out.append(0)
        elif rem[t] > 1:
            out.append(-sign[t])
        else:
            out.append(sign[t])
    return out


def mu_trial(n: int, sp: list) -> int:
    res = 1
    for l in sp:
        if l * l > n:
            break
        if n % l == 0:
            n //= l
            if n % l == 0:
                return 0
            res = -res
    if n > 1:
        res = -res
    return res


def dispersion_experiment(plist: list, checks: dict) -> dict:
    N = 1_000_000_002
    q_lo, q_hi = 1001, 2000
    nq = q_hi - q_lo + 1
    sp = [p for p in plist if p <= 31623]
    cache = {}

    def line(a: int) -> list:
        if a not in cache:
            cache[a] = mu_on_line(N, a, q_lo, q_hi, sp)
        return cache[a]

    # spot-check the AP sieve against trial division
    spot_ok = True
    for a in (1, 101, 11 * 103, 13 * 43 * 107):
        ln = line(a)
        for t in (0, 1, 7, 500, nq - 1):
            if ln[t] != mu_trial(N - a * (q_lo + t), sp):
                spot_ok = False
    checks["B2_mu_AP_sieve_matches_trial_division"] = spot_ok

    def disp(A: list) -> dict:
        lines = [line(a) for a in A]
        S2 = 0
        diag = 0
        for t in range(nq):
            s = 0
            for ln in lines:
                v = ln[t]
                s += v
                diag += v * v
            S2 += s * s
        A2 = len(A) ** 2
        D = S2 / (nq * A2)
        Dg = diag / (nq * A2)
        return {"size": len(A), "D": fl(D), "Diag": fl(Dg),
                "offdiag_over_diag": fl((D - Dg) / Dg), "size_times_D": fl(len(A) * D)}

    # marked primes must not divide N (LWW / Xu: P_i = {p : p not dividing N})
    big = [p for p in plist if p >= 101 and N % p][:128]
    single_band = []
    for size in (1, 2, 4, 8, 16, 32, 64, 128):
        A = [1] if size == 1 else big[:size]
        single_band.append(disp(A))
    band11 = [p for p in plist if p >= 11 and N % p][:8]
    s2 = [x * y for x in band11 for y in big[:8]]
    b_x = band11[:4]
    b_y = [p for p in plist if p >= 41 and N % p][:4]
    s3 = [x * y * z for x in b_x for y in b_y for z in big[:4]]
    checks["B2_band_primes_coprime_to_N"] = all(N % p for p in big + band11 + b_y)
    two_band = disp(s2)
    three_band = disp(s3)
    # dilation lift: S(q) = sum_{l in L} mu(l (N - q)) mu(l), L = 64 primes >= 101
    base = line(1)
    S2 = 0
    for t in range(nq):
        n = N - (q_lo + t)
        mval = base[t]
        cnt = sum(1 for l in big[:64] if n % l != 0)
        s = mval * cnt
        S2 += s * s
    dil_D = S2 / (nq * 64 * 64)
    res = {
        "N": N, "q_range": [q_lo, q_hi],
        "single_band_primes_ge_101": single_band,
        "two_band_8x8": two_band,
        "three_band_4x4x4": three_band,
        "dilation_lift_64": {"D": fl(dil_D), "D_over_D_a1": fl(dil_D / single_band[0]["D"])},
    }
    xs = [math.log(r["size"]) for r in single_band[1:]]
    ys = [math.log(r["D"]) for r in single_band[1:]]
    res["loglog_slope_D_vs_size_single_band"] = round(lsq_slope(xs, ys), 4)
    checks["B2_genuine_cofactor_cancellation_slope<-0.8"] = res["loglog_slope_D_vs_size_single_band"] < -0.8
    checks["B2_dilation_lift_no_cancellation_(ratio>0.9)"] = dil_D / single_band[0]["D"] > 0.9
    return res


# ---------------------------------------------------------------------------
# B3: multiplicative energy of the semiprime part of {N - p}
# ---------------------------------------------------------------------------
def spf_sieve(n: int) -> list:
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for k in range(i * i, n + 1, i):
                if spf[k] == k:
                    spf[k] = i
    return spf


def big_omega(n: int, spf: list) -> int:
    c = 0
    while n > 1:
        n //= spf[n]
        c += 1
    return c


def energy_experiment(checks: dict) -> dict:
    Nmax = 40_000
    spf = spf_sieve(Nmax)
    out = []
    cap_ok = True
    for N in (10_000, 20_000, 40_000):
        primes = [p for p in range(2, N) if spf[p] == p]
        S = [N - p for p in primes if N - p > 1]
        om = [big_omega(s, spf) for s in S]
        S1 = [s for s, o in zip(S, om) if o == 1]
        S2 = [s for s, o in zip(S, om) if o == 2]
        cnt = {}
        for x in S2:
            for y in S2:
                t = x * y
                cnt[t] = cnt.get(t, 0) + 1
        E = sum(v * v for v in cnt.values())
        n2 = len(S2)
        ok = (2 * n2 * n2 - n2 <= E <= 6 * n2 * n2)
        cap_ok = cap_ok and ok
        out.append({"N": N, "shifted_primes": len(S), "N_minus_p_prime(R_ordered)": len(S1),
                    "N_minus_p_semiprime": n2, "E_mult": E, "E_over_n2sq": fl(E / (n2 * n2)),
                    "cap_2n^2-n<=E<=6n^2": ok})
    # unique factorisation: |P.P| = |P|(|P|+1)/2 for P = primes < 10^4
    P = [p for p in range(2, 10_000) if spf[p] == p]
    prodset = {x * y for i, x in enumerate(P) for y in P[i:]}
    uf_ok = len(prodset) == len(P) * (len(P) + 1) // 2
    checks["B3_energy_cap_all_N"] = cap_ok
    checks["B3_unique_factorisation_|PP|=|P|(|P|+1)/2"] = uf_ok
    return {"rows": out, "primes_below_1e4": len(P), "PP_size": len(prodset), "PP_formula_holds": uf_ok}


# ---------------------------------------------------------------------------
def main() -> None:
    checks = {}
    results = {"meta": {
        "wave": "C1-3", "author": "nap",
        "script": "scripts/exp_c1_3.py",
        "prng": "SplitMix64 seeds 0xC13A2 (A2), 0xC13A4 (A2b), 0xC13A3 (A3)",
        "B_MOD": "2^127-1",
    }}

    # A1
    regress = {
        (0.01, 3.0): "10387844769002", (0.05, 3.0): "17744405204688", (1.0, 3.0): "296877149755116468",
        (0.01, 2.001): "7365322096325", (0.05, 2.001): "12580589805220", (1.0, 2.001): "210326933265371025",
    }
    mus = (1, 2, 3, 5, 10, 100, 1000, 10 ** 6, None)
    a1 = []
    for arc_q in (3.0, 2.001):
        for eps in (0.01, 0.05, 1.0):
            prev = None
            mono = True
            for mu in mus:
                row = chain(eps, arc_q, mu)
                a1.append(row)
                v = int(row["C_tot_int"])
                if prev is not None and v > prev:
                    mono = False
                prev = v
                if mu == 1:
                    checks[f"A1_regress_S24_3_eps{eps}_arcQ{arc_q}"] = row["C_tot_int"] == regress[(eps, arc_q)]
            checks[f"A1_monotone_in_mu_eps{eps}_arcQ{arc_q}"] = mono
    results["A1_exponent_chain"] = a1
    c0_ref = chain(0.01, 2.001, None)["C0"]
    results["A1_pigeonhole_floor"] = [floor_chain(0.01, c0_ref), floor_chain(0.01, 1.0),
                                      floor_chain(0.05, c0_ref), floor_chain(1.0, c0_ref)]
    lim = chain(0.01, 2.001, None)
    flo = floor_chain(0.01, c0_ref)
    checks["A1_maxload_within_1pct_of_floor_eps0.01"] = int(lim["C_tot_int"]) <= 1.01 * flo["C_tot_floor"] + 1
    checks["A1_floor_C0eq1_exceeds_1e6"] = results["A1_pigeonhole_floor"][1]["C_tot_floor"] > 1e6
    # sensitivity to a hypothetical mixed (h,q) sub-box loss L^{O(mu K j)} in Lemma B:
    # it only raises the additive constant A_line, never gamma
    Kj = 20 * 0.499
    sens = [chain(0.01, 2.001, None, extra_line=2.0 * Kj),
            chain(0.01, 2.001, 100, extra_line=100.0 * Kj),
            chain(0.01, 2.001, 10, extra_line=10.0 * Kj),
            chain(0.01, 3.0, 100, extra_line=100.0 * Kj)]
    results["A1_sensitivity_mixed_box_loss"] = sens
    checks["A1_sensitivity_gamma_unchanged_and_Ctot_lt_1e10"] = all(
        int(r["C_tot_int"]) < 10 ** 10 and r["gamma_asymptotic"] < 2.12 for r in sens)

    # A2/A3
    s_small = prime_sieve(20_000)
    plist_small = primes_from_sieve(s_small)
    results["A2_maxload"] = maxload_experiment(plist_small, SplitMix64(0xC13A2), checks)
    isp = prime_sieve(2_000_000)
    results["A2b_line"] = line_experiment(isp, SplitMix64(0xC13A4), checks)
    results["A3_pair_union"] = pair_union_experiment(plist_small, SplitMix64(0xC13A3), checks)

    # B1
    results["B1_label_lifts"] = label_lift_experiment(isp, checks)

    # B2
    plist_mid = primes_from_sieve(prime_sieve(40_000))
    results["B2_dispersion"] = dispersion_experiment(plist_mid, checks)

    # B3
    results["B3_hybrid_energy"] = energy_experiment(checks)

    results["checks"] = dict(sorted(checks.items()))
    results["violations"] = sum(1 for v in checks.values() if not v)

    here = os.path.dirname(os.path.abspath(__file__))
    out_dir = os.path.join(os.path.dirname(here), "results")
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, "c1_3_results.json")
    blob = (json.dumps(results, sort_keys=True, indent=1, ensure_ascii=False) + "\n").encode("utf-8")
    with open(path, "wb") as fh:
        fh.write(blob)
    print("checks:", len(checks), "violations:", results["violations"])
    for k, v in sorted(checks.items()):
        if not v:
            print("  FAIL", k)
    print("sha256:", hashlib.sha256(blob).hexdigest())


if __name__ == "__main__":
    main()
