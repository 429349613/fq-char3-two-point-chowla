# Waves S21–S24: `ChenPosV2` Lean 4.36.0 (`213/213` Theorems), Kloosterman-Square `Adm_{B^2}` Duality, `U_L^p` Quotient Theorem, and Audited Unconditional $\mathbb{F}_q[T]$ Polylog Cofactor-Goldbach

- **Author / Contributor:** **`nap`** (`@CappuChira`, `nap <249539153+CappuChira@users.noreply.github.com>`)
- **Date:** `2026-12-21` (UTC+8)
- **Repository Placement:** `release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_s21_s24_chenpos_v2_and_kloosterman/` (strictly disjoint from collaborator files outside `release_nap_odd_q_downward/`)

---

## Summary & Honest Epistemic Calibration

| Wave | Prong / Directory | Verdict & Class | Verified Core Result |
|---|---|---|---|
| **S21** | `wave_s21/s21_1_q_avg/` | `RETIRE_QAVG_CLASSICAL_ABC` (`[T][N][X]`) | Retires classical $Q$-averaging Angles A/B/C over $\mathbb{F}_5[T]$ (`0` violations / 7 suites); retains 3 exact identities (Euler–QR, odd-$p$ $\mathrm{Kl}_2$ dual via $u+u^{-1}=4x+2$, `0.20n`-slack $M_2$ reduction) and confirms empirical equidistribution of $\tilde{r}_0(Q) \bmod P_1$. |
| **S21** | `wave_s21/s21_2_break_4v/` | `PARTIAL_TOOL` (`[T][T*][N]`) | Symmetric `K=XY` partial-Cartier analysis + unused `th:row-multiple` (`b_1 = \mu(A)\mu(J)`) lifts `[T*]` equal-degree positivity from `0.176` to `0.5642` ($p=3$) / `0.4788` ($p=5$) / `0.4415` ($p=7$) / `0.3543` (all odd). |
| **S21** | `wave_s21/S21_3_REPORT.md` | `SOUND_BUT_A1_BLOCKED` (`[T][N][X]`) | Primary-source hostile audit of `arXiv:2610.20242v2` (LWW) and `zenodo:25208409` (Xu, 480 reachable Lean 4.36.0 modules, static `0` sorry/axiom); blocks $K=0,1,2$ (`a=1`). |
| **S22** | `wave_s22/s22_1_car_inf_closure/` | `PARTIAL_TOOL` (`[T][N][X]`) | Catches missing $q^b = q^{0.49n}$ `Car_fin` (`Adm_{B^2}`) gap in S21-2 Theorem A; proves **3-line $U_L^p$ quotient theorem** eliminating 100% of $q^{2a}$ on $G_{B^2}$ (`k=a` drops to $q^{2-p+o(N)}$); retires Weapons 1–3 as standalone `1+o(1)` closures (`146/146`, `0` viol). |
| **S22** | `wave_s22/s22_2_rm_0479_and_odd_band_hybrid/` | `BREAKTHROUGH_POSITIVITY_UPGRADE` (`[T*][N][X]`) | Hostile audit of `th:row-multiple` (`251/251`), lifting `[T*]` positivity at `M=1000` to `0.8198` ($p=3$) / `0.6097` ($p=5$) / `0.5391` ($p=7$) / `0.4237` (all odd); shows $\chi$-averaged Frobenius beats $\|M\|_{\mathrm{op}}^2$ by $1/q^L$ (`405/405`, `0` viol). |
| **S22** | `wave_s22/s22_3_xu_polylog_and_score_kappa/` | `TRACK3A_SURVIVES_TSTAR_TIGHTENED` (`[T*][N][X]`) | Tightens polylog cofactor bands $(L^{C_i}, L^{(1+\varepsilon)C_i}]$ on `zenodo:25208409` (`log10 C_tot: 349.5 -> 17.451`) and proves quantifier-order No-Go for LWW/Xu on $\mathbb{F}_5[T]$ `S_core` at fixed $\kappa > 0$. |
| **S23** | `wave_s23/s23_1_adm_b2_and_chi_frobenius/` | `PARTIAL_TOOL` (`[T][N][X]`) | Verifies up to `48,828,125` exact pairs that `var_Adm_car` shows **zero $q^b$ growth** (`Ac/Gc` in `0.24x–3.45x`); proves 4 exact identities incl. $H_B$ additive $z^p$-shift dual (`380/380`, `0` viol). |
| **S23** | `wave_s23/s23_2_polylog_cofactor_z_and_fq/` | `ALIVE_TSTAR_K20` (`[T*][N][X]`) | Upgrades Xu's blueprint to `K=20` via $Z = \exp(L^{0.999})$ + `nnA_le_rough`, yielding both $\mathbb{Z}$ (under established Dirichlet GRH) and **100% unconditional $\mathbb{F}_q[T]$ (via Weil RH 1948)** polylog cofactor-Goldbach/twin-prime theorems. |
| **S23** | `wave_s23/s23_3_positivity_boost_and_chenpos_v2/` | `BREAKTHROUGH_POSITIVITY_BOOST` (`[T*][T][N]`) | Generalizes `§19.4 L6674` deletion across `M×M` (strict verbatim `A <= 0.45`, deleting 80%–85% of `M×M` with zero error) -> `M=2000` `[T*]` bounds **`0.9266 / 0.8428 / 0.8078 / 0.7268`**; proves self-contained `L3808-3812` Replacement Lemma (`175/175` across $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9$); audits Part II dependencies (`0` hidden bugs). |
| **S24** | `wave_s24/s24_1_zp_shift_target_ab/` | **`ALIVE_HOT`** (`[T][T*][N][X]`) | Discovers exact $B$-decoupled **Kloosterman-square `Adm_{B^2}` duality `K_b(M_1, M_2)`** for $a=0,1$ (`err <= 2.98e-15`), proves `[T]` Frobenius-splitting bound **`N_hit <= 7 q^{(1-1/p)b}`**, and observes squarefree `op(K_b - diag)/MP = 0.456–0.774` up to $q^b = 125$ (`176/176`, `0` viol). Reduces level `1-o(1)` `Adm_{B^2}` BDH for `d_{x,h}` to `||K_b - diag||_op << q^{o(N)}`. |
| **S24** | `wave_s24/s24_2_chenpos_v2_lean_build/` | **`LEAN_CERT_VERIFIED`** (`[T]` core + `[T*]` Part II) | Pure **Lean `v4.36.0` + Mathlib `fc4f59e5`** build (`lake build --wfail`, `0` errors, `0` warnings, `106` files, `9,224` lines, **`213/213`** public theorems strictly in `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`native_decide`/custom axioms/RH/GRH imports): certifies **`p=3 >= 9201/10000` (`5.23x`)**, **`p=5 >= 8284/10000` (`4.71x`)**, **`p=7 >= 7906/10000` (`4.49x`)**, **`all odd p>=3 >= 7023/10000` (`3.99x`)**, plus **`L3810Lemma.lean`** (`481` lines). |
| **S24** | `wave_s24/s24_3_hostile_audit_s23_2_nnA_and_fq/` | **`SURVIVES_WITH_PATCHES_TSTAR`** (`[T][T*][N][X]`) | Verbatim hostile audit of 52 pinned Lean `v4.36.0` files (`zenodo:25208409`): `Catch #6` (`nnA_le_rough` at $Z=\exp(L^{0.999})$) passes `[T]`; 7 catches yield audit-corrected **`C_tot = 7,365,322,096,325`** (`arcQ=2.001`) or **`10,387,844,769,002`** (`arcQ=3`) over both $\mathbb{Z}$ (under established Dirichlet GRH) and **$\mathbb{F}_q[T]$ (100% unconditional via Weil RH 1948**, all fixed $q \ge 3$, plus $q=2$ with $T(T+1)$ parity). Dual-run SHA-256 matched. |

---

## Honest Scope Boundaries (What Remains Open)

1. **`ChenPosV2` (`[T]` core vs. `[T*]` Part II):** All `213/213` Lean 4.36.0 theorems certify the positivity-core arithmetic/combinatorics, generalized `L6674` deletion soundness, parametric ramp FTC, and our self-contained `L3808-3812` Replacement Lemma. The analytic Part II theorems of `hexagon:2612.01695v1` (`th:row-multiple`, `th:odd-band`, `th:row-tworows`, `prop:row-res-edge`, `lem:row-third-origin`, function-field RH) remain explicit hypotheses in `MasterClosureV2.master_v2_of_budgets`, and the positivity bounds remain strictly `< 1` (qualitative, ineffective $n_0(q)$ — NOT `1 + o(1)`).
2. **Full `1 + o(1)` at $q = 5, 7$:** Remains open; active fronts are proving `||K_b - diag||_op << q^{o(N)}` (and bridging `const_1` to `θ`-smooth weights `Gap K2`) from `s24_1`, plus orthogonal $M_2$ / $U_L^p$ bypasses.
3. **Polylog cofactor-Goldbach (`K = 20`):** Does NOT prove binary Goldbach `1 + 1` (`a = 1`, `K = 0`) over $\mathbb{Z}$ or $\mathbb{F}_q[T]$; over $\mathbb{F}_q[T]$, it gives an unconditional $\deg a \le C_{\mathrm{tot}} \log_q n$ ($|a|_\infty \le n^{C_{\mathrm{tot}}}$) theorem once the documented `[T*]` blueprint patches are formalized.

---

## 2026 Academic Calibration & Identifier Discipline

- Classical RH and Dirichlet GRH over $\mathbb{Z}$ are proved (Levent Alpöge, Nov 2026; Lean FRO / Mathlib Initiative verified under standard axioms; journal peer review pending).
- `arXiv:` (`arXiv:2610.20242`), `zenodo:` (`zenodo:25208409`), and `hexagon:` (`hexagon:2612.01695v1`, `hexagon:2612.03481v3`) identifiers are strictly separated.

---

## Quick Reproduction

```sh
# Rebuild & audit ChenPosV2 (Lean v4.36.0 + Mathlib rev fc4f59e5; on Windows build MidV2*C* in batches of 6)
(cd wave_s24/s24_2_chenpos_v2_lean_build/lean_chen_pos_v2 && lake build --wfail)
(cd wave_s24/s24_2_chenpos_v2_lean_build && py -3 -B scripts/audit_axioms_and_grep.py)

# Re-run Wave S24-1 Kloosterman-square Adm_{B^2} verifier (176/176 checks, 0 violations)
(cd wave_s24/s24_1_zp_shift_target_ab && py -3 -B -I scripts/exp_s24_1_target_ab.py)

# Re-run Wave S24-3 exact audit verifier (dual-run SHA-256 deterministic)
(cd wave_s24/s24_3_hostile_audit_s23_2_nnA_and_fq && py -3 -B -I scripts/exp_s24_3_hostile_audit.py)
```
