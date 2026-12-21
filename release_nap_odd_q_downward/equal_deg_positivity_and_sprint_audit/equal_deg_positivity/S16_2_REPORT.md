# Wave S16-2: Standalone Lean 4.36.0 Formalization of Chen §19 / Appendix A `22/125 > 1/6` Positivity Core & Equal-Degree Algebraic Patches

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s16/s16_2_chen_positivity_lean4`
- **Primary mathematical source:** Sihan Chen, *Critical polynomials and factorization patterns*, `hexagon:2612.01695v1` (posted Dec 13, 2026; **strictly `hexagon:` ID, NOT `arXiv:`**; unreviewed, primarily AI-generated `v1` only — `"Human understanding: no parts"`). Cross-checked against Wave `S15-1` (`S15_1_REPORT.md`).
- **Toolchain & Mathlib:** `leanprover/lean4:v4.36.0`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pure Mathlib, zero RH/GRH imports). Note: classic RH and Dirichlet GRH are proved (Alpöge Nov 2026, Lean FRO verified; journal peer review pending), though this package imports neither.
- **Verification Verdict:** **`VERIFIED_CHEN_POS_LEAN4`** — `29/29` `.lean` files (`28` submodules + root `ChenPos.lean`), **`3,138` total lines**, **max `159` lines/file** (`<= 160` cap), **`0` errors, `0` warnings**, **`127/127` public theorems/lemmas** checked via `#print axioms` in `lean/AXIOMS_LOG.txt`, strictly depending on **`{propext, Classical.choice, Quot.sound}`** (`0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).

---

## 1. Honest Scope Boundary: Lean-Verified Core vs. Assumed Analytic Inputs

This artifact is a **standalone Lean 4.36.0 certificate** for the combinatorial pattern identities, calculus/transcendental enclosures, exact rational and kernel-`decide` positivity certification, and equal-degree `F_q[T]` algebraic patch lemmas (`[EQ-PATCH-1, 3]`) underlying Chen `hexagon:2612.01695v1` §19 / Appendix A. **It does NOT formalize the analytic Part II theorems of `hexagon:2612.01695v1`.**

### 1.1 100% Lean-Verified from Scratch (Zero Custom Axioms, Zero `native_decide`)

| Area | Lean-Verified Content |
|---|---|
| `§19.1`–`19.3` Pattern Identities (finite `Finset` / `ℚ` weights, unweakened) | `p = (1 - μ) ∑'_{s ≤ 1/2} μ(S)(1/2 - s)` (incl. `s = 1/2` boundary ties, odd `k ≥ 3`, even `k`, `k = 1`); `μ T = -T`; `p - Z = ∑'_{s ≤ 1/2} μ(S)(c - s) + (1 - 2c) T`; `Q + 2 D_4 = p` for `min ≥ b_0` (incl. 4-part boundary); `W_H(Y \ U) ≥ 0` and `W_H = 1` when `min Y ≥ d_Y'`; `W(Y) ≥ 0`, exact expansion, support `≤ 2H + l`, and exact coefficient `μ(U)(c - m(U))` on `m(U) ≤ l`. |
| Transcendental & Calculus Enclosures over `ℝ` | General `N`-term `atanh` calculus proof (`monotoneOn_of_deriv_nonneg`) for `Real.log v` on `[1, 2]` (`log_atanh_bounds`, `log_1_2_bounds`), yielding `693147/1000000 < Real.log 2 < 693148/1000000` (`N = 6`); `Real.exp 1 < 2718282/1000000` (from Mathlib `Real.exp_one_lt_d9`); `16(1 - log 2)^2 < 151/100`; `omega0_aux_lt`: `∀ u ≥ 2, (1 + log(u - 1))/u < 568/1000` plus `omega0_ind_step`; pure-`ℕ` kernel-verified `checkLog12Hi4` (`N = 4`). |
| Selberg Sieve `G_0` / `M_0` over `ℝ` | Exact algebraic identities `selberg_weight_eq` (`w(N)/(1-w(N)) = 1/(N-2)` for `N ≥ 3`) and `selberg_euler_factor`; `1 - log(5/2) > 0`; `G_0(5/2) > 1709/1000`; `G_0` monotone & positive on `(0, ∞)`; `M_0 = 1/G_0` antitone on `(0, ∞)`; `M_0(3/2) < 73/100`; pure-`ℕ` kernel-verified `checkM0` soundness theorem `M0_le_of_check`. |
| `§19.2` Small-Marks Bound | `D_4 < 24/100000`, `W_Q < 2061/100`, `W_real ≤ W_Q` (linked to real `Real.exp 1`), `2 D_4 W_real < 11/1000`, and `small_marks_safety`. |
| `§19.3` All `317` Active / `257` Retained Rectangles | Exact `ℚ` definitions & integer-scaled pure-`ℕ` kernel `decide` soundness (`rectSafeQ_of_check`, `rectTermQ_le_of_check`, `groupSumQ_le_of_check`). Checks all `8` Rule-4 pairs (`800i + 500j ≥ 60001`), all `317` active pairs (`rectSafeQ`), all `257` retained counts (`0 + 4 + 56 + 90 + 107 = 257`), and all 5 group bounds summing to `≤ 2501/10000 < 251/1000`. |
| Appendix A Ramp `w(t)` & FTC Integrals | Exact params (`etaA = 9/4`, `DrampA = -729/800000`, `H1A = 41687/4000000`) & safety inequalities; `wRamp_supp`, `wRamp_eq_on_BC`, `wRamp_nonneg`; explicit `C¹` piecewise-cubic antiderivative `wAnti` with `hasDerivAt_wAnti`; FTC proof `wRamp_integral_total` (`= 41687/4000000`) and tail bound `wRamp_tail_le_H2` (`∀ x ∈ [B, C]`). |
| Appendix A `I_0^*..I_3^*` & Strip Bound | Kernel-`decide` pure-`ℕ` `M_0` and `log` certificates linked directly to true real `M0` and `Real.log`: `I_0^*` (7 `M_0` certs, `< 2861/1000`), `I_1^*` (70 `M_0` certs, `< 6027/1000`), `I_2^*` (30 `M_0` certs + 5 `log` certs, `< 3077/1000`), `I_3^*` (1 `M_0` cert + 1 `log` cert + `agm_const_lt` + `M0_three_halves_lt` + `ln2_hi_lt`, `< 5560/1000`). Proves `I_0^* + I_1^* + I_2^* + I_3^* < 18` and `stripBoundReal < 15/100`. |
| Master Closure (`§19.4`) | `1 - 2(11/1000 + 251/1000 + 15/100) = 22/125 > 1/6`; `master_positivity_core` linking real `low`, `mid`, `strip` bounds; `master_positivity_of_budgets` wrapper accepting Part II analytic error budgets as explicit hypotheses. |
| Equal-Degree `F_q[T]` Patches (`[EQ-PATCH-1, 3]`) | Over ANY odd finite field `K` (`Fintype K`, `CharP K p`, `p ≠ 2`), for `λ ≠ 0` and monic `X, Y : K[X]` of degree `n` with `X + C λ * Y = F`: `λ = -1 ⇒ F = 0 ∨ deg F < n`; `λ ≠ -1 ⇒ deg F = n ∧ leadingCoeff F = 1 + λ` (hence `F ≠ 0` and `deg F < n` is empty); unique `p`-th root scaling `∃! μ : K, μ^p = λ⁻¹` with explicit formula; diagonal `X = Y` has `0` solutions for `λ = -1, F ≠ 0` and at most `1` solution `X = C (1 + λ)⁻¹ * F` for `λ ≠ -1`; affine row parameterization preserves monicity of both `A` and `C`, exact `K ≡ -λ⁻¹ E' D F / J (mod E)`, Wronskian Frobenius inverse, and two-row cross identity. |

### 1.2 Explicitly NOT Formalized Here (Analytic Hypotheses / External Context)

- **Chen Part II analytic theorems (`hexagon:2612.01695v1`):** Function-field RH / Hayes character estimates, Weil 1948, Cartier–Hankel / Balog–Ruzsa estimates, and Rules 1–4 main error bounds (and `S8-2`/`S15-1` minor writeup fixes `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-5]`, `[NOTE-8]`). In `MasterClosure.master_positivity_of_budgets`, these appear strictly as explicit hypotheses `hL : lowErr ≤ 2 * D4ub * WubReal`, `hM : midErr ≤ midTotalQ`, `hS : stripErr ≤ stripBoundReal`.
- **Buchstab `ω₀` DDE induction & continuous-to-discrete Riemann upper majorization:** `omega0_aux_lt` and `omega0_ind_step` prove the elementary envelope inequality `(1 + log(u - 1))/u < 568/1000`, not the DDE definition/solution of `ω₀(u)` itself; similarly, `AppStripDefs` defines the certified finite upper Riemann sums `I0Real..I3Real` (and `MidRectDefs` defines the discrete `0.01 × 0.01` rectangle upper terms `rectTermQ`), without formalizing the monotonicity proof that the underlying continuous 2D integrals are bounded by those upper sums.
- **`[EQ-PATCH-2]` and `[EQ-PATCH-4]`:** Analytic transfer of `§15.1` (`lem:row-third-origin` top-digit handling) and `§§11–18` degree/leading-coefficient hooks remain in `S15_1_REPORT.md` (not formalized in Lean here).

---

## 2. Exact Certified Numerical Results

| Component | Lean Theorem | Exact / Kernel-Certified Bound | Target Margin |
|---|---|---|---|
| `ln 2` (`N = 6`) | `ln2_lo_gt`, `ln2_hi_lt` | `693147/1000000 < log 2 < 693148/1000000` | Verified |
| `e` | `exp_one_lt` | `exp 1 < 2718282/1000000` | Verified |
| `ω₀` envelope (`u ≥ 2`) | `omega0_aux_lt` | `(1 + log(u - 1))/u < 568/1000` | `< 0.568` |
| `16(1 - log 2)^2` | `agm_const_lt` | `< 151/100` | `< 1.51` |
| `G_0(5/2)`, `M_0(3/2)` | `G0_five_halves_gt`, `M0_three_halves_lt` | `G_0(5/2) > 1709/1000`, `M_0(3/2) < 73/100` | `< 0.73` |
| `§19.2` `D_4`, `W`, `2 D_4 W` | `D4ub_lt`, `WubQ_lt`, `low_ub_real_lt` | `< 24/100000`, `< 2061/100`, `< 11/1000` | `< 0.011` |
| `§19.3` Group 1 (`i = 24..28`) | `midGroup1_exact_le` | `15` active, `0` ret, `sumU = 0 ≤ 0` | `≤ 0` |
| `§19.3` Group 2 (`i = 29..33`) | `midGroup2_exact_le` | `40` active, `4` ret, `sumU = 5820271 ≤ 5900000` | `≤ 59/10000` |
| `§19.3` Group 3 (`i = 34..38`) | `midGroup3_exact_le` | `65` active, `56` ret, `sumU = 56842362 ≤ 56900000` | `≤ 569/10000` |
| `§19.3` Group 4 (`i = 39..43`) | `midGroup4_exact_le` | `90` active, `90` ret, `sumU = 61696373 ≤ 61700000` | `≤ 617/10000` |
| `§19.3` Group 5 (`i = 44..48`) | `midGroup5_exact_le` | `107` active, `107` ret, `sumU = 125504604 ≤ 125600000` | `≤ 157/1250` |
| `§19.3` Total (`317` act, `257` ret, `8` Rule-4) | `midTotalQ_le_2501`, `midTotalQ_lt` | `≤ 2501/10000 < 251/1000` | `< 0.251` |
| App A `H_1` integral | `wRamp_integral_total` | `= 41687/4000000` | Exact |
| App A `I_0^*` (7 certs) | `I0Real_lt` | `< 2861/1000` | `< 2.861` |
| App A `I_1^*` (70 certs) | `I1Real_lt` | `< 6027/1000` | `< 6.027` |
| App A `I_2^*` (30 + 5 certs) | `I2Real_lt` | `< 3077/1000` | `< 3.077` |
| App A `I_3^*` (1 + 1 cert) | `I3Real_lt` | `< 5560/1000` | `< 5.560` |
| App A `∑ I_k^*`, strip | `sum_I_lt_18`, `stripBoundReal_lt` | `< 18`, `< 15/100` | `< 0.15` |
| **Master closure** | `master_closure_eq`, `master_closure_gt_one_sixth`, `master_positivity_core` | `1 - 2(11/1000 + 251/1000 + 15/100) = 22/125 > 1/6` | **`0.176 > 1/6`** |

Note on `§19.3` sum: `0 + 5820271 + 56842362 + 61696373 + 125504604 = 249863610` (i.e. `0.249863610`, matching Wave `S15-1`'s unrounded Python `Fraction` value `0.24986348` with `1.3 × 10^-7` rigorous integer-ceiling slack).

---

## 3. Complete Module Map (`29` `.lean` Files, `3,138` Lines, Max `159` L/File)

| Module | Lines | Public Thms | Purpose |
|---|---:|---:|---|
| `ChenPos/PatternCore.lean` | 146 | 7 | `muFin`, `halfWeight`, `mass`, complement & Möbius sums |
| `ChenPos/PatternSmall.lean` | 121 | 1 | `Q_plus_two_D4_eq_p` (`b_0 > 1/5`, incl. 4-part ties) |
| `ChenPos/PatternWH.lean` | 122 | 5 | `p_eq_one_sub_mu_mul`, `mu_mul_T_eq_neg_T`, `p_sub_Z_eq`, `WH_nonneg`, `WH_eq_one_of_min_ge` |
| `ChenPos/PatternUnion.lean` | 132 | 1 | Inclusion-exclusion `sum_union_muFin` |
| `ChenPos/PatternW.lean` | 159 | 5 | `W_nonneg`, `Afun_sq_expand`, `W_expand`, `W_supp_le`, `W_coeff_eq_mu_c_sub` |
| `ChenPos/LogBounds.lean` | 158 | 4 | `N`-term `atanh` calculus bounds for `Real.log`; `ln2_lo_gt`, `ln2_hi_lt` |
| `ChenPos/LogAux.lean` | 89 | 8 | `exp_one_lt`, `agm_const_lt`, `omega0_ind_step`, `log_scaled_bounds`, `omega0_aux_lt` |
| `ChenPos/SelbergG0.lean` | 149 | 9 | Selberg weight/Euler identities, real `G_0`/`M_0` monotonicity & bounds |
| `ChenPos/SmallMarks.lean` | 69 | 6 | `§19.2` `D4ub_lt`, `WubQ_lt`, `low_ub_lt`, `WubReal_le_WubQ`, `low_ub_real_lt`, safety |
| `ChenPos/MidRectDefs.lean` | 150 | 4 | Exact `ℚ` & integer-scaled definitions for `§19.3` rectangles + bridges |
| `ChenPos/MidRectSound.lean` | 149 | 3 | Soundness: `rectSafeQ_of_check`, `rectTermQ_le_of_check`, `groupSumQ_le_of_check` |
| `ChenPos/MidGroup1.lean` | 46 | 5 | `i = 24..28` (`15` active, `0` ret, `≤ 0`) |
| `ChenPos/MidGroup2.lean` | 52 | 5 | `i = 29..33` (`40` active, `4` ret, `≤ 59/10000`) |
| `ChenPos/MidGroup3.lean` | 59 | 5 | `i = 34..38` (`65` active, `56` ret, `≤ 569/10000`) |
| `ChenPos/MidGroup4.lean` | 65 | 5 | `i = 39..43` (`90` active, `90` ret, `≤ 617/10000`) |
| `ChenPos/MidGroup5.lean` | 69 | 5 | `i = 44..48` (`107` active, `107` ret, `≤ 157/1250`) |
| `ChenPos/MidTotal.lean` | 71 | 6 | `257` retained, `317` active, `8` Rule-4, `mid_all_active_safe`, `midTotalQ_lt` |
| `ChenPos/RampDefs.lean` | 159 | 5 | App A params, safety, `wRamp_supp`, `wRamp_eq_on_BC`, `wRamp_nonneg` |
| `ChenPos/RampIntegral.lean` | 158 | 4 | `C¹` antiderivative `wAnti`, FTC `wRamp_integral_total`, `wRamp_tail_le_H2` |
| `ChenPos/AppStripCheck.lean` | 147 | 2 | Pure-`ℕ` kernel-checkable `log12Hi4_le_of_check`, `M0_le_of_check` |
| `ChenPos/AppStripDefs.lean` | 76 | 0 | Real `UReal`, `H2Real`, `TReal`, `J1Real`, `J2Real`, `LReal`, `I0Real..I3Real`, `stripBoundReal` |
| `ChenPos/AppStripI0.lean` | 80 | 3 | `I_0^*`: `7` kernel-checked `M_0` certs, `I0Real_lt` |
| `ChenPos/AppStripI1.lean` | 156 | 2 | `I_1^*`: `70` kernel-checked `M_0` certs, `I1Real_lt` |
| `ChenPos/AppStripI2.lean` | 158 | 3 | `I_2^*`: `30` `M_0` + `5` `log` kernel-checked certs, `I2Real_lt` |
| `ChenPos/AppStripI3.lean` | 66 | 5 | `I_3^*`: `I3Real_lt`, `sum_I_lt_18`, `stripBoundReal_lt` |
| `ChenPos/MasterClosure.lean` | 49 | 4 | `master_closure_eq`, `master_closure_gt_one_sixth`, `master_positivity_core`, `master_positivity_of_budgets` |
| `ChenPos/EqualDegCore.lean` | 121 | 9 | `[EQ-PATCH-1, 3]` degree/lc targets, unique `p`-th root, diagonal `X = Y` bounds |
| `ChenPos/EqualDegRow.lean` | 127 | 6 | Equal-degree row relation, monicity of `A`/`C`, `K mod E`, Wronskian & two-row cross |
| `ChenPos.lean` | 35 | 0 | Root aggregator importing all `28` submodules |

---

## 4. Build, Axiom & Hygiene Verification

- **Sequential build note:** On Windows, parallel `lean.exe` workers spawned by bare `lake build` can exhaust `mmap` (`failed to read file '...olean.private'`); building modules sequentially in topological order passes cleanly with `0` errors and `0` warnings.
- **Fresh build verification:** All `13` modules affected by final fixes (`LogBounds` through `ChenPos`, plus `RampIntegral`) rebuilt via `lake build` with `0` errors and `0` warnings (`5868` jobs completed for root `ChenPos`). All remaining `16` submodules were re-checked via `lake env lean` with `exit 0` and `0` warnings (`CHECKED_16_FILES_OUT_COUNT=0`).
- **Axiom log (`lean/AXIOMS_LOG.txt`):** Generated via `lake env lean` running `#print axioms` on every one of the `127` public theorems/lemmas (`127/127` parsed, exit code `0`). Distinct axioms: `['Classical.choice', 'Quot.sound', 'propext']` (`Classical.choice`: `98`, `Quot.sound`: `98`, `propext`: `109`; pure `decide`/algebraic lemmas use zero axioms). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
- **Static & encoding audit:** All `29` `.lean` files are UTF-8 without BOM, LF line endings, zero control characters, zero forbidden tokens in stripped code, and `<= 159` lines/file. Zero files outside `tracks/fq_odd_sprint/wave_s16/s16_2_chen_positivity_lean4/` were modified.
