module

public import OddTwin.Core.Basic
public import OddTwin.Core.CartierWronskian
public import OddTwin.Core.ConditionalSmoothingBox
public import OddTwin.Core.DoubleEmptyLongSieveMajorant
public import OddTwin.Core.DoubleEmptyProjectedGroupedTestOddChar
public import OddTwin.Core.HayesWeilRHAll
public import OddTwin.Core.MarkedGroupedPellet
public import OddTwin.Core.MarkedRepairedCompletion
public import OddTwin.Core.MarkedWronskianSharedBudget
public import OddTwin.Core.TwoCopyDerivativeExceptional
public import OddTwin.Certs.Prop23FixedShiftBridge

import all OddTwin.Core.CartierWronskian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# General Odd-Characteristic (`p ≥ 5`, Arbitrary `𝔽_{p^a}`, `slope`, `h`) Branch II Core Engine

Pure Mathlib 4.36 module generalizing the reusable core layers of Track 1 (`𝔽₅` fixed ray,
`slope = 1`, `h = 1`, `n = 100000K`) to arbitrary finite fields `F` of odd characteristic
`p ≥ 5`, arbitrary unit `slope : Fˣ`, arbitrary admissible shift `h : F[X]`, and arbitrary
`(u, v)` in the Branch II \ Branch I complement region.

## What is proved unconditionally in this module

1. **Section 1 — Exact Branch II \ Branch I linear-slack geometry**:
   - `BranchIIGapRegion p u v δ` (`0 ≤ u ≤ v`, `0 < δ ≤ 1/2`, `4v ≤ 1 + u - δ`,
     `(p - 1)(v - u) > 1 - u - v - δ`).
   - `branchII_gap_linear_slack`: proves `m = 1 - u - v ≥ (1 + 2δ)/3` (sharper:
     `3m ≥ 1 + 2δ + 5Δ`), `(p - 1)Δ > (1 - δ)/3`, `Δ > (1 - δ)/(3p - 8)`,
     `v ≤ (1 - δ)/3`, `v + 2u ≤ 1 - δ`, `u < v`, `u + v < 1` for every `p ≥ 5`.
   - `branchII_gap_degree_slack`: exact degree-level corollary for `(n, u, v : ℕ)`.
   - `branchII_gap_f5_fixed_ray_mem`: verifies `(4000, 25000, 100000)` lies in
     `BranchIIGapRegion 5 (1/25) (1/4) (1/25)`.

2. **Section 2 — General-`(F, slope, h)` `BranchIIRow`, `roughComparisonDensity`,
   slope/shift dichotomy, Bézout torsor, `AGL₁(F)` equivariance, and `𝔽₅` linear-shift orbit**:
   - `roughComparisonDensity F y h` equals `modelAvoid h (primeBand F 1 y)`, satisfies
     `1 / (y + 1)^12 ≤ V_y(h) ≤ 1` for `q ≥ 3`, and admits the exact prime-factor ratio
     `V_y(h) = (∏_{π ∣ h, deg π ≤ y} (q^d - 1)/(q^d - 2)) * V_y(1)` (giving `(4/3) * V_y(1)` for
     `h = X` over `𝔽₅`).
   - `GenBranchIIRow.shiftAnchor` / `rowCorrelation_shiftAnchor` / `norm_rowCorrelation_shiftAnchor`
     and uniqueness of anchor shift (`anchor_diff_torsor`).
   - `branchII_row_isEmpty_of_slope_ne_one_of_natDegree_lt`,
     `branchII_row_shift_leading_of_admissible`, `branchII_row_admissible_decomp`,
     and `branchII_row_zmod5_slope_cases` (explicit `(ZMod 5)ˣ` dichotomy).
   - `GenBranchIIRow.agl1` / `rowCorrelation_agl1` / `norm_rowCorrelation_agl1` for arbitrary
     `F`, `n`, `slope`, `h`, plus `f5_linear_shift_to_X` collapsing every linear shift
     `c₁ X + c₀` (`c₁ ≠ 0`) on `𝔽₅` (when `4 ∣ n`) to the canonical non-constant shift `h = X`.
   - `rough_coprime_of_shift_deg_le`: on any `y`-rough point with `deg h ≤ y` and `slope = 1`,
     `IsCoprime (A x) (C x)` holds automatically.

3. **Section 3 — General-`(F, p, slope, h)` same-`J` row geometry & unchanged-denominator
   `W₀`-slice invariance**:
   - `sameJ_slice_slots`: `numFrobSlots p (m - p*e) = numFrobSlots p m - e`.
   - `wronskian_mul_pow_pred`: `W(E * R^(p-1), C₀) = R^(p-2) * W(E, R * C₀)` in char `p ≥ 2`.
   - `wronskian_star_slice_eq`, `resultant_star_slice_eq`, `wronskian_star_Lpow_slice_eq`:
     exact `W₀`-slice Wronskian and resultant invariance for `B* = E * R^(p-1)` and
     `B*L = E * R^(p-1) * L^p` at `C(z₀) = C₀ + λ B* z₀^p`.
   - `sameJ_twoC_shift_eq_gen`, `sameJ_CRow_gen`, `sameJ_subslice_row_gen`,
     `sameJ_affine_slice_phase_gen`, `sameJ_active_outside_star_denominator`, and
     `general_shift_square_witness`.

4. **Section 4 — General-`(F, p)` rank-adapted `L¹` rough-majorant deweighting &
   `O_q(V_y(h) (1 + j)^6 q^{-η' j})` tail bound, wired to `Prop23FixedShiftBridge`**:
   - `rankLongSieveChartGen` uses `Chart F 0` so it applies to every `(n, u, v)` with `u + v < n`,
     every `slope : Fˣ`, every `h : F[X]`, and every finite field `F` with `q ≥ 3`.
   - `rankLongMajorantGen_bounds`: `r.rowRough ≤ maj` and `𝔼[maj] ≤ 3 * V_y(h) * (2b + 1)^12`
     whenever `46 * y ≤ n - u - v`, with explicit Bonferroni expansion and `L`-periodicity.
   - `rowRough_mean_le_three_half_V`, `gen_rank_adapted_l1_deweight`,
     `gen_rank_adapted_l1_bound_Vy`, `gen_rank_band_tail_decay`, `gen_rank_tail_sum_bound`,
     `gen_rank_rarity_base_pow`, and `gen_signed_deweighting_prop23_bridge`.

5. **Section 5 — General-`(F, p)` prime-square exponent, non-resonant top-digit count,
   tiny-factor tilted Euler tail, and active-prime collision-free Stepanov closure**:
   - `selected_square_exponent_gen`: `q^d * (q^(m - 3d + (d + ⌈3d/p⌉)) / q^m) = (q^⌊(p-3)d/p⌋)⁻¹`
     for all `p ≥ 4`, with `selected_square_exponent_strict_neg` (`-2s + ⌈3s/p⌉ ≤ -1` for all
     `p ≥ 5, s ≥ 1`), `selected_square_exponent_ge_p5`, and `selected_square_exponent_char3_obstruction`.
   - `nonresonant_top_digits_card_ge` (`≥ ⌊(p-1)T₁/p⌋` slots) and `selected_top_drop_card_nonresonant`.
   - `tiny_prime_tilted_euler_tail` and `tiny_prime_rankin_tail` (unconditional Rankin bound on
     `primeBand F 1 B`).
   - `sameJ_twoC_active_stepanov_closure`: unconditional end-to-end active-prime selection +
     `Prop23FixedShiftBridge.greedy_period_packing_exists` +
     `DoubleEmptyProjectedGroupedTestOddChar.grouped_completion_unconditional_stepanov` closure
     for all odd `p ≥ 5`, all `F`, all `slope`, all `h`, with zero `hLocal` hypothesis.
   - `hayes_prime_chart_lower_gen`: wires `OddTwin.HayesWeilRHAll.all_growing_prime_chart_lower`.

## What remains parameterized for full general-`(F, p ≥ 5, slope, h)` Prop 2.3

The full Prop 2.3 theorem additionally requires coupling these general engines with:
- the odd-char `p ≥ 5` Hankel rank-rarity producer (currently instantiated in `OddTwinP5Import`
  only for `ZMod 5`, `n = 100000K`, `slope = 1`, `h = 1`) giving `τ(j) ≤ C_τ q^{-2η' j}`;
- the global `§2.2` / `§3.3` variance-transfer and packet-energy closures for general `(F, p, h)`
  (which feed the `B`-smoothness, `W₀`-slice density, and `b(A, J)` bounds into Section 5);
- the second-copy collision probability average (beyond the deterministic `K₂.natDegree / (B + 1)`
  count proved here) and the quantitative cutoff schedule `y = κ n / log n`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; pure Mathlib 4.36.
-/

@[expose] public section

open Polynomial Finset UniqueFactorizationMonoid OddTwin
open scoped BigOperators Classical Polynomial
open OddTwin.CartierWronskian (wronskian wronskian_add_char_power monic_resultant_add_mul
  residueQuadraticChar)
open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots)
open OddTwin.MarkedRepairedCompletion (ScaledPowerRow)
open OddTwin.SameDLocalCompletion (PolyPeriodic periodMul residueChar_congr)
open OddTwin.FiniteSignedDifferencing (PeriodicWeight)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne cProd cProd_periodic cProd_norm_le_one
  cProd_split prefactor_norm_le_one weightLift norm_mul_bound_one)
open OddTwin.MarkedGroupedPellet (cProd_partition)
open OddTwin.MarkedWronskianSharedBudget (largeSimplePrimes repeatedHalfDegree
  smallDistinctDegree normalized_simple_large_degree_budget total_distinct_prime_degree_le_of_dvd)
open OddTwin.ConditionalSmoothingBox (mem_box_mul_iff)
open OddTwin.DoubleEmptySelectorTail (Chart)
open OddTwin.DoubleEmptyUnsharedPrime (primeBand mem_primeBand_iff primesAtDegree mem_primesAtDegree_iff)
open OddTwin.DoubleEmptyBoundedRoughCRT (offChartPrimes forbiddenCount localSurvival
  localSurvival_nonneg localSurvival_le_one localSurvival_pos)
open OddTwin.DoubleEmptyShortBlockProfile (modelAvoid)
open OddTwin.DoubleEmptyRoughCutoffGrowth (primeDegreeMass_le cutoffDensityFloor_inv_poly_le)
open OddTwin.DoubleEmptyDyadicRoughSieve (dyadicUpper dyadic_short_sieve relativeBlockTail)
open OddTwin.DoubleEmptyShortProductSieve (avoidMask)
open OddTwin.DoubleEmptyLiteralRoughDeweight (endpointResidueTest endpointResidueTest_periodic)
open OddTwin.DoubleEmptyLongSieveMajorant (longChartPrimes longRoughMajorant
  longRoughMajorant_expansion longRoughMajorant_eq_one LongChoice longChoices longModulusFactors
  longCoeff longResidueTest longChoice_support modelAvoid_ge_cutoffFloor)
open OddTwin.DoubleEmptyProjectedGroupedTestOddChar (grouped_completion_unconditional_stepanov)
open OddTwin.Certs.Prop23FixedShiftBridge (greedy_period_packing_exists
  rank_adapted_majorant_l1_deweight signed_deweighting_with_subset_weight
  prop23_cell_sum_total_bound)

namespace OddTwin.P5.GeneralOdd

noncomputable section

set_option warningAsError true

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem expect_equiv_eq {α β γ : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid γ] [Module ℚ≥0 γ] (e : α ≃ β) (f : β → γ) :
    (𝔼 x : α, f (e x)) = 𝔼 y : β, f y := by
  rw [Finset.expect_univ, Finset.expect_univ, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e f

/-! ## Section 1: Exact Branch II \ Branch I Linear-Slack Geometry -/

section BranchIIGap

/-- Normalized `(u, v)` region inside Branch II and outside Branch I with slack `δ`:
`0 ≤ u ≤ v`, `0 < δ ≤ 1/2`, `4v ≤ 1 + u - δ`, and `(p - 1)(v - u) > 1 - u - v - δ`. -/
def BranchIIGapRegion (p : ℕ) (u v δ : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ v ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    4 * v ≤ 1 + u - δ ∧ ((p : ℝ) - 1) * (v - u) > 1 - u - v - δ

/-- Exact linear-slack bounds on the Branch II \ Branch I complement for every `p ≥ 5`:
letting `m = 1 - u - v` and `Δ = v - u`, we obtain `m ≥ (1 + 2δ)/3` (sharply:
`3m ≥ 1 + 2δ + 5Δ`) and `(p - 1)Δ > (1 - δ)/3`, together with `Δ > (1 - δ)/(3p - 8)`,
`v ≤ (1 - δ)/3`, `v + 2u ≤ 1 - δ`, `u < v`, and `u + v < 1`. -/
theorem branchII_gap_linear_slack {p : ℕ} (hp : 5 ≤ p) {u v δ : ℝ}
    (h : BranchIIGapRegion p u v δ) :
    let m := 1 - u - v
    let Δ := v - u
    1 + 2 * δ + 5 * Δ ≤ 3 * m ∧
    (1 + 2 * δ) / 3 ≤ m ∧
    ((p : ℝ) - 1) * Δ > (1 - δ) / 3 ∧
    Δ > (1 - δ) / (3 * (p : ℝ) - 8) ∧
    v ≤ (1 - δ) / 3 ∧
    v + 2 * u ≤ 1 - δ ∧
    u < v ∧
    u + v < 1 := by
  obtain ⟨_hu0, huv, hδ0, hδh, hB2, hNotB1⟩ := h
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : (0 : ℝ) < 3 * (p : ℝ) - 8 := by linarith
  dsimp only
  have hsharp : 1 + 2 * δ + 5 * (v - u) ≤ 3 * (1 - u - v) := by linarith
  have hm : (1 + 2 * δ) / 3 ≤ 1 - u - v := by linarith
  have hpΔ : ((p : ℝ) - 1) * (v - u) > (1 - δ) / 3 := by linarith
  have hΔ : v - u > (1 - δ) / (3 * (p : ℝ) - 8) := by
    rw [gt_iff_lt, div_lt_iff₀ hden]
    linarith
  have hv : v ≤ (1 - δ) / 3 := by linarith
  have hcoarse : v + 2 * u ≤ 1 - δ := by linarith
  have hlt : u < v := by
    have hpos : 0 < (1 - δ) / (3 * (p : ℝ) - 8) := div_pos (by linarith) hden
    linarith
  have huv1 : u + v < 1 := by linarith
  exact ⟨hsharp, hm, hpΔ, hΔ, hv, hcoarse, hlt, huv1⟩

/-- Exact degree-level linear-slack theorem for integer degrees `(n, u, v : ℕ)` in the
Branch II \ Branch I complement region. -/
theorem branchII_gap_degree_slack {p n u v : ℕ} (hp : 5 ≤ p) (hn : 0 < n) {δ : ℝ}
    (huv : u ≤ v) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hB2 : 4 * (v : ℝ) ≤ (n : ℝ) + (u : ℝ) - δ * (n : ℝ))
    (hNotB1 : ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) > (n : ℝ) - (u : ℝ) - (v : ℝ) - δ * (n : ℝ)) :
    (1 + 2 * δ) / 3 * (n : ℝ) ≤ ((n - u - v : ℕ) : ℝ) ∧
    ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) > (1 - δ) / 3 * (n : ℝ) ∧
    v + 2 * u ≤ n ∧ u < v ∧ u + v < n ∧ 3 * v ≤ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hreg : BranchIIGapRegion p ((u : ℝ) / n) ((v : ℝ) / n) δ := by
    refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast huv) hnR.le,
      hδ0, hδh, ?_, ?_⟩
    · rw [show (1 : ℝ) + (u : ℝ) / n - δ = ((n : ℝ) + u - δ * n) / n by field_simp]
      have hdiv := div_le_div_of_nonneg_right hB2 hnR.le
      rwa [mul_div_assoc] at hdiv
    · rw [show (1 : ℝ) - (u : ℝ) / n - (v : ℝ) / n - δ = ((n : ℝ) - u - v - δ * n) / n by field_simp]
      rw [show ((p : ℝ) - 1) * ((v : ℝ) / n - (u : ℝ) / n) =
          (((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ))) / n by ring]
      exact div_lt_div_of_pos_right hNotB1 hnR
  obtain ⟨_, hm, hpΔ, _, hv, hcoarse, hlt, huv1⟩ := branchII_gap_linear_slack hp hreg
  have huv_nat : u + v < n := by
    have hsum : ((u + v : ℕ) : ℝ) < (n : ℝ) := by
      have h1 : ((u : ℝ) + (v : ℝ)) / n < 1 := by rwa [add_div]
      have h2 := (div_lt_one hnR).mp h1
      push_cast; linarith
    exact_mod_cast hsum
  have hcoarse_nat : v + 2 * u ≤ n := by
    have hR : ((v + 2 * u : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have : ((v : ℝ) + 2 * (u : ℝ)) / n ≤ 1 - δ := by
        simpa [add_div, mul_div_assoc] using hcoarse
      have := (div_le_iff₀ hnR).mp this
      nlinarith
    exact_mod_cast hR
  have hlt_nat : u < v := by
    have hR : (u : ℝ) < (v : ℝ) := by
      have := div_lt_div_iff_of_pos_right hnR |>.mp hlt
      exact this
    exact_mod_cast hR
  have hv_nat : 3 * v ≤ n := by
    have hR : (3 * (v : ℝ)) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hv hnR.le
      rw [div_mul_cancel₀ _ hnR.ne'] at this
      nlinarith
    exact_mod_cast hR
  have hm_deg : (1 + 2 * δ) / 3 * (n : ℝ) ≤ ((n - u - v : ℕ) : ℝ) := by
    have hcast : ((n - u - v : ℕ) : ℝ) = (n : ℝ) - (u : ℝ) - (v : ℝ) := by
      have h1 : u ≤ n := by omega
      have h2 : v ≤ n - u := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_right hm hnR.le
    have hrhs : (1 - (u : ℝ) / n - (v : ℝ) / n) * n = (n : ℝ) - u - v := by field_simp
    rwa [hrhs] at hmul
  have hpΔ_deg : ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) > (1 - δ) / 3 * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hpΔ hnR
    have hlhs : ((p : ℝ) - 1) * ((v : ℝ) / n - (u : ℝ) / n) * n =
        ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) := by field_simp
    rwa [hlhs] at hmul
  exact ⟨hm_deg, hpΔ_deg, hcoarse_nat, hlt_nat, huv_nat, hv_nat⟩

/-- Sanity check: the `𝔽₅` fixed ray `(u, v) = (4000, 25000) / 100000 = (1/25, 1/4)` lies in
`BranchIIGapRegion 5 (1/25) (1/4) (1/25)`. -/
theorem branchII_gap_f5_fixed_ray_mem :
    BranchIIGapRegion 5 (4000 / 100000 : ℝ) (25000 / 100000 : ℝ) (1 / 25 : ℝ) := by
  unfold BranchIIGapRegion
  norm_num

end BranchIIGap

/-! ## Section 2: General-`(F, slope, h)` Rows, `V_y(h)`, Shift/Slope Dichotomy, and `AGL₁(F)` -/

section GeneralRows

variable (F : Type*) [Field F] [Fintype F]

/-- The finite set of all monic irreducible polynomials over `F` of degree at most `y`. -/
def raySievePrimes (y : ℕ) : Finset F[X] := primeBand (F := F) 1 y

theorem mem_raySievePrimes_iff {y : ℕ} {π : F[X]} :
    π ∈ raySievePrimes F y ↔ π.Monic ∧ Irreducible π ∧ π.natDegree ≤ y := by
  unfold raySievePrimes
  rw [mem_primeBand_iff]
  exact ⟨fun ⟨hm, hi, _, hd⟩ => ⟨hm, hi, hd⟩, fun ⟨hm, hi, hd⟩ => ⟨hm, hi, hi.natDegree_pos, hd⟩⟩

/-- Finite Euler product `V_y(h) = ∏_{π monic irred, deg π ≤ y} (1 - (2 - 1_{π∣h}) / q^{deg π})`. -/
def roughComparisonDensity (y : ℕ) (h : F[X]) : ℝ :=
  ∏ π ∈ raySievePrimes F y,
    (1 - (2 - (if π ∣ h then (1 : ℝ) else 0)) / (Fintype.card F : ℝ) ^ π.natDegree)

/-- Exact identification of `roughComparisonDensity` with `DoubleEmptyShortBlockProfile.modelAvoid`. -/
theorem roughComparisonDensity_eq_modelAvoid (y : ℕ) (h : F[X]) :
    roughComparisonDensity F y h = modelAvoid h (raySievePrimes F y) := by
  unfold roughComparisonDensity modelAvoid
  refine Finset.prod_congr rfl fun π hπ => ?_
  have hi : Irreducible π := (mem_raySievePrimes_iff F).mp hπ |>.2.1
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpow2 : 2 ≤ Fintype.card F ^ π.natDegree :=
    hq2.trans (by simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ Fintype.card F by omega) hi.natDegree_pos)
  have hf_le : forbiddenCount π h ≤ 2 := by unfold forbiddenCount; split_ifs <;> omega
  have hne : ((Fintype.card F : ℝ) ^ π.natDegree) ≠ 0 := by positivity
  unfold localSurvival forbiddenCount
  by_cases hd : π ∣ h
  · simp only [hd, ↓reduceIte] at hf_le ⊢
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F ^ π.natDegree), Nat.cast_pow, Nat.cast_one]
    field_simp [hne]
    ring
  · simp only [hd, ↓reduceIte] at hf_le ⊢
    rw [Nat.cast_sub hpow2, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hne]
    ring

theorem roughComparisonDensity_pos (hq : 3 ≤ Fintype.card F) (y : ℕ) (h : F[X]) :
    0 < roughComparisonDensity F y h := by
  rw [roughComparisonDensity_eq_modelAvoid]
  exact Finset.prod_pos fun π hπ =>
    localSurvival_pos hq ((mem_raySievePrimes_iff F).mp hπ).2.1 h

theorem roughComparisonDensity_le_one (y : ℕ) (h : F[X]) :
    roughComparisonDensity F y h ≤ 1 := by
  rw [roughComparisonDensity_eq_modelAvoid]
  calc
    ∏ π ∈ raySievePrimes F y, localSurvival π h
        ≤ ∏ _π ∈ raySievePrimes F y, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun π _ => localSurvival_nonneg π h)
            (fun π _ => localSurvival_le_one π h)
    _ = 1 := Finset.prod_const_one

/-- Uniform polynomial lower bound `1 / (y + 1)^12 ≤ V_y(h)` for every finite field `q ≥ 3`
and every shift `h`. -/
theorem roughComparisonDensity_inv_poly_le (hq : 3 ≤ Fintype.card F) (y : ℕ) (h : F[X]) :
    (1 : ℝ) / ((y : ℝ) + 1) ^ 12 ≤ roughComparisonDensity F y h := by
  rw [roughComparisonDensity_eq_modelAvoid]
  exact (cutoffDensityFloor_inv_poly_le (F := F) hq y).trans
    (modelAvoid_ge_cutoffFloor h (raySievePrimes F y) y Subset.rfl)

/-- Multiplication by a nonzero unit preserves `V_y(h)` identically. -/
theorem roughComparisonDensity_C_unit (y : ℕ) (c : Fˣ) (h : F[X]) :
    roughComparisonDensity F y (C (c : F) * h) = roughComparisonDensity F y h := by
  unfold roughComparisonDensity
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : π ∣ C (c : F) * h ↔ π ∣ h := (Polynomial.isUnit_C.mpr c.isUnit).dvd_mul_left
  simp [hd]

/-- Exact Euler-factor ratio between `V_y(h)` and `V_y(1)` for any finite field `q ≥ 3` and
any polynomial shift `h`. -/
theorem roughComparisonDensity_ratio_eq (hq : 3 ≤ Fintype.card F) (y : ℕ) (h : F[X]) :
    roughComparisonDensity F y h =
      (∏ π ∈ (raySievePrimes F y).filter (fun π => π ∣ h),
        (((Fintype.card F : ℝ) ^ π.natDegree - 1) /
          ((Fintype.card F : ℝ) ^ π.natDegree - 2))) *
      roughComparisonDensity F y 1 := by
  unfold roughComparisonDensity
  rw [← Finset.prod_filter_mul_prod_filter_not (raySievePrimes F y) (fun π => π ∣ h)
    (fun π => 1 - (2 - if π ∣ (1 : F[X]) then (1 : ℝ) else 0) /
      (Fintype.card F : ℝ) ^ π.natDegree)]
  rw [← Finset.prod_filter_mul_prod_filter_not (raySievePrimes F y) (fun π => π ∣ h)
    (fun π => 1 - (2 - if π ∣ h then (1 : ℝ) else 0) /
      (Fintype.card F : ℝ) ^ π.natDegree)]
  have h1 : ∀ π ∈ raySievePrimes F y, ¬ π ∣ (1 : F[X]) := fun π hπ hd =>
    ((mem_raySievePrimes_iff F).mp hπ).2.1.not_isUnit (isUnit_of_dvd_one hd)
  have hSame :
      (∏ π ∈ (raySievePrimes F y).filter (fun π => ¬ π ∣ h),
        (1 - (2 - if π ∣ h then (1 : ℝ) else 0) / (Fintype.card F : ℝ) ^ π.natDegree)) =
      (∏ π ∈ (raySievePrimes F y).filter (fun π => ¬ π ∣ h),
        (1 - (2 - if π ∣ (1 : F[X]) then (1 : ℝ) else 0) / (Fintype.card F : ℝ) ^ π.natDegree)) := by
    refine Finset.prod_congr rfl fun π hπ => ?_
    obtain ⟨hm, hnd⟩ := mem_filter.mp hπ
    simp [hnd, h1 π hm]
  rw [hSame, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun π hπ => ?_
  obtain ⟨hm, hd⟩ := mem_filter.mp hπ
  have hi : Irreducible π := ((mem_raySievePrimes_iff F).mp hm).2.1
  have hpow3 : 3 ≤ Fintype.card F ^ π.natDegree :=
    hq.trans (by simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ Fintype.card F by omega) hi.natDegree_pos)
  have hv3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ π.natDegree := by exact_mod_cast hpow3
  have hv0 : (Fintype.card F : ℝ) ^ π.natDegree ≠ 0 := by linarith
  have hv2 : (Fintype.card F : ℝ) ^ π.natDegree - 2 ≠ 0 := by linarith
  simp only [hd, ↓reduceIte, h1 π hm]
  field_simp [hv0, hv2]
  ring

/-- On `𝔽₅`, the canonical non-constant linear shift `h = X` satisfies `V_y(X) = (4/3) * V_y(1)`
for every cutoff `y ≥ 1`. -/
theorem roughComparisonDensity_f5_X {y : ℕ} (hy : 1 ≤ y) :
    roughComparisonDensity (ZMod 5) y X = (4 / 3 : ℝ) * roughComparisonDensity (ZMod 5) y 1 := by
  have hq : 3 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  rw [roughComparisonDensity_ratio_eq (ZMod 5) hq y X]
  congr 1
  have hFilt : (raySievePrimes (ZMod 5) y).filter (fun π => π ∣ (X : (ZMod 5)[X])) = {X} := by
    ext π
    simp only [mem_filter, mem_raySievePrimes_iff, mem_singleton]
    constructor
    · rintro ⟨⟨hm, hi, _⟩, hd⟩
      exact eq_of_monic_of_associated hm monic_X (hi.associated_of_dvd irreducible_X hd)
    · rintro rfl
      exact ⟨⟨monic_X, irreducible_X, by simpa only [natDegree_X] using hy⟩, dvd_rfl⟩
  rw [hFilt, Finset.prod_singleton, ZMod.card, natDegree_X]
  norm_num

/-- Exact fixed-`(slope, h)` Branch II affine row over an arbitrary finite field `F`. -/
structure GenBranchIIRow (n u v y : ℕ) (slope : Fˣ) (h : F[X]) where
  E : M F v
  J : M F u
  A0 : M F (n - v)
  C0 : M F (n - u)
  roughE : E.val ∈ Rough F v y
  roughJ : J.val ∈ Rough F u y
  coprimeEJ : IsCoprime E.val J.val
  coprimeEh : IsCoprime E.val h
  coprimeJh : IsCoprime J.val h
  anchor : J.val * C0.val = affine F slope h (E.val * A0.val)

variable {F} {n u v y : ℕ} {slope : Fˣ} {h : F[X]}

def GenBranchIIRow.A (r : GenBranchIIRow F n u v y slope h) (x : V F (n - u - v)) : F[X] :=
  r.A0.val + r.J.val * x.val

def GenBranchIIRow.C (r : GenBranchIIRow F n u v y slope h) (x : V F (n - u - v)) : F[X] :=
  r.C0.val + Polynomial.C (slope : F) * r.E.val * x.val

omit [Fintype F] in
theorem GenBranchIIRow.affine_exact (r : GenBranchIIRow F n u v y slope h)
    (x : V F (n - u - v)) :
    r.J.val * r.C x = affine F slope h (r.E.val * r.A x) := by
  have ha := r.anchor
  dsimp [affine, GenBranchIIRow.C, GenBranchIIRow.A] at *
  linear_combination ha

omit [Fintype F] in
theorem GenBranchIIRow.A_mem_M (r : GenBranchIIRow F n u v y slope h)
    (huv : u + v ≤ n) (x : V F (n - u - v)) : r.A x ∈ M F (n - v) := by
  rw [mem_M_iff_sub_X_pow_mem_V]
  have h1 : r.A0.val - X ^ (n - v) ∈ V F (n - v) :=
    (mem_M_iff_sub_X_pow_mem_V F).mp r.A0.property
  have h2 : r.J.val * x.val ∈ V F (n - v) := by
    rw [Polynomial.mem_degreeLT]
    have hx := Polynomial.mem_degreeLT.mp x.property
    have hJd : r.J.val.degree = u := by
      rw [Polynomial.degree_eq_natDegree r.J.property.1.ne_zero, r.J.property.2]
    calc
      (r.J.val * x.val).degree ≤ r.J.val.degree + x.val.degree := Polynomial.degree_mul_le _ _
      _ < (u : WithBot ℕ) + (n - u - v : ℕ) := by
        rw [hJd]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hx
      _ = ((n - v : ℕ) : WithBot ℕ) := by norm_cast; omega
  have heq : r.A x - X ^ (n - v) = (r.A0.val - X ^ (n - v)) + r.J.val * x.val := by
    dsimp [GenBranchIIRow.A]; ring
  rw [heq]
  exact (V F (n - v)).add_mem h1 h2

omit [Fintype F] in
theorem GenBranchIIRow.C_mem_M (r : GenBranchIIRow F n u v y slope h)
    (huv : u + v ≤ n) (x : V F (n - u - v)) : r.C x ∈ M F (n - u) := by
  rw [mem_M_iff_sub_X_pow_mem_V]
  have h1 : r.C0.val - X ^ (n - u) ∈ V F (n - u) :=
    (mem_M_iff_sub_X_pow_mem_V F).mp r.C0.property
  have h2 : Polynomial.C (slope : F) * r.E.val * x.val ∈ V F (n - u) := by
    rw [Polynomial.mem_degreeLT]
    have hx := Polynomial.mem_degreeLT.mp x.property
    have hEd : (Polynomial.C (slope : F) * r.E.val).degree = v := by
      rw [Polynomial.degree_C_mul slope.ne_zero,
        Polynomial.degree_eq_natDegree r.E.property.1.ne_zero, r.E.property.2]
    calc
      (Polynomial.C (slope : F) * r.E.val * x.val).degree
          ≤ (Polynomial.C (slope : F) * r.E.val).degree + x.val.degree :=
            Polynomial.degree_mul_le _ _
      _ < (v : WithBot ℕ) + (n - u - v : ℕ) := by
        rw [hEd]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hx
      _ = ((n - u : ℕ) : WithBot ℕ) := by norm_cast; omega
  have heq : r.C x - X ^ (n - u) =
      (r.C0.val - X ^ (n - u)) + Polynomial.C (slope : F) * r.E.val * x.val := by
    dsimp [GenBranchIIRow.C]; ring
  rw [heq]
  exact (V F (n - u)).add_mem h1 h2

def GenBranchIIRow.rowRough (r : GenBranchIIRow F n u v y slope h)
    (x : V F (n - u - v)) : ℝ :=
  if r.A x * r.C x ∈ Rough F ((n - v) + (n - u)) y then 1 else 0

omit [Fintype F] in
theorem GenBranchIIRow.rowRough_nonneg (r : GenBranchIIRow F n u v y slope h)
    (x : V F (n - u - v)) : 0 ≤ r.rowRough x := by
  unfold GenBranchIIRow.rowRough; split_ifs <;> norm_num

omit [Fintype F] in
theorem GenBranchIIRow.rowRough_le_one (r : GenBranchIIRow F n u v y slope h)
    (x : V F (n - u - v)) : r.rowRough x ≤ 1 := by
  unfold GenBranchIIRow.rowRough; split_ifs <;> norm_num

omit [Fintype F] in
/-- For `slope = 1` and any nonzero shift `h` of degree `≤ y`, every `y`-rough point
on the row automatically satisfies `IsCoprime (A x) (C x)`. -/
theorem rough_coprime_of_shift_deg_le (r : GenBranchIIRow F n u v y 1 h)
    (hh0 : h ≠ 0) (hhdeg : h.natDegree ≤ y)
    {x : V F (n - u - v)} (hx : r.rowRough x = 1) :
    IsCoprime (r.A x) (r.C x) := by
  have hmem : r.A x * r.C x ∈ Rough F ((n - v) + (n - u)) y := by
    unfold GenBranchIIRow.rowRough at hx
    by_contra hc
    simp [hc] at hx
  have hAff : r.J.val * r.C x = r.E.val * r.A x + h := by
    simpa [affine] using r.affine_exact x
  refine EuclideanDomain.gcd_isUnit_iff.mp ?_
  by_contra hnu
  obtain ⟨π, hπi, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (by
      intro hz
      have hA0 : r.A x = 0 := EuclideanDomain.gcd_eq_zero_iff.mp hz |>.1
      exact hmem.2.1.ne_zero (by rw [hA0, zero_mul]))
  let πm := normalize π
  have hπm_monic : πm.Monic := monic_normalize hπi.ne_zero
  have hπm_irr : Irreducible πm := by simpa [πm] using hπi
  have hπm_dvd_g : πm ∣ EuclideanDomain.gcd (r.A x) (r.C x) :=
    (normalize_dvd_iff.mpr dvd_rfl).trans hπg
  have hπm_A : πm ∣ r.A x := hπm_dvd_g.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hπm_C : πm ∣ r.C x := hπm_dvd_g.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hπm_h : πm ∣ h := by
    have h1 : πm ∣ r.J.val * r.C x := dvd_mul_of_dvd_right hπm_C _
    rw [hAff] at h1
    have h2 : πm ∣ r.E.val * r.A x := dvd_mul_of_dvd_right hπm_A _
    have h3 : πm ∣ (r.E.val * r.A x + h) - r.E.val * r.A x := dvd_sub h1 h2
    rwa [add_sub_cancel_left] at h3
  have hle : πm.natDegree ≤ y := (Polynomial.natDegree_le_of_dvd hπm_h hh0).trans hhdeg
  have hgt : y < πm.natDegree :=
    hmem.2.2 πm ⟨hπm_monic, hπm_irr⟩ (dvd_mul_of_dvd_left hπm_A _)
  omega

def GenBranchIIRow.phase (r : GenBranchIIRow F n u v y slope h)
    (b : F[X] → F[X] → ℂ) (ξ : AddChar (V F (n - u - v)) ℂ)
    (x : V F (n - u - v)) : ℂ :=
  b (r.A x) r.J.val * (moebius F (r.C x) : ℂ) * ξ x

def GenBranchIIRow.rowCorrelation (r : GenBranchIIRow F n u v y slope h)
    (b : F[X] → F[X] → ℂ) (ξ : AddChar (V F (n - u - v)) ℂ) : ℂ :=
  𝔼 x : V F (n - u - v), (r.rowRough x : ℂ) * r.phase b ξ x

/-- Shifting the anchor `(A0, C0)` to `(A(t), C(t))` along the same marked pair `(E, J)`. -/
def GenBranchIIRow.shiftAnchor (r : GenBranchIIRow F n u v y slope h)
    (t : V F (n - u - v)) (huv : u + v ≤ n) :
    GenBranchIIRow F n u v y slope h where
  E := r.E
  J := r.J
  A0 := ⟨r.A t, r.A_mem_M huv t⟩
  C0 := ⟨r.C t, r.C_mem_M huv t⟩
  roughE := r.roughE
  roughJ := r.roughJ
  coprimeEJ := r.coprimeEJ
  coprimeEh := r.coprimeEh
  coprimeJh := r.coprimeJh
  anchor := r.affine_exact t

omit [Fintype F] in
/-- Exact uniqueness of the anchor torsor: any two `GenBranchIIRow` rows with the same `(E, J)`
differ by a unique translation `t : V F (n - u - v)`. -/
theorem anchor_diff_torsor (r₁ r₂ : GenBranchIIRow F n u v y slope h)
    (hE : r₁.E = r₂.E) (hJ : r₁.J = r₂.J) (huv : u + v ≤ n) :
    ∃! t : V F (n - u - v),
      r₂.A0.val = r₁.A t ∧ r₂.C0.val = r₁.C t := by
  have hdiff : r₁.J.val * (r₂.C0.val - r₁.C0.val) =
      C (slope : F) * r₁.E.val * (r₂.A0.val - r₁.A0.val) := by
    have h1 := r₁.anchor
    have h2 := r₂.anchor
    rw [← hE, ← hJ] at h2
    dsimp [affine] at h1 h2
    linear_combination h2 - h1
  have hJdvd : r₁.J.val ∣ r₂.A0.val - r₁.A0.val := by
    have hd : r₁.J.val ∣ C (slope : F) * r₁.E.val * (r₂.A0.val - r₁.A0.val) :=
      hdiff ▸ dvd_mul_right _ _
    have h1 : r₁.J.val ∣ r₁.E.val * (r₂.A0.val - r₁.A0.val) :=
      (Polynomial.isUnit_C.mpr slope.isUnit).dvd_mul_left.mp (by rwa [mul_assoc] at hd)
    exact r₁.coprimeEJ.symm.dvd_of_dvd_mul_left h1
  obtain ⟨tval, htval⟩ := hJdvd
  have ht_mem : tval ∈ V F (n - u - v) := by
    have hsub : r₂.A0.val - r₁.A0.val ∈ V F (n - v) := by
      have h1 := (mem_M_iff_sub_X_pow_mem_V F).mp r₁.A0.property
      have h2 := (mem_M_iff_sub_X_pow_mem_V F).mp r₂.A0.property
      have he : r₂.A0.val - r₁.A0.val = (r₂.A0.val - X ^ (n - v)) - (r₁.A0.val - X ^ (n - v)) := by ring
      rw [he]; exact (V F (n - v)).sub_mem h2 h1
    have hmem' := (mem_box_mul_iff r₁.J.property.1.ne_zero (t := n - v) (x := tval)).mp
      (htval ▸ hsub)
    rwa [r₁.J.property.2, show n - v - u = n - u - v by omega] at hmem'
  let t : V F (n - u - v) := ⟨tval, ht_mem⟩
  have hA : r₂.A0.val = r₁.A t := by
    dsimp [GenBranchIIRow.A, t]; linear_combination htval
  have hC : r₂.C0.val = r₁.C t := by
    have hmul : r₁.J.val * (r₂.C0.val - r₁.C t) = 0 := by
      have : r₁.C t = r₁.C0.val + C (slope : F) * r₁.E.val * tval := rfl
      rw [this]
      linear_combination hdiff + C (slope : F) * r₁.E.val * htval
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left r₁.J.property.1.ne_zero)
  refine ⟨t, ⟨hA, hC⟩, fun t' ⟨hA', _⟩ => Subtype.ext ?_⟩
  have : r₁.J.val * (t'.val - t.val) = 0 := by
    dsimp [GenBranchIIRow.A] at hA hA'
    linear_combination hA - hA'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left r₁.J.property.1.ne_zero)

theorem GenBranchIIRow.rowCorrelation_shiftAnchor (r : GenBranchIIRow F n u v y slope h)
    (t : V F (n - u - v)) (huv : u + v ≤ n)
    (b : F[X] → F[X] → ℂ) (ξ : AddChar (V F (n - u - v)) ℂ) :
    (r.shiftAnchor t huv).rowCorrelation b ξ = ξ (-t) * r.rowCorrelation b ξ := by
  unfold GenBranchIIRow.rowCorrelation GenBranchIIRow.phase
  rw [Finset.mul_expect]
  let e : V F (n - u - v) ≃ V F (n - u - v) := Equiv.subRight t
  rw [← expect_equiv_eq e]
  refine Finset.expect_congr rfl fun x _ => ?_
  have hA : (r.shiftAnchor t huv).A (e x) = r.A x := by
    change (r.A0.val + r.J.val * t.val) + r.J.val * (x.val - t.val) = r.A0.val + r.J.val * x.val
    ring
  have hC : (r.shiftAnchor t huv).C (e x) = r.C x := by
    change (r.C0.val + Polynomial.C (slope : F) * r.E.val * t.val) +
        Polynomial.C (slope : F) * r.E.val * (x.val - t.val) =
      r.C0.val + Polynomial.C (slope : F) * r.E.val * x.val
    ring
  have hR : (r.shiftAnchor t huv).rowRough (e x) = r.rowRough x := by
    simp only [GenBranchIIRow.rowRough, hA, hC]
  have hξ : ξ (e x) = ξ (-t) * ξ x := by
    change ξ (x - t) = ξ (-t) * ξ x
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]
  rw [hR, hA, hC, hξ]
  change (r.rowRough x : ℂ) * (b (r.A x) r.J.val * (moebius F (r.C x) : ℂ) * (ξ (-t) * ξ x)) =
    ξ (-t) * ((r.rowRough x : ℂ) * (b (r.A x) r.J.val * (moebius F (r.C x) : ℂ) * ξ x))
  ring

theorem GenBranchIIRow.norm_rowCorrelation_shiftAnchor (r : GenBranchIIRow F n u v y slope h)
    (t : V F (n - u - v)) (huv : u + v ≤ n)
    (b : F[X] → F[X] → ℂ) (ξ : AddChar (V F (n - u - v)) ℂ) :
    ‖(r.shiftAnchor t huv).rowCorrelation b ξ‖ = ‖r.rowCorrelation b ξ‖ := by
  rw [rowCorrelation_shiftAnchor, norm_mul, ξ.norm_apply, one_mul]

omit [Fintype F] in
/-- General-field slope obstruction: whenever `u, v ≤ n`, `deg h < n`, and `slope ≠ 1`,
`GenBranchIIRow` is strictly empty. -/
theorem branchII_row_isEmpty_of_slope_ne_one_of_natDegree_lt
    (hu : u ≤ n) (hv : v ≤ n) (hh : h.natDegree < n) (hslope : slope ≠ 1) :
    IsEmpty (GenBranchIIRow F n u v y slope h) := by
  refine ⟨fun r => hslope (Units.ext ?_)⟩
  have hJC_m : (r.J.val * r.C0.val).Monic := r.J.property.1.mul r.C0.property.1
  have hJC_d : (r.J.val * r.C0.val).natDegree = n := by
    rw [natDegree_mul r.J.property.1.ne_zero r.C0.property.1.ne_zero, r.J.property.2, r.C0.property.2]
    omega
  have hEA_m : (r.E.val * r.A0.val).Monic := r.E.property.1.mul r.A0.property.1
  have hEA_d : (r.E.val * r.A0.val).natDegree = n := by
    rw [natDegree_mul r.E.property.1.ne_zero r.A0.property.1.ne_zero, r.E.property.2, r.A0.property.2]
    omega
  have hc := congrArg (fun p : F[X] => p.coeff n) r.anchor
  dsimp [affine] at hc
  rw [Polynomial.coeff_C_mul] at hc
  have h1 : (r.J.val * r.C0.val).coeff n = 1 := by
    have hm := hJC_m.coeff_natDegree; rwa [hJC_d] at hm
  have h2 : (r.E.val * r.A0.val).coeff n = 1 := by
    have hm := hEA_m.coeff_natDegree; rwa [hEA_d] at hm
  have h3 : h.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hh
  rw [h1, h2, h3, mul_one, add_zero] at hc
  exact hc.symm

omit [Fintype F] in
/-- For an admissible shift with `slope ≠ 1`, `deg h = n` and `leadingCoeff h = 1 - slope`. -/
theorem branchII_row_shift_leading_of_admissible
    (hh : h ∈ admissibleShift F n slope) (hslope : slope ≠ 1) :
    h.natDegree = n ∧ h.leadingCoeff = 1 - (slope : F) := by
  have hne : (1 : F) - (slope : F) ≠ 0 := sub_ne_zero.mpr (fun he => hslope (Units.ext he.symm))
  have hlt : h - C (1 - (slope : F)) * X ^ n ∈ V F n := hh.2
  have hterm_d : (C (1 - (slope : F)) * X ^ n).natDegree = n := by
    rw [natDegree_C_mul hne, natDegree_X_pow]
  have hterm_lc : (C (1 - (slope : F)) * X ^ n).leadingCoeff = 1 - (slope : F) := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  have hsplit : h = (h - C (1 - (slope : F)) * X ^ n) + C (1 - (slope : F)) * X ^ n := by ring
  by_cases hz : h - C (1 - (slope : F)) * X ^ n = 0
  · rw [sub_eq_zero.mp hz]; exact ⟨hterm_d, hterm_lc⟩
  · have hdl : (h - C (1 - (slope : F)) * X ^ n).natDegree < n := by
      have hd := Polynomial.mem_degreeLT.mp hlt
      rw [degree_eq_natDegree hz] at hd
      exact_mod_cast hd
    have hdeg : h.natDegree = n := by
      rw [hsplit, natDegree_add_eq_right_of_natDegree_lt (by rwa [hterm_d]), hterm_d]
    refine ⟨hdeg, ?_⟩
    rw [leadingCoeff, hdeg, hsplit, coeff_add, coeff_eq_zero_of_natDegree_lt hdl, zero_add]
    have hlc := hterm_lc
    rw [leadingCoeff, hterm_d] at hlc
    exact hlc

omit [Fintype F] in
/-- Exact degree-`< n` anchor decomposition for any admissible shift with `slope ≠ 1`. -/
theorem branchII_row_admissible_decomp
    (hh : h ∈ admissibleShift F n slope) (r : GenBranchIIRow F n u v y slope h) :
    let h_lo := h - C (1 - (slope : F)) * X ^ n
    h_lo ∈ V F n ∧ (r.J.val * r.C0.val - X ^ n) - C (slope : F) * (r.E.val * r.A0.val - X ^ n) = h_lo := by
  dsimp only
  refine ⟨hh.2, ?_⟩
  have ha := r.anchor
  dsimp [affine] at ha
  rw [map_sub, map_one]
  linear_combination ha

/-- Explicit `𝔽₅` slope dichotomy: for `deg h < n`, any `slope ∈ (ZMod 5)ˣ \ {1}` gives an empty
row type; for any admissible shift with `slope ≠ 1`, `deg h = n` and `leadingCoeff h = 1 - slope`. -/
theorem branchII_row_zmod5_slope_cases {n u v y : ℕ}
    {slope : (ZMod 5)ˣ} {h : (ZMod 5)[X]}
    (hu : u ≤ n) (hv : v ≤ n) (hslope : slope ≠ 1) :
    (h.natDegree < n → IsEmpty (GenBranchIIRow (ZMod 5) n u v y slope h)) ∧
    (h ∈ admissibleShift (ZMod 5) n slope →
      h.natDegree = n ∧ h.leadingCoeff = 1 - (slope : ZMod 5)) :=
  ⟨fun hd => branchII_row_isEmpty_of_slope_ne_one_of_natDegree_lt hu hv hd hslope,
   fun ha => branchII_row_shift_leading_of_admissible ha hslope⟩

/-! ### General-`F`, general-`h` `AGL₁(F)` equivariance -/

/-- The `F`-algebra automorphism `X ↦ a * X + b` of `F[X]`. -/
def polyAffineAlgEquiv (a : Fˣ) (b : F) : F[X] ≃ₐ[F] F[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (C (a : F) * X + C b))
    (Polynomial.aeval (C ((a⁻¹ : Fˣ) : F) * (X - C b)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, map_sub, aeval_C,
        algebraMap_eq]
      rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, one_mul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, map_mul, aeval_C,
        algebraMap_eq]
      rw [← mul_assoc, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one, one_mul, sub_add_cancel])

/-- Monic-preserving affine substitution `f(X) ↦ a^(-d) * f(a * X + b)`. -/
def monicAffineMap (a : Fˣ) (b : F) (d : ℕ) (f : F[X]) : F[X] :=
  C (((a⁻¹ : Fˣ) : F) ^ d) * polyAffineAlgEquiv a b f

omit [Fintype F] in
theorem polyAffineAlgEquiv_natDegree (a : Fˣ) (b : F) (f : F[X]) :
    (polyAffineAlgEquiv a b f).natDegree = f.natDegree := by
  have hd : (C (a : F) * X + C b).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul a.ne_zero, natDegree_X]
    · rw [natDegree_C, natDegree_C_mul a.ne_zero, natDegree_X]; exact zero_lt_one
  change (f.comp (C (a : F) * X + C b)).natDegree = f.natDegree
  rw [natDegree_comp, hd, mul_one]

omit [Fintype F] in
theorem polyAffineAlgEquiv_leadingCoeff (a : Fˣ) (b : F) (f : F[X]) :
    (polyAffineAlgEquiv a b f).leadingCoeff = (a : F) ^ f.natDegree * f.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  · have hd : (C (a : F) * X + C b).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_C_mul a.ne_zero, natDegree_X]
      · rw [natDegree_C, natDegree_C_mul a.ne_zero, natDegree_X]; exact zero_lt_one
    have hlc : (C (a : F) * X + C b).leadingCoeff = (a : F) := by
      rw [leadingCoeff, hd, coeff_add, coeff_C_mul, coeff_X_one, mul_one,
        coeff_C_of_ne_zero one_ne_zero, add_zero]
    change (f.comp (C (a : F) * X + C b)).leadingCoeff = (a : F) ^ f.natDegree * f.leadingCoeff
    rw [leadingCoeff_comp (by rw [hd]; exact one_ne_zero), hlc, mul_comm]

omit [Fintype F] in
theorem polyAffineAlgEquiv_symm_eq (a : Fˣ) (b : F) :
    (polyAffineAlgEquiv a b).symm = polyAffineAlgEquiv a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) := by
  apply AlgEquiv.ext; intro f
  have hh : ((polyAffineAlgEquiv a b).symm.toAlgHom : F[X] →ₐ[F] F[X]) =
      (polyAffineAlgEquiv a⁻¹ (-((a⁻¹ : Fˣ) : F) * b)).toAlgHom := by
    apply Polynomial.algHom_ext
    change (polyAffineAlgEquiv a b).symm X = polyAffineAlgEquiv a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) X
    rw [show (polyAffineAlgEquiv a b).symm X = C ((a⁻¹ : Fˣ) : F) * (X - C b) from aeval_X _,
      show polyAffineAlgEquiv a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) X =
        C ((a⁻¹ : Fˣ) : F) * X + C (-((a⁻¹ : Fˣ) : F) * b) from aeval_X _,
      map_mul, map_neg]
    ring
  exact AlgHom.congr_fun hh f

private theorem squarefree_of_mulEquiv {α β : Type*} [CommMonoid α] [CommMonoid β]
    (e : α ≃* β) {x : α} (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have hd : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, MulEquiv.symm_apply_apply] using this
  have h1 : IsUnit (e (e.symm y)) := (hx (e.symm y) hd).map e.toMonoidHom
  simpa only [MulEquiv.apply_symm_apply] using h1

private theorem irreducible_of_mulEquiv {α β : Type*} [CommMonoid α] [CommMonoid β]
    (e : α ≃* β) {x : α} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit (by
    have h1 : IsUnit (e.symm (e x)) := hu.map e.symm.toMonoidHom
    simpa only [MulEquiv.symm_apply_apply] using h1), fun y z hyz => ?_⟩
  have h' : x = e.symm y * e.symm z := by
    have := congrArg e.symm hyz
    simpa only [map_mul, MulEquiv.symm_apply_apply] using this
  rcases hx.isUnit_or_isUnit h' with hy | hz
  · left; have h1 : IsUnit (e (e.symm y)) := hy.map e.toMonoidHom
    simpa only [MulEquiv.apply_symm_apply] using h1
  · right; have h1 : IsUnit (e (e.symm z)) := hz.map e.toMonoidHom
    simpa only [MulEquiv.apply_symm_apply] using h1

private theorem rel_card_eq {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β}
    (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

omit [Fintype F] in
private theorem moebius_map_ringEquiv (e : F[X] ≃+* F[X]) (f : F[X]) :
    moebius F (e f) = moebius F f := by
  unfold moebius
  by_cases hsq : Squarefree f
  · have hsq' : Squarefree (e f) := squarefree_of_mulEquiv e.toMulEquiv hsq
    rw [hsq'.moebius_eq, hsq.moebius_eq]
    congr 1
    let s : Multiset F[X] := factors f
    have hf_ne : f ≠ 0 := hsq.ne_zero
    have hes_prod : Associated (s.map e).prod (e f) := by
      have := (factors_prod hf_ne).map e.toMonoidHom
      rwa [map_multiset_prod] at this
    have hes_irr : ∀ q ∈ s.map e, Irreducible q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
      exact irreducible_of_mulEquiv e.toMulEquiv (irreducible_of_factor p hp)
    have huniq := factors_unique hes_irr (fun q hq => irreducible_of_factor q hq)
      (hes_prod.trans (factors_prod ((map_ne_zero_iff e e.injective).mpr hf_ne)).symm)
    rw [← rel_card_eq huniq, Multiset.card_map]
  · have hsq' : ¬ Squarefree (e f) := fun h => hsq (by
      have h1 : Squarefree (e.symm (e f)) := squarefree_of_mulEquiv e.symm.toMulEquiv h
      simpa only [RingEquiv.symm_apply_apply] using h1)
    rw [moebius_of_not_squarefree hsq', moebius_of_not_squarefree hsq]

omit [Fintype F] in
theorem monicAffineMap_mem_M (a : Fˣ) (b : F) {d : ℕ} {f : F[X]} (hf : f ∈ M F d) :
    monicAffineMap a b d f ∈ M F d := by
  have hc_ne : ((a⁻¹ : Fˣ) : F) ^ d ≠ 0 := pow_ne_zero d (a⁻¹).ne_zero
  constructor
  · rw [Monic, monicAffineMap, leadingCoeff_mul, leadingCoeff_C,
      polyAffineAlgEquiv_leadingCoeff, hf.2, hf.1.leadingCoeff, mul_one,
      ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  · rw [monicAffineMap, natDegree_C_mul hc_ne, polyAffineAlgEquiv_natDegree, hf.2]

omit [Fintype F] in
theorem polyAffineAlgEquiv_mem_V (a : Fˣ) (b : F) {d : ℕ} {f : F[X]} (hf : f ∈ V F d) :
    polyAffineAlgEquiv a b f ∈ V F d := by
  rw [Polynomial.mem_degreeLT] at hf ⊢
  by_cases h0 : f = 0
  · simp [h0]
  · have hne : polyAffineAlgEquiv a b f ≠ 0 :=
      (map_ne_zero_iff _ (polyAffineAlgEquiv a b).injective).mpr h0
    rw [degree_eq_natDegree hne, polyAffineAlgEquiv_natDegree, ← degree_eq_natDegree h0]
    exact hf

omit [Fintype F] in
theorem monicAffineMap_mul (a : Fˣ) (b : F) (d₁ d₂ : ℕ) (f g : F[X]) :
    monicAffineMap a b (d₁ + d₂) (f * g) = monicAffineMap a b d₁ f * monicAffineMap a b d₂ g := by
  simp only [monicAffineMap, map_mul, pow_add]; ring

omit [Fintype F] in
theorem monicAffineMap_inv (a : Fˣ) (b : F) (d : ℕ) (f : F[X]) :
    monicAffineMap a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) d (monicAffineMap a b d f) = f := by
  simp only [monicAffineMap, ← polyAffineAlgEquiv_symm_eq, map_mul, AlgEquiv.symm_apply_apply]
  have hc : (polyAffineAlgEquiv a b).symm (C (((a⁻¹ : Fˣ) : F) ^ d)) = C (((a⁻¹ : Fˣ) : F) ^ d) :=
    (polyAffineAlgEquiv a b).symm.commutes (((a⁻¹ : Fˣ) : F) ^ d)
  rw [hc, ← mul_assoc, ← map_mul, ← mul_pow, ← Units.val_mul, inv_inv, mul_inv_cancel,
    Units.val_one, one_pow, map_one, one_mul]

omit [Fintype F] in
theorem monicAffineMap_moebius (a : Fˣ) (b : F) (d : ℕ) (f : F[X]) :
    moebius F (monicAffineMap a b d f) = moebius F f := by
  have hc_ne : ((a⁻¹ : Fˣ) : F) ^ d ≠ 0 := pow_ne_zero d (a⁻¹).ne_zero
  rw [monicAffineMap, moebius_C_mul F hc_ne]
  exact moebius_map_ringEquiv (polyAffineAlgEquiv a b).toRingEquiv f

omit [Fintype F] in
theorem monicAffineMap_mem_Rough (a : Fˣ) (b : F) {d y : ℕ} {f : F[X]}
    (hf : f ∈ Rough F d y) : monicAffineMap a b d f ∈ Rough F d y := by
  have hc_ne : ((a⁻¹ : Fˣ) : F) ^ d ≠ 0 := pow_ne_zero d (a⁻¹).ne_zero
  have hu : IsUnit (C (((a⁻¹ : Fˣ) : F) ^ d)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)
  refine ⟨monicAffineMap_mem_M a b hf.1, ?_, ?_⟩
  · exact (associated_unit_mul_left _ _ hu).squarefree_iff.mpr
      (squarefree_of_mulEquiv (polyAffineAlgEquiv a b).toMulEquiv hf.2.1)
  · intro π hπ hdvd
    have hdvd1 : π ∣ polyAffineAlgEquiv a b f :=
      hu.mul_left_dvd.mp (by simpa [monicAffineMap, mul_comm] using hdvd)
    let π0 := (polyAffineAlgEquiv a b).symm π
    have hπ0_irr : Irreducible π0 :=
      irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv hπ.2
    have hπ0_dvd : π0 ∣ f := by
      have := map_dvd (polyAffineAlgEquiv a b).symm.toRingHom hdvd1
      simpa [π0] using this
    let πm := C (π0.leadingCoeff⁻¹) * π0
    have hlc_ne : π0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hπ0_irr.ne_zero
    have hlu : IsUnit (C π0.leadingCoeff⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
    have hπm_monic : πm.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
    have hπm_irr : Irreducible πm := (associated_unit_mul_left π0 _ hlu).irreducible_iff.mpr hπ0_irr
    have hgt := hf.2.2 πm ⟨hπm_monic, hπm_irr⟩ (hlu.mul_left_dvd.mpr hπ0_dvd)
    have hdeg_eq : πm.natDegree = π.natDegree := by
      rw [natDegree_C_mul (inv_ne_zero hlc_ne)]
      simpa [π0] using (polyAffineAlgEquiv_natDegree a b π0).symm
    rwa [hdeg_eq] at hgt

omit [Fintype F] in
theorem isCoprime_monicAffineMap {a : Fˣ} {b : F} {d₁ d₂ : ℕ} {f g : F[X]}
    (hcop : IsCoprime f g) :
    IsCoprime (monicAffineMap a b d₁ f) (monicAffineMap a b d₂ g) := by
  have h1 : IsUnit (C (((a⁻¹ : Fˣ) : F) ^ d₁)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (a⁻¹).ne_zero))
  have h2 : IsUnit (C (((a⁻¹ : Fˣ) : F) ^ d₂)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (a⁻¹).ne_zero))
  have hc : IsCoprime (polyAffineAlgEquiv a b f) (polyAffineAlgEquiv a b g) :=
    hcop.map (polyAffineAlgEquiv a b).toRingHom
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨u₂, hu₂⟩ := h2
  rw [monicAffineMap, monicAffineMap, ← hu₁, ← hu₂]
  exact IsCoprime.mul_left_iff.mpr
    ⟨⟨((u₁⁻¹ : F[X]ˣ) : F[X]), 0, by simp⟩,
     IsCoprime.mul_right_iff.mpr ⟨⟨0, ((u₂⁻¹ : F[X]ˣ) : F[X]), by simp⟩, hc⟩⟩

/-- `AGL₁(F)` linear equivalence on `V F (n - u - v)` compatible with monic rescaling. -/
def genBoxAGL1 (a : Fˣ) (b : F) (n u v : ℕ) : V F (n - u - v) ≃+ V F (n - u - v) where
  toFun x := ⟨monicAffineMap a b (n - u - v) x.val, by
    rw [monicAffineMap, Polynomial.C_mul']
    exact (V F _).smul_mem _ (polyAffineAlgEquiv_mem_V a b x.property)⟩
  invFun x := ⟨monicAffineMap a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) (n - u - v) x.val, by
    rw [monicAffineMap, Polynomial.C_mul']
    exact (V F _).smul_mem _ (polyAffineAlgEquiv_mem_V a⁻¹ _ x.property)⟩
  left_inv x := Subtype.ext (monicAffineMap_inv a b _ x.val)
  right_inv x := by
    apply Subtype.ext
    change monicAffineMap a b (n - u - v)
      (monicAffineMap a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) (n - u - v) x.val) = x.val
    have hh := monicAffineMap_inv a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) (n - u - v) x.val
    have hb : -(((a⁻¹)⁻¹ : Fˣ) : F) * (-((a⁻¹ : Fˣ) : F) * b) = b := by
      rw [inv_inv]
      calc -(a : F) * (-((a⁻¹ : Fˣ) : F) * b)
          = ((a : F) * ((a⁻¹ : Fˣ) : F)) * b := by ring
        _ = b := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hb, inv_inv] at hh
    exact hh
  map_add' x y := Subtype.ext (by
    change monicAffineMap a b (n - u - v) (x.val + y.val) =
      monicAffineMap a b (n - u - v) x.val + monicAffineMap a b (n - u - v) y.val
    simp only [monicAffineMap, map_add, mul_add])

/-- `AGL₁(F)` preserves `roughComparisonDensity F y h` under `h ↦ monicAffineMap a b n h`. -/
theorem roughComparisonDensity_monicAffineMap (a : Fˣ) (b : F) (n y : ℕ) (h : F[X]) :
    roughComparisonDensity F y (monicAffineMap a b n h) = roughComparisonDensity F y h := by
  have hu : IsUnit (C (((a⁻¹ : Fˣ) : F) ^ n)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (a⁻¹).ne_zero))
  have hnorm_bij : ∀ π : F[X], π ∈ raySievePrimes F y →
      C (((polyAffineAlgEquiv a b).symm π).leadingCoeff⁻¹) * (polyAffineAlgEquiv a b).symm π ∈
        raySievePrimes F y := by
    intro π hπ
    obtain ⟨_, hi, hd⟩ := (mem_raySievePrimes_iff F).mp hπ
    let π0 := (polyAffineAlgEquiv a b).symm π
    have h0i : Irreducible π0 :=
      irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv hi
    have hlc : π0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0i.ne_zero
    have hlu : IsUnit (C π0.leadingCoeff⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
    refine (mem_raySievePrimes_iff F).mpr ⟨?_, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    · exact (associated_unit_mul_left π0 _ hlu).irreducible_iff.mpr h0i
    · rw [natDegree_C_mul (inv_ne_zero hlc)]
      have he := polyAffineAlgEquiv_natDegree a b π0
      have hdeg0 : π0.natDegree = π.natDegree := by
        change (polyAffineAlgEquiv a b ((polyAffineAlgEquiv a b).symm π)).natDegree = _ at he
        rw [AlgEquiv.apply_symm_apply] at he
        exact he.symm
      rw [hdeg0]
      exact hd
  let fwd : F[X] → F[X] := fun π =>
    C (((polyAffineAlgEquiv a b).symm π).leadingCoeff⁻¹) * (polyAffineAlgEquiv a b).symm π
  let bwd : F[X] → F[X] := fun π =>
    C (((polyAffineAlgEquiv a b) π).leadingCoeff⁻¹) * (polyAffineAlgEquiv a b) π
  have hsymm_bwd : ∀ π : F[X], π ∈ raySievePrimes F y → bwd π ∈ raySievePrimes F y := by
    intro π hπ
    obtain ⟨_, hi, hd⟩ := (mem_raySievePrimes_iff F).mp hπ
    let π0 := (polyAffineAlgEquiv a b) π
    have h0i : Irreducible π0 := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).toMulEquiv hi
    have hlc : π0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0i.ne_zero
    have hlu : IsUnit (C π0.leadingCoeff⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
    refine (mem_raySievePrimes_iff F).mpr ⟨?_, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    · exact (associated_unit_mul_left π0 _ hlu).irreducible_iff.mpr h0i
    · rw [natDegree_C_mul (inv_ne_zero hlc), polyAffineAlgEquiv_natDegree]; exact hd
  unfold roughComparisonDensity
  refine Finset.prod_bij (fun π _ => fwd π) hnorm_bij ?_ ?_ ?_
  · intro π₁ h₁ π₂ h₂ he
    have hm₁ := ((mem_raySievePrimes_iff F).mp h₁).1
    have hm₂ := ((mem_raySievePrimes_iff F).mp h₂).1
    have h0₁ := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv
      ((mem_raySievePrimes_iff F).mp h₁).2.1
    have h0₂ := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv
      ((mem_raySievePrimes_iff F).mp h₂).2.1
    have hA₁ : Associated (fwd π₁) ((polyAffineAlgEquiv a b).symm π₁) :=
      associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr h0₁.ne_zero))))
    have hA₂ : Associated (fwd π₂) ((polyAffineAlgEquiv a b).symm π₂) :=
      associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr h0₂.ne_zero))))
    have hass : Associated ((polyAffineAlgEquiv a b).symm π₁) ((polyAffineAlgEquiv a b).symm π₂) :=
      hA₁.symm.trans (he ▸ hA₂)
    have hass' := hass.map (polyAffineAlgEquiv a b).toRingHom
    have h1' : (polyAffineAlgEquiv a b).toRingHom ((polyAffineAlgEquiv a b).symm π₁) = π₁ :=
      (polyAffineAlgEquiv a b).apply_symm_apply π₁
    have h2' : (polyAffineAlgEquiv a b).toRingHom ((polyAffineAlgEquiv a b).symm π₂) = π₂ :=
      (polyAffineAlgEquiv a b).apply_symm_apply π₂
    rw [h1', h2'] at hass'
    exact eq_of_monic_of_associated hm₁ hm₂ hass'
  · intro ρ hρ
    refine ⟨bwd ρ, hsymm_bwd ρ hρ, ?_⟩
    have hρm := ((mem_raySievePrimes_iff F).mp hρ).1
    have hfρm := ((mem_raySievePrimes_iff F).mp (hnorm_bij (bwd ρ) (hsymm_bwd ρ hρ))).1
    have h0 := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).toMulEquiv
      ((mem_raySievePrimes_iff F).mp hρ).2.1
    have hA1 : Associated (bwd ρ) (polyAffineAlgEquiv a b ρ) :=
      associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr h0.ne_zero))))
    have hA1' := hA1.map (polyAffineAlgEquiv a b).symm.toRingHom
    have hρ_back : (polyAffineAlgEquiv a b).symm.toRingHom (polyAffineAlgEquiv a b ρ) = ρ :=
      (polyAffineAlgEquiv a b).symm_apply_apply ρ
    rw [hρ_back] at hA1'
    have h0' := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv
      ((mem_raySievePrimes_iff F).mp (hsymm_bwd ρ hρ)).2.1
    have hA2 : Associated (fwd (bwd ρ)) ((polyAffineAlgEquiv a b).symm (bwd ρ)) :=
      associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr h0'.ne_zero))))
    exact eq_of_monic_of_associated hfρm hρm (hA2.trans hA1')
  · intro π hπ
    have h0 := irreducible_of_mulEquiv (polyAffineAlgEquiv a b).symm.toMulEquiv
      ((mem_raySievePrimes_iff F).mp hπ).2.1
    have hlc := leadingCoeff_ne_zero.mpr h0.ne_zero
    have hdeg : (fwd π).natDegree = π.natDegree := by
      change (C ((polyAffineAlgEquiv a b).symm π).leadingCoeff⁻¹ *
        (polyAffineAlgEquiv a b).symm π).natDegree = π.natDegree
      have hne : ((polyAffineAlgEquiv a b).symm π).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
      rw [Polynomial.natDegree_C_mul hne]
      have he := polyAffineAlgEquiv_natDegree a b ((polyAffineAlgEquiv a b).symm π)
      rw [AlgEquiv.apply_symm_apply] at he
      exact he.symm
    have hdvd : π ∣ monicAffineMap a b n h ↔ fwd π ∣ h := by
      have h1 : π ∣ monicAffineMap a b n h ↔ π ∣ polyAffineAlgEquiv a b h := hu.dvd_mul_left
      have h2 : π ∣ polyAffineAlgEquiv a b h ↔ (polyAffineAlgEquiv a b).symm π ∣ h := by
        constructor
        · intro hd; simpa using map_dvd (polyAffineAlgEquiv a b).symm.toRingHom hd
        · intro hd; simpa using map_dvd (polyAffineAlgEquiv a b).toRingHom hd
      have h3 : (polyAffineAlgEquiv a b).symm π ∣ h ↔ fwd π ∣ h :=
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))).mul_left_dvd.symm
      exact h1.trans (h2.trans h3)
    rw [hdeg, if_congr hdvd rfl rfl]

/-- General-`F`, general-`slope`, general-`h` `AGL₁(F)` action mapping
`GenBranchIIRow F n u v y slope h` to `GenBranchIIRow F n u v y slope (monicAffineMap a b n h)`. -/
def GenBranchIIRow.agl1 (a : Fˣ) (b : F) (huv : u + v ≤ n)
    (r : GenBranchIIRow F n u v y slope h) :
    GenBranchIIRow F n u v y slope (monicAffineMap a b n h) where
  E := ⟨monicAffineMap a b v r.E.val, monicAffineMap_mem_M a b r.E.property⟩
  J := ⟨monicAffineMap a b u r.J.val, monicAffineMap_mem_M a b r.J.property⟩
  A0 := ⟨monicAffineMap a b (n - v) r.A0.val, monicAffineMap_mem_M a b r.A0.property⟩
  C0 := ⟨monicAffineMap a b (n - u) r.C0.val, monicAffineMap_mem_M a b r.C0.property⟩
  roughE := monicAffineMap_mem_Rough a b r.roughE
  roughJ := monicAffineMap_mem_Rough a b r.roughJ
  coprimeEJ := isCoprime_monicAffineMap r.coprimeEJ
  coprimeEh := isCoprime_monicAffineMap r.coprimeEh
  coprimeJh := isCoprime_monicAffineMap r.coprimeJh
  anchor := by
    have ha := r.anchor
    dsimp [affine] at ha ⊢
    have h1 : u + (n - u) = n := by omega
    have h2 : v + (n - v) = n := by omega
    rw [← monicAffineMap_mul, h1, ← monicAffineMap_mul, h2]
    simp only [monicAffineMap, ha, map_add, map_mul, mul_add]
    congr 1
    have hcomm : polyAffineAlgEquiv a b (Polynomial.C (slope : F)) = Polynomial.C (slope : F) := by
      change (Polynomial.C (slope : F)).comp (Polynomial.C (a : F) * X + Polynomial.C b) =
        Polynomial.C (slope : F)
      exact Polynomial.C_comp
    rw [hcomm]
    ring

theorem GenBranchIIRow.rowCorrelation_agl1 (a : Fˣ) (b : F) (huv : u + v ≤ n)
    (r : GenBranchIIRow F n u v y slope h)
    (w : F[X] → F[X] → ℂ) (ξ : AddChar (V F (n - u - v)) ℂ) :
    (r.agl1 a b huv).rowCorrelation w ξ =
      r.rowCorrelation
        (fun A J => w (monicAffineMap a b (n - v) A) (monicAffineMap a b u J))
        (ξ.compAddMonoidHom (genBoxAGL1 a b n u v).toAddMonoidHom) := by
  unfold GenBranchIIRow.rowCorrelation GenBranchIIRow.phase
  rw [← expect_equiv_eq (genBoxAGL1 a b n u v).toEquiv]
  refine Finset.expect_congr rfl fun x _ => ?_
  have hA : (r.agl1 a b huv).A (genBoxAGL1 a b n u v x) = monicAffineMap a b (n - v) (r.A x) := by
    dsimp [GenBranchIIRow.agl1, GenBranchIIRow.A, genBoxAGL1]
    rw [← monicAffineMap_mul, show u + (n - u - v) = n - v by omega]
    simp only [monicAffineMap, map_add, mul_add]
  have hC : (r.agl1 a b huv).C (genBoxAGL1 a b n u v x) = monicAffineMap a b (n - u) (r.C x) := by
    dsimp [GenBranchIIRow.agl1, GenBranchIIRow.C, genBoxAGL1]
    rw [mul_assoc, ← monicAffineMap_mul, show v + (n - u - v) = n - u by omega]
    simp only [monicAffineMap, map_add, map_mul, mul_add]
    congr 1
    have hcomm : polyAffineAlgEquiv a b (Polynomial.C (slope : F)) = Polynomial.C (slope : F) := by
      change (Polynomial.C (slope : F)).comp (Polynomial.C (a : F) * X + Polynomial.C b) =
        Polynomial.C (slope : F)
      exact Polynomial.C_comp
    rw [hcomm]
    ring
  have hRough : (r.agl1 a b huv).rowRough (genBoxAGL1 a b n u v x) = r.rowRough x := by
    unfold GenBranchIIRow.rowRough
    have hprod : (r.agl1 a b huv).A (genBoxAGL1 a b n u v x) *
        (r.agl1 a b huv).C (genBoxAGL1 a b n u v x) =
        monicAffineMap a b ((n - v) + (n - u)) (r.A x * r.C x) := by
      rw [hA, hC, monicAffineMap_mul]
    have hiff : monicAffineMap a b ((n - v) + (n - u)) (r.A x * r.C x) ∈
        Rough F ((n - v) + (n - u)) y ↔ r.A x * r.C x ∈ Rough F ((n - v) + (n - u)) y := by
      refine ⟨fun hm => ?_, monicAffineMap_mem_Rough a b⟩
      have hback := monicAffineMap_mem_Rough a⁻¹ (-((a⁻¹ : Fˣ) : F) * b) hm
      rwa [monicAffineMap_inv] at hback
    simp only [hprod, hiff]
  change ((r.agl1 a b huv).rowRough (genBoxAGL1 a b n u v x) : ℂ) *
      (w ((r.agl1 a b huv).A (genBoxAGL1 a b n u v x)) (r.agl1 a b huv).J.val *
        (moebius F ((r.agl1 a b huv).C (genBoxAGL1 a b n u v x)) : ℂ) *
        ξ (genBoxAGL1 a b n u v x)) =
    (r.rowRough x : ℂ) *
      (w (monicAffineMap a b (n - v) (r.A x)) (monicAffineMap a b u r.J.val) *
        (moebius F (r.C x) : ℂ) * ξ (genBoxAGL1 a b n u v x))
  rw [hRough, hA, hC, monicAffineMap_moebius]
  rfl

/-- On `𝔽₅` with `4 ∣ n`, every non-constant linear shift `c₁ * X + c₀` (`c₁ ∈ (ZMod 5)ˣ`)
is carried by `monicAffineMap` strictly to the canonical non-constant shift `h = X`. -/
theorem f5_linear_shift_to_X (c₁ : (ZMod 5)ˣ) (c₀ : ZMod 5)
    {n : ℕ} (h4 : 4 ∣ n) :
    monicAffineMap c₁⁻¹ (-((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) * c₀) n (C (c₁ : ZMod 5) * X + C c₀) = X := by
  have hpow : ∀ a : (ZMod 5)ˣ, (a : ZMod 5) ^ n = 1 := by
    intro a
    obtain ⟨k, rfl⟩ := h4
    have hu : a ^ 4 = 1 := by
      have hc : Fintype.card (ZMod 5)ˣ = 4 := by decide
      rw [← hc]; exact pow_card_eq_one
    rw [pow_mul, ← Units.val_pow_eq_pow_val, hu, Units.val_one, one_pow]
  rw [monicAffineMap, hpow, map_one, one_mul]
  change (C (c₁ : ZMod 5) * X + C c₀).comp
      (C ((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) * X + C (-((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) * c₀)) = X
  rw [add_comp, mul_comp, C_comp, X_comp, C_comp, mul_add, ← mul_assoc, ← map_mul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul,
    ← map_mul, show (c₁ : ZMod 5) * (-((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) * c₀) = -c₀ by
      have hmul : (c₁ : ZMod 5) * ((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (c₁ : ZMod 5) * (-((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5) * c₀)
          = -(((c₁ : ZMod 5) * ((c₁⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * c₀) := by ring
        _ = -c₀ := by rw [hmul, one_mul],
    map_neg, add_assoc, neg_add_cancel, add_zero]

end GeneralRows

/-! ## Section 3: Same-`J` Row Geometry & Unchanged-Denominator `W₀`-Slice Invariance -/

section SameJGeometry

variable {F : Type*} [Field F] {p : ℕ}

/-- A slice modulus of degree `e` consumes exactly `e` Frobenius slots because `B*` carries `L^p`. -/
theorem sameJ_slice_slots (p m e : ℕ) (hle : p * e ≤ m) :
    numFrobSlots p (m - p * e) = numFrobSlots p m - e := by
  change ((m - p * e) + (p - 1)) / p = (m + (p - 1)) / p - e
  rw [← Nat.sub_add_comm hle, Nat.sub_mul_div]

/-- Exact characteristic-`p` identity `W(E * R^(p - 1), C₀) = R^(p - 2) * W(E, R * C₀)`
for every prime `p ≥ 2` and arbitrary polynomials `E, R, C₀`. -/
theorem wronskian_mul_pow_pred [CharP F p] (hp : 2 ≤ p) (E R C₀ : F[X]) :
    CartierWronskian.wronskian (E * R ^ (p - 1)) C₀ =
      R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀) := by
  have hp1 : R ^ (p - 1) = R ^ (p - 2) * R := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  have hcast : ((p - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero F p, Nat.cast_one, zero_sub]
  unfold CartierWronskian.wronskian
  rw [derivative_mul, derivative_mul, derivative_pow, show p - 1 - 1 = p - 2 by omega, hp1,
    hcast, map_neg, map_one]
  ring

/-- Unchanged-denominator `W₀`-slice Wronskian invariance for `B* = E * R^(p - 1)` and
`C(z₀) = C₀ + λ * B* * z₀^p`: `W(B*, C(z₀)) = R^(p - 2) * W(E, R * C₀)`. -/
theorem wronskian_star_slice_eq [CharP F p] (hp : 2 ≤ p) (E R C₀ z₀ : F[X]) (lam : F) :
    let Bstar := E * R ^ (p - 1)
    CartierWronskian.wronskian Bstar (C₀ + C lam * Bstar * z₀ ^ p) =
      R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀) := by
  dsimp only
  rw [wronskian_add_char_power (p := p), wronskian_mul_pow_pred hp]

/-- Unchanged-denominator `W₀`-slice resultant invariance for monic `E, R`. -/
theorem resultant_star_slice_eq (E R C₀ z₀ : F[X]) (lam : F) (k : ℕ)
    (hE : E.Monic) (hR : R.Monic) :
    let Bstar := E * R ^ k
    Bstar.resultant (C₀ + C lam * Bstar * z₀ ^ p) = Bstar.resultant C₀ := by
  dsimp only
  rw [show C₀ + C lam * (E * R ^ k) * z₀ ^ p = C₀ + (E * R ^ k) * (C lam * z₀ ^ p) by ring]
  exact monic_resultant_add_mul _ C₀ _ (hE.mul (hR.pow k))

/-- Full `L^p`-sliced Wronskian invariance: `W(B* * L^p, C₀ + λ * B* * z₀^p) = L^p * R^(p-2) * K`
where `B* = E * R^(p - 1)` and `K = W(E, R * C₀)`. -/
theorem wronskian_star_Lpow_slice_eq [CharP F p] (hp : 2 ≤ p) (E R L C₀ z₀ : F[X]) (lam : F) :
    let Bstar := E * R ^ (p - 1)
    CartierWronskian.wronskian (Bstar * L ^ p) (C₀ + C lam * Bstar * z₀ ^ p) =
      L ^ p * R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀) := by
  dsimp only
  have hd : derivative (L ^ p) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, map_zero, zero_mul, zero_mul]
  calc
    CartierWronskian.wronskian (E * R ^ (p - 1) * L ^ p) (C₀ + C lam * (E * R ^ (p - 1)) * z₀ ^ p)
        = L ^ p * CartierWronskian.wronskian (E * R ^ (p - 1)) (C₀ + C lam * (E * R ^ (p - 1)) * z₀ ^ p) := by
            unfold CartierWronskian.wronskian; rw [derivative_mul, hd, mul_zero, add_zero]; ring
    _ = L ^ p * (R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀)) := by
            rw [wronskian_star_slice_eq hp]
    _ = L ^ p * R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀) := by ring

/-- Exact same-`J` two-copy shift preservation for arbitrary `slope`, shift `h`, and `D = R^(p-1)`. -/
theorem sameJ_twoC_shift_eq_gen (J E₁ E₂ A C₁ C₂ D h z : F[X]) (slope : Fˣ)
    (h₁ : J * C₁ = affine F slope h (E₁ * A)) (h₂ : J * C₂ = affine F slope h (E₂ * A)) :
    J * (C₁ + C (slope : F) * (D * E₁) * z ^ p) = affine F slope h (E₁ * (A + J * D * z ^ p)) ∧
    J * (C₂ + C (slope : F) * (D * E₂) * z ^ p) = affine F slope h (E₂ * (A + J * D * z ^ p)) := by
  dsimp [affine] at h₁ h₂ ⊢
  exact ⟨by linear_combination h₁, by linear_combination h₂⟩

/-- Restricting a `ScaledPowerRow` to the slice `z = z₀ + L * w` keeps its denominator fixed
and avoids the false `Res(D * L^p, newAnchor) ≠ 0` guard. -/
def sameJ_subslice_row_gen [Fact p.Prime] [CharP F p] {g g₀ : ℕ}
    (R : ScaledPowerRow F p g₀) (z₀ : V F g₀) (L : F[X]) (hL : L ≠ 0)
    (hwidth : L.natDegree + g ≤ g₀) : ScaledPowerRow F p g where
  denominator := R.denominator
  anchor := R.eval z₀.val
  multiplier := R.multiplier * L
  deg := R.deg
  deg_pos := R.deg_pos
  denominator_monic := R.denominator_monic
  resultant_ne_zero := by
    unfold ScaledPowerRow.eval
    rw [monic_resultant_add_mul _ _ _ R.denominator_monic]
    exact R.resultant_ne_zero
  wronskian_ne_zero := by
    unfold ScaledPowerRow.eval
    have he := wronskian_add_char_power (p := p) R.denominator R.anchor (R.multiplier * z₀.val) 1
    simp only [C_1, one_mul] at he
    rw [he]
    exact R.wronskian_ne_zero
  in_monic_box z := by
    let inp : V F g₀ := ⟨z₀.val + L * z.val, (V F g₀).add_mem z₀.property
      ((mem_box_mul_iff hL).mpr (mem_degreeLT.mpr ((mem_degreeLT.mp z.property).trans_le
        (by exact_mod_cast (show g ≤ g₀ - L.natDegree by omega)))))⟩
    have he : R.eval z₀.val + R.denominator * (R.multiplier * L * z.val) ^ p = R.eval inp.val := by
      change R.eval z₀.val + R.denominator * (R.multiplier * L * z.val) ^ p =
        R.anchor + R.denominator * (R.multiplier * (z₀.val + L * z.val)) ^ p
      unfold ScaledPowerRow.eval
      rw [mul_add, mul_assoc R.multiplier L z.val, add_pow_char, mul_add]
      ring
    rw [he]
    exact R.in_monic_box inp

theorem sameJ_subslice_eval_gen [Fact p.Prime] [CharP F p] {g g₀ : ℕ}
    (R : ScaledPowerRow F p g₀) (z₀ : V F g₀) (L : F[X]) (hL : L ≠ 0)
    (hwidth : L.natDegree + g ≤ g₀) (z : F[X]) :
    (sameJ_subslice_row_gen R z₀ L hL hwidth).eval z = R.eval (z₀.val + L * z) := by
  unfold sameJ_subslice_row_gen
  simp only [ScaledPowerRow.eval]
  rw [show R.multiplier * (z₀.val + L * z) = R.multiplier * z₀.val + R.multiplier * L * z by ring,
    add_pow_char]
  ring

theorem sameJ_subslice_wronskian_gen [Fact p.Prime] [CharP F p] {g g₀ : ℕ}
    (R : ScaledPowerRow F p g₀) (z₀ : V F g₀) (L : F[X]) (hL : L ≠ 0)
    (hwidth : L.natDegree + g ≤ g₀) :
    (sameJ_subslice_row_gen R z₀ L hL hwidth).W = R.W := by
  change CartierWronskian.wronskian R.denominator (R.anchor + R.denominator * (R.multiplier * z₀.val) ^ p) =
    CartierWronskian.wronskian R.denominator R.anchor
  have he := wronskian_add_char_power (p := p) R.denominator R.anchor (R.multiplier * z₀.val) 1
  simpa only [C_1, one_mul] using he

theorem sameJ_subslice_slope_gen [Fact p.Prime] [CharP F p] {g g₀ : ℕ}
    (R : ScaledPowerRow F p g₀) (z₀ : V F g₀) (L : F[X]) (hL : L ≠ 0)
    (hwidth : L.natDegree + g ≤ g₀) :
    (sameJ_subslice_row_gen R z₀ L hL hwidth).slope = R.slope * L ^ p := by
  change R.denominator * (R.multiplier * L) ^ p = R.denominator * R.multiplier ^ p * L ^ p
  rw [mul_pow, mul_assoc]

/-- Restricting an additive character to the affine slice `z₀ + L * w` incurs zero phase loss. -/
theorem sameJ_affine_slice_phase_gen [Fintype F] {g₀ : ℕ} (L : F[X]) (z₀ : V F g₀)
    (ξ : AddChar (V F g₀) ℂ) (f : V F (g₀ - L.natDegree) → ℂ) :
    ‖𝔼 w : V F (g₀ - L.natDegree), ξ (z₀ + periodMul g₀ L w) * f w‖ =
      ‖𝔼 w : V F (g₀ - L.natDegree), (ξ.compAddMonoidHom (periodMul g₀ L)) w * f w‖ := by
  have he : ∀ w : V F (g₀ - L.natDegree),
      ξ (z₀ + periodMul g₀ L w) * f w =
        ξ z₀ * ((ξ.compAddMonoidHom (periodMul g₀ L)) w * f w) := fun w => by
    change ξ (z₀ + periodMul g₀ L w) * f w = ξ z₀ * (ξ (periodMul g₀ L w) * f w)
    rw [AddChar.map_add_eq_mul, mul_assoc]
  simp_rw [he]
  rw [← Finset.mul_expect, norm_mul, AddChar.norm_apply, one_mul]

/-- An active prime `P ∤ R * L * h` dividing `W(E * R^(p-1) * L^p, C(z₀))` on a squarefree `E`
automatically divides the reduced Wronskian `K = W(E, R * C₀)`, stays outside the entire
denominator `E * R^(p-1) * L^p`, and preserves its exact multiplicity. -/
theorem sameJ_active_outside_star_denominator [PerfectField F] [CharP F p] (hp : 2 ≤ p)
    {E R L J A C₀ z₀ h P : F[X]} (slope : Fˣ)
    (hP : Prime P) (hPR : ¬ P ∣ R) (hPL : ¬ P ∣ L) (hPh : ¬ P ∣ h)
    (hR0 : R ≠ 0) (hL0 : L ≠ 0) (hK0 : CartierWronskian.wronskian E (R * C₀) ≠ 0)
    (hsfE : Squarefree E) (hrow : J * C₀ = affine F slope h (E * A))
    (hPW : P ∣ CartierWronskian.wronskian (E * R ^ (p - 1) * L ^ p)
      (C₀ + C (slope : F) * (E * R ^ (p - 1)) * z₀ ^ p)) :
    let K := CartierWronskian.wronskian E (R * C₀)
    P ∣ K ∧
    ¬ P ∣ E * R ^ (p - 1) * L ^ p ∧
    (normalizedFactors (CartierWronskian.wronskian (E * R ^ (p - 1) * L ^ p)
      (C₀ + C (slope : F) * (E * R ^ (p - 1)) * z₀ ^ p))).count P = (normalizedFactors K).count P := by
  dsimp only
  have hWeq := wronskian_star_Lpow_slice_eq hp E R L C₀ z₀ (slope : F)
  rw [hWeq] at hPW ⊢
  have hnot_Lp : ¬ P ∣ L ^ p := fun hd => hPL (hP.dvd_of_dvd_pow hd)
  have hnot_Rp2 : ¬ P ∣ R ^ (p - 2) := fun hd => hPR (hP.dvd_of_dvd_pow hd)
  have hPK : P ∣ CartierWronskian.wronskian E (R * C₀) := by
    rw [mul_assoc] at hPW
    exact (hP.dvd_mul.mp ((hP.dvd_mul.mp hPW).resolve_left hnot_Lp)).resolve_left hnot_Rp2
  have hnot_E : ¬ P ∣ E := by
    intro hPE
    have hPC : ¬ P ∣ C₀ := by
      intro hPC0
      have h1 : P ∣ J * C₀ := dvd_mul_of_dvd_right hPC0 _
      rw [hrow] at h1
      dsimp [affine] at h1
      have h2 : P ∣ C (slope : F) * (E * A) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPE _) _
      exact hPh (by simpa only [add_sub_cancel_left] using dvd_sub h1 h2)
    have hSep : IsCoprime E E.derivative :=
      (Polynomial.separable_def E).mp (PerfectField.separable_iff_squarefree.mpr hsfE)
    have hnot_E' : ¬ P ∣ E.derivative := fun hd =>
      hP.irreducible.not_isUnit (hSep.isUnit_of_dvd' hPE hd)
    have h1 : P ∣ E * (R * C₀).derivative := dvd_mul_of_dvd_left hPE _
    have h2 : P ∣ E.derivative * (R * C₀) := by
      simpa only [CartierWronskian.wronskian, sub_sub_cancel] using dvd_sub h1 hPK
    rcases hP.dvd_mul.mp h2 with hd | hd
    · exact hnot_E' hd
    · exact (hP.dvd_mul.mp hd).elim hPR hPC
  have hnot_den : ¬ P ∣ E * R ^ (p - 1) * L ^ p := by
    intro hd
    rcases hP.dvd_mul.mp hd with hd1 | hdL
    · rcases hP.dvd_mul.mp hd1 with hdE | hdR
      · exact hnot_E hdE
      · exact hPR (hP.dvd_of_dvd_pow hdR)
    · exact hnot_Lp hdL
  have hmult :
      (normalizedFactors (L ^ p * R ^ (p - 2) * CartierWronskian.wronskian E (R * C₀))).count P =
      (normalizedFactors (CartierWronskian.wronskian E (R * C₀))).count P := by
    rw [normalizedFactors_mul (mul_ne_zero (pow_ne_zero _ hL0) (pow_ne_zero _ hR0)) hK0,
      normalizedFactors_mul (pow_ne_zero _ hL0) (pow_ne_zero _ hR0),
      Multiset.count_add, Multiset.count_add]
    have h0L : (normalizedFactors (L ^ p)).count P = 0 :=
      Multiset.count_eq_zero_of_notMem fun hm => hnot_Lp (dvd_of_mem_normalizedFactors hm)
    have h0R : (normalizedFactors (R ^ (p - 2))).count P = 0 :=
      Multiset.count_eq_zero_of_notMem fun hm => hnot_Rp2 (dvd_of_mem_normalizedFactors hm)
    rw [h0L, h0R, zero_add, zero_add]
  exact ⟨hPK, hnot_den, hmult⟩

/-- Prime-wise square-witness dichotomy for arbitrary `(slope, h)`: any monic irreducible `P ∤ h`
with `P^2 ∣ A₀ * C₀` satisfies `(P^2 ∣ A₀ ∧ ¬ P ∣ J) ∨ (P^2 ∣ C₀ ∧ ¬ P ∣ E)`. -/
theorem general_shift_square_witness_at_prime {J E A₀ C₀ h P : F[X]} (slope : Fˣ)
    (hrow : J * C₀ = affine F slope h (E * A₀))
    (hPm : P.Monic) (hPi : Irreducible P) (hPh : ¬ P ∣ h) (hsq : P ^ 2 ∣ A₀ * C₀) :
    (P ^ 2 ∣ A₀ ∧ ¬ P ∣ J) ∨ (P ^ 2 ∣ C₀ ∧ ¬ P ∣ E) := by
  have hnot_both : ¬ (P ∣ A₀ ∧ P ∣ C₀) := by
    rintro ⟨hPA, hPC⟩
    have h1 : P ∣ J * C₀ := dvd_mul_of_dvd_right hPC _
    rw [hrow] at h1
    dsimp [affine] at h1
    have h2 : P ∣ C (slope : F) * (E * A₀) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hPA _) _
    have h3 : P ∣ (C (slope : F) * (E * A₀) + h) - C (slope : F) * (E * A₀) := dvd_sub h1 h2
    rw [add_sub_cancel_left] at h3
    exact hPh h3
  have _ := hPm
  by_cases hPA : P ∣ A₀
  · have hPC : ¬ P ∣ C₀ := fun hc => hnot_both ⟨hPA, hc⟩
    have hcopPC : IsCoprime (P ^ 2) C₀ := by
      have hc := hPi.prime.coprime_iff_not_dvd.mpr hPC
      simpa only [pow_two] using hc.mul_left hc
    have hP2A : P ^ 2 ∣ A₀ := hcopPC.dvd_of_dvd_mul_right hsq
    have hPJ : ¬ P ∣ J := by
      intro hd
      have h1 : P ∣ J * C₀ := dvd_mul_of_dvd_left hd _
      rw [hrow] at h1
      dsimp [affine] at h1
      have h2 : P ∣ C (slope : F) * (E * A₀) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hPA _) _
      have h3 : P ∣ (C (slope : F) * (E * A₀) + h) - C (slope : F) * (E * A₀) := dvd_sub h1 h2
      rw [add_sub_cancel_left] at h3
      exact hPh h3
    exact Or.inl ⟨hP2A, hPJ⟩
  · have hcopPA : IsCoprime (P ^ 2) A₀ := by
      have hc := hPi.prime.coprime_iff_not_dvd.mpr hPA
      simpa only [pow_two] using hc.mul_left hc
    have hP2C : P ^ 2 ∣ C₀ := hcopPA.dvd_of_dvd_mul_left hsq
    have hPC : P ∣ C₀ := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2C
    have hPE : ¬ P ∣ E := by
      intro hd
      have h1 : P ∣ J * C₀ := dvd_mul_of_dvd_right hPC _
      rw [hrow] at h1
      dsimp [affine] at h1
      have h2 : P ∣ C (slope : F) * (E * A₀) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
      have h3 : P ∣ (C (slope : F) * (E * A₀) + h) - C (slope : F) * (E * A₀) := dvd_sub h1 h2
      rw [add_sub_cancel_left] at h3
      exact hPh h3
    exact Or.inr ⟨hP2C, hPE⟩

/-- Existential square-witness theorem whenever `IsCoprime (A₀ * C₀) h` (automatic for constant
shifts `h = C c` and for every `y`-rough point when all prime factors of `h` have degree `≤ y`). -/
theorem general_shift_square_witness {J E A₀ C₀ h : F[X]} (slope : Fˣ)
    (hrow : J * C₀ = affine F slope h (E * A₀))
    (hA0 : A₀ ≠ 0) (hC0 : C₀ ≠ 0) (hcop : IsCoprime (A₀ * C₀) h)
    (hbad : ¬ Squarefree (A₀ * C₀)) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧
      ((P ^ 2 ∣ A₀ ∧ ¬ P ∣ J) ∨ (P ^ 2 ∣ C₀ ∧ ¬ P ∣ E)) := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (mul_ne_zero hA0 hC0)] at hbad
  push Not at hbad
  obtain ⟨Q, hQi, hQsq⟩ := hbad
  let P := normalize Q
  have hPm : P.Monic := monic_normalize hQi.ne_zero
  have hPi : Irreducible P := by simpa [P] using hQi
  have hPsq : P ^ 2 ∣ A₀ * C₀ :=
    (pow_dvd_pow_of_dvd (normalize_dvd_iff.mpr dvd_rfl) 2).trans (by simpa [pow_two] using hQsq)
  have hPh : ¬ P ∣ h := fun hd =>
    hPi.not_isUnit (hcop.isUnit_of_dvd' ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hPsq) hd)
  exact ⟨P, hPm, hPi, general_shift_square_witness_at_prime slope hrow hPm hPi hPh hPsq⟩

end SameJGeometry

/-! ## Section 4: General-`(F, p)` Rank-Adapted `L¹` Majorant & `Prop23FixedShiftBridge` Tail -/

section RankAdaptedMajorant

variable {F : Type*} [Field F] [Fintype F] {n u v y : ℕ} {slope : Fˣ} {h : F[X]}

/-- General long-prime sieve chart using `Chart F 0`, so it applies to every `(n, u, v)`
with `u + v < n` (not restricted to `2(u + v) ≤ n`), every `slope : Fˣ`, and every `h : F[X]`. -/
def rankLongSieveChartGen (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h) :
    Chart F 0 where
  n := n
  s := n
  c := u + v
  h := 0
  I := r.E.val * r.J.val
  hI := mul_ne_zero r.E.property.1.ne_zero r.J.property.1.ne_zero
  hs0 := by omega
  Dₐ := ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩
  Pₐ := ⟨r.E.val * r.A0.val, r.E.property.1.mul r.A0.property.1, by
    rw [natDegree_mul r.E.property.1.ne_zero r.A0.property.1.ne_zero,
      r.E.property.2, r.A0.property.2]; omega⟩
  target := -C ((slope⁻¹ : Fˣ) : F) * h
  balance := by omega
  shortD := by
    rw [natDegree_mul r.E.property.1.ne_zero r.J.property.1.ne_zero,
      r.E.property.2, r.J.property.2]; omega
  shortY := by
    rw [natDegree_mul r.E.property.1.ne_zero r.J.property.1.ne_zero,
      r.E.property.2, r.J.property.2]; omega

omit [Fintype F] in
theorem rankLongSieveChartGen_nx (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h) :
    (rankLongSieveChartGen huv r).nx = n - u - v := by
  change n - ((r.E.val * r.J.val).natDegree + 0) = n - u - v
  rw [natDegree_mul r.E.property.1.ne_zero r.J.property.1.ne_zero,
    r.E.property.2, r.J.property.2]
  omega

def rankLongSieveCoordGen (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h) :
    V F (n - u - v) ≃ (rankLongSieveChartGen huv r).XBox where
  toFun x := ⟨x.val, by
    change x.val ∈ V F (rankLongSieveChartGen huv r).nx
    rw [rankLongSieveChartGen_nx huv r]; exact x.property⟩
  invFun x := ⟨x.val, by
    have hx := x.property
    change x.val ∈ V F (rankLongSieveChartGen huv r).nx at hx
    rwa [rankLongSieveChartGen_nx huv r] at hx⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [Fintype F] in
private theorem rankLong_sieve_endpoints_gen (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (x : V F (n - u - v)) :
    (rankLongSieveChartGen huv r).P (rankLongSieveCoordGen huv r x) = r.E.val * r.A x ∧
    (rankLongSieveChartGen huv r).Q (rankLongSieveCoordGen huv r x) =
      -C ((slope⁻¹ : Fˣ) : F) * (r.J.val * r.C x) := by
  have hP : (rankLongSieveChartGen huv r).P (rankLongSieveCoordGen huv r x) = r.E.val * r.A x := by
    change r.E.val * r.A0.val + (r.E.val * r.J.val) * x.val = _
    dsimp [GenBranchIIRow.A]; ring
  have hinv : C ((slope⁻¹ : Fˣ) : F) * C (slope : F) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hAff : r.J.val * r.C x = C (slope : F) * (r.E.val * r.A x) + h := by
    simpa [affine] using r.affine_exact x
  refine ⟨hP, ?_⟩
  change -C ((slope⁻¹ : Fˣ) : F) * h -
      (rankLongSieveChartGen huv r).P (rankLongSieveCoordGen huv r x) = _
  rw [hP, hAff]
  calc -C ((slope⁻¹ : Fˣ) : F) * h - r.E.val * r.A x
      = -C ((slope⁻¹ : Fˣ) : F) * h -
          (C ((slope⁻¹ : Fˣ) : F) * C (slope : F)) * (r.E.val * r.A x) := by rw [hinv, one_mul]
    _ = -C ((slope⁻¹ : Fˣ) : F) * (C (slope : F) * (r.E.val * r.A x) + h) := by ring

private theorem rankLong_prime_data_gen (r : GenBranchIIRow F n u v y slope h)
    {π : F[X]} (hπ : π ∈ raySievePrimes F y) :
    π.Monic ∧ Irreducible π ∧ IsCoprime (r.E.val * r.J.val) π ∧ π.natDegree ≤ y := by
  obtain ⟨hm, hi, hd⟩ := (mem_raySievePrimes_iff F).mp hπ
  have hE := hi.coprime_iff_not_dvd.mpr fun hdvd =>
    not_lt_of_ge hd (r.roughE.2.2 π ⟨hm, hi⟩ hdvd)
  have hJ := hi.coprime_iff_not_dvd.mpr fun hdvd =>
    not_lt_of_ge hd (r.roughJ.2.2 π ⟨hm, hi⟩ hdvd)
  exact ⟨hm, hi, hE.symm.mul_left hJ.symm, hd⟩

theorem rankLongSieve_off_exact_gen (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h) :
    offChartPrimes (rankLongSieveChartGen huv r) y = raySievePrimes F y := by
  ext π
  constructor
  · intro hπ
    obtain ⟨hm, hi, _, hd⟩ := mem_primeBand_iff.mp (mem_filter.mp hπ).1
    exact (mem_raySievePrimes_iff F).mpr ⟨hm, hi, hd⟩
  · intro hπ
    obtain ⟨hm, hi, hcop, hd⟩ := rankLong_prime_data_gen r hπ
    exact mem_filter.mpr ⟨mem_primeBand_iff.mpr ⟨hm, hi, hi.natDegree_pos, hd⟩, hcop⟩

theorem rankLong_model_full_gen (y : ℕ) (slope : Fˣ) (h : F[X]) :
    modelAvoid (-C ((slope⁻¹ : Fˣ) : F) * h) (raySievePrimes F y) =
      roughComparisonDensity F y h := by
  rw [roughComparisonDensity_eq_modelAvoid]
  unfold modelAvoid localSurvival forbiddenCount
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : π ∣ -C ((slope⁻¹ : Fˣ) : F) * h ↔ π ∣ h := by
    rw [neg_mul, dvd_neg, (Polynomial.isUnit_C.mpr (slope⁻¹).isUnit).dvd_mul_left]
  simp only [hd]

/-- Rank-adapted long-prime upper sieve majorant on `V F (n - u - v)` omitting primes of degree `≤ 2b`. -/
def rankLongMajorantGen (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h) (b : ℕ)
    (x : V F (n - u - v)) : ℝ :=
  longRoughMajorant (rankLongSieveChartGen huv r) y (2 * b) (rankLongSieveCoordGen huv r x)

/-- General-`(F, slope, h)` long-prime majorant bounds: holds for every finite field `q ≥ 3`,
every `(n, u, v)` with `u + v < n`, and every `y` with `46 * y ≤ n - u - v`. -/
theorem rankLongMajorantGen_bounds (hq : 3 ≤ Fintype.card F) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (b : ℕ) (hy : 46 * y ≤ n - u - v) :
    (∀ x, r.rowRough x ≤ rankLongMajorantGen huv r b x) ∧
    (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r b x) ≤
      3 * roughComparisonDensity F y h * ((2 * (b : ℝ) + 1) ^ 12) := by
  let Cch := rankLongSieveChartGen huv r
  let U := offChartPrimes Cch y
  let L := longChartPrimes Cch y (2 * b)
  let S := U.filter (fun π => ¬ 2 * b < π.natDegree)
  have hU : U = raySievePrimes F y := rankLongSieve_off_exact_gen huv r
  have hT : ∀ π ∈ L, π.Monic ∧ Irreducible π ∧ IsCoprime Cch.I π ∧ π.natDegree ≤ y :=
    fun π hπ => rankLong_prime_data_gen r (hU ▸ (mem_filter.mp hπ).1)
  have hI : Cch.I.Monic := r.E.property.1.mul r.J.property.1
  have hfit : (4 * 10 + 6) * y ≤ Cch.nx := (rankLongSieveChartGen_nx huv r).symm ▸ hy
  obtain ⟨hMajor, hMean, _⟩ := dyadic_short_sieve Cch L y 10 hI hT hq hfit
  constructor
  · intro x
    refine le_trans ?_ (hMajor (rankLongSieveCoordGen huv r x))
    by_cases hx : r.A x * r.C x ∈ Rough F ((n - v) + (n - u)) y
    · have hAvoid : ∀ π ∈ L,
          ¬ π ∣ Cch.P (rankLongSieveCoordGen huv r x) * Cch.Q (rankLongSieveCoordGen huv r x) := by
        intro π hπ hDiv
        obtain ⟨hPm, hPi, hPc, hPd⟩ := hT π hπ
        obtain ⟨hA, hB⟩ := rankLong_sieve_endpoints_gen huv r x
        rw [hA, hB, show (r.E.val * r.A x) * (-C ((slope⁻¹ : Fˣ) : F) * (r.J.val * r.C x)) =
            (-C ((slope⁻¹ : Fˣ) : F)) * ((r.E.val * r.J.val) * (r.A x * r.C x)) by ring] at hDiv
        have hunit : IsUnit (-C ((slope⁻¹ : Fˣ) : F)) :=
          (Polynomial.isUnit_C.mpr (slope⁻¹).isUnit).neg
        have hDiv' : π ∣ r.A x * r.C x := hPc.symm.dvd_of_dvd_mul_left (hunit.dvd_mul_left.mp hDiv)
        exact not_lt_of_ge hPd (hx.2.2 π ⟨hPm, hPi⟩ hDiv')
      rw [avoidMask, ite_eq_left hAvoid]
      simp [GenBranchIIRow.rowRough, hx]
    · rw [GenBranchIIRow.rowRough, ite_eq_right hx, avoidMask]
      split_ifs <;> norm_num
  · have hS : S ⊆ primeBand (F := F) 1 (2 * b) := by
      intro π hπ
      obtain ⟨hm, hi, _⟩ := (mem_raySievePrimes_iff F).mp (hU ▸ (mem_filter.mp hπ).1)
      exact mem_primeBand_iff.mpr ⟨hm, hi, hi.natDegree_pos, not_lt.mp (mem_filter.mp hπ).2⟩
    have hVL0 : 0 ≤ modelAvoid Cch.target L :=
      prod_nonneg fun π _ => localSurvival_nonneg π Cch.target
    have hFloor : (1 : ℝ) / ((2 * b : ℕ) + 1 : ℝ) ^ 12 ≤ modelAvoid Cch.target S := by
      have hh := (cutoffDensityFloor_inv_poly_le (F := F) hq (2 * b)).trans
        (modelAvoid_ge_cutoffFloor Cch.target S (2 * b) hS)
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    have hProd : modelAvoid Cch.target L * modelAvoid Cch.target S = modelAvoid Cch.target U :=
      prod_filter_mul_prod_filter_not U (fun π => 2 * b < π.natDegree) _
    have hV : modelAvoid Cch.target U = roughComparisonDensity F y h := by
      rw [hU]; exact rankLong_model_full_gen y slope h
    have hL : modelAvoid Cch.target L ≤
        roughComparisonDensity F y h * (((2 * b : ℕ) : ℝ) + 1) ^ 12 := by
      have hh := mul_le_mul_of_nonneg_left hFloor hVL0
      rw [hProd, hV, mul_one_div] at hh
      exact (div_le_iff₀ (by positivity)).mp hh
    have hExp : Real.exp (relativeBlockTail 10) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num [relativeBlockTail])).trans Real.exp_one_lt_three.le
    have hRaw : (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r b x) =
        𝔼 x : Cch.XBox, dyadicUpper Cch L y 10 x :=
      Fintype.expect_equiv (rankLongSieveCoordGen huv r) _ _ (fun _ => rfl)
    rw [hRaw]
    calc
      (𝔼 x : Cch.XBox, dyadicUpper Cch L y 10 x)
          ≤ modelAvoid Cch.target L * Real.exp (relativeBlockTail 10) := hMean
      _ ≤ modelAvoid Cch.target L * 3 := mul_le_mul_of_nonneg_left hExp hVL0
      _ ≤ (roughComparisonDensity F y h * (((2 * b : ℕ) : ℝ) + 1) ^ 12) * 3 :=
            mul_le_mul_of_nonneg_right hL (by norm_num)
      _ = 3 * roughComparisonDensity F y h * ((2 * (b : ℝ) + 1) ^ 12) := by push_cast; ring

theorem rankLongMajorantGen_expansion (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (b : ℕ) (x : V F (n - u - v)) :
    rankLongMajorantGen huv r b x =
      ∑ l ∈ longChoices (rankLongSieveChartGen huv r) y (2 * b), longCoeff l *
        endpointResidueTest (rankLongSieveChartGen huv r) (longModulusFactors l)
          (longResidueTest l) (rankLongSieveCoordGen huv r x) :=
  longRoughMajorant_expansion (rankLongSieveChartGen huv r) y (2 * b)
    (rankLongSieveCoordGen huv r x)

theorem rankLongMajorantGen_eq_one (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) {b : ℕ} (hyb : y ≤ 2 * b) (x : V F (n - u - v)) :
    rankLongMajorantGen huv r b x = 1 :=
  longRoughMajorant_eq_one (rankLongSieveChartGen huv r) y (2 * b) hyb
    (rankLongSieveCoordGen huv r x)

theorem rankLongChoice_period_gen (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (b : ℕ)
    {l : LongChoice F y} (hl : l ∈ longChoices (rankLongSieveChartGen huv r) y (2 * b))
    (x : V F (n - u - v))
    (z : V F (n - u - v - (∏ π ∈ longModulusFactors l, π).natDegree)) :
    endpointResidueTest (rankLongSieveChartGen huv r) (longModulusFactors l) (longResidueTest l)
        (rankLongSieveCoordGen huv r
          (x + periodMul (n - u - v) (∏ π ∈ longModulusFactors l, π) z)) =
      endpointResidueTest (rankLongSieveChartGen huv r) (longModulusFactors l) (longResidueTest l)
        (rankLongSieveCoordGen huv r x) := by
  let u' := periodMul (n - u - v) (∏ π ∈ longModulusFactors l, π) z
  have hm : ∀ π ∈ longModulusFactors l, π.Monic := fun π hπ =>
    ((longChoice_support (rankLongSieveChartGen huv r) y (2 * b) hl).1 π hπ).1
  have hu' : (∏ π ∈ longModulusFactors l, π) ∣ (rankLongSieveCoordGen huv r u').val := ⟨z.val, rfl⟩
  rw [show rankLongSieveCoordGen huv r (x + u') =
      rankLongSieveCoordGen huv r x + rankLongSieveCoordGen huv r u' from Subtype.ext rfl]
  exact endpointResidueTest_periodic (rankLongSieveChartGen huv r) (longModulusFactors l)
    (longResidueTest l) hm _ hu' _

/-- Unconditional upper bound `𝔼[rowRough] ≤ (3/2) * V_y(h)` for every finite field `q ≥ 3`
and every `46 * y ≤ n - u - v`. -/
theorem rowRough_mean_le_three_half_V (hq : 3 ≤ Fintype.card F) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (hy : 46 * y ≤ n - u - v) :
    (𝔼 x : V F (n - u - v), r.rowRough x) ≤ (3 / 2 : ℝ) * roughComparisonDensity F y h := by
  let Cch := rankLongSieveChartGen huv r
  let U := offChartPrimes Cch y
  have hU : U = raySievePrimes F y := rankLongSieve_off_exact_gen huv r
  have hT : ∀ π ∈ U, π.Monic ∧ Irreducible π ∧ IsCoprime Cch.I π ∧ π.natDegree ≤ y :=
    fun π hπ => rankLong_prime_data_gen r (hU ▸ hπ)
  have hI : Cch.I.Monic := r.E.property.1.mul r.J.property.1
  have hfit : (4 * 10 + 6) * y ≤ Cch.nx := (rankLongSieveChartGen_nx huv r).symm ▸ hy
  obtain ⟨_, _, hE⟩ := dyadic_short_sieve Cch U y 10 hI hT hq hfit
  have hExp : Real.exp (relativeBlockTail 10) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num [relativeBlockTail])).trans Real.exp_one_lt_three.le
  have hSmall : relativeBlockTail 10 * Real.exp (relativeBlockTail 10) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hExp (by unfold relativeBlockTail; positivity)).trans
      (by norm_num [relativeBlockTail])
  have hV : modelAvoid Cch.target U = roughComparisonDensity F y h := by
    rw [hU]; exact rankLong_model_full_gen y slope h
  have hV0 : 0 ≤ roughComparisonDensity F y h := (roughComparisonDensity_pos F hq y h).le
  have hLe : ∀ x : V F (n - u - v), r.rowRough x ≤ avoidMask Cch U (rankLongSieveCoordGen huv r x) := by
    intro x
    by_cases hx : r.A x * r.C x ∈ Rough F ((n - v) + (n - u)) y
    · have hAvoid : ∀ π ∈ U,
          ¬ π ∣ Cch.P (rankLongSieveCoordGen huv r x) * Cch.Q (rankLongSieveCoordGen huv r x) := by
        intro π hπ hDiv
        obtain ⟨hPm, hPi, hPc, hPd⟩ := hT π hπ
        obtain ⟨hA, hB⟩ := rankLong_sieve_endpoints_gen huv r x
        rw [hA, hB, show (r.E.val * r.A x) * (-C ((slope⁻¹ : Fˣ) : F) * (r.J.val * r.C x)) =
            (-C ((slope⁻¹ : Fˣ) : F)) * ((r.E.val * r.J.val) * (r.A x * r.C x)) by ring] at hDiv
        have hunit : IsUnit (-C ((slope⁻¹ : Fˣ) : F)) :=
          (Polynomial.isUnit_C.mpr (slope⁻¹).isUnit).neg
        exact not_lt_of_ge hPd (hx.2.2 π ⟨hPm, hPi⟩ (hPc.symm.dvd_of_dvd_mul_left (hunit.dvd_mul_left.mp hDiv)))
      rw [avoidMask, ite_eq_left hAvoid]; simp [GenBranchIIRow.rowRough, hx]
    · rw [GenBranchIIRow.rowRough, ite_eq_right hx, avoidMask]; split_ifs <;> norm_num
  have hRaw : (𝔼 x : V F (n - u - v), avoidMask Cch U (rankLongSieveCoordGen huv r x)) =
      𝔼 x : Cch.XBox, avoidMask Cch U x :=
    Fintype.expect_equiv (rankLongSieveCoordGen huv r) _ _ (fun _ => rfl)
  rw [hV, mul_assoc] at hE
  have hAbs := (abs_le.mp (hE.trans (mul_le_mul_of_nonneg_left hSmall hV0))).2
  calc
    (𝔼 x : V F (n - u - v), r.rowRough x)
        ≤ 𝔼 x : V F (n - u - v), avoidMask Cch U (rankLongSieveCoordGen huv r x) :=
          Finset.expect_le_expect fun x _ => hLe x
    _ = 𝔼 x : Cch.XBox, avoidMask Cch U x := hRaw
    _ ≤ (3 / 2 : ℝ) * roughComparisonDensity F y h := by linarith

/-- Direct wiring of `Prop23FixedShiftBridge.rank_adapted_majorant_l1_deweight` to
`GenBranchIIRow` and `rankLongMajorantGen`. -/
theorem gen_rank_adapted_l1_deweight {ι : Type*} (B : Finset ι)
    (huv : u + v < n) (r : GenBranchIIRow F n u v y slope h)
    (bCut : ι → ℕ) (g : V F (n - u - v) → ℝ) (gb : ι → V F (n - u - v) → ℝ)
    (M τ : ι → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hroughMean : (𝔼 x : V F (n - u - v), r.rowRough x) = ρ)
    (hdecomp : ∀ x, g x = ∑ j ∈ B, gb j x)
    (hM : ∀ j ∈ B, 0 ≤ M j) (hτ : ∀ j ∈ B, 0 ≤ τ j)
    (hL2 : ∀ j ∈ B,
      (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r (bCut j) x * (gb j x) ^ 2) ≤
        M j * ρ * τ j)
    (hq : 3 ≤ Fintype.card F) (hy : 46 * y ≤ n - u - v) :
    (𝔼 x : V F (n - u - v), r.rowRough x * |g x|) ≤ ρ * ∑ j ∈ B, Real.sqrt (M j * τ j) := by
  exact rank_adapted_majorant_l1_deweight B r.rowRough g gb
    (fun j => rankLongMajorantGen huv r (bCut j)) M τ ρ hρ
    r.rowRough_nonneg r.rowRough_le_one hroughMean hdecomp
    (fun j _ x => (rankLongMajorantGen_bounds hq huv r (bCut j) hy).1 x)
    hM hτ hL2

/-- Exact `V_y(h)`-scale rank-adapted `L¹` deweighting bound (does not require matching `ρ` to a
lower bound on squarefreeness): `𝔼[rowRough * |g|] ≤ V_y(h) * ∑_{j ∈ B} √((9/2) * (2b_j + 1)^12 * τ_j)`. -/
theorem gen_rank_adapted_l1_bound_Vy {ι : Type*} (B : Finset ι)
    (hq : 3 ≤ Fintype.card F) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (hy : 46 * y ≤ n - u - v)
    (bCut : ι → ℕ) (g : V F (n - u - v) → ℝ) (gb : ι → V F (n - u - v) → ℝ)
    (τ : ι → ℝ)
    (hdecomp : ∀ x, g x = ∑ j ∈ B, gb j x)
    (_hτ : ∀ j ∈ B, 0 ≤ τ j)
    (hL2 : ∀ j ∈ B,
      (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r (bCut j) x * (gb j x) ^ 2) ≤
        3 * roughComparisonDensity F y h * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) :
    (𝔼 x : V F (n - u - v), r.rowRough x * |g x|) ≤
      roughComparisonDensity F y h *
        ∑ j ∈ B, Real.sqrt ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) := by
  let Vy := roughComparisonDensity F y h
  have hV0 : 0 ≤ Vy := (roughComparisonDensity_pos F hq y h).le
  have hband : ∀ j ∈ B,
      (𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) ≤
        Vy * Real.sqrt ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) := by
    intro j hj
    have hcard_pos : (0 : ℝ) < (Fintype.card (V F (n - u - v)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcs : (𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) ≤
        Real.sqrt (𝔼 x : V F (n - u - v), r.rowRough x) *
          Real.sqrt (𝔼 x : V F (n - u - v), r.rowRough x * (gb j x) ^ 2) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card,
        Real.sqrt_div (sum_nonneg fun x _ => r.rowRough_nonneg x),
        Real.sqrt_div (sum_nonneg fun x _ => mul_nonneg (r.rowRough_nonneg x) (sq_nonneg _)),
        div_mul_div_comm, Real.mul_self_sqrt hcard_pos.le]
      apply div_le_div_of_nonneg_right _ hcard_pos.le
      calc
        ∑ x : V F (n - u - v), r.rowRough x * |gb j x|
            = ∑ x : V F (n - u - v),
                Real.sqrt (r.rowRough x) * (Real.sqrt (r.rowRough x) * |gb j x|) := by
                  refine sum_congr rfl fun x _ => ?_
                  rw [← mul_assoc, Real.mul_self_sqrt (r.rowRough_nonneg x)]
        _ ≤ Real.sqrt (∑ x : V F (n - u - v), (Real.sqrt (r.rowRough x)) ^ 2) *
              Real.sqrt (∑ x : V F (n - u - v), (Real.sqrt (r.rowRough x) * |gb j x|) ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt univ _ _
        _ = Real.sqrt (∑ x : V F (n - u - v), r.rowRough x) *
              Real.sqrt (∑ x : V F (n - u - v), r.rowRough x * (gb j x) ^ 2) := by
                congr 1
                · congr 1; exact sum_congr rfl fun x _ => Real.sq_sqrt (r.rowRough_nonneg x)
                · congr 1; exact sum_congr rfl fun x _ => by
                    rw [mul_pow, Real.sq_sqrt (r.rowRough_nonneg x), sq_abs]
    have hMaj := (rankLongMajorantGen_bounds hq huv r (bCut j) hy).1
    have hleW : (𝔼 x : V F (n - u - v), r.rowRough x * (gb j x) ^ 2) ≤
        𝔼 x : V F (n - u - v), rankLongMajorantGen huv r (bCut j) x * (gb j x) ^ 2 :=
      Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hMaj x) (sq_nonneg _)
    have hμ := rowRough_mean_le_three_half_V hq huv r hy
    calc
      (𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|)
          ≤ Real.sqrt ((3 / 2 : ℝ) * Vy) *
              Real.sqrt (3 * Vy * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) :=
            hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hμ)
              (Real.sqrt_le_sqrt (hleW.trans (hL2 j hj)))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt (((3 / 2 : ℝ) * Vy) * (3 * Vy * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j)) :=
            (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (Vy ^ 2 * ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j)) := by
            congr 1; ring
      _ = Vy * Real.sqrt ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) := by
            rw [Real.sqrt_mul (sq_nonneg Vy), Real.sqrt_sq hV0]
  calc
    (𝔼 x : V F (n - u - v), r.rowRough x * |g x|)
        ≤ 𝔼 x : V F (n - u - v), ∑ j ∈ B, r.rowRough x * |gb j x| := by
          refine Finset.expect_le_expect fun x _ => ?_
          rw [hdecomp x, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (r.rowRough_nonneg x)
    _ = ∑ j ∈ B, 𝔼 x : V F (n - u - v), r.rowRough x * |gb j x| := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ j ∈ B, Vy * Real.sqrt ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) :=
          sum_le_sum hband
    _ = Vy * ∑ j ∈ B, Real.sqrt ((9 / 2 : ℝ) * ((2 * (bCut j : ℝ) + 1) ^ 12) * τ j) := by
          rw [← mul_sum]

/-- Exact per-band `O_q(V_y(h) * (2j + 1)^6 * q^{-η' j})` rank-tail bound once the band energy
satisfies `τ(j) ≤ C_τ * q^{-2η' j}`. -/
theorem gen_rank_band_tail_decay (hq : 3 ≤ Fintype.card F) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (hy : 46 * y ≤ n - u - v)
    (j : ℕ) (gb : V F (n - u - v) → ℝ) (Cτ η' : ℝ) (hCτ : 0 ≤ Cτ)
    (hL2 : (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r j x * (gb x) ^ 2) ≤
      3 * roughComparisonDensity F y h * ((2 * (j : ℝ) + 1) ^ 12) *
        (Cτ * (Fintype.card F : ℝ) ^ (-(2 * η' * (j : ℝ))))) :
    (𝔼 x : V F (n - u - v), r.rowRough x * |gb x|) ≤
      Real.sqrt ((9 / 2 : ℝ) * Cτ) * roughComparisonDensity F y h *
        (2 * (j : ℝ) + 1) ^ 6 * (Fintype.card F : ℝ) ^ (-(η' * (j : ℝ))) := by
  let q : ℝ := Fintype.card F
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hτ : 0 ≤ Cτ * q ^ (-(2 * η' * (j : ℝ))) := mul_nonneg hCτ (Real.rpow_nonneg hqpos.le _)
  have hb := gen_rank_adapted_l1_bound_Vy ({j} : Finset ℕ) hq huv r hy
    (fun k => k) gb (fun _ => gb) (fun _ => Cτ * q ^ (-(2 * η' * (j : ℝ))))
    (fun _ => by simp) (fun _ _ => hτ) (fun _ hk => by
      simp only [mem_singleton] at hk; subst hk; exact hL2)
  rw [Finset.sum_singleton] at hb
  refine hb.trans_eq ?_
  have hpow_sq : (q ^ (-(η' * (j : ℝ)))) ^ 2 = q ^ (-(2 * η' * (j : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    congr 1; push_cast; ring
  have hsq : (9 / 2 : ℝ) * (2 * (j : ℝ) + 1) ^ 12 * (Cτ * q ^ (-(2 * η' * (j : ℝ)))) =
      ((9 / 2 : ℝ) * Cτ) * (((2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))) ^ 2) := by
    rw [mul_pow, ← pow_mul, hpow_sq]; ring
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- Uniform explicit tail sum over all `j ∈ [J₀, J₀ + M)`:
`∑ (2j + 1)^6 q^{-η' j} ≤ C(q, η') * (2J₀ + 1)^6 * q^{-η' J₀}` with `C(q, η')` independent of
`J₀, M, y, h, slope, n, u, v`. -/
theorem gen_rank_tail_sum_bound {q : ℝ} (hq : 2 ≤ q) {η' : ℝ} (hη' : 0 < η') (J₀ M : ℕ) :
    let α : ℝ := η' * Real.log q / 24
    let C : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
    0 < C ∧
    (∑ j ∈ Finset.Ico J₀ (J₀ + M), (2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))) ≤
      C * (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  dsimp only
  set α : ℝ := η' * Real.log q / 24 with hα_def
  have hα : 0 < α := by positivity
  set r : ℝ := q ^ (-(η' / 2)) with hr_def
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hCpos : 0 < Real.exp (6 * α) / (α ^ 6 * (1 - r)) :=
    div_pos (Real.exp_pos _) (mul_pos (pow_pos hα 6) (sub_pos.mpr hr1))
  refine ⟨hCpos, ?_⟩
  have hstep : ∀ k : ℕ, (2 * (k : ℝ) + 1) ^ 6 * q ^ (-(η' * (k : ℝ))) ≤
      (Real.exp (6 * α) / α ^ 6) * r ^ k := by
    intro k
    have hlin : α * (2 * (k : ℝ) + 1) ≤ Real.exp (α * (2 * (k : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (α * (2 * (k : ℝ) + 1))]
    have hpow6 : α ^ 6 * (2 * (k : ℝ) + 1) ^ 6 ≤ Real.exp (6 * α * (2 * (k : ℝ) + 1)) := by
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) hlin 6).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h12 : 6 * α * (2 * (k : ℝ) + 1) = 6 * α + (η' / 2) * (k : ℝ) * Real.log q := by
      rw [hα_def]; ring
    have hexp_eq : Real.exp (6 * α * (2 * (k : ℝ) + 1)) =
        Real.exp (6 * α) * q ^ ((η' / 2) * (k : ℝ)) := by
      rw [h12, Real.exp_add, Real.rpow_def_of_pos hq0]
      congr 2; ring
    have hbound : (2 * (k : ℝ) + 1) ^ 6 ≤
        (Real.exp (6 * α) / α ^ 6) * q ^ ((η' / 2) * (k : ℝ)) := by
      rw [hexp_eq] at hpow6
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα 6)]
      linarith
    have hmul : q ^ ((η' / 2) * (k : ℝ)) * q ^ (-(η' * (k : ℝ))) = r ^ k := by
      rw [← Real.rpow_add hq0, hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1; ring
    calc
      (2 * (k : ℝ) + 1) ^ 6 * q ^ (-(η' * (k : ℝ)))
          ≤ ((Real.exp (6 * α) / α ^ 6) * q ^ ((η' / 2) * (k : ℝ))) * q ^ (-(η' * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hq0.le _)
      _ = (Real.exp (6 * α) / α ^ 6) * r ^ k := by rw [mul_assoc, hmul]
  have hshift :
      (∑ j ∈ Finset.Ico J₀ (J₀ + M), (2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))) =
        ∑ k ∈ Finset.range M, (2 * ((J₀ + k : ℕ) : ℝ) + 1) ^ 6 * q ^ (-(η' * ((J₀ + k : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun j _ => j - J₀) ?_ ?_ ?_ ?_
    · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact mem_range.mpr (by omega)
    · intro a ha b hb he
      obtain ⟨ha1, _⟩ := mem_Ico.mp ha; obtain ⟨hb1, _⟩ := mem_Ico.mp hb; omega
    · intro k hk
      refine ⟨J₀ + k, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩
    · intro j hj; obtain ⟨h1, _⟩ := mem_Ico.mp hj; rw [Nat.add_sub_cancel' h1]
  have hgeom : (∑ k ∈ Finset.range M, r ^ k) ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr1.ne]
    have hrM : 0 ≤ r ^ M := pow_nonneg hr0.le M
    have hdiv : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
      rw [← neg_div_neg_eq]; ring
    rw [hdiv, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr1).le
  rw [hshift]
  calc
    ∑ k ∈ Finset.range M, (2 * ((J₀ + k : ℕ) : ℝ) + 1) ^ 6 * q ^ (-(η' * ((J₀ + k : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.range M,
            ((2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) *
              ((2 * (k : ℝ) + 1) ^ 6 * q ^ (-(η' * (k : ℝ)))) := by
          refine sum_le_sum fun k _ => ?_
          have hpoly : 2 * ((J₀ + k : ℕ) : ℝ) + 1 ≤ (2 * (J₀ : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) J₀, Nat.cast_nonneg (α := ℝ) k]
          have hpow := pow_le_pow_left₀ (by positivity) hpoly 6
          rw [mul_pow] at hpow
          have hexp : q ^ (-(η' * ((J₀ + k : ℕ) : ℝ))) =
              q ^ (-(η' * (J₀ : ℝ))) * q ^ (-(η' * (k : ℝ))) := by
            rw [← Real.rpow_add hq0]; congr 1; push_cast; ring
          rw [hexp]
          have hnn : 0 ≤ q ^ (-(η' * (J₀ : ℝ))) * q ^ (-(η' * (k : ℝ))) :=
            mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg hq0.le _)
          have hm := mul_le_mul_of_nonneg_right hpow hnn
          linarith
    _ = ((2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) *
          ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) ^ 6 * q ^ (-(η' * (k : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ ((2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) *
          ((Real.exp (6 * α) / α ^ 6) * ∑ k ∈ Finset.range M, r ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]
          exact sum_le_sum fun k _ => hstep k
    _ ≤ ((2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) *
          ((Real.exp (6 * α) / α ^ 6) * (1 - r)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Real.exp (6 * α) / (α ^ 6 * (1 - r))) *
          (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) := by
          have ha6 : α ^ 6 ≠ 0 := pow_ne_zero 6 hα.ne'
          have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
          field_simp [ha6, h1r]

/-- Rewrites the general-`q` rank-rarity base `((q - 1) / q)^m` identically as `q^{-η_q * m}`
with strictly positive exponent `η_q = log(q / (q - 1)) / log q > 0` for every `q ≥ 2`. -/
theorem gen_rank_rarity_base_pow {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    let ηq : ℝ := Real.log (q / (q - 1)) / Real.log q
    0 < ηq ∧ ((q - 1) / q) ^ m = q ^ (-(ηq * (m : ℝ))) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog_ratio : 0 < Real.log (q / (q - 1)) :=
    Real.log_pos ((one_lt_div hqm1).mpr (by linarith))
  refine ⟨div_pos hlog_ratio hlog, ?_⟩
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hqm1 hq0), Real.rpow_def_of_pos hq0]
  congr 1
  have hneg : Real.log ((q - 1) / q) = -Real.log (q / (q - 1)) := by
    rw [← Real.log_inv, inv_div]
  rw [hneg]
  field_simp [hlog.ne']

/-- Direct bridge to `Prop23FixedShiftBridge.signed_deweighting_with_subset_weight` and
`prop23_cell_sum_total_bound` for a finite family of subset-weighted `GenBranchIIRow` correlations. -/
theorem gen_signed_deweighting_prop23_bridge {ι Ω : Type*} [Fintype Ω]
    (Γ : Finset ι) (c : ι → ℝ) (w : ι → ℝ) (C N A W E : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hc : ∀ γ ∈ Γ, |c γ| ≤ C)
    (hMass : ∑ γ ∈ Γ, w γ ≤ W)
    (rough W₀ f g gProj a : ι → Ω → ℝ)
    (γ_inv_lb Gmax ε_deweight δ_sieve ε_pellet : ι → ℝ)
    (hγ : ∀ γ ∈ Γ, 0 < γ_inv_lb γ) (hGmax : ∀ γ ∈ Γ, 0 ≤ Gmax γ)
    (hrough0 : ∀ γ ∈ Γ, ∀ x, 0 ≤ rough γ x)
    (hW₀ : ∀ γ ∈ Γ, ∀ x, rough γ x ≤ W₀ γ x)
    (hf : ∀ γ ∈ Γ, ∀ x, |f γ x| ≤ 1)
    (hg0 : ∀ γ ∈ Γ, ∀ x, 0 ≤ g γ x) (hgMax : ∀ γ ∈ Γ, ∀ x, g γ x ≤ Gmax γ)
    (ha0 : ∀ γ ∈ Γ, ∀ x, 0 ≤ a γ x) (haMax : ∀ γ ∈ Γ, ∀ x, a γ x ≤ (γ_inv_lb γ)⁻¹)
    (hinv : ∀ γ ∈ Γ, ∀ x, a γ x * gProj γ x = 1)
    (hDeweight : ∀ γ ∈ Γ, (𝔼 x : Ω, rough γ x * |g γ x - gProj γ x|) ≤ ε_deweight γ * w γ)
    (hSieve : ∀ γ ∈ Γ, (𝔼 x : Ω, (W₀ γ x - rough γ x)) ≤ δ_sieve γ * w γ)
    (hPellet : ∀ γ ∈ Γ, |𝔼 x : Ω, W₀ γ x * f γ x * a γ x * g γ x| ≤ ε_pellet γ)
    (hBudget : ∀ γ ∈ Γ,
      (γ_inv_lb γ)⁻¹ * ε_deweight γ * w γ +
        (γ_inv_lb γ)⁻¹ * Gmax γ * δ_sieve γ * w γ + ε_pellet γ ≤ A * w γ + E) :
    |N * ∑ γ ∈ Γ, c γ * (𝔼 x : Ω, rough γ x * f γ x)| ≤
      C * N * (A * W + (Γ.card : ℝ) * E) := by
  refine prop23_cell_sum_total_bound Γ c w (fun γ => 𝔼 x : Ω, rough γ x * f γ x) C N A W E
    hC hN hA hc (fun γ hγm => ?_) hMass
  have h1 := signed_deweighting_with_subset_weight (c_S := (1 : ℝ)) (C := 1) (by norm_num)
    (rough γ) (W₀ γ) (f γ) (g γ) (gProj γ) (a γ)
    (γ_inv_lb γ) (Gmax γ) (w γ) (ε_deweight γ) (δ_sieve γ) (ε_pellet γ)
    zero_le_one (hγ γ hγm) (hGmax γ hγm) (hrough0 γ hγm) (hW₀ γ hγm) (hf γ hγm)
    (hg0 γ hγm) (hgMax γ hγm) (ha0 γ hγm) (haMax γ hγm) (hinv γ hγm)
    (hDeweight γ hγm) (hSieve γ hγm) (hPellet γ hγm)
  rw [one_mul, one_mul] at h1
  exact h1.trans (hBudget γ hγm)

end RankAdaptedMajorant

/-! ## Section 5: General-`(F, p)` Prime-Square Exponent, Top-Digit Count,
Tiny-Factor Euler Tail, and Unconditional Active-Prime Stepanov Closure -/

section OddClosure

/-! ### 5a. General-`p` weighted `W₀` prime-square exponent (`p ≥ 5`) -/

private theorem sub_numFrobSlots_three_mul {p d : ℕ} (hp : 4 ≤ p) :
    d - numFrobSlots p (3 * d) = ((p - 3) * d) / p ∧ numFrobSlots p (3 * d) ≤ d := by
  have hle : numFrobSlots p (3 * d) ≤ d := by
    change (3 * d + (p - 1)) / p ≤ d
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p)]
    nlinarith
  refine ⟨?_, hle⟩
  change d - (3 * d + (p - 1)) / p = ((p - 3) * d) / p
  have hpos : 0 < p := by omega
  set q₁ := (3 * d + (p - 1)) / p
  set r₁ := (3 * d + (p - 1)) % p
  have hdiv : 3 * d + (p - 1) = p * q₁ + r₁ := (Nat.div_add_mod _ _).symm
  have hr₁ : r₁ < p := Nat.mod_lt _ hpos
  have heq : (p - 3) * d = p * (d - q₁) + (p - 1 - r₁) := by
    have hdivZ : (3 : ℤ) * d + (p - 1) = p * q₁ + r₁ := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hdiv
      push_cast [show 1 ≤ p by omega] at this
      exact this
    have hq₁_le : q₁ ≤ d := hle
    have hp3 : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    have hdq : ((d - q₁ : ℕ) : ℤ) = (d : ℤ) - q₁ := by omega
    have hpr : ((p - 1 - r₁ : ℕ) : ℤ) = (p : ℤ) - 1 - r₁ := by omega
    have hZ : (((p - 3) * d : ℕ) : ℤ) = ((p * (d - q₁) + (p - 1 - r₁) : ℕ) : ℤ) := by
      push_cast [hp3, hdq, hpr]; linarith
    exact_mod_cast hZ
  rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : p - 1 - r₁ < p), add_zero]

/-- Exact normalized prime-square exponent for every prime `p ≥ 5` (in fact all `p ≥ 4`):
`q^d * (q^(m - 3d + (d + numFrobSlots p (3d))) / q^m) = (q^(((p - 3) * d) / p))⁻¹`. -/
theorem selected_square_exponent_gen {p m d : ℕ} (hp : 4 ≤ p) (h : 3 * d ≤ m)
    {q : ℝ} (hq : q ≠ 0) :
    q ^ d * (q ^ (m - 3 * d + (d + numFrobSlots p (3 * d))) / q ^ m) =
      (q ^ (((p - 3) * d) / p))⁻¹ := by
  obtain ⟨hsub, hle⟩ := sub_numFrobSlots_three_mul (d := d) hp
  have hs : d + (m - 3 * d + (d + numFrobSlots p (3 * d))) + ((p - 3) * d) / p = m := by omega
  have hq' : q ^ m = q ^ (d + (m - 3 * d + (d + numFrobSlots p (3 * d)))) *
      q ^ (((p - 3) * d) / p) := by
    rw [← pow_add, hs]
  rw [← mul_div_assoc, ← pow_add, hq', div_mul_eq_div_div, div_self (pow_ne_zero _ hq), one_div]

/-- Strict negativity `-2s + ⌈3s/p⌉ ≤ -1 < 0` for ALL `p ≥ 5` and ALL `s ≥ 1`. -/
theorem selected_square_exponent_strict_neg {p s : ℕ} (hp : 5 ≤ p) (hs : 1 ≤ s) :
    (numFrobSlots p (3 * s) : ℤ) - 2 * (s : ℤ) ≤ -1 := by
  have hlt : numFrobSlots p (3 * s) < 2 * s := by
    change (3 * s + (p - 1)) / p < 2 * s
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
    have : 2 * s * p = (2 * p) * s := by ring
    rw [this]
    have hps : p ≤ p * s := Nat.le_mul_of_pos_right p (by omega)
    have hadd : (p + 3) * s ≤ (2 * p) * s := Nat.mul_le_mul_right s (by omega)
    have hlin : 3 * s + (p - 1) < (p + 3) * s := by
      have : (p + 3) * s = p * s + 3 * s := by ring
      omega
    exact lt_of_lt_of_le hlin hadd
  omega

/-- Monotonicity against `p = 5`: for all `p ≥ 5` and all `d : ℕ`, `(2 * d) / 5 ≤ ((p - 3) * d) / p`,
so the saving at characteristic `p` is at least as strong as at `p = 5`. -/
theorem selected_square_exponent_ge_p5 {p d : ℕ} (hp : 5 ≤ p) :
    (2 * d) / 5 ≤ ((p - 3) * d) / p := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
  have h1 : 5 * ((2 * d) / 5) ≤ 2 * d := Nat.mul_div_le (2 * d) 5
  have h2 : p * ((2 * d) / 5) ≤ 5 * ((p - 3) * d) / 5 := by
    have h3 : 2 * p ≤ 5 * (p - 3) := by omega
    calc p * ((2 * d) / 5) ≤ p * (2 * d) / 5 := by
            have := Nat.mul_le_mul_left p h1
            rw [show p * (5 * ((2 * d) / 5)) = 5 * (p * ((2 * d) / 5)) by ring] at this
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by linarith)
      _ = (2 * p) * d / 5 := by ring_nf
      _ ≤ (5 * (p - 3)) * d / 5 := Nat.div_le_div_right (Nat.mul_le_mul_right d h3)
      _ = 5 * ((p - 3) * d) / 5 := by ring_nf
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 5)] at h2
  rw [mul_comm]
  exact h2

/-- Sharpness of `p ≥ 5`: at `p = 3`, `d - numFrobSlots 3 (3 * d) = 0` vanishes identically. -/
theorem selected_square_exponent_char3_obstruction (d : ℕ) :
    d - numFrobSlots 3 (3 * d) = 0 := by
  change d - (3 * d + 2) / 3 = 0
  omega

/-! ### 5b. General-`(F, p)` non-resonant top-digit count -/

theorem selected_wronskian_leading_coeff_gen {F : Type*} [Field F]
    (B U : F[X]) (hb : 0 < B.natDegree) (hu : 0 < U.natDegree) :
    (CartierWronskian.wronskian B U).coeff (B.natDegree + U.natDegree - 1) =
      B.leadingCoeff * U.leadingCoeff * ((U.natDegree : F) - (B.natDegree : F)) := by
  let b := B.natDegree
  let j := U.natDegree
  change (CartierWronskian.wronskian B U).coeff (b + j - 1) = B.coeff b * U.coeff j * ((j : F) - (b : F))
  have hB' : B.derivative.natDegree ≤ b - 1 := natDegree_derivative_le _
  have hU' : U.derivative.natDegree ≤ j - 1 := natDegree_derivative_le _
  rw [CartierWronskian.wronskian, coeff_sub]
  rw [show b + j - 1 = b + (j - 1) by omega, coeff_mul_add_eq_of_natDegree_le le_rfl hU']
  rw [show b + (j - 1) = (b - 1) + j by omega, coeff_mul_add_eq_of_natDegree_le hB' le_rfl]
  rw [coeff_derivative, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ j),
    Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  ring

theorem selected_top_drop_card_gen {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (B G C₀ : F[X]) (hb : 0 < B.natDegree) (hg : 0 < G.natDegree)
    (cutoff : ℕ) (S : Finset (Fin m))
    (hS : ∀ j ∈ S, cutoff ≤ B.natDegree + G.natDegree + j.val - 1 ∧
      (((G.natDegree + j.val : ℕ) : F) - (B.natDegree : F)) ≠ 0) :
    Nat.card {x : V F m // (CartierWronskian.wronskian B (C₀ + G * x.val)).degree < (cutoff : WithBot ℕ)} ≤
      (Fintype.card F) ^ (m - S.card) := by
  let Z := {x : V F m // (CartierWronskian.wronskian B (C₀ + G * x.val)).degree < (cutoff : WithBot ℕ)}
  let I := {i : Fin m // i ∉ S}
  let f (x : Z) (i : I) := x.1.1.coeff i.1.val
  have hI : Fintype.card I = m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext; apply Subtype.ext
    by_contra hne
    let δ := x.1.1 - y.1.1
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    have hm : δ ∈ V F m := (V F m).sub_mem x.1.2 y.1.2
    have hj : δ.natDegree < m := by
      have hh := mem_degreeLT.mp hm
      rw [degree_eq_natDegree hδ] at hh
      exact_mod_cast hh
    let j : Fin m := ⟨δ.natDegree, hj⟩
    have hcoeff : δ.coeff j.val ≠ 0 := leadingCoeff_ne_zero.mpr hδ
    have hjS : j ∈ S := by
      by_contra hjS
      have hh := congrFun hxy ⟨j, hjS⟩
      change x.1.1.coeff j.val = y.1.1.coeff j.val at hh
      exact hcoeff (by dsimp [δ]; rw [hh, sub_self])
    have hg0 : G ≠ 0 := fun hh => by simp [hh] at hg
    have hB0 : B ≠ 0 := fun hh => by simp [hh] at hb
    have hd : (G * δ).natDegree = G.natDegree + j.val := natDegree_mul hg0 hδ
    have hd0 : 0 < (G * δ).natDegree := by rw [hd]; omega
    let k := B.natDegree + G.natDegree + j.val - 1
    have hnonzero : (CartierWronskian.wronskian B (G * δ)).coeff k ≠ 0 := by
      have hk : k = B.natDegree + (G * δ).natDegree - 1 := by dsimp [k]; rw [hd]; omega
      rw [hk, selected_wronskian_leading_coeff_gen B _ hb hd0, hd, leadingCoeff_mul]
      exact mul_ne_zero
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hB0)
          (mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hδ)))
        (hS j hjS).2
    have hx : (CartierWronskian.wronskian B (C₀ + G * x.1.1)).coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (x.2.trans_le (by exact_mod_cast (hS j hjS).1))
    have hy : (CartierWronskian.wronskian B (C₀ + G * y.1.1)).coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (y.2.trans_le (by exact_mod_cast (hS j hjS).1))
    have hdiff : CartierWronskian.wronskian B (G * δ) =
        CartierWronskian.wronskian B (C₀ + G * x.1.1) - CartierWronskian.wronskian B (C₀ + G * y.1.1) := by
      simp only [CartierWronskian.wronskian, δ, derivative_mul, derivative_add, derivative_sub]; ring
    exact hnonzero (by rw [hdiff, coeff_sub, hx, hy, sub_self])
  calc
    Nat.card Z ≤ Nat.card (I → F) := Nat.card_le_card_of_injective f hf
    _ = (Fintype.card F) ^ (m - S.card) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, hI]

/-- Exact combinatorial lower bound: among any `T₁` consecutive top digits in characteristic `p`,
at least `⌊(p - 1) * T₁ / p⌋` are non-resonant (`a + j ≢ b mod p`). -/
theorem nonresonant_top_digits_card_ge {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) (a b m T₁ : ℕ) (hT : T₁ ≤ m) :
    ((p - 1) * T₁) / p ≤
      ((Finset.univ : Finset (Fin m)).filter (fun j =>
        m - T₁ ≤ j.val ∧ ((a + j.val : ℕ) : F) - (b : F) ≠ 0)).card := by
  let W : Finset (Fin m) := Finset.univ.filter (fun j => m - T₁ ≤ j.val)
  let R : Finset (Fin m) := W.filter (fun j => ((a + j.val : ℕ) : F) - (b : F) = 0)
  let S : Finset (Fin m) := W.filter (fun j => ((a + j.val : ℕ) : F) - (b : F) ≠ 0)
  have hS_eq : S = Finset.univ.filter (fun j =>
      m - T₁ ≤ j.val ∧ ((a + j.val : ℕ) : F) - (b : F) ≠ 0) := by
    ext j; simp [S, W]
  have hW_card : W.card = T₁ := by
    have he : W.card = (Finset.range T₁).card := by
      refine Finset.card_bij (fun j _ => j.val - (m - T₁)) ?_ ?_ ?_
      · intro j hj; have h1 := (mem_filter.mp hj).2; have h2 := j.isLt; exact mem_range.mpr (by omega)
      · intro i hi j hj he
        have h1 := (mem_filter.mp hi).2; have h2 := (mem_filter.mp hj).2
        exact Fin.ext (by omega)
      · intro k hk; have hk' := mem_range.mp hk
        exact ⟨⟨m - T₁ + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [he, Finset.card_range]
  have hpart : S.card + R.card = W.card := by
    simpa [S, R] using Finset.card_filter_add_card_filter_not (s := W)
      (p := fun j : Fin m => ((a + j.val : ℕ) : F) - (b : F) ≠ 0)
  -- Two distinct resonant indices in `W` differ by a positive multiple of `p`
  have hR_bound : R.card ≤ (T₁ + p - 1) / p := by
    let φ : Fin m → ℕ := fun j => (j.val - (m - T₁)) / p
    have hInj : Set.InjOn φ (↑R : Set (Fin m)) := by
      intro i hi j hj hφ
      have hiW := (mem_filter.mp (mem_filter.mp hi).1).2
      have hjW := (mem_filter.mp (mem_filter.mp hj).1).2
      have hiZ : ((a + i.val : ℕ) : F) = (b : F) := sub_eq_zero.mp (mem_filter.mp hi).2
      have hjZ : ((a + j.val : ℕ) : F) = (b : F) := sub_eq_zero.mp (mem_filter.mp hj).2
      have hdvd : p ∣ (max i.val j.val - min i.val j.val) := by
        by_cases hle : i.val ≤ j.val
        · rw [max_eq_right hle, min_eq_left hle]
          have heq : ((j.val - i.val : ℕ) : F) = 0 := by
            rw [Nat.cast_sub hle]
            have hi' : (a : F) + (i.val : F) = (b : F) := by simpa only [Nat.cast_add] using hiZ
            have hj' : (a : F) + (j.val : F) = (b : F) := by simpa only [Nat.cast_add] using hjZ
            linear_combination hj' - hi'
          exact (CharP.cast_eq_zero_iff F p _).mp heq
        · push Not at hle
          rw [max_eq_left hle.le, min_eq_right hle.le]
          have heq : ((i.val - j.val : ℕ) : F) = 0 := by
            rw [Nat.cast_sub hle.le]
            have hi' : (a : F) + (i.val : F) = (b : F) := by simpa only [Nat.cast_add] using hiZ
            have hj' : (a : F) + (j.val : F) = (b : F) := by simpa only [Nat.cast_add] using hjZ
            linear_combination hi' - hj'
          exact (CharP.cast_eq_zero_iff F p _).mp heq
      have hdiff_lt : max i.val j.val - min i.val j.val < p := by
        have h1 := Nat.div_add_mod (i.val - (m - T₁)) p
        have h2 := Nat.div_add_mod (j.val - (m - T₁)) p
        have hm1 := Nat.mod_lt (i.val - (m - T₁)) hp
        have hm2 := Nat.mod_lt (j.val - (m - T₁)) hp
        have heq_div : (i.val - (m - T₁)) / p = (j.val - (m - T₁)) / p := hφ
        rw [heq_div] at h1
        omega
      have hz : max i.val j.val - min i.val j.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd hdiff_lt
      exact Fin.ext (by omega)
    have hMap : R.image φ ⊆ Finset.range ((T₁ + p - 1) / p) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hjW := (mem_filter.mp (mem_filter.mp hj).1).2
      have hlt : j.val - (m - T₁) < T₁ := by have := j.isLt; omega
      refine mem_range.mpr ?_
      dsimp only [φ]
      rw [Nat.div_lt_iff_lt_mul hp]
      have hdiv := Nat.div_add_mod (T₁ + p - 1) p
      have hmod := Nat.mod_lt (T₁ + p - 1) hp
      have hle_mul : p * ((T₁ + p - 1) / p) + (T₁ + p - 1) % p = T₁ + p - 1 := hdiv
      have : ((T₁ + p - 1) / p) * p = p * ((T₁ + p - 1) / p) := mul_comm _ _
      omega
    calc
      R.card = (R.image φ).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.range ((T₁ + p - 1) / p)).card := Finset.card_le_card hMap
      _ = (T₁ + p - 1) / p := Finset.card_range _
  have hArith : ((p - 1) * T₁) / p + (T₁ + p - 1) / p = T₁ := by
    set q₁ := (T₁ + p - 1) / p
    set r₁ := (T₁ + p - 1) % p
    have hdiv : T₁ + p - 1 = p * q₁ + r₁ := (Nat.div_add_mod _ _).symm
    have hr₁ : r₁ < p := Nat.mod_lt _ hp
    have hq₁_le : q₁ ≤ T₁ := by
      rw [Nat.div_le_iff_le_mul_add_pred hp, mul_comm p T₁]
      have h1 : T₁ ≤ T₁ * p := Nat.le_mul_of_pos_right T₁ hp
      exact le_trans (by omega : T₁ + p - 1 ≤ T₁ + (p - 1)) (Nat.add_le_add_right h1 (p - 1))
    have heq : (p - 1) * T₁ = p * (T₁ - q₁) + (p - 1 - r₁) := by
      have hdivZ : (T₁ : ℤ) + (p : ℤ) - 1 = (p : ℤ) * q₁ + r₁ := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hdiv
        push_cast [show 1 ≤ T₁ + p by omega] at this
        exact this
      have hZ : (((p - 1) * T₁ : ℕ) : ℤ) = ((p * (T₁ - q₁) + (p - 1 - r₁) : ℕ) : ℤ) := by
        push_cast [show 1 ≤ p by omega, hq₁_le, show r₁ ≤ p - 1 by omega]
        linarith
      exact_mod_cast hZ
    rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 - r₁ < p), add_zero]
    omega
  rw [← hS_eq]
  omega

/-- General-`(F, p)` non-resonant Wronskian top-drop bound:
`Nat.card {x : V F m // deg W(B, C₀ + Gx) < cutoff} ≤ q^(m - ⌊(p-1)T₁/p⌋)`. -/
theorem selected_top_drop_card_nonresonant {F : Type*} [Field F] [Fintype F]
    {p m T₁ : ℕ} [CharP F p] (hp : 0 < p) (hT : T₁ ≤ m)
    (B G C₀ : F[X]) (hb : 0 < B.natDegree) (hg : 0 < G.natDegree)
    (cutoff : ℕ) (hcut : cutoff ≤ B.natDegree + G.natDegree + (m - T₁) - 1) :
    Nat.card {x : V F m // (CartierWronskian.wronskian B (C₀ + G * x.val)).degree < (cutoff : WithBot ℕ)} ≤
      (Fintype.card F) ^ (m - ((p - 1) * T₁) / p) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j =>
    m - T₁ ≤ j.val ∧ ((G.natDegree + j.val : ℕ) : F) - (B.natDegree : F) ≠ 0)
  have h1 := selected_top_drop_card_gen B G C₀ hb hg cutoff S (fun j hj => by
    obtain ⟨hj1, hj2⟩ := (mem_filter.mp hj).2
    exact ⟨by omega, hj2⟩)
  have h2 := nonresonant_top_digits_card_ge (F := F) (p := p) hp G.natDegree B.natDegree m T₁ hT
  exact h1.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left h2 m))

/-! ### 5c. General-`F` tiny-factor tilted Euler tail -/

theorem exists_bounded_support_witness_gen {ι : Type*}
    (S : Finset ι) (d : ι → ℕ) (T B : ℕ)
    (hB : ∀ i ∈ S, d i ≤ B) (hT : T ≤ ∑ i ∈ S, d i) :
    ∃ U ⊆ S, T ≤ (∑ i ∈ U, d i) ∧ (∑ i ∈ U, d i) ≤ T + B := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty] at hT
    exact ⟨∅, empty_subset _, by simpa using hT, by simp⟩
  | @insert a S ha ih =>
    by_cases h : T ≤ ∑ i ∈ S, d i
    · obtain ⟨U, hU, h1, h2⟩ := ih (fun i hi => hB i (mem_insert_of_mem hi)) h
      exact ⟨U, hU.trans (subset_insert _ _), h1, h2⟩
    · refine ⟨insert a S, Subset.rfl, hT, ?_⟩
      rw [sum_insert ha]
      have haB := hB a (mem_insert_self _ _)
      omega

theorem selected_tiny_degree_tail_gen {ι X : Type*} [Fintype X]
    (S : Finset ι) (d : ι → ℕ) (hit : X → ι → Prop) (T B : ℕ)
    (w : ι → ℝ) (t : ℝ) (ht : 1 ≤ t)
    (hB : ∀ i ∈ S, d i ≤ B) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hCRT : ∀ U ⊆ S, T ≤ (∑ i ∈ U, d i) → (∑ i ∈ U, d i) ≤ T + B →
      (𝔼 x : X, (if ∀ i ∈ U, hit x i then (1 : ℝ) else 0)) ≤ ∏ i ∈ U, w i) :
    (𝔼 x : X, (if T ≤ ∑ i ∈ S.filter (hit x), d i then (1 : ℝ) else 0)) ≤
      (t ^ T)⁻¹ * ∏ i ∈ S, (t ^ (d i) * w i + 1) := by
  let C := S.powerset.filter (fun U => T ≤ (∑ i ∈ U, d i) ∧ (∑ i ∈ U, d i) ≤ T + B)
  let z (U : Finset ι) (x : X) := if ∀ i ∈ U, hit x i then (1 : ℝ) else 0
  let p (U : Finset ι) := t ^ (∑ i ∈ U, d i)
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hpT : 0 < t ^ T := pow_pos htpos _
  have hz : ∀ U x, 0 ≤ z U x := fun U x => by dsimp [z]; split_ifs <;> norm_num
  have hpoint : ∀ x : X,
      (if T ≤ ∑ i ∈ S.filter (hit x), d i then (1 : ℝ) else 0) ≤
        (t ^ T)⁻¹ * ∑ U ∈ C, p U * z U x := by
    intro x
    split_ifs with hhit
    · obtain ⟨U, hU, hT1, hT2⟩ :=
        exists_bounded_support_witness_gen (S.filter (hit x)) d T B
          (fun i hi => hB i (mem_filter.mp hi).1) hhit
      have hin : U ∈ C := mem_filter.mpr
        ⟨mem_powerset.mpr (hU.trans (filter_subset _ _)), hT1, hT2⟩
      have hzU : z U x = 1 := ite_eq_left fun i hi => (mem_filter.mp (hU hi)).2
      have hsum := Finset.single_le_sum (f := fun U => p U * z U x)
        (fun U' _ => mul_nonneg (pow_nonneg htpos.le _) (hz U' x)) hin
      rw [hzU, mul_one] at hsum
      calc
        (1 : ℝ) = (t ^ T)⁻¹ * t ^ T := (inv_mul_cancel₀ hpT.ne').symm
        _ ≤ (t ^ T)⁻¹ * ∑ U ∈ C, p U * z U x :=
              mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht hT1).trans hsum)
                (inv_nonneg.mpr hpT.le)
    · exact mul_nonneg (inv_nonneg.mpr hpT.le)
        (sum_nonneg fun U _ => mul_nonneg (pow_nonneg htpos.le _) (hz U x))
  calc
    (𝔼 x : X, (if T ≤ ∑ i ∈ S.filter (hit x), d i then (1 : ℝ) else 0))
        ≤ 𝔼 x : X, (t ^ T)⁻¹ * ∑ U ∈ C, p U * z U x := expect_le_expect fun x _ => hpoint x
    _ = (t ^ T)⁻¹ * ∑ U ∈ C, p U * 𝔼 x : X, z U x := by
          rw [← Finset.mul_expect, Finset.expect_sum_comm]
          congr 1; exact sum_congr rfl fun U _ => by rw [← Finset.mul_expect]
    _ ≤ (t ^ T)⁻¹ * ∑ U ∈ C, ∏ i ∈ U, (t ^ (d i) * w i) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun U hU => ?_) (inv_nonneg.mpr hpT.le)
          have hh := mem_filter.mp hU
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          exact mul_le_mul_of_nonneg_left (hCRT U (mem_powerset.mp hh.1) hh.2.1 hh.2.2)
            (pow_nonneg htpos.le _)
    _ ≤ (t ^ T)⁻¹ * ∑ U ∈ S.powerset, ∏ i ∈ U, (t ^ (d i) * w i) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun U hU _ => prod_nonneg fun i hi =>
              mul_nonneg (pow_nonneg htpos.le _) (hw i (mem_powerset.mp hU hi))))
            (inv_nonneg.mpr hpT.le)
    _ = (t ^ T)⁻¹ * ∏ i ∈ S, (t ^ (d i) * w i + 1) := by
          rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one]

private theorem harmonic_le_two_log_gen (B : ℕ) :
    (∑ d ∈ Finset.Ico 1 (B + 1), (1 : ℝ) / d) ≤ 2 * Real.log ((B : ℝ) + 1) := by
  induction B with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hx0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hb := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx0)
    rw [inv_div, Real.log_div hx1.ne' hx0.ne'] at hb
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1]
      calc
        (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 / ((k : ℝ) + 2) := (div_le_div_iff₀ hx0 hx1).mpr (by linarith)
        _ = 2 * (1 - ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by field_simp; ring
        _ ≤ 2 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hb (by norm_num)
    have hrhs : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hrhs]
    linarith

/-- Explicit tilted Euler product tail on `primeBand F 1 B` over ANY finite field `F`. -/
theorem tiny_prime_tilted_euler_tail {F X : Type*} [Field F] [Fintype F] [Fintype X]
    (hit : X → F[X] → Prop) (T B : ℕ) (c t : ℝ) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hCRT : ∀ U ⊆ primeBand (F := F) 1 B,
      T ≤ (∑ π ∈ U, π.natDegree) → (∑ π ∈ U, π.natDegree) ≤ T + B →
      (𝔼 x : X, (if ∀ π ∈ U, hit x π then (1 : ℝ) else 0)) ≤
        ∏ π ∈ U, (c / (Fintype.card F : ℝ) ^ π.natDegree)) :
    (𝔼 x : X, (if T ≤ ∑ π ∈ (primeBand (F := F) 1 B).filter (hit x), π.natDegree
      then (1 : ℝ) else 0)) ≤
      (t ^ T)⁻¹ * Real.exp (2 * c * t ^ B * Real.log ((B : ℝ) + 1)) := by
  let q : ℝ := Fintype.card F
  have h1 := selected_tiny_degree_tail_gen (primeBand (F := F) 1 B) Polynomial.natDegree hit T B
    (fun π => c / q ^ π.natDegree) t ht
    (fun π hπ => (mem_primeBand_iff.mp hπ).2.2.2)
    (fun _ _ => div_nonneg hc (by positivity)) hCRT
  have hprod : (∏ π ∈ primeBand (F := F) 1 B, (t ^ π.natDegree * (c / q ^ π.natDegree) + 1)) ≤
      Real.exp (2 * c * t ^ B * Real.log ((B : ℝ) + 1)) := by
    have hdisj : ((Finset.Ico 1 (B + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (primesAtDegree (F := F)) := by
      intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun _ ha hb =>
        hne ((mem_primesAtDegree_iff.mp ha).2.1.symm.trans (mem_primesAtDegree_iff.mp hb).2.1)
    calc
      (∏ π ∈ primeBand (F := F) 1 B, (t ^ π.natDegree * (c / q ^ π.natDegree) + 1))
          ≤ ∏ π ∈ primeBand (F := F) 1 B, Real.exp (t ^ π.natDegree * (c / q ^ π.natDegree)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => Real.add_one_le_exp _)
      _ = Real.exp (∑ π ∈ primeBand (F := F) 1 B, t ^ π.natDegree * (c / q ^ π.natDegree)) := by
            rw [← Real.exp_sum]
      _ ≤ Real.exp (2 * c * t ^ B * Real.log ((B : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [primeBand, Finset.sum_biUnion hdisj]
            calc
              ∑ d ∈ Finset.Ico 1 (B + 1),
                  ∑ π ∈ primesAtDegree (F := F) d, t ^ π.natDegree * (c / q ^ π.natDegree)
                  = ∑ d ∈ Finset.Ico 1 (B + 1),
                      ((primesAtDegree (F := F) d).card : ℝ) * (t ^ d * (c / q ^ d)) := by
                    refine sum_congr rfl fun d _ => ?_
                    rw [sum_congr rfl fun π hπ => by rw [(mem_primesAtDegree_iff.mp hπ).2.1],
                      sum_const, nsmul_eq_mul]
              _ ≤ ∑ d ∈ Finset.Ico 1 (B + 1), c * t ^ B * ((1 : ℝ) / d) := by
                    refine sum_le_sum fun d hd => ?_
                    have hd1 : 1 ≤ d := (mem_Ico.mp hd).1
                    have hdB : d ≤ B := by have := (mem_Ico.mp hd).2; omega
                    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
                    have hpm : ((primesAtDegree (F := F) d).card : ℝ) * d ≤ q ^ d := by
                      dsimp [q]; exact_mod_cast primeDegreeMass_le (F := F) d hd1
                    have hfrac : ((primesAtDegree (F := F) d).card : ℝ) / q ^ d ≤ 1 / d :=
                      (div_le_div_iff₀ (by positivity) hdpos).mpr (by linarith)
                    have htpow : t ^ d ≤ t ^ B := pow_le_pow_right₀ ht hdB
                    calc
                      ((primesAtDegree (F := F) d).card : ℝ) * (t ^ d * (c / q ^ d))
                          = c * t ^ d * (((primesAtDegree (F := F) d).card : ℝ) / q ^ d) := by ring
                      _ ≤ c * t ^ B * ((1 : ℝ) / d) :=
                            mul_le_mul (mul_le_mul_of_nonneg_left htpow hc) hfrac
                              (by positivity) (by positivity)
              _ = c * t ^ B * ∑ d ∈ Finset.Ico 1 (B + 1), (1 : ℝ) / d := by rw [← Finset.mul_sum]
              _ ≤ c * t ^ B * (2 * Real.log ((B : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left (harmonic_le_two_log_gen B) (by positivity)
              _ = 2 * c * t ^ B * Real.log ((B : ℝ) + 1) := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

/-- Rankin instantiation `t = exp(λ / B)` (`B ≥ 1`, `λ ≥ 0`) yielding explicit Dickman-type decay. -/
theorem tiny_prime_rankin_tail {F X : Type*} [Field F] [Fintype F] [Fintype X]
    (hit : X → F[X] → Prop) (T B : ℕ) (hB : 1 ≤ B) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hCRT : ∀ U ⊆ primeBand (F := F) 1 B,
      T ≤ (∑ π ∈ U, π.natDegree) → (∑ π ∈ U, π.natDegree) ≤ T + B →
      (𝔼 x : X, (if ∀ π ∈ U, hit x π then (1 : ℝ) else 0)) ≤
        ∏ π ∈ U, (c / (Fintype.card F : ℝ) ^ π.natDegree)) :
    (𝔼 x : X, (if T ≤ ∑ π ∈ (primeBand (F := F) 1 B).filter (hit x), π.natDegree
      then (1 : ℝ) else 0)) ≤
      Real.exp (-(lam * (T : ℝ) / (B : ℝ)) + 2 * c * Real.exp lam * Real.log ((B : ℝ) + 1)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let t : ℝ := Real.exp (lam / (B : ℝ))
  have ht : 1 ≤ t := Real.one_le_exp (div_nonneg hlam hBpos.le)
  have htT : (t ^ T)⁻¹ = Real.exp (-(lam * (T : ℝ) / (B : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have htB : t ^ B = Real.exp lam := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hBpos.ne']
  have hb := tiny_prime_tilted_euler_tail hit T B c t hc ht hCRT
  rwa [htT, htB, ← Real.exp_add] at hb

/-! ### 5d. General-`(F, p)` active-prime selection & unconditional Stepanov closure -/

theorem selected_active_prime_after_sieve_gen {F : Type*} [Field F]
    {K h L : F[X]} (hK : K ≠ 0) (hh : h ≠ 0) (hL : L ≠ 0) (B : ℕ)
    (hbudget : h.natDegree + L.natDegree + 3 * repeatedHalfDegree K + smallDistinctDegree K B <
      K.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ B < P.natDegree ∧
      (normalizedFactors K).count P = 1 ∧ P ∣ K ∧ ¬ P ∣ h ∧ ¬ P ∣ L := by
  let S := largeSimplePrimes K B
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ K := by
    intro P hP
    have hm := (mem_normalizedFactors_iff' hK).mp (Multiset.mem_toFinset.mp (mem_filter.mp hP).1)
    exact ⟨(normalize_eq_self_iff_monic hm.1.ne_zero).mp hm.2.1, hm.1, hm.2.2⟩
  have hD := normalized_simple_large_degree_budget K B
  have hleft : h.natDegree + L.natDegree < ∑ P ∈ S, P.natDegree := by
    change K.natDegree ≤ (∑ P ∈ S, P.natDegree) + 3 * repeatedHalfDegree K + smallDistinctDegree K B at hD
    omega
  have hbad : ∃ P ∈ S, ¬ P ∣ h * L := by
    by_contra! hall
    have hle := (total_distinct_prime_degree_le_of_dvd (mul_ne_zero hh hL)
      (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) hall).trans
      (natDegree_mul_le (p := h) (q := L))
    omega
  obtain ⟨P, hP, hPhL⟩ := hbad
  exact ⟨P, (hS P hP).1, (hS P hP).2.1, (mem_filter.mp hP).2.2, (mem_filter.mp hP).2.1,
    (hS P hP).2.2, fun hd => hPhL (dvd_mul_of_dvd_left hd L),
    fun hd => hPhL (dvd_mul_of_dvd_right hd h)⟩

/-- Deterministic bound on the number of large primes (`deg P > B`) colliding with a second
nonzero Wronskian `K₂`: at most `K₂.natDegree / (B + 1)`. -/
theorem second_copy_collision_primes_card_le {F : Type*} [Field F]
    {K₂ : F[X]} (hK₂ : K₂ ≠ 0) (B : ℕ) (S : Finset F[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ B < P.natDegree ∧ P ∣ K₂) :
    S.card * (B + 1) ≤ K₂.natDegree := by
  calc
    S.card * (B + 1) = ∑ _P ∈ S, (B + 1) := by simp
    _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => (hS P hP).2.2.1
    _ ≤ K₂.natDegree := total_distinct_prime_degree_le_of_dvd hK₂
          (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).2.2.2)

private theorem sameJ_cProd_constant_on_slope_gen {F : Type*} [Field F] [Fintype F] {p g : ℕ}
    (R : ScaledPowerRow F p g) (S : Finset F[X])
    (hs : ∀ Q ∈ S, Q ∣ R.slope) (t : F[X]) : cProd R S t = cProd R S 0 := by
  unfold cProd ScaledPowerRow.characterProd
  congr 1
  refine prod_congr rfl fun Q hQ => ?_
  rw [ScaledPowerRow.characterTerm, ScaledPowerRow.characterTerm,
    R.eval_eq_linearPower, R.eval_eq_linearPower]
  congr 1
  apply residueChar_congr
  rw [show (R.anchor + R.slope * t ^ p) - (R.anchor + R.slope * (0 : F[X]) ^ p) =
      R.slope * (t ^ p - (0 : F[X]) ^ p) by ring]
  exact dvd_mul_of_dvd_left (hs Q hQ) _

private theorem sameJ_cProd_split_fixed_gen {F : Type*} [Field F] [Fintype F] {p g : ℕ}
    (R : ScaledPowerRow F p g) (S : Finset F[X]) (t : F[X]) :
    cProd R S t = cProd R (S.filter (fun Q => Q ∣ R.slope)) 0 *
      cProd R (S.filter (fun Q => ¬ Q ∣ R.slope)) t := by
  rw [cProd_split R.slope R, sameJ_cProd_constant_on_slope_gen R _ (fun Q hQ => (mem_filter.mp hQ).2)]

/-- Unconditional arbitrary-odd-characteristic (`p ≥ 3`, in particular all `p ≥ 5`) same-`J`
two-cofactor grouped Stepanov bound, wired directly to
`OddTwin.DoubleEmptyProjectedGroupedTestOddChar.grouped_completion_unconditional_stepanov`. -/
theorem sameJ_twoC_stepanov_gen {F : Type*} [Field F] [Fintype F] {p g r : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (R₁ R₂ : ScaledPowerRow F p g) {P : F[X]}
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hslope : ¬ P ∣ R₁.slope) (hPg : P.natDegree ≤ g)
    (M : Fin (r + 1) → F[X]) (assign : F[X] → Fin (r + 1))
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    (hodd : Odd (R₁.exponent P))
    (h₁ : ∀ Q ∈ (R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope), Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope), Q ∣ M (assign Q))
    (f : Fin (r + 1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F g) ℂ) :
    let N := 2 ^ (r + 1)
    let q := (Fintype.card F : ℝ) ^ P.natDegree
    ‖𝔼 t : V F g, (∏ j, f j t.1) * (ξ t *
      ((UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
        UniqueFactorizationMonoid.moebius (R₂.eval t.1) : ℤ) : ℂ))‖ ^ N ≤
      (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt q + ((N * N - N : ℕ) : ℝ) / q := by
  let S₁ := (R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope)
  let S₂ := R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope)
  let k₁ := cProd R₁ ((R₁.factors.erase P).filter (fun Q => Q ∣ R₁.slope)) 0
  let k₂ := cProd R₂ (R₂.factors.filter (fun Q => Q ∣ R₂.slope)) 0
  let part (S : Finset F[X]) (j : Fin (r + 1)) := S.filter (fun Q => assign Q = j)
  let W (j : Fin (r + 1)) (t : F[X]) :=
    f j t * (cProd R₁ (part S₁ j) t * cProd R₂ (part S₂ j) t)
  have hpart : ∀ (S : Finset F[X]), (∀ Q ∈ S, Q ∣ M (assign Q)) →
      ∀ j Q, Q ∈ part S j → Q ∣ M j :=
    fun S hS j Q hQ => (mem_filter.mp hQ).2 ▸ hS Q (mem_filter.mp hQ).1
  have hW : ∀ j, PolyPeriodic (M j) (W j) := fun j t e => by
    dsimp only [W]
    rw [hf j, cProd_periodic R₁ _ _ (hpart S₁ h₁ j), cProd_periodic R₂ _ _ (hpart S₂ h₂ j)]
  have hN : ∀ j, normBoundOne (W j) := fun j t =>
    norm_mul_bound_one (hb j t)
      (norm_mul_bound_one (cProd_norm_le_one R₁ _ t) (cProd_norm_le_one R₂ _ t))
  let w (j : Fin (r + 1)) : PeriodicWeight (periodMul g (M j)) :=
    weightLift (M j) (W j) (hW j) (hN j)
  let G (t : V F g) : ℂ := (∏ j, W j t.1) * (ξ t * (residueQuadraticChar P (R₁.eval t.1) : ℂ))
  let C₀ : ℂ := ((R₁.prefactor : ℂ) * (R₂.prefactor : ℂ)) * (k₁ * k₂)
  have hC : ‖C₀‖ ≤ 1 := norm_mul_bound_one
    (norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂))
    (norm_mul_bound_one (cProd_norm_le_one R₁ _ 0) (cProd_norm_le_one R₂ _ 0))
  have hBound : ‖𝔼 t : V F g, G t‖ ^ (2 ^ (r + 1)) ≤
      (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((2 ^ (r + 1) * 2 ^ (r + 1) - 2 ^ (r + 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ^ P.natDegree := by
    have hh := grouped_completion_unconditional_stepanov (p := p) (r := r) (g := g) hp2
      hPm hslope hPg R₁.anchor M hM hg w ξ
    simpa only [G, R₁.eval_eq_linearPower, w, weightLift] using hh
  have hProd : ∀ t : F[X], (∏ j, W j t) =
      (∏ j, f j t) * (cProd R₁ S₁ t * cProd R₂ S₂ t) := fun t => by
    simp only [W, prod_mul_distrib, part, cProd_partition]
  have hMean : (𝔼 t : V F g, (∏ j, f j t.1) * (ξ t *
      ((UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
        UniqueFactorizationMonoid.moebius (R₂.eval t.1) : ℤ) : ℂ))) =
      C₀ * (𝔼 t : V F g, G t) := by
    rw [mul_expect]
    refine expect_congr rfl fun t _ => ?_
    have hce1 : (R₁.characterProd R₁.factors t.1 : ℂ) =
        (residueQuadraticChar P (R₁.eval t.1) : ℂ) * (R₁.characterProd (R₁.factors.erase P) t.1 : ℂ) := by
      have htmp := congrArg (fun z : ℤ => (z : ℂ)) (R₁.characterProd_erase_eq hodd t.1)
      rw [Int.cast_mul] at htmp
      convert htmp using 4
      ext Q; simp only [Finset.mem_erase]
    have hce2 : (R₂.characterProd R₂.factors t.1 : ℂ) = k₂ * cProd R₂ S₂ t.1 := by
      simpa only [cProd, k₂, S₂] using sameJ_cProd_split_fixed_gen R₂ R₂.factors t.1
    have hEq1 : (R₁.characterProd (R₁.factors.erase P) t.1 : ℂ) = k₁ * cProd R₁ S₁ t.1 := by
      simpa only [cProd, k₁, S₁] using sameJ_cProd_split_fixed_gen R₁ (R₁.factors.erase P) t.1
    rw [R₁.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₂.moebius_eq_prefactor_mul_characterProd hp2 t]
    simp only [Int.cast_mul, hce1, hEq1, hce2, C₀, G, hProd]
    ring
  dsimp only
  rw [hMean, Complex.norm_mul]
  have hle : ‖C₀‖ * ‖𝔼 t : V F g, G t‖ ≤ ‖𝔼 t : V F g, G t‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle _).trans hBound

/-- **Flagship Unconditional General-`(F, p ≥ 5)` Active-Prime Collision-Free Stepanov Closure**:
combines deterministic active-prime selection (`selected_active_prime_after_sieve_gen`),
greedy coprime period packing (`Prop23FixedShiftBridge.greedy_period_packing_exists`), and
unconditional Stepanov completion (`sameJ_twoC_stepanov_gen` ←
`grouped_completion_unconditional_stepanov`) for any odd prime `p ≥ 5` and any finite field `F`.
Returns the selected active prime `P`, the packed period count `r + 1 ≤ Dtot / (B + 1) + 1`,
and the unconditional Stepanov bound for any periodic unit-bounded sieve weights `f j` (e.g.
the `A`-sieve). -/
theorem sameJ_twoC_active_stepanov_closure {F : Type*} [Field F] [Fintype F]
    {p g B Dtot : ℕ} [Fact p.Prime] [CharP F p] (hp : 5 ≤ p)
    (R₁ R₂ : ScaledPowerRow F p g) (h L : F[X])
    (hh0 : h ≠ 0) (hL0 : L ≠ 0)
    (hbudget : h.natDegree + L.natDegree + 3 * repeatedHalfDegree R₁.W +
      smallDistinctDegree R₁.W B < R₁.W.natDegree)
    (hEligible : ∀ P : F[X], P.Monic → Irreducible P → B < P.natDegree →
      P ∣ R₁.W → ¬ P ∣ h → ¬ P ∣ L → ¬ P ∣ R₁.slope ∧ P ∉ R₂.factors)
    (hDegBound : ∀ P : F[X], P ∈ largeSimplePrimes R₁.W B → P.natDegree ≤ g)
    (hSmooth₁ : ∀ P ∈ largeSimplePrimes R₁.W B,
      ∀ Q ∈ (R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope), Q.natDegree ≤ B)
    (hSmooth₂ : ∀ Q ∈ R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope), Q.natDegree ≤ B)
    (hTot : ∀ P ∈ largeSimplePrimes R₁.W B,
      ∑ Q ∈ ((R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope)) ∪
          (R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope)), Q.natDegree ≤ Dtot)
    (hfit : ∀ P ∈ largeSimplePrimes R₁.W B, 2 * B + P.natDegree ≤ g)
    (ξ : AddChar (V F g) ℂ) :
    ∃ (P : F[X]) (r : ℕ) (M : Fin (r + 1) → F[X]),
      P.Monic ∧ Irreducible P ∧ B < P.natDegree ∧
      ¬ P ∣ h ∧ ¬ P ∣ L ∧ P ∉ R₂.factors ∧
      r + 1 ≤ Dtot / (B + 1) + 1 ∧
      (∀ j, (M j).Monic ∧ ¬ P ∣ M j ∧ (M j).natDegree + P.natDegree ≤ g) ∧
      ∀ (f : Fin (r + 1) → F[X] → ℂ),
        (∀ j, PolyPeriodic (M j) (f j)) → (∀ j, normBoundOne (f j)) →
        let N := 2 ^ (r + 1)
        let q := (Fintype.card F : ℝ) ^ P.natDegree
        ‖𝔼 t : V F g, (∏ j, f j t.1) * (ξ t *
          ((UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
            UniqueFactorizationMonoid.moebius (R₂.eval t.1) : ℤ) : ℂ))‖ ^ N ≤
          (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt q + ((N * N - N : ℕ) : ℝ) / q := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨P, hPm, hPi, hPB, hmult, hPW, hPh, hPL⟩ :=
    selected_active_prime_after_sieve_gen R₁.wronskian_ne_zero hh0 hL0 B hbudget
  have hPmem : P ∈ largeSimplePrimes R₁.W B :=
    mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((mem_normalizedFactors_iff' R₁.wronskian_ne_zero).mpr ⟨hPi, hPm.normalize_eq_self, hPW⟩),
      hmult, hPB⟩
  obtain ⟨hslope, hP2⟩ := hEligible P hPm hPi hPB hPW hPh hPL
  let S₁ := (R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope)
  let S₂ := R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope)
  have hraw : ∀ (R : ScaledPowerRow F p g) Q, Q ∈ R.factors → Q.Monic ∧ Irreducible Q := by
    intro R Q hQ
    have hmem : Q ∈ normalizedFactors R.W := by
      unfold ScaledPowerRow.factors at hQ
      exact (Multiset.mem_toFinset (a := Q) (s := normalizedFactors R.W)).mp (by convert hQ)
    have hm := (mem_normalizedFactors_iff' R.wronskian_ne_zero).mp hmem
    exact ⟨(normalize_eq_self_iff_monic hm.1.ne_zero).mp hm.2.1, hm.1⟩
  have hprime : ∀ Q ∈ S₁ ∪ S₂, Q.Monic ∧ Irreducible Q ∧ P ≠ Q := by
    intro Q hQ
    rcases mem_union.mp hQ with h1 | h2
    · obtain ⟨hne, hr⟩ := mem_erase.mp (mem_filter.mp h1).1
      exact ⟨(hraw R₁ Q hr).1, (hraw R₁ Q hr).2, hne.symm⟩
    · have hr := (mem_filter.mp h2).1
      exact ⟨(hraw R₂ Q hr).1, (hraw R₂ Q hr).2, fun he => hP2 (he.symm ▸ hr)⟩
  have hNot : ∀ Q ∈ S₁ ∪ S₂, ¬ P ∣ Q := fun Q hQ hd =>
    (hprime Q hQ).2.2 (eq_of_monic_of_associated hPm (hprime Q hQ).1
      (hPi.associated_of_dvd (hprime Q hQ).2.1 hd))
  obtain ⟨r, M, assign, hr, hM, hCover⟩ := greedy_period_packing_exists P hPi (S₁ ∪ S₂) B Dtot
    (fun Q hQ => (hprime Q hQ).1) hNot
    (fun Q hQ => (mem_union.mp hQ).elim (hSmooth₁ P hPmem Q) (hSmooth₂ Q)) (hTot P hPmem)
  have hMfit : ∀ j, (M j).Monic ∧ ¬ P ∣ M j ∧ (M j).natDegree + P.natDegree ≤ g := fun j =>
    ⟨(hM j).1, (hM j).2.1, by have h1 := (hM j).2.2; have h2 := hfit P hPmem; omega⟩
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let _ : Module.Finite F (AdjoinRoot P) := hPm.finite_adjoinRoot
  let _ : Finite (AdjoinRoot P) :=
    Finite.of_injective _ (AdjoinRoot.powerBasisAux' hPm).equivFun.injective
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hodd : Odd (R₁.exponent P) := by
    have hcnt : R₁.exponent P = 1 := by
      unfold ScaledPowerRow.exponent ScaledPowerRow.W
      rw [← hmult]
      congr 1
    rw [hcnt]
    exact odd_one
  refine ⟨P, r, M, hPm, hPi, hPB, hPh, hPL, hP2, hr, hMfit, fun f hf hb => ?_⟩
  exact sameJ_twoC_stepanov_gen hp2 R₁ R₂ hPm hslope (hDegBound P hPmem) M assign
    (fun j => (hMfit j).2.1) (fun j => (hMfit j).2.2) hodd
    (fun Q hQ => hCover Q (mem_union_left _ hQ))
    (fun Q hQ => hCover Q (mem_union_right _ hQ)) f hf hb ξ

/-- All-finite-field Hayes Weil RH prime-chart lower bound (re-exported for Track 1 consumers
with zero external axioms via `OddTwin.HayesWeilRHAll.classicalHayesWeilRH_all`). -/
theorem hayes_prime_chart_lower_gen {F : Type*} [Field F] [Fintype F]
    {I : F[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0 < n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + h + a ≤ n / 2)
    (hCut : 2 * (2 * ((I.natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    OddTwin.DoubleEmptyScaledPrimeSieve.inverseUnitFactor I hI.ne_zero / (2 * (n : ℝ)) ≤
      𝔼 x : V F (n - (I.natDegree + h)),
        OddTwin.DoubleEmptyScaledPrimeSieve.primeChartIndicator D₀.1 I x :=
  OddTwin.HayesWeilRHAll.all_growing_prime_chart_lower hI hn D₀ hD hFit hCut

end OddClosure

end
end OddTwin.P5.GeneralOdd

/-! ## Transitive Axiom Audit -/

#print axioms OddTwin.P5.GeneralOdd.branchII_gap_linear_slack
#print axioms OddTwin.P5.GeneralOdd.branchII_gap_degree_slack
#print axioms OddTwin.P5.GeneralOdd.branchII_gap_f5_fixed_ray_mem
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_eq_modelAvoid
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_pos
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_inv_poly_le
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_C_unit
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_ratio_eq
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_f5_X
#print axioms OddTwin.P5.GeneralOdd.rough_coprime_of_shift_deg_le
#print axioms OddTwin.P5.GeneralOdd.anchor_diff_torsor
#print axioms OddTwin.P5.GeneralOdd.GenBranchIIRow.norm_rowCorrelation_shiftAnchor
#print axioms OddTwin.P5.GeneralOdd.branchII_row_isEmpty_of_slope_ne_one_of_natDegree_lt
#print axioms OddTwin.P5.GeneralOdd.branchII_row_shift_leading_of_admissible
#print axioms OddTwin.P5.GeneralOdd.branchII_row_admissible_decomp
#print axioms OddTwin.P5.GeneralOdd.branchII_row_zmod5_slope_cases
#print axioms OddTwin.P5.GeneralOdd.roughComparisonDensity_monicAffineMap
#print axioms OddTwin.P5.GeneralOdd.GenBranchIIRow.rowCorrelation_agl1
#print axioms OddTwin.P5.GeneralOdd.f5_linear_shift_to_X
#print axioms OddTwin.P5.GeneralOdd.sameJ_slice_slots
#print axioms OddTwin.P5.GeneralOdd.wronskian_mul_pow_pred
#print axioms OddTwin.P5.GeneralOdd.wronskian_star_slice_eq
#print axioms OddTwin.P5.GeneralOdd.resultant_star_slice_eq
#print axioms OddTwin.P5.GeneralOdd.wronskian_star_Lpow_slice_eq
#print axioms OddTwin.P5.GeneralOdd.sameJ_twoC_shift_eq_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_subslice_eval_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_subslice_wronskian_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_subslice_slope_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_affine_slice_phase_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_active_outside_star_denominator
#print axioms OddTwin.P5.GeneralOdd.general_shift_square_witness_at_prime
#print axioms OddTwin.P5.GeneralOdd.general_shift_square_witness
#print axioms OddTwin.P5.GeneralOdd.rankLongSieve_off_exact_gen
#print axioms OddTwin.P5.GeneralOdd.rankLong_model_full_gen
#print axioms OddTwin.P5.GeneralOdd.rankLongMajorantGen_bounds
#print axioms OddTwin.P5.GeneralOdd.rankLongMajorantGen_expansion
#print axioms OddTwin.P5.GeneralOdd.rankLongChoice_period_gen
#print axioms OddTwin.P5.GeneralOdd.rowRough_mean_le_three_half_V
#print axioms OddTwin.P5.GeneralOdd.gen_rank_adapted_l1_deweight
#print axioms OddTwin.P5.GeneralOdd.gen_rank_adapted_l1_bound_Vy
#print axioms OddTwin.P5.GeneralOdd.gen_rank_band_tail_decay
#print axioms OddTwin.P5.GeneralOdd.gen_rank_tail_sum_bound
#print axioms OddTwin.P5.GeneralOdd.gen_rank_rarity_base_pow
#print axioms OddTwin.P5.GeneralOdd.gen_signed_deweighting_prop23_bridge
#print axioms OddTwin.P5.GeneralOdd.selected_square_exponent_gen
#print axioms OddTwin.P5.GeneralOdd.selected_square_exponent_strict_neg
#print axioms OddTwin.P5.GeneralOdd.selected_square_exponent_ge_p5
#print axioms OddTwin.P5.GeneralOdd.selected_square_exponent_char3_obstruction
#print axioms OddTwin.P5.GeneralOdd.selected_wronskian_leading_coeff_gen
#print axioms OddTwin.P5.GeneralOdd.selected_top_drop_card_gen
#print axioms OddTwin.P5.GeneralOdd.nonresonant_top_digits_card_ge
#print axioms OddTwin.P5.GeneralOdd.selected_top_drop_card_nonresonant
#print axioms OddTwin.P5.GeneralOdd.exists_bounded_support_witness_gen
#print axioms OddTwin.P5.GeneralOdd.selected_tiny_degree_tail_gen
#print axioms OddTwin.P5.GeneralOdd.tiny_prime_tilted_euler_tail
#print axioms OddTwin.P5.GeneralOdd.tiny_prime_rankin_tail
#print axioms OddTwin.P5.GeneralOdd.selected_active_prime_after_sieve_gen
#print axioms OddTwin.P5.GeneralOdd.second_copy_collision_primes_card_le
#print axioms OddTwin.P5.GeneralOdd.sameJ_twoC_stepanov_gen
#print axioms OddTwin.P5.GeneralOdd.sameJ_twoC_active_stepanov_closure
#print axioms OddTwin.P5.GeneralOdd.hayes_prime_chart_lower_gen
