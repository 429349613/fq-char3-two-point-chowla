module

public import OddTwin.Certs.QuadratureConservativeEnvelope
public import OddTwin.Certs.QuadratureUniversalLogAffine
public import OddTwin.Certs.QuadraturePreBreachFormula
public import OddTwin.Certs.QuadratureP57MeshIntegral
public import OddTwin.Certs.S300BuchstabConstruction
public import OddTwin.Certs.EmpiricalPSDCompletion
public import OddTwin.Certs.QuadratureSemiprimeRowScope
import Mathlib.Tactic

/-!
# Repaired cutoff, PSD, and semiprime-row reduction for the odd-characteristic envelope

This module resolves Analytic Blocker #1 (§4.3 off-diagonal cutoff, PSD completion
obstruction, `d' = 1 - 3u + v` smaller-mark cutoff slip, and joint semiprime row
substitution) by replacing the invalid ordered-union sharpening `outerDensity` with
the unconditionally valid conservative stratified-square envelope `oldBuchstabDensity`
(Proposition 4.4) and establishing sharp certified numerical upper bounds for it:

1. **Exact repaired stratified-square geometry (`safe_stratified_pre_region_valid`)**:
   On the entire residual triangle `PreRegion u v` (and hence on `Retained u v` and both
   characteristic wedges `P57Grid.Retained .five / .seven`), the conservative cutoff
   `safeCutoff (1 - 2u) ε H h = 1 - 2u - ε - 2H - 2h` with `H = (1 - 2u - ε) / (2 * (3 + 1/k))`
   satisfies every pairwise deletion inequality, keeps the cutoff matrix positive semidefinite
   (`safe_completion_psd`), uses the genuine smaller-mark cutoff `B = 1 - 2v` (never
   `d' = 1 - 3u + v`), and retains the full independent Buchstab product (never requiring
   joint semiprime row elimination).

2. **Purely rational excess-split decomposition (`oldBuchstabDensity_le_scaled_plus_excess`)**:
   For any solution `ω` of `S300BuchstabEquations ω` (in particular the constructed
   `BuchstabConstruction.realBuchstab`), everywhere on `PreRegion u v`:
   `oldBuchstabDensity K ω u v ≤ (36 / 25) * outerDensity K logDensity u v + excessDensity K u v`,
   where `excessDensity K u v` vanishes identically for `u + 4 * v ≤ 2`, and on its support
   `2 < u + 4 * v` we have `6/17 ≤ u ≤ 3/7` and `3/8 < 11/28 ≤ v ≤ 5/11`, so the vertical
   reweighting profile `globalMark v` vanishes identically.

3. **Sharp certified bounds below `0.004` (`retained_oldBuchstab_le_00389_of_log_mesh`,
   `preSet_oldBuchstab_le_00444_of_log_mesh`)**:
   Bounding the excess integral by a 36-slab × 6-cell exact rational outer rectangle cover
   (216 cells, verified in-kernel with zero floats) and combining with the already certified
   logarithmic mesh bounds gives:
   - Universal post-breach conservative envelope `≤ 389 / 10^5 = 0.00389 < 0.004` (`> 99.611%`),
   - Universal pre-breach conservative envelope `≤ 444 / 10^5 = 0.00444` (`> 99.556%`).

4. **Characteristic `p = 5` and `p = 7` conservative bounds
   (`conservative_five_mesh_integral_of_bound`, `conservative_seven_mesh_integral_of_bound`)**:
   Pointwise conservative transfer on the retained characteristic wedges yields
   `≤ 38933 / 10^9 < 0.000039` for `p = 5` (`> 99.9961%`) and
   `≤ 236543 / 10^9 < 0.000237` for `p = 7` (`> 99.9763%`).
-/

set_option autoImplicit false

@[expose] public section

namespace OddTwin.Certs.Quadrature.CutoffRepair

open MeasureTheory Set
open OddTwin.Certs.Quadrature
open OddTwin.Certs.Quadrature.OrderedUnion
open OddTwin.Certs.Quadrature.OrderedUnion.PSDCutoff
open OddTwin.Certs.Quadrature.UniversalBridge (Retained retainedSet measurableSet_retainedSet exactKnot ExactPiece)
open OddTwin.Certs.Quadrature.UniversalPreBreach (PreRegion preSet preSet_measurableSet)
open OddTwin.Certs.QuadratureGrid (logDensity)
open OddTwin.Certs.BuchstabConstruction (realBuchstab real_buchstab_equations)
open scoped BigOperators ENNReal Matrix

/-! ### Part 1: Repaired conservative stratified-square geometry and PSD safety -/

/-- Every point of the residual triangle `PreRegion u v` satisfies the exact conservative
cell margins of Proposition 4.4 and the ratio ranges for `d = 1 - 2u` and `B = 1 - 2v`. -/
theorem pre_region_conservative_margins {u v : ℝ} (h : PreRegion u v) :
    0 < 1 - 2 * u ∧ 0 < 1 - 2 * v ∧ 0 < u ∧ 0 < v ∧
      6 * (1 - 2 * v) > 1 - 2 * u ∧
      2 * (1 - 2 * u) < 3 * u ∧
      4 * (1 - 2 * u) < 3 * (1 - v) ∧
      1 ≤ v / (1 - 2 * u) ∧ v / (1 - 2 * u) ≤ 3 ∧
      1 ≤ u / (1 - 2 * v) ∧ u / (1 - 2 * v) ≤ 4 := by
  rcases h with ⟨hu, huv, hL, hR⟩
  have hd : 0 < 1 - 2 * u := by linarith
  have hB : 0 < 1 - 2 * v := by linarith
  refine ⟨hd, hB, by linarith, by linarith, by linarith, by linarith, by linarith,
    (le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith),
    (le_div_iff₀ hB).mpr (by linarith), (div_le_iff₀ hB).mpr (by linarith)⟩

/-- `Retained` is a subset of `PreRegion`. -/
theorem retained_to_preRegion {u v : ℝ} (h : Retained u v) : PreRegion u v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Every finite `k`-layer conservative stratified square on `PreRegion u v` satisfies all
geometric deletion inequalities, stays strictly below `1/2` on the merged `Y`-union,
stays strictly below the genuine smaller-mark cutoff `B = 1 - 2v`, satisfies the Buchstab
cap threshold `2 * d_i < 1 - v`, and produces a positive semidefinite cutoff matrix. -/
theorem safe_stratified_pre_region_valid {u v ε : ℝ} (h : PreRegion u v)
    (k : ℕ) (hk : 1 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1 - 2 * u)
    (hε2 : 5 * ε < 6 * (1 - 2 * v) - (1 - 2 * u))
    (m : ℝ) (α : Fin k → ℝ) :
    let d := 1 - 2 * u
    let H := (d - ε) / (2 * (3 + 1 / (k : ℝ)))
    let height : Fin k → ℝ := fun i => (((i : ℕ) : ℝ) + 1) * (H / (k : ℝ))
    0 < H ∧
    H < (1 - 2 * v) - ε ∧
    u + 2 * H < 1 / 2 ∧
    (∀ i : Fin k, height i ≤ H) ∧
    (∀ i : Fin k, 0 < safeCutoff d ε H (height i)) ∧
    (∀ i : Fin k, safeCutoff d ε H (height i) < u) ∧
    (∀ i : Fin k, 2 * safeCutoff d ε H (height i) < 1 - v) ∧
    (∀ i j : Fin k,
      max (safeCutoff d ε H (height i)) (safeCutoff d ε H (height j)) +
        2 * (u + height i + height j) ≤ 1 - ε) ∧
    (safeCompletion d ε m H height α).PosSemidef ∧
    MatchesAdmitted (safeCompletion d ε m H height α) d ε m height α := by
  obtain ⟨hd, _, _, _, h6B, _, _, _, _, _, _⟩ := pre_region_conservative_margins h
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden : (6 : ℝ) < 2 * (3 + 1 / (k : ℝ)) := by
    have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  have hden_le : 2 * (3 + 1 / (k : ℝ)) ≤ 8 := by
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hkR
    linarith
  dsimp only
  set d := 1 - 2 * u
  set H := (d - ε) / (2 * (3 + 1 / (k : ℝ)))
  set height : Fin k → ℝ := fun i => (((i : ℕ) : ℝ) + 1) * (H / (k : ℝ))
  have hHpos : 0 < H := div_pos (by linarith) (by linarith)
  have h6H : 6 * H < d - ε := by
    have hlt : H < (d - ε) / 6 := div_lt_div_of_pos_left (by linarith) (by norm_num) hden
    linarith
  have h8H : d - ε ≤ 8 * H := by
    have hle : (d - ε) / 8 ≤ H := div_le_div_of_nonneg_left (by linarith) (by linarith) hden_le
    linarith
  have hheight_le : ∀ i : Fin k, height i ≤ H := by
    intro i
    have hi : (((i : ℕ) : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have : height i = ((((i : ℕ) : ℝ) + 1) / (k : ℝ)) * H := by dsimp [height]; ring
    rw [this]
    have hfrac : (((i : ℕ) : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hi
    nlinarith
  have hheight_pos : ∀ i : Fin k, 0 < height i := by
    intro i
    dsimp [height]
    positivity
  have hHB : H < (1 - 2 * v) - ε := by linarith
  have hu2H : u + 2 * H < 1 / 2 := by linarith
  have hd_pos : ∀ i : Fin k, 0 < safeCutoff d ε H (height i) := by
    intro i
    unfold safeCutoff
    linarith [hheight_le i]
  have hd_lt_u : ∀ i : Fin k, safeCutoff d ε H (height i) < u := by
    intro i
    unfold safeCutoff
    have h34 : 3 * d < 4 * u := by linarith [h.1]
    have hh := hheight_pos i
    linarith
  have h2d_lt : ∀ i : Fin k, 2 * safeCutoff d ε H (height i) < 1 - v := by
    intro i
    unfold safeCutoff
    have h32 : 3 * d < 2 * (1 - v) := by linarith [h.1, h.2.2.2]
    have hh := hheight_pos i
    linarith
  refine ⟨hHpos, hHB, hu2H, hheight_le, hd_pos, hd_lt_u, h2d_lt, ?_,
    safe_completion_psd d ε m H height α,
    safe_completion_matches d ε m H height α hheight_le⟩
  intro i j
  exact safeCutoff_pairwise u ε H (height i) (height j) (hheight_le i) (hheight_le j)

/-! ### Part 2: Purely rational excess-split decomposition of `oldBuchstabDensity` -/

/-- Purely rational, monotone upper bound on `r * ω(r) - 1` for all `r ≥ 1`,
vanishing identically for `r ≤ 2`. -/
def excessCap (r : ℝ) : ℝ :=
  max 0 (min (r - 2) ((buchstabEnvelopeConstant : ℝ) * r - 1))

theorem excessCap_nonneg (r : ℝ) : 0 ≤ excessCap r := le_max_left _ _

theorem excessCap_mono : Monotone excessCap := by
  intro a b hab
  unfold excessCap
  apply max_le_max_left
  apply min_le_min (by linarith)
  have hk : (0 : ℝ) ≤ (buchstabEnvelopeConstant : ℝ) := by norm_num [buchstabEnvelopeConstant]
  nlinarith

theorem excessCap_eq_zero_of_le_two {r : ℝ} (hr : r ≤ 2) : excessCap r = 0 := by
  unfold excessCap
  apply max_eq_left
  exact (min_le_left _ _).trans (by linarith)

/-- For any Buchstab solution `ω`, the normalized mark `x * ω(x / c) / c` is bounded
by `1 + excessCap (x / c)` for all `x / c ≥ 1`. -/
theorem buchstab_normalized_le_one_add_excessCap (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    {x c : ℝ} (hc : 0 < c) (hl : 1 ≤ x / c) :
    x * ω (x / c) / c ≤ 1 + excessCap (x / c) := by
  set r := x / c
  by_cases h2 : r ≤ 2
  · have he := buchstab_local_log_normalization ω hω hc hl (h2.trans (by norm_num))
    rw [logDensity, ite_eq_right (not_lt_of_ge h2), add_zero] at he
    rw [he]
    linarith [excessCap_nonneg r]
  · have h2' : 2 < r := lt_of_not_ge h2
    have hr0 : 0 ≤ r := by linarith
    have hcap : r * ω r ≤ (buchstabEnvelopeConstant : ℝ) * r := by
      have hg := (buchstab_global_cap_of_equations ω hω r h2'.le).le
      have hm := mul_le_mul_of_nonneg_right hg hr0
      linarith
    have hdiv : x * ω r / c = r * ω r := by dsimp [r]; ring
    rw [hdiv]
    by_cases h3 : r ≤ 3
    · have hmid : r * ω r = 1 + Real.log (r - 1) := by
        rw [hω.middle r h2'.le h3]
        field_simp [(show r ≠ 0 by linarith)]
      have hlog : Real.log (r - 1) ≤ r - 2 := by
        have hsub := Real.log_le_sub_one_of_pos (show 0 < r - 1 by linarith)
        linarith
      have hmin : r * ω r - 1 ≤ min (r - 2) ((buchstabEnvelopeConstant : ℝ) * r - 1) :=
        le_min (by linarith) (by linarith)
      have hmax : r * ω r - 1 ≤ excessCap r := hmin.trans (le_max_right _ _)
      linarith
    · have h3' : 3 < r := lt_of_not_ge h3
      have hmin_eq : min (r - 2) ((buchstabEnvelopeConstant : ℝ) * r - 1) =
          (buchstabEnvelopeConstant : ℝ) * r - 1 := by
        apply min_eq_right
        norm_num [buchstabEnvelopeConstant]
        linarith
      have hmax : (buchstabEnvelopeConstant : ℝ) * r - 1 ≤ excessCap r := by
        unfold excessCap
        rw [hmin_eq]
        exact le_max_right _ _
      linarith

/-- On `[1, 3]`, the local log bracket is also bounded by `1 + excessCap r`. -/
theorem one_add_logDensity_le_one_add_excessCap {r : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    1 + logDensity r ≤ 1 + excessCap r := by
  have he := buchstab_local_log_normalization realBuchstab real_buchstab_equations
    (x := r) (c := 1) zero_lt_one (by simpa using hr1) (by simpa using hr3)
  have hb := buchstab_normalized_le_one_add_excessCap realBuchstab real_buchstab_equations
    (x := r) (c := 1) zero_lt_one (by simpa using hr1)
  simp only [div_one] at he hb
  linarith

/-- Purely rational excess density capturing the exact difference between the genuine
conservative envelope `oldBuchstabDensity` and `(36 / 25) * outerDensity`. -/
noncomputable def excessDensity (K : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  conservativeWeight K u v * (1 + excessCap (v / (1 - 2 * u))) * excessCap (u / (1 - 2 * v))

theorem excessDensity_nonneg (K : ℝ → ℝ → ℝ) {u v : ℝ} (h : PreRegion u v) :
    0 ≤ excessDensity K u v := by
  obtain ⟨_, _, hu, hv, _, _, _, _, _, _, _⟩ := pre_region_conservative_margins h
  have hw : 0 ≤ conservativeWeight K u v := by
    unfold conservativeWeight
    apply div_nonneg
    · norm_num [buchstabEnvelopeConstant]
    · positivity
  exact mul_nonneg (mul_nonneg hw (by linarith [excessCap_nonneg (v / (1 - 2 * u))]))
    (excessCap_nonneg _)

theorem excessDensity_eq_zero_of_le (K : ℝ → ℝ → ℝ) {u v : ℝ}
    (hB : 0 < 1 - 2 * v) (hle : u + 4 * v ≤ 2) :
    excessDensity K u v = 0 := by
  have hr : u / (1 - 2 * v) ≤ 2 := (div_le_iff₀ hB).mpr (by linarith)
  simp [excessDensity, excessCap_eq_zero_of_le_two hr]

/-- Key pointwise decomposition on the entire residual triangle `PreRegion u v`:
the genuine conservative Buchstab envelope is bounded by `36/25` times the sharpened
logarithmic outer density plus the purely rational `excessDensity`. -/
theorem oldBuchstabDensity_le_scaled_plus_excess (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ)
    (hω : S300BuchstabEquations ω) {u v : ℝ} (h : PreRegion u v) :
    oldBuchstabDensity K ω u v ≤
      (36 / 25) * outerDensity K logDensity u v + excessDensity K u v := by
  obtain ⟨hd, hB, hu, hv, _, _, _, hv1, hv3, hu1, _⟩ := pre_region_conservative_margins h
  have hw : 0 ≤ conservativeWeight K u v := by
    unfold conservativeWeight
    apply div_nonneg
    · norm_num [buchstabEnvelopeConstant]
    · positivity
  have hvNorm := buchstab_local_log_normalization ω hω hd hv1 hv3
  have huBound := buchstab_normalized_le_one_add_excessCap ω hω hB hu1
  have hL1_nonneg : 0 ≤ 1 + logDensity (v / (1 - 2 * u)) := by
    have : 0 ≤ logDensity (v / (1 - 2 * u)) := by
      unfold logDensity
      split
      · next hlt => exact Real.log_nonneg (by linarith)
      · exact le_rfl
    linarith
  have hL2_nonneg : 0 ≤ logDensity (u / (1 - 3 * u + v)) := by
    unfold logDensity
    split
    · next hlt => exact Real.log_nonneg (by linarith)
    · exact le_rfl
  have hL1_cap := one_add_logDensity_le_one_add_excessCap hv1 hv3
  have hEx_nonneg := excessCap_nonneg (u / (1 - 2 * v))
  have hOld : oldBuchstabDensity K ω u v =
      conservativeWeight K u v *
        ((v * ω (v / (1 - 2 * u)) / (1 - 2 * u)) *
          (u * ω (u / (1 - 2 * v)) / (1 - 2 * v))) := by
    unfold oldBuchstabDensity conservativeWeight
    field_simp [hd.ne', hB.ne', hu.ne', hv.ne']
  have hScale : (36 / 25) * outerDensity K logDensity u v =
      conservativeWeight K u v *
        (1 + logDensity (v / (1 - 2 * u)) + logDensity (u / (1 - 3 * u + v))) := by
    unfold conservativeWeight outerDensity
    norm_num [buchstabEnvelopeConstant]
    ring
  rw [hOld, hvNorm, hScale, excessDensity]
  have hstep1 : (1 + logDensity (v / (1 - 2 * u))) * (u * ω (u / (1 - 2 * v)) / (1 - 2 * v)) ≤
      (1 + logDensity (v / (1 - 2 * u))) * (1 + excessCap (u / (1 - 2 * v))) :=
    mul_le_mul_of_nonneg_left huBound hL1_nonneg
  have hstep2 : (1 + logDensity (v / (1 - 2 * u))) * (1 + excessCap (u / (1 - 2 * v))) ≤
      (1 + logDensity (v / (1 - 2 * u)) + logDensity (u / (1 - 3 * u + v))) +
        (1 + excessCap (v / (1 - 2 * u))) * excessCap (u / (1 - 2 * v)) := by
    nlinarith
  have hcomb := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hw
  linarith

/-- Uniform pointwise conservative bound on `PreRegion u v` (extending
`oldCapDensity_le_scaled_log_mesh` from `Retained` to all of `PreRegion`). -/
theorem oldBuchstabDensity_le_uniform_scaled (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ)
    (hω : S300BuchstabEquations ω) {u v : ℝ} (h : PreRegion u v) :
    oldBuchstabDensity K ω u v ≤ (10224 / 3125) * outerDensity K logDensity u v := by
  obtain ⟨hd, hB, hu, hv, _, _, _, hv1, hv3, hu1, hu4⟩ := pre_region_conservative_margins h
  have hw : 0 ≤ conservativeWeight K u v := by
    unfold conservativeWeight
    apply div_nonneg
    · norm_num [buchstabEnvelopeConstant]
    · positivity
  have hvNorm := buchstab_local_log_normalization ω hω hd hv1 hv3
  have huCap := buchstab_normalized_cap ω hω hB hu1
  have hL1_nonneg : 0 ≤ 1 + logDensity (v / (1 - 2 * u)) := by
    unfold logDensity
    split
    · next hlt => linarith [Real.log_nonneg (show 1 ≤ v / (1 - 2 * u) - 1 by linarith)]
    · norm_num
  have hL2_nonneg : 0 ≤ logDensity (u / (1 - 3 * u + v)) := by
    unfold logDensity
    split
    · next hlt => exact Real.log_nonneg (by linarith)
    · exact le_rfl
  have hBcap : max 1 ((buchstabEnvelopeConstant : ℝ) * (u / (1 - 2 * v))) ≤ 284 / 125 := by
    norm_num [buchstabEnvelopeConstant]
    exact (mul_le_mul_of_nonneg_left hu4 (by norm_num : (0 : ℝ) ≤ 71 / 125)).trans_eq (by norm_num)
  have hOld : oldBuchstabDensity K ω u v =
      conservativeWeight K u v *
        ((v * ω (v / (1 - 2 * u)) / (1 - 2 * u)) *
          (u * ω (u / (1 - 2 * v)) / (1 - 2 * v))) := by
    unfold oldBuchstabDensity conservativeWeight
    field_simp [hd.ne', hB.ne', hu.ne', hv.ne']
  rw [hOld, hvNorm]
  calc
    conservativeWeight K u v * ((1 + logDensity (v / (1 - 2 * u))) * (u * ω (u / (1 - 2 * v)) / (1 - 2 * v)))
      ≤ conservativeWeight K u v * ((1 + logDensity (v / (1 - 2 * u))) * (284 / 125)) := by
        apply mul_le_mul_of_nonneg_left _ hw
        exact mul_le_mul_of_nonneg_left (huCap.trans hBcap) hL1_nonneg
    _ ≤ conservativeWeight K u v *
        ((1 + logDensity (v / (1 - 2 * u)) + logDensity (u / (1 - 3 * u + v))) * (284 / 125)) := by
        apply mul_le_mul_of_nonneg_left _ hw
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL2_nonneg) (by norm_num)
    _ = (10224 / 3125) * outerDensity K logDensity u v := by
        unfold conservativeWeight outerDensity
        norm_num [buchstabEnvelopeConstant]
        ring

/-- Exact geometry of the excess support `PreRegion u v ∧ 2 < u + 4 * v`:
in particular `v ≥ 11/28 > 3/8`, so the vertical reweighting profile `globalMark v`
vanishes identically across the entire excess region. -/
theorem excess_region_geometry {u v : ℝ} (h : PreRegion u v) (hex : 2 < u + 4 * v) :
    6 / 17 ≤ u ∧ u ≤ 3 / 7 ∧
      max u ((2 - u) / 4) ≤ v ∧
      v ≤ min (5 / 11) (min (4 * u - 1) ((3 - 2 * u) / 5)) ∧
      3 / 8 < v := by
  rcases h with ⟨hu, huv, hL, hR⟩
  refine ⟨by linarith, by linarith, max_le huv (by linarith),
    le_min (by linarith) (le_min hL (by linarith)), by linarith⟩

/-- Lebesgue-integral form of the excess-split decomposition against any measurable
a.e. majorant `G` of `excessDensity K` (avoiding any measurability hypothesis on `K`). -/
theorem lintegral_oldBuchstab_le_scaled_add_majorant (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (hSub : ∀ p ∈ S, PreRegion p.1 p.2)
    (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (G : ℝ × ℝ → ℝ≥0∞) (hGmeas : Measurable G)
    (hGdom : ∀ᵐ p ∂volume.restrict S, ENNReal.ofReal (excessDensity K p.1 p.2) ≤ G p) :
    (∫⁻ p in S, ENNReal.ofReal (oldBuchstabDensity K ω p.1 p.2) ∂volume) ≤
      ENNReal.ofReal (36 / 25) *
        (∫⁻ p in S, ENNReal.ofReal (outerDensity K logDensity p.1 p.2) ∂volume) +
      (∫⁻ p in S, G p ∂volume) := by
  have hAE : ∀ᵐ p ∂volume.restrict S,
      ENNReal.ofReal (oldBuchstabDensity K ω p.1 p.2) ≤
        ENNReal.ofReal ((36 / 25) * outerDensity K logDensity p.1 p.2) + G p := by
    filter_upwards [ae_restrict_mem hS, hGdom] with p hp hgp
    have hpt := oldBuchstabDensity_le_scaled_plus_excess K ω hω (hSub p hp)
    exact ((ENNReal.ofReal_le_ofReal hpt).trans ENNReal.ofReal_add_le).trans
      (add_le_add_right hgp _)
  calc
    (∫⁻ p in S, ENNReal.ofReal (oldBuchstabDensity K ω p.1 p.2) ∂volume)
      ≤ ∫⁻ p in S,
          (ENNReal.ofReal ((36 / 25) * outerDensity K logDensity p.1 p.2) + G p) ∂volume :=
        lintegral_mono_ae hAE
    _ = (∫⁻ p in S, ENNReal.ofReal ((36 / 25) * outerDensity K logDensity p.1 p.2) ∂volume) +
          (∫⁻ p in S, G p ∂volume) :=
        lintegral_add_right _ hGmeas
    _ = ENNReal.ofReal (36 / 25) *
          (∫⁻ p in S, ENNReal.ofReal (outerDensity K logDensity p.1 p.2) ∂volume) +
          (∫⁻ p in S, G p ∂volume) := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36 / 25)]
        rw [lintegral_const_mul' _ _ (by simp)]

/-! ### Part 3: Exact rational outer rectangle bound on `excessDensity` (36 slabs × 6 cells) -/

/-- Exact rational model mark for piece `i` (matching `UniversalLogGrid.modelMark`). -/
def modelMarkQ (i : ℕ) (u : ℚ) : ℚ :=
  if i < 12 then
    let a : ℚ := (UniversalLogGrid.phis[i]?.getD 0 : ℚ)
    let b : ℚ := (UniversalLogGrid.phis[i + 1]?.getD 0 : ℚ)
    (a + (b - a) * (288 * u - (96 + (i : ℚ)))) / 1000000
  else 0

theorem modelMarkQ_cast (i : ℕ) (u : ℚ) :
    (modelMarkQ i u : ℝ) = UniversalLogGrid.modelMark i (u : ℝ) := by
  by_cases hi : i < 12
  · rw [UniversalLogGrid.modelMark_eq_source_interpolation hi]
    simp only [modelMarkQ, ite_eq_left hi]
    push_cast
    ring
  · simp [modelMarkQ, UniversalLogGrid.modelMark, UniversalLogGrid.markSlope,
      UniversalLogGrid.markIntercept, hi]

/-- Exact rational kernel for horizontal piece `i` and vertical coordinate `v ≥ 3/8`
(where `globalMark v = 0`). -/
def modelKernelQ (i : ℕ) (u v : ℚ) : ℚ :=
  u * v - (384491 / 1000000) * (u + v) + (1472549 / 10000000) - (v - 1 / 3) * modelMarkQ i u

theorem modelKernelQ_cast (i : ℕ) (u v : ℚ) :
    (modelKernelQ i u v : ℝ) = UniversalLogGrid.modelKernel i 12 (u : ℝ) (v : ℝ) := by
  unfold modelKernelQ UniversalLogGrid.modelKernel
  have hc := UniversalLogGrid.model_coefficients
  have h12 : UniversalLogGrid.modelMark 12 (v : ℝ) = 0 := by
    simp [UniversalLogGrid.modelMark, UniversalLogGrid.markSlope, UniversalLogGrid.markIntercept]
  rw [hc.1, hc.2, h12, ← modelMarkQ_cast i u]
  push_cast
  ring

/-- Four-corner maximum of `|modelKernelQ i|` on `[x, X] × [y, Y]`. -/
def cornerMaxQ (i : ℕ) (x X y Y : ℚ) : ℚ :=
  max (max |modelKernelQ i x y| |modelKernelQ i x Y|)
    (max |modelKernelQ i X y| |modelKernelQ i X Y|)

theorem globalKernel_abs_le_cornerMaxQ {i : ℕ} {x X y Y : ℚ} {u v : ℝ}
    (hi : ExactPiece i u) (hu_ne : ∀ k, u ≠ (exactKnot k : ℝ))
    (hv_switch : 3 / 8 ≤ v)
    (hx : (x : ℝ) ≤ u) (hX : u ≤ (X : ℝ)) (hy : (y : ℝ) ≤ v) (hY : v ≤ (Y : ℝ)) :
    |UniversalLogGrid.globalKernel u v| ≤ (cornerMaxQ i x X y Y : ℝ) := by
  have heq : UniversalLogGrid.globalKernel u v = UniversalLogGrid.modelKernel i 12 u v := by
    rw [UniversalLogGrid.globalKernel, UniversalLogGrid.modelKernel,
      UniversalLogGrid.globalMark_eq_modelMark_of_piece hi hu_ne,
      UniversalLogGrid.globalMark_zero_of_switch_le hv_switch]
    simp [UniversalLogGrid.modelMark, UniversalLogGrid.markSlope, UniversalLogGrid.markIntercept]
  rw [heq]
  have hbil :
      |UniversalLogGrid.modelKernel i 12 u v| ≤
        max (max |UniversalLogGrid.modelKernel i 12 (x : ℝ) (y : ℝ)|
                 |UniversalLogGrid.modelKernel i 12 (x : ℝ) (Y : ℝ)|)
            (max |UniversalLogGrid.modelKernel i 12 (X : ℝ) (y : ℝ)|
                 |UniversalLogGrid.modelKernel i 12 (X : ℝ) (Y : ℝ)|) := by
    simp only [UniversalLogGrid.modelKernel_bilinear]
    exact QuadratureGrid.real_bilinear_abs_upper _ _ _ _ _ _ _ _ _ _ hx hX hy hY
  refine hbil.trans_eq ?_
  simp only [← modelKernelQ_cast, cornerMaxQ]
  push_cast
  rfl

/-- Purely rational version of `excessCap`. -/
def excessCapQ (r : ℚ) : ℚ :=
  max 0 (min (r - 2) ((71 / 125 : ℚ) * r - 1))

theorem excessCapQ_cast (r : ℚ) : (excessCapQ r : ℝ) = excessCap (r : ℝ) := by
  unfold excessCapQ excessCap buchstabEnvelopeConstant
  push_cast
  rfl

/-- Exact rational density upper bound for `excessDensity` on `[x, X] × [y, Y]`. -/
def cellExcessDensityQ (i : ℕ) (x X y Y : ℚ) : ℚ :=
  ((24 * (71 / 125 : ℚ) * cornerMaxQ i x X y Y) / ((1 - 2 * X) ^ 2 * x * y)) *
    (1 + excessCapQ (Y / (1 - 2 * X))) * excessCapQ (X / (1 - 2 * Y))

theorem cellExcessDensityQ_nonneg (i : ℕ) {x X y Y : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hX : X < 1 / 2) :
    0 ≤ cellExcessDensityQ i x X y Y := by
  unfold cellExcessDensityQ
  have hM : 0 ≤ cornerMaxQ i x X y Y :=
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h1 : 0 ≤ 1 + excessCapQ (Y / (1 - 2 * X)) := by
    have : 0 ≤ excessCapQ (Y / (1 - 2 * X)) := le_max_left _ _
    linarith
  have h2 : 0 ≤ excessCapQ (X / (1 - 2 * Y)) := le_max_left _ _
  have hd : 0 < 1 - 2 * X := by linarith
  positivity

/-- Pointwise excess density upper bound on any cell `[x, X] × [y, Y]` aligned with
horizontal piece `i` and lying in `v ≥ 3/8`. -/
theorem excessDensity_le_cellExcessDensityQ {i : ℕ} {x X y Y : ℚ} {u v : ℝ}
    (hi : ExactPiece i u) (hu_ne : ∀ k, u ≠ (exactKnot k : ℝ))
    (hx0 : 0 < x) (hy0 : 0 < y) (hXhalf : X < 1 / 2) (hYhalf : Y < 1 / 2)
    (hv_switch : 3 / 8 ≤ v)
    (hx : (x : ℝ) ≤ u) (hX : u ≤ (X : ℝ)) (hy : (y : ℝ) ≤ v) (hY : v ≤ (Y : ℝ)) :
    excessDensity UniversalLogGrid.globalKernel u v ≤ (cellExcessDensityQ i x X y Y : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy0
  have hXR : (X : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hXhalf
    push_cast at h
    exact h
  have hYR : (Y : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hYhalf
    push_cast at h
    exact h
  have hdX : (0 : ℝ) < 1 - 2 * (X : ℝ) := by linarith
  have hBY : (0 : ℝ) < 1 - 2 * (Y : ℝ) := by linarith
  have hdu : 1 - 2 * (X : ℝ) ≤ 1 - 2 * u := by linarith
  have hBv : 1 - 2 * (Y : ℝ) ≤ 1 - 2 * v := by linarith
  have huR : 0 < u := hxR.trans_le hx
  have hvR : 0 < v := hyR.trans_le hy
  have hK := globalKernel_abs_le_cornerMaxQ hi hu_ne hv_switch hx hX hy hY
  have hM0 : 0 ≤ (cornerMaxQ i x X y Y : ℝ) := (abs_nonneg _).trans hK
  have hkB0 : (0 : ℝ) ≤ (buchstabEnvelopeConstant : ℝ) := by norm_num [buchstabEnvelopeConstant]
  have hnum0 : 0 ≤ 24 * (buchstabEnvelopeConstant : ℝ) * (cornerMaxQ i x X y Y : ℝ) := by positivity
  have hden0 : 0 < (1 - 2 * (X : ℝ)) ^ 2 * (x : ℝ) * (y : ℝ) := by positivity
  have hden_le : (1 - 2 * (X : ℝ)) ^ 2 * (x : ℝ) * (y : ℝ) ≤ (1 - 2 * u) ^ 2 * u * v := by
    have hsq : (1 - 2 * (X : ℝ)) ^ 2 ≤ (1 - 2 * u) ^ 2 := pow_le_pow_left₀ hdX.le hdu 2
    have h1 := mul_le_mul hsq hx hxR.le (sq_nonneg _)
    exact mul_le_mul h1 hy hyR.le (mul_nonneg (sq_nonneg _) huR.le)
  have hW : conservativeWeight UniversalLogGrid.globalKernel u v ≤
      (24 * (buchstabEnvelopeConstant : ℝ) * (cornerMaxQ i x X y Y : ℝ)) /
        ((1 - 2 * (X : ℝ)) ^ 2 * (x : ℝ) * (y : ℝ)) := by
    unfold conservativeWeight
    refine div_le_div₀ hnum0 ?_ hden0 hden_le
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hr1 : v / (1 - 2 * u) ≤ (Y : ℝ) / (1 - 2 * (X : ℝ)) :=
    div_le_div₀ (hvR.le.trans hY) hY hdX hdu
  have hr2 : u / (1 - 2 * v) ≤ (X : ℝ) / (1 - 2 * (Y : ℝ)) :=
    div_le_div₀ (huR.le.trans hX) hX hBY hBv
  have hf1 : 1 + excessCap (v / (1 - 2 * u)) ≤ 1 + excessCap ((Y : ℝ) / (1 - 2 * (X : ℝ))) :=
    add_le_add le_rfl (excessCap_mono hr1)
  have hf2 : excessCap (u / (1 - 2 * v)) ≤ excessCap ((X : ℝ) / (1 - 2 * (Y : ℝ))) :=
    excessCap_mono hr2
  have hWupper0 : 0 ≤ (24 * (buchstabEnvelopeConstant : ℝ) * (cornerMaxQ i x X y Y : ℝ)) /
      ((1 - 2 * (X : ℝ)) ^ 2 * (x : ℝ) * (y : ℝ)) := div_nonneg hnum0 hden0.le
  have hprod := mul_le_mul
    (mul_le_mul hW hf1 (by linarith [excessCap_nonneg (v / (1 - 2 * u))]) hWupper0)
    hf2 (excessCap_nonneg _)
    (mul_nonneg hWupper0 (by linarith [excessCap_nonneg ((Y : ℝ) / (1 - 2 * (X : ℝ)))]))
  refine hprod.trans_eq ?_
  unfold cellExcessDensityQ
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat, excessCapQ_cast]
  norm_num [buchstabEnvelopeConstant]

/-- Scale `10^10` integer ceiling of a rational number, preventing denominator blowup
across sums over cells. -/
def excessScale : ℕ := 10^10

def ceilUnits (q : ℚ) : ℤ := ⌈(excessScale : ℚ) * q⌉

theorem rat_le_ceilUnits_div (q : ℚ) :
    (q : ℝ) ≤ ((ceilUnits q : ℤ) : ℝ) / (excessScale : ℝ) := by
  have hS : (0 : ℝ) < (excessScale : ℝ) := by norm_num [excessScale]
  apply (le_div_iff₀ hS).mpr
  have hq : (excessScale : ℚ) * q ≤ (ceilUnits q : ℚ) := Int.le_ceil _
  have hR : ((excessScale : ℚ) * q : ℝ) ≤ ((ceilUnits q : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hR
  linarith

theorem ceilUnits_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ ceilUnits q := by
  unfold ceilUnits
  exact Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) hq)

/-- Vertical lower and upper bounds of the excess strip on horizontal slab `[x, X]`. -/
def slabVLo (x X : ℚ) : ℚ := max x ((2 - X) / 4)

def slabVHi (breach : Bool) (x X : ℚ) : ℚ :=
  let h := min (5 / 11) (min (4 * X - 1) ((3 - 2 * x) / 5))
  if breach && decide (3 / 8 ≤ x) then min h (max ((9 - 14 * x) / 8) ((3 - x) / 6)) else h

/-- The `j`-th vertical subinterval among `nv` equal subdivisions of `[slabVLo, slabVHi]`. -/
def slabYCell (breach : Bool) (nv : ℕ) (x X : ℚ) (j : ℕ) : ℚ × ℚ :=
  let lo := slabVLo x X
  let hi := slabVHi breach x X
  (lo + (hi - lo) * (j : ℚ) / (nv : ℚ), lo + (hi - lo) * ((j : ℚ) + 1) / (nv : ℚ))

/-- Test whether a vertical cell lies strictly inside the excised open breach triangle. -/
def cellSkippedByBreach (breach : Bool) (x y : ℚ) : Bool :=
  breach && decide (3 / 8 ≤ x) && decide (9 ≤ 14 * x + 8 * y) && decide (3 ≤ x + 6 * y)

/-- Integer-scaled upper price of one vertical cell (zero if skipped by breach). -/
def cellExcessUnits (breach : Bool) (nv : ℕ) (i : ℕ) (x X : ℚ) (j : ℕ) : ℤ :=
  let (y, Y) := slabYCell breach nv x X j
  if cellSkippedByBreach breach x y then 0
  else ceilUnits (cellExcessDensityQ i x X y Y * (X - x) * (Y - y))

/-- Sum of integer-scaled cell prices across the `nv` vertical cells of one slab. -/
def slabExcessUnits (breach : Bool) (nv : ℕ) (s : ℕ × ℚ × ℚ) : ℤ :=
  let (i, x, X) := s
  if slabVHi breach x X ≤ slabVLo x X then 0
  else ((List.range nv).map (cellExcessUnits breach nv i x X)).sum

/-- Total integer-scaled excess price across a list of slabs. -/
def totalExcessUnits (breach : Bool) (nv : ℕ) (slabs : List (ℕ × ℚ × ℚ)) : ℤ :=
  (slabs.map (slabExcessUnits breach nv)).sum

/-- Exact piece-alignment check for a single slab `(i, x, X)`. -/
def slabPieceOK (s : ℕ × ℚ × ℚ) : Bool :=
  let (i, x, X) := s
  decide (6 / 17 ≤ x ∧ x < X ∧ X ≤ 3 / 7) &&
    if i < 12 then decide (exactKnot i ≤ x ∧ X ≤ exactKnot (i + 1))
    else decide (i = 12 ∧ 3 / 8 ≤ x)

/-- Contiguous partition check from `lo` to `hi` with piece alignment on every slab. -/
def slabsPartitionOK : ℚ → ℚ → List (ℕ × ℚ × ℚ) → Bool
  | lo, hi, [] => decide (lo = hi)
  | lo, hi, s :: rest =>
      decide (s.2.1 = lo) && slabPieceOK s && slabsPartitionOK s.2.2 hi rest

private theorem slabPieceOK_props {s : ℕ × ℚ × ℚ} (h : slabPieceOK s = true) :
    6 / 17 ≤ s.2.1 ∧ s.2.1 < s.2.2 ∧ s.2.2 ≤ 3 / 7 ∧
      ∀ u : ℝ, (s.2.1 : ℝ) ≤ u → u ≤ (s.2.2 : ℝ) → ExactPiece s.1 u := by
  rcases s with ⟨i, x, X⟩
  simp only [slabPieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hxlo, hxX, hXhi⟩, hp⟩ := h
  refine ⟨hxlo, hxX, hXhi, ?_⟩
  intro u hu hU
  by_cases hi : i < 12
  · simp only [ite_eq_left hi, decide_eq_true_eq] at hp
    left
    refine ⟨hi, ?_, ?_⟩
    · exact (Rat.cast_le.mpr hp.1).trans hu
    · exact hU.trans (Rat.cast_le.mpr hp.2)
  · simp only [ite_eq_right hi, decide_eq_true_eq] at hp
    right
    refine ⟨hp.1, ?_⟩
    have h38 : (3 / 8 : ℝ) ≤ (x : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hp.2
      push_cast at h
      exact h
    exact h38.trans hu

private theorem slabsPartition_cover {lo hi : ℚ} {slabs : List (ℕ × ℚ × ℚ)}
    (hok : slabsPartitionOK lo hi slabs = true) (hlt : lo < hi) {u : ℝ}
    (hlo : (lo : ℝ) ≤ u) (hhi : u ≤ (hi : ℝ)) :
    ∃ k : Fin slabs.length,
      (slabs[k].2.1 : ℝ) ≤ u ∧ u ≤ (slabs[k].2.2 : ℝ) ∧ slabPieceOK slabs[k] = true := by
  induction slabs generalizing lo with
  | nil =>
    simp only [slabsPartitionOK, decide_eq_true_eq] at hok
    exact absurd hok (ne_of_lt hlt)
  | cons s rest ih =>
    simp only [slabsPartitionOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨heq, hsp⟩, hrest⟩ := hok
    subst heq
    by_cases hu : u ≤ (s.2.2 : ℝ)
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hlo, hu, hsp⟩
    · have hu' : (s.2.2 : ℝ) < u := lt_of_not_ge hu
      have hlt' : s.2.2 < hi := by
        exact_mod_cast (hu'.trans_le hhi)
      obtain ⟨k, h1, h2, h3⟩ := ih hrest hlt' hu'.le
      exact ⟨⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩, h1, h2, h3⟩

private theorem vertical_uniform_cover {lo hi : ℚ} {nv : ℕ} (hnv : 0 < nv)
    (hlohi : lo < hi) {v : ℝ} (hlo : (lo : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ)) :
    ∃ j : Fin nv,
      ((lo + (hi - lo) * (j.1 : ℚ) / (nv : ℚ) : ℚ) : ℝ) ≤ v ∧
      v ≤ ((lo + (hi - lo) * ((j.1 : ℚ) + 1) / (nv : ℚ) : ℚ) : ℝ) := by
  have hnvR : (0 : ℝ) < (nv : ℝ) := by exact_mod_cast hnv
  have hdiff : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by
    have : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
    linarith
  let t : ℝ := (v - (lo : ℝ)) * (nv : ℝ) / ((hi : ℝ) - (lo : ℝ))
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  by_cases htop : v = (hi : ℝ)
  · refine ⟨⟨nv - 1, Nat.sub_lt hnv zero_lt_one⟩, ?_, ?_⟩
    · have hle : ((nv - 1 : ℕ) : ℝ) ≤ (nv : ℝ) := by exact_mod_cast Nat.sub_le nv 1
      push_cast
      rw [htop]
      have : ((hi : ℝ) - (lo : ℝ)) * ((nv - 1 : ℕ) : ℝ) / (nv : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
        rw [div_le_iff₀ hnvR]
        nlinarith
      linarith
    · have hsub : (((nv - 1 : ℕ) : ℝ) + 1) = (nv : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hnv
      push_cast
      rw [htop, hsub, mul_div_cancel_right₀ _ hnvR.ne']
      linarith
  · have hvlt : v < (hi : ℝ) := lt_of_le_of_ne hhi htop
    have htlt : t < (nv : ℝ) := by
      dsimp [t]
      rw [div_lt_iff₀ hdiff]
      nlinarith
    let j : ℕ := Nat.floor t
    have hjlt : j < nv := (Nat.floor_lt ht0).mpr htlt
    have hjlo : (j : ℝ) ≤ t := Nat.floor_le ht0
    have hjhi : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    refine ⟨⟨j, hjlt⟩, ?_, ?_⟩
    · push_cast
      have h1 : (j : ℝ) * ((hi : ℝ) - (lo : ℝ)) ≤ (v - (lo : ℝ)) * (nv : ℝ) := by
        dsimp [t] at hjlo
        rwa [le_div_iff₀ hdiff] at hjlo
      have h2 : ((hi : ℝ) - (lo : ℝ)) * (j : ℝ) / (nv : ℝ) ≤ v - (lo : ℝ) := by
        rw [div_le_iff₀ hnvR]
        linarith
      linarith
    · push_cast
      have h1 : (v - (lo : ℝ)) * (nv : ℝ) ≤ ((j : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ)) := by
        dsimp [t] at hjhi
        have := (div_lt_iff₀ hdiff).mp hjhi
        linarith
      have h2 : v - (lo : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) * ((j : ℝ) + 1) / (nv : ℝ) := by
        rw [le_div_iff₀ hnvR]
        linarith
      linarith

private theorem x_line_null (r : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p | p.1 = r} = 0 := by
  have he : {p : ℝ × ℝ | p.1 = r} = {r} ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({r} ×ˢ (Set.univ : Set ℝ)) = 0
  rw [Measure.prod_prod]
  simp

private theorem y_line_null (r : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = r} = 0 := by
  have he : {p : ℝ × ℝ | p.2 = r} = (Set.univ : Set ℝ) ×ˢ {r} := by ext p; simp
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((Set.univ : Set ℝ) ×ˢ {r}) = 0
  rw [Measure.prod_prod]
  simp

private theorem ae_avoid_rat_lines :
    ∀ᵐ p : ℝ × ℝ ∂volume, (∀ q : ℚ, p.1 ≠ (q : ℝ)) ∧ (∀ q : ℚ, p.2 ≠ (q : ℝ)) := by
  have hx : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ q : ℚ, p.1 ≠ (q : ℝ) := by
    rw [ae_all_iff]
    intro q
    rw [ae_iff]
    simpa only [not_not] using x_line_null (q : ℝ)
  have hy : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ q : ℚ, p.2 ≠ (q : ℝ) := by
    rw [ae_all_iff]
    intro q
    rw [ae_iff]
    simpa only [not_not] using y_line_null (q : ℝ)
  exact hx.and hy

private theorem slabVLo_ge_switch {x X : ℚ} (hX : X ≤ 3 / 7) : 3 / 8 < slabVLo x X := by
  unfold slabVLo
  have h1 : (3 / 8 : ℚ) < (2 - X) / 4 := by linarith
  exact h1.trans_le (le_max_right _ _)

private theorem slabVHi_le_5_11 (breach : Bool) (x X : ℚ) : slabVHi breach x X ≤ 5 / 11 := by
  unfold slabVHi
  split
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact min_le_left _ _

private theorem slabYCell_bounds {breach : Bool} {nv : ℕ} (hnv : 0 < nv)
    {x X : ℚ} (hX : X ≤ 3 / 7) (hlohi : slabVLo x X < slabVHi breach x X)
    {j : ℕ} (hj : j < nv) :
    let (y, Y) := slabYCell breach nv x X j
    3 / 8 < y ∧ y < Y ∧ Y ≤ 5 / 11 := by
  dsimp only [slabYCell]
  have hnvQ : (0 : ℚ) < (nv : ℚ) := by exact_mod_cast hnv
  have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  have hj1 : (j : ℚ) + 1 ≤ (nv : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hdiff : 0 < slabVHi breach x X - slabVLo x X := sub_pos.mpr hlohi
  have hlo : 3 / 8 < slabVLo x X := slabVLo_ge_switch hX
  have hhi : slabVHi breach x X ≤ 5 / 11 := slabVHi_le_5_11 breach x X
  have hy_ge : slabVLo x X ≤ slabVLo x X + (slabVHi breach x X - slabVLo x X) * (j : ℚ) / (nv : ℚ) := by
    have : 0 ≤ (slabVHi breach x X - slabVLo x X) * (j : ℚ) / (nv : ℚ) := by positivity
    linarith
  have hY_le : slabVLo x X + (slabVHi breach x X - slabVLo x X) * ((j : ℚ) + 1) / (nv : ℚ) ≤ slabVHi breach x X := by
    have : (slabVHi breach x X - slabVLo x X) * ((j : ℚ) + 1) / (nv : ℚ) ≤ slabVHi breach x X - slabVLo x X := by
      rw [div_le_iff₀ hnvQ]
      nlinarith
    linarith
  have hyY : slabVLo x X + (slabVHi breach x X - slabVLo x X) * (j : ℚ) / (nv : ℚ) <
      slabVLo x X + (slabVHi breach x X - slabVLo x X) * ((j : ℚ) + 1) / (nv : ℚ) := by
    have : (slabVHi breach x X - slabVLo x X) * (j : ℚ) / (nv : ℚ) <
        (slabVHi breach x X - slabVLo x X) * ((j : ℚ) + 1) / (nv : ℚ) := by
      rw [div_lt_div_iff_of_pos_right hnvQ]
      nlinarith
    linarith
  exact ⟨hlo.trans_le hy_ge, hyY, hY_le.trans hhi⟩

private theorem slabV_contains {breach : Bool} {x X : ℚ} {u v : ℝ}
    (hpre : PreRegion u v) (hex : 2 < u + 4 * v)
    (hbreach : breach = true → 3 / 8 ≤ u → ¬ (9 < 14 * u + 8 * v ∧ 3 < u + 6 * v))
    (hx : (x : ℝ) ≤ u) (hX : u ≤ (X : ℝ)) :
    (slabVLo x X : ℝ) ≤ v ∧ v ≤ (slabVHi breach x X : ℝ) := by
  obtain ⟨_, _, hvlo, hvhi, _⟩ := excess_region_geometry hpre hex
  constructor
  · unfold slabVLo
    push_cast
    exact max_le (hx.trans hpre.2.1) (by linarith)
  · unfold slabVHi
    have hbase : v ≤ ((min (5 / 11 : ℚ) (min (4 * X - 1) ((3 - 2 * x) / 5)) : ℚ) : ℝ) := by
      push_cast
      refine le_min ?_ (le_min ?_ ?_)
      · exact hvhi.trans (min_le_left _ _)
      · have := hvhi.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      · have := hvhi.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
    by_cases hcond : (breach && decide (3 / 8 ≤ x)) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have h38R : (3 / 8 : ℝ) ≤ (x : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hcond.2
        push_cast at h
        exact h
      have hu38 : 3 / 8 ≤ u := h38R.trans hx
      have hnot := hbreach hcond.1 hu38
      have hor : 14 * u + 8 * v ≤ 9 ∨ u + 6 * v ≤ 3 := by
        by_contra hcon
        push Not at hcon
        exact hnot hcon
      push_cast at hbase ⊢
      refine le_min hbase ?_
      rcases hor with h1 | h2
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    · rw [ite_eq_right hcond]
      exact hbase

private theorem slabsPartition_pieceOK {lo hi : ℚ} {slabs : List (ℕ × ℚ × ℚ)}
    (hok : slabsPartitionOK lo hi slabs = true) (k : Fin slabs.length) :
    slabPieceOK slabs[k] = true := by
  have hall : ∀ l : List (ℕ × ℚ × ℚ), ∀ a b : ℚ, slabsPartitionOK a b l = true →
      ∀ s ∈ l, slabPieceOK s = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hs; cases hs
    | cons s rest ih =>
      intro a b hpart t ht
      simp only [slabsPartitionOK, Bool.and_eq_true] at hpart
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hpart.1.2
      · exact ih _ _ hpart.2 t ht
  exact hall slabs lo hi hok slabs[k] (List.getElem_mem k.isLt)

private theorem cellExcessUnits_nonneg {breach : Bool} {nv : ℕ} (hnv : 0 < nv)
    {s : ℕ × ℚ × ℚ} (hsp : slabPieceOK s = true)
    (hlohi : slabVLo s.2.1 s.2.2 < slabVHi breach s.2.1 s.2.2) {j : ℕ} (hj : j < nv) :
    0 ≤ cellExcessUnits breach nv s.1 s.2.1 s.2.2 j := by
  obtain ⟨hx6, hxX, hX37, _⟩ := slabPieceOK_props hsp
  have hyb := slabYCell_bounds hnv hX37 hlohi hj
  dsimp only at hyb
  unfold cellExcessUnits
  dsimp only
  split
  · exact le_rfl
  · apply ceilUnits_nonneg
    have hxpos : (0 : ℚ) < s.2.1 := by linarith
    have hypos : (0 : ℚ) < (slabYCell breach nv s.2.1 s.2.2 j).1 := by linarith
    have hXhalf : s.2.2 < 1 / 2 := by linarith
    have hd := cellExcessDensityQ_nonneg s.1 (Y := (slabYCell breach nv s.2.1 s.2.2 j).2)
      hxpos hypos hXhalf
    have hdx : 0 ≤ s.2.2 - s.2.1 := by linarith
    have hdy : 0 ≤ (slabYCell breach nv s.2.1 s.2.2 j).2 -
        (slabYCell breach nv s.2.1 s.2.2 j).1 := by linarith
    exact mul_nonneg (mul_nonneg hd hdx) hdy

private theorem sum_cellVal_eq_totalExcessUnits (breach : Bool) (nv : ℕ)
    (slabs : List (ℕ × ℚ × ℚ)) :
    (∑ idx : Fin slabs.length × Fin nv,
      if slabVLo slabs[idx.1].2.1 slabs[idx.1].2.2 < slabVHi breach slabs[idx.1].2.1 slabs[idx.1].2.2 then
        ((cellExcessUnits breach nv slabs[idx.1].1 slabs[idx.1].2.1 slabs[idx.1].2.2 idx.2.1 : ℤ) : ℝ) /
          (excessScale : ℝ)
      else 0) =
      ((totalExcessUnits breach nv slabs : ℤ) : ℝ) / (excessScale : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hSlabSum (k : Fin slabs.length) :
      (∑ j : Fin nv,
        if slabVLo slabs[k].2.1 slabs[k].2.2 < slabVHi breach slabs[k].2.1 slabs[k].2.2 then
          ((cellExcessUnits breach nv slabs[k].1 slabs[k].2.1 slabs[k].2.2 j.1 : ℤ) : ℝ) /
            (excessScale : ℝ)
        else 0) =
        ((slabExcessUnits breach nv slabs[k] : ℤ) : ℝ) / (excessScale : ℝ) := by
    unfold slabExcessUnits
    dsimp only
    by_cases hlohi : slabVLo slabs[k].2.1 slabs[k].2.2 < slabVHi breach slabs[k].2.1 slabs[k].2.2
    · rw [ite_eq_right (not_le_of_gt hlohi)]
      simp only [ite_eq_left hlohi, ← Finset.sum_div]
      congr 1
      rw [← Int.cast_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => cellExcessUnits breach nv slabs[k].1 slabs[k].2.1 slabs[k].2.2 j)]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    · have hle : slabVHi breach slabs[k].2.1 slabs[k].2.2 ≤ slabVLo slabs[k].2.1 slabs[k].2.2 :=
        le_of_not_gt hlohi
      rw [ite_eq_left hle]
      simp only [ite_eq_right hlohi, Finset.sum_const_zero, Int.cast_zero, zero_div]
  simp_rw [hSlabSum, ← Finset.sum_div, ← Int.cast_sum]
  congr 1
  congr 1
  unfold totalExcessUnits
  rw [← List.sum_ofFn (f := fun k : Fin slabs.length => slabExcessUnits breach nv slabs[k])]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- General sound measurable step-function majorant for `excessDensity` over any
measurable subset `S ⊆ PreRegion` satisfying the optional breach exclusion.
Returns an explicit `Measurable` majorant `G` dominating `ofReal (excessDensity ...)` a.e.
on `S`, with `∫⁻ p in S, G p ≤ ofReal (totalExcessUnits / excessScale)`. -/
theorem exists_measurable_excess_majorant_of_slabs (breach : Bool) (nv : ℕ) (hnv : 0 < nv)
    (slabs : List (ℕ × ℚ × ℚ)) (hok : slabsPartitionOK (6 / 17) (3 / 7) slabs = true)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hPre : ∀ p ∈ S, PreRegion p.1 p.2)
    (hBreach : ∀ p ∈ S, breach = true → 3 / 8 ≤ p.1 → ¬ (9 < 14 * p.1 + 8 * p.2 ∧ 3 < p.1 + 6 * p.2)) :
    ∃ G : ℝ × ℝ → ℝ≥0∞, Measurable G ∧
      (∀ᵐ p ∂volume.restrict S, ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ≤ G p) ∧
      (∫⁻ p in S, G p ∂volume) ≤
        ENNReal.ofReal (((totalExcessUnits breach nv slabs : ℤ) : ℝ) / (excessScale : ℝ)) := by
  let Idx := Fin slabs.length × Fin nv
  let sAt (idx : Idx) : ℕ × ℚ × ℚ := slabs[idx.1]
  let active (idx : Idx) : Prop :=
    let (_, x, X) := sAt idx
    let (y, _) := slabYCell breach nv x X idx.2.1
    slabVLo x X < slabVHi breach x X ∧ cellSkippedByBreach breach x y = false
  let xLo (idx : Idx) : ℝ := (sAt idx).2.1
  let xHi (idx : Idx) : ℝ := (sAt idx).2.2
  let yLo (idx : Idx) : ℝ := (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1
  let yHi (idx : Idx) : ℝ := (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).2
  let rect (idx : Idx) : Set (ℝ × ℝ) := closedRectangle (xLo idx) (xHi idx) (yLo idx) (yHi idx)
  let upper (idx : Idx) : ℝ≥0∞ :=
    if active idx then
      let (i, x, X) := sAt idx
      let (y, Y) := slabYCell breach nv x X idx.2.1
      ENNReal.ofReal (cellExcessDensityQ i x X y Y : ℝ)
    else 0
  let ids : Finset Idx := Finset.univ.filter (fun idx =>
    let (_, x, X) := sAt idx
    let (y, _) := slabYCell breach nv x X idx.2.1
    decide (slabVLo x X < slabVHi breach x X) && !cellSkippedByBreach breach x y)
  have hmem_ids (idx : Idx) : idx ∈ ids ↔ active idx := by
    simp [ids, active]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => ∑ idx ∈ ids, (rect idx).indicator (fun _ => upper idx) p
  have hGmeas : Measurable G :=
    Finset.measurable_sum ids fun idx _ =>
      measurable_const.indicator (measurableSet_closedRectangle _ _ _ _)
  have hall_piece : ∀ k : Fin slabs.length, slabPieceOK slabs[k] = true :=
    slabsPartition_pieceOK hok
  have hGdom : ∀ᵐ p ∂volume.restrict S,
      ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ≤ G p := by
    rw [ae_restrict_iff' hS]
    filter_upwards [UniversalPolynomialGrid.ae_avoid_exactKnots, ae_avoid_rat_lines] with p hknots hrat
    intro hpS
    have hpre := hPre p hpS
    rcases le_or_gt (p.1 + 4 * p.2) 2 with hle | hpex
    · have hB := (pre_region_conservative_margins hpre).2.1
      rw [excessDensity_eq_zero_of_le _ hB hle, ENNReal.ofReal_zero]
      exact zero_le
    · obtain ⟨hu_lo, hu_hi, _, _, hv38⟩ := excess_region_geometry hpre hpex
      have hlo_cast : ((6 / 17 : ℚ) : ℝ) ≤ p.1 := by push_cast; exact hu_lo
      have hhi_cast : p.1 ≤ ((3 / 7 : ℚ) : ℝ) := by push_cast; exact hu_hi
      obtain ⟨k, hxk, hXk, hsp⟩ := slabsPartition_cover hok (by norm_num) hlo_cast hhi_cast
      obtain ⟨hx6, hxX, hX37, hpiece⟩ := slabPieceOK_props hsp
      have hvbounds := slabV_contains hpre hpex (hBreach p hpS) hxk hXk
      have hvstrict : (slabVLo (slabs[k]).2.1 (slabs[k]).2.2 : ℝ) <
          (slabVHi breach (slabs[k]).2.1 (slabs[k]).2.2 : ℝ) := by
        have hlt1 : (slabVLo (slabs[k]).2.1 (slabs[k]).2.2 : ℝ) < p.2 :=
          lt_of_le_of_ne hvbounds.1 (hrat.2 _).symm
        exact hlt1.trans_le hvbounds.2
      have hlohi : slabVLo (slabs[k]).2.1 (slabs[k]).2.2 <
          slabVHi breach (slabs[k]).2.1 (slabs[k]).2.2 := by
        exact_mod_cast hvstrict
      obtain ⟨j, hyj, hYj⟩ := vertical_uniform_cover hnv hlohi hvbounds.1 hvbounds.2
      let idx : Idx := (k, j)
      have hnotSkip : cellSkippedByBreach breach (slabs[k]).2.1
          (slabYCell breach nv (slabs[k]).2.1 (slabs[k]).2.2 j.1).1 = false := by
        by_contra hsk
        have hsk' : cellSkippedByBreach breach (slabs[k]).2.1
            (slabYCell breach nv (slabs[k]).2.1 (slabs[k]).2.2 j.1).1 = true :=
          Bool.eq_true_of_not_eq_false hsk
        simp only [cellSkippedByBreach, Bool.and_eq_true, decide_eq_true_eq] at hsk'
        obtain ⟨⟨⟨hb, h38⟩, h14⟩, h6⟩ := hsk'
        have hxlt : ((slabs[k]).2.1 : ℝ) < p.1 := lt_of_le_of_ne hxk (hrat.1 _).symm
        have hylt : ((slabYCell breach nv (slabs[k]).2.1 (slabs[k]).2.2 j.1).1 : ℝ) < p.2 :=
          lt_of_le_of_ne hyj (hrat.2 _).symm
        have h38R : (3 / 8 : ℝ) ≤ ((slabs[k]).2.1 : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr h38
          push_cast at h
          exact h
        have hu38 : 3 / 8 ≤ p.1 := h38R.trans hxk
        have h14R : (9 : ℝ) ≤ 14 * ((slabs[k]).2.1 : ℝ) +
            8 * ((slabYCell breach nv (slabs[k]).2.1 (slabs[k]).2.2 j.1).1 : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr h14
          push_cast at h
          exact h
        have h6R : (3 : ℝ) ≤ ((slabs[k]).2.1 : ℝ) +
            6 * ((slabYCell breach nv (slabs[k]).2.1 (slabs[k]).2.2 j.1).1 : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr h6
          push_cast at h
          exact h
        exact hBreach p hpS hb hu38 ⟨by linarith, by linarith⟩
      have hact : active idx := ⟨hlohi, hnotSkip⟩
      have hp_mem : p ∈ rect idx := ⟨⟨hxk, hXk⟩, ⟨hyj, hYj⟩⟩
      have hpt : ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ≤ upper idx := by
        simp only [upper, ite_eq_left hact]
        apply ENNReal.ofReal_le_ofReal
        have hyb := slabYCell_bounds hnv hX37 hlohi j.isLt
        dsimp only at hyb
        exact excessDensity_le_cellExcessDensityQ (hpiece p.1 hxk hXk) hknots.1
          (by linarith) (by linarith) (by linarith) (by linarith) hv38.le hxk hXk hyj hYj
      calc
        ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2)
          ≤ upper idx := hpt
        _ = (rect idx).indicator (fun _ => upper idx) p :=
              (indicator_of_mem hp_mem (fun _ => upper idx)).symm
        _ ≤ G p := Finset.single_le_sum (f := fun t => (rect t).indicator (fun _ => upper t) p)
              (fun _ _ => zero_le) ((hmem_ids idx).mpr hact)
  have hGint : (∫⁻ p in S, G p ∂volume) ≤
      ∑ idx ∈ ids, (ENNReal.ofReal (xHi idx - xLo idx) * ENNReal.ofReal (yHi idx - yLo idx)) * upper idx := by
    calc
      (∫⁻ p in S, G p ∂volume)
        = ∑ idx ∈ ids, ∫⁻ p in S, (rect idx).indicator (fun _ => upper idx) p ∂volume :=
          lintegral_finsetSum ids fun idx _ =>
            measurable_const.indicator (measurableSet_closedRectangle _ _ _ _)
      _ = ∑ idx ∈ ids, (volume.restrict S) (rect idx) * upper idx := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          exact (lintegral_indicator_const (measurableSet_closedRectangle _ _ _ _) _).trans (mul_comm _ _)
      _ ≤ ∑ idx ∈ ids, volume (rect idx) * upper idx := by
          refine Finset.sum_le_sum fun idx _ => ?_
          exact mul_le_mul_left (Measure.restrict_le_self (rect idx)) (upper idx)
      _ = ∑ idx ∈ ids, (ENNReal.ofReal (xHi idx - xLo idx) * ENNReal.ofReal (yHi idx - yLo idx)) * upper idx := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [volume_closedRectangle]
  have hTerm (idx : Idx) (hidx : idx ∈ ids) :
      (ENNReal.ofReal (xHi idx - xLo idx) * ENNReal.ofReal (yHi idx - yLo idx)) * upper idx ≤
        ENNReal.ofReal (((cellExcessUnits breach nv (sAt idx).1 (sAt idx).2.1 (sAt idx).2.2 idx.2.1 : ℤ) : ℝ) /
          (excessScale : ℝ)) := by
    have hact : active idx := (hmem_ids idx).mp hidx
    obtain ⟨hx6, hxX, hX37, _⟩ := slabPieceOK_props (hall_piece idx.1)
    have hyb := slabYCell_bounds hnv hX37 hact.1 idx.2.isLt
    dsimp only at hyb
    have hskip : cellSkippedByBreach breach (sAt idx).2.1
        (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1 = false := hact.2
    simp only [upper, ite_eq_left hact]
    dsimp only [cellExcessUnits]
    rw [hskip]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdx : 0 ≤ xHi idx - xLo idx := by
      dsimp [xLo, xHi]
      have : ((sAt idx).2.1 : ℝ) ≤ ((sAt idx).2.2 : ℝ) := by exact_mod_cast hxX.le
      linarith
    have hdy : 0 ≤ yHi idx - yLo idx := by
      dsimp [yLo, yHi]
      have : ((slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1 : ℝ) ≤
          ((slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).2 : ℝ) := by
        exact_mod_cast hyb.2.1.le
      linarith
    rw [← ENNReal.ofReal_mul hdx, ← ENNReal.ofReal_mul (mul_nonneg hdx hdy)]
    apply ENNReal.ofReal_le_ofReal
    have hmul_eq : (xHi idx - xLo idx) * (yHi idx - yLo idx) *
        (cellExcessDensityQ (sAt idx).1 (sAt idx).2.1 (sAt idx).2.2
          (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1
          (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).2 : ℝ) =
        ((cellExcessDensityQ (sAt idx).1 (sAt idx).2.1 (sAt idx).2.2
          (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1
          (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).2 *
          ((sAt idx).2.2 - (sAt idx).2.1) *
          ((slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).2 -
           (slabYCell breach nv (sAt idx).2.1 (sAt idx).2.2 idx.2.1).1) : ℚ) : ℝ) := by
      dsimp [xLo, xHi, yLo, yHi]
      push_cast
      ring
    rw [hmul_eq]
    exact rat_le_ceilUnits_div _
  let cellVal (idx : Idx) : ℝ :=
    if slabVLo (sAt idx).2.1 (sAt idx).2.2 < slabVHi breach (sAt idx).2.1 (sAt idx).2.2 then
      ((cellExcessUnits breach nv (sAt idx).1 (sAt idx).2.1 (sAt idx).2.2 idx.2.1 : ℤ) : ℝ) /
        (excessScale : ℝ)
    else 0
  have hcellVal_nonneg (idx : Idx) : 0 ≤ cellVal idx := by
    dsimp only [cellVal]
    split
    · next hlohi =>
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact_mod_cast cellExcessUnits_nonneg hnv (hall_piece idx.1) hlohi idx.2.isLt
    · exact le_rfl
  refine ⟨G, hGmeas, hGdom, ?_⟩
  calc
    (∫⁻ p in S, G p ∂volume)
      ≤ ∑ idx ∈ ids, (ENNReal.ofReal (xHi idx - xLo idx) * ENNReal.ofReal (yHi idx - yLo idx)) * upper idx := hGint
    _ ≤ ∑ idx ∈ ids, ENNReal.ofReal (cellVal idx) := by
        apply Finset.sum_le_sum
        intro idx hidx
        have hact := (hmem_ids idx).mp hidx
        have h1 : slabVLo (sAt idx).2.1 (sAt idx).2.2 < slabVHi breach (sAt idx).2.1 (sAt idx).2.2 := hact.1
        dsimp only [cellVal]
        rw [ite_eq_left h1]
        exact hTerm idx hidx
    _ ≤ ∑ idx : Idx, ENNReal.ofReal (cellVal idx) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ = ENNReal.ofReal (∑ idx : Idx, cellVal idx) :=
        (ENNReal.ofReal_sum_of_nonneg (fun idx _ => hcellVal_nonneg idx)).symm
    _ = ENNReal.ofReal (((totalExcessUnits breach nv slabs : ℤ) : ℝ) / (excessScale : ℝ)) := by
        congr 1
        exact sum_cellVal_eq_totalExcessUnits breach nv slabs

/-- Direct `lintegral` bound on `excessDensity` following from the measurable majorant. -/
theorem lintegral_excessDensity_le_of_slabs (breach : Bool) (nv : ℕ) (hnv : 0 < nv)
    (slabs : List (ℕ × ℚ × ℚ)) (hok : slabsPartitionOK (6 / 17) (3 / 7) slabs = true)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hPre : ∀ p ∈ S, PreRegion p.1 p.2)
    (hBreach : ∀ p ∈ S, breach = true → 3 / 8 ≤ p.1 → ¬ (9 < 14 * p.1 + 8 * p.2 ∧ 3 < p.1 + 6 * p.2)) :
    (∫⁻ p in S, ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ∂volume) ≤
      ENNReal.ofReal (((totalExcessUnits breach nv slabs : ℤ) : ℝ) / (excessScale : ℝ)) := by
  obtain ⟨G, _, hGdom, hGint⟩ :=
    exists_measurable_excess_majorant_of_slabs breach nv hnv slabs hok S hS hPre hBreach
  exact (lintegral_mono_ae hGdom).trans hGint

/-- The 36 adaptive rational slabs covering the post-breach excess region `[6/17, 3/7]`. -/
def postBreachSlabs : List (ℕ × ℚ × ℚ) :=
  [(5, 6/17, 17/48), (6, 17/48, 103/288), (7, 103/288, 23/64), (7, 23/64, 13/36),
   (8, 13/36, 4/11), (8, 4/11, 35/96), (9, 35/96, 53/144), (10, 53/144, 107/288),
   (11, 107/288, 3/8), (12, 3/8, 217/576), (12, 217/576, 109/288), (12, 109/288, 73/192),
   (12, 73/192, 55/144), (12, 55/144, 221/576), (12, 221/576, 37/96), (12, 37/96, 223/576),
   (12, 223/576, 7/18), (12, 7/18, 67/171), (12, 67/171, 15/38), (12, 15/38, 849/2128),
   (12, 849/2128, 1707/4256), (12, 1707/4256, 429/1064), (12, 429/1064, 1725/4256),
   (12, 1725/4256, 867/2128), (12, 867/2128, 249/608), (12, 249/608, 219/532),
   (12, 219/532, 1761/4256), (12, 1761/4256, 885/2128), (12, 885/2128, 1779/4256),
   (12, 1779/4256, 447/1064), (12, 447/1064, 1797/4256), (12, 1797/4256, 129/304),
   (12, 129/304, 3621/8512), (12, 3621/8512, 1815/4256), (12, 1815/4256, 3639/8512),
   (12, 3639/8512, 3/7)]

/-- The 36 adaptive rational slabs covering the pre-breach excess region `[6/17, 3/7]`. -/
def preBreachSlabs : List (ℕ × ℚ × ℚ) :=
  [(5, 6/17, 17/48), (6, 17/48, 103/288), (7, 103/288, 23/64), (7, 23/64, 13/36),
   (8, 13/36, 4/11), (8, 4/11, 35/96), (9, 35/96, 53/144), (10, 53/144, 107/288),
   (11, 107/288, 3/8), (12, 3/8, 675/1792), (12, 675/1792, 339/896), (12, 339/896, 681/1792),
   (12, 681/1792, 171/448), (12, 171/448, 345/896), (12, 345/896, 87/224), (12, 87/224, 351/896),
   (12, 351/896, 177/448), (12, 177/448, 51/128), (12, 51/128, 717/1792), (12, 717/1792, 45/112),
   (12, 45/112, 723/1792), (12, 723/1792, 363/896), (12, 363/896, 729/1792), (12, 729/1792, 183/448),
   (12, 183/448, 105/256), (12, 105/256, 369/896), (12, 369/896, 741/1792), (12, 741/1792, 93/224),
   (12, 93/224, 747/1792), (12, 747/1792, 375/896), (12, 375/896, 753/1792), (12, 753/1792, 27/64),
   (12, 27/64, 759/1792), (12, 759/1792, 381/896), (12, 381/896, 765/1792), (12, 765/1792, 3/7)]

theorem postBreachSlabs_partition_ok :
    slabsPartitionOK (6 / 17) (3 / 7) postBreachSlabs = true := by
  decide +kernel

theorem preBreachSlabs_partition_ok :
    slabsPartitionOK (6 / 17) (3 / 7) preBreachSlabs = true := by
  decide +kernel

theorem postBreachSlabs_excess_units_le :
    totalExcessUnits true 6 postBreachSlabs ≤ 11677614 := by
  decide +kernel

theorem preBreachSlabs_excess_units_le :
    totalExcessUnits false 6 preBreachSlabs ≤ 14472019 := by
  decide +kernel

/-- Unconditional, zero-hypothesis certified bound on the post-breach excess integral:
`∫_{retainedSet} excessDensity ≤ 11677614 / 10^10` (`< 0.001168`). -/
theorem lintegral_excessDensity_retained_le :
    (∫⁻ p in retainedSet, ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((11677614 : ℝ) / 10^10) := by
  have h := lintegral_excessDensity_le_of_slabs true 6 (by decide) postBreachSlabs
    postBreachSlabs_partition_ok retainedSet measurableSet_retainedSet
    (fun p hp => retained_to_preRegion hp)
    (fun p hp _ _ => hp.2.2.2.2)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu : ((totalExcessUnits true 6 postBreachSlabs : ℤ) : ℝ) ≤ 11677614 := by
    exact_mod_cast postBreachSlabs_excess_units_le
  have hS : (excessScale : ℝ) = 10^10 := by norm_num [excessScale]
  rw [hS]
  linarith

/-- Unconditional, zero-hypothesis certified bound on the pre-breach excess integral:
`∫_{preSet} excessDensity ≤ 14472019 / 10^10` (`< 0.001448`). -/
theorem lintegral_excessDensity_preSet_le :
    (∫⁻ p in preSet, ENNReal.ofReal (excessDensity UniversalLogGrid.globalKernel p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((14472019 : ℝ) / 10^10) := by
  have h := lintegral_excessDensity_le_of_slabs false 6 (by decide) preBreachSlabs
    preBreachSlabs_partition_ok preSet preSet_measurableSet
    (fun _ hp => hp)
    (fun _ _ hfalse _ => by cases hfalse)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu : ((totalExcessUnits false 6 preBreachSlabs : ℤ) : ℝ) ≤ 14472019 := by
    exact_mod_cast preBreachSlabs_excess_units_le
  have hS : (excessScale : ℝ) = 10^10 := by norm_num [excessScale]
  rw [hS]
  linarith

/-- **Main universal post-breach conservative bound (`< 0.004`)**:
Combining `oldBuchstabDensity_le_scaled_plus_excess` with the certified logarithmic mesh
checkpoint (`UniversalBridge.retained_logarithmic_integral_upper`, `≤ 1889404 / 10^9`) and
the 36-slab × 6-cell excess cover proves that the genuine conservative stratified-square
envelope (with no off-diagonal cutoff, PSD, `d'`, or joint-semiprime obstruction) stays
strictly below `0.00389 < 0.004` (`> 99.611%` precision). -/
theorem retained_oldBuchstab_le_00389_of_log_mesh (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (hmesh : (∫⁻ p in retainedSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((1889404 : ℝ) / 10^9)) :
    (∫⁻ p in retainedSet,
        ENNReal.ofReal (oldBuchstabDensity UniversalLogGrid.globalKernel ω p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((389 : ℝ) / 10^5) := by
  obtain ⟨G, hGmeas, hGdom, hGint⟩ :=
    exists_measurable_excess_majorant_of_slabs true 6 (by decide) postBreachSlabs
      postBreachSlabs_partition_ok retainedSet measurableSet_retainedSet
      (fun p hp => retained_to_preRegion hp)
      (fun p hp _ _ => hp.2.2.2.2)
  have hsplit := lintegral_oldBuchstab_le_scaled_add_majorant retainedSet measurableSet_retainedSet
    (fun p hp => retained_to_preRegion hp) UniversalLogGrid.globalKernel ω hω G hGmeas hGdom
  have hbase : ENNReal.ofReal (36 / 25) *
      (∫⁻ p in retainedSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((272074176 : ℝ) / 10^11) := by
    refine (mul_le_mul_right hmesh (ENNReal.ofReal (36 / 25))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36 / 25)]
    norm_num
  have hGnum : (∫⁻ p in retainedSet, G p ∂volume) ≤ ENNReal.ofReal ((11677614 : ℝ) / 10^10) := by
    refine hGint.trans (ENNReal.ofReal_le_ofReal ?_)
    have hu : ((totalExcessUnits true 6 postBreachSlabs : ℤ) : ℝ) ≤ 11677614 := by
      exact_mod_cast postBreachSlabs_excess_units_le
    have hS : (excessScale : ℝ) = 10^10 := by norm_num [excessScale]
    rw [hS]
    linarith
  refine hsplit.trans ((add_le_add hbase hGnum).trans ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-- Concrete specialization to the constructed Buchstab function `realBuchstab` (zero
Buchstab hypothesis), strictly below `0.004`. -/
theorem retained_realBuchstab_le_00389_of_log_mesh
    (hmesh : (∫⁻ p in retainedSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((1889404 : ℝ) / 10^9)) :
    (∫⁻ p in retainedSet,
        ENNReal.ofReal (oldBuchstabDensity UniversalLogGrid.globalKernel realBuchstab p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((389 : ℝ) / 10^5) :=
  retained_oldBuchstab_le_00389_of_log_mesh realBuchstab real_buchstab_equations hmesh

/-- **Main universal pre-breach conservative bound (`≤ 0.00444`)**:
Combining `oldBuchstabDensity_le_scaled_plus_excess` with the certified pre-breach
logarithmic mesh bound (`UniversalPreBreach.prebreach_logarithmic_integral_upper`,
`≤ 2075 / 10^6`) and the 36-slab × 6-cell pre-breach excess cover proves the genuine
conservative envelope stays below `0.00444` (`> 99.556%` precision). -/
theorem preSet_oldBuchstab_le_00444_of_log_mesh (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (hpre : (∫⁻ p in preSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((2075 : ℝ) / 10^6)) :
    (∫⁻ p in preSet,
        ENNReal.ofReal (oldBuchstabDensity UniversalLogGrid.globalKernel ω p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((444 : ℝ) / 10^5) := by
  obtain ⟨G, hGmeas, hGdom, hGint⟩ :=
    exists_measurable_excess_majorant_of_slabs false 6 (by decide) preBreachSlabs
      preBreachSlabs_partition_ok preSet preSet_measurableSet
      (fun _ hp => hp)
      (fun _ _ hfalse _ => by cases hfalse)
  have hsplit := lintegral_oldBuchstab_le_scaled_add_majorant preSet preSet_measurableSet
    (fun _ hp => hp) UniversalLogGrid.globalKernel ω hω G hGmeas hGdom
  have hbase : ENNReal.ofReal (36 / 25) *
      (∫⁻ p in preSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((2988 : ℝ) / 10^6) := by
    refine (mul_le_mul_right hpre (ENNReal.ofReal (36 / 25))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36 / 25)]
    norm_num
  have hGnum : (∫⁻ p in preSet, G p ∂volume) ≤ ENNReal.ofReal ((14472019 : ℝ) / 10^10) := by
    refine hGint.trans (ENNReal.ofReal_le_ofReal ?_)
    have hu : ((totalExcessUnits false 6 preBreachSlabs : ℤ) : ℝ) ≤ 14472019 := by
      exact_mod_cast preBreachSlabs_excess_units_le
    have hS : (excessScale : ℝ) = 10^10 := by norm_num [excessScale]
    rw [hS]
    linarith
  refine hsplit.trans ((add_le_add hbase hGnum).trans ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-! ### Part 4: Characteristic `p = 5` and `p = 7` conservative bounds -/

/-- Both characteristic-specific retained wedges lie inside `PreRegion`. -/
theorem p57_retained_to_preRegion (p : P57Grid.Preset) {u v : ℝ} (h : P57Grid.Retained p u v) :
    PreRegion u v := by
  have ha := P57Grid.alpha_range p
  have ha0 : (0 : ℝ) ≤ (P57Grid.alpha p : ℝ) := by exact_mod_cast ha.1
  have ha1 : (P57Grid.alpha p : ℝ) ≤ 1 / 2 := by
    have ht := (Rat.cast_le (K := ℝ)).mpr ha.2
    push_cast at ht
    exact ht
  have hlower : u + (P57Grid.alpha p : ℝ) * (1 - 2 * u) ≤ v := h.lower
  have hL : v ≤ 4 * u - 1 := h.left
  have hR : v ≤ (3 - 2 * u) / 5 := h.right
  have hu_half : 0 ≤ 1 - 2 * u := by nlinarith
  have huv : u ≤ v := by nlinarith
  have hu3 : 1 / 3 ≤ u := by linarith
  exact ⟨hu3, huv, hL, by linarith⟩

/-- Genuine conservative Buchstab mesh density for characteristics `p = 5` and `p = 7`. -/
noncomputable def conservativeP57MeshDensity (p : P57Grid.Preset) (ω : ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  let s := P57Grid.selectedSlab p z.1
  ENNReal.ofReal (oldBuchstabDensity (P57Grid.cellKernel p s.1 (P57Grid.rowMidpoint p s)) ω z.1 z.2)

/-- Pointwise conservative transfer for the characteristic-specific meshes. -/
theorem conservative_p57_mesh_le_scaled (p : P57Grid.Preset) (ω : ℝ → ℝ)
    (hω : S300BuchstabEquations ω) :
    (∫⁻ z in P57Grid.retainedSet p, conservativeP57MeshDensity p ω z ∂volume) ≤
      ENNReal.ofReal (10224 / 3125) *
        (∫⁻ z in P57Grid.retainedSet p, P57Grid.meshDensity p z ∂volume) := by
  calc
    (∫⁻ z in P57Grid.retainedSet p, conservativeP57MeshDensity p ω z ∂volume)
      ≤ ∫⁻ z in P57Grid.retainedSet p,
          ENNReal.ofReal (10224 / 3125) * P57Grid.meshDensity p z ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (P57Grid.retainedSet_measurable p)] with z hz
        have hpre := p57_retained_to_preRegion p hz
        unfold conservativeP57MeshDensity P57Grid.meshDensity
        dsimp only
        have hpt := oldBuchstabDensity_le_uniform_scaled
          (P57Grid.cellKernel p (P57Grid.selectedSlab p z.1).1
            (P57Grid.rowMidpoint p (P57Grid.selectedSlab p z.1))) ω hω hpre
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10224 / 3125)]
        exact ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal (10224 / 3125) *
          (∫⁻ z in P57Grid.retainedSet p, P57Grid.meshDensity p z ∂volume) :=
        lintegral_const_mul' _ _ (by simp)

/-- **Characteristic `p = 5` conservative bound (`< 0.000039`, `> 99.9961%` precision)**:
transfers `P57Grid.characteristicFive_mesh_integral_upper` (`≤ 119 / 10^7`) to the
genuine conservative Buchstab envelope. -/
theorem conservative_five_mesh_integral_of_bound (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (hfive : (∫⁻ z in P57Grid.retainedSet .five, P57Grid.meshDensity .five z ∂volume) ≤
      ENNReal.ofReal ((119 : ℝ) / 10^7)) :
    (∫⁻ z in P57Grid.retainedSet .five, conservativeP57MeshDensity .five ω z ∂volume) ≤
      ENNReal.ofReal ((38933 : ℝ) / 10^9) := by
  refine (conservative_p57_mesh_le_scaled .five ω hω).trans ?_
  refine (mul_le_mul_right hfive (ENNReal.ofReal (10224 / 3125))).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10224 / 3125)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-- **Characteristic `p = 7` conservative bound (`< 0.000237`, `> 99.9763%` precision)**:
transfers `P57Grid.characteristicSeven_mesh_integral_upper` (`≤ 723 / 10^7`) to the
genuine conservative Buchstab envelope. -/
theorem conservative_seven_mesh_integral_of_bound (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (hseven : (∫⁻ z in P57Grid.retainedSet .seven, P57Grid.meshDensity .seven z ∂volume) ≤
      ENNReal.ofReal ((723 : ℝ) / 10^7)) :
    (∫⁻ z in P57Grid.retainedSet .seven, conservativeP57MeshDensity .seven ω z ∂volume) ≤
      ENNReal.ofReal ((236543 : ℝ) / 10^9) := by
  refine (conservative_p57_mesh_le_scaled .seven ω hω).trans ?_
  refine (mul_le_mul_right hseven (ENNReal.ofReal (10224 / 3125))).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10224 / 3125)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-- Summary exact rational checkpoints for all four repaired conservative bounds. -/
theorem repaired_conservative_margin_summary :
    (389 : ℚ) / 10^5 < 4 / 1000 ∧
    (444 : ℚ) / 10^5 < 5 / 1000 ∧
    (38933 : ℚ) / 10^9 < 39 / 10^6 ∧
    (236543 : ℚ) / 10^9 < 237 / 10^6 := by
  norm_num

end OddTwin.Certs.Quadrature.CutoffRepair
