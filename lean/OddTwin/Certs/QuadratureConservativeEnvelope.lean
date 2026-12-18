module

public import OddTwin.Certs.QuadratureOrderedUnionRepair
public import OddTwin.Certs.S300Buch
import Mathlib.Tactic

/-!
# Quantitative conservative fallback for the retained integral

The old safe square changes the prefactor by 36/25. That exact
rescaling applies only to an unchanged bracket. The old stratified
comparison instead has two independently bounded Buchstab marks at
cutoffs d=1-2u and B=1-2v; its second cutoff is not d'=1-3u+v. A
separate, rigorously conservative domination transfers that old
integrand to the existing sharp-kernel logarithmic mesh.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion

open MeasureTheory UniversalBridge
open QuadratureGrid (logDensity)
open scoped ENNReal

private theorem logDensity_nonneg (t : ℝ) : 0 ≤ logDensity t := by
  by_cases h : 2 < t
  · rw [logDensity, ite_eq_left h]
    exact Real.log_nonneg (by linarith)
  · simp [logDensity, h]

/-- The exact original stratified geometry holds at retained points. -/
theorem retained_conservative_cell_margins {u v : ℝ} (h : Retained u v) :
    6 * (1 - 2 * v) > 1 - 2 * u ∧
      2 * (1 - 2 * u) < 3 * u ∧ 4 * (1 - 2 * u) < 3 * (1 - v) := by
  have hLv : v ≤ 4 * u - 1 := h.2.2.1
  have hRv : 5 * v + 2 * u ≤ 3 := h.2.2.2.1
  have hhalf : u < 1 / 2 := by linarith [h.2.1]
  exact ⟨by linarith [h.1], by linarith [h.1], by linarith⟩

/-- The actual old cutoffs have different ratio ranges. On this region
the first mark uses the exact local log formula, but the second can
reach ratio four and can need a global Buchstab bound. -/
theorem retained_old_ratio_bounds {u v : ℝ} (h : Retained u v) :
    0 < 1 - 2 * u ∧ 0 < 1 - 2 * v ∧ 0 < u ∧ 0 < v ∧
      1 ≤ v / (1 - 2 * u) ∧ v / (1 - 2 * u) ≤ 3 ∧
      1 ≤ u / (1 - 2 * v) ∧ u / (1 - 2 * v) ≤ 4 := by
  have hL : v ≤ 4 * u - 1 := h.2.2.1
  have hR : 5 * v + 2 * u ≤ 3 := h.2.2.2.1
  have hle := h.2.1
  have hu := h.1
  have hd : 0 < 1 - 2 * u := by linarith
  have hB : 0 < 1 - 2 * v := by linarith
  exact ⟨hd, hB, by linarith, by linarith,
    (le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith),
    (le_div_iff₀ hB).mpr (by linarith), (div_le_iff₀ hB).mpr (by linarith)⟩

/-- The smaller mark has ratio four at the retained left-top vertex
when the old cutoff 1-2v is used. -/
theorem old_cutoff_ratio_four_example :
    Retained (4 / 11) (5 / 11) ∧ (4 / 11 : ℝ) / (1 - 2 * (5 / 11)) = 4 := by
  norm_num [Retained]

/-- The normalized Buchstab mark in the exact range one to three. -/
theorem buchstab_local_log_normalization (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    {x c : ℝ} (hc : 0 < c) (hl : 1 ≤ x / c) (hh : x / c ≤ 3) :
    x * ω (x / c) / c = 1 + logDensity (x / c) := by
  have hx : x ≠ 0 := (show 0 < x from by
    have h := (le_div_iff₀ hc).mp hl
    linarith).ne'
  by_cases hm : x / c ≤ 2
  · rw [hω.short _ hl hm, logDensity, ite_eq_right (not_lt_of_ge hm), add_zero]
    field_simp [hx, hc.ne']
  · have hm' := lt_of_not_ge hm
    rw [hω.middle _ hm'.le hh, logDensity, ite_eq_left hm']
    field_simp [hx, hc.ne']

/-- At larger ratios the same normalized mark is bounded by the cap, and
at ratios up to two it equals one. -/
theorem buchstab_normalized_cap (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    {x c : ℝ} (hc : 0 < c) (hl : 1 ≤ x / c) :
    x * ω (x / c) / c ≤ max 1 ((buchstabEnvelopeConstant : ℝ) * (x / c)) := by
  by_cases hm : x / c ≤ 2
  · have h := buchstab_local_log_normalization ω hω hc hl (hm.trans (by norm_num))
    rw [logDensity, ite_eq_right (not_lt_of_ge hm), add_zero] at h
    exact h.le.trans (le_max_left _ _)
  · have h := (buchstab_global_cap_of_equations ω hω (x / c) (lt_of_not_ge hm).le).le
    have hdiv : x * ω (x / c) / c = (x / c) * ω (x / c) := by ring
    rw [hdiv, mul_comm]
    exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)).trans (le_max_right _ _)

/-- Kernel weight with the original conservative prefactor. -/
noncomputable def conservativeWeight (K : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (24 * (buchstabEnvelopeConstant : ℝ) * |K u v|) / ((1 - 2 * u)^2 * u * v)

private theorem conservativeWeight_nonneg (K : ℝ → ℝ → ℝ) {u v : ℝ} (h : Retained u v) :
    0 ≤ conservativeWeight K u v := by
  obtain ⟨_, _, hu, hv, _, _, _, _⟩ := retained_old_ratio_bounds h
  unfold conservativeWeight
  apply div_nonneg
  · norm_num [buchstabEnvelopeConstant]
  · positivity

/-- The old independent Buchstab product, with its own correct smaller
mark cutoff and the two-orientation conservative prefactor. -/
noncomputable def oldBuchstabDensity (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (24 * (buchstabEnvelopeConstant : ℝ) * |K u v| / (1 - 2 * u)^2) *
    (ω (v / (1 - 2 * u)) / (1 - 2 * u)) *
      (ω (u / (1 - 2 * v)) / (1 - 2 * v))

/-- An explicit envelope for the genuine old product: the first mark
uses its exact local formula, the second uses the proven Buchstab cap. -/
noncomputable def oldCapDensity (K : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  conservativeWeight K u v *
    ((1 + logDensity (v / (1 - 2 * u))) *
      max 1 ((buchstabEnvelopeConstant : ℝ) * (u / (1 - 2 * v))))

theorem oldBuchstabDensity_le_oldCapDensity (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ)
    (hω : S300BuchstabEquations ω) {u v : ℝ} (h : Retained u v) :
    oldBuchstabDensity K ω u v ≤ oldCapDensity K u v := by
  obtain ⟨hd, hB, hu, hv, hlow, hhigh, hulow, _⟩ := retained_old_ratio_bounds h
  have hvNorm := buchstab_local_log_normalization ω hω hd hlow hhigh
  have huCap := buchstab_normalized_cap ω hω hB hulow
  have h₀ : 0 ≤ 1 + logDensity (v / (1 - 2 * u)) := by linarith [logDensity_nonneg (v / (1 - 2 * u))]
  have he : oldBuchstabDensity K ω u v =
      conservativeWeight K u v *
        ((v * ω (v / (1 - 2 * u)) / (1 - 2 * u)) *
          (u * ω (u / (1 - 2 * v)) / (1 - 2 * v))) := by
    unfold oldBuchstabDensity conservativeWeight
    field_simp [hd.ne', hB.ne', hu.ne', hv.ne']
  rw [he, hvNorm, oldCapDensity]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huCap h₀)
    (conservativeWeight_nonneg K h)

/-- If the three-term bracket really were unchanged, the exact
pointwise change would only be 36/25. This is not the old Buchstab
product. -/
noncomputable def oldPrefactorSameBracket (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) (u v : ℝ) : ℝ :=
  conservativeWeight K u v *
    (1 + bump (v / (1 - 2 * u)) + bump (u / (1 - 3 * u + v)))

theorem oldPrefactorSameBracket_eq (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) (u v : ℝ) :
    oldPrefactorSameBracket K bump u v = (36 / 25) * outerDensity K bump u v := by
  unfold oldPrefactorSameBracket conservativeWeight outerDensity
  norm_num [buchstabEnvelopeConstant]
  ring

theorem lintegral_oldPrefactorSameBracket (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (oldPrefactorSameBracket K bump p.1 p.2) ∂volume) =
      ENNReal.ofReal (36 / 25) *
        (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity K bump p.1 p.2) ∂volume) := by
  simp_rw [oldPrefactorSameBracket_eq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36 / 25)]
  exact lintegral_const_mul' _ _ (by simp)

/-- An unconditionally valid pointwise transfer for the explicit old
cap envelope, trading a larger factor for the changed cutoff and the
independent product. -/
theorem oldCapDensity_le_scaled_log_mesh (K : ℝ → ℝ → ℝ) {u v : ℝ} (h : Retained u v) :
    oldCapDensity K u v ≤ (10224 / 3125) * outerDensity K logDensity u v := by
  obtain ⟨_, _, _, _, _, _, _, huB⟩ := retained_old_ratio_bounds h
  let a := logDensity (v / (1 - 2 * u))
  let b := logDensity (u / (1 - 3 * u + v))
  have ha : 0 ≤ 1 + a := by linarith [logDensity_nonneg (v / (1 - 2 * u))]
  have hb : 0 ≤ b := logDensity_nonneg _
  have hBcap : max 1 ((buchstabEnvelopeConstant : ℝ) * (u / (1 - 2 * v))) ≤ 284 / 125 := by
    norm_num [buchstabEnvelopeConstant]
    exact (mul_le_mul_of_nonneg_left huB (by norm_num : (0 : ℝ) ≤ 71 / 125)).trans_eq (by norm_num)
  calc
    oldCapDensity K u v ≤ conservativeWeight K u v * ((1 + a + b) * (284 / 125)) := by
      unfold oldCapDensity
      apply mul_le_mul_of_nonneg_left _ (conservativeWeight_nonneg K h)
      exact (mul_le_mul_of_nonneg_left hBcap ha).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by norm_num))
    _ = _ := by
      unfold conservativeWeight outerDensity
      dsimp only [a, b]
      norm_num [buchstabEnvelopeConstant]
      ring

/-- The transfer uses the very same retained region and kernel; only
the explicit bound on the old cutoff product incurs a larger factor. -/
theorem lintegral_oldCapDensity_le_scaled_log_mesh (K : ℝ → ℝ → ℝ) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (oldCapDensity K p.1 p.2) ∂volume) ≤
      ENNReal.ofReal (10224 / 3125) *
        (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity K logDensity p.1 p.2) ∂volume) := by
  calc
    _ ≤ ∫⁻ p in retainedSet,
        ENNReal.ofReal ((10224 / 3125) * outerDensity K logDensity p.1 p.2) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_retainedSet] with p h
      exact ENNReal.ofReal_le_ofReal (oldCapDensity_le_scaled_log_mesh K h)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10224 / 3125)]
      exact lintegral_const_mul' _ _ (by simp)

/-- The unmodified old Buchstab product is also dominated by the
rescaled logarithmic quadrature. -/
theorem lintegral_oldBuchstabDensity_le_scaled_log_mesh (K : ℝ → ℝ → ℝ) (ω : ℝ → ℝ)
    (hω : S300BuchstabEquations ω) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (oldBuchstabDensity K ω p.1 p.2) ∂volume) ≤
      ENNReal.ofReal (10224 / 3125) *
        (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity K logDensity p.1 p.2) ∂volume) := by
  refine (lintegral_mono_ae ?_).trans (lintegral_oldCapDensity_le_scaled_log_mesh K)
  filter_upwards [ae_restrict_mem measurableSet_retainedSet] with p h
  exact ENNReal.ofReal_le_ofReal (oldBuchstabDensity_le_oldCapDensity K ω hω h)

/-- Exact rescaled checkpoints; the first two require an unchanged
density bracket, while the third also covers the old product cap. -/
theorem conservative_numeric_checkpoints :
    (36 / 25 : ℚ) * (1889404 / 10^9) = 272074176 / 10^11 ∧
    (36 / 25 : ℚ) * (1965592 / 10^9) = 283045248 / 10^11 ∧
    (10224 / 3125 : ℚ) * (1889404 / 10^9) = 618152527872 / 10^14 := by norm_num

/-- Transfer the existing universal logarithmic numerical checkpoint
to the explicit old cap for the same kernel. -/
theorem old_cap_checkpoint_of_log_mesh (K : ℝ → ℝ → ℝ)
    (hmesh : (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity K logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((1889404 : ℝ) / 10^9)) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (oldCapDensity K p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((618152527872 : ℝ) / 10^14) := by
  refine (lintegral_oldCapDensity_le_scaled_log_mesh K).trans ?_
  refine (mul_le_mul_right hmesh (ENNReal.ofReal (10224 / 3125))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10224 / 3125)]
  norm_num

end OddTwin.Certs.Quadrature.OrderedUnion
