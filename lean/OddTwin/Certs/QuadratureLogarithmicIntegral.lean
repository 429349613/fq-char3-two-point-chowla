module

public import OddTwin.Certs.QuadraturePolynomialIntegral
public import OddTwin.Certs.QuadratureLogarithmicSum
public import OddTwin.Certs.QuadratureUniversalLogCellMajorant
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! Connects the exact logarithmic grid sum to its actual real integral.
The pointwise step is isolated as an almost-everywhere bound on matching
rectangles, never as a claim about overlapping wrong branches. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open MeasureTheory
open scoped ENNReal BigOperators

attribute [local irreducible] actualRectangleIndices actualSlabIndices

noncomputable def actualLogarithmicPrice (r : ActualRectangleIndex) : ℝ :=
  (logarithmicCellCost r : ℝ) / 10^22

theorem lintegral_logarithmic_le_actual_prices (g : ℝ × ℝ → ℝ)
    (hpoint : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retainedSet →
      ∀ r ∈ actualRectangleIndices, ∀ j, ActualRectangleMatches r j p →
        g p * actualArea r ≤ actualLogarithmicPrice r) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (g p) ∂volume) ≤
      ∑ r ∈ actualRectangleIndices, ENNReal.ofReal (actualLogarithmicPrice r) := by
  let upper (r : ActualRectangleIndex) := ENNReal.ofReal (actualLogarithmicPrice r / actualArea r)
  refine (lintegral_le_finite_rectangular_witness_sum actualRectangleIndices retainedSet
    measurableSet_retainedSet actualXLo actualXHi actualYLo actualYHi upper
    (fun p => ENNReal.ofReal (g p)) ?_).trans (le_of_eq ?_)
  · filter_upwards [actualRectangle_cover_ae, hpoint] with p hc hp
    intro hz
    obtain ⟨r, hr, j, hj⟩ := hc hz
    have hA := actual_area_pos_of_margins (actual_rectangle_margins hr)
    exact ⟨r, hr, ActualRectangleMatches.mem hj,
      ENNReal.ofReal_le_ofReal ((le_div_iff₀ hA).2 (hp hz r hr j hj))⟩
  · apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hx, hy⟩ := actualRectangle_widths_pos hr
    dsimp [upper]
    rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul (mul_nonneg hx.le hy.le)]
    change ENNReal.ofReal (actualArea r * (actualLogarithmicPrice r / actualArea r)) = _
    congr 1
    field_simp [(actual_area_pos_of_margins (actual_rectangle_margins hr)).ne']

theorem lintegral_logarithmic_le_slab_bound (g : ℝ × ℝ → ℝ) (limit : ℚ)
    (hRatio : RatioUnitsNonneg)
    (hpoint : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retainedSet →
      ∀ r ∈ actualRectangleIndices, ∀ j, ActualRectangleMatches r j p →
        g p * actualArea r ≤ actualLogarithmicPrice r)
    (hsum : (∑ s ∈ actualSlabIndices, logarithmicSlabCost s) ≤ limit) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (g p) ∂volume) ≤
      ENNReal.ofReal ((limit : ℝ) / 10^22) := by
  apply (lintegral_logarithmic_le_actual_prices g hpoint).trans
  have hp : ∀ r ∈ actualRectangleIndices, 0 ≤ actualLogarithmicPrice r := by
    intro r hr
    unfold actualLogarithmicPrice
    exact div_nonneg (by exact_mod_cast logarithmicCellCost_nonneg hRatio hr) (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg hp]
  apply ENNReal.ofReal_le_ofReal
  simp only [actualLogarithmicPrice, ← Finset.sum_div, ← Rat.cast_sum]
  gcongr
  exact_mod_cast (logarithmic_cell_sum_le_slab_sum hRatio).trans hsum

theorem actual_ratio_units_nonneg : RatioUnitsNonneg := by
  intro n d hd hn
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : 0 < (UniversalLogGrid.L : ℝ) := by norm_num [UniversalLogGrid.L]
  have hu := UniversalLogGrid.log_le_model_ratioUnits n d hd hn
  have hlog := Real.log_nonneg ((one_le_div hdR).2 hnR)
  have h : 0 ≤ (UniversalLogGrid.ratioUnits n d : ℝ) := by
    simpa only [zero_mul] using (le_div_iff₀ hl).mp (hlog.trans hu)
  exact_mod_cast h

theorem actualLogarithmicPrice_eq (r : ActualRectangleIndex) :
    actualLogarithmicPrice r = UniversalLogGrid.rectanglePrice r := by
  simp [actualLogarithmicPrice, logarithmicCellCost, UniversalLogGrid.rectanglePrice,
    UniversalLogGrid.rectangleFraction, Rat.cast_div]

theorem actual_logarithmic_pointwise_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retainedSet →
      ∀ r ∈ actualRectangleIndices, ∀ j, ActualRectangleMatches r j p →
        outerDensity UniversalLogGrid.globalKernel QuadratureGrid.logDensity p.1 p.2 *
          actualArea r ≤ actualLogarithmicPrice r := by
  filter_upwards [UniversalPolynomialGrid.ae_avoid_exactKnots] with p hk
  intro _ r hr j hm
  simpa only [actualArea, actualLogarithmicPrice_eq] using
    UniversalLogGrid.actual_global_logarithmic_cell_majorant hr hm hk.1 hk.2

/-- The analytic retained logarithmic integral reduces to the actual
arithmetic sum, with no geometry, scale, mark or log lookup hypotheses. -/
theorem lintegral_actual_logarithmic_le_slab_bound (limit : ℚ)
    (hsum : (∑ s ∈ actualSlabIndices, logarithmicSlabCost s) ≤ limit) :
    (∫⁻ p in retainedSet, ENNReal.ofReal
      (outerDensity UniversalLogGrid.globalKernel QuadratureGrid.logDensity p.1 p.2) ∂volume) ≤
        ENNReal.ofReal ((limit : ℝ) / 10^22) :=
  lintegral_logarithmic_le_slab_bound _ limit actual_ratio_units_nonneg
    actual_logarithmic_pointwise_ae hsum

end OddTwin.Certs.Quadrature.UniversalBridge
