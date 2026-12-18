module

public import OddTwin.Certs.QuadraturePreBreachCover
import Mathlib.Tactic

/-!
# Literal positive-part logarithms on the pre-breach domain

The grid price uses a gated logarithm. On this domain both denominator
ratios are at least one, so it agrees exactly with the positive parts
appearing in the manuscript's outer integral, not just with an upper bound.
-/

set_option autoImplicit false

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPreBreach

open MeasureTheory
open OddTwin.Certs.QuadratureGrid (logDensity logDensity_eq_positive_part)
open UniversalLogGrid (globalKernel)
open scoped ENNReal

theorem pre_region_ratio_domain {u v : ℝ} (h : PreRegion u v) :
    0 < 1 - 2 * u ∧ 0 < 1 - 3 * u + v ∧
      1 ≤ v / (1 - 2 * u) ∧ 1 ≤ u / (1 - 3 * u + v) := by
  have hd : 0 < 1 - 2 * u := by linarith [h.2.1,h.2.2.2]
  have hdd : 0 < 1 - 3 * u + v := by linarith [h.2.1]
  refine ⟨hd,hdd,?_,?_⟩
  · exact (le_div_iff₀ hd).2 (by linarith [h.1,h.2.1])
  · exact (le_div_iff₀ hdd).2 (by linarith [h.2.2.1])

/-- The integrand in the manuscript's `eq:outer-integral`, at the pinned
logarithmic profile. -/
noncomputable def positivePartLogarithmicIntegrand (u v : ℝ) : ℝ :=
  ((142 / 15) * |globalKernel u v| *
    (1 + max 0 (Real.log (v / (1 - 2*u) - 1)) +
      max 0 (Real.log (u / (1 - 3*u + v) - 1)))) / ((1 - 2*u)^2*u*v)

theorem pre_outer_density_eq_positive_part {u v : ℝ} (h : PreRegion u v) :
    outerDensity globalKernel logDensity u v = positivePartLogarithmicIntegrand u v := by
  obtain ⟨_,_,h₁,h₂⟩ := pre_region_ratio_domain h
  rw [outerDensity, logDensity_eq_positive_part h₁, logDensity_eq_positive_part h₂]
  rfl

theorem pre_lintegral_eq_positive_part :
    (∫⁻ p in preSet, ENNReal.ofReal (outerDensity globalKernel logDensity p.1 p.2) ∂volume) =
      ∫⁻ p in preSet, ENNReal.ofReal (positivePartLogarithmicIntegrand p.1 p.2) ∂volume := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem preSet_measurableSet] with p hp
  rw [pre_outer_density_eq_positive_part hp]

end OddTwin.Certs.Quadrature.UniversalPreBreach
