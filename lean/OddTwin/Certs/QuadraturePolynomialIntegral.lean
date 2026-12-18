module

public import OddTwin.Certs.QuadratureUniversalPositive
public import OddTwin.Certs.QuadratureUniversalCellMajorant
public import OddTwin.Certs.QuadratureGlobalMark
import Mathlib.Tactic

/-! Assembly of exact real-cell majorants for the actual universal
polynomial mesh. Finite transcript fidelity is a copy of its numerical
sum, not a substitute for the measure-theoretic bound here. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open UniversalPolynomialGrid QuadratureGrid MeasureTheory
open scoped BigOperators ENNReal

attribute [local irreducible] actualRectangleIndices

def ActualRectangleMargins (r : ActualRectangleIndex) : Prop :=
  let x := (xSlab r.1.1 r.1.2).1
  let X := (xSlab r.1.1 r.1.2).2
  0 < (x : ℝ) ∧ 0 < (r.2.1 : ℝ) ∧
    0 < ((D - 2*X : ℤ) : ℝ) ∧ 0 < ((D - 3*X + r.2.1 : ℤ) : ℝ) ∧
    actualXLo r < actualXHi r ∧ actualYLo r < actualYHi r

noncomputable def actualPolynomialPrice (r : ActualRectangleIndex) : ℝ :=
  let t := xSlab r.1.1 r.1.2
  let q := cellFraction r.1.1 t.1 t.2 r.2.1 r.2.2
  ((q.1 : ℝ) / (q.2 : ℝ)) / 10^22

noncomputable def actualArea (r : ActualRectangleIndex) : ℝ :=
  (actualXHi r - actualXLo r) * (actualYHi r - actualYLo r)

theorem coordinate_eq_real_model (z : ℤ) :
    (coordinate z : ℝ) = (z : ℝ) / (D : ℝ) := by
  norm_num [coordinate, scale, D]

theorem actual_area_pos_of_margins {r : ActualRectangleIndex} (hr : ActualRectangleMargins r) :
    0 < actualArea r := by
  exact mul_pos (sub_pos.mpr hr.2.2.2.2.1) (sub_pos.mpr hr.2.2.2.2.2)

theorem actualPolynomial_pointwise_of_margins {p : ℝ × ℝ} {r : ActualRectangleIndex} {j : ℕ}
    (hm : ActualRectangleMargins r) (hp : ActualRectangleMatches r j p)
    (hknots : (∀ i, p.1 ≠ (exactKnot i : ℝ)) ∧ (∀ i, p.2 ≠ (exactKnot i : ℝ))) :
    outerDensity globalKernel polyDensity p.1 p.2 ≤ actualPolynomialPrice r / actualArea r := by
  obtain ⟨hi, hj, hbranch, ⟨hx, hX⟩, hy, hY⟩ := hp
  have hj13 : j < 13 := by
    rcases hj with ⟨hj,_,_⟩ | ⟨hj,_⟩ <;> omega
  let x := (xSlab r.1.1 r.1.2).1
  let X := (xSlab r.1.1 r.1.2).2
  let y := r.2.1
  let Y := r.2.2
  have hx' : (x : ℝ)/D ≤ p.1 := by
    simpa [actualXLo, x, coordinate_eq_real_model] using hx.le
  have hX' : p.1 ≤ (X : ℝ)/D := by
    simpa [actualXHi, X, coordinate_eq_real_model] using hX.le
  have hy' : (y : ℝ)/D ≤ p.2 := by
    simpa [actualYLo, y, coordinate_eq_real_model] using hy.le
  have hY' : p.2 ≤ (Y : ℝ)/D := by
    simpa [actualYHi, Y, coordinate_eq_real_model] using hY.le
  have he := globalKernel_eq_modelKernel hi hj hknots.1 hknots.2
  have hb := polynomial_cell_majorant r.1.1 j x X y Y p.1 p.2 hj13 hbranch
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hx' hX' hy' hY'
  apply (le_div_iff₀ (actual_area_pos_of_margins hm)).2
  unfold outerDensity at hb ⊢
  rw [he]
  simpa [actualPolynomialPrice, actualArea, actualXLo, actualXHi, actualYLo, actualYHi,
    coordinate_eq_real_model, sub_div, mul_assoc, x, X, y, Y] using hb

theorem lintegral_polynomial_le_actual_prices_of_margins
    (hmargins : ∀ r ∈ actualRectangleIndices, ActualRectangleMargins r) :
    (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity globalKernel polyDensity p.1 p.2)
      ∂volume) ≤ ∑ r ∈ actualRectangleIndices, ENNReal.ofReal (actualPolynomialPrice r) := by
  let upper (r : ActualRectangleIndex) := ENNReal.ofReal (actualPolynomialPrice r / actualArea r)
  have hBound := lintegral_le_finite_rectangular_witness_sum actualRectangleIndices retainedSet
    measurableSet_retainedSet actualXLo actualXHi actualYLo actualYHi upper
    (fun p => ENNReal.ofReal (outerDensity globalKernel polyDensity p.1 p.2))
  refine le_trans (hBound ?_) (le_of_eq ?_)
  · filter_upwards [actualRectangle_cover_ae, ae_avoid_exactKnots] with p hc hk
    intro hp
    obtain ⟨r, hr, j, hj⟩ := hc hp
    exact ⟨r, hr, ActualRectangleMatches.mem hj,
      ENNReal.ofReal_le_ofReal (actualPolynomial_pointwise_of_margins (hmargins r hr) hj hk)⟩
  · apply Finset.sum_congr rfl
    intro r hr
    have h := hmargins r hr
    have hx : 0 ≤ actualXHi r - actualXLo r := (sub_pos.mpr h.2.2.2.2.1).le
    have hy : 0 ≤ actualYHi r - actualYLo r := (sub_pos.mpr h.2.2.2.2.2).le
    dsimp [upper]
    rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (mul_nonneg hx hy)]
    change ENNReal.ofReal (actualArea r * (actualPolynomialPrice r / actualArea r)) = _
    congr 1
    field_simp [(actual_area_pos_of_margins h).ne']

theorem actual_rectangle_margins {r : ActualRectangleIndex}
    (hr : r ∈ actualRectangleIndices) : ActualRectangleMargins r := by
  obtain ⟨hx, hy, hd, hdd, _, _⟩ := actualRectangle_integer_positivity hr
  obtain ⟨hX, hY⟩ := actualRectangle_widths_pos hr
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy,
    by exact_mod_cast hd, by exact_mod_cast hdd, sub_pos.mp hX, sub_pos.mp hY⟩

/-- The actual retained polynomial integral is bounded by the exact finite
sum of polynomial grid prices, with no separate geometry assumptions. -/
theorem lintegral_polynomial_le_actual_prices :
    (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity globalKernel polyDensity p.1 p.2)
      ∂volume) ≤ ∑ r ∈ actualRectangleIndices, ENNReal.ofReal (actualPolynomialPrice r) :=
  lintegral_polynomial_le_actual_prices_of_margins fun _ hr => actual_rectangle_margins hr

end OddTwin.Certs.Quadrature.UniversalBridge
