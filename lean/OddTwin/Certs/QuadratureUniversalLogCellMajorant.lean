module

public import OddTwin.Certs.QuadratureUniversalLogAffine
public import OddTwin.Certs.QuadratureUniversalPositive
public import OddTwin.Certs.QuadratureLogWedge
public import OddTwin.Certs.QuadraturePointwise
public import OddTwin.Certs.QuadraturePriceScaling
import Mathlib.Tactic

/-!
# Real majorants from the actual universal logarithmic cell prices

The signed integer query agrees exactly with the proven natural-number
log net whenever its gate is active. The real price is the exact source
fraction divided by 10^22. The final almost-everywhere witness uses the
actual finite index enumeration and the logarithmic half-open kernel.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalLogGrid

open UniversalPolynomialGrid (D Q xSlab branchCrosses ae_avoid_exactKnots)
open UniversalBridge Quadrature MeasureTheory
open QuadratureGrid (logDensity logDensity_mono)

attribute [local irreducible] actualSlabIndices actualRectangleIndices

/-- The model's signed-integer logarithm expression is exactly the
certified fast grid entry plus the rounded tangent correction. -/
theorem ratioUnits_eq_logRatioUpperUnits (n d : ℤ) (hd : 0 < d) (hn : d ≤ n) :
    ratioUnits n d = logRatioUpperUnits n.toNat d.toNat := by
  let i := logRatioGridIndex n.toNat d.toNat
  have hdn : 0 < d.toNat := by omega
  have hnd : d.toNat ≤ n.toNat := by omega
  have hi : 512 ≤ i := log_ratio_grid_index_lower _ _ hdn hnd
  have hdc : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hnc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (hd.le.trans hn)
  have hic : (i : ℤ) = 512 * n / d := by
    unfold i logRatioGridIndex
    push_cast
    rw [hdc, hnc]
  change logGridFastUpperUnits ((512 * n / d).toNat) +
      ceilDiv ((512 * n - (512 * n / d) * d) * L) ((512 * n / d) * d) =
    logGridUpperUnits i +
      ceilDiv ((512 * (n.toNat : ℤ) - (i : ℤ) * (d.toNat : ℤ)) * (10 ^ 12 : ℤ))
        ((i : ℤ) * (d.toNat : ℤ))
  rw [← hic, Int.toNat_natCast, log_grid_fast_upper_units_eq i hi, hdc, hnc]
  rfl

theorem log_le_model_ratioUnits (n d : ℤ) (hd : 0 < d) (hn : d ≤ n) :
    Real.log ((n : ℝ) / (d : ℝ)) ≤ (ratioUnits n d : ℝ) / (L : ℝ) := by
  have hdn : 0 < d.toNat := by omega
  have hnd : d.toNat ≤ n.toNat := by omega
  have hnR : (n.toNat : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hd.le.trans hn)
  have hdR : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
  have hl : (L : ℝ) = 10 ^ 12 := by norm_num [L]
  have hb := log_le_ratio_upper_units n.toNat d.toNat hdn hnd
  rw [hnR, hdR] at hb
  rw [ratioUnits_eq_logRatioUpperUnits n d hd hn, hl]
  exact hb

/-- One gated integer term of the actual logarithmic rectangle bracket. -/
def positiveLogUnits (upper lower : ℤ) : ℤ :=
  if 2 * lower < upper then ratioUnits (upper - lower) lower else 0

/-- On positive-denominator nonnegative inputs the signed grid model
agrees with the natural-number logarithmic wedge. -/
theorem positiveLogUnits_eq_wedge (upper lower : ℤ) (hL : 0 < lower) (hU : 0 ≤ upper) :
    positiveLogUnits upper lower = quadraturePositiveLogUnits upper.toNat lower.toNat := by
  have hg : 2 * lower < upper ↔ 2 * lower.toNat < upper.toNat := by omega
  unfold positiveLogUnits quadraturePositiveLogUnits
  by_cases h : 2 * lower < upper
  · rw [ite_eq_left h, ite_eq_left (hg.mp h),
      ratioUnits_eq_logRatioUpperUnits (upper - lower) lower hL (by omega),
      Int.toNat_sub'' hU hL.le]
  · rw [ite_eq_right h, ite_eq_right (fun hn => h (hg.mpr hn))]

/-- The actual gated integer query bounds the real log bump at the
upper ratio. No assumption is needed when the gate is inactive. -/
theorem logDensity_le_positiveLogUnits (upper lower : ℤ) (hL : 0 < lower) :
    logDensity ((upper : ℝ) / (lower : ℝ)) ≤ (positiveLogUnits upper lower : ℝ) / (L : ℝ) := by
  have hlo : 0 < (lower : ℝ) := by exact_mod_cast hL
  have hg : (2 : ℝ) < (upper : ℝ) / (lower : ℝ) ↔ 2 * lower < upper := by
    rw [lt_div_iff₀ hlo]
    exact_mod_cast (Iff.rfl : 2 * lower < upper ↔ 2 * lower < upper)
  by_cases h : 2 * lower < upper
  · rw [logDensity, ite_eq_left (hg.mpr h), positiveLogUnits, ite_eq_left h]
    have he : (upper : ℝ) / (lower : ℝ) - 1 =
        (↑(upper - lower : ℤ) : ℝ) / (lower : ℝ) := by
      rw [Int.cast_sub, sub_div, div_self hlo.ne']
    rw [he]
    exact log_le_model_ratioUnits (upper - lower) lower hL (by omega)
  · have hf : ¬ (2 : ℝ) < (upper : ℝ) / (lower : ℝ) := fun hn => h (hg.mp hn)
    simp only [logDensity, ite_eq_right hf, positiveLogUnits, ite_eq_right h, Int.cast_zero,
      zero_div, le_refl]

/-- The scale-L bracket read from the actual source price. -/
def cellBracket (X y Y : ℤ) : ℤ :=
  L + positiveLogUnits Y (D - 2 * X) + positiveLogUnits X (D - 3 * X + y)

theorem cellFraction_eq_bracket (i : ℕ) (x X y Y : ℤ) :
    cellFraction i x X y Y =
      (polynomialNum (10^22) (X - x) (Y - y) (maxCorners i x X y Y) (cellBracket X y Y),
        logarithmicDen Q x y (D - 2 * X) L) := rfl

private theorem div_model_scale_cancel (a c : ℝ) :
    (a / (D : ℝ)) / (c / (D : ℝ)) = a / c := by
  have hD : (D : ℝ) ≠ 0 := by norm_num [D]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

private theorem logDensity_nonnegative (v : ℝ) : 0 ≤ logDensity v := by
  by_cases h : 2 < v
  · rw [logDensity, ite_eq_left h]
    exact Real.log_nonneg (by linarith)
  · simp [logDensity, h]

theorem cellBracket_upper (X y Y : ℤ) (hd : 0 < D - 2 * X) (hdd : 0 < D - 3 * X + y) :
    1 + logDensity (((Y : ℝ) / (D : ℝ)) / ((↑(D - 2 * X : ℤ) : ℝ) / (D : ℝ))) +
      logDensity (((X : ℝ) / (D : ℝ)) / ((↑(D - 3 * X + y : ℤ) : ℝ) / (D : ℝ))) ≤
        (cellBracket X y Y : ℝ) / (L : ℝ) := by
  rw [div_model_scale_cancel, div_model_scale_cancel]
  have hL : 0 < (L : ℝ) := by norm_num [L]
  calc
    _ ≤ 1 + (positiveLogUnits Y (D - 2 * X) : ℝ) / (L : ℝ) +
        (positiveLogUnits X (D - 3 * X + y) : ℝ) / (L : ℝ) :=
      add_le_add (add_le_add le_rfl (logDensity_le_positiveLogUnits Y _ hd))
        (logDensity_le_positiveLogUnits X _ hdd)
    _ = _ := by simp only [cellBracket, Int.cast_add, add_div, div_self hL.ne']

/-- Exact geometric price equality, with no rounding beyond the two log
queries already present in the integer bracket. -/
theorem logarithmic_cell_price_scaling (i : ℕ) (x X y Y : ℤ)
    (hx : (x : ℝ) ≠ 0) (hy : (y : ℝ) ≠ 0) (hd : (↑(D - 2 * X : ℤ) : ℝ) ≠ 0) :
    (((142 / 15) *
        ((maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2)) *
        ((cellBracket X y Y : ℝ) / (L : ℝ))) /
        (((↑(D - 2 * X : ℤ) : ℝ) / (D : ℝ))^2 *
          ((x : ℝ) / (D : ℝ)) * ((y : ℝ) / (D : ℝ)))) *
        (((X : ℝ) - x) / (D : ℝ)) * (((Y : ℝ) - y) / (D : ℝ)) =
      ((cellFraction i x X y Y).1 : ℝ) / ((cellFraction i x X y Y).2 : ℝ) / 10^22 := by
  have hD : (D : ℝ) ≠ 0 := by norm_num [D]
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  have hL : (L : ℝ) ≠ 0 := by norm_num [L]
  rw [exact_rectangular_price_scaling_real (D : ℝ) (Q : ℝ) ((X : ℝ) - x) ((Y : ℝ) - y)
    (maxCorners i x X y Y : ℝ) (cellBracket X y Y : ℝ) (L : ℝ)
    (↑(D - 2 * X : ℤ) : ℝ) (x : ℝ) (y : ℝ) hD hQ hL hd hx hy]
  rw [cellFraction_eq_bracket]
  simp only [polynomialNum, logarithmicDen, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  field_simp

/-- A selected affine log piece's real density times the whole
rectangle area is bounded by the actual source cell price. -/
theorem logarithmic_cell_majorant (i j : ℕ) (x X y Y : ℤ) (u v : ℝ)
    (hj : j < 13) (hactive : branchCrosses j y Y = true)
    (hx0 : 0 < (x : ℝ)) (hy0 : 0 < (y : ℝ))
    (hd0 : 0 < D - 2 * X) (hdd0 : 0 < D - 3 * X + y)
    (hx : (x : ℝ) / (D : ℝ) ≤ u) (hX : u ≤ (X : ℝ) / (D : ℝ))
    (hy : (y : ℝ) / (D : ℝ) ≤ v) (hY : v ≤ (Y : ℝ) / (D : ℝ)) :
    outerDensity (modelKernel i j) logDensity u v *
        (((X : ℝ) - x) / (D : ℝ)) * (((Y : ℝ) - y) / (D : ℝ)) ≤
      ((cellFraction i x X y Y).1 : ℝ) / ((cellFraction i x X y Y).2 : ℝ) / 10^22 := by
  let d : ℤ := D - 2 * X
  let dd : ℤ := D - 3 * X + y
  have hD : 0 < (D : ℝ) := by norm_num [D]
  have hd : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hdd : 0 < (dd : ℝ) := by exact_mod_cast hdd0
  have hW : 0 ≤ ((X : ℝ) - x) / (D : ℝ) :=
    div_nonneg (sub_nonneg.mpr ((div_le_div_iff_of_pos_right hD).mp (hx.trans hX))) hD.le
  have hH : 0 ≤ ((Y : ℝ) - y) / (D : ℝ) :=
    div_nonneg (sub_nonneg.mpr ((div_le_div_iff_of_pos_right hD).mp (hy.trans hY))) hD.le
  have hcut : (d : ℝ) / (D : ℝ) = 1 - 2 * ((X : ℝ) / (D : ℝ)) := by
    push_cast [d]
    field_simp
  have hcut' : (dd : ℝ) / (D : ℝ) = 1 - 3 * ((X : ℝ) / (D : ℝ)) + (y : ℝ) / (D : ℝ) := by
    push_cast [dd]
    field_simp
  have hk := modelKernel_upper i j x X y Y u v hj hactive hx hX hy hY
  have hb := cellBracket_upper X y Y hd0 hdd0
  have hbound := outer_density_cell_upper (modelKernel i j) logDensity
    ((x : ℝ) / D) ((X : ℝ) / D) ((y : ℝ) / D) ((Y : ℝ) / D) u v
    ((d : ℝ) / D) ((dd : ℝ) / D)
    ((maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2))
    ((cellBracket X y Y : ℝ) / (L : ℝ))
    logDensity_mono logDensity_nonnegative (div_pos hx0 hD) (div_pos hy0 hD) hx hy hX hY
    (div_pos hd hD) (div_pos hdd hD) hcut.le hcut'.le hk hb
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hW) hH).trans
    (logarithmic_cell_price_scaling i x X y Y hx0.ne' hy0.ne' hd.ne').le

/-- The actual indexed cell's integer pair before price division. -/
def rectangleFraction (r : ActualRectangleIndex) : ℤ × ℤ :=
  cellFraction r.1.1 (xSlab r.1.1 r.1.2).1 (xSlab r.1.1 r.1.2).2 r.2.1 r.2.2

/-- The real value of the exact indexed cell fraction, in unscaled units. -/
noncomputable def rectanglePrice (r : ActualRectangleIndex) : ℝ :=
  ((rectangleFraction r).1 : ℝ) / ((rectangleFraction r).2 : ℝ) / 10^22

/-- Finite index membership supplies all positivity assumptions in the
logarithmic estimate. Only a matching branch is needed on an overlap. -/
theorem actual_logarithmic_cell_majorant {r : ActualRectangleIndex} {j : ℕ} {p : ℝ × ℝ}
    (hr : r ∈ actualRectangleIndices) (hm : ActualRectangleMatches r j p) :
    outerDensity (modelKernel r.1.1 j) logDensity p.1 p.2 *
      ((actualXHi r - actualXLo r) * (actualYHi r - actualYLo r)) ≤ rectanglePrice r := by
  obtain ⟨hx0, hy0, hd0, hdd0, _, _⟩ := actualRectangle_integer_positivity hr
  obtain ⟨hx, hX, hy, hY⟩ := hm.scaled_bounds
  have hj : j < 13 := by
    rcases hm.2.1 with ⟨hj, _, _⟩ | ⟨rfl, _⟩ <;> omega
  have hb := logarithmic_cell_majorant r.1.1 j (xSlab r.1.1 r.1.2).1
    (xSlab r.1.1 r.1.2).2 r.2.1 r.2.2 p.1 p.2 hj hm.2.2.1
    (by exact_mod_cast hx0) (by exact_mod_cast hy0) hd0 hdd0 hx hX hy hY
  obtain ⟨hw, hh⟩ := actualRectangle_widths_scaled r
  rw [hw, hh]
  push_cast
  exact (mul_assoc _ _ _).symm.le.trans hb

/-- Off the exact knot lines, the branch-local estimate is an estimate
for the actual global logarithmic density with its half-open profile. -/
theorem actual_global_logarithmic_cell_majorant {r : ActualRectangleIndex} {j : ℕ}
    {p : ℝ × ℝ} (hr : r ∈ actualRectangleIndices) (hm : ActualRectangleMatches r j p)
    (hu : ∀ k, p.1 ≠ (exactKnot k : ℝ)) (hv : ∀ k, p.2 ≠ (exactKnot k : ℝ)) :
    outerDensity globalKernel logDensity p.1 p.2 *
      ((actualXHi r - actualXLo r) * (actualYHi r - actualYLo r)) ≤ rectanglePrice r := by
  have he := globalKernel_eq_modelKernel hm.1 hm.2.1 hu hv
  simpa only [outerDensity, he] using actual_logarithmic_cell_majorant hr hm

/-- Every almost-everywhere retained point has an actual cell whose
exact source price bounds the pointwise global density times cell area. -/
theorem actual_global_logarithmic_cell_cover_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retainedSet →
      ∃ r ∈ actualRectangleIndices, p ∈ actualRectangle r ∧
        outerDensity globalKernel logDensity p.1 p.2 *
          ((actualXHi r - actualXLo r) * (actualYHi r - actualYLo r)) ≤ rectanglePrice r := by
  filter_upwards [actualRectangle_cover_ae, ae_avoid_exactKnots] with p hp hk
  intro h
  obtain ⟨r, hr, j, hm⟩ := hp h
  exact ⟨r, hr, hm.mem, actual_global_logarithmic_cell_majorant hr hm hk.1 hk.2⟩

end OddTwin.Certs.Quadrature.UniversalLogGrid
