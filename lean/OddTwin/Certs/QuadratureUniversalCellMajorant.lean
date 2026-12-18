module

public import OddTwin.Certs.QuadraturePointwise
public import OddTwin.Certs.QuadratureAffineReal
public import OddTwin.Certs.QuadraturePriceScaling
import Mathlib.Tactic

/-! The rectangle price majorizes the real polynomial density on a selected
affine piece, pointwise times the whole rectangle area. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPolynomialGrid

open QuadratureGrid (polyDensity)

private theorem div_scale_cancel (a c : ℝ) :
    (a / (D : ℝ)) / (c / (D : ℝ)) = a / c := by
  have hD : (D : ℝ) ≠ 0 := by norm_num [D]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

private theorem positive_part_div_real (a c : ℝ) (hc : 0 < c) :
    polyDensity (a / c) = max 0 (a - 2*c) / c := by
  unfold polyDensity
  have he : a / c - 2 = (a - 2*c) / c := by field_simp
  rw [he]
  by_cases h : 0 ≤ a - 2*c
  · rw [max_eq_right (div_nonneg h hc.le), max_eq_right h]
  · have hn := le_of_not_ge h
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hn hc.le), max_eq_left hn, zero_div]

private theorem real_bracket (X Y d dd : ℤ) (hd : 0 < (d : ℝ)) (hdd : 0 < (dd : ℝ)) :
    1 + polyDensity (((Y : ℝ)/D) / ((d : ℝ)/D)) +
      polyDensity (((X : ℝ)/D) / ((dd : ℝ)/D)) =
      ((d*dd + max 0 (Y-2*d)*dd + max 0 (X-2*dd)*d : ℤ) : ℝ) / ((d : ℝ)*(dd : ℝ)) := by
  rw [div_scale_cancel, div_scale_cancel, positive_part_div_real _ _ hd, positive_part_div_real _ _ hdd]
  push_cast
  field_simp

theorem polynomial_cell_majorant (i j : ℕ) (x X y Y : ℤ) (u v : ℝ)
    (hj : j < 13) (hactive : branchCrosses j y Y = true)
    (hx0 : 0 < (x : ℝ)) (hy0 : 0 < (y : ℝ))
    (hd0 : 0 < ((D - 2*X : ℤ) : ℝ)) (hdd0 : 0 < ((D - 3*X+y : ℤ) : ℝ))
    (hx : (x : ℝ) / (D : ℝ) ≤ u) (hX : u ≤ (X : ℝ) / (D : ℝ))
    (hy : (y : ℝ) / (D : ℝ) ≤ v) (hY : v ≤ (Y : ℝ) / (D : ℝ)) :
    outerDensity (modelKernel i j) polyDensity u v *
        (((X : ℝ)-x)/D) * (((Y : ℝ)-y)/D) ≤
      ((cellFraction i x X y Y).1 : ℝ) / ((cellFraction i x X y Y).2 : ℝ) / 10^22 := by
  let d : ℤ := D-2*X
  let dd : ℤ := D-3*X+y
  let br : ℤ := d*dd + max 0 (Y-2*d)*dd + max 0 (X-2*dd)*d
  let H : ℤ := maxCorners i x X y Y
  have hD : 0 < (D : ℝ) := by norm_num [D]
  have hQ : 0 < (Q : ℝ) := by norm_num [Q]
  have hd : 0 < (d : ℝ) := hd0
  have hdd : 0 < (dd : ℝ) := hdd0
  have hW : 0 ≤ ((X : ℝ)-x)/D := by
    apply div_nonneg _ hD.le
    exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hD).mp (hx.trans hX))
  have hH : 0 ≤ ((Y : ℝ)-y)/D := by
    apply div_nonneg _ hD.le
    exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hD).mp (hy.trans hY))
  have hcut : (d : ℝ)/D = 1-2*((X : ℝ)/D) := by
    push_cast [d]
    field_simp
  have hcut' : (dd : ℝ)/D = 1-3*((X : ℝ)/D)+(y : ℝ)/D := by
    push_cast [dd]
    field_simp
  have hk : |modelKernel i j u v| ≤ (H : ℝ)/(3*(Q : ℝ)*(D : ℝ)^2) :=
    modelKernel_upper i j x X y Y u v hj hactive hx hX hy hY
  have hb : 1 + polyDensity (((Y : ℝ)/D) / ((d : ℝ)/D)) +
      polyDensity (((X : ℝ)/D) / ((dd : ℝ)/D)) ≤ (br : ℝ)/((d : ℝ)*(dd : ℝ)) :=
    (real_bracket X Y d dd hd hdd).le
  have hm : Monotone (polyDensity : ℝ → ℝ) := fun w z hw =>
    max_le_max le_rfl (sub_le_sub_right hw _)
  have hpoly : ∀ w : ℝ, 0 ≤ polyDensity w := fun _ => le_max_left _ _
  have hbnd :=
    outer_density_cell_upper (modelKernel i j) polyDensity
      ((x : ℝ)/D) ((X : ℝ)/D) ((y : ℝ)/D) ((Y : ℝ)/D) u v
      ((d : ℝ)/D) ((dd : ℝ)/D) ((H : ℝ)/(3*(Q : ℝ)*(D : ℝ)^2))
      ((br : ℝ)/((d : ℝ)*(dd : ℝ))) hm hpoly (div_pos hx0 hD)
      (div_pos hy0 hD) hx hy hX hY (div_pos hd hD) (div_pos hdd hD)
      hcut.le hcut'.le hk hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbnd hW) hH).trans ?_
  have hprice := exact_rectangular_price_scaling_real (D : ℝ) (Q : ℝ)
    ((X : ℝ)-x) ((Y : ℝ)-y) (H : ℝ) (br : ℝ) ((d : ℝ)*(dd : ℝ))
    (d : ℝ) (x : ℝ) (y : ℝ)
    hD.ne' hQ.ne' (mul_ne_zero hd.ne' hdd.ne') hd.ne' hx0.ne' hy0.ne'
  rw [hprice]
  change _ ≤ ((polynomialNum (10^22) (X-x) (Y-y) H br : ℤ) : ℝ) /
      ((polynomialDen Q x y d dd : ℤ) : ℝ) / 10^22
  unfold polynomialNum polynomialDen
  push_cast
  apply le_of_eq
  field_simp
  ring

end OddTwin.Certs.Quadrature.UniversalPolynomialGrid
