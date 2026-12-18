module

public import OddTwin.Certs.QuadratureAssembly
public import OddTwin.Certs.QuadraturePWLBounds
import Mathlib.Tactic

/-! Real corner evaluation of the actual scaled affine mark kernel. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPolynomialGrid

noncomputable def markSlope (i : ℕ) : ℝ :=
  if i < 12 then
    (((phis[i+1]?.getD 0) - (phis[i]?.getD 0) : ℤ) : ℝ) * 8640 / (Q : ℝ)
  else 0

noncomputable def markIntercept (i : ℕ) : ℝ :=
  if i < 12 then
    (((phis[i]?.getD 0) : ℤ) : ℝ) * 30 / (Q : ℝ) -
      markSlope i * (96 + (i : ℝ)) / 288
  else 0

noncomputable def modelMark (i : ℕ) (u : ℝ) : ℝ :=
  markSlope i * u + markIntercept i

noncomputable def modelKernel (i j : ℕ) (u v : ℝ) : ℝ :=
  u*v - (aQ : ℝ)/(Q : ℝ)*(u+v) + (bQ : ℝ)/(Q : ℝ) -
    (v-1/3)*modelMark i u - (u-1/3)*modelMark j v

theorem modelMark_integer (i : ℕ) (u : ℤ) :
    modelMark i ((u : ℝ) / (D : ℝ)) = (phi i u : ℝ) / ((Q : ℝ) * (D : ℝ)) := by
  by_cases h : i < 12
  · simp only [modelMark, markIntercept, markSlope, phi, ite_eq_left h, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_natCast]
    norm_num [Q,D]
    ring
  · simp [modelMark, markSlope, markIntercept, phi, h]

theorem modelKernel_bilinear (i j : ℕ) (u v : ℝ) :
    modelKernel i j u v =
      QuadratureGrid.realBilinear (1-markSlope i-markSlope j)
        (markSlope i/3-markIntercept j-(aQ : ℝ)/(Q : ℝ))
        (markSlope j/3-markIntercept i-(aQ : ℝ)/(Q : ℝ))
        ((bQ : ℝ)/(Q : ℝ)+(markIntercept i+markIntercept j)/3) u v := by
  unfold modelKernel QuadratureGrid.realBilinear modelMark
  ring

theorem modelKernel_integer (i j : ℕ) (u v : ℤ) :
    modelKernel i j ((u : ℝ) / (D : ℝ)) ((v : ℝ) / (D : ℝ)) =
      (cornerNumerator Q D aQ bQ u v (phi i u) (phi j v) : ℝ) /
        (3 * (Q : ℝ) * (D : ℝ)^2) := by
  unfold modelKernel
  rw [modelMark_integer, modelMark_integer]
  simp only [cornerNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  norm_num [Q,D,aQ,bQ]
  ring

theorem modelKernel_upper (i j : ℕ) (x X y Y : ℤ) (u v : ℝ)
    (hj : j < 13) (hactive : branchCrosses j y Y = true)
    (hx : (x : ℝ) / (D : ℝ) ≤ u) (hX : u ≤ (X : ℝ) / (D : ℝ))
    (hy : (y : ℝ) / (D : ℝ) ≤ v) (hY : v ≤ (Y : ℝ) / (D : ℝ)) :
    |modelKernel i j u v| ≤ (maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2) := by
  have base :
      |modelKernel i j u v| ≤
        max (max |modelKernel i j ((x : ℝ)/D) ((y : ℝ)/D)|
          |modelKernel i j ((x : ℝ)/D) ((Y : ℝ)/D)|)
        (max |modelKernel i j ((X : ℝ)/D) ((y : ℝ)/D)|
          |modelKernel i j ((X : ℝ)/D) ((Y : ℝ)/D)|) := by
    simp only [modelKernel_bilinear]
    exact QuadratureGrid.real_bilinear_abs_upper _ _ _ _ _ _ _ _ _ _ hx hX hy hY
  have hden : 0 < (3 * (Q : ℝ) * (D : ℝ)^2) := by norm_num [Q,D]
  have corner (s t : ℤ) (hs : s = x ∨ s = X) (ht : t = y ∨ t = Y) :
      |modelKernel i j ((s : ℝ) / (D : ℝ)) ((t : ℝ) / (D : ℝ))| ≤
        (maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2) := by
    rw [modelKernel_integer, abs_div, abs_of_pos hden]
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact_mod_cast active_corner_bound i j x X y Y s t hj hactive hs ht
  exact base.trans (max_le (max_le (corner x y (.inl rfl) (.inl rfl))
    (corner x Y (.inl rfl) (.inr rfl))) (max_le (corner X y (.inr rfl) (.inl rfl))
    (corner X Y (.inr rfl) (.inr rfl))))

end OddTwin.Certs.Quadrature.UniversalPolynomialGrid
