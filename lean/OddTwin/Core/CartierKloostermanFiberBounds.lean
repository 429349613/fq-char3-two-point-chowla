module

public import OddTwin.Core.CartierTwoPoleRadius
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic

/-!
# Elementary bounds on the actual two-pole Kloosterman trace

Each value of the two-pole argument has at most two preimages. Subtract
the complete additive character sum from the fiber sum and the centered
fiber weights have magnitude at most one. The real character second
moment, or its exact three-valued complex phase in characteristic
three, controls this real weighted sum without a Weil input.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical ComplexConjugate
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients
open OddTwin.CartierTwoPoleRadius

namespace OddTwin.CartierKloostermanFiberBounds

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The literal multiplicity of a value in the finite Kloosterman sum. -/
def kloostermanMultiplicity (α β y : F) : ℕ :=
  ((Finset.univ : Finset (Nonzero F)).filter (fun x => kloostermanArgument α β x.1=y)).card

theorem kloostermanMultiplicity_le_two {α : F} (hα : α≠0) (β y : F) :
    kloostermanMultiplicity α β y≤2 := by
  let P : F[X] := C α*X^2+C (-y)*X+C (-β)
  have hdeg : P.natDegree=2 := natDegree_quadratic hα
  have hP : P≠0 := by
    intro hz
    rw [hz,natDegree_zero] at hdeg
    omega
  let S := (Finset.univ : Finset (Nonzero F)).filter (fun x => kloostermanArgument α β x.1=y)
  let T : Finset F := S.image Subtype.val
  have hT : T.card=kloostermanMultiplicity α β y := Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hT,← hdeg]
  apply card_le_degree_of_subset_roots
  intro x hx
  change x∈T at hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have hv : α*u.1-β/u.1=y := (Finset.mem_filter.mp hu).2
  refine (Polynomial.mem_roots hP).mpr ?_
  change P.eval u.1=0
  have hm := congrArg (fun z : F => z*u.1) hv
  rw [sub_mul,div_mul_cancel₀ _ u.2] at hm
  simp [P]
  linear_combination hm

def centeredKloostermanMultiplicity (α β y : F) : ℝ :=
  (kloostermanMultiplicity α β y : ℝ)-1

theorem abs_centeredKloostermanMultiplicity_le_one {α : F} (hα : α≠0) (β y : F) :
    |centeredKloostermanMultiplicity α β y|≤1 := by
  have h : (kloostermanMultiplicity α β y : ℝ)≤2 := by
    exact_mod_cast kloostermanMultiplicity_le_two hα β y
  rw [centeredKloostermanMultiplicity,abs_le]
  exact ⟨by linarith only [Nat.cast_nonneg (α := ℝ) (kloostermanMultiplicity α β y)],
    by linarith only [h]⟩

/-- Real part of the complete additive character sum, with the
multiplication parameter known to be nonzero. -/
theorem sum_re_addChar_mul_eq_zero (φ : AddChar F ℂ) (hφ : φ≠1) {a : F} (ha : a≠0) :
    (∑ y : F, (φ (a*y)).re)=0 := by
  have h := congrArg Complex.re (sum_addChar_mul φ hφ a)
  rw [ite_eq_right ha,Complex.zero_re,Complex.re_sum] at h
  exact h

theorem sum_re_addChar_eq_zero (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ y : F, (φ y).re)=0 := by
  simpa only [one_mul] using sum_re_addChar_mul_eq_zero φ hφ (one_ne_zero : (1:F)≠0)

/-- The centered fiber expansion keeps the actual Kloosterman
argument and subtracts the complete zero character sum. -/
theorem kloostermanSum_re_eq_centered_fiber_sum (φ : AddChar F ℂ) (hφ : φ≠1)
    (α β : F) :
    (kloostermanSum φ α β).re =
      ∑ y : F, centeredKloostermanMultiplicity α β y*(φ y).re := by
  let g (x : Nonzero F) := kloostermanArgument α β x.1
  have h := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Nonzero F))) (t := (Finset.univ : Finset F)) (g := g)
    (fun _ _ => Finset.mem_univ _) (fun y => (φ y).re)
  change (∑ y : F, ∑ _x ∈ Finset.univ.filter (fun x : Nonzero F => g x=y), (φ y).re) =
    ∑ x : Nonzero F, (φ (g x)).re at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  rw [kloostermanSum,Complex.re_sum]
  change (∑ x : Nonzero F, (φ (g x)).re) = _
  rw [← h]
  simp only [centeredKloostermanMultiplicity,kloostermanMultiplicity,g,sub_mul,one_mul,
    Finset.sum_sub_distrib,sum_re_addChar_eq_zero φ hφ,sub_zero]

/-- The quadratic moment of the real part is q/2 when doubling
is a bijection of the additive base field. -/
theorem sum_re_addChar_sq (φ : AddChar F ℂ) (hφ : φ≠1) (h₂ : (2:F)≠0) :
    (∑ y : F, (φ y).re^2)=(Fintype.card F : ℝ)/2 := by
  have hlocal (y : F) : 2*(φ y).re^2=1+(φ ((2:F)*y)).re := by
    have hN := Complex.sq_norm (φ y)
    rw [φ.norm_apply,one_pow,Complex.normSq_apply] at hN
    have hm := φ.map_nsmul_eq_pow 2 y
    rw [nsmul_eq_mul,Nat.cast_ofNat] at hm
    rw [hm]
    simp only [pow_two,Complex.mul_re]
    nlinarith only [hN]
  have hsum : 2*(∑ y : F, (φ y).re^2)=(Fintype.card F : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [hlocal,Finset.sum_add_distrib,sum_re_addChar_mul_eq_zero φ hφ h₂,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  linarith only [hsum]

/-- Cauchy--Schwarz on the exact centered fibers gives q²/2 as a
second-moment bound for the square of this individual real trace. -/
theorem norm_kloostermanSum_sq_le_half_card_sq (φ : AddChar F ℂ) (hφ : φ≠1)
    (h₂ : (2:F)≠0) {α : F} (hα : α≠0) (β : F) :
    ‖kloostermanSum φ α β‖^2≤(Fintype.card F : ℝ)^2/2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset F)
    (centeredKloostermanMultiplicity α β) (fun y => (φ y).re)
  rw [← kloostermanSum_re_eq_centered_fiber_sum φ hφ α β,sum_re_addChar_sq φ hφ h₂] at h
  have hc : (∑ y : F, centeredKloostermanMultiplicity α β y ^ 2)≤Fintype.card F := by
    calc
      _ ≤ ∑ _y : F, (1:ℝ) := Finset.sum_le_sum (fun y _ =>
        (sq_le_one_iff_abs_le_one _).mpr (abs_centeredKloostermanMultiplicity_le_one hα β y))
      _ = _ := by simp
  rw [norm_eq_abs_re_of_im_zero (kloostermanSum_im φ α β),sq_abs]
  refine h.trans ?_
  convert mul_le_mul_of_nonneg_right hc (show (0:ℝ)≤(Fintype.card F : ℝ)/2 by positivity) using 1
  ring

/-- For any additive character in characteristic three the real
part is either 1 or -1/2. The corresponding absolute value is
affine in that real part. -/
theorem abs_re_addChar_eq_affine_of_three_eq_zero (h₃ : (3:F)=0)
    (φ : AddChar F ℂ) (y : F) :
    |(φ y).re|=(2:ℝ)/3+(φ y).re/3 := by
  let z := φ y
  by_cases hz : z=1
  · change |z.re|=(2:ℝ)/3+z.re/3
    rw [hz,Complex.one_re]
    norm_num
  · have hCube : z^3=1 := by
      change (φ y)^3=1
      rw [← φ.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_ofNat,h₃,zero_mul,φ.map_zero_eq_one]
    have hFactor : (z-1)*(z^2+z+1)=0 := by linear_combination hCube
    have hQ := (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hz)
    have hNZ : z≠0 := (φ.val_isUnit y).ne_zero
    have hInv : z+z⁻¹+1=0 := by
      field_simp [hNZ]
      linear_combination hQ
    have hConj : conj z=z⁻¹ := (star_addChar_value φ y).trans (φ.map_neg_eq_inv y)
    rw [← hConj] at hInv
    have hRe := congrArg Complex.re hInv
    simp only [Complex.add_re,Complex.conj_re,Complex.one_re,Complex.zero_re] at hRe
    have hRe' : z.re=-(1:ℝ)/2 := by linarith only [hRe]
    change |z.re|=(2:ℝ)/3+z.re/3
    rw [hRe']
    norm_num

/-- Summing the characteristic-three affine identity gives the
exact first absolute real moment 2q/3. -/
theorem sum_abs_re_addChar_of_three_eq_zero (h₃ : (3:F)=0)
    (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ y : F, |(φ y).re|)=2*(Fintype.card F : ℝ)/3 := by
  calc
    _ = ∑ y : F, ((2:ℝ)/3+(φ y).re*(3:ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [abs_re_addChar_eq_affine_of_three_eq_zero h₃ φ y,div_eq_mul_inv (φ y).re]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_re_addChar_eq_zero φ hφ,zero_mul,add_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

theorem norm_kloostermanSum_le_two_thirds_card (h₃ : (3:F)=0)
    (φ : AddChar F ℂ) (hφ : φ≠1) {α : F} (hα : α≠0) (β : F) :
    ‖kloostermanSum φ α β‖≤2*(Fintype.card F : ℝ)/3 := by
  rw [norm_eq_abs_re_of_im_zero (kloostermanSum_im φ α β),
    kloostermanSum_re_eq_centered_fiber_sum φ hφ α β]
  calc
    _ ≤ ∑ y : F, |centeredKloostermanMultiplicity α β y*(φ y).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : F, |(φ y).re| := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_centeredKloostermanMultiplicity_le_one hα β y)
    _ = _ := sum_abs_re_addChar_of_three_eq_zero h₃ φ hφ

end

end OddTwin.CartierKloostermanFiberBounds
