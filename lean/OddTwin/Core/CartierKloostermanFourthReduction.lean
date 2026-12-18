module

public import OddTwin.Core.CartierKloostermanQuarticCorrelation

import Mathlib.Tactic

/-!
# Exact dilation and additive-orthogonality reduction of the fourth moment

The sum over the Kloosterman parameter enforces that the four
reciprocals sum to zero. Normalize the first nonzero point to one.
The complete nonzero-scale sum gives q-1 on the tuples whose
ordinary sum is also zero, and -1 on the other allowed tuples.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients
open OddTwin.CartierTwoPoleRadius

namespace OddTwin.CartierKloostermanFourthReduction

noncomputable section

variable {F : Type*} [Field F]

abbrev Triple (F : Type*) [Zero F] := Nonzero F × Nonzero F × Nonzero F
abbrev Quad (F : Type*) [Zero F] := Nonzero F × Triple F

def tripleSum (a : Triple F) : F := a.1.1+a.2.1.1+a.2.2.1

def tripleRecipSum (a : Triple F) : F := a.1.1⁻¹+a.2.1.1⁻¹+a.2.2.1⁻¹

def quadSum (a : Quad F) : F := a.1.1+tripleSum a.2

def quadRecipSum (a : Quad F) : F := a.1.1⁻¹+tripleRecipSum a.2

def nzMul (a b : Nonzero F) : Nonzero F := ⟨a.1*b.1,mul_ne_zero a.2 b.2⟩

def nzDiv (a b : Nonzero F) : Nonzero F := ⟨a.1/b.1,div_ne_zero a.2 b.2⟩

theorem nzDiv_nzMul (a b : Nonzero F) : nzDiv (nzMul a b) a=b := by
  apply Subtype.ext
  change a.1*b.1/a.1=b.1
  rw [mul_comm, mul_div_cancel_right₀ _ a.2]

theorem nzMul_nzDiv (a b : Nonzero F) : nzMul a (nzDiv b a)=b := by
  apply Subtype.ext
  exact mul_div_cancel₀ b.1 a.2

def scaleQuadEquiv : Equiv.Perm (Quad F) where
  toFun u := (u.1,nzMul u.1 u.2.1,nzMul u.1 u.2.2.1,nzMul u.1 u.2.2.2)
  invFun u := (u.1,nzDiv u.2.1 u.1,nzDiv u.2.2.1 u.1,nzDiv u.2.2.2 u.1)
  left_inv _ := Prod.ext rfl (Prod.ext (nzDiv_nzMul _ _) (Prod.ext (nzDiv_nzMul _ _) (nzDiv_nzMul _ _)))
  right_inv _ := Prod.ext rfl (Prod.ext (nzMul_nzDiv _ _) (Prod.ext (nzMul_nzDiv _ _) (nzMul_nzDiv _ _)))

theorem quadSum_scale (a : Quad F) :
    quadSum (scaleQuadEquiv a)=a.1.1*(1+tripleSum a.2) := by
  change a.1.1+(a.1.1*a.2.1.1+a.1.1*a.2.2.1.1+a.1.1*a.2.2.2.1)=
    a.1.1*(1+(a.2.1.1+a.2.2.1.1+a.2.2.2.1))
  ring

theorem quadRecipSum_scale (a : Quad F) :
    quadRecipSum (scaleQuadEquiv a)=a.1.1⁻¹*(1+tripleRecipSum a.2) := by
  change a.1.1⁻¹+((a.1.1*a.2.1.1)⁻¹+(a.1.1*a.2.2.1.1)⁻¹+(a.1.1*a.2.2.2.1)⁻¹)=
    a.1.1⁻¹*(1+(a.2.1.1⁻¹+a.2.2.1.1⁻¹+a.2.2.2.1⁻¹))
  simp only [mul_inv_rev]
  ring

theorem quadRecipSum_scale_eq_zero_iff (a : Quad F) :
    quadRecipSum (scaleQuadEquiv a)=0 ↔ 1+tripleRecipSum a.2=0 := by
  rw [quadRecipSum_scale,mul_eq_zero,or_iff_right (inv_ne_zero a.1.2)]

variable [Fintype F]

abbrev normalizedKloosterman (φ : AddChar F ℂ) (s : F) : ℂ :=
  kloostermanSum φ 1 s

theorem normalizedKloosterman_pow_four (φ : AddChar F ℂ) (s : F) :
    normalizedKloosterman φ s ^ 4 = ∑ u : Quad F, φ (quadSum u-s*quadRecipSum u) := by
  let g (a : Nonzero F) := kloostermanArgument 1 s a.1
  change (∑ a : Nonzero F, φ (g a))^4=_
  rw [show (∑ a : Nonzero F, φ (g a))^4 =
    (∑ a : Nonzero F, φ (g a))*((∑ a : Nonzero F, φ (g a))*
      ((∑ a : Nonzero F, φ (g a))*(∑ a : Nonzero F, φ (g a)))) by ring]
  simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,← φ.map_add_eq_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [g,kloostermanArgument,one_mul,div_eq_mul_inv,quadSum,tripleSum,quadRecipSum,tripleRecipSum]
  ring

def fourthContribution (u : Triple F) : ℝ :=
  if 1+tripleRecipSum u=0 then
    if 1+tripleSum u=0 then (Fintype.card F : ℝ)-1 else -1
  else 0

theorem fourthMomentComplex_eq_normalized (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ s : F, normalizedKloosterman φ s ^ 4) =
      (Fintype.card F:ℂ)*∑ u : Triple F, (fourthContribution u : ℂ) := by
  calc
    _ = ∑ s : F, ∑ u : Quad F, φ (quadSum u-s*quadRecipSum u) :=
      Finset.sum_congr rfl fun s _ => normalizedKloosterman_pow_four φ s
    _ = ∑ u : Quad F, ∑ s : F, φ (quadSum u-s*quadRecipSum u) := Finset.sum_comm
    _ = (Fintype.card F:ℂ)*∑ u : Quad F, (if quadRecipSum u=0 then φ (quadSum u) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h (s : F) : quadSum u-s*quadRecipSum u=quadSum u+(-quadRecipSum u)*s := by ring
      simp_rw [h]
      rw [sum_affine_addChar φ hφ,neg_eq_zero]
      split <;> simp [mul_comm]
    _ = _ := by
      congr 1
      rw [← Equiv.sum_comp (scaleQuadEquiv (F := F))
        (fun u => if quadRecipSum u=0 then φ (quadSum u) else 0),Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [quadRecipSum_scale_eq_zero_iff,quadSum_scale]
      by_cases h : 1+tripleRecipSum u=0
      · simp only [h,ite_true,fourthContribution]
        simp_rw [mul_comm (_ : F) (1+tripleSum u)]
        rw [sum_nonzero_char_mul φ hφ]
        split <;> simp
      · simp [h,fourthContribution]

theorem normalizedKloosterman_pow_four_re (φ : AddChar F ℂ) (s : F) :
    (normalizedKloosterman φ s ^ 4).re=‖normalizedKloosterman φ s‖^4 := by
  let K := normalizedKloosterman φ s
  have hi : K.im=0 := kloostermanSum_im φ 1 s
  have hK : (K.re:ℂ)=K := complex_eq_realCast_of_im_zero hi
  change (K^4).re=‖K‖^4
  rw [norm_eq_abs_re_of_im_zero hi,← abs_pow,abs_of_nonneg (by positivity),← hK,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]

/-- Exact real fourth-moment reduction, including the negative
contributions of reciprocal-zero tuples that do not sum to zero. -/
theorem fourthMoment_eq_normalized (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ s : F, ‖normalizedKloosterman φ s‖^4) =
      (Fintype.card F:ℝ)*∑ u : Triple F, fourthContribution u := by
  have h := congrArg Complex.re (fourthMomentComplex_eq_normalized φ hφ)
  simpa only [Complex.re_sum,normalizedKloosterman_pow_four_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re] using h

end

end OddTwin.CartierKloostermanFourthReduction
