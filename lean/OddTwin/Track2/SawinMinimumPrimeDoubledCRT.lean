module

public import OddTwin.Track2.SawinComplementaryAnchorCRT
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open OddTwin.SawinLongMark OddTwin.SawinComplementaryAnchorCRT
open scoped BigOperators Classical

namespace OddTwin.SawinMinimumPrimeDoubledCRT

variable {F : Type*} [Field F]

/-- Exact common-A congruence for the two different opposite marks.
No condition on F as a residue is needed to construct the chart. -/
theorem doubled_A_congruence {J₁ J₂ P₁ P₂ shift : F[X]}
    (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime P₁ J₁) (h₂ : IsCoprime P₂ J₂) :
    ∃ b : F[X], ∀ A : F[X],
      (J₁ ∣ P₁*A-shift ∧ J₂ ∣ P₂*A-shift) ↔ J₁*J₂ ∣ A-b := by
  obtain ⟨b₁, hb₁⟩ := affine_divisibility_residue (hU := h₁) (h := -shift)
  obtain ⟨b₂, hb₂⟩ := affine_divisibility_residue (hU := h₂) (h := -shift)
  obtain ⟨b, hb⟩ := merge_congruence (b := b₁) (r := b₂) hJ
  refine ⟨b,fun A => ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (and_congr (hb₁ A) (hb₂ A)).trans (hb A)

/-- The two-copy free A-fibre has length a−deg J₁−deg J₂, not the same-J
length, before any rough mask or signed estimate is imposed. -/
theorem card_doubled_A_fibre [Fintype F] (a : ℕ) {J₁ J₂ P₁ P₂ shift : F[X]}
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime P₁ J₁) (h₂ : IsCoprime P₂ J₂)
    (hwidth : J₁.natDegree+J₂.natDegree ≤ a) :
    Fintype.card {A : OddTwin.M F a // J₁ ∣ P₁*A.1-shift ∧ J₂ ∣ P₂*A.1-shift} =
      Fintype.card F ^ (a-(J₁.natDegree+J₂.natDegree)) := by
  obtain ⟨b,hb⟩ := doubled_A_congruence (shift := shift) hJ h₁ h₂
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun A : OddTwin.M F a => hb A.1)]
  have hd := hJ₁.natDegree_mul hJ₂
  rw [← hd] at hwidth ⊢
  exact monic_class_card F (hJ₁.mul hJ₂) b hwidth

/-- Exact normalized physical two-copy chart at its actual common A. -/
theorem doubled_A_forms (P₁ P₂ J₁ J₂ A₀ C₁ C₂ shift x : F[X])
    (h₁ : P₁*A₀+J₁*C₁=shift) (h₂ : P₂*A₀+J₂*C₂=shift) :
    P₁*(A₀+J₁*J₂*x)+J₁*(C₁-P₁*J₂*x)=shift ∧
    P₂*(A₀+J₁*J₂*x)+J₂*(C₂-P₂*J₁*x)=shift := by
  constructor
  · linear_combination h₁
  · linear_combination h₂

/-- Eliminating the common A gives the actual coupled signed equation. -/
theorem doubled_complements_eliminant (P₁ P₂ J₁ J₂ A C₁ C₂ shift : F[X])
    (h₁ : P₁*A+J₁*C₁=shift) (h₂ : P₂*A+J₂*C₂=shift) :
    (P₂*J₁)*C₁-(P₁*J₂)*C₂=(P₂-P₁)*shift := by
  linear_combination P₂*h₁-P₁*h₂

/-- Every common divisor of J₁,J₂ divides P₁−P₂, using the original
physical coprimality of A with each marked factor. -/
theorem common_opposite_factor_dvd_difference {L P₁ P₂ J₁ J₂ A C₁ C₂ shift : F[X]}
    (hL₁ : L ∣ J₁) (hL₂ : L ∣ J₂) (hLA : IsCoprime L A)
    (h₁ : P₁*A+J₁*C₁=shift) (h₂ : P₂*A+J₂*C₂=shift) :
    L ∣ P₁-P₂ := by
  have hlc := dvd_sub (dvd_mul_of_dvd_left hL₂ C₂) (dvd_mul_of_dvd_left hL₁ C₁)
  have he : (P₁-P₂)*A = J₂*C₂-J₁*C₁ := by
    linear_combination h₁-h₂
  exact hLA.dvd_of_dvd_mul_right (he.symm ▸ hlc)

#print axioms card_doubled_A_fibre
#print axioms doubled_A_forms
#print axioms doubled_complements_eliminant
#print axioms common_opposite_factor_dvd_difference

end OddTwin.SawinMinimumPrimeDoubledCRT
