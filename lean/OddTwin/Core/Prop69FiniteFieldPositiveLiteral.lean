module

public import OddTwin.Core.Prop69FiniteFieldPositiveCount

/-! The positive-bidegree point count with all four original
polynomials as variables, rather than chart coordinates. -/

@[expose] public section

open Polynomial
open OddTwin.Prop69Specialization OddTwin.Prop69FiniteFieldPositiveCount

namespace OddTwin.Prop69FiniteFieldPositiveLiteral

variable {K : Type*} [Field K]

/-- The literal \((E_1,E_2,D_1,D_2)\) locus for \(n=3,e_1=e_2=1,\lambda=-1\). -/
def PositivePolynomialLocus (K : Type*) [Field K] :=
  {w : (K[X] × K[X]) × K[X] × K[X] //
    IsMonicOfDegree w.1.1 1 ∧ IsMonicOfDegree w.1.2 1 ∧
    IsMonicOfDegree w.2.1 2 ∧ IsMonicOfDegree w.2.2 2 ∧
    Squarefree w.2.1 ∧ Squarefree w.2.2 ∧
    w.2.2 * w.1.2 + w.2.1 * w.1.1 = counterexampleShift K}

theorem monicLinear_eq_root_factor {E : K[X]} (h : IsMonicOfDegree E 1) :
    X - C (-(E.coeff 0)) = E := by
  rw [C_neg, sub_neg_eq_add, ← h.monic.eq_X_add_C h.natDegree_eq]

/-- Passing between a monic linear factor and its rational root is
a genuine equivalence of the complete factorization loci. -/
noncomputable def positiveLiteralEquiv : PositiveFactorizations K ≃ PositivePolynomialLocus K where
  toFun w := ⟨((X - C w.val.1.1, X - C w.val.1.2), w.val.2), by
    obtain ⟨h₁, h₂, hs₁, hs₂, he⟩ := w.property
    refine ⟨⟨natDegree_X_sub_C _, monic_X_sub_C _⟩, ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩,
      h₁, h₂, hs₁, hs₂, ?_⟩
    change w.val.2.2 * (X - C w.val.1.2) + w.val.2.1 * (X - C w.val.1.1) = _
    rwa [mul_comm w.val.2.2, mul_comm w.val.2.1, add_comm]⟩
  invFun w := ⟨((-(w.val.1.1.coeff 0), -(w.val.1.2.coeff 0)), w.val.2), by
    obtain ⟨hl₁, hl₂, h₁, h₂, hs₁, hs₂, he⟩ := w.property
    refine ⟨h₁, h₂, hs₁, hs₂, ?_⟩
    change (X - C (-(w.val.1.1.coeff 0))) * w.val.2.1 +
      (X - C (-(w.val.1.2.coeff 0))) * w.val.2.2 = _
    rwa [monicLinear_eq_root_factor hl₁, monicLinear_eq_root_factor hl₂,
      mul_comm w.val.1.1, mul_comm w.val.1.2, add_comm]⟩
  left_inv w := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change -((X - C w.val.1.1).coeff 0) = w.val.1.1
      simp
    · change -((X - C w.val.1.2).coeff 0) = w.val.1.2
      simp
  right_inv w := Subtype.ext (Prod.ext
    (Prod.ext (monicLinear_eq_root_factor w.property.1)
      (monicLinear_eq_root_factor w.property.2.1)) rfl)

theorem positivePolynomialLocus_count_of_char_ge_five [Fintype K] [DecidableEq K]
    (hK : 5 ≤ ringChar K) :
    (Nat.card (PositivePolynomialLocus K) : ℤ) =
      (Fintype.card K : ℤ) ^ 3 + (quadraticChar K (-2) - 1) * (Fintype.card K : ℤ) ^ 2 -
        2 * quadraticChar K (-2) * (Fintype.card K : ℤ) - 3 -
        quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 := by
  rw [← Nat.card_congr (positiveLiteralEquiv (K := K)), positiveFactorizations_count_of_char_ge_five hK]

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem positivePolynomialLocus_ZMod11 : Nat.card (PositivePolynomialLocus (ZMod 11)) = 1305 := by
  rw [← Nat.card_congr (positiveLiteralEquiv (K := ZMod 11)), positiveFactorizations_ZMod11]

end OddTwin.Prop69FiniteFieldPositiveLiteral
