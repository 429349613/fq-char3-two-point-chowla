module

public import OddTwin.Core.DoubleEmptySourceSelectedTerm

import Mathlib.Tactic

/-! The one-subclass deweighting estimate applied to the literal
product of the two endpoint Möbius values and an additive twist. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyHankelSpan
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptySignedSelectedDeweight

noncomputable section

/-- Replacing one weight in any bounded complex correlation costs
at most its L¹ error on exactly the same finite conditioning set. -/
theorem weighted_correlation_replacement {Ω : Type*} (S : Finset Ω) (f g gPlus : Ω → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖≤1) :
    ‖(𝔼 x ∈ S, f x*g x)-(𝔼 x ∈ S, f x*gPlus x)‖≤
      𝔼 x ∈ S, ‖g x-gPlus x‖ := by
  rw [← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le_expect
  intro x hx
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf x hx)

variable {F : Type*} [Field F] {p : ℕ}

private theorem norm_source_moebius (P : F[X]) : ‖(OddTwin.moebius F P : ℂ)‖≤1 := by
  unfold OddTwin.moebius
  by_cases h : Squarefree P
  · rw [h.moebius_eq,Int.cast_pow,Int.cast_neg,Int.cast_one,norm_pow,norm_neg,norm_one,one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h,Int.cast_zero,norm_zero]
    norm_num

/-- The source sign in the P coordinates of the actual subclass.
The same fixed affine offset can contribute a harmless unit phase. -/
def signedEndpointProduct (C : Chart F p) (ξ : AddChar C.XBox ℂ) (x : C.XBox) : ℂ :=
  (OddTwin.moebius F (C.P x) : ℂ)*(OddTwin.moebius F (C.Q x) : ℂ)*ξ x

variable [Fintype F]

theorem norm_signedEndpointProduct (C : Chart F p) (ξ : AddChar C.XBox ℂ) (x : C.XBox) :
    ‖signedEndpointProduct C ξ x‖≤1 := by
  rw [signedEndpointProduct,norm_mul,norm_mul,ξ.norm_apply,mul_one]
  calc
    _ ≤ 1*1 := mul_le_mul (norm_source_moebius (C.P x)) (norm_source_moebius (C.Q x))
      (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The signed expectation on the actual rough endpoint set. -/
def signedRoughMean (C : Chart F p) (y : ℕ) (ξ : AddChar C.XBox ℂ)
    (g : C.XBox → ℂ) : ℂ :=
  𝔼 x ∈ pairRoughSet C y, signedEndpointProduct C ξ x*g x

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Fixed-budget, literal one-subclass signed deweighting. The
replacement is the uniform, unsifted finer monic mean of the
selected term, paired with the same rough Möbius-twisted original
sign. This bounds only the replacement error. -/
theorem eventually_fixed_budget_signed_selected_deweights (B : ℕ) (hq : 3≤Fintype.card F) :
    ∃ N : ℕ, ∀ (C : Chart F p) (A : CoarseD C), C.I.Monic → C.ell≤B → A.ell≤B →
      N≤C.s → IsCoprime C.I C.Dₐ.1 → IsCoprime A.I A.D₀.1 →
      ∀ j e : ℕ, sourceShortModulus p j ∣ A.I → C.I.natDegree≤e*Fintype.card F^j →
      4*e≤Fintype.card F*(j+1) →
      ∀ (R : Refinement C) {J K : Type*} (S : SieveBands C J K)
        (t y smoothCut L U : ℕ) (ψ₀ : AddChar F ℂ), ψ₀≠0 → ∀ ε : F, ε≠0 →
        SieveGuards R t y ψ₀ S → ∀ ξ : AddChar C.XBox ℂ,
        ‖signedRoughMean C y ξ (sourceTerm A smoothCut L U)-
          signedRoughMean C y ξ (projectAlong R.period (sourceTerm A smoothCut L U))‖≤2*S.bound y := by
  obtain ⟨N,hN⟩ := eventually_fixed_budget_selected_term_deweights (F := F) (p := p) B hq
  refine ⟨N,fun C A hI hbC hbA hs hDc hDa j e hj he hcut R J K S t y sm L U ψ₀ hψ₀ ε hε hS ξ => ?_⟩
  exact (weighted_correlation_replacement (pairRoughSet C y) (signedEndpointProduct C ξ)
    (sourceTerm A sm L U) (projectAlong R.period (sourceTerm A sm L U))
    (fun x _ => norm_signedEndpointProduct C ξ x)).trans
    (hN C A hI hbC hbA hs hDc hDa j e hj he hcut R S t y sm L U ψ₀ hψ₀ ε hε hS)

end

end OddTwin.DoubleEmptySignedSelectedDeweight
