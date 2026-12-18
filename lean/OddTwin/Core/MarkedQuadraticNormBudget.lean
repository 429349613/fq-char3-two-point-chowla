module

public import OddTwin.Core.MarkedQuadraticNormRowCount
public import OddTwin.Core.SquareSupportDegreeCount

import Mathlib.Tactic

/-!
# Explicit elementary budget for all gcd/root charts

The exact fixed-parity count is turned into a degree-only envelope via
the already checked small-prime/large-prime splitting bounds.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.LocalDerivativeJets
open OddTwin.AsymmetricRough (factorSet)
open OddTwin.TwoCopySquareSupport (SupportedBox)
open OddTwin.SquareSupportDegreeCount
open OddTwin.MarkedGaussCarrierRarity (supportEnvelope)
open OddTwin.MarkedQuadraticNormRowCount
open OddTwin.TwoCopyCollisionCount (kernelLength)
open OddTwin.TwoCopyWronskian (fixedNumerator)

namespace OddTwin.MarkedQuadraticNormBudget
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem card_gcdBox_le_supportEnvelope {A₀ : F[X]} (hA₀ : A₀≠0) (N b : ℕ) :
    (gcdBox A₀ N).card≤supportEnvelope (Fintype.card F) N A₀.natDegree b := by
  let f (g : ↥(gcdBox A₀ N)) : SupportedBox F A₀ (N+1) :=
    ⟨g.val,fun π _ hπ => (hπ.trans (dvd_pow_self _ (by decide : 2≠0))).trans (mem_gcdBox.mp g.property).2⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : SupportedBox F A₀ (N+1) => z.val) he)
  calc
    _ = Nat.card (↥(gcdBox A₀ N)) := by simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (SupportedBox F A₀ (N+1)) := Nat.card_le_card_of_injective f hi
    _ ≤ _ := card_supportedBox_le_elementary hA₀ N b

theorem card_factorSet_le_split_budget {A₀ : F[X]} (hA₀ : A₀≠0) (b : ℕ) :
    (factorSet A₀).card≤(∑ d : Fin (b+1), Fintype.card F^d.val)+A₀.natDegree/(b+1) := by
  have hU : factorSet A₀=smallSlots A₀ b∪largeSlots A₀ b := by
    ext π
    by_cases h : π.natDegree≤b
    · simp [smallSlots,largeSlots,h,not_lt_of_ge h]
    · simp [smallSlots,largeSlots,h,lt_of_not_ge h]
  calc
    _ = (smallSlots A₀ b∪largeSlots A₀ b).card := congrArg Finset.card hU
    _ ≤ (smallSlots A₀ b).card+(largeSlots A₀ b).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (smallSlots_card_le_monic_sum hA₀ b)
      (largeSlots_card_le_degree_div (K := A₀) b)

theorem factorSet_normalize_normQuotient_subset {A₀ : F[X]} {N : ℕ} (hA₀ : A₀≠0)
    (g : ↥(gcdBox A₀ N)) :
    factorSet (normalize (normQuotient g))⊆factorSet A₀ := by
  have hd : normQuotient g∣A₀ :=
    ⟨g.val.val^2,(normQuotient_spec g).trans (mul_comm _ _)⟩
  have hd' := (normalize_associated (normQuotient g)).dvd.trans hd
  have hN : normalize (normQuotient g)≠0 := by simpa using normQuotient_ne_zero hA₀ g
  intro π hπ
  have hh := (Polynomial.mem_normalizedFactors_iff hN).mp (Multiset.mem_toFinset.mp hπ)
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hA₀).mpr
    ⟨hh.1,hh.2.1,hh.2.2.trans hd'⟩)

theorem sum_gcd_root_count_le_elementary {A₀ : F[X]} (hA₀ : A₀≠0) (N b : ℕ) :
    (∑ g : ↥(gcdBox A₀ N), 2^(normalizedFactors (normalize (normQuotient g))).toFinset.card)≤
      supportEnvelope (Fintype.card F) N A₀.natDegree b *
      2^((∑ d : Fin (b+1), Fintype.card F^d.val)+A₀.natDegree/(b+1)) := by
  let C := 2^((∑ d : Fin (b+1), Fintype.card F^d.val)+A₀.natDegree/(b+1))
  calc
    _ ≤ ∑ _g : ↥(gcdBox A₀ N), C := by
      apply sum_le_sum
      intro g _
      exact Nat.pow_le_pow_right (by decide)
        ((card_le_card (factorSet_normalize_normQuotient_subset hA₀ g)).trans
          (card_factorSet_le_split_budget hA₀ b))
    _ = (gcdBox A₀ N).card*C := by simp
    _ ≤ _ := Nat.mul_le_mul_right C (card_gcdBox_le_supportEnvelope hA₀ N b)

/-- Concrete q^{o(n)} budget on fixed parity data once b grows on
the half-logarithmic scale. This is a bound on actual rows, not
an asymptotic assertion internal to Lean. -/
theorem card_fixedParityRows_le_elementary {p m N : ℕ} [CharP F p] (hp : 0<p)
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L Δ : F[X]} (b : ℕ)
    (hD : D.Separable) (hG₁ : G₁≠0) (hG₂ : G₂≠0) (hI₀ : I≠0)
    (hI : I.derivative=0) (hL : L≠0) (hΔ : 0<Δ.natDegree)
    (hOdd : (2:F)≠0) (hSf : Squarefree Δ) (hStrip : E₁*E₂=Δ*L^2)
    (hA₀ : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂≠0) :
    let A₀ := -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂
    (fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L N).card≤
      (supportEnvelope (Fintype.card F) N A₀.natDegree b *
        2^((∑ d : Fin (b+1), Fintype.card F^d.val)+A₀.natDegree/(b+1))) *
        ((2+4*(N+1))*(Fintype.card F)^kernelLength p m D.natDegree) := by
  dsimp only
  exact (card_fixedParityRows_le hp hD hG₁ hG₂ hI₀ hI hL hΔ hOdd hSf hStrip hA₀).trans
    (Nat.mul_le_mul_right _ (sum_gcd_root_count_le_elementary hA₀ N b))

end
end OddTwin.MarkedQuadraticNormBudget
