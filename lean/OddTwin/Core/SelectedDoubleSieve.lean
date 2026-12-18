module

public import OddTwin.Core.AsymmetricRough

/-!
The overlapping supports of two sieve layers can be grouped by their
union. In a signed mark the residual cofactor sign survives this
grouping, so the resulting expression is not an unsigned comparison test.
-/

@[expose] public section

namespace OddTwin.AsymmetricRough

open Finset OddTwin.Mark
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Exact ordered cross-product coefficient on a particular sieve union.
The two selected sieve subsets are allowed to intersect. -/
def doubleSieveUnionCoeff (p q : Finset α → ℝ) (W : Finset α) : ℝ :=
  ∑ Q ∈ (W.powerset ×ˢ W.powerset).filter (fun Q => Q.1 ∪ Q.2 = W),
    p Q.1 * q Q.2

theorem sum_doubleSieveUnionCoeff (p q : Finset α → ℝ) (S : Finset α) :
    (∑ W ∈ S.powerset, doubleSieveUnionCoeff p q W) =
      (∑ L ∈ S.powerset, p L) * (∑ R ∈ S.powerset, q R) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product S.powerset S.powerset
    (fun Q : Finset α × Finset α => p Q.1 * q Q.2)]
  have hm : ∀ Q ∈ S.powerset ×ˢ S.powerset, Q.1 ∪ Q.2 ∈ S.powerset := by
    intro Q hQ
    obtain ⟨h₁, h₂⟩ := mem_product.mp hQ
    exact mem_powerset.mpr (Finset.union_subset (mem_powerset.mp h₁) (mem_powerset.mp h₂))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun Q => p Q.1 * q Q.2)]
  apply Finset.sum_congr rfl
  intro W hW
  unfold doubleSieveUnionCoeff
  congr 1
  ext Q
  simp only [mem_filter, mem_product, mem_powerset]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    exact ⟨⟨h₁.trans (mem_powerset.mp hW), h₂.trans (mem_powerset.mp hW)⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨⟨h ▸ subset_union_left, h ▸ subset_union_right⟩, h⟩

/-- In the squared sieve expansion, all overlapping sieve selections
collapse to a selected-union coefficient. The sign of the complement
remains explicit even in an individual mixed-layer term. -/
theorem merge_signed_double_sieve [Fintype α] (a p q : Finset α → ℝ) :
    (∑ J : Finset α, a J *
      ((∑ L ∈ (Jᶜ : Finset α).powerset, p L) *
        (∑ R ∈ (Jᶜ : Finset α).powerset, q R)) * mobiusSign Jᶜ) =
      ∑ W : Finset α,
        (∑ J ∈ W.powerset,
          a J * doubleSieveUnionCoeff p q (W \ J) * mobiusSign (W \ J)) *
          mobiusSign Wᶜ := by
  simp_rw [← sum_doubleSieveUnionCoeff, Finset.mul_sum, Finset.sum_mul]
  simpa only [Finset.sum_mul] using merge_signed_selected_sieve a (doubleSieveUnionCoeff p q)

end OddTwin.AsymmetricRough
