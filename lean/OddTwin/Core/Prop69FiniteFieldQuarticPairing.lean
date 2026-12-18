module
public import OddTwin.Core.Prop69FiniteFieldOffDiagonalReduction

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction
open OddTwin.Prop69FiniteFieldPositiveFactors

namespace OddTwin.Prop69FiniteFieldQuarticPairing
variable {K : Type*} [Field K]

theorem pairedQuartic_swap (r s u : K) :
    pairedQuartic s r (3*(r+s)-u) = pairedQuartic r s u := by
  unfold pairedQuartic
  have h : 3*(s+r)-(3*(r+s)-u)=u := by ring
  rw [h,mul_comm]

variable [Fintype K] [DecidableEq K]

noncomputable def pairWeight (r s : K) : ℤ :=
  ∑ u : K, quadraticChar K (pairedQuartic r s u)

theorem pairWeight_swap (r s : K) : pairWeight s r = pairWeight r s := by
  let e : K ≃ K := (Equiv.neg K).trans (Equiv.addRight (3*(r+s)))
  unfold pairWeight
  rw [← Equiv.sum_comp e (fun u : K => quadraticChar K (pairedQuartic s r u))]
  apply Finset.sum_congr rfl
  intro u _
  have he : e u = 3*(r+s)-u := by change -u+3*(r+s) = _; ring
  rw [he,pairedQuartic_swap]

/-- A completely arbitrary ordering of the field elements chooses one
representative from each unordered pair; the resulting sum is doubled. -/
theorem quartic_sum_unordered [LinearOrder K] :
    let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
    (∑ p : distinctMarks K, pairWeight p.val.1 p.val.2) =
      2 * ∑ p ∈ (Finset.univ : Finset (K × K)).filter (fun p => p.1 < p.2),
        pairWeight p.1 p.2 := by
  classical
  dsimp only
  let f (p : K × K) := pairWeight p.1 p.2
  let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
  let A : Finset (K × K) := Finset.univ.filter (fun p => p.1 < p.2)
  let B : Finset (K × K) := Finset.univ.filter (fun p => p.2 < p.1)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact lt_asymm ((Finset.mem_filter.mp hp).2) ((Finset.mem_filter.mp hq).2)
  have hmem (p : K × K) : p ∈ A ∪ B ↔ p ∈ distinctMarks K := by
    simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.elim ne_of_lt (fun h => (ne_of_lt h).symm), fun h => lt_or_gt_of_ne h⟩
  have hswap : ∑ p ∈ B, f p = ∑ p ∈ A, f p := by
    apply Finset.sum_bij (fun p _ => p.swap)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,
        Prod.swap_swap _⟩
    · intro p _
      exact (pairWeight_swap p.1 p.2).symm
  change (∑ p : distinctMarks K, f p.val) = 2 * ∑ p ∈ A, f p
  rw [← Finset.sum_subtype (A ∪ B) hmem f,Finset.sum_union hd,hswap,two_mul]

end OddTwin.Prop69FiniteFieldQuarticPairing
