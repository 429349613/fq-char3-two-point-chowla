module

public import OddTwin.Certs.QuadratureFidelitySound
public import OddTwin.Certs.QuadratureUniversalIndex
import Mathlib.Tactic

/-! Transfers proof-carrying slab bounds to the aggregate actual finite sum.
The list order is immaterial; index coverage and the sum of units are checked
separately. Repeated indices cannot reduce an upper bound. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open scoped BigOperators

structure SlabBound (cost : ℕ × ℕ → ℚ) where
  index : ℕ × ℕ
  units : ℤ
  sound : cost index ≤ (units : ℚ)

theorem finset_sum_le_list_sum_rat {A : Type} [DecidableEq A] (f : A → ℚ)
    (l : List A) (hf : ∀ a ∈ l, 0 ≤ f a) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      linarith
    · rw [Finset.sum_insert h]
      linarith

theorem checked_slab_sum (cost : ℕ × ℕ → ℚ) (rows : List (SlabBound cost))
    (hcover : (rows.map SlabBound.index).toFinset = actualSlabIndices)
    (hnonneg : ∀ i ∈ actualSlabIndices, 0 ≤ cost i) :
    ∑ i ∈ actualSlabIndices, cost i ≤ ((rows.map SlabBound.units).sum : ℚ) := by
  calc
    ∑ i ∈ actualSlabIndices, cost i ≤ ((rows.map SlabBound.index).map cost).sum := by
      rw [← hcover]
      apply finset_sum_le_list_sum_rat
      intro a ha
      exact hnonneg a (hcover ▸ List.mem_toFinset.mpr ha)
    _ ≤ ((rows.map SlabBound.units).sum : ℚ) := by
      clear hcover hnonneg
      induction rows with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        exact add_le_add r.sound ih

end OddTwin.Certs.Quadrature.UniversalBridge
