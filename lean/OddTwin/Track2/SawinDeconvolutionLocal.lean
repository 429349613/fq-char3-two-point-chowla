module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Push

@[expose] public section

open scoped BigOperators Classical

namespace OddTwin.SawinDeconvolutionLocal

/-- The integer Möbius factor for a single local prime exponent. -/
def muOnPower (j : ℕ) : ℤ :=
  match j with
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

/-- Summing over all possible quotient exponents removes this Euler factor,
leaving zero precisely when the original polynomial contains the prime. -/
theorem sum_muOnPower (e : ℕ) : (∑ j ∈ Finset.range (e + 1), muOnPower j) =
    if e = 0 then 1 else 0 := by
  cases e with
  | zero => simp [muOnPower]
  | succ e =>
    induction e with
    | zero => simp [Finset.sum_range_succ, muOnPower]
    | succ e ih =>
      rw [Finset.sum_range_succ]
      simpa [muOnPower] using ih

/-- Exact local-exponent version of the Möbius Euler-factor deconvolution,
with the quotient exponent already used as the summation variable. -/
theorem remove_selected_prime_powers {ι : Type*} [DecidableEq ι]
    (support removed : Finset ι) (e : ι → ℕ) :
    (∏ i ∈ support,
      if i ∈ removed then ∑ j ∈ Finset.range (e i + 1), muOnPower j else muOnPower (e i)) =
      if ∀ i ∈ support, i ∈ removed → e i = 0 then
        ∏ i ∈ support, muOnPower (e i) else 0 := by
  classical
  by_cases h : ∀ i ∈ support, i ∈ removed → e i = 0
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hi' : i ∈ removed
    · simp [hi', h i hi hi', muOnPower]
    · simp [hi']
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hi', he⟩ := h
    refine Finset.prod_eq_zero (s := support) (f := fun j =>
      if j ∈ removed then ∑ z ∈ Finset.range (e j + 1), muOnPower z else muOnPower (e j)) hi ?_
    simp [hi', sum_muOnPower, he]

#print axioms sum_muOnPower
#print axioms remove_selected_prime_powers

end OddTwin.SawinDeconvolutionLocal
