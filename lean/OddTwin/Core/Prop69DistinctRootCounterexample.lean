module

public import OddTwin.Core.Prop69FiniteFieldTriple
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The middle root-support assertion in the proof of Proposition 6.9
already fails for the same squarefree cubic shift. This result concerns
actual distinct roots over an algebraically closed field and is
independent of all cohomological comparisons. -/

@[expose] public section

open Polynomial
open OddTwin.Prop69Specialization OddTwin.Prop69FiniteFieldTriple

namespace OddTwin.Prop69DistinctRootCounterexample

variable {K : Type*} [Field K]

/-- A cubic that is a third power has one actual distinct root. -/
theorem cube_distinct_roots [DecidableEq K] (r : K) :
    (((X - C r)^3).roots.toFinset : Finset K) = {r} := by
  rw [roots_pow, Multiset.toFinset_nsmul _ _ (by decide), roots_X_sub_C]
  rfl

/-- The printed lower bound on the sum of the distinct-root counts is
false in every algebraically closed field of characteristic other than
two and three. Both cubics are monic, and the shift is the literal
squarefree polynomial `2T^3+T`. -/
theorem squarefree_cubic_shift_two_distinct_roots [IsAlgClosed K] [DecidableEq K]
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    ∃ F G : K[X],
      F.Monic ∧ G.Monic ∧ F.natDegree = 3 ∧ G.natDegree = 3 ∧
      Squarefree (counterexampleShift K) ∧ F + G = counterexampleShift K ∧
      F.roots.toFinset.card + G.roots.toFinset.card = 2 := by
  have h₆ : (6 : K) ≠ 0 := by
    have h : (6 : K) = 2 * 3 := by norm_num
    rw [h]
    exact mul_ne_zero h₂ h₃
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 6 : K) (n := 2) (by decide)
  have hr' : 6 * r^2 = 1 := by rw [hr, mul_one_div_cancel h₆]
  refine ⟨(X - C r)^3, (X - C (-r))^3, (monic_X_sub_C r).pow _,
    (monic_X_sub_C (-r)).pow _, ?_, ?_,
    counterexampleShift_isCubicShift.squarefree,
    (triplePair_sum_iff h₃ r (-r)).2 ⟨rfl, hr'⟩, ?_⟩
  · rw [natDegree_pow, natDegree_X_sub_C]
  · rw [natDegree_pow, natDegree_X_sub_C]
  · rw [cube_distinct_roots, cube_distinct_roots]
    simp


/-- A squarefree shift can have two monic degree-`n` components with
only one distinct root each, in arbitrarily large degree. We use
`T^(m+1) + (T-1)^(m+1)`; the proof requires merely that
the degree and 2 are nonzero in the field. -/
theorem squarefree_shift_one_root_each [IsAlgClosed K] [DecidableEq K]
    (m : ℕ) (hd : (m + 1 : K) ≠ 0) (h₂ : (2 : K) ≠ 0) :
    ∃ F G : K[X], F.Monic ∧ G.Monic ∧
      F.natDegree = m+1 ∧ G.natDegree = m+1 ∧
      (F+G).natDegree = m+1 ∧ Squarefree (F+G) ∧
      F.roots.toFinset.card + G.roots.toFinset.card = 2 := by
  let F : K[X] := X^(m+1)
  let G : K[X] := (X-C 1)^(m+1)
  have hFm : F.Monic := monic_X.pow _
  have hGm : G.Monic := (monic_X_sub_C _).pow _
  have hFd : F.natDegree = m+1 := by simp [F]
  have hGd : G.natDegree = m+1 := by
    change ((X-C (1 : K))^(m+1)).natDegree = _
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hHd : (F+G).natDegree = m+1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa only [max_self] using natDegree_add_le_of_le hFd.le hGd.le
    · rw [coeff_add, ← hFd, coeff_natDegree, hFm, hFd, ← hGd,
        coeff_natDegree, hGm]
      simpa only [one_add_one_eq_two] using h₂
  have hsep : (F+G).Separable := by
    change IsCoprime (F+G) (F+G).derivative
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (F+G) (F+G).derivative]
    intro x
    simp only [coe_aeval_eq_eval]
    by_contra! h
    rcases h with ⟨h0, h1⟩
    have hg : x^(m+1)+(x-1)^(m+1) = 0 := by simpa [F,G] using h0
    have hb : (m+1 : K) * (x^m+(x-1)^m) = 0 := by
      simpa [F,G, derivative_pow_succ, derivative_sub, ← mul_add] using h1
    have hb' : x^m+(x-1)^m = 0 := (mul_eq_zero.mp hb).resolve_left hd
    have hh : x*(x^m+(x-1)^m) - (x^(m+1)+(x-1)^(m+1)) = (x-1)^m := by
      simp only [pow_succ]
      ring
    have hroot : x - 1 = 0 := eq_zero_of_pow_eq_zero (by simpa [hb', hg] using hh.symm)
    have hx : x = 1 := sub_eq_zero.mp hroot
    rw [hx, sub_self, one_pow, zero_pow (Nat.succ_ne_zero m), add_zero] at hg
    exact one_ne_zero hg
  refine ⟨F,G,hFm,hGm,hFd,hGd,hHd,hsep.squarefree,?_⟩
  change ((X : K[X])^(m+1)).roots.toFinset.card +
    ((X-C (1 : K))^(m+1)).roots.toFinset.card = 2
  rw [roots_pow, roots_pow, Multiset.toFinset_nsmul _ _ (Nat.succ_ne_zero m),
    Multiset.toFinset_nsmul _ _ (Nat.succ_ne_zero m), roots_X, roots_X_sub_C]
  simp

end OddTwin.Prop69DistinctRootCounterexample
