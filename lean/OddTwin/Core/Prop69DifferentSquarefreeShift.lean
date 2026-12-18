module

public import OddTwin.Core.Prop69Specialization
import Mathlib.Tactic

/-! On cubic shifts the exceptional projection count depends on the
actual squarefree shift, not only on its degree. -/

@[expose] public section

open Polynomial Set OddTwin.Prop69Incidence OddTwin.Prop69Specialization

namespace OddTwin.Prop69DifferentSquarefreeShift

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

noncomputable def altShift (K : Type*) [Field K] : K[X] := 2*X^3+1

noncomputable def altDisc (K : Type*) [Field K] : K[X] :=
  4*X^6-4*X^3-1

omit [CharZero K] [IsAlgClosed K] in
theorem altShift_eval (s : K) : (altShift K).eval s = 2*s^3+1 := by
  simp [altShift, ← C_ofNat]

omit [CharZero K] [IsAlgClosed K] in
theorem altShift_derivative_eval (s : K) : (altShift K).derivative.eval s = 6*s^2 := by
  simp [altShift, derivative_mul, ← C_ofNat]
  ring

theorem altShift_separable : (altShift K).Separable := by
  change IsCoprime _ _
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro s
  simp only [coe_aeval_eq_eval, altShift_eval, altShift_derivative_eval]
  by_contra! h
  have hz : s = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp h.2).resolve_left (by norm_num))
  simpa [hz] using h.1

theorem altShift_squarefree : Squarefree (altShift K) := altShift_separable.squarefree

omit [CharZero K] [IsAlgClosed K] in
theorem altDisc_eval (s : K) : (altDisc K).eval s = 4*s^6-4*s^3-1 := by
  simp [altDisc, ← C_ofNat]

omit [CharZero K] [IsAlgClosed K] in
theorem altDisc_derivative_eval (s : K) :
    (altDisc K).derivative.eval s = 12*s^2*(2*s^3-1) := by
  simp [altDisc, derivative_mul, ← C_ofNat]
  ring

omit [IsAlgClosed K] in
theorem altDisc_natDegree : (altDisc K).natDegree = 6 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold altDisc
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc
          _ ≤ (4 : K[X]).natDegree + (X^6 : K[X]).natDegree := natDegree_mul_le
          _ ≤ 6 := by rw [← C_ofNat]; simp
      · calc
          _ ≤ (4 : K[X]).natDegree + (X^3 : K[X]).natDegree := natDegree_mul_le
          _ ≤ 6 := by rw [← C_ofNat]; simp
    · simp
  · unfold altDisc
    rw [← C_ofNat]
    simp only [coeff_sub, coeff_C_mul_X_pow, coeff_one]
    norm_num

theorem altDisc_separable : (altDisc K).Separable := by
  change IsCoprime _ _
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro s
  simp only [coe_aeval_eq_eval, altDisc_eval, altDisc_derivative_eval]
  by_contra! h
  have hprod : s^2*(2*s^3-1) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (show (12 : K) ≠ 0 by norm_num)
    simpa only [mul_assoc] using h.2
  rcases mul_eq_zero.mp hprod with h0 | h1
  · have hz : s = 0 := eq_zero_of_pow_eq_zero h0
    simpa [hz] using h.1
  · have hv : (2*s^3-1)^2 - 2 = (altDisc K).eval s := by
      rw [altDisc_eval]
      ring
    rw [h1,zero_pow (by decide),zero_sub,altDisc_eval,h.1] at hv
    exact (show (-2 : K) ≠ 0 by norm_num) hv

omit [CharZero K] [IsAlgClosed K] in
theorem altShift_projection_discriminant (s : K) :
    (projectionFiberCubic (altShift K) s).discr = 108*(altDisc K).eval s := by
  rw [projectionFiberCubic_discr,altShift_eval,altShift_derivative_eval,altDisc_eval]
  ring

theorem altShift_exceptional_count :
    ({s : K | (projectionFiberCubic (altShift K) s).discr = 0} : Set K).ncard = 6 := by
  classical
  have hn : altDisc K ≠ 0 := altDisc_separable.ne_zero
  have hs : (altDisc K).Splits := IsAlgClosed.splits _
  have he : ({s : K | (projectionFiberCubic (altShift K) s).discr = 0} : Set K) =
      ↑((altDisc K).roots.toFinset) := by
    ext s
    simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hn, IsRoot.def,
      altShift_projection_discriminant, mul_eq_zero, show (108 : K) ≠ 0 by norm_num, false_or]
  rw [he, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots (altDisc_separable (K := K))),
    ← hs.natDegree_eq_card_roots, altDisc_natDegree]

/-- Two squarefree cubic shifts already have different numbers of
exceptional projection points, over every algebraically closed field
of characteristic zero. -/
theorem cubic_shift_exceptional_counts_differ :
    ({s : K | (projectionFiberCubic (altShift K) s).discr = 0} : Set K).ncard ≠
    ({s : K | (projectionFiberCubic (counterexampleShift K) s).discr = 0} : Set K).ncard := by
  classical
  obtain ⟨E, hE, hmem⟩ := counterexample_exceptional_base_count (K := K)
  have he : ({s : K | (projectionFiberCubic (counterexampleShift K) s).discr = 0} : Set K) =
      (E : Set K) := by
    ext s
    exact (hmem s).symm
  rw [altShift_exceptional_count, he, Set.ncard_coe_finset, hE]
  decide

omit [CharZero K] [IsAlgClosed K] in
theorem altShift_projection_midpoint (x y : K) :
    (2*y)^3 - (altShift K).derivative.eval (x+y)*(2*y) +
      2*(altShift K).eval (x+y) = 2*(2*x^3-6*x*y^2+1) := by
  rw [altShift_eval,altShift_derivative_eval]
  ring

theorem altShift_isCubicShift : IsCubicShift (altShift K) := by
  refine ⟨?_, ?_, altShift_squarefree⟩
  · unfold altShift
    have h2 : (2 : K[X]).natDegree ≤ 0 := by rw [← C_ofNat]; simp
    have h3 : (X^3 : K[X]).natDegree ≤ 3 := by simp
    have h1 : (1 : K[X]).natDegree ≤ 3 := by simp
    exact natDegree_add_le_of_le (natDegree_mul_le_of_le h2 h3) h1
  · unfold altShift
    rw [← C_ofNat]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_one]
    norm_num

theorem altShift_deleted_base_count :
    ({s : K | 0 ∈ (projectionFiberCubic (altShift K) s).roots} : Set K).ncard = 3 := by
  classical
  have hp :  (altShift K).Separable := altShift_separable
  have hs : (altShift K).Splits := IsAlgClosed.splits _
  have hd : (altShift K).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero altShift_isCubicShift.1
      (by rw [altShift_isCubicShift.2]; norm_num)
  have he : ({s : K | 0 ∈ (projectionFiberCubic (altShift K) s).roots} : Set K) =
      ↑((altShift K).roots.toFinset) := by
    ext s
    simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp.ne_zero,
      IsRoot.def, zero_mem_projectionFiberCubic_roots_iff]
  rw [he, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hp),
    ← hs.natDegree_eq_card_roots, hd]

omit [IsAlgClosed K] in
theorem altShift_deleted_not_exceptional {s : K}
    (h : 0 ∈ (projectionFiberCubic (altShift K) s).roots) :
    (projectionFiberCubic (altShift K) s).discr ≠ 0 := by
  rw [zero_mem_projectionFiberCubic_roots_iff, altShift_eval] at h
  have hs : s ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [projectionFiberCubic_discr, (altShift_eval s).trans h,
    altShift_derivative_eval, zero_pow (by decide), mul_zero, sub_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)))

open scoped Classical in
theorem altShift_full_fiber_count (s : K) :
    (projectionFiberCubic (altShift K) s).roots.toFinset.card =
      if (projectionFiberCubic (altShift K) s).discr = 0 then 2 else 3 :=
  projectionFiberCubic_distinct_root_count altShift_squarefree s (IsAlgClosed.splits _)

end OddTwin.Prop69DifferentSquarefreeShift
