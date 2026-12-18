module
public import OddTwin.Core.Prop69TernaryQuarticUnweighted
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldMidpoint

namespace OddTwin.Prop69TernaryQuarticTransform
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [Fintype K] [DecidableEq K] in
theorem char_three_ne_two : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide

/-- Exact Paley correlation on a finite field in characteristic three. -/
theorem shifted_character_correlation (a b : K) :
    (∑ k : K, quadraticChar K (k+a)*quadraticChar K (k+b)) =
      (if a=b then (Fintype.card K : ℤ) else 0)-1 := by
  classical
  simp_rw [← map_mul]
  by_cases hab : a=b
  · subst b
    rw [ite_eq_left rfl]
    have h := Equiv.sum_comp (Equiv.addRight a) (fun k : K => quadraticChar K (k^2))
    change (∑ k : K, quadraticChar K ((k+a)^2)) = _ at h
    simp only [pow_two] at h
    rw [h]
    have hf (k : K) : quadraticChar K (k*k) = 1-if k=0 then 1 else 0 := by
      rw [← pow_two]
      by_cases hk : k=0
      · simp [hk]
      · rw [quadraticChar_sq_one' hk,ite_eq_right hk,sub_zero]
    simp_rw [hf]
    rw [Finset.sum_sub_distrib]
    simp
  · rw [ite_eq_right hab,zero_sub]
    have h₂ := Ring.two_ne_zero (char_three_ne_two (K := K))
    let c : K := -((a-b)/2)^2
    have hc : c≠0 := neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hab) h₂))
    have h (k : K) : (k+a)*(k+b)=(k+(a+b)/2)^2+c := by
      dsimp [c]
      field_simp
      ring
    simp_rw [h]
    have he := Equiv.sum_comp (Equiv.addRight ((a+b)/2))
      (fun k : K => quadraticChar K (k^2+c))
    rw [show (∑ k : K, quadraticChar K ((k+(a+b)/2)^2+c)) = _ from he]
    exact quadraticChar_sum_square_add char_three_ne_two hc

noncomputable def secondWeight (d : K) : ℤ := quadraticChar K (2*d)⁻¹

noncomputable def secondFiberWeight (a : K) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d : K => shiftEval d=a), secondWeight d

omit [CharP K 3] in
theorem secondCorrelation_all (k : K) :
    secondCorrelation k = ∑ d : K, secondWeight d * quadraticChar K (k+shiftEval d) := by
  classical
  unfold secondCorrelation
  rw [← Finset.sum_subtype (Finset.univ.filter (fun d : K => d≠0)) (by simp)
    (fun d : K => quadraticChar K ((k+shiftEval d)/(2*d)))]
  simp_rw [div_eq_mul_inv,map_mul,mul_comm (quadraticChar K (_+_))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d _ hd
  have hd0 : d=0 := by simpa using hd
  subst d
  simp

omit [CharP K 3] in
theorem secondCorrelation_fibers (k : K) :
    secondCorrelation k = ∑ a : K, secondFiberWeight a*quadraticChar K (k+a) := by
  rw [secondCorrelation_all,← Finset.sum_fiberwise Finset.univ shiftEval]
  apply Finset.sum_congr rfl
  intro a _
  rw [secondFiberWeight,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(Finset.mem_filter.mp hd).2]

private theorem square_sum_expand {I : Type*} [Fintype I] (f : I → ℤ) :
    (∑ x : I, f x)^2 = ∑ x : I, ∑ y : I, f x*f y := by
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Exact second moment: the Gram matrix of the shifted quadratic chars is
q times the identity minus the all-ones matrix. -/
theorem secondCorrelation_moment_identity :
    (∑ k : K, (secondCorrelation k)^2) =
      (Fintype.card K : ℤ)*(∑ a : K, (secondFiberWeight a)^2) -
        (∑ a : K, secondFiberWeight a)^2 := by
  classical
  simp_rw [secondCorrelation_fibers,square_sum_expand]
  rw [Finset.sum_comm]
  have h (a : K) : (∑ k : K, ∑ b : K,
      secondFiberWeight a * quadraticChar K (k+a) *
      (secondFiberWeight b * quadraticChar K (k+b))) =
      ∑ b : K, (secondFiberWeight a*secondFiberWeight b) *
        ((if a=b then (Fintype.card K : ℤ) else 0)-1) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← shifted_character_correlation a b,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [h,mul_sub,Finset.sum_sub_distrib,mul_one]
  rw [← square_sum_expand]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hh (b : K) : secondFiberWeight a*secondFiberWeight b*
      (if a=b then (Fintype.card K : ℤ) else 0) =
      if b=a then (Fintype.card K : ℤ)*(secondFiberWeight a)^2 else 0 := by
    by_cases he : b=a
    · subst b
      simp only [ite_true]
      ring
    · simp [he,Ne.symm he]
  simp_rw [hh]
  simp

open Polynomial in
theorem shift_fiber_card_le_three (a : K) :
    ((Finset.univ : Finset K).filter (fun d => shiftEval d=a)).card ≤ 3 := by
  classical
  let P : K[X] := X-C a-X^3
  have hp : P.natDegree=3 := by unfold P; compute_degree!
  have hn : P≠0 := by intro h; rw [h,natDegree_zero] at hp; omega
  rw [← hp]
  apply card_le_degree_of_subset_roots
  intro d hd
  apply (mem_roots hn).mpr
  change P.eval d=0
  rw [show P.eval d=d-a-d^3 by simp [P]]
  have he := (Finset.mem_filter.mp hd).2
  rw [shift_ternary] at he
  linear_combination he

theorem secondCorrelation_moment_bound :
    (∑ k : K, (secondCorrelation k)^2) ≤ 3*(Fintype.card K : ℤ)^2 := by
  classical
  let U (a : K) := Finset.univ.filter (fun d : K => shiftEval d=a)
  have h (a : K) : (secondFiberWeight a)^2 ≤
      3*(∑ d ∈ U a, (secondWeight d)^2) := by
    unfold secondFiberWeight
    refine (sq_sum_le_card_mul_sum_sq (s := U a) (f := secondWeight)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast shift_fiber_card_le_three a
  have hf : (∑ a : K, (secondFiberWeight a)^2) ≤ 3*(Fintype.card K : ℤ) := by
    calc
      _ ≤ ∑ a : K, 3*(∑ d ∈ U a, (secondWeight d)^2) :=
        Finset.sum_le_sum fun a _ => h a
      _ = 3*(∑ d : K, (secondWeight d)^2) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise Finset.univ shiftEval (fun d : K => (secondWeight d)^2)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by decide)
        calc
          _ ≤ ∑ _d : K, (1:ℤ) := by
            apply Finset.sum_le_sum
            intro d _
            unfold secondWeight
            rcases quadraticChar_isQuadratic K ((2*d)⁻¹) with hw | hw | hw <;> rw [hw] <;> decide
          _ = _ := by simp
  rw [secondCorrelation_moment_identity]
  have hq : (0:ℤ) ≤ (Fintype.card K : ℤ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hf hq, sq_nonneg (∑ a : K, secondFiberWeight a)]

end OddTwin.Prop69TernaryQuarticTransform
