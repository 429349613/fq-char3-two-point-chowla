module
public import OddTwin.Core.Prop69FiniteFieldQuarticPairing

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldQuarticPairing OddTwin.Prop69FiniteFieldOffDiagonalReduction
open OddTwin.Prop69FiniteFieldMidpoint

namespace OddTwin.Prop69FiniteFieldQuarticDegeneration
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem sum_char_sq_zero :
    ∑ t : K, quadraticChar K (t^2) = (Fintype.card K : ℤ)-1 := by
  have h (t : K) : quadraticChar K (t^2) = (1:ℤ) - if t=0 then 1 else 0 := by
    by_cases ht : t=0
    · simp [ht]
    · simp [ht,quadraticChar_sq_one' ht]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

/-- One square factor deletes one point from the remaining quadratic sum. -/
theorem one_square_factor (h₂ : ringChar K ≠ 2) (b c : K) :
    (∑ t : K, quadraticChar K (t^2*((c-t)^2-b))) =
      (if b=0 then (Fintype.card K : ℤ)-1 else -1) - quadraticChar K (c^2-b) := by
  classical
  let f (t : K) := quadraticChar K ((c-t)^2-b)
  have h (t : K) : quadraticChar K (t^2*((c-t)^2-b)) =
      f t - if t=0 then f 0 else 0 := by
    rw [map_mul]
    by_cases ht : t = 0
    · subst t
      simp
    · simp [f,ht,quadraticChar_sq_one' ht]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have ht : (∑ t : K, if t=0 then f 0 else 0) = f 0 := by simp
  rw [ht]
  have hsum : (∑ t : K, f t) = ∑ t : K, quadraticChar K (t^2-b) := by
    have h := Equiv.sum_comp ((Equiv.neg K).trans (Equiv.addRight c))
      (fun t : K => quadraticChar K (t^2-b))
    change (∑ x : K, quadraticChar K ((-x+c)^2-b)) = ∑ x : K, quadraticChar K (x^2-b) at h
    simpa only [f,sub_eq_add_neg,add_comm] using h
  rw [hsum]
  change (∑ t : K, quadraticChar K (t^2-b)) - quadraticChar K ((c-0)^2-b) = _
  rw [sub_zero]
  by_cases hb : b=0
  · simp only [hb,sub_zero,ite_true]
    rw [sum_char_sq_zero]
  · rw [ite_eq_right hb]
    simp_rw [sub_eq_add_neg]
    rw [quadraticChar_sum_square_add h₂ (neg_ne_zero.mpr hb)]

/-- Exact evaluation when the second mark is a root of the shift. -/
theorem pairWeight_of_shiftEval_right_zero (h₂ : ringChar K ≠ 2) (r s : K)
    (hs : shiftEval s = 0) :
    pairWeight r s =
      (if 4*(shiftEval r/(r-s))=0 then (Fintype.card K : ℤ)-1 else -1) -
        quadraticChar K ((3*(r+s))^2-4*(shiftEval r/(r-s))) := by
  unfold pairWeight
  simp only [pairedQuartic,hs,zero_div,mul_zero,sub_zero]
  exact one_square_factor h₂ _ _

theorem pairWeight_of_shiftEval_left_zero (h₂ : ringChar K ≠ 2) (r s : K)
    (hr : shiftEval r = 0) :
    pairWeight r s =
      (if 4*(shiftEval s/(s-r))=0 then (Fintype.card K : ℤ)-1 else -1) -
        quadraticChar K ((3*(r+s))^2-4*(shiftEval s/(s-r))) := by
  rw [← pairWeight_swap r s]
  simpa [add_comm] using pairWeight_of_shiftEval_right_zero h₂ s r hr

/-- Both factors square: only their one or two distinct zeros are lost. -/
theorem pairWeight_of_both_shiftEval_zero (h₂ : ringChar K ≠ 2) (r s : K)
    (hr : shiftEval r = 0) (hs : shiftEval s = 0) :
    pairWeight r s = (Fintype.card K : ℤ) -
      if 3*(r+s) = 0 then 1 else 2 := by
  rw [pairWeight_of_shiftEval_right_zero h₂ r s hs]
  simp only [hr,zero_div,mul_zero,sub_zero,ite_true]
  by_cases h : 3*(r+s) = 0
  · simp [h]
  · simp [h,quadraticChar_sq_one' h]
    omega

/-- The full family of pairs with one mark equal to zero drops to a
quadratic value and a shift-root correction, rather than a quartic sum. -/
theorem pairWeight_zero_row (h₂ : ringChar K ≠ 2) {r : K} (hr : r ≠ 0) :
    pairWeight r 0 =
      (if shiftEval r = 0 then (Fintype.card K : ℤ) else 0) - 1 -
        quadraticChar K (r^2-4) := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K)=2*2 by norm_num]
    exact mul_ne_zero (Ring.two_ne_zero h₂) (Ring.two_ne_zero h₂)
  rw [pairWeight_of_shiftEval_right_zero h₂ r 0 (by simp [shiftEval])]
  simp only [add_zero,sub_zero,mul_eq_zero,div_eq_zero_iff,h4,hr,false_or,or_false]
  have hd : (3*r)^2-4*(shiftEval r/r) = r^2-4 := by
    have he : shiftEval r/r = 2*r^2+1 := by
      apply (div_eq_iff hr).2
      unfold shiftEval
      ring
    rw [he]
    ring
  rw [hd]
  split <;> ring

/-- The whole nonzero-partner row, consisting of q−1 distinct pairs. -/
theorem zero_row_sum (h₂ : ringChar K ≠ 2) :
    (∑ r ∈ (Finset.univ.erase (0:K)), pairWeight r 0) =
       2 + quadraticChar K (-1) + (Fintype.card K : ℤ)*quadraticChar K (-2) := by
  classical
  let U := Finset.univ.erase (0:K)
  have hC : (U.card : ℤ) = (Fintype.card K : ℤ)-1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ (0:K))
    change U.card+1 = Finset.univ.card at h
    rw [Finset.card_univ] at h
    omega
  have hA : (∑ r ∈ U, quadraticChar K (r^2-4)) = -1-quadraticChar K (-1) := by
    have h4 : -(4:K) ≠ 0 := neg_ne_zero.mpr (by
      rw [show (4:K)=2*2 by norm_num]
      exact mul_ne_zero (Ring.two_ne_zero h₂) (Ring.two_ne_zero h₂))
    have h := Finset.sum_erase_add Finset.univ
      (fun r : K => quadraticChar K (r^2-4)) (Finset.mem_univ (0:K))
    simp only [zero_pow (by decide : 2 ≠ 0),zero_sub] at h
    have he : quadraticChar K (-4) = quadraticChar K (-1) := by
      rw [show (-4:K) = (-1)*2^2 by norm_num,map_mul,
        quadraticChar_sq_one' (Ring.two_ne_zero h₂),mul_one]
    have hq := quadraticChar_sum_square_add h₂ h4
    simp only [← sub_eq_add_neg] at hq
    change (∑ r ∈ U, quadraticChar K (r^2-4)) + quadraticChar K (-4) =
      ∑ r : K, quadraticChar K (r^2-4) at h
    rw [he,hq] at h
    omega
  have hB : (∑ r ∈ U, if shiftEval r=0 then (1:ℤ) else 0) =
      1+quadraticChar K (-2) := by
    let f (r : K) : ℤ := if shiftEval r=0 then 1 else 0
    have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0:K))
    have h0 : f 0 = 1 := by simp [f,shiftEval]
    have hf : (∑ r : K,f r) = 2+quadraticChar K (-2) := by
      unfold f
      rw [Finset.sum_boole]
      have he : Finset.univ.filter (fun r : K => shiftEval r=0) =
          (OddTwin.Prop69FiniteFieldPositiveFactors.shiftRoots K).toFinset := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_toFinset]
        change shiftEval r=0 ↔ (OddTwin.Prop69Specialization.counterexampleShift K).eval r=0
        rw [OddTwin.Prop69FiniteFieldPositiveFactors.counterexampleShift_eval]
        unfold shiftEval
        ring_nf
      rw [he,← Set.ncard_eq_toFinset_card',
        OddTwin.Prop69FiniteFieldPositiveFactors.shiftRoots_count h₂]
    change (∑ r ∈ U, if shiftEval r=0 then (1:ℤ) else 0) + f 0 = ∑ r : K,f r at h
    rw [h0,hf] at h
    omega
  change (∑ r ∈ U, pairWeight r 0) = _
  have he : (∑ r ∈ U, pairWeight r 0) =
      ∑ r ∈ U, ((Fintype.card K : ℤ)*(if shiftEval r=0 then 1 else 0) - 1 -
        quadraticChar K (r^2-4)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [pairWeight_zero_row h₂ (Finset.ne_of_mem_erase hr)]
    split <;> simp
  rw [he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hB,hA,
    Finset.sum_const,nsmul_eq_mul,hC,mul_one]
  ring

end OddTwin.Prop69FiniteFieldQuarticDegeneration
