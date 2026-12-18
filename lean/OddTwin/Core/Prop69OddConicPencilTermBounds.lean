module
public import OddTwin.Core.Prop69OddConicPencilPhase

@[expose] public section
open scoped BigOperators
namespace OddTwin.Prop69OddQuarticConicPencil

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Integer expression for the completed Gauss contribution of a pencil
parameter. The rank-zero-in-y row is omitted, and the vertical-degenerate
row has just one other square sum. -/
noncomputable def pencilContribution (x t : K) : ℤ :=
  if 1+t=0 then 0 else
  if pencilVertical x t=0 then
    (Fintype.card K : ℤ)*quadraticChar K (t*(1+t)*((pencilPhase x).eval t/(1+t)))
  else
    quadraticChar K (t*(1+t)*pencilVertical x t)*
      ((if (pencilPhase x).eval t=0 then (Fintype.card K : ℤ) else 0)-1)

theorem quadraticChar_abs_le_one (z : K) : |quadraticChar K z| ≤ 1 := by
  rcases quadraticChar_isQuadratic K z with h | h | h <;> rw [h] <;> decide

theorem pencilContribution_pointwise (x t : K) :
    |pencilContribution x t| ≤
      1+(if (pencilPhase x).eval t=0 then (Fintype.card K : ℤ) else 0)+
        (if pencilVertical x t=0 then (Fintype.card K : ℤ) else 0) := by
  let q : ℤ := Fintype.card K
  have hq : 0 ≤ q := by positivity
  have hI (p : Prop) [Decidable p] : 0 ≤ (if p then q else 0) := by split <;> first | assumption | exact le_rfl
  unfold pencilContribution
  by_cases h : 1+t=0
  · rw [ite_eq_left h,abs_zero]
    linarith [hI ((pencilPhase x).eval t=0),hI (pencilVertical x t=0)]
  · rw [ite_eq_right h]
    by_cases ht : pencilVertical x t=0
    · rw [ite_eq_left ht,ite_eq_left ht,abs_mul,abs_of_nonneg hq]
      have hm := mul_le_mul_of_nonneg_left
        (quadraticChar_abs_le_one (t*(1+t)*((pencilPhase x).eval t/(1+t)))) hq
      change q*|quadraticChar K (t*(1+t)*((pencilPhase x).eval t/(1+t)))| ≤ _
      linarith [hI ((pencilPhase x).eval t=0)]
    · rw [ite_eq_right ht,ite_eq_right ht,abs_mul,add_zero]
      let n := if (pencilPhase x).eval t=0 then q else 0
      have hn : 0 ≤ n := hI _
      have hm : |n-1| ≤ 1+n := by rw [abs_le]; omega
      exact (mul_le_mul_of_nonneg_right
        (quadraticChar_abs_le_one (t*(1+t)*pencilVertical x t))
        (abs_nonneg (n-1))).trans (by simpa only [one_mul] using hm)

theorem pencilContribution_total_bound (h₂ : (2:K)≠0) (x : K) :
    |∑ t : K, pencilContribution x t| ≤ 4*(Fintype.card K : ℤ) := by
  classical
  let q : ℤ := Fintype.card K
  let R := (Finset.univ : Finset K).filter (fun t => pencilVertical x t=0)
  let N := (Finset.univ : Finset K).filter (fun t => (pencilPhase x).eval t=0)
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    exact pencilVertical_zero_unique h₂ (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
  have hN : N.card ≤ 2 := pencilPhase_root_count h₂ x
  calc
    _ ≤ ∑ t : K, |pencilContribution x t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : K, (1+(if (pencilPhase x).eval t=0 then q else 0)+
        (if pencilVertical x t=0 then q else 0)) :=
      Finset.sum_le_sum fun t _ => pencilContribution_pointwise x t
    _ = q+(N.card : ℤ)*q+(R.card : ℤ)*q := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
        nsmul_eq_mul,Finset.card_univ,mul_one]
      rfl
    _ ≤ _ := by
      have hr : (R.card : ℤ) ≤ 1 := by exact_mod_cast hR
      have hn : (N.card : ℤ) ≤ 2 := by exact_mod_cast hN
      have hq : 0 ≤ q := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hr hq,mul_le_mul_of_nonneg_right hn hq]

end OddTwin.Prop69OddQuarticConicPencil
