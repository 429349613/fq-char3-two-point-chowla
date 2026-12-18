module
public import OddTwin.Core.Prop69TernaryQuarticTransform

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldMidpoint
namespace OddTwin.Prop69TernaryQuarticTransform
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [Fintype K] [DecidableEq K] in
theorem shift_zero_iff (t : K) : shiftEval t = 0 ↔ t=0 ∨ t=1 ∨ t= -1 := by
  rw [shift_ternary, show t-t^3= -(t*(t-1)*(t+1)) by ring,
    neg_eq_zero,mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  tauto

theorem sum_firstCorrelation (h₂ : ringChar K ≠ 2) :
    (∑ k : K, firstCorrelation k) = 2*(Fintype.card K : ℤ) := by
  classical
  have hrow (t : K) :
      (∑ k : K, quadraticChar K (k^2-(shiftEval t)^2)) =
      (if shiftEval t=0 then (Fintype.card K : ℤ) else 0)-1 := by
    by_cases h : shiftEval t=0
    · simp only [h,zero_pow (by decide : 2 ≠ 0),sub_zero,ite_true]
      have hf (k : K) : quadraticChar K (k^2) = 1 - if k=0 then 1 else 0 := by
        by_cases hk : k=0
        · simp [hk]
        · rw [quadraticChar_sq_one' hk,ite_eq_right hk,sub_zero]
      simp_rw [hf]
      rw [Finset.sum_sub_distrib]
      simp
    · rw [ite_eq_right h]
      simp only [sub_eq_add_neg]
      exact quadraticChar_sum_square_add h₂ (neg_ne_zero.mpr (pow_ne_zero 2 h))
  unfold firstCorrelation
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero]
  have hF : (Finset.univ.filter fun t : K => shiftEval t=0) = {0,1,-1} := by
    ext x
    simp [Finset.mem_filter,shift_zero_iff]
  rw [hF]
  have hn : (1:K) ≠ -1 := by
    intro h
    exact Ring.two_ne_zero h₂ (by linear_combination h)
  simp [hn, show (0:K) ≠ -1 by simp]
  ring

/-- Separates the exact elementary main term from the only unevaluated
correlation in the ternary ordered off-diagonal sum. -/
theorem off_diagonal_main_plus_correlation (h₂ : ringChar K ≠ 2) :
    OddTwin.Prop69FiniteFieldDiagonalMobius.offDiagonalOpenMobiusSum h₂ =
      2*(Fintype.card K : ℤ)*((Fintype.card K : ℤ)-1) +
      ∑ k : K, secondCorrelation k * firstCorrelation k := by
  classical
  rw [off_diagonal_separated h₂]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_firstCorrelation h₂]
  have hcard : (Fintype.card {d : K // d ≠ 0} : ℤ) = (Fintype.card K : ℤ)-1 := by
    have h := nonzeroScalars_count (K := K)
    rw [← Nat.card_coe_set_eq] at h
    rw [← Nat.card_eq_fintype_card]
    exact h
  rw [hcard]
  ring

open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.Prop69PositiveMarkKummerEtale
open OddTwin.Prop69FiniteFieldDiagonalMobius

/-- Literal total discrepancy in characteristic three, with exact
elementary contribution and only the completed correlation left. -/
theorem cover_minus_base_main_plus_correlation :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) =
      2*(Fintype.card K : ℤ)^2 + Fintype.card K +
      ∑ k : K, secondCorrelation k * firstCorrelation k := by
  have h₂ : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have h : (-2:K)=1 := by linear_combination -h₃
  rw [cover_minus_base_diagonal_correction h₂,off_diagonal_main_plus_correlation h₂,h,map_one]
  ring

end OddTwin.Prop69TernaryQuarticTransform
