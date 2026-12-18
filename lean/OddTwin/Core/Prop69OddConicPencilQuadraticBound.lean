module
public import OddTwin.Core.Prop69OddConicGaussRows

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldDiagonalMobius OddTwin.Prop69FiniteFieldSignedCoordinateSum
open OddTwin.Prop69PositiveMarkKummerEtale
namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem conicRow_abs_le (x w : K) : |conicRow x w| ≤ (Fintype.card K : ℤ) := by
  unfold conicRow
  calc
    _ ≤ ∑ y : K, |quadraticChar K (conicPlus x y w*conicMinus x y w)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : K, (1:ℤ) := Finset.sum_le_sum fun _ _ => quadraticChar_abs_le_one _
    _ = _ := by simp

noncomputable def restrictedConicRow (x : K) : ℤ :=
  ∑ w : {w : K // w≠0}, conicRow x w.val

theorem completedConicRow_boundary (x : K) :
    restrictedConicRow x = completedConicRow x-conicRow x 0 := by
  classical
  unfold completedConicRow restrictedConicRow
  rw [Finset.sum_comm]
  change (∑ w : {w : K // w≠0}, conicRow x w.val)= (∑ w : K, conicRow x w)-conicRow x 0
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : K => w≠0))
    (by simp) (conicRow x)]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : K => w=0) (conicRow x)
  simp only [Finset.sum_filter,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [Finset.sum_filter]
  linarith

theorem restrictedConicRow_nonzero_bound (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3)
    {x : K} (hx : x ≠ 0) : |restrictedConicRow x| ≤ 5*(Fintype.card K : ℤ) := by
  rw [completedConicRow_boundary,completedConicRow_exact h₂ h₃ hx]
  have h := abs_sub_le (∑ t : K, pencilContribution x t) (0:ℤ) (conicRow x 0)
  rw [sub_zero,zero_sub,abs_neg] at h
  have h₁ := pencilContribution_total_bound (Ring.two_ne_zero h₂) x
  have h₂' := conicRow_abs_le x 0
  exact h.trans (by linarith)

theorem restrictedConicRow_trivial_bound (x : K) :
    |restrictedConicRow x| ≤ (Fintype.card K : ℤ)^2 := by
  unfold restrictedConicRow
  calc
    _ ≤ ∑ w : {w : K // w≠0}, |conicRow x w.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : {w : K // w≠0}, (Fintype.card K : ℤ) :=
      Finset.sum_le_sum fun w _ => conicRow_abs_le x w.val
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,pow_two]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem off_diagonal_conic_quadratic_bound (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    |offDiagonalOpenMobiusSum (K := K) h₂| ≤
      6*(Fintype.card K : ℤ)^2-5*(Fintype.card K : ℤ) := by
  classical
  let q : ℤ := Fintype.card K
  rw [off_diagonal_conicPencil h₂]
  change |∑ x : K, restrictedConicRow x| ≤ _
  calc
    _ ≤ ∑ x : K, |restrictedConicRow x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : K, (5*q+(if x=0 then q^2-5*q else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x=0
      · rw [ite_eq_left hx,add_sub_cancel]
        exact restrictedConicRow_trivial_bound x
      · rw [ite_eq_right hx,add_zero]
        exact restrictedConicRow_nonzero_bound h₂ h₃ hx
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      change q*(5*q)+(q^2-5*q) = _
      ring

/-- Actual affine cover-minus-base discrepancy over odd finite fields of
characteristic other than three, with a uniform quadratic bound. -/
theorem cover_minus_base_odd_quadratic_bound (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    |(Nat.card (TotalCoverPoints K) : ℤ)-(Nat.card (OpenHom K K) : ℤ)| ≤
      6*(Fintype.card K : ℤ)^2 := by
  let q : ℤ := Fintype.card K
  have hq : (0:ℤ) ≤ q := by positivity
  have hd : |q*quadraticChar K (-2)*(2+quadraticChar K (-2))| ≤ 3*q := by
    rcases quadraticChar_isQuadratic K (-2) with h | h | h <;>
      rw [h,abs_le] <;> constructor <;> linarith
  rw [cover_minus_base_diagonal_correction h₂]
  exact (abs_add_le ..).trans (by linarith [off_diagonal_conic_quadratic_bound h₂ h₃])

end OddTwin.Prop69OddQuarticConicPencil
