module
public import OddTwin.Core.Prop69OddConicPencilLeadingGeometry
public import OddTwin.Core.Prop69OddConicPencilTermBounds

@[expose] public section
open scoped BigOperators
namespace OddTwin.Prop69OddQuarticConicPencil

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def verticalContribution (x t : K) : ℤ :=
  if pencilVertical x t=0 then pencilContribution x t else 0

omit [Fintype K] [DecidableEq K] in
theorem verticalParam_not_horizontal (h₂ : (2:K)≠0) {x : K} (hx : x≠0)
    (hp : 2*x+1≠0) : 1+verticalParam x≠0 := by
  have h4 : (4:K)≠0 := by
    rw [show (4:K)=2^2 by norm_num]
    exact pow_ne_zero 2 h₂
  have he : 1+verticalParam x=4*x/(2*x+1) := by
    unfold verticalParam
    field_simp [hp]
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero h4 hx) hp

/-- The sole vertical rank-one parameter contributes exactly q on the
complement of the three explicit excluded midpoint values. -/
theorem verticalContribution_generic (h₂ : (2:K)≠0) {x : K} (hx : x≠0)
    (hp : 2*x+1≠0) (hm : 2*x-1≠0) :
    (∑ t : K, verticalContribution x t) = Fintype.card K := by
  classical
  let T := verticalParam x
  have hT : T≠0 := div_ne_zero hm hp
  have hP : 1+T≠0 := verticalParam_not_horizontal h₂ hx hp
  have hV : pencilVertical x T=0 := verticalParam_zero x hp
  have he : pencilContribution x T = Fintype.card K := by
    rw [pencilContribution,ite_eq_right hP,ite_eq_left hV]
    have hN : (pencilPhase x).eval T=4*x^2*T := verticalParam_phase x hp
    rw [hN,show T*(1+T)*(4*x^2*T/(1+T))=(2*x*T)^2 by
      field_simp [hP]
      ring,quadraticChar_sq_one' (mul_ne_zero (mul_ne_zero h₂ hx) hT),mul_one]
  have hf (t : K) : verticalContribution x t =
      if t=T then (Fintype.card K : ℤ) else 0 := by
    by_cases ht : t=T
    · subst t
      rw [verticalContribution,ite_eq_left hV,ite_eq_left rfl,he]
    · have hv : pencilVertical x t≠0 := fun e => ht (pencilVertical_zero_unique h₂ e hV)
      rw [verticalContribution,ite_eq_right hv,ite_eq_right ht]
  simp_rw [hf]
  simp

end OddTwin.Prop69OddQuarticConicPencil
