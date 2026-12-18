module
public import OddTwin.Core.Prop69FiniteFieldQuarticDegeneration
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
open OddTwin.Prop69FiniteFieldOffDiagonalReduction

namespace OddTwin.Prop69FiniteFieldQuarticCoincidence
variable {K : Type*} [Field K]

/-- Shared roots of the two monic quadratic factors, including the
coincident-center case. The criterion is valid over any odd field. -/
theorem common_quadratic_root (h₂ : (2:K) ≠ 0) (a b c : K) :
    (∃ u : K, u^2=a ∧ (c-u)^2=b) ↔
      (c=0 ∧ a=b ∧ ∃ u : K, u^2=a) ∨
      (c≠0 ∧ (c^2+a-b)^2=4*c^2*a) := by
  constructor
  · rintro ⟨u,hu,hv⟩
    by_cases hc : c=0
    · exact Or.inl ⟨hc,by rw [← hu,← hv,hc]; ring,⟨u,hu⟩⟩
    · refine Or.inr ⟨hc,?_⟩
      have h : c^2+a-b=2*c*u := by linear_combination hv-hu
      rw [h]
      linear_combination 4*c^2*hu
  · rintro (⟨rfl,rfl,u,hu⟩ | ⟨hc,h⟩)
    · exact ⟨u,hu,by rw [← hu]; ring⟩
    · let u := (c^2+a-b)/(2*c)
      have hden := mul_ne_zero h₂ hc
      have he : u*(2*c)=c^2+a-b := div_mul_cancel₀ _ hden
      have hu : u^2=a := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hden)
        calc
          (2*c)^2*u^2 = (u*(2*c))^2 := by ring
          _ = (2*c)^2*a := by rw [he,h]; ring
      exact ⟨u,hu,by linear_combination hu-he⟩

/-- After clearing the root difference, the shared-root obstruction is
a degree-six polynomial in the first mark. -/
def coincidenceObstruction (r s : K) : K :=
  ( (3*(r+s))^2*(s-r) + 4*(shiftEval s+shiftEval r) )^2 -
    16*(3*(r+s))^2*shiftEval s*(s-r)

theorem off_common_root_nonzero_center (h₂ : (2:K) ≠ 0) {r s : K}
    (hd : r ≠ s) (hc : 3*(r+s) ≠ 0) :
    (∃ u : K, u^2 = 4*(shiftEval s/(s-r)) ∧
      (3*(r+s)-u)^2 = 4*(shiftEval r/(r-s))) ↔ coincidenceObstruction r s = 0 := by
  rw [common_quadratic_root h₂]
  simp only [hc,false_and,false_or,and_iff_right hc]
  have hn : s-r ≠ 0 := sub_ne_zero.mpr hd.symm
  have hm : r-s ≠ 0 := sub_ne_zero.mpr hd
  have hD : ((3*(r+s))^2+4*(shiftEval s/(s-r))-4*(shiftEval r/(r-s)))*(s-r) =
      (3*(r+s))^2*(s-r)+4*(shiftEval s+shiftEval r) := by
    have he := div_mul_cancel₀ (shiftEval s) hn
    have hf := div_mul_cancel₀ (shiftEval r) hm
    linear_combination 4*he+4*hf
  have hR : (4*(3*(r+s))^2*(4*(shiftEval s/(s-r))))*(s-r)^2 =
      16*(3*(r+s))^2*shiftEval s*(s-r) := by
    have he := div_mul_cancel₀ (shiftEval s) hn
    linear_combination 16*(3*(r+s))^2*(s-r)*he
  constructor
  · intro h
    unfold coincidenceObstruction
    rw [← hD,mul_pow,h,hR]
    ring
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    unfold coincidenceObstruction at h
    rw [← hD,mul_pow,← hR] at h
    exact sub_eq_zero.mp h
open Polynomial in
noncomputable def lowerCubic (s : K) : K[X] :=
  C (-9*s)*X^2 + C (9*s^2+4)*X + C (17*s^3+4*s)

open Polynomial in
noncomputable def lowerObstruction (s : K) : K[X] :=
  -(2*X^3*lowerCubic s) + (lowerCubic s)^2 -
    C (144*shiftEval s)*(X+C s)^2*(C s-X)

open Polynomial in
noncomputable def coincidencePolynomial (s : K) : K[X] := X^6 + lowerObstruction s

open Polynomial in
theorem eval_coincidencePolynomial (r s : K) :
    (coincidencePolynomial s).eval r = coincidenceObstruction r s := by
  simp [coincidencePolynomial,lowerObstruction,lowerCubic,coincidenceObstruction,shiftEval]
  ring

open Polynomial in
theorem coincidencePolynomial_natDegree (s : K) : (coincidencePolynomial s).natDegree = 6 := by
  have hlo : (lowerObstruction s).natDegree ≤ 5 := by
    unfold lowerObstruction lowerCubic
    compute_degree!
  unfold coincidencePolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using (lt_of_le_of_lt hlo (by decide : 5 < 6))

open Polynomial in
theorem common_root_partner_bound [Fintype K] [DecidableEq K] (h₂ : (2:K) ≠ 0) (s : K) :
    ((Finset.univ : Finset K).filter (fun r => r ≠ s ∧ 3*(r+s) ≠ 0 ∧ ∃ u : K,
      u^2=4*(shiftEval s/(s-r)) ∧ (3*(r+s)-u)^2=4*(shiftEval r/(r-s)))).card ≤ 6 := by
  classical
  have hdeg := coincidencePolynomial_natDegree s
  have hp : coincidencePolynomial s ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  rw [← hdeg]
  apply card_le_degree_of_subset_roots
  intro r hr
  have he : r ≠ s ∧ 3*(r+s) ≠ 0 ∧ ∃ u : K,
      u^2=4*(shiftEval s/(s-r)) ∧ (3*(r+s)-u)^2=4*(shiftEval r/(r-s)) := by
    simpa using hr
  exact (mem_roots hp).2 (by change (coincidencePolynomial s).eval r = 0; rw [eval_coincidencePolynomial]; exact
    (off_common_root_nonzero_center h₂ he.1 he.2.1).1 he.2.2)

theorem all_common_root_partner_bound [Fintype K] [DecidableEq K]
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) (s : K) :
    ((Finset.univ : Finset K).filter (fun r => r ≠ s ∧ ∃ u : K,
      u^2=4*(shiftEval s/(s-r)) ∧ (3*(r+s)-u)^2=4*(shiftEval r/(r-s)))).card ≤ 7 := by
  classical
  let S := (Finset.univ : Finset K).filter (fun r =>
    r ≠ s ∧ 3*(r+s) ≠ 0 ∧ ∃ u : K,
      u^2=4*(shiftEval s/(s-r)) ∧ (3*(r+s)-u)^2=4*(shiftEval r/(r-s)))
  have hs : S.card ≤ 6 := common_root_partner_bound h₂ s
  calc
    _ ≤ (insert (-s) S).card := by
      apply Finset.card_le_card
      intro r hr
      have h := (Finset.mem_filter.mp hr).2
      by_cases hc : 3*(r+s)=0
      · have he : r = -s := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hc).resolve_left h₃)
        exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,hc,h.2⟩))
    _ ≤ S.card+1 := Finset.card_insert_le _ _
    _ ≤ 7 := by omega

end OddTwin.Prop69FiniteFieldQuarticCoincidence
