module
public import OddTwin.Core.Prop69TernaryShiftTrace
public import OddTwin.Core.Prop69FiniteFieldCoordinateScissor

@[expose] public section
open Set Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization
open OddTwin.Prop69FiniteFieldPositiveCount OddTwin.Prop69FiniteFieldCubicCount
open OddTwin.Prop69FiniteFieldPositiveFactors
open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldCoordinateScissor
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69TernaryQuarticTransform
open OddTwin.Prop69PositiveMarkKummerEtale

namespace OddTwin.Prop69TernaryCubicBaseCount
variable {K : Type*} [Field K]

/-- Forget the unique rejected marks, retaining the actual polynomial
incidence rather than testing a discriminant over any extension. -/
noncomputable def bothBadMarksIncidence :
    (badLeftMarks K ∩ badRightMarks K : Set (MarkedCoeff K)) ≃
      RepeatedCubicIncidence (counterexampleShift K) := by
  let f (m : (badLeftMarks K ∩ badRightMarks K : Set (MarkedCoeff K))) :
      RepeatedCubicIncidence (counterexampleShift K) :=
    ⟨monicPoly K m.val.1,monicPoly_monicOfDegree _,
      cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift (monicPoly_monicOfDegree _),
      badRoot_repeated m.property.1.2,badRoot_repeated m.property.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    have hp : monicPoly K p.val.1 = monicPoly K q.val.1 := congrArg Subtype.val e
    have he : p.val.1=q.val.1 := by
      simpa only [coeffs_monicPoly] using congrArg (coeffs K) hp
    have hl : badRoot (monicPoly K p.val.1) q.val.2.1 := he.symm ▸ q.property.1.2
    have hr : badRoot (counterexampleShift K - monicPoly K p.val.1) q.val.2.2 :=
      he.symm ▸ q.property.2.2
    exact Subtype.ext (Prod.ext he
      (Prod.ext (badRoot_unique p.property.1.2 hl) (badRoot_unique p.property.2.2 hr)))
  · intro F
    let z := coeffs K F.val
    have hz : monicPoly K z=F.val := monicPoly_coeffs F.property.1
    obtain ⟨r,hr⟩ := repeated_has_badRoot (monicPoly_monicOfDegree z)
      (hz.symm ▸ F.property.2.2.1)
    obtain ⟨s,hs⟩ := repeated_has_badRoot
      (cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift (monicPoly_monicOfDegree z))
      (show ∃ r : K, RepeatedRootAt (counterexampleShift K-monicPoly K z) r by
        rw [hz]; exact F.property.2.2.2)
    have hm : (z,r,s) ∈ rawMarks K := ⟨badRoot_isRoot hr,badRoot_isRoot hs⟩
    exact ⟨⟨(z,r,s),⟨hm,hr⟩,⟨hm,hs⟩⟩,Subtype.ext hz⟩

variable [CharP K 3]

theorem ringChar_ternary_ne_two : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide

theorem ternary_midpoint_iff (z : K × K) :
    z ∈ midpointIncidence K ↔ shiftEval z.1=0 ∧ z.2≠0 := by
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have h₆ : (6:K)=0 := by linear_combination 2*h₃
  have h₂ : (2:K)= -1 := by linear_combination h₃
  have he : 2*z.1^2+1-6*z.2^2=0 ↔ z.1^2=1 := by
    rw [h₆,h₂,zero_mul,sub_zero,neg_mul,one_mul,neg_add_eq_sub,sub_eq_zero,eq_comm]
  have hs : z.1^2=1 ↔ z.1=1 ∨ z.1= -1 := by
    rw [← sub_eq_zero,show z.1^2-1=(z.1-1)*(z.1+1) by ring,mul_eq_zero,
      sub_eq_zero,add_eq_zero_iff_eq_neg]
  change (z.1=0 ∧ z.2≠0) ∨ (2*z.1^2+1-6*z.2^2=0 ∧ z.2≠0) ↔ _
  rw [he,hs,shift_zero_iff]
  tauto

def ternaryMidpointEquiv :
    midpointIncidence K ≃ ({x : K // shiftEval x=0} × nonzeroScalars K) where
  toFun z := (⟨z.val.1,((ternary_midpoint_iff z.val).mp z.property).1⟩,
    ⟨z.val.2,((ternary_midpoint_iff z.val).mp z.property).2⟩)
  invFun z := ⟨(z.1.val,z.2.val),(ternary_midpoint_iff _).mpr ⟨z.1.property,z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem bothCoordinate_count_ternary :
    ((leftCoordinateDefect K ∩ rightCoordinateDefect K : Set (RawPoints K)).ncard : ℤ) =
      3*((Fintype.card K : ℤ)-1) := by
  have h₂ : (2:K)≠0 := Ring.two_ne_zero ringChar_ternary_ne_two
  rw [← Nat.card_coe_set_eq,Nat.card_congr (bothCoordinateMarks h₂),
    Nat.card_congr (bothBadMarksIncidence (K := K)),
    ← Nat.card_congr (counterexampleIncidenceEquiv (K := K)),
    ← Nat.card_congr (midpointProjectionEquiv h₂),Nat.card_congr ternaryMidpointEquiv,
    Nat.card_prod,Nat.cast_mul]
  have hk : Nat.card {x : K // shiftEval x=0} = 3 := shiftHom_kernel_card
  rw [hk,Nat.cast_ofNat,Nat.card_coe_set_eq,nonzeroScalars_count]

theorem openCoordinate_count_ternary :
    (Nat.card (OpenPoints K) : ℤ) =
      (Fintype.card K : ℤ)^3-(Fintype.card K : ℤ)-3 := by
  classical
  let B := leftCoordinateDefect K ∪ rightCoordinateDefect K
  let e : OpenPoints K ≃ (Bᶜ : Set (RawPoints K)) :=
    Equiv.subtypeEquivRight (fun x => by
      rw [isUnit_iff_ne_zero,OddTwin.Prop69PositiveMarkKummerEtale.discr,mul_ne_zero_iff]
      exact not_or.symm)
  have hB := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_union_add_ncard_inter
    (leftCoordinateDefect K) (rightCoordinateDefect K))
  rw [Nat.cast_add,Nat.cast_add,leftCoordinate_count ringChar_ternary_ne_two,
    rightCoordinate_count ringChar_ternary_ne_two,bothCoordinate_count_ternary] at hB
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_compl_add_ncard B)
  rw [Nat.cast_add,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,← Nat.card_congr e,
    rawCoordinate_count ringChar_ternary_ne_two] at h
  rw [Nat.card_coe_set_eq] at h
  change _+(B.ncard : ℤ) = _ at h
  change (B.ncard : ℤ)+_ = _ at hB
  have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
  have hχ : quadraticChar K (-2)=1 := by
    rw [show (-2:K)=1 by linear_combination -h₃,map_one]
  rw [hχ] at h hB
  linear_combination h-hB

theorem openAlgebraHom_count_ternary :
    (Nat.card (OpenHom K K) : ℤ) =
      (Fintype.card K : ℤ)^3-(Fintype.card K : ℤ)-3 := by
  rw [Nat.card_congr (openPointsEquiv (K := K) (A := K))]
  exact openCoordinate_count_ternary

end OddTwin.Prop69TernaryCubicBaseCount
