module
public import OddTwin.Core.Prop69FiniteFieldSignedMobius
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The contribution of the literal equal-mark stratum. The
complementary, distinct-mark character sum is not evaluated. -/

@[expose] public section
open scoped BigOperators Matrix
open Set Polynomial UniqueFactorizationMonoid
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldPositiveFactors
open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69Specialization
open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.Prop69FiniteFieldSignedMobius

namespace OddTwin.Prop69FiniteFieldDiagonalMobius

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev RawDiagonal (K : Type*) [Field K] := {x : RawPoints K | x.val 0 = x.val 1}

def diagCoords (t a b : K) : Coords K := ![t,t,a,b,2*t-a,1+2*t^2-b]

noncomputable def rawDiagonalEquiv : (shiftRoots K × K × K) ≃ RawDiagonal K where
  toFun p := ⟨⟨diagCoords p.1.val p.2.1 p.2.2,by
    have h := p.1.property
    change (counterexampleShift K).eval p.1.val = 0 at h
    rw [counterexampleShift_eval] at h
    refine ⟨?_,?_,?_⟩ <;> simp [diagCoords,rel2,rel1,rel0]
    · ring
    · ring
    · linear_combination -h⟩,rfl⟩
  invFun x := (⟨x.val.val 0,by
      change (counterexampleShift K).eval (x.val.val 0)=0
      obtain ⟨h₂,h₁,h₀⟩ := x.val.property
      have hr : x.val.val 0 = x.val.val 1 := x.property
      unfold rel2 at h₂
      unfold rel1 at h₁
      unfold rel0 at h₀
      rw [← hr] at h₂ h₁ h₀
      rw [counterexampleShift_eval]
      linear_combination (-x.val.val 0^2)*h₂ - x.val.val 0*h₁ - h₀⟩,
    x.val.val 2,x.val.val 3)
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    obtain ⟨h₂,h₁,_⟩ := x.val.property
    have hr : x.val.val 0 = x.val.val 1 := x.property
    unfold rel2 at h₂
    unfold rel1 at h₁
    rw [← hr] at h₂ h₁
    change diagCoords (x.val.val 0) (x.val.val 2) (x.val.val 3) i = x.val.val i
    fin_cases i <;> simp [diagCoords]
    · exact hr
    · linear_combination -h₂
    · linear_combination -h₁-x.val.val 0*h₂

private theorem char_square_sum : ∑ t : K, quadraticChar K (t^2) = (Fintype.card K : ℤ)-1 := by
  have h (t : K) : quadraticChar K (t^2) = (1:ℤ) - if t=0 then 1 else 0 := by
    by_cases ht : t=0
    · simp [ht]
    · simp [ht,quadraticChar_sq_one' ht]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

/-- Exact convolution of the two quadratic characters along an affine line. -/
theorem discriminantLineCharacter (h₂ : ringChar K ≠ 2) (s : K) :
    (∑ z : K, quadraticChar K (z*(s-z))) =
      quadraticChar K (-1) * ((if s=0 then (Fintype.card K : ℤ) else 0)-1) := by
  let e : K ≃ K := Equiv.subRight (s/2)
  have h (z : K) : z*(s-z) = -1*((e z)^2 + -((s/2)^2)) := by
    change z*(s-z) = -1*((z-s/2)^2 + -((s/2)^2))
    field_simp [Ring.two_ne_zero h₂]
    ring
  simp_rw [h,map_mul]
  rw [← Finset.mul_sum, e.sum_comp (fun z => quadraticChar K (z^2 + -((s/2)^2)))]
  by_cases hz : s=0
  · rw [ite_eq_left hz,hz]
    simp only [zero_div,zero_pow (by decide : 2 ≠ 0),neg_zero,add_zero]
    rw [char_square_sum]
  · rw [ite_eq_right hz,quadraticChar_sum_square_add h₂
      (by
        have hn : s/2 ≠ 0 := div_ne_zero hz (Ring.two_ne_zero h₂)
        exact neg_ne_zero.mpr (pow_ne_zero _ hn))]
    simp only [zero_sub]

private def sDiag (t a : K) : K := 2*(a-t)^2-6*t^2-4

omit [Fintype K] [DecidableEq K] in
private theorem diag_discr (t a b : K) :
    OddTwin.Prop69PositiveMarkKummerEtale.discr (diagCoords t a b) =
      (a^2-4*b)*(sDiag t a-(a^2-4*b)) := by
  change (a^2-4*b)*((2*t-a)^2-4*(1+2*t^2-b)) =
    (a^2-4*b)*(sDiag t a-(a^2-4*b))
  unfold sDiag
  ring

private def discrAffine (h₂ : ringChar K ≠ 2) (a : K) : K ≃ K where
  toFun b := a^2-4*b
  invFun z := (a^2-z)/4
  left_inv b := by
    have h4 : (4:K) ≠ 0 := by
      rw [show (4:K)=2*2 by norm_num]
      exact mul_ne_zero (Ring.two_ne_zero h₂) (Ring.two_ne_zero h₂)
    field_simp
    ring
  right_inv z := by
    have h4 : (4:K) ≠ 0 := by
      rw [show (4:K)=2*2 by norm_num]
      exact mul_ne_zero (Ring.two_ne_zero h₂) (Ring.two_ne_zero h₂)
    field_simp
    ring

private theorem diag_second_sum (h₂ : ringChar K ≠ 2) (t a : K) :
    (∑ b : K, quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr (diagCoords t a b))) =
      quadraticChar K (-1) * ((if sDiag t a=0 then (Fintype.card K : ℤ) else 0)-1) := by
  simp_rw [diag_discr]
  change (∑ b : K, (fun z : K => quadraticChar K (z*(sDiag t a-z)))
    (discrAffine h₂ a b)) = _
  exact ((discrAffine h₂ a).sum_comp
    (fun z : K => quadraticChar K (z*(sDiag t a-z)))).trans
      (discriminantLineCharacter h₂ (sDiag t a))

private def diagZeroEquiv (h₂ : ringChar K ≠ 2) (t : K) :
    {a : K // sDiag t a = 0} ≃ squareRoots K (3*t^2+2) :=
  (Equiv.subRight t).subtypeEquiv (fun a => by
    change 2*(a-t)^2-6*t^2-4=0 ↔ (a-t)^2=3*t^2+2
    constructor
    · intro h
      apply mul_left_cancel₀ (Ring.two_ne_zero h₂)
      linear_combination h
    · intro h
      linear_combination 2*h)

private theorem diag_zero_sum (h₂ : ringChar K ≠ 2) (t : K) :
    (∑ a : K, (if sDiag t a=0 then (1:ℤ) else 0)) = 1+quadraticChar K (3*t^2+2) := by
  rw [Finset.sum_boole]
  have hF : Finset.univ.filter (fun a : K => sDiag t a=0) = ({a : K | sDiag t a=0} : Set K).toFinset := by
    ext a
    simp
  rw [hF,← Set.ncard_eq_toFinset_card',← Nat.card_coe_set_eq]
  change (Nat.card {a : K // sDiag t a=0} : ℤ) = _
  rw [Nat.card_congr (diagZeroEquiv h₂ t),Nat.card_coe_set_eq,squareRoots_count h₂,add_comm]

private theorem diag_fiber_sum (h₂ : ringChar K ≠ 2) (t : K) :
    (∑ a : K, ∑ b : K,
      quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr (diagCoords t a b))) =
      quadraticChar K (-1) * (Fintype.card K : ℤ) * quadraticChar K (3*t^2+2) := by
  simp_rw [diag_second_sum h₂]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  have h (a : K) : (if sDiag t a=0 then (Fintype.card K : ℤ) else 0) =
      (Fintype.card K : ℤ)*(if sDiag t a=0 then 1 else 0) := by
    split <;> simp
  simp_rw [h]
  rw [← Finset.mul_sum,diag_zero_sum h₂]
  simp
  ring

private theorem root_parameter_char (h₂ : ringChar K ≠ 2) (t : shiftRoots K) :
    quadraticChar K (3*t.val^2+2) = quadraticChar K 2 := by
  have h := t.property
  change (counterexampleShift K).eval t.val=0 at h
  rw [counterexampleShift_eval,mul_eq_zero] at h
  rcases h with h | h
  · simp [h]
  · have he : (3*t.val^2+2 : K)=2*(1/2)^2 := by
      field_simp [Ring.two_ne_zero h₂]
      linear_combination 3*h
    rw [he,map_mul,quadraticChar_sq_one' (div_ne_zero one_ne_zero (Ring.two_ne_zero h₂)),mul_one]

noncomputable def diagonalRawSignedSum (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  let _ : Fintype (RawDiagonal K) := Fintype.ofFinite _
  ∑ x : RawDiagonal K, quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val)

/-- Actual contribution of the equal-mark raw stratum. Vanishing
discriminants contribute zero automatically. -/
theorem diagonal_raw_character_sum (h₂ : ringChar K ≠ 2) :
    diagonalRawSignedSum K =
      (Fintype.card K : ℤ)*quadraticChar K (-2)*(2+quadraticChar K (-2)) := by
  unfold diagonalRawSignedSum
  let _ : Fintype (RawDiagonal K) := Fintype.ofFinite _
  let _ : Fintype (shiftRoots K) := Fintype.ofFinite _
  rw [← (rawDiagonalEquiv (K := K)).sum_comp
    (fun x => quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val))]
  change (∑ p : shiftRoots K × K × K,
    quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr (diagCoords p.1.val p.2.1 p.2.2))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,diag_fiber_sum h₂,root_parameter_char h₂]
  have hR : (Fintype.card (shiftRoots K) : ℤ) = 2+quadraticChar K (-2) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,shiftRoots_count h₂]
  have he : quadraticChar K (-1)*quadraticChar K 2 = quadraticChar K (-2) := by
    rw [← map_mul]
    norm_num
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hR]
  calc
    _ = (Fintype.card K : ℤ) * (quadraticChar K (-1)*quadraticChar K 2) *
        (2+quadraticChar K (-2)) := by ring
    _ = _ := by rw [he]

abbrev OpenDiagonal (K : Type*) [Field K] :=
  {x : OpenPoints K // x.val.val 0 = x.val.val 1}

abbrev OpenOffDiagonal (K : Type*) [Field K] :=
  {x : OpenPoints K // x.val.val 0 ≠ x.val.val 1}

omit [Fintype K] [DecidableEq K] in
/-- The coordinate diagonal is exactly equality of the two original
monic linear factors, not an auxiliary locus. -/
theorem diagonal_iff_linear_factors_equal (h₂ : (2:K) ≠ 0) (x : OpenPoints K) :
    x.val.val 0 = x.val.val 1 ↔
      (literalPointEquiv h₂ x).val.1.1 = (literalPointEquiv h₂ x).val.1.2 := by
  change x.val.val 0 = x.val.val 1 ↔ X - C (x.val.val 0) = X - C (x.val.val 1)
  constructor
  · intro h; rw [h]
  · intro h
    have h₀ := congrArg (fun p : K[X] => p.coeff 0) h
    simpa using h₀

private abbrev RetainedRawDiagonal (K : Type*) [Field K] :=
  {x : RawDiagonal K // IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val)}

private def retainedDiagEquiv : OpenDiagonal K ≃ RetainedRawDiagonal K where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equal-mark contribution of the literal cofactor Möbius weights. -/
noncomputable def diagonalOpenMobiusSum (h₂ : ringChar K ≠ 2) : ℤ :=
  let _ : Fintype (OpenDiagonal K) := Fintype.ofFinite _
  ∑ x : OpenDiagonal K,
    moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x.val).val.2.1) *
      moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x.val).val.2.2)

theorem diagonal_open_moebius_count (h₂ : ringChar K ≠ 2) :
    diagonalOpenMobiusSum h₂ =
      (Fintype.card K : ℤ)*quadraticChar K (-2)*(2+quadraticChar K (-2)) := by
  classical
  let _ : Fintype (OpenDiagonal K) := Fintype.ofFinite _
  let _ : Fintype (RawDiagonal K) := Fintype.ofFinite _
  let _ : Fintype (RetainedRawDiagonal K) := Fintype.ofFinite _
  let f (x : RawDiagonal K) := quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val)
  have hs : (∑ x : RetainedRawDiagonal K,f x.val) = ∑ x : RawDiagonal K,f x := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter (fun x : RawDiagonal K =>
        IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val))) (by simp)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hd : ¬IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val) := by
      simpa using hx
    change quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val) = 0
    rw [isUnit_iff_ne_zero,not_not] at hd
    rw [hd,quadraticChar_zero]
  unfold diagonalOpenMobiusSum
  calc
    _ = ∑ x : OpenDiagonal K, f (retainedDiagEquiv x).val := by
      apply Finset.sum_congr rfl
      intro x _
      exact (coordinateSign_eq_cofactor_moebius h₂ x.val).symm
    _ = ∑ x : RetainedRawDiagonal K, f x.val :=
      (retainedDiagEquiv (K := K)).sum_comp (fun x => f x.val)
    _ = ∑ x : RawDiagonal K, f x := hs
    _ = _ := diagonal_raw_character_sum h₂

/-- The genuinely distinct-mark Möbius sum; no evaluation is asserted. -/
noncomputable def offDiagonalOpenMobiusSum (h₂ : ringChar K ≠ 2) : ℤ :=
  let _ : Fintype (OpenOffDiagonal K) := Fintype.ofFinite _
  ∑ x : OpenOffDiagonal K,
    moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x.val).val.2.1) *
      moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x.val).val.2.2)

theorem signed_sum_diagonal_add_off (h₂ : ringChar K ≠ 2) :
    coordinateSignedSum K =
      diagonalOpenMobiusSum h₂ + offDiagonalOpenMobiusSum h₂ := by
  classical
  unfold coordinateSignedSum diagonalOpenMobiusSum offDiagonalOpenMobiusSum
  let _ : Fintype (OpenPoints K) := Fintype.ofFinite _
  let _ : Fintype (OpenDiagonal K) := Fintype.ofFinite _
  let _ : Fintype (OpenOffDiagonal K) := Fintype.ofFinite _
  let g (x : OpenPoints K) := moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x).val.2.1) *
      moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x).val.2.2)
  change _ = (∑ x : OpenDiagonal K,g x.val) + ∑ x : OpenOffDiagonal K,g x.val
  calc
    _ = ∑ x : OpenPoints K,g x := by
      exact Finset.sum_congr rfl (fun x _ => coordinateSign_eq_cofactor_moebius h₂ x)
    _ = _ := by
      rw [← Finset.sum_subtype
        (Finset.univ.filter (fun x : OpenPoints K => x.val.val 0 = x.val.val 1)) (by simp),
        ← Finset.sum_subtype
          (Finset.univ.filter (fun x : OpenPoints K => x.val.val 0 ≠ x.val.val 1)) (by simp)]
      exact (Finset.sum_filter_add_sum_filter_not _ (fun x : OpenPoints K =>
        x.val.val 0 = x.val.val 1) g).symm

theorem cover_minus_base_diagonal_correction (h₂ : ringChar K ≠ 2) :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) =
      (Fintype.card K : ℤ)*quadraticChar K (-2)*(2+quadraticChar K (-2)) +
        offDiagonalOpenMobiusSum h₂ := by
  rw [cover_minus_base_signed h₂,signed_sum_diagonal_add_off h₂,diagonal_open_moebius_count h₂]

end OddTwin.Prop69FiniteFieldDiagonalMobius
