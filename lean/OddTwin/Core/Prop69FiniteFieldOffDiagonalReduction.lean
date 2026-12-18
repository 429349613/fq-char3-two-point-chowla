module
public import OddTwin.Core.Prop69FiniteFieldDiagonalMobius

@[expose] public section
open scoped BigOperators Matrix
open Set Polynomial UniqueFactorizationMonoid
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldPositiveFactors
open OddTwin.Prop69FiniteFieldPositiveCount OddTwin.Prop69Specialization
open OddTwin.Prop69FiniteFieldDiagonalMobius OddTwin.Prop69FiniteFieldSignedMobius

namespace OddTwin.Prop69FiniteFieldOffDiagonalReduction

variable {K : Type*} [Field K]

def shiftEval (s : K) : K := 2*s^3+s

def offCoords (r s a : K) : Coords K :=
  let b := shiftEval s/(s-r)-s^2-a*s
  let c := r+s-a
  let d := 1+r*a+s*c-b
  ![r,s,a,b,c,d]

theorem offCoords_rel {r s a : K} (h : r ≠ s) :
    rel2 (offCoords r s a) = 0 ∧ rel1 (offCoords r s a) = 0 ∧
      rel0 (offCoords r s a) = 0 := by
  have he := div_mul_cancel₀ (shiftEval s) (sub_ne_zero.mpr h.symm)
  refine ⟨?_,?_,?_⟩
  · simp [offCoords,rel2]
  · simp [offCoords,rel1]; ring
  · simp [offCoords,rel0]
    unfold shiftEval at *
    linear_combination he

abbrev RawOff (K : Type*) [Field K] := {x : RawPoints K // x.val 0 ≠ x.val 1}

def rawOffEquiv : (distinctMarks K × K) ≃ RawOff K where
  toFun p := ⟨⟨offCoords p.1.val.1 p.1.val.2 p.2,offCoords_rel p.1.property⟩,p.1.property⟩
  invFun x := (⟨(x.val.val 0,x.val.val 1),x.property⟩,x.val.val 2)
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨h2,h1,h0⟩ := x.val.property
    unfold rel2 at h2
    unfold rel1 at h1
    unfold rel0 at h0
    have hne : x.val.val 1-x.val.val 0 ≠ 0 := sub_ne_zero.mpr x.property.symm
    have hv : shiftEval (x.val.val 1)/(x.val.val 1-x.val.val 0) =
        x.val.val 1^2+x.val.val 2*x.val.val 1+x.val.val 3 := by
      apply (div_eq_iff hne).mpr
      unfold shiftEval
      linear_combination -(x.val.val 1)^2*h2 - x.val.val 1*h1 - h0
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change offCoords (x.val.val 0) (x.val.val 1) (x.val.val 2) i = x.val.val i
    fin_cases i <;> simp [offCoords,hv]
    · ring
    · linear_combination -h2
    · linear_combination -h1-x.val.val 1*h2

def pairedQuartic (r s u : K) : K :=
  (u^2-4*(shiftEval s/(s-r)))*((3*(r+s)-u)^2-4*(shiftEval r/(r-s)))

theorem offCoords_discr {r s a : K} (h : r ≠ s) :
    discr (offCoords r s a) = pairedQuartic r s (a+2*s) := by
  have h₁ := div_mul_cancel₀ (shiftEval s) (sub_ne_zero.mpr h.symm)
  have h₂ := div_mul_cancel₀ (shiftEval r) (sub_ne_zero.mpr h)
  have hq : shiftEval r/(r-s) =
      r^2+(r+s-a)*r+(1+r*a+s*(r+s-a)-(shiftEval s/(s-r)-s^2-a*s)) := by
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold shiftEval at *
    linear_combination -h₁
  unfold pairedQuartic
  rw [hq]
  change (a^2-4*(shiftEval s/(s-r)-s^2-a*s))*
    ((r+s-a)^2-4*(1+r*a+s*(r+s-a)-(shiftEval s/(s-r)-s^2-a*s))) = _
  ring

private abbrev RetainedRawOff (K : Type*) [Field K] :=
  {x : RawOff K // IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val)}

private def retainedOffEquiv : OpenOffDiagonal K ≃ RetainedRawOff K where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [DecidableEq K]

/-- Explicit quartic-character pairing on the actual distinct-mark stratum. -/
theorem off_diagonal_quartic_sum (h₂ : ringChar K ≠ 2) :
    offDiagonalOpenMobiusSum h₂ =
      let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
      ∑ p : distinctMarks K, ∑ u : K, quadraticChar K (pairedQuartic p.val.1 p.val.2 u) := by
  classical
  let _ : Fintype (OpenOffDiagonal K) := Fintype.ofFinite _
  let _ : Fintype (RawOff K) := Fintype.ofFinite _
  let _ : Fintype (RetainedRawOff K) := Fintype.ofFinite _
  let f (x : RawOff K) := quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val)
  have hs : (∑ x : RetainedRawOff K,f x.val) = ∑ x : RawOff K,f x := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter (fun x : RawOff K =>
        IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val))) (by simp)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hd : ¬IsUnit (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val) := by
      simpa using hx
    change quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val) = 0
    rw [isUnit_iff_ne_zero,not_not] at hd
    rw [hd,quadraticChar_zero]
  unfold offDiagonalOpenMobiusSum
  calc
    _ = ∑ x : OpenOffDiagonal K, f (retainedOffEquiv x).val := by
      apply Finset.sum_congr rfl
      intro x _
      exact (coordinateSign_eq_cofactor_moebius h₂ x.val).symm
    _ = ∑ x : RetainedRawOff K, f x.val :=
      (retainedOffEquiv (K := K)).sum_comp (fun x => f x.val)
    _ = ∑ x : RawOff K, f x := hs
    _ = _ := by
      let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
      rw [← (rawOffEquiv (K := K)).sum_comp f, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ a : K, quadraticChar K
            (pairedQuartic p.val.1 p.val.2 (a+2*p.val.2)) := by
          apply Finset.sum_congr rfl
          intro a _
          exact congrArg (quadraticChar K) (offCoords_discr p.property)
        _ = _ := Equiv.sum_comp (Equiv.addRight (2*p.val.2))
          (fun u => quadraticChar K (pairedQuartic p.val.1 p.val.2 u))

end OddTwin.Prop69FiniteFieldOffDiagonalReduction
