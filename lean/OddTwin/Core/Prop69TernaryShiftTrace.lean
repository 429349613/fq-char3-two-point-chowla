module
public import OddTwin.Core.Prop69TernaryQuarticUnweighted
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.Index

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction
namespace OddTwin.Prop69TernaryQuarticTransform

variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable abbrev ternaryTrace : K →ₗ[ZMod 3] ZMod 3 := Algebra.trace (ZMod 3) K

omit [Fintype K] [Algebra (ZMod 3) K] in
def shiftHom : K →+ K where
  toFun := shiftEval
  map_zero' := by simp [shiftEval]
  map_add' := shift_add

theorem trace_shift_zero (x : K) : ternaryTrace (shiftEval x) = 0 := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card] at h
  rw [shift_ternary,map_sub,h,sub_self]

omit [Algebra (ZMod 3) K] in
theorem shiftHom_kernel_card : Nat.card (shiftHom (K := K)).ker = 3 := by
  classical
  let S : Set K := {x | shiftEval x=0}
  have h : S.toFinset = {0,1,-1} := by
    ext x
    simp [S,shift_zero_iff]
  have hn : (1:K) ≠ -1 := by
    intro h
    have h₃ : (3:K)=0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h₃-h)
  change Nat.card ↥S = 3
  rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card',h]
  simp [hn, show (0:K) ≠ -1 by simp]

/-- The image of x−x³ is literally the trace-zero hyperplane. -/
theorem shift_range_eq_trace_zero :
    Set.range (shiftEval : K → K) = {z | ternaryTrace z = 0} := by
  classical
  let f : K →+ K := shiftHom
  let T := (ternaryTrace (K := K)).toAddMonoidHom
  have hR : 3*Nat.card f.range = Nat.card K := by
    have h := AddSubgroup.card_ker_mul_card_range f
    rw [show Nat.card f.ker = 3 from shiftHom_kernel_card] at h
    exact h
  have hT : Nat.card T.ker*3 = Nat.card K := by
    have h := AddSubgroup.card_ker_mul_card_of_surjective (f := T)
      (Algebra.trace_surjective (ZMod 3) K)
    simpa [Nat.card_eq_fintype_card] using h
  change (f.range : Set K) = (T.ker : Set K)
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro x ⟨u,rfl⟩
    exact trace_shift_zero u
  · rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    change Nat.card T.ker ≤ Nat.card f.range
    omega

omit [Fintype K] [Algebra (ZMod 3) K] in
def shiftFiberEquiv (t : K) :
    {x : K // shiftEval x=shiftEval t} ≃ (shiftHom (K := K)).ker where
  toFun x := ⟨x.val-t,by
    change shiftHom (x.val-t)=0
    rw [map_sub]
    exact sub_eq_zero.mpr x.property⟩
  invFun x := ⟨x.val+t,by
    change shiftHom (x.val+t)=shiftHom t
    rw [map_add,show shiftHom x.val=0 from x.property,zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val t)
  right_inv x := Subtype.ext (add_sub_cancel_right x.val t)

/-- Reindex the first correlation onto the actual trace zero hyperplane. -/
theorem firstCorrelation_trace_zero [DecidableEq K] (k : K) :
    firstCorrelation k = 3*(∑ z ∈ Finset.univ.filter (fun z : K => ternaryTrace z=0),
      quadraticChar K (k^2-z^2)) := by
  classical
  unfold firstCorrelation
  rw [← Finset.sum_fiberwise Finset.univ (shiftEval : K → K)]
  have hh (z : K) : (∑ x ∈ Finset.univ.filter (fun x : K => shiftEval x=z),
      quadraticChar K (k^2-(shiftEval x)^2)) =
      if ternaryTrace z=0 then 3*quadraticChar K (k^2-z^2) else 0 := by
    by_cases hz : ternaryTrace z=0
    · have hZ : z ∈ Set.range (shiftEval : K → K) := by
        rw [shift_range_eq_trace_zero]
        exact hz
      obtain ⟨t,rfl⟩ := hZ
      rw [ite_eq_left hz]
      have hcard : ((Finset.univ : Finset K).filter (fun x => shiftEval x=shiftEval t)).card = 3 := by
        rw [← Set.toFinset_ofPred,Set.toFinset_card,← Nat.card_eq_fintype_card]
        change Nat.card {x : K // shiftEval x=shiftEval t} = 3
        rw [Nat.card_congr (shiftFiberEquiv t),shiftHom_kernel_card]
      rw [show (∑ x ∈ Finset.univ.filter (fun x : K => shiftEval x=shiftEval t),
          quadraticChar K (k^2-(shiftEval x)^2)) =
          ∑ _x ∈ Finset.univ.filter (fun x : K => shiftEval x=shiftEval t),
          quadraticChar K (k^2-(shiftEval t)^2) by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2],Finset.sum_const,hcard]
      rfl
    · rw [ite_eq_right hz]
      apply Finset.sum_eq_zero
      intro x hx
      exact False.elim (hz (by rw [← (Finset.mem_filter.mp hx).2,trace_shift_zero]))
  simp_rw [hh]
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.mul_sum]

end OddTwin.Prop69TernaryQuarticTransform
