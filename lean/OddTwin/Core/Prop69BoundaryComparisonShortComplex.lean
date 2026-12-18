module
public import OddTwin.Core.Prop69CanonicalDiscretePullback
public import OddTwin.Core.Prop69FiniteBoundaryLocalization
public import OddTwin.Core.Prop69BoundaryComparisonNaturality
public import Mathlib.Algebra.FiveLemma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryCanonicalDegreeZero
open OddTwin.Prop69BoundaryComparisonNaturality OddTwin.Prop69EtaleProetaleBoundaryRestriction
open OddTwin.Prop69EtaleProetaleBoundaryKernel OddTwin.Prop69SmallEtaleBoundarySequence
open OddTwin.Prop69SmallEtaleBoundaryLES OddTwin.Prop69ZeroBoundarySheaf
open OddTwin.Prop69FiniteBoundaryLocalization OddTwin.Prop69ProperCohomologySplit
open OddTwin.Prop69CanonicalDiscretePullback

namespace OddTwin.Prop69BoundaryComparisonShortComplex
noncomputable section
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A]

abbrev S := liftedBoundary i A
abbrev T := liftedSequence i A

def liftedBoundaryTermRestriction :
    (directAb X).obj (T i A).X₃ ≅ (S i A).X₃ :=
  eqToIso (by rfl)

set_option backward.isDefEq.respectTransparency false in
omit [IsClosedImmersion i] [DiscreteTopology A] in
theorem restriction_kernel_comm :
    (boundaryKernelRestrictionIso i A).hom ≫ kernel.ι (smallEtaleRestriction i A) =
      (restrictProetaleSheaf X).map (kernel.ι (restrictBoundary i A)) ≫
        (absoluteRestrictionIso A).hom := by
  let F := restrictProetaleSheaf X
  let B := restrictBoundary i A
  let C := smallEtaleRestriction i A
  let b := absoluteRestrictionIso (X := X) A
  let c := boundaryRestrictionIso i A
  let e := PreservesKernel.iso F B
  let e' := kernel.mapIso (F.map B) C b c (restrictionComm i A)
  change (e.hom ≫ e'.hom) ≫ kernel.ι C = F.map (kernel.ι B) ≫ b.hom
  have he' : e'.hom ≫ kernel.ι C = kernel.ι (F.map B) ≫ b.hom := by
    exact kernel.lift_ι C _ _
  have he : e.hom ≫ kernel.ι (F.map B) = F.map (kernel.ι B) :=
    kernelComparison_comp_ι _ _
  calc
    _ = e.hom ≫ (e'.hom ≫ kernel.ι C) := Category.assoc _ _ _
    _ = e.hom ≫ (kernel.ι (F.map B) ≫ b.hom) := congrArg (fun m => e.hom ≫ m) he'
    _ = (e.hom ≫ kernel.ι (F.map B)) ≫ b.hom := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m => m ≫ b.hom) he

instance directAb_additive : (directAb X).Additive where
  map_add := by intros; rfl

set_option backward.isDefEq.respectTransparency false in
def directComparison : S i A ⟶ (T i A).map (directAb X) where
  τ₁ := (liftedBoundaryRestrictionIso i A).inv
  τ₂ := (absoluteRestriction X A).inv
  τ₃ := (liftedBoundaryTermRestriction i A).inv
  comm₁₂ := by
    apply (cancel_epi (liftedBoundaryRestrictionIso i A).hom).mp
    have h := congrArg ((liftSmallEtale X).map) (restriction_kernel_comm i A)
    simp only [(liftSmallEtale X).map_comp] at h
    have hd : (liftedBoundaryRestrictionIso i A).hom ≫
        (liftedBoundaryRestrictionIso i A).inv ≫ ((T i A).map (directAb X)).f =
        ((T i A).map (directAb X)).f := (liftedBoundaryRestrictionIso i A).hom_inv_id_assoc _
    refine hd.trans ?_
    change (liftSmallEtale X).map ((restrictProetaleSheaf X).map (kernel.ι (restrictBoundary i A))) =
      (liftSmallEtale X).map (boundaryKernelRestrictionIso i A).hom ≫
        ((liftSmallEtale X).map (kernel.ι (smallEtaleRestriction i A)) ≫ 𝟙 _)
    exact h.symm.trans (congrArg (fun m =>
      (liftSmallEtale X).map (boundaryKernelRestrictionIso i A).hom ≫ m)
      (Category.comp_id _).symm)
  comm₂₃ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl

set_option backward.isDefEq.respectTransparency false in
def inverseComparison : (S i A).map (inverseAb X) ⟶ T i A where
  τ₁ := ((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₁
  τ₂ := ((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₂
  τ₃ := ((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₃
  comm₁₂ := by
    apply ((inverseAbAdj X).homEquiv _ _).injective
    change (inverseAbAdj X).homEquiv _ _
      ((((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₁) ≫ (T i A).f) =
      (inverseAbAdj X).homEquiv _ _
      ((inverseAb X).map (S i A).f ≫ ((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₂)
    rw [(inverseAbAdj X).homEquiv_naturality_right,
      (inverseAbAdj X).homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (directComparison i A).comm₁₂
  comm₂₃ := by
    apply ((inverseAbAdj X).homEquiv _ _).injective
    change (inverseAbAdj X).homEquiv _ _
      ((((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₂) ≫ (T i A).g) =
      (inverseAbAdj X).homEquiv _ _
      ((inverseAb X).map (S i A).g ≫ ((inverseAbAdj X).homEquiv _ _).symm (directComparison i A).τ₃)
    rw [(inverseAbAdj X).homEquiv_naturality_right,
      (inverseAbAdj X).homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (directComparison i A).comm₂₃

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem boundaryComparison_one_injective :
    Function.Injective (boundaryComparison i A 1) := by
  let s := S i A
  let t := T i A
  let hs := smallEtaleBoundary_shortExact i A
  let ht := liftedSequence_shortExact i A
  let a := directComparison i A
  let I₁ := cohomologyComparison a.τ₂ 0
  let I₂ := cohomologyComparison a.τ₃ 0
  let I₃ := cohomologyComparison a.τ₁ 1
  let I₄ := cohomologyComparison a.τ₂ 1
  let f₁ := Sheaf.H.map s.g 0
  let f₂ := hs.extClass.postcomp (unitSmall X) (show 0 + 1 = 1 from rfl)
  let f₃ := Sheaf.H.map s.f 1
  let g₁ := Sheaf.H.map t.g 0
  let g₂ := ht.extClass.postcomp (unitProetale X) (show 0 + 1 = 1 from rfl)
  let g₃ := Sheaf.H.map t.f 1
  have hc₁ : g₁.comp I₁ = I₂.comp f₁ := by
    ext e
    exact (comparison_natural s.g t.g a.τ₂ a.τ₃ a.comm₂₃.symm 0 e).symm
  have hc₂ : g₂.comp I₂ = I₃.comp f₂ := by
    ext e
    exact (comparison_connecting hs ht (inverseComparison i A) 0 e).symm
  have hc₃ : g₃.comp I₃ = I₄.comp f₃ := by
    ext e
    exact (comparison_natural s.f t.f a.τ₁ a.τ₂ a.comm₁₂.symm 1 e).symm
  have hf₁ : Function.Exact f₁ f₂ := by
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' (unitSmall X) hs 0 1 rfl)
  have hf₂ : Function.Exact f₂ f₃ := by
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₁' (unitSmall X) hs 0 1 rfl)
  have hg₁ : Function.Exact g₁ g₂ := by
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' (unitProetale X) ht 0 1 rfl)
  have hi₁ : Function.Surjective I₁ := (comparison_zero_bijective (absoluteRestriction X A).symm).surjective
  have hi₂ : Function.Injective I₂ := (comparison_zero_bijective (liftedBoundaryTermRestriction i A).symm).injective
  have hi₄ : Function.Injective I₄ := actualAbsoluteH1_injective X A
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective f₁ f₂ f₃ g₁ g₂ g₃
    I₁ I₂ I₃ I₄ hc₁ hc₂ hc₃ hf₁ hf₂ hg₁ hi₁ hi₂ hi₄

end
end OddTwin.Prop69BoundaryComparisonShortComplex
