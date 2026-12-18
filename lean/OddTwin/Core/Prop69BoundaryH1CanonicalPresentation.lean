module
public import OddTwin.Core.Prop69BoundaryH1SurjectivityCriterion
public import OddTwin.Core.Prop69BoundaryComparisonShortComplex

/-! The H¹ obstruction using the canonical pushed-down injective presentation:
an element must factor through the coimage of the pushed-down quotient map. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryCanonicalDegreeZero
open OddTwin.Prop69BoundaryH1SurjectivityCriterion OddTwin.Prop69BoundaryComparisonShortComplex
namespace OddTwin.Prop69BoundaryH1CanonicalPresentation
noncomputable section
universe u
variable {X : Scheme.{u}}
variable (T : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1}))

instance : PreservesFiniteLimits (directAb X) := by
  let : PreservesLimitsOfSize.{0,0} (directAb X) := (inverseAbAdj X).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits.{0,0} _

abbrev pushCoimage : ShortComplex (Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}) :=
  let S := T.map (directAb X)
  ShortComplex.mk S.f (Abelian.coimage.π S.g) (Abelian.comp_coimage_π_eq_zero S.zero)

theorem pushCoimage_exact (hT : T.ShortExact) : (pushCoimage T).ShortExact := by
  let S := T.map (directAb X)
  have : Mono T.f := hT.mono_f
  have hS : S.Exact := hT.exact.map_of_mono_of_preservesKernel (directAb X) inferInstance inferInstance
  refine ShortComplex.ShortExact.mk' ((S.exact_iff_exact_coimage_π).mp hS) ?_ ?_
  · change Mono ((directAb X).map T.f)
    infer_instance
  · change Epi (Abelian.coimage.π S.g)
    infer_instance

def pushCoimageToDirect : pushCoimage T ⟶ T.map (directAb X) :=
  let S := T.map (directAb X)
  { τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := Abelian.factorThruCoimage S.g
    comm₂₃ := by
      change 𝟙 _ ≫ S.g = Abelian.coimage.π S.g ≫ Abelian.factorThruCoimage S.g
      simp }

def inverseToPresentation : (pushCoimage T).map (inverseAb X) ⟶ T where
  τ₁ := (inverseAbAdj X).counit.app T.X₁
  τ₂ := (inverseAbAdj X).counit.app T.X₂
  τ₃ := ((inverseAbAdj X).homEquiv _ _).symm (pushCoimageToDirect T).τ₃
  comm₁₂ := ((inverseAbAdj X).counit.naturality T.f).symm
  comm₂₃ := by
    have h := (inverseAbAdj X).homEquiv_naturality_right_square (pushCoimage T).g
      (pushCoimageToDirect T).τ₃ (𝟙 ((directAb X).obj T.X₂)) T.g
      (pushCoimageToDirect T).comm₂₃.symm
    simpa [Adjunction.homEquiv_counit] using h.symm

set_option maxHeartbeats 700000 in
theorem comparison_one_surjective_iff_quotient (hT : T.ShortExact) [Injective T.X₂] :
    Function.Surjective (cohomologyComparison (𝟙 ((directAb X).obj T.X₁)) 1) ↔
      Function.Surjective (cohomologyComparison (pushCoimageToDirect T).τ₃ 0) := by
  let : (directAb X).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (inverseAbAdj X)
  let : Injective (pushCoimage T).X₂ := (directAb X).injective_obj_of_injective inferInstance
  have hm : Function.Surjective (cohomologyComparisonFromAdjoint (inverseToPresentation T).τ₂ 0) := by
    have h := (comparison_zero_bijective (Iso.refl ((directAb X).obj T.X₂))).2
    simpa [cohomologyComparison, inverseToPresentation, Adjunction.homEquiv_counit] using h
  simpa [cohomologyComparison, inverseToPresentation, Adjunction.homEquiv_counit] using
    comparison_one_surjective_iff (pushCoimage_exact T hT) hT (inverseToPresentation T) hm

open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ProetaleBaseChange OddTwin.Prop69ProperCohomologySplit
open OddTwin.Prop69BoundaryComparisonNaturality OddTwin.Prop69SmallEtaleBoundarySequence
open OddTwin.Prop69SmallEtaleBoundaryLES

variable {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev G := (liftAbelianSheaf X).obj (zeroBoundary i A)

abbrev boundaryInjectivePresentation :
    ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1}) :=
  ShortComplex.mk (Injective.ι (G i A)) (cokernel.π (Injective.ι (G i A))) (by simp)

theorem boundaryInjectivePresentation_exact : (boundaryInjectivePresentation i A).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

set_option maxHeartbeats 700000 in
theorem boundaryComparison_one_surjective_iff_quotient :
    Function.Surjective (boundaryComparison i A 1) ↔
      Function.Surjective
        (cohomologyComparison (pushCoimageToDirect (boundaryInjectivePresentation i A)).τ₃ 0) := by
  let e := (liftedBoundaryRestrictionIso i A).symm
  let : Injective (boundaryInjectivePresentation i A).X₂ := by
    change Injective (Injective.under (G i A))
    infer_instance
  refine Iff.trans ?_ (comparison_one_surjective_iff_quotient _
    (boundaryInjectivePresentation_exact i A))
  have hn (x : ((directAb X).obj (G i A)).H 1) :
      boundaryComparison i A 1 (Sheaf.H.map e.inv 1 x) =
        cohomologyComparison (𝟙 ((directAb X).obj (G i A))) 1 x := by
    have hsq : e.inv ≫ e.hom = 𝟙 _ ≫ (directAb X).map (𝟙 (G i A)) := by simp
    simpa [boundaryComparison, e, Sheaf.H.map_id_apply] using
      comparison_natural e.inv (𝟙 (G i A)) (𝟙 ((directAb X).obj (G i A))) e.hom hsq 1 x
  have hi (x : ((liftSmallEtale X).obj (smallEtaleZeroBoundary i A)).H 1) :
      Sheaf.H.map e.inv 1 (Sheaf.H.map e.hom 1 x) = x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨Sheaf.H.map e.hom 1 x, (hn _).symm.trans (by rw [hi, hx])⟩
  · intro hs y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨Sheaf.H.map e.inv 1 x, (hn _).trans hx⟩

end
end OddTwin.Prop69BoundaryH1CanonicalPresentation
