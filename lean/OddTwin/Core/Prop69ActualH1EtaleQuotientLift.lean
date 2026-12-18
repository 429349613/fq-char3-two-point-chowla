module
public import OddTwin.Core.Prop69ActualH1EtaleCoverCriterion
public import Mathlib.CategoryTheory.Sites.EpiMono

/-! The coimage sieve can equivalently be expressed as small-étale local
lifting through the actual pushed-down quotient map from the injective middle. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Abelian
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryH1CanonicalPresentation
open OddTwin.Prop69ActualH1LocalLift OddTwin.Prop69ActualH1EtaleCoverCriterion
open OddTwin.Prop69EtaleProetaleBoundaryRestriction
namespace OddTwin.Prop69ActualH1EtaleQuotientLift

noncomputable section
universe u w
section Generic
variable {C : Type u} [Category C] (J : GrothendieckTopology C)

theorem cover_comp_iff {F G H : Cᵒᵖ ⥤ Ab.{w}} (f : F ⟶ G) (g : G ⟶ H)
    [Presheaf.IsLocallySurjective J f] {U : Cᵒᵖ} (s : H.obj U) :
    Presheaf.imageSieve (f ≫ g) s ∈ J U.unop ↔ Presheaf.imageSieve g s ∈ J U.unop := by
  constructor
  · intro h
    refine J.superset_covering ?_ h
    rintro V k ⟨z,hz⟩
    exact ⟨f.app _ z, hz⟩
  · intro h
    have hle : (Sieve.bind (Presheaf.imageSieve g s) fun _ _ h =>
        Presheaf.imageSieve f h.choose) ≤ Presheaf.imageSieve (f ≫ g) s := by
      rintro V k ⟨W, i, j, hi, ⟨z, hz⟩, rfl⟩
      refine ⟨z, ?_⟩
      rw [op_comp, H.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, hz, NatTrans.naturality_apply, hi.choose_spec]
    refine J.superset_covering hle (J.bind_covering h ?_)
    intros
    apply Presheaf.imageSieve_mem J f

end Generic
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev pushedPresentation := (boundaryInjectivePresentation i A).map (directAb X)

theorem boundaryComparison_one_surjective_iff_quotient_etale_local :
    Function.Surjective (boundaryComparison i A 1) ↔
      ∀ s : (Q₀ i A).obj.obj (op (T₀ X)),
        Presheaf.imageSieve (pushedPresentation i A).g.hom s ∈ J X (T₀ X) := by
  rw [boundaryComparison_one_surjective_iff_etale_cover]
  let g := (pushedPresentation i A).g
  let f := Abelian.coimage.π g
  let a := Abelian.factorThruCoimage g
  have : Sheaf.IsLocallySurjective f :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{u+1} f).mpr inferInstance
  have : Presheaf.IsLocallySurjective (J X) f.hom := by infer_instance
  have hg : f.hom ≫ a.hom = g.hom := congrArg (fun k => k.hom) (Abelian.coimage.fac g)
  apply forall_congr'
  intro s
  have hs := cover_comp_iff (J X) f.hom a.hom s
  rw [hg] at hs
  exact hs.symm

/-- The pro-étale local lifts already cover; the remaining question is
whether small-étale lifts through the pushed presentation cover as well. -/
theorem quotient_proetale_local_cover (s : (Q₀ i A).obj.obj (op (T₀ X))) :
    Presheaf.imageSieve (boundaryInjectivePresentation i A).g.hom s ∈
      Scheme.ProEt.topology X ((siteInclusion X).obj (T₀ X)) := by
  let S := boundaryInjectivePresentation i A
  have : Epi S.g := (boundaryInjectivePresentation_exact i A).epi_g
  have : Sheaf.IsLocallySurjective S.g :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{u+1} S.g).mpr inferInstance
  have : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) S.g.hom := by infer_instance
  exact Presheaf.imageSieve_mem (Scheme.ProEt.topology X) S.g.hom s

end
end OddTwin.Prop69ActualH1EtaleQuotientLift
