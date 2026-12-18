module

public import OddTwin.Core.Prop69SmallEtaleBoundarySequence
public import Mathlib.CategoryTheory.Sites.CoverPreserving

/-! The functor from the actual small étale site into the actual pro-étale
site, with its action on the finite boundary restriction arrow. This is
restriction of the sheaf, not a theorem of derived full faithfulness. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69ZeroBoundarySheaf

namespace OddTwin.Prop69EtaleProetaleBoundaryRestriction

noncomputable section
universe u

variable (X : Scheme.{u})

abbrev siteInclusion : X.Etale ⥤ X.ProEt :=
  MorphismProperty.Over.changeProp X (P := @AlgebraicGeometry.Etale)
    (P' := @WeaklyEtale) (fun _ _ _ _ => inferInstance) (Q := ⊤) le_rfl

instance : PreservesFiniteLimits (siteInclusion X) := by
  have : PreservesFiniteLimits (siteInclusion X ⋙ Scheme.ProEt.forget X) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Etale.forget X))
  exact preservesFiniteLimits_of_reflects_of_preserves (siteInclusion X) (Scheme.ProEt.forget X)

set_option backward.isDefEq.respectTransparency false in
theorem siteInclusion_coverPreserving :
    CoverPreserving (Scheme.smallEtaleTopology X) (Scheme.ProEt.topology X) (siteInclusion X) := by
  constructor
  intro V S hS
  obtain ⟨𝒰, hOver, hEt, hle⟩ :=
    (Scheme.mem_smallGrothendieckTopology V S).mp hS
  let := hOver
  let U (j : 𝒰.I₀) : X.Etale := (𝒰.X j).asOverProp X (hEt j)
  let f (j : 𝒰.I₀) : U j ⟶ V := (𝒰.f j).asOverProp X
  let R := Presieve.ofArrows (fun j => (siteInclusion X).obj (U j))
    (fun j => (siteInclusion X).map (f j))
  refine (Scheme.ProEt.topology X).superset_covering (S := Sieve.generate R) ?_ ?_
  · apply (Sieve.generate_le_iff _ _).mpr
    rintro T g ⟨j⟩
    exact Sieve.image_mem_functorPushforward _ _ (hle _ _ ⟨j⟩)
  · apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff]
    dsimp only [R]
    rw [Presieve.map_ofArrows]
    change Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.proetalePrecoverage V.left
    exact Scheme.etalePrecoverage_le_proetalePrecoverage _ 𝒰.mem₀

instance : RepresentablyFlat (siteInclusion X) := flat_of_preservesFiniteLimits _

instance siteInclusion_continuous :
    (siteInclusion X).IsContinuous (Scheme.smallEtaleTopology X) (Scheme.ProEt.topology X) := by
  rw [Functor.isContinuous_iff_coverPreserving]
  exact siteInclusion_coverPreserving X

def restrictProetaleSheaf :
    Sheaf (Scheme.ProEt.topology X) Ab.{u} ⥤ Sheaf (Scheme.smallEtaleTopology X) Ab.{u} :=
  (siteInclusion X).sheafPushforwardContinuous _ _ _

variable {X} {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

def absoluteRestrictionIso :
    (restrictProetaleSheaf X).obj (absoluteSections A X) ≅ smallEtaleAbsolute A :=
  eqToIso (by rfl)

def boundaryRestrictionIso :
    (restrictProetaleSheaf X).obj (boundarySections i A) ≅ smallEtaleBoundary i A :=
  eqToIso (by rfl)

theorem restrictionComm :
    (restrictProetaleSheaf X).map (restrictBoundary i A) ≫ (boundaryRestrictionIso i A).hom =
      (absoluteRestrictionIso (X := X) A).hom ≫ smallEtaleRestriction i A := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rfl

end
end OddTwin.Prop69EtaleProetaleBoundaryRestriction
