module

public import OddTwin.Core.Prop69EtaleProetaleBoundaryRestriction

/-! The actual boundary-zero sheaf on the small étale site is identified
with the restriction of the corresponding actual pro-étale kernel.
This does not assert higher cohomology comparison. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69ZeroBoundarySheaf
open OddTwin.Prop69EtaleProetaleBoundaryRestriction

namespace OddTwin.Prop69EtaleProetaleBoundaryKernel

noncomputable section
universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

instance : (restrictProetaleSheaf X).Additive where
  map_add := by intros; rfl

instance : PreservesFiniteLimits (restrictProetaleSheaf X) := by
  let G := sheafToPresheaf (Scheme.smallEtaleTopology X) Ab.{u}
  have : PreservesFiniteLimits (restrictProetaleSheaf X ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u} ⋙
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj (siteInclusion X).op)))
  exact preservesFiniteLimits_of_reflects_of_preserves (restrictProetaleSheaf X) G

def boundaryKernelRestrictionIso :
    (restrictProetaleSheaf X).obj (zeroBoundary i A) ≅ smallEtaleZeroBoundary i A :=
  PreservesKernel.iso (restrictProetaleSheaf X) (restrictBoundary i A) ≪≫
    kernel.mapIso _ _ (absoluteRestrictionIso A) (boundaryRestrictionIso i A)
      (restrictionComm i A)

end
end OddTwin.Prop69EtaleProetaleBoundaryKernel
