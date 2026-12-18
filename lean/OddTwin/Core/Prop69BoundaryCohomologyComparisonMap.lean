module

public import OddTwin.Core.Prop69BoundaryDegreeZeroComparison
public import OddTwin.Core.Prop69ProetaleCohomologyPullback

/-! The actual comparison morphism from small étale to pro-étale
cohomology, for the literal boundary-zero coefficient sheaf.
This constructs the morphism in every degree; it does not assume or
prove that it is an isomorphism in higher degrees. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open OddTwin.Prop69EtaleProetaleBoundaryRestriction OddTwin.Prop69EtaleProetaleBoundaryKernel
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69SmallEtaleBoundaryLES
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ProperCohomologySplit
open OddTwin.Prop69ProetaleBaseChange

namespace OddTwin.Prop69BoundaryCohomologyComparisonMap

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u})

def directAb :
    Sheaf (Scheme.ProEt.topology X) Ab.{u+1} ⥤ Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1} :=
  (siteInclusion X).sheafPushforwardContinuous Ab.{u+1} _ _

def inverseAb :
    Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1} ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  (siteInclusion X).sheafPullback Ab.{u+1} _ _

def inverseAbAdj : inverseAb X ⊣ directAb X :=
  (siteInclusion X).sheafAdjunctionContinuous Ab.{u+1} _ _

instance : PreservesFiniteLimits (inverseAb X) := by
  let F := siteInclusion X
  have : PreservesFiniteLimits (F.op.lan : (_ ⥤ Ab.{u+1}) ⥤ _ ⥤ Ab.{u+1}) :=
    largeAbLan_preservesFiniteLimits F
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits F Ab.{u+1} _ _

instance : PreservesFiniteColimits (inverseAb X) := by
  have : (inverseAb X).IsLeftAdjoint := (inverseAbAdj X).isLeftAdjoint
  infer_instance

instance : (inverseAb X).Additive :=
  (inverseAb X).additive_of_preserves_binary_products

def inverseAbConstant :
    constantSheaf (Scheme.smallEtaleTopology X) Ab.{u+1} ⋙ inverseAb X ≅
      constantSheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  ((constantSheafAdj (Scheme.smallEtaleTopology X) Ab.{u+1} terminalIsTerminal).comp
    (inverseAbAdj X)).leftAdjointUniq
    (constantSheafAdj (Scheme.ProEt.topology X) Ab.{u+1}
      (isLimitOfHasTerminalOfPreservesLimit (siteInclusion X)))

variable {X} {F : Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}}
variable {G : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}

def cohomologyComparisonFromAdjoint (a : (inverseAb X).obj F ⟶ G) (j : ℕ) :
    F.H j →+ G.H j :=
  ((Ext.mk₀ a).postcomp _ (add_zero j)).comp
    (((Ext.mk₀ ((inverseAbConstant X).inv.app (AddCommGrpCat.of (ULift ℤ)))).precomp _
      (zero_add j)).comp ((inverseAb X).mapExtAddHom _ _ j))

def cohomologyComparison (a : F ⟶ (directAb X).obj G) (j : ℕ) :
    F.H j →+ G.H j :=
  cohomologyComparisonFromAdjoint (((inverseAbAdj X).homEquiv _ _).symm a) j

variable {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

def liftedBoundaryRestrictionIso :
    (directAb X).obj ((liftAbelianSheaf X).obj (zeroBoundary i A)) ≅
      (liftSmallEtale X).obj (smallEtaleZeroBoundary i A) :=
  eqToIso (by rfl) ≪≫ (liftSmallEtale X).mapIso (boundaryKernelRestrictionIso i A)

def boundaryComparison (j : ℕ) :
    Sheaf.H ((liftSmallEtale X).obj (smallEtaleZeroBoundary i A)) j →+
      Sheaf.H ((liftAbelianSheaf X).obj (zeroBoundary i A)) j :=
  cohomologyComparison (liftedBoundaryRestrictionIso i A).inv j

end
end OddTwin.Prop69BoundaryCohomologyComparisonMap
