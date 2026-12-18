module

public import OddTwin.Core.Prop69ProperSpaceOpenTrace
public import Mathlib.CategoryTheory.Types.Basic

/-! Literal evaluation of the finite proper-space boundary sheaf, using
preservation of categorical kernels by the actual site evaluation functor. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69PositiveMarkProperBaseChange OddTwin.Prop69ProperSpaceBoundaryCohomology
open OddTwin.Prop69BoundaryFiniteSignSystem OddTwin.Prop69ActualBoundarySectionIso
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ActualBoundaryZeroExtension
open OddTwin.Prop69TopologicalZeroExtension

namespace OddTwin.Prop69ProperSpaceBoundarySections

noncomputable section
universe u

variable (K L : Type u) [Field K] [CommRing L] [Algebra K L]
variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
local instance : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩

variable (V : (ModelL K L).ProEt)

def evaluatedFiniteKernel :
    (properSpaceFiniteBoundary K L ℓ n).obj.obj (op V) ≅
      AddCommGrpCat.of (((evalAt V).map (finiteRestriction ℓ n
          (𝟙 (ModelL K L)) (boundaryImmersion K L))).hom.ker) :=
  PreservesKernel.iso (evalAt V) _ ≪≫ AddCommGrpCat.kernelIsoKer _

def finiteSections_zeroExtensionEquiv :
    (properSpaceFiniteBoundary K L ℓ n).obj.obj (op V) ≃
      {g : C(testInterior (𝟙 (ModelL K L)) (boundaryImmersion K L) V.hom,
          ZMod (ℓ ^ n)) // nearComplement g} := by
  letI : IsClosedImmersion (boundaryImmersion K L) := boundaryImmersion_isClosed K L
  exact (((forget Ab).mapIso (evaluatedFiniteKernel K L ℓ n V)).toEquiv).trans
    (finiteEvaluationKernelEquiv (𝟙 (ModelL K L)) (boundaryImmersion K L) ℓ n V)

end
end OddTwin.Prop69ProperSpaceBoundarySections
