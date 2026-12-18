module

public import OddTwin.Core.Prop69BoundarySectionNaturality
public import OddTwin.Core.Prop69ContinuousPadicAssembly
public import OddTwin.Core.Prop69PositiveMarkBoundaryReducedBaseChange
public import OddTwin.Core.Prop69ProperCohomologySplit

/-! Boundary-zero coefficient sheaves on the proper space itself, rather
than the underived pushed-down boundary model on the scalar point.
The distinction matters before deriving global sections. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69PositiveMarkProperBaseChange OddTwin.Prop69ProperCohomologySplit
open OddTwin.Prop69BoundaryDeckKernel OddTwin.Prop69BoundaryFiniteSignSystem
open OddTwin.Prop69BoundaryCoefficientTower

namespace OddTwin.Prop69ProperSpaceBoundaryCohomology

noncomputable section
universe u

variable (K L : Type u) [Field K] [CommRing L] [Algebra K L]
variable (ℓ : ℕ) [Fact ℓ.Prime]

def properSpaceIntegralBoundary : Sheaf (Scheme.ProEt.topology (ModelL K L)) Ab.{u} :=
  boundaryKernel (𝟙 (ModelL K L)) (boundaryImmersion K L) ℓ

def properSpaceFiniteBoundary (n : ℕ) : Sheaf (Scheme.ProEt.topology (ModelL K L)) Ab.{u} :=
  kernel (finiteRestriction ℓ n (𝟙 (ModelL K L)) (boundaryImmersion K L))

def properSpaceReduction (n : ℕ) : properSpaceIntegralBoundary K L ℓ ⟶
    properSpaceFiniteBoundary K L ℓ n :=
  reductionOnBoundaryKernel ℓ n (𝟙 _) (boundaryImmersion K L)

def properSpaceTransition {m n : ℕ} (h : m ≤ n) :
    properSpaceFiniteBoundary K L ℓ n ⟶ properSpaceFiniteBoundary K L ℓ m :=
  transitionBoundaryKernel ℓ (𝟙 _) (boundaryImmersion K L) h

theorem properSpaceReduction_comp {m n : ℕ} (h : m ≤ n) :
    properSpaceReduction K L ℓ n ≫ properSpaceTransition K L ℓ h =
      properSpaceReduction K L ℓ m :=
  boundary_reduction_comp ℓ (𝟙 _) (boundaryImmersion K L) h

abbrev properSpaceFiniteBoundaryH (n j : ℕ) :=
  (modelCohomology (ModelL K L) j).obj (properSpaceFiniteBoundary K L ℓ n)

abbrev properSpaceIntegralBoundaryH (j : ℕ) :=
  (modelCohomology (ModelL K L) j).obj (properSpaceIntegralBoundary K L ℓ)

def properSpaceFiniteCohomologyTransition {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    properSpaceFiniteBoundaryH K L ℓ n j ⟶ properSpaceFiniteBoundaryH K L ℓ m j :=
  (modelCohomology (ModelL K L) j).map (properSpaceTransition K L ℓ h)

def properSpaceCohomologyReduction (n j : ℕ) :
    properSpaceIntegralBoundaryH K L ℓ j ⟶ properSpaceFiniteBoundaryH K L ℓ n j :=
  (modelCohomology (ModelL K L) j).map (properSpaceReduction K L ℓ n)

theorem properSpaceCohomologyReduction_comp {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    properSpaceCohomologyReduction K L ℓ n j ≫
      properSpaceFiniteCohomologyTransition K L ℓ h j =
    properSpaceCohomologyReduction K L ℓ m j :=
  Functor.map_comp (modelCohomology (ModelL K L) j) _ _ |>.symm.trans
    (congrArg (fun a => (modelCohomology (ModelL K L) j).map a)
      (properSpaceReduction_comp K L ℓ h))

end
end OddTwin.Prop69ProperSpaceBoundaryCohomology
