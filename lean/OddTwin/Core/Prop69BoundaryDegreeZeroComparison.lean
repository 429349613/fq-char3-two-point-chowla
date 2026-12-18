module

public import OddTwin.Core.Prop69EtaleProetaleBoundaryKernel
public import OddTwin.Core.Prop69SmallEtaleBoundaryLES
public import OddTwin.Core.Prop69ProperCohomologySplit

/-! The degree-zero étale/pro-étale comparison for the same literal
boundary-zero sheaf. This uses evaluation at the shared terminal test.
Higher cohomology, classical extension-by-zero, and traces are not inferred. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69ZeroBoundarySheaf
open OddTwin.Prop69EtaleProetaleBoundaryRestriction OddTwin.Prop69EtaleProetaleBoundaryKernel
open OddTwin.Prop69SmallEtaleBoundaryLES OddTwin.Prop69ProperCohomologySplit

namespace OddTwin.Prop69BoundaryDegreeZeroComparison

noncomputable section
universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

def boundaryH0Comparison :
    Sheaf.H ((liftAbelianSheaf X).obj (zeroBoundary i A)) 0 ≃+
      Sheaf.H ((liftSmallEtale X).obj (smallEtaleZeroBoundary i A)) 0 := by
  let U : X.Etale := ⊤_ X.Etale
  let V := (siteInclusion X).obj U
  have hU : IsTerminal U := terminalIsTerminal
  have hV : IsTerminal V := IsTerminal.isTerminalObj (siteInclusion X) U hU
  let E := sheafToPresheaf (Scheme.smallEtaleTopology X) Ab.{u} ⋙ (evaluation _ _).obj (op U)
  let e := E.mapIso (boundaryKernelRestrictionIso i A)
  refine (Sheaf.H.equiv₀ _ hV).trans ?_
  refine AddEquiv.ulift.trans ?_
  refine e.addCommGroupIsoToAddEquiv.trans ?_
  exact AddEquiv.ulift.symm.trans (Sheaf.H.equiv₀ ((liftSmallEtale X).obj (smallEtaleZeroBoundary i A)) hU).symm

end
end OddTwin.Prop69BoundaryDegreeZeroComparison
