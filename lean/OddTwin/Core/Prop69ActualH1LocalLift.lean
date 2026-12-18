module
public import OddTwin.Core.Prop69BoundaryH1CanonicalPresentation
public import OddTwin.Core.Prop69H0ComparisonSectionLift

/-! The missing H¹ surjectivity for the actual boundary-zero sheaf is a
concrete lift of terminal sections through the pushed presentation coimage. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryCanonicalDegreeZero OddTwin.Prop69BoundaryCohomologyComparisonMap
open OddTwin.Prop69BoundaryH1CanonicalPresentation OddTwin.Prop69H0ComparisonSectionLift
namespace OddTwin.Prop69ActualH1LocalLift
noncomputable section
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev boundaryQuotientComparison :=
  (pushCoimageToDirect (boundaryInjectivePresentation i A)).τ₃

theorem boundaryComparison_one_surjective_iff_lift :
    Function.Surjective (boundaryComparison i A 1) ↔
      ∀ y : unitSmall X ⟶ (directAb X).obj (boundaryInjectivePresentation i A).X₃,
        ∃ x : unitSmall X ⟶ (pushCoimage (boundaryInjectivePresentation i A)).X₃,
          x ≫ boundaryQuotientComparison i A = y :=
  (boundaryComparison_one_surjective_iff_quotient i A).trans
    (comparison_zero_surjective_iff_sections (boundaryQuotientComparison i A))

end
end OddTwin.Prop69ActualH1LocalLift
