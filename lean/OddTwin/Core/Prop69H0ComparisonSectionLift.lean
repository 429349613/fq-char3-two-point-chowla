module
public import OddTwin.Core.Prop69BoundaryCanonicalDegreeZero

/-! In degree zero comparison is onto exactly when every étale terminal
section of the direct image factors through the given source map. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry Abelian
open OddTwin.Prop69BoundaryCanonicalDegreeZero OddTwin.Prop69BoundaryCohomologyComparisonMap
namespace OddTwin.Prop69H0ComparisonSectionLift
noncomputable section
universe u
variable {X : Scheme.{u}}
variable {F : Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}}
variable {G : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}

theorem comparison_zero_surjective_iff_sections (a : F ⟶ (directAb X).obj G) :
    Function.Surjective (cohomologyComparison a 0) ↔
      ∀ y : unitSmall X ⟶ (directAb X).obj G, ∃ x : unitSmall X ⟶ F, x ≫ a = y := by
  let e := comparisonHomEquiv (Iso.refl ((directAb X).obj G))
  have he (x : unitSmall X ⟶ F) :
      cohomologyComparison a 0 (Ext.mk₀ x) = Ext.mk₀ (e (x ≫ a)) := by
    rw [comparison_mk₀]
    simp [e, comparisonHomEquiv]
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := h (Ext.mk₀ (e y))
    refine ⟨Ext.addEquiv₀ z, e.injective ?_⟩
    apply Ext.addEquiv₀.symm.injective
    change Ext.mk₀ (e (Ext.addEquiv₀ z ≫ a)) = Ext.mk₀ (e y)
    rwa [← he, Ext.mk₀_addEquiv₀_apply]
  · intro h z
    obtain ⟨x,hx⟩ := h (e.symm (Ext.addEquiv₀ z))
    refine ⟨Ext.mk₀ x, ?_⟩
    rw [he, hx, e.apply_symm_apply, Ext.mk₀_addEquiv₀_apply]

end
end OddTwin.Prop69H0ComparisonSectionLift
