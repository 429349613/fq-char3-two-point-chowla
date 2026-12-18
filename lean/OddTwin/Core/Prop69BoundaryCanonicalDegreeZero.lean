module

public import OddTwin.Core.Prop69BoundaryCohomologyComparisonMap

/-! The canonical all-degree comparison arrow is bijective in degree zero.
No higher-degree isomorphism is inferred. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Abelian Limits
open OddTwin.Prop69BoundaryCohomologyComparisonMap
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69SmallEtaleBoundaryLES
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ProperCohomologySplit

namespace OddTwin.Prop69BoundaryCanonicalDegreeZero

noncomputable section
universe u
variable {X : Scheme.{u}}
variable {F : Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}}
variable {G : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}

abbrev unitSmall (X : Scheme.{u}) :=
  (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u+1}).obj (AddCommGrpCat.of (ULift ℤ))

abbrev unitProetale (X : Scheme.{u}) :=
  (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj (AddCommGrpCat.of (ULift ℤ))

abbrev inverseConstantUnitIso (X : Scheme.{u}) : (inverseAb X).obj (unitSmall X) ≅ unitProetale X :=
  (inverseAbConstant X).app (AddCommGrpCat.of (ULift ℤ))

def comparisonHomEquiv (a : F ≅ (directAb X).obj G) :
    (unitSmall X ⟶ F) ≃ (unitProetale X ⟶ G) where
  toFun f := (inverseConstantUnitIso X).inv ≫ ((inverseAbAdj X).homEquiv _ _).symm (f ≫ a.hom)
  invFun g := (inverseAbAdj X).homEquiv _ _ ((inverseConstantUnitIso X).hom ≫ g) ≫ a.inv
  left_inv f := by simp
  right_inv g := by simp

theorem comparison_mk₀ (a : F ⟶ (directAb X).obj G) (b : unitSmall X ⟶ F) :
    cohomologyComparison a 0 (Ext.mk₀ b) =
      Ext.mk₀ ((inverseConstantUnitIso X).inv ≫
        ((inverseAbAdj X).homEquiv _ _).symm (b ≫ a)) := by
  rw [(inverseAbAdj X).homEquiv_naturality_left_symm b a]
  simp [cohomologyComparison, cohomologyComparisonFromAdjoint, Ext.precomp, Ext.postcomp,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]

theorem comparison_zero_bijective (a : F ≅ (directAb X).obj G) :
    Function.Bijective (cohomologyComparison a.hom 0) := by
  let e : F.H 0 ≃ G.H 0 :=
    Ext.addEquiv₀.toEquiv.trans ((comparisonHomEquiv a).trans Ext.addEquiv₀.symm.toEquiv)
  convert e.bijective using 1
  funext x
  change cohomologyComparison a.hom 0 x =
    Ext.mk₀ ((inverseConstantUnitIso X).inv ≫
      ((inverseAbAdj X).homEquiv _ _).symm (Ext.addEquiv₀ x ≫ a.hom))
  simpa only [Ext.mk₀_addEquiv₀_apply] using comparison_mk₀ a.hom (Ext.addEquiv₀ x)

variable {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

theorem boundaryComparison_zero_bijective : Function.Bijective (boundaryComparison i A 0) :=
  comparison_zero_bijective (liftedBoundaryRestrictionIso i A).symm

end
end OddTwin.Prop69BoundaryCanonicalDegreeZero
