module

public import OddTwin.Core.Prop69ProperSpaceBoundaryCohomology

/-! The open trace on actual tests of the proper ambient space is the
preimage of the literal open Kummer cover, not a substitute open locus. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69PositiveMarkProperBaseChange
open OddTwin.Prop69ActualBoundaryZeroExtension
open OddTwin.Prop69BoundarySectionNaturality

namespace OddTwin.Prop69ProperSpaceOpenTrace

noncomputable section
universe u

variable (K L : Type u) [Field K] [CommRing L] [Algebra K L]

theorem properTestInterior_eq {U : Scheme.{u}} (a : U ⟶ ModelL K L) :
    testInterior (𝟙 (ModelL K L)) (boundaryImmersion K L) a =
      (pullback.fst a (𝟙 (ModelL K L)) ≫ a) ⁻¹' Set.range (openImmersion K L) := by
  rw [testInterior, boundaryPullback_range, boundary_exact, Set.preimage_compl, compl_compl]
  have h : pullback.snd a (𝟙 (ModelL K L)) = pullback.fst a (𝟙 (ModelL K L)) ≫ a := by
    simpa only [Category.comp_id] using
      (pullback.condition (f := a) (g := 𝟙 (ModelL K L))).symm
  rw [h]

theorem properTestInterior_deck_invariant {U : Scheme.{u}} (a : U ⟶ ModelL K L) :
    (pullback.fst a (𝟙 (ModelL K L)) ≫ a ≫ deckL K L) ⁻¹'
        Set.range (openImmersion K L) =
      testInterior (𝟙 (ModelL K L)) (boundaryImmersion K L) a := by
  rw [properTestInterior_eq]
  have h : (deckL K L) ⁻¹' Set.range (openImmersion K L) =
      Set.range (openImmersion K L) := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨openDeckL K L z,?_⟩
      have e := congrArg (fun m : OpenL K L ⟶ ModelL K L => m z)
        (deckL_open_commutes K L)
      change openImmersion K L (openDeckL K L z) =
        deckL K L (openImmersion K L z) at e
      rw [e,hz]
      exact congrArg (fun m : ModelL K L ⟶ ModelL K L => m x) (deckL_square K L)
    · rintro ⟨z,rfl⟩
      refine ⟨openDeckL K L z,?_⟩
      exact congrArg (fun m : OpenL K L ⟶ ModelL K L => m z) (deckL_open_commutes K L)
  rw [← Category.assoc]
  change (pullback.fst a (𝟙 (ModelL K L)) ≫ a) ⁻¹'
    ((deckL K L) ⁻¹' Set.range (openImmersion K L)) = _
  rw [h]

end
end OddTwin.Prop69ProperSpaceOpenTrace
