module

public import OddTwin.Core.Prop69PositiveMarkCompactification
public import OddTwin.Core.Prop69AffineFrobeniusScheme
public import OddTwin.Core.Prop69SchemeFrobenius

/-!
# The actual global Frobenius of the proper Kummer model

The p-power iterate is a genuine scheme morphism on the literal Proj
compactification. It restricts to the original affine Frobenius and
preserves the reduced closed boundary, including its scheme structure.
It commutes with both deck morphisms and lies over the scalar finite
field at the power equal to its cardinality.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite
open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69SchemeFrobenius

namespace OddTwin.Prop69PositiveMarkCompactFrobenius

noncomputable section

universe u
variable (K : Type u) [Field K]
variable (p n : ℕ) [ExpChar K p]

/-- The genuine global iteration of Frobenius on the proper projective model. -/
def compactFrobenius : CompactModel K ⟶ CompactModel K :=
  schemeFrobenius p n (compactToBase K)

/-- Frobenius on the literal reduced closed boundary. -/
def boundaryFrobenius : CompactBoundary K ⟶ CompactBoundary K :=
  schemeFrobenius p n (compactBoundaryImmersion K ≫ compactToBase K)

theorem compactFrobenius_point (x : CompactModel K) : compactFrobenius K p n x = x :=
  schemeFrobenius_point p n (compactToBase K) x

theorem compactFrobenius_boundary_commutes :
    boundaryFrobenius K p n ≫ compactBoundaryImmersion K =
      compactBoundaryImmersion K ≫ compactFrobenius K p n :=
  schemeFrobenius_natural p n _ _ (compactBoundaryImmersion K)

theorem compactFrobenius_deck_commutes :
    compactFrobenius K p n ≫ compactDeck K =
      compactDeck K ≫ compactFrobenius K p n :=
  schemeFrobenius_natural p n _ _ (compactDeck K)

theorem boundaryFrobenius_deck_commutes :
    boundaryFrobenius K p n ≫ compactBoundaryDeck K =
      compactBoundaryDeck K ≫ boundaryFrobenius K p n :=
  schemeFrobenius_natural p n _ _ (compactBoundaryDeck K)

theorem compactFrobenius_open_commutes [ExpChar (CoverRing K) p] :
    OddTwin.Prop69AffineFrobeniusScheme.affineFrobenius p n (CoverRing K) ≫ compactOpenImmersion K =
      compactOpenImmersion K ≫ compactFrobenius K p n := by
  have h := schemeFrobenius_natural p n (projection K ≫ structureMap K)
    (compactToBase K) (compactOpenImmersion K)
  rw [schemeFrobenius_affine (R := CoverRing K) p n] at h
  exact h

theorem compactFrobenius_over_finite_field [Fintype K] (hq : p ^ n = Fintype.card K) :
    compactFrobenius K p n ≫ compactToBase K = compactToBase K :=
  schemeFrobenius_over_finite_field p n (compactToBase K) hq

theorem boundaryFrobenius_over_finite_field [Fintype K] (hq : p ^ n = Fintype.card K) :
    boundaryFrobenius K p n ≫ (compactBoundaryImmersion K ≫ compactToBase K) =
      compactBoundaryImmersion K ≫ compactToBase K :=
  schemeFrobenius_over_finite_field p n _ hq

end
end OddTwin.Prop69PositiveMarkCompactFrobenius
