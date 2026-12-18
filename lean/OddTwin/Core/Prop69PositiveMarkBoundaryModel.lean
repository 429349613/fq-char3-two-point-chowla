module

public import OddTwin.Core.Prop69PositiveMarkCompactification
public import OddTwin.Core.Prop69BoundaryDeckKernel

/-! The integral sign coefficient of the genuine proper boundary model
for the literal positive-mark scheme. Identification with classical
compactly supported étale cohomology remains a separate assertion. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69PositiveMarkCompactification
open OddTwin.Prop69BoundaryDeckKernel

namespace OddTwin.Prop69PositiveMarkBoundaryModel

noncomputable section
universe u

variable (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The actual pro-étale sign sheaf obtained by requiring boundary
vanishing and anti-invariance under the extended deck involution. -/
def signOnProperModel :
    Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of K))) Ab.{u} :=
  boundarySignSheaf (compactToBase K) (compactBoundaryImmersion K)
    (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
    (compactBoundaryDeck_commutes K) ℓ

def ProperBoundarySignCohomology (n : ℕ) : Type (u+1) :=
  BoundaryModelSignCohomology (compactToBase K) (compactBoundaryImmersion K)
    (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
    (compactBoundaryDeck_commutes K) ℓ n

/-- The extended involution acts on the boundary-vanishing coefficient
itself, not just on the open affine coordinate ring. -/
theorem boundaryVanishingDeck_square :
    boundaryKernelDeck (compactToBase K) (compactBoundaryImmersion K)
        (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
        (compactBoundaryDeck_commutes K) ℓ ≫
      boundaryKernelDeck (compactToBase K) (compactBoundaryImmersion K)
        (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
        (compactBoundaryDeck_commutes K) ℓ = 𝟙 _ :=
  boundaryKernelDeck_sq (compactToBase K) (compactBoundaryImmersion K)
    (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
    (compactBoundaryDeck_commutes K) ℓ (compactDeck_square K)

end
end OddTwin.Prop69PositiveMarkBoundaryModel
