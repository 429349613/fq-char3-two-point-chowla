module

public import OddTwin.Core.Prop69TopologicalZeroExtension
public import OddTwin.Core.Prop69BoundaryFiniteSignSystem
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Finite boundary-vanishing coefficients on each actual pro-étale test
are precisely the ambient zero extensions of sections vanishing near the
pulled-back complement. This is before passage to derived cohomology. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryDeckKernel OddTwin.Prop69BoundaryFiniteSignSystem
open OddTwin.Prop69TopologicalZeroExtension OddTwin.Prop69ZeroBoundarySheaf

namespace OddTwin.Prop69ActualBoundaryZeroExtension

noncomputable section
universe u

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y) {U : Scheme.{u}} (a : U ⟶ X)

theorem boundaryPullback_isPullback :
    IsPullback (boundaryPullback f i a) (pullback.snd a (i ≫ f))
      (pullback.snd a f) i := by
  refine IsPullback.of_right ?_ (by simp [boundaryPullback]) (IsPullback.of_hasPullback a f)
  simpa [boundaryPullback] using (IsPullback.of_hasPullback a (i ≫ f))

theorem boundaryPullback_closedImmersion [IsClosedImmersion i] :
    IsClosedImmersion (boundaryPullback f i a) :=
  MorphismProperty.of_isPullback (boundaryPullback_isPullback f i a).flip inferInstance

def testInterior : Set (pullback a f : Scheme) := (Set.range (boundaryPullback f i a))ᶜ

theorem testInterior_isOpen [IsClosedImmersion i] : IsOpen (testInterior f i a) := by
  have : IsClosedImmersion (boundaryPullback f i a) := boundaryPullback_closedImmersion f i a
  exact (boundaryPullback f i a).isClosedEmbedding.isClosed_range.isOpen_compl

variable (ℓ n : ℕ) [Fact ℓ.Prime]
local instance : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
omit [Fact ℓ.Prime] in
theorem testFiniteKernel_iff (V : X.ProEt)
    (g : C((pullback V.hom f : Scheme), ZMod (ℓ ^ n))) :
    (g : ((evalAt V).obj (finiteSections ℓ n f))) ∈
        ((evalAt V).map (finiteRestriction ℓ n f i)).hom.ker ↔
      ∀ x ∉ testInterior f i V.hom, g x = 0 := by
  change g.comp (boundaryPullback f i V.hom).base.hom = 0 ↔ _
  constructor
  · intro hg x hx
    have h₀ : x ∈ Set.range (boundaryPullback f i V.hom) := by
      simpa [testInterior] using hx
    obtain ⟨z,rfl⟩ := h₀
    exact congrArg (fun c : C((pullback V.hom (i ≫ f) : Scheme),ZMod (ℓ ^ n)) => c z) hg
  · intro hg
    ext z
    apply hg
    simp only [testInterior,Set.notMem_compl_iff]
    exact ⟨z,rfl⟩

omit [Fact ℓ.Prime] in
theorem test_zeroExtension [IsClosedImmersion i] (g : C(testInterior f i a,ZMod (ℓ ^ n)))
    (hg : nearComplement g) :
    ∃ w : C((pullback a f : Scheme), ZMod (ℓ ^ n)),
      (∀ x ∉ testInterior f i a, w x = 0) ∧ restrictOpen w = g := by
  let w : C((pullback a f : Scheme),ZMod (ℓ ^ n)) :=
    ⟨zeroExtension g, continuous_zeroExtension (testInterior_isOpen f i a) g hg⟩
  refine ⟨w, fun _ h => zeroExtension_outside g h, ?_⟩
  ext x
  exact zeroExtension_inside g x.2

end
end OddTwin.Prop69ActualBoundaryZeroExtension
