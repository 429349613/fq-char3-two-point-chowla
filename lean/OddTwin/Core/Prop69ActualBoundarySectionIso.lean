module

public import OddTwin.Core.Prop69ActualBoundaryZeroExtension

/-! An explicit degree-zero identification on each actual test, before a
site-theoretic extension-by-zero or a derived comparison. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryFiniteSignSystem OddTwin.Prop69TopologicalZeroExtension
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ActualBoundaryZeroExtension

namespace OddTwin.Prop69ActualBoundarySectionIso

noncomputable section
universe u

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (ℓ n : ℕ) [Fact ℓ.Prime]
local instance : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩

variable (V : X.ProEt)

omit [Fact ℓ.Prime] in
theorem finiteRestriction_nearComplement
    (w : C((pullback V.hom f : Scheme), ZMod (ℓ ^ n)))
    (hw : (w : (evalAt V).obj (finiteSections ℓ n f)) ∈
      ((evalAt V).map (finiteRestriction ℓ n f i)).hom.ker) :
    nearComplement (restrictOpen (U := testInterior f i V.hom) w) := by
  apply nearComplement_of_continuous_zeroExtension
  rw [zeroExtension_restrict w ((testFiniteKernel_iff f i ℓ n V w).mp hw)]
  exact w.continuous

/-- At each actual pro-étale test, the kernel equals interior continuous
sections that vanish near the pulled-back boundary, via zero extension. -/
def finiteEvaluationKernelEquiv [IsClosedImmersion i] :
    ((evalAt V).map (finiteRestriction ℓ n f i)).hom.ker ≃
      {g : C(testInterior f i V.hom, ZMod (ℓ ^ n)) // nearComplement g} where
  toFun w := ⟨restrictOpen w.1, finiteRestriction_nearComplement f i ℓ n V w.1 w.2⟩
  invFun z :=
    let w : C((pullback V.hom f : Scheme), ZMod (ℓ ^ n)) :=
      ⟨zeroExtension z.1, continuous_zeroExtension (testInterior_isOpen f i V.hom) z.1 z.2⟩
    ⟨w, (testFiniteKernel_iff f i ℓ n V w).mpr (fun _ hx => zeroExtension_outside z.1 hx)⟩
  left_inv w := by
    apply Subtype.ext
    change (⟨zeroExtension (restrictOpen (U := testInterior f i V.hom) w.1), _⟩ :
      C((pullback V.hom f : Scheme),ZMod (ℓ ^ n))) = w.1
    ext x
    exact congrFun (zeroExtension_restrict w.1 ((testFiniteKernel_iff f i ℓ n V w.1).mp w.2)) x
  right_inv z := by
    apply Subtype.ext
    ext x
    exact zeroExtension_inside z.1 x.2

end
end OddTwin.Prop69ActualBoundarySectionIso
