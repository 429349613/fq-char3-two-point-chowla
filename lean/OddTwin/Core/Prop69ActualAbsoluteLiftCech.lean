module

public import OddTwin.Core.Prop69AbsoluteQuotientLiftFibers
public import OddTwin.Core.Prop69FiniteTorsorTranslationAlgebra

/-!
# The Čech translation of an actual absolute quotient lift

From a lift on one literal pro-étale test, any two pulls of that lift
differ by a genuine continuous coefficient section. The section
satisfies the Čech law and commutes with restriction. On an affine
overlap its finite product algebra automorphism is the one determined
by the clopen coefficient fibers. No assertion is made about choosing
the test to be an étale cover.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69AbsoluteQuotientLiftFibers OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69EtaleProetaleBoundaryRestriction
open OddTwin.Prop69FiniteTorsorTranslationAlgebra

namespace OddTwin.Prop69ActualAbsoluteLiftCech

noncomputable section
universe u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Generic

variable {C : Type u} [Category C] {J : GrothendieckTopology C}
variable (S : ShortComplex (Sheaf J Ab.{w}))

theorem fiberTranslate_add {V : Cᵒᵖ} {s : S.X₃.obj.obj V} (p : liftFiber S s)
    (a b : S.X₁.obj.obj V) :
    fiberTranslate S p (a+b) = fiberTranslate S (fiberTranslate S p a) b := by
  apply Subtype.ext
  change p.val + (S.f.hom.app V).hom (a+b) =
    p.val + (S.f.hom.app V).hom a + (S.f.hom.app V).hom b
  rw [map_add, add_assoc]

variable [HasSheafify J Ab.{w}]

/-- The unique kernel section carrying a chosen first lift to the second. -/
def fiberDifference (h : S.ShortExact) {V : Cᵒᵖ} {s : S.X₃.obj.obj V}
    (p q : liftFiber S s) : S.X₁.obj.obj V :=
  (fiberTranslateEquiv S h p).symm q

theorem fiberTranslate_difference (h : S.ShortExact) {V : Cᵒᵖ} {s : S.X₃.obj.obj V}
    (p q : liftFiber S s) : fiberTranslate S p (fiberDifference S h p q) = q :=
  (fiberTranslateEquiv S h p).apply_symm_apply q

theorem fiberDifference_restrict (h : S.ShortExact) {V W : Cᵒᵖ}
    (f : V ⟶ W) {s : S.X₃.obj.obj V} (p q : liftFiber S s) :
    S.X₁.obj.map f (fiberDifference S h p q) =
      fiberDifference S h (fiberRestrict S f p) (fiberRestrict S f q) := by
  apply (fiberTranslate_bijective S h (fiberRestrict S f p)).1
  rw [← fiberRestrict_translate, fiberTranslate_difference, fiberTranslate_difference]

theorem fiberDifference_of_val_eq (h : S.ShortExact) {V : Cᵒᵖ} {s t : S.X₃.obj.obj V}
    (p q : liftFiber S s) (p' q' : liftFiber S t)
    (hp : p.val = p'.val) (hq : q.val = q'.val) :
    fiberDifference S h p q = fiberDifference S h p' q' := by
  have he : s = t := p.property.symm.trans
    ((congrArg (fun a : S.X₂.obj.obj V => S.g.hom.app V a) hp).trans p'.property)
  subst t
  rw [show p = p' from Subtype.ext hp, show q = q' from Subtype.ext hq]

theorem fiberDifference_cocycle (h : S.ShortExact) {V : Cᵒᵖ} {s : S.X₃.obj.obj V}
    (p q r : liftFiber S s) :
    fiberDifference S h p q + fiberDifference S h q r = fiberDifference S h p r := by
  apply (fiberTranslate_bijective S h p).1
  rw [fiberTranslate_add, fiberTranslate_difference, fiberTranslate_difference, fiberTranslate_difference]

end Generic

section Actual

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

def proFinalIsTerminal : IsTerminal (proFinal (X := X)) :=
  IsTerminal.isTerminalObj (siteInclusion X) _ terminalIsTerminal

abbrev absoluteQuotient := (absolutePushout i A).X₃

def quotientSectionAt (s : (Q₀ i A).obj.obj (op (T₀ X))) (V : X.ProEt) :
    (absoluteQuotient i A).obj.obj (op V) :=
  (absoluteQuotient i A).obj.map ((proFinalIsTerminal (X := X)).from V).op s

theorem quotientSectionAt_naturality (s : (Q₀ i A).obj.obj (op (T₀ X)))
    {V W : X.ProEt} (f : W ⟶ V) :
    (absoluteQuotient i A).obj.map f.op (quotientSectionAt i A s V) = quotientSectionAt i A s W := by
  have h : f ≫ (proFinalIsTerminal (X := X)).from V = (proFinalIsTerminal (X := X)).from W :=
    (proFinalIsTerminal (X := X)).hom_ext _ _
  unfold quotientSectionAt
  rw [← h, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

def restrictActualLift {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W : X.ProEt} (f : W ⟶ V) (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    liftFiber (absolutePushout i A) (quotientSectionAt i A s W) :=
  ⟨(fiberRestrict (absolutePushout i A) f.op p).val,
    (fiberRestrict (absolutePushout i A) f.op p).property.trans (quotientSectionAt_naturality i A s f)⟩

/-- The genuine continuous translation between two pullbacks of a
chosen absolute quotient lift on the actual site. -/
def cechDifference {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W : X.ProEt} (f g : W ⟶ V) (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    C(W.left,A) :=
  (fiberDifference (absolutePushout i A) (absolutePushout_shortExact i A)
    (restrictActualLift i A f p) (restrictActualLift i A g p)).down

theorem cechDifference_cocycle {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W : X.ProEt} (f g h : W ⟶ V) (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    cechDifference i A f g p + cechDifference i A g h p = cechDifference i A f h p :=
  congrArg ULift.down (fiberDifference_cocycle (absolutePushout i A) (absolutePushout_shortExact i A)
    (restrictActualLift i A f p) (restrictActualLift i A g p) (restrictActualLift i A h p))

theorem restrictActualLift_comp {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W U : X.ProEt} (f : W ⟶ V) (k : U ⟶ W)
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    restrictActualLift i A k (restrictActualLift i A f p) = restrictActualLift i A (k ≫ f) p := by
  apply Subtype.ext
  change (absolutePushout i A).X₂.obj.map k.op ((absolutePushout i A).X₂.obj.map f.op p.val) =
    (absolutePushout i A).X₂.obj.map (k ≫ f).op p.val
  rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

theorem cechDifference_restrict {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W U : X.ProEt} (f g : W ⟶ V) (k : U ⟶ W)
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    (cechDifference i A f g p).comp k.left.base.hom =
      cechDifference i A (k ≫ f) (k ≫ g) p := by
  let h := absolutePushout_shortExact i A
  unfold cechDifference
  rw [← restrictActualLift_comp i A f k p, ← restrictActualLift_comp i A g k p]
  have he := fiberDifference_restrict (absolutePushout i A) h k.op
    (restrictActualLift i A f p) (restrictActualLift i A g p)
  refine congrArg ULift.down (he.trans ?_)
  apply fiberDifference_of_val_eq
  · rfl
  · rfl

theorem cechDifference_self {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {V W : X.ProEt} (f : W ⟶ V)
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    cechDifference i A f f p = 0 := by
  have h := cechDifference_cocycle i A f f f p
  exact add_left_cancel (h.trans (add_zero _).symm)

variable [Fintype A] [DecidableEq A] [DiscreteTopology A]

/-- The actual finite product algebra transition on a literal affine
overlap, in any chosen affine identification. -/
def overlapTranslationAlgebra {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {T : Type u} [CommRing T] {V W : X.ProEt}
    (e : Spec (CommRingCat.of T) ≅ W.left)
    (f g : W ⟶ V) (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    (A → T) ≃ₐ[T] (A → T) :=
  translationAlgEquiv ((cechDifference i A f g p).comp e.hom.base.hom)

/-- In each affine test, the three actual pulled-back lifts give the
Čech product law on their finite product algebras. -/
theorem overlapTranslationAlgebra_cocycle {s : (Q₀ i A).obj.obj (op (T₀ X))}
    {T : Type u} [CommRing T] {V W : X.ProEt}
    (e : Spec (CommRingCat.of T) ≅ W.left)
    (f g h : W ⟶ V) (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s V)) :
    ((overlapTranslationAlgebra i A e f g p).toAlgHom).comp
      (overlapTranslationAlgebra i A e g h p).toAlgHom =
      (overlapTranslationAlgebra i A e f h p).toAlgHom := by
  change (translationAlg ((cechDifference i A f g p).comp e.hom.base.hom)).comp
    (translationAlg ((cechDifference i A g h p).comp e.hom.base.hom)) =
      translationAlg ((cechDifference i A f h p).comp e.hom.base.hom)
  rw [translationAlg_comp]
  congr 1
  exact congrArg (fun k : C(W.left,A) => k.comp e.hom.base.hom)
    (cechDifference_cocycle i A f g h p)

end Actual
end
end OddTwin.Prop69ActualAbsoluteLiftCech
