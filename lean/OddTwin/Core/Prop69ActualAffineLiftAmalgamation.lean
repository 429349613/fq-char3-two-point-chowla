module

public import OddTwin.Core.Prop69ProetaleAffineSingletonGlue
public import OddTwin.Core.Prop69DescendedAffineLiftLabels

/-!
# The actual quotient lift on the descended finite étale affine scheme

The labels on the finite product correct the original local lift.
The corrected lift has equal restrictions to the literal double
overlap of the affine pullback, so the actual sheaf glues it to the
descended finite étale affine test.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAffineLiftDescent OddTwin.Prop69ProetaleAffineSingletonGlue
open OddTwin.Prop69DescendedAffineLiftLabels OddTwin.Prop69ActualAbsoluteLiftCech
open OddTwin.Prop69AbsoluteQuotientLiftFibers OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69TranslationCechCoaction
open scoped TensorProduct

namespace OddTwin.Prop69ActualAffineLiftAmalgamation

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section Naturality

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U]

theorem tensorMap_natural {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (f : B →ₐ[R] T) (k : C →ₐ[R] T) (q : T →ₐ[R] U) :
    (tensorMap (q.comp f) (q.comp k)) = q.comp (tensorMap f k) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable {A : Type u} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]

theorem coordinateMap_natural [Module.FaithfullyFlat R S]
    {c : C(PrimeSpectrum (Overlap R S),A)} (hc : TranslationCechLaws c)
    (f : S →ₐ[R] T) (k : D (c := c) →ₐ[R] T) (q : T →ₐ[R] U) :
    coordinateMap hc (q.comp f) (q.comp k) = q.comp (coordinateMap hc f k) := by
  simp only [coordinateMap, tensorMap_natural, AlgHom.comp_assoc]

theorem coordinateLabel_natural [Module.FaithfullyFlat R S]
    {c : C(PrimeSpectrum (Overlap R S),A)} (hc : TranslationCechLaws c)
    (f : S →ₐ[R] T) (k : D (c := c) →ₐ[R] T) (q : T →ₐ[R] U) :
    pullSection q.toRingHom (coordinateLabel hc f k) = coordinateLabel hc (q.comp f) (q.comp k) := by
  unfold coordinateLabel
  rw [coordinateMap_natural]
  ext x
  simp only [pullSection, productMapLabel, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rfl

end Naturality

section Descended

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [WeaklyEtale (affineBase R S)] [Surjective (affineBase R S)]
variable {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
variable {Z : Scheme.{u}} (i : Z ⟶ Spec (CommRingCat.of R))
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]
variable {s : (Q₀ i A).obj.obj (op (T₀ (Spec (CommRingCat.of R))))}
variable (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S)))

local notation "D₀" => actualAffineLiftAlgebra R S i A p
local notation "E₀" => S ⊗[R] D₀
local notation "C₀'" => actualAffineTranslation R S i A p
local notation "HC" => actualAffineTranslation_laws R S i A p
local instance : Module.FaithfullyFlat R S := affineBase_faithfullyFlat R S

local instance : Algebra D₀ E₀ := Algebra.TensorProduct.rightAlgebra
local instance : IsScalarTower R D₀ E₀ := Algebra.TensorProduct.right_isScalarTower

instance descended_etale : Etale (affineBase R D₀) := by
  rw [affineBase, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr (actualAffineLift_finite_etale R S i A p).2

instance descended_weaklyEtale : WeaklyEtale (affineBase R D₀) := inferInstance
instance split_to_descended_weaklyEtale : WeaklyEtale (affineBase D₀ E₀) := weaklyEtale_tensor_right R
instance split_to_descended_surjective : Surjective (affineBase D₀ E₀) := surjective_tensor_right R

instance split_overlap_weaklyEtale : WeaklyEtale (affineBase R (E₀ ⊗[D₀] E₀)) :=
  weaklyEtale_affineBase_comp R D₀ (E₀ ⊗[D₀] E₀)

variable [WeaklyEtale (affineBase R T)] [WeaklyEtale (affineBase R U)]

/-- The chosen lift plus the finite-product label on this affine test. -/
def correctedLift (f : S →ₐ[R] T) (k : D₀ →ₐ[R] T) :
    liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R T)) :=
  fiberTranslate (absolutePushout i A) (restrictActualLift i A (affineArrow R f) p)
    ⟨coordinateLabel HC f k⟩

omit [DiscreteTopology A] [Fintype A] [DecidableEq A] in
theorem restrictActualLift_translate {X Z' : Scheme.{u}} (j : Z' ⟶ X)
    {t : (Q₀ j A).obj.obj (op (T₀ X))} {V W : X.ProEt} (f : W ⟶ V)
    (z : liftFiber (absolutePushout j A) (quotientSectionAt j A t V))
    (a : (absolutePushout j A).X₁.obj.obj (op V)) :
    restrictActualLift j A f (fiberTranslate (absolutePushout j A) z a) =
      fiberTranslate (absolutePushout j A) (restrictActualLift j A f z)
        ((absolutePushout j A).X₁.obj.map f.op a) := by
  apply Subtype.ext
  have h := congrArg Subtype.val (fiberRestrict_translate (absolutePushout j A) f.op z a)
  exact h

theorem correctedLift_natural (f : S →ₐ[R] T) (k : D₀ →ₐ[R] T) (q : T →ₐ[R] U) :
    restrictActualLift i A (affineArrow R q) (correctedLift R S i A p f k) =
      correctedLift R S i A p (q.comp f) (q.comp k) := by
  unfold correctedLift
  rw [restrictActualLift_translate, restrictActualLift_comp, affineArrow_comp]
  exact congrArg (fun a : C(PrimeSpectrum U,A) => fiberTranslate (absolutePushout i A)
    (restrictActualLift i A (affineArrow R (q.comp f)) p) ⟨a⟩) (coordinateLabel_natural HC f k q)

theorem correctedLift_independent (f g : S →ₐ[R] T) (k : D₀ →ₐ[R] T) :
    correctedLift R S i A p f k = correctedLift R S i A p g k := by
  let F := tensorMap f g
  have h1 : F.comp (incl1 R S) = f := AlgHom.ext fun x => by
    change f x * g 1 = f x
    rw [map_one, mul_one]
  have h2 : F.comp (incl2 R S) = g := AlgHom.ext fun x => by
    change f 1 * g x = g x
    rw [map_one, one_mul]
  have hC := pull_actualAffineTranslation R S i A p F
  rw [h1,h2] at hC
  let d : C(PrimeSpectrum T, A) := cechDifference i A (affineArrow R f) (affineArrow R g) p
  have h : coordinateLabel HC f k = d + coordinateLabel HC g k := by
    have hd : d = pullSection F.toRingHom C₀' := hC.symm
    rw [hd]
    ext x
    have hx := coordinateLabel_relation HC f g k x
    exact hx.trans (add_comm _ _)
  unfold correctedLift
  rw [h]
  let a : (absolutePushout i A).X₁.obj.obj (op (affineTest R T)) :=
    ⟨cechDifference i A (affineArrow R f) (affineArrow R g) p⟩
  let b : (absolutePushout i A).X₁.obj.obj (op (affineTest R T)) := ⟨coordinateLabel HC g k⟩
  change fiberTranslate (absolutePushout i A) (restrictActualLift i A (affineArrow R f) p) (a+b) =
    fiberTranslate (absolutePushout i A) (restrictActualLift i A (affineArrow R g) p) b
  rw [fiberTranslate_add]
  have ha : a = fiberDifference (absolutePushout i A) (absolutePushout_shortExact i A)
      (restrictActualLift i A (affineArrow R f) p) (restrictActualLift i A (affineArrow R g) p) := rfl
  rw [ha, fiberTranslate_difference]

theorem correctedLift_map_eq_of_comp_eq
    (j : S →ₐ[R] T) (k : D₀ →ₐ[R] T) (f g : T →ₐ[R] U)
    (hk : f.comp k = g.comp k) :
    (absolutePushout i A).X₂.obj.map (affineArrow R f).op (correctedLift R S i A p j k).val =
      (absolutePushout i A).X₂.obj.map (affineArrow R g).op (correctedLift R S i A p j k).val := by
  have h1 : (absolutePushout i A).X₂.obj.map (affineArrow R f).op (correctedLift R S i A p j k).val =
      (correctedLift R S i A p (f.comp j) (f.comp k)).val :=
    congrArg Subtype.val (correctedLift_natural R S i A p j k f)
  have h2 : (absolutePushout i A).X₂.obj.map (affineArrow R g).op (correctedLift R S i A p j k).val =
      (correctedLift R S i A p (g.comp j) (g.comp k)).val :=
    congrArg Subtype.val (correctedLift_natural R S i A p j k g)
  rw [h1, h2, hk]
  exact congrArg Subtype.val (correctedLift_independent R S i A p _ _ _)

/-- The corrected lift on the literal affine pullback of the descended test. -/
def splitLift : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R E₀)) :=
  correctedLift R S i A p (Algebra.TensorProduct.includeLeft : S →ₐ[R] E₀)
    (Algebra.TensorProduct.includeRight : D₀ →ₐ[R] E₀)

theorem splitLift_agrees :
    (absolutePushout i A).X₂.obj.map (doubleProj1 R D₀ E₀).op (splitLift R S i A p).val =
      (absolutePushout i A).X₂.obj.map (doubleProj2 R D₀ E₀).op (splitLift R S i A p).val := by
  let j : S →ₐ[R] E₀ := Algebra.TensorProduct.includeLeft
  let k : D₀ →ₐ[R] E₀ := Algebra.TensorProduct.includeRight
  let f : E₀ →ₐ[D₀] E₀ ⊗[D₀] E₀ := Algebra.TensorProduct.includeLeft
  let g : E₀ →ₐ[D₀] E₀ ⊗[D₀] E₀ := Algebra.TensorProduct.includeRight
  have hk : (f.restrictScalars R).comp k = (g.restrictScalars R).comp k :=
    AlgHom.ext fun d => (f.commutes d).trans (g.commutes d).symm
  have hE₀ : WeaklyEtale (affineBase R E₀) := weaklyEtale_affineBase_comp R D₀ E₀
  have hE₀₂ : WeaklyEtale (affineBase R (E₀ ⊗[D₀] E₀)) := split_overlap_weaklyEtale R S i A p
  have hf : doubleProj1 R D₀ E₀ = affineArrow R (f.restrictScalars R) := rfl
  have hg : doubleProj2 R D₀ E₀ = affineArrow R (g.restrictScalars R) := rfl
  have hs : splitLift R S i A p = correctedLift R S i A p j k := rfl
  rw [hf, hg, hs]
  exact @correctedLift_map_eq_of_comp_eq R S _ _ _ _ _ E₀ (E₀ ⊗[D₀] E₀) _ _ _ _ Z i A _ _ _ _ _ _ s p
    hE₀ hE₀₂ j k (f.restrictScalars R) (g.restrictScalars R) hk

theorem split_to_descended_cover :
    Sieve.generate (Presieve.singleton (affineCoverArrow R D₀ E₀)) ∈
      Scheme.ProEt.topology (Spec (CommRingCat.of R)) (affineTest R D₀) := by
  let : WeaklyEtale (affineCoverArrow R D₀ E₀).left := split_to_descended_weaklyEtale R S i A p
  let : Surjective (affineCoverArrow R D₀ E₀).left := split_to_descended_surjective R S i A p
  let : AlgebraicGeometry.QuasiCompact (affineCoverArrow R D₀ E₀).left :=
    inferInstanceAs (AlgebraicGeometry.QuasiCompact (affineBase D₀ E₀))
  exact pro_singleton_cover _

/-- The actual lift descends to the literal finite étale algebra built from it. -/
theorem descended_has_lift :
    Nonempty (liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R D₀))) := by
  let F := (absolutePushout i A).X₂
  let Q := (absolutePushout i A).X₃
  let f := affineCoverArrow R D₀ E₀
  have hcover := split_to_descended_cover R S i A p
  obtain ⟨q,hq⟩ := affineSingleton_amalgamate R D₀ E₀ F hcover
    (splitLift R S i A p).val (splitLift_agrees R S i A p)
  refine ⟨⟨q, ?_⟩⟩
  apply sheaf_singleton_injective Q f hcover
  rw [← NatTrans.naturality_apply, hq, (splitLift R S i A p).property, quotientSectionAt_naturality]

end Descended
end
end OddTwin.Prop69ActualAffineLiftAmalgamation
