module

public import OddTwin.Core.Prop69ActualChartLiftDescent
public import OddTwin.Core.Prop69ActualAffineLiftAmalgamation

/-!
# Chart-level quotient lift amalgamation on an arbitrary scheme

Wires `Prop69ActualAffineLiftAmalgamation` to an arbitrary affine weakly étale
chart `b : Spec R ⟶ X` (`Prop69ActualChartLiftDescent`), proving that a local
lift on a surjective affine weakly étale test `chartTest b S` descends to a
genuine lift on the finite étale affine chart test `chartTest b D₀` with
surjective finite étale structural morphism `affineBase R D₀`.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAffineLiftDescent OddTwin.Prop69ProetaleAffineSingletonGlue
open OddTwin.Prop69DescendedAffineLiftLabels OddTwin.Prop69ActualAbsoluteLiftCech
open OddTwin.Prop69AbsoluteQuotientLiftFibers OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69TranslationCechCoaction
open OddTwin.Prop69ProetaleAffineChart OddTwin.Prop69ActualChartLiftDescent
open OddTwin.Prop69ActualAffineLiftAmalgamation
open scoped TensorProduct

namespace OddTwin.Prop69ActualChartLiftAmalgamation

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [WeaklyEtale (affineBase R S)] [Surjective (affineBase R S)]
variable {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
variable {X : Scheme.{u}} (b : Spec (CommRingCat.of R) ⟶ X) [WeaklyEtale b]
variable {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]
variable {s : (Q₀ i A).obj.obj (op (T₀ X))}
variable (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S)))

local notation "D₀" => actualChartLiftAlgebra R S b i A p
local notation "E₀" => S ⊗[R] D₀
local notation "C₀'" => actualChartTranslation R S b i A p
local notation "HC" => actualChartTranslation_laws R S b i A p
local instance : Module.FaithfullyFlat R S := affineBase_faithfullyFlat R S
local instance : Algebra D₀ E₀ := Algebra.TensorProduct.rightAlgebra
local instance : IsScalarTower R D₀ E₀ := Algebra.TensorProduct.right_isScalarTower

instance descendedChart_etale : Etale (affineBase R D₀) := by
  rw [affineBase, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr (actualChartLift_finite_etale R S b i A p).2

instance descendedChart_weaklyEtale : WeaklyEtale (affineBase R D₀) := inferInstance
instance split_to_descendedChart_weaklyEtale : WeaklyEtale (affineBase D₀ E₀) :=
  weaklyEtale_tensor_right R
instance split_to_descendedChart_surjective : Surjective (affineBase D₀ E₀) :=
  surjective_tensor_right R
instance split_chart_overlap_weaklyEtale : WeaklyEtale (affineBase R (E₀ ⊗[D₀] E₀)) :=
  weaklyEtale_affineBase_comp R D₀ (E₀ ⊗[D₀] E₀)

instance descendedChart_surjective : Surjective (affineBase R D₀) := by
  let e := actualChartLift_splitEquiv R S b i A p
  let eval : E₀ →ₐ[S] S := (Pi.evalAlgHom S (fun _ : A => S) 0).comp e.toAlgHom
  let j := Spec.map (CommRingCat.ofHom eval.toRingHom)
  have hj : j ≫ affineBase S E₀ = 𝟙 (Spec (CommRingCat.of S)) := by
    rw [affineBase]
    change Spec.map (CommRingCat.ofHom eval.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact eval.commutes x
  have hf : j ≫ affineBase R E₀ = affineBase R S := by
    rw [affineBase_comp R S E₀, ← Category.assoc, hj, Category.id_comp]
  have hs : Surjective (j ≫ affineBase R E₀) := by rw [hf]; infer_instance
  rw [affineBase_comp R D₀ E₀, ← Category.assoc] at hs
  exact @Surjective.of_comp _ _ _ (j ≫ affineBase D₀ E₀) _ hs

variable [WeaklyEtale (affineBase R T)] [WeaklyEtale (affineBase R U)]

/-- The chosen chart lift shifted by the descended finite-product coordinate label. -/
def correctedChartLift (f : S →ₐ[R] T) (k : D₀ →ₐ[R] T) :
    liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b T)) :=
  fiberTranslate (absolutePushout i A) (restrictActualLift i A (chartArrow b f) p)
    ⟨coordinateLabel HC f k⟩

theorem correctedChartLift_natural (f : S →ₐ[R] T) (k : D₀ →ₐ[R] T) (q : T →ₐ[R] U) :
    restrictActualLift i A (chartArrow b q) (correctedChartLift R S b i A p f k) =
      correctedChartLift R S b i A p (q.comp f) (q.comp k) := by
  unfold correctedChartLift
  rw [restrictActualLift_translate, restrictActualLift_comp, chartArrow_comp]
  exact congrArg (fun a : C(PrimeSpectrum U, A) => fiberTranslate (absolutePushout i A)
    (restrictActualLift i A (chartArrow b (q.comp f)) p) ⟨a⟩) (coordinateLabel_natural HC f k q)

theorem correctedChartLift_independent (f g : S →ₐ[R] T) (k : D₀ →ₐ[R] T) :
    correctedChartLift R S b i A p f k = correctedChartLift R S b i A p g k := by
  let F := tensorMap f g
  have h1 : F.comp (incl1 R S) = f := AlgHom.ext fun x => by
    change f x * g 1 = f x
    rw [map_one, mul_one]
  have h2 : F.comp (incl2 R S) = g := AlgHom.ext fun x => by
    change f 1 * g x = g x
    rw [map_one, one_mul]
  have hC := pull_actualChartTranslation R S b i A p F
  rw [h1, h2] at hC
  let d : C(PrimeSpectrum T, A) := cechDifference i A (chartArrow b f) (chartArrow b g) p
  have h : coordinateLabel HC f k = d + coordinateLabel HC g k := by
    have hd : d = pullSection F.toRingHom C₀' := hC.symm
    rw [hd]
    ext x
    have hx := coordinateLabel_relation HC f g k x
    exact hx.trans (add_comm _ _)
  unfold correctedChartLift
  rw [h]
  let a : (absolutePushout i A).X₁.obj.obj (op (chartTest b T)) :=
    ⟨cechDifference i A (chartArrow b f) (chartArrow b g) p⟩
  let c : (absolutePushout i A).X₁.obj.obj (op (chartTest b T)) := ⟨coordinateLabel HC g k⟩
  change fiberTranslate (absolutePushout i A) (restrictActualLift i A (chartArrow b f) p) (a + c) =
    fiberTranslate (absolutePushout i A) (restrictActualLift i A (chartArrow b g) p) c
  rw [fiberTranslate_add]
  have ha : a = fiberDifference (absolutePushout i A) (absolutePushout_shortExact i A)
      (restrictActualLift i A (chartArrow b f) p) (restrictActualLift i A (chartArrow b g) p) := rfl
  rw [ha, fiberTranslate_difference]

theorem correctedChartLift_map_eq_of_comp_eq
    (j : S →ₐ[R] T) (k : D₀ →ₐ[R] T) (f g : T →ₐ[R] U)
    (hk : f.comp k = g.comp k) :
    (absolutePushout i A).X₂.obj.map (chartArrow b f).op (correctedChartLift R S b i A p j k).val =
      (absolutePushout i A).X₂.obj.map (chartArrow b g).op (correctedChartLift R S b i A p j k).val := by
  have h1 : (absolutePushout i A).X₂.obj.map (chartArrow b f).op
      (correctedChartLift R S b i A p j k).val =
      (correctedChartLift R S b i A p (f.comp j) (f.comp k)).val :=
    congrArg Subtype.val (correctedChartLift_natural R S b i A p j k f)
  have h2 : (absolutePushout i A).X₂.obj.map (chartArrow b g).op
      (correctedChartLift R S b i A p j k).val =
      (correctedChartLift R S b i A p (g.comp j) (g.comp k)).val :=
    congrArg Subtype.val (correctedChartLift_natural R S b i A p j k g)
  rw [h1, h2, hk]
  exact congrArg Subtype.val (correctedChartLift_independent R S b i A p _ _ _)

/-- The corrected lift on the affine pullback `chartTest b (S ⊗[R] D₀)`. -/
def splitChartLift : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b E₀)) :=
  correctedChartLift R S b i A p (Algebra.TensorProduct.includeLeft : S →ₐ[R] E₀)
    (Algebra.TensorProduct.includeRight : D₀ →ₐ[R] E₀)

theorem splitChartLift_agrees :
    (absolutePushout i A).X₂.obj.map (chartDouble1 b D₀ (T := E₀)).op
      (splitChartLift R S b i A p).val =
      (absolutePushout i A).X₂.obj.map (chartDouble2 b D₀ (T := E₀)).op
        (splitChartLift R S b i A p).val := by
  let j : S →ₐ[R] E₀ := Algebra.TensorProduct.includeLeft
  let k : D₀ →ₐ[R] E₀ := Algebra.TensorProduct.includeRight
  let f : E₀ →ₐ[D₀] E₀ ⊗[D₀] E₀ := Algebra.TensorProduct.includeLeft
  let g : E₀ →ₐ[D₀] E₀ ⊗[D₀] E₀ := Algebra.TensorProduct.includeRight
  have hk : (f.restrictScalars R).comp k = (g.restrictScalars R).comp k :=
    AlgHom.ext fun d => (f.commutes d).trans (g.commutes d).symm
  have hE₀ : WeaklyEtale (affineBase R E₀) := weaklyEtale_affineBase_comp R D₀ E₀
  have hE₀₂ : WeaklyEtale (affineBase R (E₀ ⊗[D₀] E₀)) := split_chart_overlap_weaklyEtale R S b i A p
  have hf : chartDouble1 b D₀ (T := E₀) = chartArrow b (f.restrictScalars R) := rfl
  have hg : chartDouble2 b D₀ (T := E₀) = chartArrow b (g.restrictScalars R) := rfl
  have hs : splitChartLift R S b i A p = correctedChartLift R S b i A p j k := rfl
  rw [hf, hg, hs]
  exact @correctedChartLift_map_eq_of_comp_eq R S _ _ _ _ _ E₀ (E₀ ⊗[D₀] E₀) _ _ _ _ X b _ Z i A
    _ _ _ _ _ _ s p hE₀ hE₀₂ j k (f.restrictScalars R) (g.restrictScalars R) hk

theorem split_to_descended_chart_cover :
    Sieve.generate (Presieve.singleton (chartCoverArrow b D₀ (T := E₀))) ∈
      Scheme.ProEt.topology X (chartTest b D₀) := by
  let : WeaklyEtale (chartCoverArrow b D₀ (T := E₀)).left :=
    split_to_descendedChart_weaklyEtale R S b i A p
  let : Surjective (chartCoverArrow b D₀ (T := E₀)).left :=
    split_to_descendedChart_surjective R S b i A p
  let : AlgebraicGeometry.QuasiCompact (chartCoverArrow b D₀ (T := E₀)).left :=
    inferInstanceAs (AlgebraicGeometry.QuasiCompact (affineBase D₀ E₀))
  exact pro_singleton_cover _

/-- On any affine weakly étale chart `b : Spec R ⟶ X`, a local lift over a
surjective affine weakly étale cover `chartTest b S` descends to a genuine lift
on the finite étale affine chart test `chartTest b D₀`. -/
theorem descended_chart_has_lift :
    Nonempty (liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b D₀))) := by
  let F := (absolutePushout i A).X₂
  let Q := (absolutePushout i A).X₃
  let f := chartCoverArrow b D₀ (T := E₀)
  have hcover := split_to_descended_chart_cover R S b i A p
  obtain ⟨q, hq⟩ := chartSingleton_amalgamate b D₀ F hcover
    (splitChartLift R S b i A p).val (splitChartLift_agrees R S b i A p)
  refine ⟨⟨q, ?_⟩⟩
  apply sheaf_singleton_injective Q f hcover
  rw [← NatTrans.naturality_apply, hq, (splitChartLift R S b i A p).property,
    quotientSectionAt_naturality]

end
end OddTwin.Prop69ActualChartLiftAmalgamation
