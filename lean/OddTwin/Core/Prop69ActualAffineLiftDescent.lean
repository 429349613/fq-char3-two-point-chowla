module

public import OddTwin.Core.Prop69ActualAbsoluteLiftCech
public import OddTwin.Core.Prop69TranslationCechCoaction

/-!
# The actual algebra attached to an affine-local quotient lift

All double and triple pullbacks are the spectra of the tensor products
of the chosen weakly étale affine cover algebra. Restriction of the
literal absolute quotient lift proves the diagonal and triple laws for
its overlap translation, without assuming a geometric cocycle.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAbsoluteLiftCech OddTwin.Prop69AbsoluteQuotientLiftFibers
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69TranslationCechCoaction OddTwin.Prop69FlatAlgebraCoactionDescent
open scoped TensorProduct

namespace OddTwin.Prop69ActualAffineLiftDescent

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The structural morphism of an actual affine test. -/
def affineBase : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

def affineTest [WeaklyEtale (affineBase R S)] : (Spec (CommRingCat.of R)).ProEt :=
  Scheme.ProEt.mk (affineBase R S)

variable {S} {T P : Type u} [CommRing T] [CommRing P] [Algebra R T] [Algebra R P]

def affineArrow [WeaklyEtale (affineBase R S)] [WeaklyEtale (affineBase R T)]
    (f : S →ₐ[R] T) : affineTest R T ⟶ affineTest R S :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineBase R S = affineBase R T
    rw [affineBase, affineBase, ← Spec.map_comp]
    congr 1
    ext r
    exact f.commutes r) trivial

theorem affineArrow_comp [WeaklyEtale (affineBase R S)] [WeaklyEtale (affineBase R T)]
    [WeaklyEtale (affineBase R P)] (f : S →ₐ[R] T) (g : T →ₐ[R] P) :
    affineArrow R g ≫ affineArrow R f = affineArrow R (g.comp f) := by
  apply (Scheme.ProEt.forget (Spec (CommRingCat.of R))).map_injective
  apply (Over.forget (Spec (CommRingCat.of R))).map_injective
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
    Spec.map (CommRingCat.ofHom (g.comp f).toRingHom)
  exact (Spec.map_comp _ _).symm

variable (S T)

instance affineBase_tensor_weaklyEtale [WeaklyEtale (affineBase R S)]
    [WeaklyEtale (affineBase R T)] : WeaklyEtale (affineBase R (S ⊗[R] T)) := by
  have h : affineBase R (S ⊗[R] T) =
      (pullbackSpecIso R S T).inv ≫ pullback.fst (affineBase R S) (affineBase R T) ≫ affineBase R S := by
    rw [← Category.assoc]
    change affineBase R (S ⊗[R] T) =
      ((pullbackSpecIso R S T).inv ≫ pullback.fst _ _) ≫ affineBase R S
    rw [pullbackSpecIso_inv_fst', affineBase, affineBase, ← Spec.map_comp]
    congr 1
  rw [h]
  infer_instance

variable {T}

def incl1 : S →ₐ[R] Overlap R S := Algebra.TensorProduct.includeLeft

def incl2 : S →ₐ[R] Overlap R S := Algebra.TensorProduct.includeRight

theorem diag_comp_incl1 : (diag R S).comp (incl1 R S) = AlgHom.id R S := by
  apply AlgHom.ext
  intro s
  exact mul_one s

theorem diag_comp_incl2 : (diag R S).comp (incl2 R S) = AlgHom.id R S := by
  apply AlgHom.ext
  intro s
  exact one_mul s

theorem d12_comp_incl1_eq_d13_comp_incl1 :
    (d12 R S).comp (incl1 R S) = (d13 R S).comp (incl1 R S) := rfl

theorem d12_comp_incl2_eq_d23_comp_incl1 :
    (d12 R S).comp (incl2 R S) = (d23 R S).comp (incl1 R S) := rfl

theorem d23_comp_incl2_eq_d13_comp_incl2 :
    (d23 R S).comp (incl2 R S) = (d13 R S).comp (incl2 R S) := rfl

variable [WeaklyEtale (affineBase R S)]
variable {Z : Scheme.{u}} (i : Z ⟶ Spec (CommRingCat.of R))
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]
variable {s : (Q₀ i A).obj.obj (op (T₀ (Spec (CommRingCat.of R))))}

/-- The genuine Čech translation on the actual double overlap, for a
chosen lift on a weakly étale affine test. -/
def actualAffineTranslation
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S))) :
    C(PrimeSpectrum (Overlap R S),A) :=
  cechDifference i A (affineArrow R (incl1 R S)) (affineArrow R (incl2 R S)) p

omit [DiscreteTopology A] [Fintype A] [DecidableEq A] in
theorem pull_actualAffineTranslation
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S)))
    [WeaklyEtale (affineBase R T)] (f : Overlap R S →ₐ[R] T) :
    pullSection f.toRingHom (actualAffineTranslation R S i A p) =
      cechDifference i A (affineArrow R (f.comp (incl1 R S)))
        (affineArrow R (f.comp (incl2 R S))) p := by
  change (cechDifference i A (affineArrow R (incl1 R S)) (affineArrow R (incl2 R S)) p).comp
      (affineArrow R f).left.base.hom = _
  rw [cechDifference_restrict, affineArrow_comp, affineArrow_comp]

omit [DiscreteTopology A] [Fintype A] [DecidableEq A] in
theorem actualAffineTranslation_laws
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S))) :
    TranslationCechLaws (actualAffineTranslation R S i A p) := by
  constructor
  · rw [pull_actualAffineTranslation R S i A p, diag_comp_incl1, diag_comp_incl2]
    exact cechDifference_self i A _ p
  · rw [pull_actualAffineTranslation R S i A p, pull_actualAffineTranslation R S i A p,
      pull_actualAffineTranslation R S i A p, d12_comp_incl1_eq_d13_comp_incl1,
      d12_comp_incl2_eq_d23_comp_incl1, d23_comp_incl2_eq_d13_comp_incl2]
    exact cechDifference_cocycle i A _ _ _ p

/-- Faithful flatness follows from actual surjectivity of the weakly étale affine test. -/
theorem affineBase_faithfullyFlat [Surjective (affineBase R S)] : Module.FaithfullyFlat R S := by
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R S))).1
    ⟨inferInstanceAs (Flat (affineBase R S)), inferInstanceAs (Surjective (affineBase R S))⟩

/-- The genuinely descended algebra attached to the chosen local lift. -/
def actualAffineLiftAlgebra
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S))) :
    Subalgebra R (A → S) :=
  fixedAlgebra (translationCoaction (actualAffineTranslation R S i A p))

theorem actualAffineLift_finite_etale [Surjective (affineBase R S)]
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S))) :
    Module.Finite R (actualAffineLiftAlgebra R S i A p) ∧
      Algebra.Etale R (actualAffineLiftAlgebra R S i A p) := by
  let : Module.FaithfullyFlat R S := affineBase_faithfullyFlat R S
  exact translation_fixed_finite_etale _ (actualAffineTranslation_laws R S i A p)

/-- Pulling that algebra back along the actual scalar cover gives the
literal finite product; the isomorphism is the canonical one. -/
def actualAffineLift_splitEquiv [Surjective (affineBase R S)]
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S))) :
    S ⊗[R] actualAffineLiftAlgebra R S i A p ≃ₐ[S] (A → S) :=
  letI := affineBase_faithfullyFlat R S
  fixedBaseChangeEquiv (translationCoaction (actualAffineTranslation R S i A p))
    (translationCoaction_laws _ (actualAffineTranslation_laws R S i A p))

end
end OddTwin.Prop69ActualAffineLiftDescent
