module

public import OddTwin.Core.Prop69ProetaleAffineChart

/-! The genuine finite étale lift algebra on an affine chart of any
ambient scheme, computed from the actual quotient section there. -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAbsoluteLiftCech OddTwin.Prop69AbsoluteQuotientLiftFibers
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69TranslationCechCoaction OddTwin.Prop69FlatAlgebraCoactionDescent
open OddTwin.Prop69ActualAffineLiftDescent OddTwin.Prop69ProetaleAffineChart
open scoped TensorProduct

namespace OddTwin.Prop69ActualChartLiftDescent

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {T : Type u} [CommRing T] [Algebra R T]
variable {X : Scheme.{u}} (b : Spec (CommRingCat.of R) ⟶ X) [WeaklyEtale b]
variable [WeaklyEtale (affineBase R S)]
variable {Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]
variable {s : (Q₀ i A).obj.obj (op (T₀ X))}

/-- The genuine Čech translation on the actual double overlap, for a
chosen lift on a weakly étale affine test. -/
def actualChartTranslation
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S))) :
    C(PrimeSpectrum (Overlap R S),A) :=
  cechDifference i A (chartArrow b (incl1 R S)) (chartArrow b (incl2 R S)) p

omit [DiscreteTopology A] [Fintype A] [DecidableEq A] in
theorem pull_actualChartTranslation
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S)))
    [WeaklyEtale (affineBase R T)] (f : Overlap R S →ₐ[R] T) :
    pullSection f.toRingHom (actualChartTranslation R S b i A p) =
      cechDifference i A (chartArrow b (f.comp (incl1 R S)))
        (chartArrow b (f.comp (incl2 R S))) p := by
  change (cechDifference i A (chartArrow b (incl1 R S)) (chartArrow b (incl2 R S)) p).comp
      (chartArrow b f).left.base.hom = _
  rw [cechDifference_restrict, chartArrow_comp, chartArrow_comp]

omit [DiscreteTopology A] [Fintype A] [DecidableEq A] in
theorem actualChartTranslation_laws
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S))) :
    TranslationCechLaws (actualChartTranslation R S b i A p) := by
  constructor
  · rw [pull_actualChartTranslation R S b i A p, diag_comp_incl1, diag_comp_incl2]
    exact cechDifference_self i A _ p
  · rw [pull_actualChartTranslation R S b i A p, pull_actualChartTranslation R S b i A p,
      pull_actualChartTranslation R S b i A p, d12_comp_incl1_eq_d13_comp_incl1,
      d12_comp_incl2_eq_d23_comp_incl1, d23_comp_incl2_eq_d13_comp_incl2]
    exact cechDifference_cocycle i A _ _ _ p

/-- The genuinely descended algebra attached to the chosen local lift. -/
def actualChartLiftAlgebra
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S))) :
    Subalgebra R (A → S) :=
  fixedAlgebra (translationCoaction (actualChartTranslation R S b i A p))

theorem actualChartLift_finite_etale [Surjective (affineBase R S)]
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S))) :
    Module.Finite R (actualChartLiftAlgebra R S b i A p) ∧
      Algebra.Etale R (actualChartLiftAlgebra R S b i A p) := by
  let : Module.FaithfullyFlat R S := affineBase_faithfullyFlat R S
  exact translation_fixed_finite_etale _ (actualChartTranslation_laws R S b i A p)

/-- Pulling that algebra back along the actual scalar cover gives the
literal finite product; the isomorphism is the canonical one. -/
def actualChartLift_splitEquiv [Surjective (affineBase R S)]
    (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (chartTest b S))) :
    S ⊗[R] actualChartLiftAlgebra R S b i A p ≃ₐ[S] (A → S) :=
  letI := affineBase_faithfullyFlat R S
  fixedBaseChangeEquiv (translationCoaction (actualChartTranslation R S b i A p))
    (translationCoaction_laws _ (actualChartTranslation_laws R S b i A p))

end
end OddTwin.Prop69ActualChartLiftDescent
