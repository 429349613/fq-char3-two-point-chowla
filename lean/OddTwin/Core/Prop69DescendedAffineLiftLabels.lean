module

public import OddTwin.Core.Prop69AffineFiniteTorsorSplitModel
public import OddTwin.Core.Prop69TranslationCechCoaction

/-!
# Comparing the two labels on the descended affine algebra

The finite product that splits the descended algebra has a literal
component label on the affine spectrum. Two scalar lifts of the same
base point have labels differing by the actual Čech translation. The
argument checks both labels in their residue ring and uses the defining
fixed algebra equality. This is a pointwise identity on all primes,
not a reducedness assumption on the rings.
-/

@[expose] public section

open OddTwin.Prop69AffineFiniteTorsorSplitModel OddTwin.Prop69FiniteTorsorTranslationAlgebra
open OddTwin.Prop69TranslationCechCoaction OddTwin.Prop69FlatAlgebraCoactionDescent
open scoped TensorProduct

namespace OddTwin.Prop69DescendedAffineLiftLabels

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S U A : Type u} [CommRing S] [CommRing U] [TopologicalSpace A]
  [Fintype A] [DecidableEq A]

def productMapLabel (f : (A → S) →+* U) : C(PrimeSpectrum U,A) :=
  componentLabel.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩

theorem residue_label_basis (f : (A → S) →+* U) (p : PrimeSpectrum U) (a : A) :
    Ideal.Quotient.mk p.asIdeal (f (Pi.single a 1)) = if productMapLabel f p = a then 1 else 0 := by
  let : p.asIdeal.IsPrime := p.isPrime
  have q := componentLabel_eq_iff (PrimeSpectrum.comap f p) a
  change productMapLabel f p = a ↔ f (Pi.single a 1) ∉ p.asIdeal at q
  by_cases h : productMapLabel f p = a
  · rw [ite_eq_left h]
    have he : IsIdempotentElem (Pi.single (M := fun _ : A => S) a 1) := by
      change Pi.single _ _ * Pi.single _ _ = _
      funext j
      by_cases hja : j = a <;> simp [hja]
    have hi := (he.map f).map (Ideal.Quotient.mk p.asIdeal)
    have hn : Ideal.Quotient.mk p.asIdeal (f (Pi.single a 1)) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (q.mp h)
    exact (mul_left_cancel₀ hn (hi.eq.trans (mul_one _).symm))
  · rw [ite_eq_right h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp (mt q.mpr h))

theorem residue_label_eval (f : (A → S) →+* U) (p : PrimeSpectrum U) (b : A → S) :
    Ideal.Quotient.mk p.asIdeal (f b) =
      Ideal.Quotient.mk p.asIdeal (f (algebraMap S (A → S) (b (productMapLabel f p)))) := by
  have hb : (∑ a, algebraMap S (A → S) (b a) * Pi.single a 1) = b := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hb]
  simp only [map_sum, map_mul, residue_label_basis, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (productMapLabel f p)]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj)]
  · simp

variable {R : Type u} [CommRing R] [Algebra R S] [Algebra R U] [Module.FaithfullyFlat R S]
variable [DiscreteTopology A] [AddCommGroup A] [IsTopologicalAddGroup A]
variable {c : C(PrimeSpectrum (Overlap R S),A)} (hc : TranslationCechLaws c)

abbrev D := fixedAlgebra (translationCoaction c)

def tensorMap {B D' : Type u} [CommRing B] [CommRing D'] [Algebra R B] [Algebra R D']
    (f : B →ₐ[R] U) (k : D' →ₐ[R] U) : (B ⊗[R] D') →ₐ[R] U :=
  Algebra.TensorProduct.lift f k (fun _ _ => Commute.all _ _)

@[simp] theorem tensorMap_tmul {B D' : Type u} [CommRing B] [CommRing D'] [Algebra R B] [Algebra R D']
    (f : B →ₐ[R] U) (k : D' →ₐ[R] U) (b : B) (d : D') :
    tensorMap f k (b ⊗ₜ[R] d) = f b * k d := rfl

def descentEquiv : S ⊗[R] D (c := c) ≃ₐ[S] (A → S) :=
  fixedBaseChangeEquiv (translationCoaction c) (translationCoaction_laws c hc)

def coordinateMap (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U) : (A → S) →ₐ[R] U :=
  (tensorMap f k).comp ((descentEquiv hc).symm.restrictScalars R).toAlgHom

def coordinateLabel (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U) : C(PrimeSpectrum U,A) :=
  productMapLabel (coordinateMap hc f k).toRingHom

theorem coordinateMap_tmul (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U) (s : S) (d : D (c := c)) :
    coordinateMap hc f k (descentEquiv hc (s ⊗ₜ[R] d)) = f s * k d := by
  change tensorMap f k ((descentEquiv hc).symm (descentEquiv hc (s ⊗ₜ[R] d))) = _
  rw [AlgEquiv.symm_apply_apply, tensorMap_tmul]

theorem coordinateMap_diagonal (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U) (s : S) :
    coordinateMap hc f k (algebraMap S (A → S) s) = f s := by
  have h := coordinateMap_tmul hc f k s 1
  change coordinateMap hc f k (fixedBaseChangeEquiv (translationCoaction c)
    (translationCoaction_laws c hc) (s ⊗ₜ[R] (1 : D (c := c)))) = f s * k 1 at h
  erw [fixedBaseChangeEquiv_tmul] at h
  simpa using h

theorem coordinateMap_fixed (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U) (d : D (c := c)) :
    coordinateMap hc f k d.val = k d := by
  have h := coordinateMap_tmul hc f k 1 d
  change coordinateMap hc f k (fixedBaseChangeEquiv (translationCoaction c)
    (translationCoaction_laws c hc) ((1:S) ⊗ₜ[R] d)) = f 1 * k d at h
  erw [fixedBaseChangeEquiv_tmul] at h
  simpa using h

theorem residue_coordinate_eval (f : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U)
    (p : PrimeSpectrum U) (b : A → S) :
    Ideal.Quotient.mk p.asIdeal (coordinateMap hc f k b) =
      Ideal.Quotient.mk p.asIdeal (f (b (coordinateLabel hc f k p))) := by
  have h := residue_label_eval (coordinateMap hc f k).toRingHom p b
  exact h.trans (congrArg (Ideal.Quotient.mk p.asIdeal) (coordinateMap_diagonal hc f k _))

omit [IsTopologicalAddGroup A] [Module.FaithfullyFlat R S] in
theorem residue_fixed_translation (f g : S →ₐ[R] U) (p : PrimeSpectrum U)
    (d : D (c := c)) (a : A) :
    Ideal.Quotient.mk p.asIdeal (f (d.val (a + c (PrimeSpectrum.comap (tensorMap f g).toRingHom p)))) =
      Ideal.Quotient.mk p.asIdeal (g (d.val a)) := by
  let F := tensorMap f g
  let q := PrimeSpectrum.comap F.toRingHom p
  have h : translationAlg c (inputAlgebra R S A d.val) a =
      (1:S) ⊗ₜ[R] d.val a := by
    have he : translationCoaction c d.val = scalarUnit R S (A → S) d.val := d.property
    have hv := congrArg (fun t => splitTensor R S A t a) he
    simpa only [splitTensor_translationCoaction, scalarUnit_apply, splitTensor_tmul] using hv
  have he := translationAlg_residue c q (inputAlgebra R S A d.val) a
  rw [h, inputAlgebra_apply] at he
  let lift : (Overlap R S ⧸ q.asIdeal) →+* (U ⧸ p.asIdeal) :=
    Ideal.Quotient.lift q.asIdeal ((Ideal.Quotient.mk p.asIdeal).comp F.toRingHom)
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hl := congrArg lift he.symm
  change Ideal.Quotient.mk p.asIdeal (F (d.val (a + c q) ⊗ₜ[R] 1)) =
    Ideal.Quotient.mk p.asIdeal (F (1 ⊗ₜ[R] d.val a)) at hl
  simpa only [F, tensorMap_tmul, map_one, mul_one, one_mul] using hl

/-- The two actual labels are related by the genuine overlap value
after both local projections are mapped into the same target. -/
theorem coordinateLabel_relation (f g : S →ₐ[R] U) (k : D (c := c) →ₐ[R] U)
    (p : PrimeSpectrum U) :
    coordinateLabel hc f k p =
      coordinateLabel hc g k p + c (PrimeSpectrum.comap (tensorMap f g).toRingHom p) := by
  let a := coordinateLabel hc g k p + c (PrimeSpectrum.comap (tensorMap f g).toRingHom p)
  have hd (d : D (c := c)) :
      Ideal.Quotient.mk p.asIdeal (f (d.val a)) = Ideal.Quotient.mk p.asIdeal (k d) := by
    rw [residue_fixed_translation f g p d (coordinateLabel hc g k p),
      ← residue_coordinate_eval hc g k p d.val, coordinateMap_fixed]
  have hb (b : A → S) : Ideal.Quotient.mk p.asIdeal (coordinateMap hc f k b) =
      Ideal.Quotient.mk p.asIdeal (f (b a)) := by
    obtain ⟨y, rfl⟩ := (descentEquiv hc).surjective b
    induction y using TensorProduct.inductionOn with
    | tmul s d =>
      rw [coordinateMap_tmul]
      change Ideal.Quotient.mk p.asIdeal (f s * k d) =
        Ideal.Quotient.mk p.asIdeal (f (fixedBaseChangeEquiv (translationCoaction c)
          (translationCoaction_laws c hc) (s ⊗ₜ[R] d) a))
      rw [fixedBaseChangeEquiv_tmul]
      change Ideal.Quotient.mk p.asIdeal (f s * k d) =
        Ideal.Quotient.mk p.asIdeal (f (s * d.val a))
      rw [map_mul, map_mul, map_mul, hd d]
    | add y z hy hz =>
      simp only [map_add, Pi.add_apply, hy, hz]
  let x := coordinateLabel hc f k p
  have h := hb (Pi.single (M := fun _ : A => S) x 1)
  rw [residue_coordinate_eval hc] at h
  change Ideal.Quotient.mk p.asIdeal (f (Pi.single (M := fun _ : A => S) x 1 x)) =
    Ideal.Quotient.mk p.asIdeal (f (Pi.single (M := fun _ : A => S) x 1 a)) at h
  by_contra hne
  have ha : a ≠ x := Ne.symm hne
  let : p.asIdeal.IsPrime := p.isPrime
  simp [Pi.single_eq_same, Pi.single_eq_of_ne ha] at h

end
end OddTwin.Prop69DescendedAffineLiftLabels
