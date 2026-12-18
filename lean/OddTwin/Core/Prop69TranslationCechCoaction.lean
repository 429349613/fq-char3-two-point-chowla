module

public import OddTwin.Core.Prop69FiniteTorsorTranslationAlgebra
public import OddTwin.Core.Prop69FlatAlgebraCoactionDescent
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# From finite-fiber Čech translations to a flat algebra coaction

The translation on two copies of an affine cover produces a coaction
on the split finite-product algebra. The diagonal and three overlap
identities, on the actual tensor-product rings, give its counit and
coassociativity. The construction does not require reduced rings.
-/

@[expose] public section

open OddTwin.Prop69FiniteTorsorTranslationAlgebra OddTwin.Prop69FlatAlgebraCoactionDescent
open scoped TensorProduct

namespace OddTwin.Prop69TranslationCechCoaction

noncomputable section
universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

abbrev Overlap := S ⊗[R] S
abbrev Triple := S ⊗[R] (S ⊗[R] S)

/-- Ring map of the diagonal in the affine overlap. -/
def diag : Overlap R S →ₐ[R] S := (scalarCounit R S S).restrictScalars R

/-- Ring maps of the three projections from the triple affine overlap. -/
def d12 : Overlap R S →ₐ[R] Triple R S :=
  Algebra.TensorProduct.map (AlgHom.id R S) (Algebra.TensorProduct.includeLeft : S →ₐ[R] Overlap R S)

def d23 : Overlap R S →ₐ[R] Triple R S := Algebra.TensorProduct.includeRight

def d13 : Overlap R S →ₐ[R] Triple R S :=
  Algebra.TensorProduct.map (AlgHom.id R S) (Algebra.TensorProduct.includeRight : S →ₐ[R] Overlap R S)

variable {S R}
variable {A : Type w} [TopologicalSpace A]

/-- Pullback of a locally constant section along the actual map of affine spectra. -/
def pullSection {T U : Type*} [CommRing T] [CommRing U] (f : T →+* U)
    (g : C(PrimeSpectrum T,A)) : C(PrimeSpectrum U,A) :=
  g.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩

variable [DiscreteTopology A] [AddCommGroup A] [Fintype A] [DecidableEq A]
variable (R S A)

def splitTensor : (S ⊗[R] (A → S)) ≃ₐ[S] (A → Overlap R S) :=
  Algebra.TensorProduct.piRight R S S (fun _ : A => S)

def splitTriple : (S ⊗[R] (S ⊗[R] (A → S))) ≃ₐ[S] (A → Triple R S) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    ((splitTensor R S A).restrictScalars R)).trans
  (Algebra.TensorProduct.piRight R S S (fun _ : A => Overlap R S))

def inputAlgebra : (A → S) →ₐ[S] (A → Overlap R S) :=
  AlgHom.pi fun a => (Algebra.TensorProduct.includeLeft : S →ₐ[S] Overlap R S).comp
    (Pi.evalAlgHom S (fun _ : A => S) a)

variable {R S A}

def translationCoaction (g : C(PrimeSpectrum (Overlap R S),A)) :
    (A → S) →ₐ[S] S ⊗[R] (A → S) :=
  (splitTensor R S A).symm.toAlgHom.comp
    (((translationAlg g).restrictScalars S).comp (inputAlgebra R S A))

@[simp] theorem splitTensor_translationCoaction (g : C(PrimeSpectrum (Overlap R S),A)) (b : A → S) :
    splitTensor R S A (translationCoaction g b) = translationAlg g (inputAlgebra R S A b) :=
  (splitTensor R S A).apply_symm_apply _

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] in
@[simp] theorem splitTensor_tmul (s : S) (b : A → S) (x : A) :
    splitTensor R S A (s ⊗ₜ[R] b) x = s ⊗ₜ[R] b x := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] in
@[simp] theorem splitTriple_tmul (s : S) (b : S ⊗[R] (A → S)) (x : A) :
    splitTriple R S A (s ⊗ₜ[R] b) x = s ⊗ₜ[R] splitTensor R S A b x := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] [Fintype A] [DecidableEq A] in
@[simp] theorem inputAlgebra_apply (b : A → S) (x : A) :
    inputAlgebra R S A b x = b x ⊗ₜ[R] (1:S) := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] in
theorem counit_eval (y : S ⊗[R] (A → S)) (x : A) :
    scalarCounit R S (A → S) y x = diag R S (splitTensor R S A y x) := by
  induction y using TensorProduct.inductionOn with
  | tmul s b => rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] in
theorem doubleUnit_eval (y : S ⊗[R] (A → S)) (x : A) :
    splitTriple R S A
      (Algebra.TensorProduct.map (AlgHom.id S S) (scalarUnit R S (A → S)) y) x =
      d13 R S (splitTensor R S A y x) := by
  induction y using TensorProduct.inductionOn with
  | tmul s b => rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

theorem doubleCoaction_eval (g : C(PrimeSpectrum (Overlap R S),A))
    (y : S ⊗[R] (A → S)) (x : A) :
    splitTriple R S A
      (Algebra.TensorProduct.map (AlgHom.id S S)
        ((translationCoaction g).restrictScalars R) y) x =
    translationAlg (pullSection (d23 R S).toRingHom g)
      ((d12 R S) ∘ (splitTensor R S A y)) x := by
  induction y using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.coe_restrictScalars',
      splitTriple_tmul, splitTensor_translationCoaction, translationAlg_apply,
      Function.comp_apply, pullSection, ← fiberIdempotent_map, splitTensor_tmul]
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change s ⊗ₜ[R] (fiberIdempotent g a * (b (x + a) ⊗ₜ[R] 1)) =
      (1 ⊗ₜ[R] fiberIdempotent g a) * (s ⊗ₜ[R] (b (x + a) ⊗ₜ[R] 1))
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb]
    have he : (d12 R S) ∘ (splitTensor R S A a + splitTensor R S A b) =
        ((d12 R S) ∘ splitTensor R S A a) + ((d12 R S) ∘ splitTensor R S A b) := by
      funext j
      exact map_add (d12 R S) _ _
    rw [he, map_add, Pi.add_apply]

variable [IsTopologicalAddGroup A]

/-- The ordinary rooted Čech equations on scalar double and triple overlaps. -/
structure TranslationCechLaws (g : C(PrimeSpectrum (Overlap R S),A)) : Prop where
  diagonal : pullSection (diag R S).toRingHom g = 0
  triangle : pullSection (d12 R S).toRingHom g + pullSection (d23 R S).toRingHom g =
    pullSection (d13 R S).toRingHom g

omit [IsTopologicalAddGroup A] in
theorem translationCoaction_counit (g : C(PrimeSpectrum (Overlap R S),A))
    (h : pullSection (diag R S).toRingHom g = 0) (b : A → S) :
    scalarCounit R S (A → S) (translationCoaction g b) = b := by
  funext x
  rw [counit_eval, splitTensor_translationCoaction]
  change (diag R S).toRingHom (translationAlg g (inputAlgebra R S A b) x) = b x
  rw [map_translationAlg]
  change translationAlg (pullSection (diag R S).toRingHom g)
    ((diag R S).toRingHom ∘ inputAlgebra R S A b) x = b x
  rw [h, translationAlg_zero]
  change diag R S (b x ⊗ₜ[R] 1) = b x
  exact mul_one (b x)

theorem translationCoaction_coassoc (g : C(PrimeSpectrum (Overlap R S),A))
    (h : pullSection (d12 R S).toRingHom g + pullSection (d23 R S).toRingHom g =
      pullSection (d13 R S).toRingHom g) (b : A → S) :
    translationCoaction g b ∈ extendedEqualizer (translationCoaction g) := by
  change Algebra.TensorProduct.map (AlgHom.id S S) ((translationCoaction g).restrictScalars R)
      (translationCoaction g b) =
    Algebra.TensorProduct.map (AlgHom.id S S) (scalarUnit R S (A → S)) (translationCoaction g b)
  apply (splitTriple R S A).injective
  funext x
  rw [doubleCoaction_eval, doubleUnit_eval, splitTensor_translationCoaction]
  have h₁ (f : Overlap R S →ₐ[R] Triple R S) :
      f ∘ translationAlg g (inputAlgebra R S A b) =
        translationAlg (pullSection f.toRingHom g) (f ∘ inputAlgebra R S A b) := by
    funext j
    exact map_translationAlg f.toRingHom g (inputAlgebra R S A b) j
  have h₂ : (d12 R S) ∘ inputAlgebra R S A b = (d13 R S) ∘ inputAlgebra R S A b := by
    funext j
    change (b j ⊗ₜ[R] ((1:S) ⊗ₜ[R] (1:S))) = _
    rfl
  rw [h₁ (d12 R S), h₂]
  change ((translationAlg (pullSection (d23 R S).toRingHom g)).comp
    (translationAlg (pullSection (d12 R S).toRingHom g)))
      ((d13 R S) ∘ inputAlgebra R S A b) x =
    ((d13 R S) ∘ translationAlg g (inputAlgebra R S A b)) x
  rw [h₁ (d13 R S), translationAlg_comp, add_comm, h]

theorem translationCoaction_laws (g : C(PrimeSpectrum (Overlap R S),A))
    (h : TranslationCechLaws g) : CoactionLaws (translationCoaction g) :=
  ⟨translationCoaction_counit g h.diagonal, translationCoaction_coassoc g h.triangle⟩

/-- The fixed algebra of a Čech translation is finite étale over the
base whenever the specified cover algebra is faithfully flat. -/
theorem translation_fixed_finite_etale [Module.FaithfullyFlat R S]
    (g : C(PrimeSpectrum (Overlap R S),A)) (h : TranslationCechLaws g) :
    Module.Finite R (fixedAlgebra (translationCoaction g)) ∧
      Algebra.Etale R (fixedAlgebra (translationCoaction g)) :=
  fixedAlgebra_finite_etale (translationCoaction g) (translationCoaction_laws g h)

end
end OddTwin.Prop69TranslationCechCoaction
