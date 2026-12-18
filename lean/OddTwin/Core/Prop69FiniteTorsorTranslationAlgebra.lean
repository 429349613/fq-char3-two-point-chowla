module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Finite product algebras and locally constant translations

A continuous finite-valued translation on an affine spectrum defines
a complete orthogonal idempotent partition. It acts on the literal
finite product algebra, compatibly with composition of translations
and base change. Prime quotients detect equality on idempotents,
so no reducedness assumption is needed.
-/

@[expose] public section

open TopologicalSpace PrimeSpectrum
open scoped BigOperators

namespace OddTwin.Prop69FiniteTorsorTranslationAlgebra

noncomputable section
universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {T : Type u} [CommRing T]
variable {A : Type v} [TopologicalSpace A] [DiscreteTopology A]

def fiberClopen (g : C(PrimeSpectrum T,A)) (a : A) : Clopens (PrimeSpectrum T) :=
  ⟨g ⁻¹' {a}, (isClopen_discrete _).preimage g.continuous⟩

def fiberIdempotent (g : C(PrimeSpectrum T,A)) (a : A) : T :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm (fiberClopen g a)).val

theorem fiberIdempotent_idem (g : C(PrimeSpectrum T,A)) (a : A) :
    IsIdempotentElem (fiberIdempotent g a) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm (fiberClopen g a)).property

theorem fiberIdempotent_basicOpen (g : C(PrimeSpectrum T,A)) (a : A) :
    basicOpen (fiberIdempotent g a) = (fiberClopen g a).toOpens :=
  basicOpen_isIdempotentElemEquivClopens_symm _

@[simp] theorem mem_fiberIdempotent_basicOpen (g : C(PrimeSpectrum T,A)) (a : A)
    (p : PrimeSpectrum T) : p ∈ basicOpen (fiberIdempotent g a) ↔ g p = a := by
  rw [fiberIdempotent_basicOpen]
  rfl

theorem fiberIdempotent_orthogonal (g : C(PrimeSpectrum T,A)) :
    OrthogonalIdempotents (fiberIdempotent g) where
  idem := fiberIdempotent_idem g
  ortho := by
    intro i j hij
    apply basicOpen_injOn_isIdempotentElem
      ((fiberIdempotent_idem g i).mul (fiberIdempotent_idem g j)) .zero
    rw [basicOpen_mul]
    ext p
    constructor
    · rintro ⟨hi, hj⟩
      have he := (mem_fiberIdempotent_basicOpen g i p).1 hi
      have he' := (mem_fiberIdempotent_basicOpen g j p).1 hj
      exact False.elim (hij (he.symm.trans he'))
    · simp

theorem fiberIdempotent_complete [Fintype A] (g : C(PrimeSpectrum T,A)) :
    CompleteOrthogonalIdempotents (fiberIdempotent g) where
  __ := fiberIdempotent_orthogonal g
  complete := by
    apply basicOpen_injOn_isIdempotentElem (fiberIdempotent_orthogonal g).isIdempotentElem_sum .one
    ext p
    have hp : fiberIdempotent g (g p) ∉ p.asIdeal :=
      (mem_fiberIdempotent_basicOpen g (g p) p).2 rfl
    have hh : ∑ a, fiberIdempotent g a ∉ p.asIdeal := by
      intro h
      apply hp
      have hmul := (fiberIdempotent_orthogonal g).mul_sum_of_mem
        (Finset.mem_univ (g p))
      exact hmul ▸ p.asIdeal.mul_mem_left (fiberIdempotent g (g p)) h
    change (∑ a, fiberIdempotent g a ∉ p.asIdeal) ↔ (1 : T) ∉ p.asIdeal
    exact ⟨fun _ => p.asIdeal.one_notMem, fun _ => hh⟩

theorem fiberIdempotent_residue [DecidableEq A] (g : C(PrimeSpectrum T,A))
    (p : PrimeSpectrum T) (a : A) :
    Ideal.Quotient.mk p.asIdeal (fiberIdempotent g a) = if g p = a then 1 else 0 := by
  by_cases h : g p = a
  · rw [ite_eq_left h]
    have hp : fiberIdempotent g a ∉ p.asIdeal := (mem_fiberIdempotent_basicOpen g a p).2 h
    let d := Ideal.Quotient.mk p.asIdeal (fiberIdempotent g a)
    have hd : d ≠ 0 := fun hd => hp (Ideal.Quotient.eq_zero_iff_mem.1 hd)
    have hid : IsIdempotentElem d :=
      (fiberIdempotent_idem g a).map (Ideal.Quotient.mk p.asIdeal)
    have he : d * (d - 1) = 0 := by rw [mul_sub, hid.eq, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
  · rw [ite_eq_right h, Ideal.Quotient.eq_zero_iff_mem]
    exact not_not.mp (fun ha => h ((mem_fiberIdempotent_basicOpen g a p).1 ha))

theorem fiberIdempotent_map {U : Type w} [CommRing U] (f : T →+* U)
    (g : C(PrimeSpectrum T,A)) (a : A) :
    f (fiberIdempotent g a) =
      fiberIdempotent (g.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) a := by
  apply basicOpen_injOn_isIdempotentElem ((fiberIdempotent_idem g a).map f)
    (fiberIdempotent_idem _ _)
  rw [← PrimeSpectrum.comap_basicOpen]
  ext p
  change PrimeSpectrum.comap f p ∈ basicOpen (fiberIdempotent g a) ↔ _
  exact (mem_fiberIdempotent_basicOpen g a (PrimeSpectrum.comap f p)).trans
    (mem_fiberIdempotent_basicOpen
      (g.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) a p).symm

section Product

variable [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- A spectral translation acts on the literal finite product of copies
of the overlap ring. -/
def translationAlg (g : C(PrimeSpectrum T,A)) : (A → T) →ₐ[T] (A → T) where
  toFun x j := ∑ a, fiberIdempotent g a * x (j+a)
  map_zero' := by
    funext j
    simp
  map_one' := by
    funext j
    exact (by simpa only [Pi.one_apply, mul_one] using (fiberIdempotent_complete g).complete)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_mul' x y := by
    funext j
    change (∑ a, fiberIdempotent g a * (x (j+a) * y (j+a))) =
      (∑ a, fiberIdempotent g a * x (j+a)) * (∑ b, fiberIdempotent g b * y (j+b))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    have he (b : A) :
        fiberIdempotent g a * x (j+a) * (fiberIdempotent g b * y (j+b)) =
          if a = b then fiberIdempotent g a * (x (j+a) * y (j+a)) else 0 := by
      rw [show fiberIdempotent g a * x (j+a) * (fiberIdempotent g b * y (j+b)) =
        (fiberIdempotent g a * fiberIdempotent g b) * (x (j+a) * y (j+b)) by ring]
      rw [(fiberIdempotent_orthogonal g).mul_eq]
      split <;> simp_all
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  commutes' x := by
    funext j
    change (∑ a, fiberIdempotent g a * x) = x
    rw [← Finset.sum_mul, (fiberIdempotent_complete g).complete, one_mul]

@[simp] theorem translationAlg_apply (g : C(PrimeSpectrum T,A)) (x : A → T) (j : A) :
    translationAlg g x j = ∑ a, fiberIdempotent g a * x (j+a) := rfl

theorem translationAlg_residue (g : C(PrimeSpectrum T,A)) (p : PrimeSpectrum T)
    (x : A → T) (j : A) :
    Ideal.Quotient.mk p.asIdeal (translationAlg g x j) =
      Ideal.Quotient.mk p.asIdeal (x (j+g p)) := by
  rw [translationAlg_apply, map_sum]
  simp_rw [map_mul, fiberIdempotent_residue, ite_mul, one_mul, zero_mul]
  simp

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] in
/-- The images of the literal basis idempotents are detected in the
prime quotients, even when the overlap ring is not reduced. -/
theorem productAlg_ext_of_basis_residue {f g : (A → T) →ₐ[T] (A → T)}
    (h : ∀ (a j : A) (p : PrimeSpectrum T),
      Ideal.Quotient.mk p.asIdeal (f (Pi.single a 1) j) =
      Ideal.Quotient.mk p.asIdeal (g (Pi.single a 1) j)) :
    f = g := by
  have he (a : A) : IsIdempotentElem (Pi.single (M := fun _ : A => T) a 1) := by
    change (Pi.single (M := fun _ : A => T) a 1) * Pi.single a 1 = Pi.single a 1
    funext j
    by_cases hj : j = a <;> simp [hj]
  have hb (a : A) : f (Pi.single a 1) = g (Pi.single a 1) := by
    funext j
    apply basicOpen_injOn_isIdempotentElem
      (((he a).map f).map (Pi.evalRingHom (fun _ : A => T) j))
      (((he a).map g).map (Pi.evalRingHom (fun _ : A => T) j))
    ext p
    change f (Pi.single a 1) j ∉ p.asIdeal ↔ g (Pi.single a 1) j ∉ p.asIdeal
    simp only [← Ideal.Quotient.eq_zero_iff_mem, h a j p]
  apply AlgHom.ext
  intro x
  have hx : (∑ a, algebraMap T (A → T) (x a) * Pi.single a 1) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_mul, AlgHom.commutes, hb]

variable [IsTopologicalAddGroup A]

/-- Addition of the overlap translations is exactly composition of
the induced finite product algebra maps. -/
theorem translationAlg_comp (g h : C(PrimeSpectrum T,A)) :
    (translationAlg g).comp (translationAlg h) = translationAlg (g+h) := by
  apply productAlg_ext_of_basis_residue
  intro a j p
  simp only [AlgHom.comp_apply, translationAlg_residue, ContinuousMap.add_apply, add_assoc]

omit [IsTopologicalAddGroup A] in
theorem translationAlg_zero : translationAlg (0 : C(PrimeSpectrum T,A)) = AlgHom.id T (A → T) := by
  apply productAlg_ext_of_basis_residue
  intro a j p
  simp only [translationAlg_residue, ContinuousMap.zero_apply, add_zero, AlgHom.id_apply]

def translationAlgEquiv (g : C(PrimeSpectrum T,A)) : (A → T) ≃ₐ[T] (A → T) :=
  AlgEquiv.ofAlgHom (translationAlg g) (translationAlg (-g))
    (by rw [translationAlg_comp, add_neg_cancel, translationAlg_zero])
    (by rw [translationAlg_comp, neg_add_cancel, translationAlg_zero])

omit [IsTopologicalAddGroup A] in
/-- The algebra formula commutes with the actual pullback of the
locally constant translation along a ring homomorphism. -/
theorem map_translationAlg {U : Type w} [CommRing U] (f : T →+* U)
    (g : C(PrimeSpectrum T,A)) (x : A → T) (j : A) :
    f (translationAlg g x j) =
      translationAlg (g.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩)
        (f ∘ x) j := by
  simp only [translationAlg_apply, map_sum, map_mul, fiberIdempotent_map,
    Function.comp_apply]

end Product
end
end OddTwin.Prop69FiniteTorsorTranslationAlgebra
