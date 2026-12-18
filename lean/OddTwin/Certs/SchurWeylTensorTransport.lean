module

public import OddTwin.Certs.SchurWeylInvariantTrace

/-!
# Transport to the indexed tensor product

This gives the diagonal trace on the raw Mathlib indexed tensor power,
rather than only on its permutation-word coordinate model.
-/

public section

open CategoryTheory Equiv Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {K A : Type} [Field K] [Fintype A]

/-- The underlying indexed tensor power, with the two blocks indexed
by a disjoint union of finite sets. -/
abbrev WordTensor (K A : Type) [Field K] (d k : ℕ) :=
  ⨂[K] _ : Fin d ⊕ Fin k, A → K

/-- The signed tensor action, initially transported through the basis
coordinate equivalence. Its direct formula is proved below. -/
def ambientTensorRepresentation (K A : Type) [Field K] [Fintype A] (d k : ℕ) :
    Representation K (Perm (Fin d ⊕ Fin k)) (WordTensor K A d k) :=
  (LinearEquiv.conjRingEquiv
    (tensorCoordinates (K := K) (I := Fin d ⊕ Fin k) (A := A)).symm).toMonoidHom.comp
      (ambientSignedRepresentation K A d k)

/-- The word coordinate equivalence intertwines the signed tensor action. -/
theorem tensorCoordinates_ambientTensorRepresentation (d k : ℕ) (s : Perm (Fin d ⊕ Fin k))
    (x : WordTensor K A d k) :
    tensorCoordinates (ambientTensorRepresentation K A d k s x) =
      ambientSignedRepresentation K A d k s (tensorCoordinates x) := by
  let e := tensorCoordinates (K := K) (I := Fin d ⊕ Fin k) (A := A)
  change e (e.symm (ambientSignedRepresentation K A d k s (e x))) =
    ambientSignedRepresentation K A d k s (e x)
  exact e.apply_symm_apply _

/-- The ambient action is literally the permutation of indexed tensor
factors, multiplied by the sign. -/
theorem ambientTensorRepresentation_apply (d k : ℕ) (s : Perm (Fin d ⊕ Fin k))
    (x : WordTensor K A d k) :
    ambientTensorRepresentation K A d k s x =
      (signCharacter K (Fin d ⊕ Fin k) s : K) •
        PiTensorProduct.reindex K (fun _ : Fin d ⊕ Fin k => A → K) s x := by
  apply (tensorCoordinates (K := K) (I := Fin d ⊕ Fin k) (A := A)).injective
  rw [tensorCoordinates_ambientTensorRepresentation, map_smul]
  funext w
  rw [ambientSignedRepresentation_apply, Pi.smul_apply, smul_eq_mul, tensorCoordinates_reindex]

/-- The representation equivalence between the raw signed indexed
tensor power and its word coordinates. -/
def ambientTensorCoordinatesEquiv (d k : ℕ) :
    (ambientTensorRepresentation K A d k).Equiv (ambientSignedRepresentation K A d k) :=
  .mk tensorCoordinates fun s =>
    LinearMap.ext (tensorCoordinates_ambientTensorRepresentation d k s)

theorem ambientTensorCoordinatesEquiv_apply (d k : ℕ) (x : WordTensor K A d k) :
    ambientTensorCoordinatesEquiv d k x = tensorCoordinates x := by rfl

/-- Diagonal scaling of the alphabet vector space. -/
def letterDiagonal (lam : A → K) : Module.End K (A → K) where
  toFun v a := lam a * v a
  map_add' u v := by funext a; exact mul_add _ _ _
  map_smul' c v := by
    funext a
    change lam a * (c * v a) = c * (lam a * v a)
    ring

omit [Fintype A] in
theorem letterDiagonal_apply (lam : A → K) (v : A → K) (a : A) :
    letterDiagonal lam v a = lam a * v a := by rfl

/-- The actual slotwise diagonal tensor map acts by word reweighting
in the word coordinates. -/
theorem tensorCoordinates_slotDiagonal {I : Type} [Fintype I] (lam : A → K)
    (x : ⨂[K] _ : I, A → K) (w : I → A) :
    tensorCoordinates (PiTensorProduct.map (fun _ : I => letterDiagonal lam) x) w =
      wordWeight lam w * tensorCoordinates x w := by
  let ev : ((I → A) → K) →ₗ[K] K := LinearMap.proj w
  let mulEv := wordWeight lam w • ev
  have h :
      ev.comp (tensorCoordinates.toLinearMap.comp
        (PiTensorProduct.map (fun _ : I => letterDiagonal lam))) =
      mulEv.comp tensorCoordinates.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change tensorCoordinates
        (PiTensorProduct.map (fun _ : I => letterDiagonal lam) (PiTensorProduct.tprod K v)) w =
      wordWeight lam w * tensorCoordinates (PiTensorProduct.tprod K v) w
    rw [PiTensorProduct.map_tprod, tensorCoordinates_tprod, tensorCoordinates_tprod,
      wordWeight_eq_prod]
    simp only [letterDiagonal_apply, Finset.prod_mul_distrib]
  exact DFunLike.congr_fun h x

/-- The raw indexed sign-twisted tensor representation, as an object of Rep. -/
abbrev signedTensorObject (K A : Type) [Field K] [Fintype A] (d k : ℕ) :
    Rep K (Perm (Fin d ⊕ Fin k)) :=
  Rep.of (ambientTensorRepresentation K A d k)

/-- The slotwise diagonal is an equivariant endomorphism of the
actual signed tensor power. -/
def ambientTensorDiagonal (d k : ℕ) (lam : A → K) :
    signedTensorObject K A d k ⟶ signedTensorObject K A d k :=
  Rep.ofHom ⟨PiTensorProduct.map (fun _ : Fin d ⊕ Fin k => letterDiagonal lam), fun s => by
    apply LinearMap.ext
    intro x
    apply (tensorCoordinates (K := K) (I := Fin d ⊕ Fin k) (A := A)).injective
    funext w
    change tensorCoordinates
      (PiTensorProduct.map (fun _ : Fin d ⊕ Fin k => letterDiagonal lam)
        (ambientTensorRepresentation K A d k s x)) w =
      tensorCoordinates (ambientTensorRepresentation K A d k s
        (PiTensorProduct.map (fun _ : Fin d ⊕ Fin k => letterDiagonal lam) x)) w
    rw [tensorCoordinates_slotDiagonal, tensorCoordinates_ambientTensorRepresentation,
      tensorCoordinates_ambientTensorRepresentation, ambientSignedRepresentation_apply,
      ambientSignedRepresentation_apply, tensorCoordinates_slotDiagonal, wordWeight_permuteWord]
    ring⟩

theorem ambientTensorDiagonal_coordinates (d k : ℕ) (lam : A → K) (x : WordTensor K A d k) :
    tensorCoordinates (ambientTensorDiagonal d k lam x) =
      ambientWordDiagonal d k lam (tensorCoordinates x) := by
  funext w
  rw [ambientWordDiagonal_apply]
  exact tensorCoordinates_slotDiagonal lam x w

/-- The invariant space in the actual indexed tensor representation. -/
abbrev ActualInducedTensorInvariants (K A : Type) [Field K] [Fintype A] (d k : ℕ) :=
  ((wordInducedCharacter K d k).ρ.tprod (signedTensorObject K A d k).ρ).invariants

/-- Coordinate equivalence on the tensor with the induced character. -/
def tensorWithInducedCoordinates (d k : ℕ) :
    ((wordInducedCharacter K d k).ρ.tprod (signedTensorObject K A d k).ρ).Equiv
      ((wordInducedCharacter K d k).ρ.tprod (signedWordObject K A d k).ρ) :=
  .mk (TensorProduct.congr (LinearEquiv.refl K _) (ambientTensorCoordinatesEquiv d k).toLinearEquiv)
    fun g => by
      apply TensorProduct.ext'
      intro u v
      simp only [LinearMap.coe_comp, Function.comp_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      let a := (wordInducedCharacter K d k).ρ g u
      change a ⊗ₜ[K] tensorCoordinates (ambientTensorRepresentation K A d k g v) =
        a ⊗ₜ[K] ambientSignedRepresentation K A d k g (tensorCoordinates v)
      rw [tensorCoordinates_ambientTensorRepresentation]

/-- The actual tensor invariants are isomorphic to their word model. -/
def actualInducedTensorCoordinates (d k : ℕ) :
    ActualInducedTensorInvariants K A d k ≃ₗ[K] InducedTensorInvariants K A d k :=
  invariantsCongr (tensorWithInducedCoordinates d k)

/-- Actual slotwise diagonal action, restricted to the raw invariants. -/
def actualInvariantDiagonal (d k : ℕ) (lam : A → K) :
    Module.End K (ActualInducedTensorInvariants K A d k) :=
  invariantLinearMap ((ambientTensorDiagonal d k lam).hom.lTensor (wordInducedCharacter K d k).ρ)

/-- On the actual invariants the diagonal is the literal indexed coefficient
map on the second tensor factor. -/
theorem actualInvariantDiagonal_val (d k : ℕ) (lam : A → K)
    (v : ActualInducedTensorInvariants K A d k) :
    (actualInvariantDiagonal d k lam v).val =
      TensorProduct.map LinearMap.id
        (PiTensorProduct.map (fun _ : Fin d ⊕ Fin k => letterDiagonal lam)) v.val := by
  rw [actualInvariantDiagonal, invariantLinearMap_val]
  rfl

theorem actualInducedTensorCoordinates_diagonal (d k : ℕ) (lam : A → K)
    (v : ActualInducedTensorInvariants K A d k) :
    actualInducedTensorCoordinates d k (actualInvariantDiagonal d k lam v) =
      invariantWordDiagonal d k lam (actualInducedTensorCoordinates d k v) := by
  apply Subtype.ext
  simp only [actualInducedTensorCoordinates, actualInvariantDiagonal,
    invariantLinearMap_val, invariantsCongr_val]
  rw [invariantWordDiagonal_val d k lam (invariantsCongr (tensorWithInducedCoordinates d k) v),
    invariantsCongr_val]
  let e := (tensorWithInducedCoordinates (K := K) (A := A) d k).toLinearMap
  let f := (ambientTensorDiagonal d k lam).hom.lTensor (wordInducedCharacter K d k).ρ
  let g := (ambientWordDiagonal d k lam).hom.lTensor (wordInducedCharacter K d k).ρ
  have hf : e.comp f.toLinearMap = g.toLinearMap.comp e := by
    apply TensorProduct.ext'
    intro u x
    change (tensorWithInducedCoordinates d k) (f (u ⊗ₜ[K] x)) =
      g ((tensorWithInducedCoordinates d k) (u ⊗ₜ[K] x))
    simp only [f, g, IntertwiningMap.lTensor_apply]
    change (TensorProduct.congr (LinearEquiv.refl K _)
        (ambientTensorCoordinatesEquiv d k).toLinearEquiv) (u ⊗ₜ[K] ambientTensorDiagonal d k lam x) =
      g ((TensorProduct.congr (LinearEquiv.refl K _)
        (ambientTensorCoordinatesEquiv d k).toLinearEquiv) (u ⊗ₜ[K] x))
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    simp only [LinearEquiv.refl_apply, g, IntertwiningMap.lTensor_apply]
    change u ⊗ₜ[K] tensorCoordinates (ambientTensorDiagonal d k lam x) =
      u ⊗ₜ[K] ambientWordDiagonal d k lam (tensorCoordinates x)
    rw [ambientTensorDiagonal_coordinates]
  exact DFunLike.congr_fun hf v.val

variable [CharZero K] [LinearOrder A]

/-- The diagonal character polynomial computes the trace of the raw
indexed tensor action on the actual induced invariants. -/
theorem eval₂_actualInducedTensorTrace (d k : ℕ) (lam : A → K) :
    MvPolynomial.eval₂Hom (Nat.castRingHom K) lam (diagonalWeightPolynomial A d k) =
      LinearMap.trace K (ActualInducedTensorInvariants K A d k) (actualInvariantDiagonal d k lam) := by
  rw [eval₂_invariantWordTrace, ← LinearMap.trace_conj' _ (actualInducedTensorCoordinates d k)]
  congr 1
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.conj_apply_apply, actualInducedTensorCoordinates_diagonal,
    LinearEquiv.apply_symm_apply]

/-- The exact mixed derivative of the diagonal trace polynomial for
the raw induced tensor invariants with m−1 letters. -/
theorem actualInducedTensor_C2 (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    (∀ lam : Fin (m - 1) → K,
      MvPolynomial.eval₂Hom (Nat.castRingHom K) lam
        (diagonalWeightPolynomial (Fin (m - 1)) d (n - d)) =
      LinearMap.trace K (ActualInducedTensorInvariants K (Fin (m - 1)) d (n - d))
        (actualInvariantDiagonal d (n - d) lam)) ∧
    (MvPolynomial.eval (fun _ => 1) (iteratedPartial (List.finRange (m - 1))
      (diagonalWeightPolynomial (Fin (m - 1)) d (n - d))) =
        Nat.choose (m - 1) d * Nat.choose (n + m - 2) (2 * m - 3)) :=
  ⟨eval₂_actualInducedTensorTrace d (n - d), mixed_partial_trace_C2 m n d hm hmn hd⟩

end
end OddTwin.Certs.SchurWeyl
