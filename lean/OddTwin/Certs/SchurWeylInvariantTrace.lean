module

public import OddTwin.Certs.SchurWeylInvariants
public import OddTwin.Certs.SchurWeylC2

/-!
# Diagonal trace on the literal induced tensor invariants

The ambient diagonal endomorphism is equivariant under the permutation
action. Tensor-invariant reciprocity transports this endomorphism to the
mixed weight basis, where its diagonal entries are explicit.
-/

public section

open CategoryTheory Equiv Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {K A : Type} [Field K]

/-- Diagonal word reweighting commutes with the ambient signed
permutation representation. -/
def ambientWordDiagonal (d k : ℕ) (lam : A → K) :
    signedWordObject K A d k ⟶ signedWordObject K A d k :=
  Rep.ofHom ⟨
    { toFun := fun v w => wordWeight lam w * v w
      map_add' v z := by funext w; exact mul_add _ _ _
      map_smul' c v := by
        funext w
        change wordWeight lam w * (c * v w) = c * (wordWeight lam w * v w)
        ring }, by
    intro s
    apply LinearMap.ext
    intro v
    funext w
    change wordWeight lam w * ambientSignedRepresentation K A d k s v w =
      ambientSignedRepresentation K A d k s (fun z => wordWeight lam z * v z) w
    rw [ambientSignedRepresentation_apply, ambientSignedRepresentation_apply, wordWeight_permuteWord]
    ring⟩

theorem ambientWordDiagonal_apply (d k : ℕ) (lam : A → K)
    (v : ((Fin d ⊕ Fin k) → A) → K) (w : (Fin d ⊕ Fin k) → A) :
    ambientWordDiagonal d k lam v w = wordWeight lam w * v w := by rfl

/-- The actual diagonal action on the invariant tensor subspace. -/
def invariantWordDiagonal (d k : ℕ) (lam : A → K) :
    Module.End K (InducedTensorInvariants K A d k) :=
  invariantLinearMap ((ambientWordDiagonal d k lam).hom.lTensor (wordInducedCharacter K d k).ρ)

theorem invariantWordDiagonal_val (d k : ℕ) (lam : A → K)
    (v : InducedTensorInvariants K A d k) :
    (invariantWordDiagonal d k lam v).val =
      (ambientWordDiagonal d k lam).hom.lTensor (wordInducedCharacter K d k).ρ v.val :=
  invariantLinearMap_val _ _

variable [CharZero K] [Fintype A] [LinearOrder A]

/-- The fixed tensor coordinates are indexed by the exterior support and
the symmetric multiplicity. -/
def invariantWordCoordinates (d k : ℕ) :
    InducedTensorInvariants K A d k ≃ₗ[K] ((ExteriorIndex A d × WeakContent A k) → K) :=
  (inducedTensorInvariantsBlocks d k).trans (mixedCoordinates d k)

/-- In coordinates the actual diagonal action scales each invariant
word by its ambient tensor weight. -/
theorem invariantWordCoordinates_diagonal (d k : ℕ) (lam : A → K)
    (v : InducedTensorInvariants K A d k) (p : ExteriorIndex A d × WeakContent A k) :
    invariantWordCoordinates d k (invariantWordDiagonal d k lam v) p =
      wordWeight lam (Sum.elim (exteriorWord p.1) (contentWord p.2)) *
        invariantWordCoordinates d k v p := by
  classical
  let φ := twoBlockHom (Fin d) (Fin k)
  let χ := inducingCharacter K d k
  let L := Rep.of (characterLine χ)
  let B := signedWordObject K A d k
  let f := ambientWordDiagonal d k lam
  let w := Sum.elim (exteriorWord p.1) (contentWord p.2)
  let e := restrictIndTensorInvariantEquiv φ L B
  simp only [invariantWordCoordinates, LinearEquiv.trans_apply, mixedCoordinates_apply]
  rw [inducedTensorInvariantsBlocks_apply d k (invariantWordDiagonal d k lam v)
      (exteriorWord p.1, contentWord p.2),
    inducedTensorInvariantsBlocks_apply d k v (exteriorWord p.1, contentWord p.2)]
  unfold invariantWordDiagonal
  change TensorProduct.lid K _ (e (invariantLinearMap (f.hom.lTensor (Rep.ind φ L).ρ) v)).val w =
    wordWeight lam w * TensorProduct.lid K _ (e v).val w
  have hn := restrictIndTensorInvariantEquiv_natural φ L f v
  change e (invariantLinearMap (f.hom.lTensor (Rep.ind φ L).ρ) v) =
    invariantLinearMap (((Rep.resFunctor φ).map f).hom.lTensor L.ρ) (e v) at hn
  rw [hn, invariantLinearMap_val]
  have ht := characterTensorEquiv_natural_apply (((Rep.resFunctor φ).map f).hom) χ (e v).val
  simp only [characterTensorEquiv_apply] at ht
  rw [ht]
  exact ambientWordDiagonal_apply d k lam (TensorProduct.lid K _ (e v).val) w

omit [CharZero K] in
private theorem trace_diagonalWord {J : Type} [Fintype J] [DecidableEq J]
    (w : J → K) (f : Module.End K (J → K)) (hf : ∀ v j, f v j = w j * v j) :
    LinearMap.trace K (J → K) f = ∑ j, w j := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K J), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp [hf]

/-- The diagonal trace on the literal invariant tensor space is the
product of the alternating and symmetric traces. -/
theorem invariantWordDiagonal_trace (d k : ℕ) (lam : A → K) :
    LinearMap.trace K (InducedTensorInvariants K A d k) (invariantWordDiagonal d k lam) =
      LinearMap.trace K
        (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
          twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ))
        (TensorProduct.map (twistedDiagonal _ lam) (twistedDiagonal _ lam)) := by
  classical
  rw [← LinearMap.trace_conj' _ (invariantWordCoordinates d k), twoBlock_tensor_trace]
  calc
    _ = ∑ p : ExteriorIndex A d × WeakContent A k,
        wordWeight lam (Sum.elim (exteriorWord p.1) (contentWord p.2)) := by
      apply trace_diagonalWord
      intro v p
      rw [LinearEquiv.conj_apply]
      change invariantWordCoordinates d k (invariantWordDiagonal d k lam
        ((invariantWordCoordinates d k).symm v)) p = _
      rw [invariantWordCoordinates_diagonal, LinearEquiv.apply_symm_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro m _
      rw [wordWeight_sumElim, wordWeight_exteriorWord, wordWeight_content, ← wordContent_val,
        wordContent_contentWord]

/-- Evaluating the explicit polynomial gives the diagonal character of
the actual induced tensor-invariant space. -/
theorem eval₂_invariantWordTrace (d k : ℕ) (lam : A → K) :
    MvPolynomial.eval₂Hom (Nat.castRingHom K) lam (diagonalWeightPolynomial A d k) =
      LinearMap.trace K (InducedTensorInvariants K A d k) (invariantWordDiagonal d k lam) := by
  rw [invariantWordDiagonal_trace, eval₂_diagonalWeightPolynomial]

/-- The diagonal character polynomial for the induced invariants with
m−1 letters has the exact mixed derivative of Lemma 5.1. -/
theorem invariantWord_C2 (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    (∀ lam : Fin (m - 1) → K,
      MvPolynomial.eval₂Hom (Nat.castRingHom K) lam
        (diagonalWeightPolynomial (Fin (m - 1)) d (n - d)) =
      LinearMap.trace K (InducedTensorInvariants K (Fin (m - 1)) d (n - d))
        (invariantWordDiagonal d (n - d) lam)) ∧
    (MvPolynomial.eval (fun _ => 1) (iteratedPartial (List.finRange (m - 1))
      (diagonalWeightPolynomial (Fin (m - 1)) d (n - d))) =
        Nat.choose (m - 1) d * Nat.choose (n + m - 2) (2 * m - 3)) :=
  ⟨eval₂_invariantWordTrace d (n - d), mixed_partial_trace_C2 m n d hm hmn hd⟩

end
end OddTwin.Certs.SchurWeyl
