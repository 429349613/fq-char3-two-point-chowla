module

public import OddTwin.Certs.SchurWeylActiveRelabel

/-!
# Literal active-slot diagonal in Sawin's restricted space

The diagonal acts on every active coefficient factor, acts trivially on
the restricted induced representation, and commutes with relabelling
the active slots.
-/

@[expose] public section

open Function Equiv Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Diagonal

variable {K A P Q : Type} [Field K] [Fintype A] [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]

/-- The ordinary diagonal scaling on the literal active coefficient tensor power. -/
def activeCoefficientDiagonal (lam : A → K) :
    (activeCoefficientTensor K A P).IntertwiningMap (activeCoefficientTensor K A P) :=
  ⟨PiTensorProduct.map (fun _ : P => letterDiagonal lam), fun g => by
    apply LinearMap.ext
    intro v
    apply (tensorCoordinates (K := K) (I := P) (A := A)).injective
    funext w
    change tensorCoordinates (PiTensorProduct.map (fun _ : P => letterDiagonal lam)
      (activeCoefficientTensor K A P g v)) w =
      tensorCoordinates (activeCoefficientTensor K A P g
        (PiTensorProduct.map (fun _ : P => letterDiagonal lam) v)) w
    rw [tensorCoordinates_slotDiagonal, activeCoefficientTensor_coordinates, activeCoefficientWords_apply,
      activeCoefficientTensor_coordinates, activeCoefficientWords_apply, tensorCoordinates_slotDiagonal,
      wordWeight_permuteWord]
    ring⟩

theorem activeCoefficientDiagonal_apply (lam : A → K) (v : ⨂[K] _ : P, A → K) :
    activeCoefficientDiagonal lam v = PiTensorProduct.map (fun _ : P => letterDiagonal lam) v :=
  rfl

/-- Relabelling the active indexed tensor does not change the diagonal operator. -/
theorem relabelActiveTensor_diagonal (e : P ≃ Q) (lam : A → K) (v : ⨂[K] _ : P, A → K) :
    relabelActiveTensor e (activeCoefficientDiagonal lam v) =
      activeCoefficientDiagonal lam (relabelActiveTensor e v) := by
  apply (tensorCoordinates (K := K) (I := Q) (A := A)).injective
  funext w
  rw [activeCoefficientDiagonal_apply, activeCoefficientDiagonal_apply,
    relabelActiveTensor_coordinates, tensorCoordinates_slotDiagonal, tensorCoordinates_slotDiagonal,
    relabelActiveTensor_coordinates]
  have h : wordWeight lam (w ∘ e) = wordWeight lam w := by
    rw [wordWeight_eq_prod, wordWeight_eq_prod]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  rw [h]

end Diagonal

section Restricted

variable {K A : Type} [Field K] [CharZero K] [Fintype A]

/-- Pull back an endomorphism along the same group homomorphism on both sides. -/
def pullbackIntertwiningEnd {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module K V]
    {ρ : Representation K H V} (f : ρ.IntertwiningMap ρ) (ψ : G →* H) :
      Representation.IntertwiningMap (ρ.comp ψ) (ρ.comp ψ) :=
  ⟨f.toLinearMap, fun g => f.isIntertwining' (ψ g)⟩

/-- The diagonal endomorphism on the actual (V^r): scale the coefficient
tensor on active slots only, then restrict the resulting tensor map to fixed vectors. -/
def actualRestrictedDiagonal {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k))
    (lam : A → K) : Module.End K (ActualRestrictedInvariants K A e) :=
  invariantLinearMap
    ((pullbackIntertwiningEnd (activeCoefficientDiagonal (P := Fin p) lam)
      (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r)))).rTensor
      (Rep.res (relabelYoungMap e) (wordInducedCharacter K d k)).ρ)

/-- The diagonal on one independent active orientation coefficient factor. -/
def activeOrientationInvariantDiagonal (p l : ℕ) (lam : A → K) :
    Module.End K (ActiveOrientationInvariants K A p l) :=
  invariantLinearMap ((activeCoefficientDiagonal (P := Fin p) lam).rTensor (letterPermutation K (Fin p) l))

end Restricted

end
end OddTwin.Certs.SchurWeyl
