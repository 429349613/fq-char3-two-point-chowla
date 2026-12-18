module

public import OddTwin.Certs.SchurWeylActualRestrictedDiagonal

/-! # The diagonal of an active overlap is the actual induced C2 diagonal -/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K A : Type} [Field K] [CharZero K] [Fintype A]

omit [CharZero K] in
/-- The active invariant diagonal acts on the raw tensor before passing to invariants. -/
theorem activeOrientationInvariantDiagonal_val (p l : ℕ) (lam : A → K)
    (v : ActiveOrientationInvariants K A p l) :
    (activeOrientationInvariantDiagonal p l lam v).val =
      TensorProduct.map (activeCoefficientDiagonal (P := Fin p) lam).toLinearMap LinearMap.id v.val := by
  rw [activeOrientationInvariantDiagonal, invariantLinearMap_val]
  rfl

/-- The active equivariant normalization moves the active diagonal to the other tensor side
and relabels its slots. -/
theorem activeOrientationRepresentationEquiv_diagonal {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) (lam : A → K)
    (v : (wordInducedCharacter K d l) ⊗[K] WordTensor K A d l) :
    activeOrientationRepresentationEquiv e
      (TensorProduct.map LinearMap.id
        (PiTensorProduct.map (fun _ : Fin d ⊕ Fin l => letterDiagonal lam)) v) =
    TensorProduct.map (activeCoefficientDiagonal (P := Fin p) lam).toLinearMap LinearMap.id
      (activeOrientationRepresentationEquiv e v) := by
  induction v using TensorProduct.inductionOn with
  | tmul u x =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    have h := relabelActiveTensor_diagonal e lam x
    rw [activeCoefficientDiagonal_apply] at h
    exact congrArg (fun t => t ⊗ₜ[K] relabelAlternating e l ((inducedOrientationIso K d l).hom.hom u)) h
  | add u x hu hx => simp only [map_add, hu, hx]

/-- The active normalization is compatible with the literal diagonal on the fixed space. -/
theorem activeOrientationFixedEquiv_diagonal {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) (lam : A → K)
    (v : ActualInducedTensorInvariants K A d l) :
    activeOrientationFixedEquiv e (actualInvariantDiagonal d l lam v) =
      activeOrientationInvariantDiagonal p l lam (activeOrientationFixedEquiv e v) := by
  apply Subtype.ext
  simp only [activeOrientationFixedEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    invariantsCongr_val, activeOrientationInvariantDiagonal_val]
  rw [actualInvariantDiagonal_val d l lam v]
  exact activeOrientationRepresentationEquiv_diagonal e lam v.val

variable [LinearOrder A]

/-- The actual active trace equals the same exterior–symmetric diagonal polynomial as before,
on the full active alphabet. -/
theorem eval₂_activeOrientationInvariantTrace {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) (lam : A → K) :
    MvPolynomial.eval₂Hom (Nat.castRingHom K) lam (diagonalWeightPolynomial A d l) =
      LinearMap.trace K (ActiveOrientationInvariants K A p l)
        (activeOrientationInvariantDiagonal p l lam) := by
  let X := ActualInducedTensorInvariants K A d l
  let Y := ActiveOrientationInvariants K A p l
  let _ : AddCommGroup (ActiveOrientationCarrier K A p l) := TensorProduct.addCommGroup
  let _ : AddCommGroup X := X.addCommGroup
  let _ : AddCommGroup Y := Y.addCommGroup
  let E := activeOrientationFixedEquiv (K := K) (A := A) e
  have htrace : LinearMap.trace K Y (E.conj (actualInvariantDiagonal d l lam)) =
      LinearMap.trace K X (actualInvariantDiagonal d l lam) :=
    LinearMap.trace_conj' _ E
  rw [eval₂_actualInducedTensorTrace, ← htrace]
  congr 1
  apply LinearMap.ext
  intro w
  rw [LinearEquiv.conj_apply_apply]
  change activeOrientationFixedEquiv e (actualInvariantDiagonal d l lam (E.symm w)) = _
  rw [activeOrientationFixedEquiv_diagonal, show activeOrientationFixedEquiv e (E.symm w) = w from
    E.apply_symm_apply w]

end
end OddTwin.Certs.SchurWeyl
