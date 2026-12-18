module

public import OddTwin.Certs.SchurWeylActualC1Naturality

/-! # Natural transport of the actual diagonal on restricted fixed vectors -/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K A : Type} [Field K] [CharZero K] [Fintype A]

omit [CharZero K] in
/-- The fixed-vector diagonal is the underlying active linear map tensored with the identity. -/
theorem actualRestrictedDiagonal_val {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k))
    (lam : A → K) (v : ActualRestrictedInvariants K A e) :
    (actualRestrictedDiagonal e lam v).val =
      TensorProduct.map (activeCoefficientDiagonal (P := Fin p) lam).toLinearMap LinearMap.id v.val := by
  rw [actualRestrictedDiagonal, invariantLinearMap_val]
  rfl

omit [CharZero K] in
/-- The same underlying formula in one joint block. -/
theorem jointOrientationFixedDiagonal_val (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) (lam : A → K)
    (v : JointOrientationInvariants K A p r j) :
    (jointOrientationFixedDiagonal p r j lam v).val =
      TensorProduct.map (activeCoefficientDiagonal (P := Fin p) lam).toLinearMap LinearMap.id v.val := by
  rw [jointOrientationFixedDiagonal, invariantLinearMap_val]
  rfl

/-- The joint invariant equivalence carries its diagonal to the active fixed diagonal
tensored with the identity on the removed invariants. -/
theorem jointOrientationFixedEquiv_diagonal (p r : ℕ) {k : ℕ} (j : Fin (k + 1))
    (lam : A → K) (v : JointOrientationInvariants K A p r j) :
    jointOrientationFixedEquiv K A p r j (jointOrientationFixedDiagonal p r j lam v) =
      TensorProduct.map (activeOrientationInvariantDiagonal p (k - j.val) lam) LinearMap.id
        (jointOrientationFixedEquiv K A p r j v) := by
  let _ : Invertible (Fintype.card (Perm (Fin p)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let _ : Invertible (Fintype.card (Perm (Fin r)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let T := ActiveOrientationCarrier K A p (k - j.val)
  let ρ := activeOrientationTensorRep K A p (k - j.val)
  let σ := letterPermutation K (Fin r) j.val
  let f := (activeCoefficientDiagonal (P := Fin p) lam).rTensor (letterPermutation K (Fin p) (k - j.val))
  let e := independentTensorFixedEquiv (V := T) ρ σ
  let R := regroupRestrictedBlock K A p r (k - j.val) j.val
  let D := independentTensorEndLeft (V := T) (σ := σ) f
  let _ : AddCommGroup T := TensorProduct.addCommGroup
  let _ : AddCommGroup (T ⊗[K] twistedWords (A := Fin r) (signCharacter K (Fin j.val))) :=
    TensorProduct.addCommGroup
  let Rf := invariantsCongr (V := JointOrientationCarrier K A p r j)
    (W := T ⊗[K] twistedWords (A := Fin r) (signCharacter K (Fin j.val))) R
  have hR : Rf (jointOrientationFixedDiagonal p r j lam v) = invariantLinearMap D (Rf v) := by
    apply Subtype.ext
    simpa only [Rf, invariantsCongr_val, jointOrientationFixedDiagonal, invariantLinearMap_val, R, D, f, σ]
      using regroupRestrictedBlock_diagonal (K := K) p r j lam v.val
  change e.symm (Rf (jointOrientationFixedDiagonal p r j lam v)) =
    TensorProduct.map (invariantLinearMap f) LinearMap.id (e.symm (Rf v))
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, hR]
  have h := LinearMap.congr_fun (independentTensorFixed_natural (ρ := ρ) (σ := σ) f) (e.symm (Rf v))
  change e (TensorProduct.map (invariantLinearMap f) LinearMap.id (e.symm (Rf v))) =
    invariantLinearMap D (e (e.symm (Rf v))) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The component of the actual fixed-space split before regrouping its separate factors. -/
def actualRestrictedJointComponent {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k))
    (v : ActualRestrictedInvariants K A e) (j : Fin (k + 1)) : JointOrientationInvariants K A p r j :=
  let F := invariantsCongr (V := ActualRestrictedCarrier K A e)
    (W := ∀ j : Fin (k + 1), JointOrientationCarrier K A p r j) (actualRestrictedAmbientEquiv K A e)
  pointwiseFixedEquiv (W := JointOrientationCarrier K A p r (k := k))
    (jointOrientationRep K A p r (k := k)) (F v) j

/-- Computing one fixed component amounts to applying the ambient intertwiner and taking
the corresponding product coordinate. -/
theorem actualRestrictedJointComponent_val {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k))
    (v : ActualRestrictedInvariants K A e) (j : Fin (k + 1)) :
    (actualRestrictedJointComponent e v j).val = actualRestrictedAmbientEquiv K A e v.val j := by
  change (invariantsCongr (V := ActualRestrictedCarrier K A e)
    (W := ∀ j : Fin (k + 1), JointOrientationCarrier K A p r j)
    (actualRestrictedAmbientEquiv K A e) v).val j = _
  rw [invariantsCongr_val]

theorem actualRestrictedJointComponent_diagonal {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) (lam : A → K)
    (v : ActualRestrictedInvariants K A e) (j : Fin (k + 1)) :
    actualRestrictedJointComponent e (actualRestrictedDiagonal e lam v) j =
      jointOrientationFixedDiagonal p r j lam (actualRestrictedJointComponent e v j) := by
  apply Subtype.ext
  rw [actualRestrictedJointComponent_val, actualRestrictedDiagonal_val,
    actualRestrictedAmbientEquiv_left_map, jointOrientationFixedDiagonal_val, actualRestrictedJointComponent_val]

/-- The exact literal diagonal on Sawin's restricted invariant space is transported
to the product of the active diagonals tensored with the identity on removed invariants. -/
theorem actualRestrictedFixedEquiv_diagonal {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) (lam : A → K)
    (v : ActualRestrictedInvariants K A e) (j : Fin (k + 1)) :
    actualRestrictedFixedEquiv K A e (actualRestrictedDiagonal e lam v) j =
      TensorProduct.map (activeOrientationInvariantDiagonal p (k - j.val) lam) LinearMap.id
        (actualRestrictedFixedEquiv K A e v j) := by
  change jointOrientationFixedEquiv K A p r j
      (actualRestrictedJointComponent e (actualRestrictedDiagonal e lam v) j) =
    TensorProduct.map (activeOrientationInvariantDiagonal p (k - j.val) lam) LinearMap.id
      (jointOrientationFixedEquiv K A p r j (actualRestrictedJointComponent e v j))
  rw [actualRestrictedJointComponent_diagonal, jointOrientationFixedEquiv_diagonal]

end
end OddTwin.Certs.SchurWeyl
