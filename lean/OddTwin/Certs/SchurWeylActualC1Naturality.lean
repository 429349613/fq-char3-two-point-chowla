module

public import OddTwin.Certs.SchurWeylActualRestrictedDiagonal
public import OddTwin.Certs.SchurWeylFixedTrace

/-! # Natural transport of the active diagonal along the actual C1 splitting -/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K A : Type} [Field K] [CharZero K] [Fintype A]

/-- The actual restricted ambient equivalence commutes with every map on the active
coefficient tensor, independently of the operator on the oriented block. -/
theorem actualRestrictedAmbientEquiv_left_map {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k))
    (f : Module.End K (⨂[K] _ : Fin p, A → K)) (v : ActualRestrictedCarrier K A e) :
    actualRestrictedAmbientEquiv K A e (TensorProduct.map f LinearMap.id v) =
      fun j => TensorProduct.map f LinearMap.id (actualRestrictedAmbientEquiv K A e v j) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    funext j
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, actualRestrictedAmbientEquiv,
      Representation.Equiv.trans_apply, representationTensorCongr, tensorPointwiseEquiv,
      Representation.Equiv.mk_apply, TensorProduct.congr_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.refl_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    funext j
    change TensorProduct.map f LinearMap.id (actualRestrictedAmbientEquiv K A e x j) +
      TensorProduct.map f LinearMap.id (actualRestrictedAmbientEquiv K A e y j) =
        TensorProduct.map f LinearMap.id
          (actualRestrictedAmbientEquiv K A e x j + actualRestrictedAmbientEquiv K A e y j)
    rw [map_add]

/-- The split diagonal on one joint block before regrouping its tensor factors. -/
def jointOrientationDiagonal (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) (lam : A → K) :
    (jointOrientationRep K A p r j).IntertwiningMap (jointOrientationRep K A p r j) :=
  (pullbackIntertwiningEnd (activeCoefficientDiagonal (P := Fin p) lam)
    (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r)))).rTensor
      (splitOrientationRep K (Fin p) (Fin r) (k - j.val) j.val)

/-- The joint fixed-space diagonal before regrouping. -/
def jointOrientationFixedDiagonal (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) (lam : A → K) :
    Module.End K (JointOrientationInvariants K A p r j) :=
  invariantLinearMap (jointOrientationDiagonal p r j lam)

omit [CharZero K] in
/-- The regrouping associator carries a map on the first tensor factor to
the corresponding map of the regrouped active coefficient factor. -/
theorem regroupRestrictedBlock_diagonal (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) (lam : A → K)
    (v : JointOrientationCarrier K A p r j) :
    regroupRestrictedBlock K A p r (k - j.val) j.val (jointOrientationDiagonal p r j lam v) =
      independentTensorEndLeft (V := ActiveOrientationCarrier K A p (k - j.val))
        (σ := letterPermutation K (Fin r) j.val)
          ((activeCoefficientDiagonal (P := Fin p) lam).rTensor
            (letterPermutation K (Fin p) (k - j.val)))
        (regroupRestrictedBlock K A p r (k - j.val) j.val v) := by
  let R := regroupRestrictedBlock K A p r (k - j.val) j.val
  let D := jointOrientationDiagonal p r j lam
  let E := independentTensorEndLeft (V := ActiveOrientationCarrier K A p (k - j.val))
        (σ := letterPermutation K (Fin r) j.val)
    ((activeCoefficientDiagonal (P := Fin p) lam).rTensor (letterPermutation K (Fin p) (k - j.val)))
  change R (D v) = E (R v)
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | tmul u w =>
      change (TensorProduct.assoc K _ _ _).symm
        (activeCoefficientDiagonal lam x ⊗ₜ[K] (u ⊗ₜ[K] w)) =
        E ((TensorProduct.assoc K _ _ _).symm (x ⊗ₜ[K] (u ⊗ₜ[K] w)))
      rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
      simp only [E, independentTensorEndLeft_tmul, IntertwiningMap.rTensor_apply]
    | add u w hu hw =>
      simp only [TensorProduct.tmul_add, map_add, hu, hw]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end
end OddTwin.Certs.SchurWeyl
