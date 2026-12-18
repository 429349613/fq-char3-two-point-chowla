module

public import OddTwin.Certs.SchurWeylOrientationSplit
public import OddTwin.Certs.SchurWeylProductInvariants
public import OddTwin.Certs.SchurWeylBlockDimensions

/-!
# Sawin's actual restricted Schur–Weyl spaces

The representation in this file is the tensor of the actual induced
representation with the signed indexed coefficient tensor on the active
slots only. The removed group acts only on the restricted induced
representation. This is the space appearing in Sawin's definition of
`V_ρ^r` (Acta Mathematica 233 (2024), p. 291).
-/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section CoefficientTensor

variable (K A P : Type) [Field K] [Fintype A] [Fintype P] [DecidableEq P]

/-- Signed permutation action in coefficient word coordinates for any finite slot type. -/
def activeCoefficientWords : Representation K (Perm P) ((P → A) → K) :=
  twistRepresentation (coordinateRepresentation K P A) (signCharacter K P)

omit [Fintype A] in
theorem activeCoefficientWords_apply (g : Perm P) (v : (P → A) → K) (w : P → A) :
    activeCoefficientWords K A P g v w = (signCharacter K P g : K) * v (permuteWord g.symm w) := by
  rw [activeCoefficientWords, twistRepresentation_apply, Pi.smul_apply, smul_eq_mul,
    coordinateRepresentation_apply]

/-- The actual indexed coefficient tensor, with the sign of active permutations. -/
def activeCoefficientTensor : Representation K (Perm P) (⨂[K] _ : P, A → K) :=
  (LinearEquiv.conjRingEquiv (tensorCoordinates (K := K) (I := P) (A := A)).symm).toMonoidHom.comp
    (activeCoefficientWords K A P)

theorem activeCoefficientTensor_coordinates (g : Perm P) (v : ⨂[K] _ : P, A → K) :
    tensorCoordinates (activeCoefficientTensor K A P g v) =
      activeCoefficientWords K A P g (tensorCoordinates v) := by
  let e := tensorCoordinates (K := K) (I := P) (A := A)
  change e (e.symm (activeCoefficientWords K A P g (e v))) = _
  exact e.apply_symm_apply _

/-- Permutations literally act by reindexing the tensor factors and multiplying by their sign. -/
theorem activeCoefficientTensor_apply (g : Perm P) (v : ⨂[K] _ : P, A → K) :
    activeCoefficientTensor K A P g v =
      (signCharacter K P g : K) • PiTensorProduct.reindex K (fun _ : P => A → K) g v := by
  apply (tensorCoordinates (K := K) (I := P) (A := A)).injective
  rw [activeCoefficientTensor_coordinates, map_smul]
  funext w
  rw [activeCoefficientWords_apply, Pi.smul_apply, smul_eq_mul, tensorCoordinates_reindex]

/-- This is the same signed indexed tensor as in C2 on a two-block slot type. -/
theorem activeCoefficientTensor_twoBlocks (d k : ℕ) :
    activeCoefficientTensor K A (Fin d ⊕ Fin k) = ambientTensorRepresentation K A d k := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  exact (activeCoefficientTensor_apply K A (Fin d ⊕ Fin k) g v).trans
    (ambientTensorRepresentation_apply d k g v).symm

end CoefficientTensor

section TensorCongruence

variable {K G V W X Y : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {ρ : Representation K G V} {σ : Representation K G W}
  {τ : Representation K G X} {υ : Representation K G Y}

/-- Equivariant tensor congruence, implemented by the usual linear tensor congruence. -/
def representationTensorCongr (e : ρ.Equiv σ) (f : τ.Equiv υ) :
    (ρ.tprod τ).Equiv (σ.tprod υ) :=
  .mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv) fun g => by
    apply TensorProduct.ext'
    intro v x
    simp only [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul]
    exact congrArg₂ (fun a b => a ⊗ₜ[K] b)
      (e.toIntertwiningMap.isIntertwining _ _ g v)
      (f.toIntertwiningMap.isIntertwining _ _ g x)

end TensorCongruence

section Restricted

variable (K A : Type) [Field K] [CharZero K] [Fintype A]

/-- The actual restricted coefficient tensor times the restricted inducing space. -/
abbrev ActualRestrictedCarrier {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :=
  (⨂[K] _ : Fin p, A → K) ⊗[K] Rep.res (relabelYoungMap e) (wordInducedCharacter K d k)

/-- The actual restricted representation, with the sign twist only on active slots. -/
def actualRestrictedRep {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    Representation K (Perm (Fin p) × Perm (Fin r)) (ActualRestrictedCarrier K A e) :=
  Representation.tprod
    ((activeCoefficientTensor K A (Fin p)).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r))))
    (Rep.res (relabelYoungMap e) (wordInducedCharacter K d k)).ρ

/-- Sawin's `V_ρ^r`: fixed vectors of the actual restricted representation. -/
abbrev ActualRestrictedInvariants {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :=
  Representation.invariants (V := ActualRestrictedCarrier K A e) (actualRestrictedRep K A e)

/-- The actual active tensor carrier in a prescribed exterior degree. -/
abbrev ActiveOrientationCarrier (p l : ℕ) :=
  (⨂[K] _ : Fin p, A → K) ⊗[K] twistedWords (A := Fin p) (signCharacter K (Fin l))

/-- The actual active part in a prescribed exterior degree, with no reference to a dimension model. -/
def activeOrientationTensorRep (p l : ℕ) : Representation K (Perm (Fin p)) (ActiveOrientationCarrier K A p l) :=
  Representation.tprod (activeCoefficientTensor K A (Fin p)) (letterPermutation K (Fin p) l)

/-- The genuinely fixed part of the active tensor. -/
abbrev ActiveOrientationInvariants (p l : ℕ) :=
  Representation.invariants (V := ActiveOrientationCarrier K A p l) (activeOrientationTensorRep K A p l)

/-- The independent actual fixed-space factors in an overlap degree. -/
abbrev RestrictedFixedFactor (p r l b : ℕ) :=
  ActiveOrientationInvariants K A p l ⊗[K] (letterPermutation K (Fin r) b).invariants

omit [CharZero K] in
theorem splitOrientationProductRep_pointwise (p r k : ℕ) :
    splitOrientationProductRep K (Fin p) (Fin r) k =
      pointwiseRep (W := SplitOrientationFactor K (Fin p) (Fin r)) (fun j : Fin (k + 1) =>
        splitOrientationRep K (Fin p) (Fin r) (k - j.val) j.val) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  funext j
  rw [splitOrientationProductRep_apply, pointwiseRep_apply]

def regroupRestrictedBlock (p r l b : ℕ) :
    (Representation.tprod
        ((activeCoefficientTensor K A (Fin p)).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r))))
        (splitOrientationRep K (Fin p) (Fin r) l b)).Equiv
      (independentTensorRep (V := ActiveOrientationCarrier K A p l)
        (activeOrientationTensorRep K A p l) (letterPermutation K (Fin r) b)) := by
  let ρ := (activeCoefficientTensor K A (Fin p)).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r)))
  let σ := (letterPermutation K (Fin p) l).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r)))
  let τ := (letterPermutation K (Fin r) b).comp (MonoidHom.snd (Perm (Fin p)) (Perm (Fin r)))
  change (Representation.tprod ρ (Representation.tprod σ τ)).Equiv
    (Representation.tprod (Representation.tprod ρ σ) τ)
  exact (Representation.TensorProduct.assoc ρ σ τ).symm

/-- The full coefficient tensor times one split orientation block. -/
abbrev JointOrientationCarrier (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) :=
  (⨂[K] _ : Fin p, A → K) ⊗[K] SplitOrientationFactor K (Fin p) (Fin r) j

/-- The group action on one split orientation block coupled to the active coefficients. -/
def jointOrientationRep (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) :
    Representation K (Perm (Fin p) × Perm (Fin r)) (JointOrientationCarrier K A p r j) :=
  Representation.tprod
    ((activeCoefficientTensor K A (Fin p)).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r))))
    (splitOrientationRep K (Fin p) (Fin r) (k - j.val) j.val)

set_option maxHeartbeats 450000 in
/-- The ambient restricted representation is the product of the joint orientation blocks. -/
def actualRestrictedAmbientEquiv {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    (actualRestrictedRep K A e).Equiv
      (pointwiseRep (W := JointOrientationCarrier K A p r (k := k)) (jointOrientationRep K A p r (k := k))) := by
  let ρ := (activeCoefficientTensor K A (Fin p)).comp (MonoidHom.fst (Perm (Fin p)) (Perm (Fin r)))
  let σ := fun j : Fin (k + 1) => splitOrientationRep K (Fin p) (Fin r) (k - j.val) j.val
  have η : (Rep.res (relabelYoungMap e) (wordInducedCharacter K d k)).ρ.Equiv
      (pointwiseRep (W := SplitOrientationFactor K (Fin p) (Fin r)) σ) := by
    change (Rep.res (relabelYoungMap e) (wordInducedCharacter K d k)).ρ.Equiv
      (pointwiseRep (W := SplitOrientationFactor K (Fin p) (Fin r)) (fun j : Fin (k + 1) =>
        splitOrientationRep K (Fin p) (Fin r) (k - j.val) j.val))
    rw [← splitOrientationProductRep_pointwise]
    exact Representation.equivOfIso (inducedOrientationYoungSplitIso K e)
  let ε := representationTensorCongr
    (V := ⨂[K] _ : Fin p, A → K) (W := ⨂[K] _ : Fin p, A → K)
    (X := Rep.res (relabelYoungMap e) (wordInducedCharacter K d k))
    (Y := SplitOrientationSpace K (Fin p) (Fin r) k)
    (Representation.Equiv.refl ρ) η
  let ζ := tensorPointwiseEquiv (V := ⨂[K] _ : Fin p, A → K)
    (W := SplitOrientationFactor K (Fin p) (Fin r)) ρ σ
  exact ε.trans ζ

/-- The fixed vectors of one joint block. -/
abbrev JointOrientationInvariants (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) :=
  Representation.invariants (V := JointOrientationCarrier K A p r j) (jointOrientationRep K A p r j)

/-- Regroup one joint block and separate the invariants of the independent groups. -/
def jointOrientationFixedEquiv (p r : ℕ) {k : ℕ} (j : Fin (k + 1)) :
    JointOrientationInvariants K A p r j ≃ₗ[K] RestrictedFixedFactor K A p r (k - j.val) j.val := by
  letI : Invertible (Fintype.card (Perm (Fin p)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  letI : Invertible (Fintype.card (Perm (Fin r)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  letI : AddCommGroup (ActiveOrientationCarrier K A p (k - j.val)) :=
    TensorProduct.addCommGroup
  letI : AddCommGroup (ActiveOrientationCarrier K A p (k - j.val) ⊗[K]
      twistedWords (A := Fin r) (signCharacter K (Fin j.val))) :=
    TensorProduct.addCommGroup
  let lift := invariantsCongr (V := JointOrientationCarrier K A p r j)
    (W := ActiveOrientationCarrier K A p (k - j.val) ⊗[K]
      twistedWords (A := Fin r) (signCharacter K (Fin j.val)))
    (regroupRestrictedBlock K A p r (k - j.val) j.val)
  let sep := independentTensorFixedEquiv (V := ActiveOrientationCarrier K A p (k - j.val))
    (activeOrientationTensorRep K A p (k - j.val)) (letterPermutation K (Fin r) j.val)
  exact lift.trans sep.symm

/-- Explicit factorization of Sawin's actual restricted invariants into fixed-space tensor products.
Both the Young restriction and passage to fixed vectors are equivariant linear equivalences. -/
def actualRestrictedFixedEquiv {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    ActualRestrictedInvariants K A e ≃ₗ[K]
      ∀ j : Fin (k + 1), RestrictedFixedFactor K A p r (k - j.val) j.val := by
  let ambient := invariantsCongr (V := ActualRestrictedCarrier K A e)
    (W := ∀ j : Fin (k + 1), JointOrientationCarrier K A p r j) (actualRestrictedAmbientEquiv K A e)
  let product := pointwiseFixedEquiv (W := JointOrientationCarrier K A p r (k := k)) (jointOrientationRep K A p r (k := k))
  let blocks := LinearEquiv.piCongrRight (jointOrientationFixedEquiv K A p r (k := k))
  exact ambient.trans (product.trans blocks)

end Restricted

end
end OddTwin.Certs.SchurWeyl
