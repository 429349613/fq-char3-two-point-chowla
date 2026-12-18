module

public import OddTwin.Certs.SchurWeylActualRestricted
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Active slot relabelling in the actual restricted spaces

A surviving overlap component is identified with the actual active
induced tensor space previously used for C2. If the orientation degree
is too large for its alphabet, the component is zero.
-/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section Relabel

variable {K A P Q : Type} [Field K] [Fintype A] [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]

/-- Relabel active indexed tensor slots using their word coordinates. -/
def relabelActiveTensor (e : P ≃ Q) :
    (⨂[K] _ : P, A → K) ≃ₗ[K] (⨂[K] _ : Q, A → K) :=
  (tensorCoordinates (I := P)).trans
    ((LinearEquiv.funCongrLeft K K (e.symm.arrowCongr (Equiv.refl A))).trans
      (tensorCoordinates (I := Q)).symm)

omit [DecidableEq P] [DecidableEq Q] in
theorem relabelActiveTensor_coordinates (e : P ≃ Q) (v : ⨂[K] _ : P, A → K) (w : Q → A) :
    tensorCoordinates (relabelActiveTensor e v) w = tensorCoordinates v (w ∘ e) := by
  rw [relabelActiveTensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Relabelled tensor slots commute with the signed action after conjugating permutations. -/
def relabelActiveTensorEquiv (e : P ≃ Q) :
    (activeCoefficientTensor K A P).Equiv
      ((activeCoefficientTensor K A Q).comp e.permCongrHom.toMonoidHom) :=
  .mk (relabelActiveTensor e) fun g => by
    apply LinearMap.ext
    intro v
    change relabelActiveTensor e (activeCoefficientTensor K A P g v) =
      activeCoefficientTensor K A Q (e.permCongr g) (relabelActiveTensor e v)
    apply (tensorCoordinates (K := K) (I := Q) (A := A)).injective
    funext w
    rw [relabelActiveTensor_coordinates, activeCoefficientTensor_coordinates,
      activeCoefficientTensor_coordinates, activeCoefficientWords_apply, activeCoefficientWords_apply,
      relabelActiveTensor_coordinates, signCharacter_permCongr]
    congr 2
    apply congrArg (tensorCoordinates v)
    funext i
    simp [Function.comp_apply, permuteWord_apply, Equiv.permCongr_def]

/-- A surjective pullback of a representation does not change its fixed subspace. -/
theorem invariants_pullback_eq {Γ G V : Type*} [Group Γ] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (f : Γ →* G) (hf : Surjective f) :
    Representation.invariants (V := V) (ρ.comp f) = ρ.invariants := by
  ext v
  change (∀ g : Γ, ρ (f g) v = v) ↔ ∀ g : G, ρ g v = v
  constructor
  · intro h g
    obtain ⟨t, rfl⟩ := hf g
    exact h t
  · exact fun h t => h (f t)

end Relabel

section Active

variable {K A : Type} [Field K] [CharZero K] [Fintype A]

/-- The actual induced orientation and signed tensor after relabelling the active slots. -/
def activeOrientationRepresentationEquiv {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) :
    ((wordInducedCharacter K d l).ρ.tprod (signedTensorObject K A d l).ρ).Equiv
      ((activeOrientationTensorRep K A p l).comp e.permCongrHom.toMonoidHom) := by
  let φ := e.permCongrHom.toMonoidHom
  let orient : (letterPermutation K (Fin d ⊕ Fin l) l).Equiv
      ((letterPermutation K (Fin p) l).comp φ) :=
    .mk (relabelAlternating e l) fun g => by
      apply LinearMap.ext
      intro v
      change relabelAlternating e l (letterPermutation K (Fin d ⊕ Fin l) l g v) =
        letterPermutation K (Fin p) l (e.permCongr g) (relabelAlternating e l v)
      have h : e.symm.permCongr (e.permCongr g) = g := e.permCongr.symm_apply_apply g
      simpa only [h] using relabelAlternating_natural e l (e.permCongr g) v
  let i := (Representation.equivOfIso (inducedOrientationIso K d l)).trans orient
  let t : (signedTensorObject K A d l).ρ.Equiv
      ((activeCoefficientTensor K A (Fin p)).comp φ) :=
    .mk (relabelActiveTensor e) fun g => by
      apply LinearMap.ext
      intro v
      change relabelActiveTensor e (ambientTensorRepresentation K A d l g v) =
        activeCoefficientTensor K A (Fin p) (e.permCongr g) (relabelActiveTensor e v)
      rw [← activeCoefficientTensor_twoBlocks]
      exact (relabelActiveTensorEquiv (K := K) (A := A) e).toIntertwiningMap.isIntertwining _ _ g v
  exact (representationTensorCongr i t).trans (Representation.TensorProduct.comm _ _)

/-- On pure tensors, the active representation equivalence relabels the coefficient
tensor, relabels the induced orientation, and exchanges the two factors. -/
theorem activeOrientationRepresentationEquiv_tmul {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) (u : wordInducedCharacter K d l) (x : WordTensor K A d l) :
    activeOrientationRepresentationEquiv e (u ⊗ₜ[K] x) =
      relabelActiveTensor e x ⊗ₜ[K] relabelAlternating e l ((inducedOrientationIso K d l).hom.hom u) :=
  by rfl

/-- The active orientation tensor is the literal induced tensor space after relabelling the active
slots. This identifies the actual spaces and not just their dimensions. -/
def activeOrientationFixedEquiv {d l p : ℕ}
    (e : (Fin d ⊕ Fin l) ≃ Fin p) :
    ActualInducedTensorInvariants K A d l ≃ₗ[K] ActiveOrientationInvariants K A p l := by
  let φ := e.permCongrHom.toMonoidHom
  let g := invariantsCongr
    (V := (wordInducedCharacter K d l) ⊗[K] WordTensor K A d l)
    (W := ActiveOrientationCarrier K A p l) (activeOrientationRepresentationEquiv (A := A) e)
  exact g.trans (LinearEquiv.ofEq _ _ (invariants_pullback_eq
    (V := ActiveOrientationCarrier K A p l) (activeOrientationTensorRep K A p l) φ e.permCongr.surjective))

/-- Exterior degree larger than the active alphabet gives a zero orientation space. -/
theorem orientationSpace_subsingleton {p l : ℕ} (h : p < l) :
    Subsingleton (twistedWords (A := Fin p) (signCharacter K (Fin l))) := by
  have : IsEmpty (ExteriorIndex (Fin p) l) :=
    ⟨fun s => by
      have hs := Finset.card_le_univ s.val
      rw [Fintype.card_fin, s.property] at hs
      exact (Nat.not_le_of_lt h) hs⟩
  exact ⟨fun x y => (orientationBasis K (Fin p) l).equivFun.injective (Subsingleton.elim _ _)⟩

/-- The rank of the actual active tensor in every degree. -/
theorem activeOrientationFixed_finrank (K : Type) [Field K] [CharZero K] (m p l : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (ActiveOrientationInvariants K (Fin m) p l) =
      if l ≤ p then m.choose (p - l) * (m - 1 + l).choose (m - 1) else 0 := by
  by_cases hl : l ≤ p
  · let e : (Fin (p - l) ⊕ Fin l) ≃ Fin p :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hl))
    rw [ite_eq_left hl, ← (activeOrientationFixedEquiv (K := K) (A := Fin m) e).finrank_eq]
    exact actualInducedTensor_finrank m (p - l) l hm
  · let _ := orientationSpace_subsingleton (K := K) (p := p) (l := l) (by omega : p < l)
    rw [ite_eq_right hl]
    exact Module.finrank_zero_of_subsingleton

/-- The removed orientation has rank one exactly in an existing degree zero or one. -/
theorem removedOrientationFixed_finrank (K : Type) [Field K] [CharZero K] (r b : ℕ) :
    Module.finrank K (letterPermutation K (Fin r) b).invariants =
      if b ≤ r ∧ b ≤ 1 then 1 else 0 := by
  by_cases hbr : b ≤ r
  · by_cases hb : b ≤ 1
    · rw [ite_eq_left ⟨hbr, hb⟩]
      exact letterInvariant_finrank_small hb (Fin.castLE hbr)
    · rw [ite_eq_right (fun h => hb h.2)]
      exact letterInvariant_finrank_large b (by omega)
  · let _ := orientationSpace_subsingleton (K := K) (p := r) (l := b) (by omega : r < b)
    rw [ite_eq_right (fun h => hbr h.1)]
    exact Module.finrank_zero_of_subsingleton

/-- The actual rank of one fixed-space tensor factor. -/
theorem restrictedFixedFactor_finrank (K : Type) [Field K] [CharZero K] (m p r l b : ℕ)
    (hm : 1 ≤ m) :
    Module.finrank K (RestrictedFixedFactor K (Fin m) p r l b) =
      if l ≤ p ∧ b ≤ r ∧ b ≤ 1 then m.choose (p - l) * (m - 1 + l).choose (m - 1) else 0 := by
  by_cases hb : b ≤ r ∧ b ≤ 1
  · let T := ActiveOrientationInvariants K (Fin m) p l
    let e := (TensorProduct.congr (LinearEquiv.refl K T)
      (letterInvariantSmallEquiv (K := K) hb.2 (Fin.castLE hb.1))).trans (TensorProduct.rid K T)
    rw [e.finrank_eq, activeOrientationFixed_finrank K m p l hm]
    by_cases hl : l ≤ p <;> simp [hl, hb]
  · have hs : Subsingleton (letterPermutation K (Fin r) b).invariants := by
      by_cases hbr : b ≤ r
      · have hbot := letterInvariant_eq_bot (K := K) (A := Fin r) b (by omega)
        refine ⟨fun x y => Subtype.ext ?_⟩
        have hx : x.val ∈ (⊥ : Submodule K (twistedWords (A := Fin r) (signCharacter K (Fin b)))) :=
          hbot ▸ x.property
        have hy : y.val ∈ (⊥ : Submodule K (twistedWords (A := Fin r) (signCharacter K (Fin b)))) :=
          hbot ▸ y.property
        have hx' : x.val = 0 := by simpa using hx
        have hy' : y.val = 0 := by simpa using hy
        exact hx'.trans hy'.symm
      · let _ := orientationSpace_subsingleton (K := K) (p := r) (l := b) (by omega : r < b)
        infer_instance
    let _ := hs
    rw [ite_eq_right (fun h => hb h.2)]
    exact Module.finrank_zero_of_subsingleton

end Active

end
end OddTwin.Certs.SchurWeyl
