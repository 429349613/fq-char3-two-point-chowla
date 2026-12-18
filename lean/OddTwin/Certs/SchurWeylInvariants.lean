module

public import OddTwin.Certs.SchurWeylInduced
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Tensor invariants of the two-block induced character

Averaging in characteristic zero identifies invariants with coinvariants.
The tensor induction isomorphism on coinvariants then gives the literal
tensor-invariant interpretation without a self-duality assumption.
-/

public section

open CategoryTheory Equiv Representation
open scoped TensorProduct MonoidAlgebra

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section InvariantMaps

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Restrict an equivariant map to the fixed subspaces. -/
def invariantLinearMap {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.IntertwiningMap σ) : ρ.invariants →ₗ[K] σ.invariants :=
  (f.toLinearMap.comp ρ.invariants.subtype).codRestrict _ fun v => by
    rw [mem_invariants]
    intro g
    change σ g (f v.val) = f v.val
    calc
      σ g (f v.val) = f (ρ g v.val) := (IntertwiningMap.isIntertwining ρ σ f g v.val).symm
      _ = f v.val := congrArg f ((mem_invariants _ _).mp v.property g)

theorem invariantLinearMap_val {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.IntertwiningMap σ) (v : ρ.invariants) :
    (invariantLinearMap f v).val = f v.val := by rfl

/-- An equivariant linear equivalence restricts to the fixed subspaces. -/
def invariantsCongr {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.Equiv σ) : ρ.invariants ≃ₗ[K] σ.invariants where
  toFun := invariantLinearMap e.toIntertwiningMap
  invFun := invariantLinearMap e.symm.toIntertwiningMap
  left_inv v := Subtype.ext (e.toLinearEquiv.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.toLinearEquiv.apply_symm_apply v.val)
  map_add' u v := map_add (invariantLinearMap e.toIntertwiningMap) u v
  map_smul' c v := map_smul (invariantLinearMap e.toIntertwiningMap) c v

theorem invariantsCongr_val {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.Equiv σ) (v : ρ.invariants) :
    (invariantsCongr e v).val = e v.val := by rfl

end InvariantMaps

section Averaging

variable {K G V W : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [CharZero K] in
private theorem averageMap_comp (ρ : Representation K G V)
    [Invertible (Fintype.card G : K)] (g : G) :
    ρ.averageMap ∘ₗ ρ g = ρ.averageMap := by
  rw [Representation.averageMap, ← Representation.asAlgebraHom_single_one]
  change ρ.asAlgebraHom (GroupAlgebra.average K G) *
    ρ.asAlgebraHom (MonoidAlgebra.single g 1) = ρ.asAlgebraHom (GroupAlgebra.average K G)
  rw [← map_mul, GroupAlgebra.mul_average_right]

omit [CharZero K] in
private theorem mk_averageMap (ρ : Representation K G V)
    [Invertible (Fintype.card G : K)] (v : V) :
    Coinvariants.mk ρ (ρ.averageMap v) = Coinvariants.mk ρ v := by
  simp [GroupAlgebra.average, map_sum, LinearMap.sum_apply,
    ← Nat.cast_smul_eq_nsmul K _ (Coinvariants.mk ρ v), smul_smul]

/-- Over a characteristic-zero field, quotienting an invariant vector
gives a linear equivalence from invariants to coinvariants. The inverse
sends any quotient representative to its Reynolds average. -/
def invariantsCoinvariantsEquiv (ρ : Representation K G V) :
    ρ.invariants ≃ₗ[K] ρ.Coinvariants := by
  letI : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let a : V →ₗ[K] ρ.invariants :=
    ρ.averageMap.codRestrict _ ρ.averageMap_invariant
  have ha (g : G) : a ∘ₗ ρ g = a := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact DFunLike.congr_fun (averageMap_comp ρ g) v
  refine {
    toFun := fun v => Coinvariants.mk ρ v.val
    invFun := Coinvariants.lift ρ a ha
    left_inv := ?_
    right_inv := ?_
    map_add' := fun u v => map_add (Coinvariants.mk ρ) u.val v.val
    map_smul' := fun c v => map_smul (Coinvariants.mk ρ) c v.val }
  · intro v
    apply Subtype.ext
    exact ρ.averageMap_id v.val v.property
  · intro z
    induction z using Coinvariants.induction_on with
    | _ v =>
        change Coinvariants.mk ρ (ρ.averageMap v) = Coinvariants.mk ρ v
        exact mk_averageMap ρ v

/-- On an invariant vector, the equivalence is just the quotient map. -/
theorem invariantsCoinvariantsEquiv_apply (ρ : Representation K G V) (v : ρ.invariants) :
    invariantsCoinvariantsEquiv ρ v = Coinvariants.mk ρ v.val := by rfl

/-- Passing from fixed vectors to coinvariants is natural in equivariant maps. -/
theorem invariantsCoinvariantsEquiv_natural {ρ : Representation K G V}
    {σ : Representation K G W} (f : ρ.IntertwiningMap σ) (v : ρ.invariants) :
    invariantsCoinvariantsEquiv σ (invariantLinearMap f v) =
      Coinvariants.map ρ σ f (invariantsCoinvariantsEquiv ρ v) := by
  rw [invariantsCoinvariantsEquiv_apply, invariantsCoinvariantsEquiv_apply,
    Coinvariants.map_mk, invariantLinearMap_val]

end Averaging

section TensorCharacter

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Tensoring with a one-dimensional representation implements the
scalar character twist. -/
def characterTensorEquiv (ρ : Representation K G V) (χ : G →* Kˣ) :
    ((characterLine χ).tprod ρ).Equiv (twistRepresentation ρ χ) :=
  .mk (TensorProduct.lid K V) fun g => by
    apply TensorProduct.ext'
    intro x v
    change TensorProduct.lid K V (((characterLine χ) g x) ⊗ₜ[K] (ρ g v)) =
      twistRepresentation ρ χ g (TensorProduct.lid K V (x ⊗ₜ[K] v))
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul]
    rw [characterLine_apply, twistRepresentation_apply, map_smul, mul_smul]

theorem characterTensorEquiv_apply (ρ : Representation K G V) (χ : G →* Kˣ)
    (u : K ⊗[K] V) :
    characterTensorEquiv ρ χ u = TensorProduct.lid K V u := by rfl

theorem characterTensorEquiv_natural_apply {W : Type} [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W} (f : ρ.IntertwiningMap σ)
    (χ : G →* Kˣ) (u : K ⊗[K] V) :
    characterTensorEquiv σ χ (f.lTensor (characterLine χ) u) =
      f (characterTensorEquiv ρ χ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x v => simp [characterTensorEquiv_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- For a self-inverse character, invariants of its twist are the
corresponding character eigenspace in the original representation. -/
def twistInvariantsEquiv (ρ : Representation K G V) (χ : G →* Kˣ)
    (hχ : ∀ g, (χ g : K) * (χ g : K) = 1) :
    (twistRepresentation ρ χ).invariants ≃ₗ[K] characterEigenspace ρ χ :=
  LinearEquiv.ofEq _ _ <| Submodule.ext fun v => by
    rw [mem_invariants, mem_characterEigenspace]
    constructor
    · intro h g
      have hg := h g
      rw [twistRepresentation_apply] at hg
      calc
        ρ g v = ((χ g : K) * (χ g : K)) • ρ g v := by rw [hχ, one_smul]
        _ = (χ g : K) • v := by rw [mul_smul, hg]
    · intro h g
      rw [twistRepresentation_apply, h g, smul_smul, hχ, one_smul]

theorem twistInvariantsEquiv_val (ρ : Representation K G V) (χ : G →* Kˣ)
    (hχ : ∀ g, (χ g : K) * (χ g : K) = 1) (v : (twistRepresentation ρ χ).invariants) :
    (twistInvariantsEquiv ρ χ hχ v).val = v.val := by
  apply LinearEquiv.coe_ofEq_apply

end TensorCharacter

section TensorInduction

variable {K G H : Type} [Field K] [CharZero K] [Group G] [Group H] [Fintype G] [Fintype H]

/-- Frobenius reciprocity for fixed vectors in a tensor with an induced
representation. The map uses the tensor induction equivalence of
coinvariants and the Reynolds identifications on both sides. -/
def restrictIndTensorInvariantEquiv (φ : G →* H) (L : Rep K G) (B : Rep K H) :
    ((Rep.ind φ L).ρ.tprod B.ρ).invariants ≃ₗ[K]
      (L.ρ.tprod (Rep.res φ B).ρ).invariants :=
  (invariantsCoinvariantsEquiv ((Rep.ind φ L).ρ.tprod B.ρ)).trans
    ((Rep.coinvariantsTensorIndIso φ L B).toLinearEquiv.trans
      (invariantsCoinvariantsEquiv (L.ρ.tprod (Rep.res φ B).ρ)).symm)

theorem restrictIndTensorInvariantEquiv_apply_coinvariants (φ : G →* H)
    (L : Rep K G) (B : Rep K H) (v : ((Rep.ind φ L).ρ.tprod B.ρ).invariants) :
    invariantsCoinvariantsEquiv _ (restrictIndTensorInvariantEquiv φ L B v) =
      (Rep.coinvariantsTensorIndIso φ L B).hom
        (invariantsCoinvariantsEquiv ((Rep.ind φ L).ρ.tprod B.ρ) v) := by
  simp only [restrictIndTensorInvariantEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact CategoryTheory.Iso.toLinearEquiv_apply _ _

/-- The tensor-invariant reciprocity equivalence commutes with any
equivariant morphism of the ambient factor. -/
theorem restrictIndTensorInvariantEquiv_natural (φ : G →* H) (L : Rep K G)
    {B C : Rep K H} (f : B ⟶ C) (v : ((Rep.ind φ L).ρ.tprod B.ρ).invariants) :
    restrictIndTensorInvariantEquiv φ L C
        (invariantLinearMap (f.hom.lTensor (Rep.ind φ L).ρ) v) =
      invariantLinearMap (((Rep.resFunctor φ).map f).hom.lTensor L.ρ)
        (restrictIndTensorInvariantEquiv φ L B v) := by
  apply (invariantsCoinvariantsEquiv (L.ρ.tprod (Rep.res φ C).ρ)).injective
  rw [restrictIndTensorInvariantEquiv_apply_coinvariants,
    invariantsCoinvariantsEquiv_natural, invariantsCoinvariantsEquiv_natural,
    restrictIndTensorInvariantEquiv_apply_coinvariants]
  exact ConcreteCategory.congr_hom ((Rep.coinvariantsTensorIndNatIso φ L).hom.naturality f)
    (invariantsCoinvariantsEquiv ((Rep.ind φ L).ρ.tprod B.ρ) v)

end TensorInduction

section TwoBlockInduction

variable {K A : Type} [Field K] [CharZero K]

/-- The induced representation in the two-block permutation group, with
the unsigned first factor and the signed second factor. -/
abbrev wordInducedCharacter (K : Type) [Field K] (d k : ℕ) :
    Rep K (Perm (Fin d ⊕ Fin k)) :=
  Rep.ind (twoBlockHom (Fin d) (Fin k)) (Rep.of (characterLine (inducingCharacter K d k)))

/-- The sign-twisted tensor-word representation as an object of Rep. -/
abbrev signedWordObject (K A : Type) [Field K] (d k : ℕ) :
    Rep K (Perm (Fin d ⊕ Fin k)) :=
  Rep.of (ambientSignedRepresentation K A d k)

/-- The literal invariant subspace of the tensor of the induced
two-block character and the sign-twisted tensor-word representation. -/
abbrev InducedTensorInvariants (K A : Type) [Field K] (d k : ℕ) :=
  ((wordInducedCharacter K d k).ρ.tprod (signedWordObject K A d k).ρ).invariants

/-- The tensor invariants of the induced character restrict to the same
two-block fixed space without invoking self-duality. -/
def inducedTensorInvariantsBlocks (d k : ℕ) :
    InducedTensorInvariants K A d k ≃ₗ[K] mixedBlocks K A d k := by
  classical
  let φ := twoBlockHom (Fin d) (Fin k)
  let χ := inducingCharacter K d k
  let L := Rep.of (characterLine χ)
  let B := signedWordObject K A d k
  let ρ := (Rep.res φ B).ρ
  have hχ (g : Perm (Fin d) × Perm (Fin k)) : (χ g : K) * (χ g : K) = 1 := by
    simpa only [χ, inducingCharacter_apply] using (signCharacter_mul_self (K := K) g.2)
  exact (restrictIndTensorInvariantEquiv φ L B).trans
    ((invariantsCongr (characterTensorEquiv ρ χ)).trans
      ((twistInvariantsEquiv ρ χ hχ).trans (restrictedEigenEquiv d k)))

theorem inducedTensorInvariantsBlocks_apply (d k : ℕ)
    (v : InducedTensorInvariants K A d k) (p : (Fin d → A) × (Fin k → A)) :
    (inducedTensorInvariantsBlocks d k v).val p =
      TensorProduct.lid K (((Fin d ⊕ Fin k) → A) → K)
        (restrictIndTensorInvariantEquiv (twoBlockHom (Fin d) (Fin k))
          (Rep.of (characterLine (inducingCharacter K d k))) (signedWordObject K A d k) v).val
        (Sum.elim p.1 p.2) := by
  simp only [inducedTensorInvariantsBlocks, LinearEquiv.trans_apply, restrictedEigenEquiv_val,
    twistInvariantsEquiv_val, invariantsCongr_val, characterTensorEquiv_apply]

variable [Fintype A] [LinearOrder A]

/-- The literal tensor invariants are the product of the exterior and
symmetric permutation-tensor factors. -/
def inducedTensorInvariantsEquiv (d k : ℕ) :
    InducedTensorInvariants K A d k ≃ₗ[K]
      (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
        twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ)) :=
  (inducedTensorInvariantsBlocks d k).trans (mixedTensorEquiv d k)

end TwoBlockInduction

end
end OddTwin.Certs.SchurWeyl
