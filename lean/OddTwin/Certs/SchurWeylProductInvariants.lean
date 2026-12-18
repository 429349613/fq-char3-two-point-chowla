module

public import OddTwin.Certs.SchurWeylInvariants
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor and product operations on actual fixed vectors

For two independently acting finite groups, the tensor of their fixed spaces
is their actual product-group fixed space. The proof constructs inverse linear
maps using the averaging projectors, not an equality of dimensions.
-/

@[expose] public section

open Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section Independent

variable {K G H V W : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (ρ : Representation K G V) (σ : Representation K H W)

/-- Each group acts only on the tensor factor assigned to it. -/
def independentTensorRep : Representation K (G × H) (V ⊗[K] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

theorem independentTensorRep_apply (g : G × H) :
    independentTensorRep ρ σ g = TensorProduct.map (ρ g.1) (σ g.2) := rfl

/-- Tensoring the two inclusions lands in the actual group invariants. -/
def tensorFixedIncl : (ρ.invariants ⊗[K] σ.invariants) →ₗ[K] (independentTensorRep ρ σ).invariants :=
  (TensorProduct.map ρ.invariants.subtype σ.invariants.subtype).codRestrict _ fun v => by
    rw [mem_invariants]
    intro g
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [independentTensorRep_apply, TensorProduct.map_tmul, Submodule.subtype_apply]
      rw [(mem_invariants _ _).mp x.property g.1, (mem_invariants _ _).mp y.property g.2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem tensorFixedIncl_val (v : ρ.invariants ⊗[K] σ.invariants) :
    (tensorFixedIncl ρ σ v).val = TensorProduct.map ρ.invariants.subtype σ.invariants.subtype v :=
  rfl

variable [Fintype G] [Fintype H] [Invertible (Fintype.card G : K)] [Invertible (Fintype.card H : K)]

/-- The averaging projection, with codomain restricted to the fixed subspace. -/
def fixedProjection : V →ₗ[K] ρ.invariants :=
  ρ.averageMap.codRestrict _ ρ.averageMap_invariant

theorem fixedProjection_val (v : V) : (fixedProjection ρ v).val = ρ.averageMap v := rfl

theorem fixedProjection_fixed (v : ρ.invariants) :
    fixedProjection ρ v.val = v := Subtype.ext (ρ.averageMap_id _ v.property)

theorem averageMap_eq_sum : ρ.averageMap = ⅟(Fintype.card G : K) • ∑ g : G, ρ g := by
  rw [averageMap, GroupAlgebra.average, map_smul, map_sum]
  simp only [asAlgebraHom_of]

omit [Fintype H] [Invertible (Fintype.card H : K)] in
private theorem leftAverage_eq :
    TensorProduct.map (ρ.averageMap) (LinearMap.id (R := K) (M := W)) =
      ⅟(Fintype.card G : K) • ∑ g : G, independentTensorRep ρ σ (g, 1) := by
  let f : (V →ₗ[K] V) →ₗ[K] (V ⊗[K] W) →ₗ[K] V ⊗[K] W := LinearMap.rTensorHom W
  change f ρ.averageMap = _
  rw [averageMap_eq_sum, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [independentTensorRep_apply, map_one]
  rfl

omit [Fintype G] [Invertible (Fintype.card G : K)] in
private theorem rightAverage_eq :
    TensorProduct.map (LinearMap.id (R := K) (M := V)) σ.averageMap =
      ⅟(Fintype.card H : K) • ∑ h : H, independentTensorRep ρ σ (1, h) := by
  let f : (W →ₗ[K] W) →ₗ[K] (V ⊗[K] W) →ₗ[K] V ⊗[K] W := LinearMap.lTensorHom V
  change f σ.averageMap = _
  rw [averageMap_eq_sum, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [independentTensorRep_apply, map_one]
  rfl

/-- The tensor of the two averaging maps fixes every product-group invariant. -/
theorem tensorAverage_fixes (v : (independentTensorRep ρ σ).invariants) :
    TensorProduct.map ρ.averageMap σ.averageMap v.val = v.val := by
  have hl : TensorProduct.map ρ.averageMap (LinearMap.id (R := K) (M := W)) v.val = v.val := by
    rw [leftAverage_eq ρ σ, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [(mem_invariants _ _).mp v.property, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul K _ v.val, smul_smul, invOf_mul_self, one_smul]
  have hr : TensorProduct.map (LinearMap.id (R := K) (M := V)) σ.averageMap v.val = v.val := by
    rw [rightAverage_eq ρ σ, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [(mem_invariants _ _).mp v.property, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul K _ v.val, smul_smul, invOf_mul_self, one_smul]
  have hc :
      (TensorProduct.map ρ.averageMap (LinearMap.id (R := K) (M := W))).comp
        (TensorProduct.map (LinearMap.id (R := K) (M := V)) σ.averageMap) =
          TensorProduct.map ρ.averageMap σ.averageMap := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [← hc, LinearMap.comp_apply, hr, hl]

/-- The inverse to the tensor inclusion uses the two genuine Reynolds projections. -/
def tensorFixedProj : (independentTensorRep ρ σ).invariants →ₗ[K]
    (ρ.invariants ⊗[K] σ.invariants) :=
  (TensorProduct.map (fixedProjection ρ) (fixedProjection σ)).comp
    (independentTensorRep ρ σ).invariants.subtype

/-- Fixed vectors of independent groups are exactly tensors of their fixed subspaces. -/
def independentTensorFixedEquiv :
    (ρ.invariants ⊗[K] σ.invariants) ≃ₗ[K] (independentTensorRep ρ σ).invariants where
  __ := tensorFixedIncl ρ σ
  invFun := tensorFixedProj ρ σ
  left_inv v := by
    change tensorFixedProj ρ σ (tensorFixedIncl ρ σ v) = v
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map (fixedProjection ρ) (fixedProjection σ)
        (tensorFixedIncl ρ σ (x ⊗ₜ[K] y)).val = x ⊗ₜ[K] y
      rw [tensorFixedIncl_val, TensorProduct.map_tmul, TensorProduct.map_tmul,
        Submodule.subtype_apply, Submodule.subtype_apply, fixedProjection_fixed, fixedProjection_fixed]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv v := by
    apply Subtype.ext
    change (tensorFixedIncl ρ σ (tensorFixedProj ρ σ v)).val = v.val
    rw [tensorFixedIncl_val]
    change ((TensorProduct.map ρ.invariants.subtype σ.invariants.subtype).comp
      (TensorProduct.map (fixedProjection ρ) (fixedProjection σ))) v.val = v.val
    rw [← TensorProduct.map_comp]
    exact tensorAverage_fixes ρ σ v

end Independent

section Products

variable {K G J V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
  (ρ : Representation K G V) (σ : ∀ j, Representation K G (W j))

/-- The pointwise representation on a dependent product. -/
def pointwiseRep : Representation K G (∀ j, W j) where
  toFun g := LinearMap.pi fun j => (σ j g).comp (LinearMap.proj j)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext j
    change σ j 1 (v j) = v j
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext j
    change σ j (g * h) (v j) = σ j g (σ j h (v j))
    rw [map_mul]
    rfl

theorem pointwiseRep_apply (g : G) (v : ∀ j, W j) (j : J) :
    pointwiseRep σ g v j = σ j g (v j) := rfl

/-- Fixed vectors of a pointwise representation are the product of fixed vector spaces. -/
def pointwiseFixedEquiv : (pointwiseRep σ).invariants ≃ₗ[K] ∀ j, (σ j).invariants where
  toFun v j := ⟨v.val j, (mem_invariants _ _).mpr fun g =>
    congrFun ((mem_invariants _ _).mp v.property g) j⟩
  invFun v := ⟨fun j => (v j).val, (mem_invariants _ _).mpr fun g =>
    funext fun j => (mem_invariants _ _).mp (v j).property g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype J] [DecidableEq J]

/-- A constant tensor factor commutes equivariantly with a finite product of representations. -/
def tensorPointwiseEquiv : (ρ.tprod (pointwiseRep σ)).Equiv
    (pointwiseRep fun j => ρ.tprod (σ j)) :=
  .mk (TensorProduct.piRight K K V W) fun g => by
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    funext j
    rw [pointwiseRep_apply, pointwiseRep_apply, Representation.tprod_apply, TensorProduct.map_tmul]

end Products

end
end OddTwin.Certs.SchurWeyl
