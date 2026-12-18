module

public import OddTwin.Certs.SchurWeylProductInvariants
public import Mathlib.LinearAlgebra.Trace

/-! # Diagonal naturality and traces under fixed-space factorization -/

@[expose] public section

open Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Independent

variable {K G H V W : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  {ρ : Representation K G V} {σ : Representation K H W}

/-- The product-group tensor endomorphism that acts on the first factor only. -/
def independentTensorEndLeft (f : ρ.IntertwiningMap ρ) :
    (independentTensorRep ρ σ).IntertwiningMap (independentTensorRep ρ σ) :=
  let F : Representation.IntertwiningMap (ρ.comp (MonoidHom.fst G H)) (ρ.comp (MonoidHom.fst G H)) :=
    ⟨f.toLinearMap, fun g => f.isIntertwining' g.1⟩
  F.rTensor (σ.comp (MonoidHom.snd G H))

theorem independentTensorEndLeft_tmul (f : ρ.IntertwiningMap ρ) (v : V) (w : W) :
    independentTensorEndLeft (σ := σ) f (v ⊗ₜ[K] w) = f v ⊗ₜ[K] w :=
  rfl

variable [Fintype G] [Fintype H] [Invertible (Fintype.card G : K)] [Invertible (Fintype.card H : K)]

/-- The fixed-space tensor equivalence is natural for an endomorphism of its first representation. -/
theorem independentTensorFixed_natural (f : ρ.IntertwiningMap ρ) :
    ((independentTensorFixedEquiv ρ σ).toLinearMap).comp
      (TensorProduct.map (invariantLinearMap f) (LinearMap.id (R := K) (M := σ.invariants))) =
    (invariantLinearMap (independentTensorEndLeft (σ := σ) f)).comp
      (independentTensorFixedEquiv ρ σ).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  change (tensorFixedIncl ρ σ
    (TensorProduct.map (invariantLinearMap f) LinearMap.id (x ⊗ₜ[K] y))).val =
    (invariantLinearMap (independentTensorEndLeft (σ := σ) f) (tensorFixedIncl ρ σ (x ⊗ₜ[K] y))).val
  simp only [tensorFixedIncl_val, TensorProduct.map_tmul, LinearMap.id_apply,
    Submodule.subtype_apply, invariantLinearMap_val, independentTensorEndLeft_tmul]

/-- A left-active diagonal contributes its trace times the fixed dimension of the removed factor. -/
theorem independentTensorFixed_trace [Module.Finite K ρ.invariants] [Module.Finite K σ.invariants]
    (f : ρ.IntertwiningMap ρ) :
    LinearMap.trace K _ (invariantLinearMap (independentTensorEndLeft (σ := σ) f)) =
      LinearMap.trace K _ (invariantLinearMap f) * (Module.finrank K σ.invariants : K) := by
  let e := independentTensorFixedEquiv ρ σ
  let F := TensorProduct.map (invariantLinearMap f) (LinearMap.id (R := K) (M := σ.invariants))
  let H := invariantLinearMap (independentTensorEndLeft (σ := σ) f)
  have h : e.conj F = H := by
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    change e (F (e.symm (e u))) = H (e u)
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (independentTensorFixed_natural (σ := σ) f) u
  rw [← show e.conj F = invariantLinearMap (independentTensorEndLeft (σ := σ) f) from h,
    LinearMap.trace_conj', LinearMap.trace_tensorProduct', LinearMap.trace_id]

end Independent

section Products

variable {K J : Type*} [Field K] [Fintype J]
  {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
  [∀ j, Module.Finite K (W j)]

/-- The trace of a pointwise endomorphism on a finite product is the sum of its component traces. -/
theorem trace_pointwise (f : ∀ j, Module.End K (W j)) :
    LinearMap.trace K (∀ j, W j) (LinearMap.pi (fun j => (f j).comp (LinearMap.proj j))) =
      ∑ j, LinearMap.trace K (W j) (f j) := by
  classical
  let β := fun j => Module.Free.chooseBasis K (W j)
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basis β), Matrix.trace, Fintype.sum_sigma]
  simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Pi.basis_apply, Pi.single_eq_same]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.trace_eq_matrix_trace K (β j), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]

end Products

end
end OddTwin.Certs.SchurWeyl
