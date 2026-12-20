import ASGauss.QuadChar
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Symmetric Matrix Block & Permutation Helpers (Author: nap)
Elementary congruence helpers (`isSymm_congr`, swap congruence, `blkMat`) for `SymDiag`.
-/

open scoped BigOperators Classical Matrix
open Matrix

namespace ASGauss

noncomputable section

def blkMat {K : Type*} [Field K] {n : ℕ} (α : K) (u w : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun r s => Fin.cases (Fin.cases α u s) (fun i => Fin.cases (w i) (M i) s) r

lemma blkMat_mul {K : Type*} [Field K] {n : ℕ} (α₁ α₂ : K) (u₁ u₂ w₁ w₂ : Fin n → K)
    (M₁ M₂ : Matrix (Fin n) (Fin n) K) :
    blkMat α₁ u₁ w₁ M₁ * blkMat α₂ u₂ w₂ M₂ =
      blkMat (α₁ * α₂ + u₁ ⬝ᵥ w₂) (fun j => α₁ * u₂ j + (u₁ ᵥ* M₂) j)
        (fun i => w₁ i * α₂ + (M₁.mulVec w₂) i)
        (Matrix.of fun i j => w₁ i * u₂ j + (M₁ * M₂) i j) := by
  ext r s
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s <;>
    simp [blkMat, Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, Matrix.vecMul, Matrix.mulVec]

lemma blkMat_transpose {K : Type*} [Field K] {n : ℕ} (α : K) (u w : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) : (blkMat α u w M)ᵀ = blkMat α w u Mᵀ := by
  ext r s; refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s <;>
    simp [blkMat]

lemma blkMat_det_zero_col {K : Type*} [Field K] {n : ℕ} (α : K) (u : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) : (blkMat α u 0 M).det = α * M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, blkMat, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  refine congrArg (α * ·) (congrArg Matrix.det ?_)
  ext i j; simp

variable {K : Type*} [Field K]

lemma isSymm_congr {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m K} (hA : A.IsSymm) (P : Matrix m n K) : (Pᵀ * A * P).IsSymm := by
  change (Pᵀ * A * P)ᵀ = Pᵀ * A * P
  simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]

lemma isUnit_det_perm_swap {n : ℕ} (i j : Fin n) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) K).submatrix (Equiv.swap i j) id).det := by
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with h | h <;> simp [h])

lemma mul_perm_swap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j r s : Fin n) :
    let S : Matrix (Fin n) (Fin n) K := (1 : Matrix _ _ K).submatrix (Equiv.swap i j) id
    (Sᵀ * A * S) r s = A (Equiv.swap i j r) (Equiv.swap i j s) := by
  intro S
  have hL : ∀ a b : Fin n, (Sᵀ * A) a b = A (Equiv.swap i j a) b := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.submatrix_apply, id,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · simp
    · intro k _ hk; have : Equiv.swap i j k ≠ a := fun h => hk (by rw [← h, Equiv.swap_apply_self])
      simp [this]
    · simp
  simp only [Matrix.mul_apply, hL, S, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j s)]
  · simp
  · intro k _ hk; have : Equiv.swap i j k ≠ s := fun h => hk (by rw [← h, Equiv.swap_apply_self])
    simp [this]
  · simp

end

end ASGauss
