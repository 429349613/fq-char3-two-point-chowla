import ASGauss.QuadChar
import ASGauss.ResInf
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur-Complement Compression Identities (Author: nap)
Proves:
- `schur_char_invertible`: `χ₂(det [H, B; Bᵀ, D]) = χ₂(det H) · χ₂(det(D - Bᵀ H⁻¹ B))`
- `det_fromBlocks_zero_left`: `det [0, B; Bᵀ, D] = (-1)^w · (det B)²`
- `schur_char_isotropic`: `χ₂(det [[0, B; Bᵀ, D], C; Cᵀ, F]) = χ₂((-1)^w) · χ₂(det Schur)`
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

/-- Schur-complement sign identity for an invertible upper-left block `H_w`. -/
theorem schur_char_invertible [Fintype K] {p : ℕ} [CharP K p] (hp : p ≠ 2) {w r : ℕ}
    (H : Matrix (Fin w) (Fin w) K) (B : Matrix (Fin w) (Fin r) K)
    (D : Matrix (Fin r) (Fin r) K) (hH : IsUnit H.det) :
    quadChar (Matrix.fromBlocks H B Bᵀ D).det =
      quadChar H.det * quadChar (D - Bᵀ * H⁻¹ * B).det := by
  let _ : Invertible H := Matrix.invertibleOfIsUnitDet H hH
  rw [Matrix.det_fromBlocks₁₁ H B Bᵀ D, quadChar_mul hp]
  simp [Matrix.invOf_eq_nonsing_inv]

lemma sign_sumComm_fin (w : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin w) (Fin w)) = (-1 : ℤˣ) ^ w := by
  induction w with
  | zero =>
    have h1 : Equiv.sumComm (Fin 0) (Fin 0) = 1 :=
      Equiv.ext fun x => x.elim (fun i => i.elim0) (fun i => i.elim0)
    simp [h1]
  | succ m ih =>
    let liftPerm : Equiv.Perm (Fin m ⊕ Fin m) →* Equiv.Perm (Fin (m + 1) ⊕ Fin (m + 1)) :=
      { toFun := fun g =>
          { toFun := fun x => match x with
              | Sum.inl i => Fin.cases (Sum.inl 0) (fun k => Sum.map Fin.succ Fin.succ (g (Sum.inl k))) i
              | Sum.inr j => Fin.cases (Sum.inr 0) (fun k => Sum.map Fin.succ Fin.succ (g (Sum.inr k))) j
            invFun := fun x => match x with
              | Sum.inl i => Fin.cases (Sum.inl 0) (fun k => Sum.map Fin.succ Fin.succ (g.symm (Sum.inl k))) i
              | Sum.inr j => Fin.cases (Sum.inr 0) (fun k => Sum.map Fin.succ Fin.succ (g.symm (Sum.inr k))) j
            left_inv := fun x => by
              cases x with
              | inl i => exact Fin.cases rfl (fun k => by
                  dsimp only [Fin.cases_succ]
                  have h := g.symm_apply_apply (Sum.inl k)
                  cases hy : g (Sum.inl k) <;> (rw [hy] at h; exact congrArg (Sum.map Fin.succ Fin.succ) h)) i
              | inr j => exact Fin.cases rfl (fun k => by
                  dsimp only [Fin.cases_succ]
                  have h := g.symm_apply_apply (Sum.inr k)
                  cases hy : g (Sum.inr k) <;> (rw [hy] at h; exact congrArg (Sum.map Fin.succ Fin.succ) h)) j
            right_inv := fun x => by
              cases x with
              | inl i => exact Fin.cases rfl (fun k => by
                  dsimp only [Fin.cases_succ]
                  have h := g.apply_symm_apply (Sum.inl k)
                  cases hy : g.symm (Sum.inl k) <;> (rw [hy] at h; exact congrArg (Sum.map Fin.succ Fin.succ) h)) i
              | inr j => exact Fin.cases rfl (fun k => by
                  dsimp only [Fin.cases_succ]
                  have h := g.apply_symm_apply (Sum.inr k)
                  cases hy : g.symm (Sum.inr k) <;> (rw [hy] at h; exact congrArg (Sum.map Fin.succ Fin.succ) h)) j }
        map_one' := by
          ext x; cases x with
          | inl i => exact Fin.cases rfl (fun _ => rfl) i
          | inr j => exact Fin.cases rfl (fun _ => rfl) j
        map_mul' := fun g₁ g₂ => by
          ext x; cases x with
          | inl i => refine Fin.cases rfl (fun k => ?_) i
                     change Sum.map Fin.succ Fin.succ (g₁ (g₂ (Sum.inl k))) = _
                     cases hy : g₂ (Sum.inl k) <;> simp [Equiv.Perm.mul_apply, hy]
          | inr j => refine Fin.cases rfl (fun k => ?_) j
                     change Sum.map Fin.succ Fin.succ (g₁ (g₂ (Sum.inr k))) = _
                     cases hy : g₂ (Sum.inr k) <;> simp [Equiv.Perm.mul_apply, hy] }
    have hlift_swap : ∀ a b : Fin m ⊕ Fin m,
        liftPerm (Equiv.swap a b) = Equiv.swap (Sum.map Fin.succ Fin.succ a) (Sum.map Fin.succ Fin.succ b) := by
      intro a b; ext x
      cases x with
      | inl i => refine Fin.cases ?_ (fun k => ?_) i
                 · cases a <;> cases b <;> simp [liftPerm, Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
                 · cases a <;> cases b <;> simp only [liftPerm, MonoidHom.coe_mk, OneHom.coe_mk,
                     Equiv.coe_fn_mk, Fin.cases_succ, Sum.map_inl, Sum.map_inr, Equiv.swap_apply_def,
                     Sum.inl.injEq, Sum.inr.injEq, Fin.succ_inj, reduceCtorEq, ↓reduceIte] <;>
                     (split_ifs <;> rfl)
      | inr j => refine Fin.cases ?_ (fun k => ?_) j
                 · cases a <;> cases b <;> simp [liftPerm, Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
                 · cases a <;> cases b <;> simp only [liftPerm, MonoidHom.coe_mk, OneHom.coe_mk,
                     Equiv.coe_fn_mk, Fin.cases_succ, Sum.map_inl, Sum.map_inr, Equiv.swap_apply_def,
                     Sum.inl.injEq, Sum.inr.injEq, Fin.succ_inj, reduceCtorEq, ↓reduceIte] <;>
                     (split_ifs <;> rfl)
    have hlift_sign : ∀ g : Equiv.Perm (Fin m ⊕ Fin m),
        Equiv.Perm.sign (liftPerm g) = Equiv.Perm.sign g := fun g =>
      Equiv.Perm.swap_induction_on g (by simp) fun f x y hxy ihf => by
        rw [map_mul, map_mul, map_mul, ihf, hlift_swap,
          Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap fun h => hxy
            ((Sum.map_injective.mpr ⟨Fin.succ_injective _, Fin.succ_injective _⟩) h)]
    have hfac : Equiv.sumComm (Fin (m + 1)) (Fin (m + 1)) =
        Equiv.swap (Sum.inl 0) (Sum.inr 0) * liftPerm (Equiv.sumComm (Fin m) (Fin m)) := by
      ext x; cases x with
      | inl i => refine Fin.cases (by simp [liftPerm]) (fun k => ?_) i
                 simp [liftPerm, Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero]
      | inr j => refine Fin.cases (by simp [liftPerm]) (fun k => ?_) j
                 simp [liftPerm, Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero]
    rw [hfac, map_mul, Equiv.Perm.sign_swap (by simp), hlift_sign, ih, pow_succ']

lemma det_fromBlocks_zero_left {w : ℕ} (B D : Matrix (Fin w) (Fin w) K) :
    (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D).det =
      (-1 : K) ^ w * B.det ^ 2 := by
  let σ : Equiv.Perm (Fin w ⊕ Fin w) := Equiv.sumComm (Fin w) (Fin w)
  have hperm : (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D).submatrix σ id =
      Matrix.fromBlocks Bᵀ D 0 B := by ext (i | i) (j | j) <;> simp [σ]
  have hdetp := Matrix.det_permute σ (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D)
  rw [hperm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, ← sq] at hdetp
  have hsK : ((Equiv.Perm.sign σ : ℤ) : K) = (-1 : K) ^ w := by
    change (((Equiv.Perm.sign (Equiv.sumComm (Fin w) (Fin w)) : ℤˣ) : ℤ) : K) = (-1 : K) ^ w
    rw [sign_sumComm_fin]; simp
  have hpm : (-1 : K) ^ w * (-1 : K) ^ w = 1 := by
    rw [← pow_add, show w + w = 2 * w by ring, pow_mul]; norm_num
  have hdetK : B.det ^ 2 =
      (-1 : K) ^ w * (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D).det := by
    rw [← hsK]; exact hdetp
  calc (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D).det
      = ((-1 : K) ^ w * (-1 : K) ^ w) * _ := by rw [hpm, one_mul]
    _ = (-1 : K) ^ w * B.det ^ 2 := by rw [mul_assoc, ← hdetK]

/-- Schur-complement sign identity for a `w`-dim totally isotropic block (`det B ≠ 0`). -/
theorem schur_char_isotropic [Fintype K] {p : ℕ} [CharP K p] (hp : p ≠ 2) {w r : ℕ}
    (B : Matrix (Fin w) (Fin w) K) (D : Matrix (Fin w) (Fin w) K)
    (C : Matrix (Fin w ⊕ Fin w) (Fin r) K) (F : Matrix (Fin r) (Fin r) K) (hB : IsUnit B.det) :
    let S : Matrix (Fin w ⊕ Fin w) (Fin w ⊕ Fin w) K := Matrix.fromBlocks 0 B Bᵀ D
    quadChar (Matrix.fromBlocks S C Cᵀ F).det =
      quadChar ((-1 : K) ^ w) * quadChar (F - Cᵀ * S⁻¹ * C).det := by
  intro S
  have hSdet : S.det = (-1 : K) ^ w * B.det ^ 2 := det_fromBlocks_zero_left B D
  have hS : IsUnit S.det := by
    rw [hSdet]
    exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)).pow w).mul (hB.pow 2)
  let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hS
  rw [Matrix.det_fromBlocks₁₁, quadChar_mul hp, hSdet, quadChar_mul hp,
    quadChar_sq_eq_one hp hB.ne_zero, mul_one]
  simp [Matrix.invOf_eq_nonsing_inv]

end

end ASGauss
