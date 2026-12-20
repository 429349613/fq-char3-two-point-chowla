import ASGauss.SymDiagAux

/-!
# Symmetric Matrix Congruence Diagonalization (Author: nap)
Proves over any field `K` of characteristic `≠ 2` that every symmetric matrix
`A : Matrix (Fin n) (Fin n) K` is congruent to a diagonal matrix `Pᵀ * A * P = diagonal d`
with `IsUnit P.det`.
-/

open scoped BigOperators Classical Matrix
open Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

lemma exists_nonzero_diag_congr {p : ℕ} [CharP K p] (hp : p ≠ 2)
    {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hA : A.IsSymm) (hzero : A ≠ 0) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUnit Q.det ∧ (Qᵀ * A * Q) 0 0 ≠ 0 := by
  by_cases hdiag : ∃ i : Fin (n + 1), A i i ≠ 0
  · obtain ⟨i, hi⟩ := hdiag
    refine ⟨(1 : Matrix _ _ K).submatrix (Equiv.swap 0 i) id, isUnit_det_perm_swap 0 i, ?_⟩
    rw [mul_perm_swap_apply A 0 i 0 0, Equiv.swap_apply_left]; exact hi
  · push Not at hdiag
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin (n + 1), A i j ≠ 0 := by
      by_contra hh; push Not at hh; exact hzero (Matrix.ext hh)
    have hne : i ≠ j := fun h => hij (h ▸ hdiag i)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (1 : Matrix _ _ K).submatrix σ id
    let j' : Fin (n + 1) := σ j
    have hj'0 : j' ≠ 0 := fun h => hne (σ.injective (by simpa [j', σ] using h.symm))
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.transvection j' 0 1
    set B := Sᵀ * A * S
    refine ⟨S * E, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_transvection_of_ne j' 0 hj'0 1, mul_one]
      exact isUnit_det_perm_swap 0 i
    · have hS0j : B 0 j' = A i j := by
        show (Sᵀ * A * S) 0 j' = A i j
        rw [mul_perm_swap_apply A 0 i 0 j', Equiv.swap_apply_left]
        change A i (σ (σ j)) = A i j; rw [Equiv.swap_apply_self]
      have hS00 : B 0 0 = 0 := by
        rw [show B 0 0 = (Sᵀ * A * S) 0 0 from rfl, mul_perm_swap_apply]; exact hdiag _
      have hSjj : B j' j' = 0 := by
        rw [show B j' j' = (Sᵀ * A * S) j' j' from rfl, mul_perm_swap_apply]; exact hdiag _
      have hSsym : B j' 0 = B 0 j' := ((isSymm_congr hA S).apply j' 0).symm
      have hEcol : ∀ r : Fin (n + 1), E r 0 = if r = 0 ∨ r = j' then 1 else 0 := fun r => by
        simp only [E, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        by_cases h0 : r = 0
        · subst h0; simp [hj'0]
        · by_cases hj : r = j'
          · subst hj; simp [h0]
          · simp [h0, hj, Ne.symm hj]
      have hsum : ∀ f : Fin (n + 1) → K,
          ∑ c : Fin (n + 1), (if c = 0 ∨ c = j' then f c else 0) = f 0 + f j' := fun f => by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun c => c = 0 ∨ c = j') = {0, j'} by
          ext c; simp, Finset.sum_pair hj'0.symm]
      have hval : ((S * E)ᵀ * A * (S * E)) 0 0 = 2 * A i j := by
        rw [show (S * E)ᵀ * A * (S * E) = Eᵀ * B * E by
          simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hEcol]
        have h1 : ∀ r, ∑ c, (if c = 0 ∨ c = j' then (1 : K) else 0) * B c r = B 0 r + B j' r :=
          fun r => by simpa [ite_mul] using hsum (fun c => B c r)
        simp_rw [h1]
        calc ∑ r, (B 0 r + B j' r) * (if r = 0 ∨ r = j' then (1 : K) else 0)
            = ∑ r, if r = 0 ∨ r = j' then (B 0 r + B j' r) else 0 :=
                Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
          _ = (B 0 0 + B j' 0) + (B 0 j' + B j' j') := hsum _
          _ = 2 * A i j := by rw [hS00, hSjj, hSsym, hS0j]; ring
      rw [hval]; exact mul_ne_zero (two_ne_zero_of_odd hp) hij

/-- Every symmetric matrix over a field of char `≠ 2` is congruent to a diagonal matrix. -/
theorem exists_congruent_diagonal {p : ℕ} [CharP K p] (hp : p ≠ 2) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A.IsSymm →
      ∃ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        IsUnit P.det ∧ Pᵀ * A * P = Matrix.diagonal d
  | 0, _, _ => ⟨1, fun i => i.elim0, by simp, Matrix.ext fun i => i.elim0⟩
  | n + 1, A, hA => by
    by_cases hzero : A = 0
    · exact ⟨1, 0, by simp, by simp [hzero]⟩
    · obtain ⟨Q, hQ, h00⟩ := exists_nonzero_diag_congr hp hA hzero
      set B := Qᵀ * A * Q
      have hBsym : B.IsSymm := isSymm_congr hA Q
      set a := B 0 0; set b : Fin n → K := fun j => B 0 j.succ
      set C : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => B i.succ j.succ - b i * b j / a
      have hBblk : B = blkMat a b b (Matrix.of fun i j => B i.succ j.succ) := by
        ext r s; refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s <;>
          simp [blkMat, a, b, hBsym.apply _ 0]
      have hCsym : C.IsSymm := by
        ext i j; simp only [C, Matrix.transpose_apply, Matrix.of_apply, hBsym.apply i.succ j.succ]
        ring
      obtain ⟨R, d', hR, hRd⟩ := exists_congruent_diagonal hp n C hCsym
      set U := blkMat 1 (fun j => -b j / a) 0 (1 : Matrix (Fin n) (Fin n) K)
      set D := blkMat 1 0 0 R
      refine ⟨Q * U * D, Fin.cases a d', ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, blkMat_det_zero_col, blkMat_det_zero_col,
          Matrix.det_one, one_mul, one_mul, mul_one]; exact hQ.mul hR
      · have hU : Uᵀ * B * U = blkMat a 0 0 C := by
          rw [hBblk, blkMat_transpose, blkMat_mul, blkMat_mul]
          ext r s; refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
          · simp [blkMat]
          · simp [blkMat, Matrix.vecMul, dotProduct, Matrix.one_apply, mul_ite]; field_simp [h00]; ring
          · simp [blkMat, Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul]; field_simp [h00]; ring
          · simp [blkMat, Matrix.mulVec, dotProduct, C, Matrix.one_apply, ite_mul]; field_simp [h00]; ring
        rw [Matrix.transpose_mul, Matrix.transpose_mul,
          show Dᵀ * (Uᵀ * Qᵀ) * A * (Q * U * D) = Dᵀ * (Uᵀ * B * U) * D by
            simp [B, Matrix.mul_assoc], hU, blkMat_transpose, blkMat_mul, blkMat_mul]
        ext r s; refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
        · simp [blkMat]
        · simp [blkMat, (Fin.succ_ne_zero j).symm, Matrix.vecMul, dotProduct]
        · simp [blkMat, Fin.succ_ne_zero, Matrix.mulVec, dotProduct]
        · have hrc : (Rᵀ * C * R) i j = if i = j then d' i else 0 := by
            simpa [Matrix.diagonal_apply] using congrArg (fun M : Matrix _ _ K => M i j) hRd
          simp only [blkMat, Matrix.of_apply, Fin.cases_succ, Pi.zero_apply, zero_mul,
            mul_zero, zero_add, Matrix.diagonal_apply, Fin.succ_inj]
          have heq : (Matrix.of fun x y => (Rᵀ * C) x y) = Rᵀ * C := rfl
          rw [heq]; exact hrc

end

end ASGauss
