import ASGauss.Stickelberger

/-!
# `(F, F+1)` Schur-Complement Compression (Author: nap)
Proves `twin_schur_compression`: for monic squarefree `F, F+1` of degree `c ≥ 1`
and any congruent isotropic-block form with `det B ≠ 0`,
`μ(F) · μ(F+1) = χ₂((-1)^(c+w)) · χ₂(det Schur)`.
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

/-- `(F, F+1)` Schur-complement compression on `μ(F) · μ(F+1)` via Stickelberger. -/
theorem twin_schur_compression (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {c w r : ℕ} {F : K[X]} (hF : F.Monic) (hFc : F.natDegree = c) (hc : 1 ≤ c)
    (hsqfF : Squarefree F) (hsqfF1 : Squarefree (F + 1))
    (e : ((Fin w ⊕ Fin w) ⊕ Fin r) ≃ (Fin c ⊕ Fin c))
    (B D : Matrix (Fin w) (Fin w) K) (C : Matrix (Fin w ⊕ Fin w) (Fin r) K)
    (E : Matrix (Fin r) (Fin r) K) (hB : IsUnit B.det)
    (P : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) K) (hP : IsUnit P.det)
    (hcongr : Pᵀ * Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c) * P =
      (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D) C Cᵀ E).submatrix
        e.symm e.symm) :
    polyMu F * polyMu (F + 1) =
      quadChar ((-1 : K) ^ (c + w)) *
        quadChar (E - Cᵀ * (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D)⁻¹ * C).det := by
  have h1lt : (1 : K[X]).degree < F.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hF.ne_zero, hFc]
    exact_mod_cast (by omega : 0 < c)
  have hF1 : (F + 1).Monic := hF.add_of_left h1lt
  have hF1c : (F + 1).natDegree = c := by
    have := Polynomial.degree_add_eq_left_of_degree_lt h1lt
    rw [Polynomial.degree_eq_natDegree hF1.ne_zero, Polynomial.degree_eq_natDegree hF.ne_zero] at this
    exact_mod_cast (this.trans (congrArg Nat.cast hFc))
  have hs1 := stickelberger_hankel hp hψ hF hsqfF
  have hs2 := stickelberger_hankel hp hψ hF1 hsqfF1
  rw [hFc] at hs1; rw [hF1c] at hs2
  have hmu : polyMu F * polyMu (F + 1) =
      quadChar ((-1 : K) ^ c * (Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c)).det) := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Fintype.card_fin, quadChar_mul hp,
      quadChar_mul hp, quadChar_mul hp, quadChar_pow hp (-1) c, ← hs1, ← hs2]
    have hsq : quadChar (-1 : K) ^ c * quadChar (-1 : K) ^ c = 1 := by
      rw [← mul_pow, quadChar_sq (neg_ne_zero.mpr one_ne_zero), one_pow]
    have h1sq : (-1 : ℂ) ^ c * (-1 : ℂ) ^ c = 1 := by rw [← mul_pow]; norm_num
    calc polyMu F * polyMu (F + 1)
        = ((-1 : ℂ) ^ c * (-1 : ℂ) ^ c) * (polyMu F * polyMu (F + 1)) := by rw [h1sq, one_mul]
      _ = ((-1 : ℂ) ^ c * polyMu F) * ((-1 : ℂ) ^ c * polyMu (F + 1)) := by ring
      _ = 1 * (((-1 : ℂ) ^ c * polyMu F) * ((-1 : ℂ) ^ c * polyMu (F + 1))) := (one_mul _).symm
      _ = (quadChar (-1 : K) ^ c * quadChar (-1 : K) ^ c) *
            (((-1 : ℂ) ^ c * polyMu F) * ((-1 : ℂ) ^ c * polyMu (F + 1))) := by rw [hsq]
      _ = quadChar (-1 : K) ^ c * (((-1 : ℂ) ^ c * polyMu (F + 1)) *
            (quadChar (-1 : K) ^ c * ((-1 : ℂ) ^ c * polyMu F))) := by ring
  rw [hmu, quadChar_mul hp]
  have hdet_eq : (Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c)).det * P.det ^ 2 =
      (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D) C Cᵀ E).det := by
    have hd := congrArg Matrix.det hcongr
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    rw [show (Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c)).det * P.det ^ 2 =
        P.det * (Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c)).det * P.det by ring, hd]
    exact Matrix.det_reindex_self e _
  have hqc : quadChar (Matrix.fromBlocks (hankelMat (F + 1) c) 0 0 (-hankelMat F c)).det =
      quadChar (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin w) (Fin w) K) B Bᵀ D) C Cᵀ E).det := by
    rw [← hdet_eq, quadChar_mul hp, quadChar_sq_eq_one hp hP.ne_zero, mul_one]
  rw [hqc, schur_char_isotropic hp B D C E hB, ← mul_assoc, ← quadChar_mul hp, ← pow_add]

end

end ASGauss
