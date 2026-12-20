import ASGauss.MobiusRep

/-!
# Stickelberger Hankel Sign Law & Fourier–Hankel Inverse (Author: nap)
Proves for every squarefree monic polynomial `C` of degree `c` over odd finite field `K`:
- `isUnit_det_hankelMat_sqf`: `H_C` is invertible
- `stickelberger_hankel`: `(-1)^c · μ(C) = χ₂(det H_C)`
- `fourier_hankel_inverse`: exact Round 5 Fourier–Hankel transform of `f_·(F)`
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

/-- Corollary: `H_C` is invertible for every squarefree monic `C` of degree `c`. -/
theorem isUnit_det_hankelMat_sqf (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {C : K[X]} (hC : C.Monic) (hsqf : Squarefree C) :
    IsUnit (hankelMat C C.natDegree).det := by
  have hsum : ∑ v : Fin C.natDegree → K, fChar ψ₀ (polyOfVec v) C =
      (-quadGauss ψ₀) ^ C.natDegree * polyMu C := by
    have h := asGauss_sqf hp hψ hC hsqf
    rw [← h, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (neg_ne_zero.mpr (quadGauss_ne_zero hp hψ)), one_pow, one_mul]
  have hnorm1 := norm_sym_quad_gauss hp hψ (hankelMat_isSymm C C.natDegree)
  have hnorm2 : ‖((Fintype.card K : ℂ)⁻¹) ^ C.natDegree *
      ∑ v : Fin C.natDegree → K, ψ₀ (v ⬝ᵥ (hankelMat C C.natDegree).mulVec v)‖ =
      (Fintype.card K : ℝ) ^ (-(C.natDegree : ℝ) / 2) := by
    simp_rw [← polyTr_sq_eq_hankel, ← fChar_def]
    rw [hsum, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_natCast,
      norm_neg, norm_quadGauss hp hψ, Real.sqrt_eq_rpow,
      show ‖polyMu C‖ = 1 by simp [polyMu, hsqf]]
    set q : ℝ := (Fintype.card K : ℝ)
    have hqpos : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := K)
    rw [mul_one, ← Real.rpow_natCast (q⁻¹) _,
      show (q⁻¹) ^ (C.natDegree : ℝ) = q ^ (-(C.natDegree : ℝ)) by
        rw [Real.inv_rpow hqpos.le, Real.rpow_neg hqpos.le],
      ← Real.rpow_natCast (q ^ ((1 : ℝ) / 2)) _, ← Real.rpow_mul hqpos.le,
      ← Real.rpow_add hqpos]; congr 1; ring
  have hqgt : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hrk : (hankelMat C C.natDegree).rank = C.natDegree := by
    have heq := hnorm1.symm.trans hnorm2
    have hlin := Real.rpow_right_inj (by linarith) hqgt.ne' |>.mp heq
    exact_mod_cast (by linarith : ((hankelMat C C.natDegree).rank : ℝ) = (C.natDegree : ℝ))
  exact isUnit_iff_ne_zero.mpr fun hd => by
    obtain ⟨P, d, hP, hPd⟩ := exists_congruent_diagonal hp C.natDegree _ (hankelMat_isSymm C C.natDegree)
    have hprod : ∏ i : Fin C.natDegree, d i = 0 := by
      rw [← Matrix.det_diagonal, ← hPd, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]
      ring
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hrc : (hankelMat C C.natDegree).rank = (Finset.univ.filter fun j => d j ≠ 0).card := by
      rw [← (Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by simpa using hP) :
            (Pᵀ * hankelMat C C.natDegree).rank = _),
        ← (Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP :
            (Pᵀ * hankelMat C C.natDegree * P).rank = _),
        hPd, Matrix.rank_diagonal]; exact Fintype.card_subtype _
    have hlt : (Finset.univ.filter fun j : Fin C.natDegree => d j ≠ 0).card < C.natDegree :=
      lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
        have := (Finset.mem_filter.mp (h ▸ Finset.mem_univ i)).2; exact this hi))
        (by simp)
    omega

/-- **Stickelberger Corollary:** `(-1)^c · μ(C) = χ₂(det H_C)` for all squarefree monic `C`. -/
theorem stickelberger_hankel (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {C : K[X]} (hC : C.Monic) (hsqf : Squarefree C) :
    (-1 : ℂ) ^ C.natDegree * polyMu C = quadChar (hankelMat C C.natDegree).det := by
  have hdet := (isUnit_det_hankelMat_sqf hp hψ hC hsqf).ne_zero
  have h1 : ∑ v : Fin C.natDegree → K, fChar ψ₀ (polyOfVec v) C =
      (-quadGauss ψ₀) ^ C.natDegree * polyMu C := by
    have h := asGauss_sqf hp hψ hC hsqf
    rw [← h, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (neg_ne_zero.mpr (quadGauss_ne_zero hp hψ)), one_pow, one_mul]
  have h2 := sym_quad_gauss_nondeg hp hψ (hankelMat_isSymm C C.natDegree) hdet
  simp_rw [← polyTr_sq_eq_hankel, ← fChar_def] at h2
  have heq := h1.symm.trans h2
  rw [show (-quadGauss ψ₀) ^ C.natDegree = quadGauss ψ₀ ^ C.natDegree * (-1 : ℂ) ^ C.natDegree by
    rw [← mul_pow]; congr 1; ring, mul_assoc] at heq
  exact mul_left_cancel₀ (pow_ne_zero _ (quadGauss_ne_zero hp hψ)) heq

/-- **Round 5 Fourier–Hankel Inverse** for squarefree monic `F` of degree `c`. -/
theorem fourier_hankel_inverse (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {F : K[X]} (hF : F.Monic) (hsqf : Squarefree F) (ξ : Fin F.natDegree → K) :
    ((Fintype.card K : ℂ)⁻¹) ^ F.natDegree *
        ∑ v : Fin F.natDegree → K, ψ₀ (polyTr F (polyOfVec v ^ 2) - ξ ⬝ᵥ v) =
      ((Fintype.card K : ℂ)⁻¹) ^ F.natDegree * (-quadGauss ψ₀) ^ F.natDegree * polyMu F *
        ψ₀ (-(4 : K)⁻¹ * (ξ ⬝ᵥ (hankelMat F F.natDegree)⁻¹.mulVec ξ)) := by
  rw [fourier_hankel_of_isUnit hp ψ₀ (isUnit_det_hankelMat_sqf hp hψ hF hsqf) ξ]
  have h := asGauss_sqf hp hψ hF hsqf
  have hsum : ∑ v : Fin F.natDegree → K, fChar ψ₀ (polyOfVec v) F =
      (-quadGauss ψ₀) ^ F.natDegree * polyMu F := by
    rw [← h, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (neg_ne_zero.mpr (quadGauss_ne_zero hp hψ)), one_pow, one_mul]
  rw [hsum]; ring

end

end ASGauss
