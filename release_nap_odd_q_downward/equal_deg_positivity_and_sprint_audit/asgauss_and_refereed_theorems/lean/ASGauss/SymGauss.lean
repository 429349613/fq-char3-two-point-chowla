import ASGauss.SymDiag
import ASGauss.GaussSumBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Symmetric-Matrix Gauss Sums, Rank Law & Fourier–Hankel (Author: nap)
Proves over any odd finite field `K` (`Fintype K`, `CharP K p`, `p ≠ 2`) and
nontrivial additive character `ψ₀ : AddChar K ℂ`:
- Exact diagonal & symmetric Gauss sum formula
- Rank magnitude law `‖q⁻ᶜ ∑ x, ψ₀(x ⬝ᵥ A.mulVec x)‖ = q^(-A.rank/2)`
- Fourier–Hankel completion-of-square identity for invertible symmetric `H`
-/

open scoped BigOperators Classical Matrix
open Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

lemma sum_diag_quad_gauss (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {n : ℕ} (d : Fin n → K) :
    ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ (Matrix.diagonal d).mulVec x) =
      ∏ i : Fin n, if d i = 0 then (Fintype.card K : ℂ) else quadChar (d i) * quadGauss ψ₀ := by
  calc ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ (Matrix.diagonal d).mulVec x)
      = ∑ x : Fin n → K, ∏ i : Fin n, ψ₀ (d i * x i ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show x ⬝ᵥ (Matrix.diagonal d).mulVec x = ∑ i : Fin n, d i * x i ^ 2 by
            simp [dotProduct, Matrix.mulVec_diagonal]; congr 1; ext i; ring]
          have hms : ∀ (s : Finset (Fin n)) (f : Fin n → K),
              ψ₀ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ₀ (f i) := fun s f => by
            induction s using Finset.induction_on with
            | empty => simp [AddChar.map_zero_eq_one]
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
          exact hms Finset.univ (fun i => d i * x i ^ 2)
    _ = ∏ i : Fin n, ∑ a : K, ψ₀ (d i * a ^ 2) :=
          (Fintype.prod_sum (fun (i : Fin n) (a : K) => ψ₀ (d i * a ^ 2))).symm
    _ = ∏ i : Fin n, if d i = 0 then (Fintype.card K : ℂ) else quadChar (d i) * quadGauss ψ₀ := by
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs with h0
          · simp [h0]
          · exact quadGauss_scale hp hψ h0

lemma sum_sym_quad_congr {ψ₀ : AddChar K ℂ} {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P.det) :
    ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ A.mulVec x) =
      ∑ y : Fin n → K, ψ₀ (y ⬝ᵥ (Pᵀ * A * P).mulVec y) := by
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  have hinj : Function.Injective (fun y : Fin n → K => P.mulVec y) := fun x y hxy => by
    have := congrArg (fun v => P⁻¹.mulVec v) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP] using this
  let e : (Fin n → K) ≃ (Fin n → K) :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  calc ∑ x, ψ₀ (x ⬝ᵥ A.mulVec x)
      = ∑ y, ψ₀ ((P.mulVec y) ⬝ᵥ A.mulVec (P.mulVec y)) := (e.sum_comp _).symm
    _ = ∑ y, ψ₀ (y ⬝ᵥ (Pᵀ * A * P).mulVec y) := Finset.sum_congr rfl fun y _ => by
          congr 1
          calc (P.mulVec y) ⬝ᵥ A.mulVec (P.mulVec y)
              = (y ᵥ* Pᵀ) ⬝ᵥ (A * P).mulVec y := by
                  rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
            _ = y ⬝ᵥ (Pᵀ * A * P).mulVec y := by
                  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

lemma sym_quad_gauss_nondeg (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ A.mulVec x) = quadGauss ψ₀ ^ n * quadChar A.det := by
  obtain ⟨P, d, hP, hPd⟩ := exists_congruent_diagonal hp n A hA
  have hmul_det : P.det * A.det * P.det = ∏ i : Fin n, d i := by
    rw [← Matrix.det_diagonal, ← hPd, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i hi => by
    have h0 : ∏ j : Fin n, d j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0] at hmul_det
    exact hdet ((mul_eq_zero.mp ((mul_eq_zero.mp hmul_det).resolve_right hP.ne_zero)).resolve_left hP.ne_zero)
  rw [sum_sym_quad_congr A P hP, hPd, sum_diag_quad_gauss hp hψ d]
  simp_rw [ite_eq_right (hd_ne _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hqprod : ∀ s : Finset (Fin n), ∏ i ∈ s, quadChar (d i) = quadChar (∏ i ∈ s, d i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [quadChar_one]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, quadChar_mul hp, ih]
  rw [hqprod Finset.univ, ← hmul_det, show P.det * A.det * P.det = A.det * P.det ^ 2 by ring,
    quadChar_mul hp, quadChar_sq_eq_one hp hP.ne_zero, mul_one, mul_comm]

/-- Rank magnitude law: `‖q⁻ⁿ ∑ x, ψ₀(x ⬝ᵥ A x)‖ = q^(-rank(A) / 2)` for ALL symmetric `A`. -/
theorem norm_sym_quad_gauss (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    ‖((Fintype.card K : ℂ)⁻¹) ^ n * ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ A.mulVec x)‖ =
      (Fintype.card K : ℝ) ^ (-(A.rank : ℝ) / 2) := by
  obtain ⟨P, d, hP, hPd⟩ := exists_congruent_diagonal hp n A hA
  have hrk : A.rank = (Finset.univ.filter fun i : Fin n => d i ≠ 0).card := by
    have h1 : (Pᵀ * A * P).rank = A.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by simpa using hP)]
    rw [← h1, hPd, Matrix.rank_diagonal]; exact Fintype.card_subtype _
  rw [sum_sym_quad_congr A P hP, hPd, sum_diag_quad_gauss hp hψ d, norm_mul, norm_pow,
    norm_inv, Complex.norm_natCast, norm_prod]
  set q : ℝ := (Fintype.card K : ℝ)
  have hqpos : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hf_norm : ∀ i : Fin n,
      ‖if d i = 0 then (Fintype.card K : ℂ) else quadChar (d i) * quadGauss ψ₀‖ =
        if d i = 0 then q else q ^ ((1 : ℝ) / 2) := fun i => by
    split_ifs with h0
    · simp [q]
    · rw [norm_mul, norm_quadChar_of_ne_zero h0, one_mul, norm_quadGauss hp hψ, Real.sqrt_eq_rpow]
  simp_rw [hf_norm, Finset.prod_ite, Finset.prod_const]
  have hcard : (Finset.univ.filter fun i : Fin n => d i = 0).card + A.rank = n := by
    rw [hrk]; simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => d i = 0)
  rw [← Real.rpow_natCast q _, ← Real.rpow_natCast (q⁻¹) n,
    show (q⁻¹) ^ (n : ℝ) = q ^ (-(n : ℝ)) by rw [Real.inv_rpow hqpos.le, Real.rpow_neg hqpos.le],
    ← Real.rpow_natCast (q ^ ((1 : ℝ) / 2)) _, ← Real.rpow_mul hqpos.le,
    ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
  congr 1
  have hcast : ((Finset.univ.filter fun i : Fin n => d i = 0).card : ℝ) + (A.rank : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard
  rw [hrk] at hcast ⊢; linarith

/-- Exact completion-of-square Fourier transform of a nondegenerate symmetric quadratic form. -/
theorem fourier_sym_quad {ψ₀ : AddChar K ℂ} (hp : p ≠ 2)
    {n : ℕ} {H : Matrix (Fin n) (Fin n) K} (hH : H.IsSymm) (hdet : IsUnit H.det) (ξ : Fin n → K) :
    ∑ x : Fin n → K, ψ₀ (x ⬝ᵥ H.mulVec x - ξ ⬝ᵥ x) =
      (∑ y : Fin n → K, ψ₀ (y ⬝ᵥ H.mulVec y)) * ψ₀ (-(4 : K)⁻¹ * (ξ ⬝ᵥ H⁻¹.mulVec ξ)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  set s : Fin n → K := (2 : K)⁻¹ • H⁻¹.mulVec ξ
  have hHs : H.mulVec s = (2 : K)⁻¹ • ξ := by
    simp [s, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul]
  have hshift : ∀ x : Fin n → K,
      x ⬝ᵥ H.mulVec x - ξ ⬝ᵥ x = (x - s) ⬝ᵥ H.mulVec (x - s) - (4 : K)⁻¹ * (ξ ⬝ᵥ H⁻¹.mulVec ξ) := by
    intro x
    have hsym_dot : x ⬝ᵥ H.mulVec s = s ⬝ᵥ H.mulVec x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
    have hsHs : s ⬝ᵥ H.mulVec s = (4 : K)⁻¹ * (ξ ⬝ᵥ H⁻¹.mulVec ξ) := by
      have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      rw [hHs, dotProduct_smul, smul_eq_mul, dotProduct_comm,
        show s = (2 : K)⁻¹ • H⁻¹.mulVec ξ from rfl, dotProduct_smul, smul_eq_mul]
      field_simp [h2, h4]; ring
    have hξx : ξ ⬝ᵥ x = (2 : K) * (s ⬝ᵥ H.mulVec x) := by
      rw [← hsym_dot, hHs, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      field_simp [h2]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hsym_dot, hξx, hsHs]; ring
  simp_rw [hshift, sub_eq_add_neg, AddChar.map_add_eq_mul, ← Finset.sum_mul]
  congr 1
  · simpa [sub_eq_add_neg] using (Equiv.subRight s).sum_comp (fun y => ψ₀ (y ⬝ᵥ H.mulVec y))
  · congr 1; ring

end

end ASGauss
