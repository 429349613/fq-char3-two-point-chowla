import ASGauss.SymGauss
import ASGauss.CharacterCore

/-!
# Companion Lemmas: Euler-Trace Isotropy, Hankel Gram Form & Parseval `G_c` (Author: nap)
Proves unconditionally over any odd finite field `K`:
- `eulerTr_isotropic`: `V_{⌊c/2⌋}` is totally isotropic for `eulerTr C (x · y)` (and `x²`)
- `eulerTr_sharp_even`: for even `c ≥ 2` and monic `C` of degree `c`, `eulerTr C (X^{c/2}^2) = -C.coeff (c - 1)`
- `polyTr_sq_eq_hankel`: `polyTr F (x²) = x ⬝ᵥ (hankelMat F c).mulVec x` for `x ∈ V_c`
- `parsevalG_gcd_cancel`: `G_c (D * C₁') (D * C₂') = G_c C₁' C₂'` for ALL monic `D, C₁', C₂'`
- `norm_parsevalG_eq_rank`: `‖G_c C₁ C₂‖ = q^(-rank(H_{C₁} - H_{C₂}) / 2)` for ALL monic `C₁, C₂`
- `fourier_hankel_raw`: `q⁻ᶜ ∑ x ∈ V_c, ψ₀(Tr_F(x²) - ⟨ξ, x⟩) = q⁻ᶜ (∑ y, f_y(F)) ψ₀(-1/4 ξᵀ H_F⁻¹ ξ)`
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

/-- `V_{⌊c/2⌋}` is totally isotropic for the Euler-trace bilinear form `tr_C(x · y)`. -/
theorem eulerTr_isotropic {C x y : K[X]} (hC : C.Monic)
    (hx : x.natDegree < C.natDegree / 2) (hy : y.natDegree < C.natDegree / 2) :
    eulerTr C (x * y) = 0 := by
  apply resInf_eq_zero_of_natDegree_lt hC
  calc (x * y).natDegree + 1 ≤ (x.natDegree + y.natDegree) + 1 :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le 1
    _ < C.natDegree := by omega

/-- Quadratic form specialization: `tr_C(x²) = 0` for all `x ∈ V_{⌊c/2⌋}`. -/
theorem eulerTr_sq_isotropic {C x : K[X]} (hC : C.Monic) (hx : x.natDegree < C.natDegree / 2) :
    eulerTr C (x ^ 2) = 0 := by
  rw [sq]; exact eulerTr_isotropic hC hx hx

/-- Exact boundary value at `x = X^{c/2}` for even `c ≥ 2`: `tr_C((X^{c/2})²) = -C.coeff (c - 1)`. -/
theorem eulerTr_sharp_even {C : K[X]} (hC : C.Monic) (hpos : 2 ≤ C.natDegree)
    (heven : Even C.natDegree) :
    eulerTr C ((X ^ (C.natDegree / 2)) ^ 2) = -C.coeff (C.natDegree - 1) := by
  rcases heven with ⟨k, hk⟩
  have h2k : C.natDegree / 2 = k := by omega
  rw [h2k, ← pow_mul, show k * 2 = C.natDegree by omega]
  unfold eulerTr resInf
  simp only [show C.natDegree ≠ 0 by omega, ↓reduceIte]
  have hmod : X ^ C.natDegree %ₘ C = (X ^ C.natDegree - C) %ₘ C :=
    Polynomial.modByMonic_eq_of_dvd_sub hC ⟨1, by ring⟩
  have hlt : (X ^ C.natDegree - C).degree < C.degree := by
    by_cases h0 : X ^ C.natDegree - C = 0
    · simp [h0, Polynomial.degree_eq_natDegree hC.ne_zero]
    · have hsub := Polynomial.degree_sub_lt_left (p := X ^ C.natDegree) (q := C)
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hC.ne_zero])
        (Polynomial.monic_X_pow (R := K) _).ne_zero
        (by simp [hC.leadingCoeff])
      rwa [Polynomial.degree_X_pow, ← Polynomial.degree_eq_natDegree hC.ne_zero] at hsub
  rw [hmod, (Polynomial.modByMonic_eq_self_iff hC).mpr hlt, coeff_sub, coeff_X_pow,
    ite_eq_right (by omega), zero_sub]

/-- Exact Hankel Gram matrix representation: `Tr_F(x²) = xᵀ H_F x` for all `x ∈ V_c`. -/
theorem polyTr_sq_eq_hankel (F : K[X]) {c : ℕ} (v : Fin c → K) :
    polyTr F (polyOfVec v ^ 2) = v ⬝ᵥ (hankelMat F c).mulVec v := by
  rw [sq, polyOfVec, Finset.sum_mul]
  have hsum : ∀ (s : Finset (Fin c)) (f : Fin c → K[X]),
      polyTr F (∑ i ∈ s, f i) = ∑ i ∈ s, polyTr F (f i) := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp [polyTr_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, polyTr_add, ih, Finset.sum_insert ha]
  rw [hsum]
  simp only [dotProduct, Matrix.mulVec, hankelMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial i.val (v i) * monomial j.val (v j) =
      C (v i * v j) * X ^ (i.val + j.val) by
    rw [Polynomial.monomial_mul_monomial, Polynomial.C_mul_X_pow_eq_monomial]]
  rw [polyTr_smul, powSum]; ring

lemma hankelMat_isSymm (F : K[X]) (c : ℕ) : (hankelMat F c).IsSymm := by
  ext i j; simp [hankelMat, add_comm]

lemma hankelMat_sub_isSymm (C₁ C₂ : K[X]) (c : ℕ) :
    (hankelMat C₁ c - hankelMat C₂ c).IsSymm := by
  ext i j; simp [hankelMat, add_comm]

variable [Fintype K]

/-- Exact unconditional `gcd` cancellation inside `G_c(C₁, C₂)` (works for non-sqf `D` too!). -/
theorem parsevalG_gcd_cancel (ψ₀ : AddChar K ℂ) (c : ℕ) {D C₁ C₂ : K[X]}
    (hD : D.Monic) (h₁ : C₁.Monic) (h₂ : C₂.Monic) :
    parsevalG ψ₀ c (D * C₁) (D * C₂) = parsevalG ψ₀ c C₁ C₂ := by
  refine congrArg (((Fintype.card K : ℂ)⁻¹) ^ c * ·) (Finset.sum_congr rfl fun v _ => ?_)
  have h1 : fChar ψ₀ (polyOfVec v) (D * C₁) = fChar ψ₀ (polyOfVec v) D * fChar ψ₀ (polyOfVec v) C₁ :=
    fChar_mul ψ₀ (polyOfVec v) hD h₁
  have h2 : fChar ψ₀ (polyOfVec v) (D * C₂) = fChar ψ₀ (polyOfVec v) D * fChar ψ₀ (polyOfVec v) C₂ :=
    fChar_mul ψ₀ (polyOfVec v) hD h₂
  have hunit : fChar ψ₀ (polyOfVec v) D * star (fChar ψ₀ (polyOfVec v) D) = 1 := by
    rw [fChar, ← addChar_neg_eq_star, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [h1, h2, star_mul']
  calc (fChar ψ₀ (polyOfVec v) D * fChar ψ₀ (polyOfVec v) C₁) *
        (star (fChar ψ₀ (polyOfVec v) D) * star (fChar ψ₀ (polyOfVec v) C₂))
      = (fChar ψ₀ (polyOfVec v) D * star (fChar ψ₀ (polyOfVec v) D)) *
        (fChar ψ₀ (polyOfVec v) C₁ * star (fChar ψ₀ (polyOfVec v) C₂)) := by
          simp only [mul_assoc, mul_left_comm]
    _ = fChar ψ₀ (polyOfVec v) C₁ * star (fChar ψ₀ (polyOfVec v) C₂) := by
          rw [hunit, one_mul]

variable {p : ℕ} [CharP K p]

/-- Universal Hankel-difference rank law: `‖G_c(C₁, C₂)‖ = q^(-rank(H_{C₁} - H_{C₂}) / 2)`. -/
theorem norm_parsevalG_eq_rank (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    (c : ℕ) (C₁ C₂ : K[X]) :
    ‖parsevalG ψ₀ c C₁ C₂‖ =
      (Fintype.card K : ℝ) ^ (-((hankelMat C₁ c - hankelMat C₂ c).rank : ℝ) / 2) := by
  have heq : parsevalG ψ₀ c C₁ C₂ =
      ((Fintype.card K : ℂ)⁻¹) ^ c *
        ∑ v : Fin c → K, ψ₀ (v ⬝ᵥ (hankelMat C₁ c - hankelMat C₂ c).mulVec v) := by
    unfold parsevalG; congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    rw [fChar, fChar, ← addChar_neg_eq_star, ← AddChar.map_add_eq_mul,
      polyTr_sq_eq_hankel, polyTr_sq_eq_hankel, Matrix.sub_mulVec, dotProduct_sub]
    congr 1; ring
  rw [heq]
  exact norm_sym_quad_gauss hp hψ (hankelMat_sub_isSymm C₁ C₂ c)

/-- Fourier–Hankel inverse (general invertible `H_F` form). -/
theorem fourier_hankel_of_isUnit (hp : p ≠ 2) (ψ₀ : AddChar K ℂ) {c : ℕ} {F : K[X]}
    (hdet : IsUnit (hankelMat F c).det) (ξ : Fin c → K) :
    ((Fintype.card K : ℂ)⁻¹) ^ c *
        ∑ v : Fin c → K, ψ₀ (polyTr F (polyOfVec v ^ 2) - ξ ⬝ᵥ v) =
      (((Fintype.card K : ℂ)⁻¹) ^ c * ∑ v : Fin c → K, fChar ψ₀ (polyOfVec v) F) *
        ψ₀ (-(4 : K)⁻¹ * (ξ ⬝ᵥ (hankelMat F c)⁻¹.mulVec ξ)) := by
  simp_rw [polyTr_sq_eq_hankel, fChar_def, polyTr_sq_eq_hankel]
  rw [fourier_sym_quad hp (hankelMat_isSymm F c) hdet ξ, mul_assoc]

end

end ASGauss
