import ASGauss.ParsevalCRT

/-!
# Parseval Small-Reduced-Degree Formula (Author: nap)
Proves `parsevalG_small_reduced`:
`G_c(D·C₁', D·C₂') = q^(-d') · μ(C₁') · μ(C₂')`
whenever `D, C₁', C₂'` are monic, `C₁', C₂'` coprime squarefree of degree `d'`, `2 d' ≤ c`.
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

/-- Exact small-reduced-degree formula for `G_c(D·C₁', D·C₂')` (`2 deg C₁' ≤ c`). -/
theorem parsevalG_small_reduced (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {c : ℕ} {D C₁ C₂ : K[X]} (hD : D.Monic) (h₁ : C₁.Monic) (h₂ : C₂.Monic)
    (hsqf₁ : Squarefree C₁) (hsqf₂ : Squarefree C₂) (hcop : IsCoprime C₁ C₂)
    (hdeg : C₁.natDegree = C₂.natDegree) (h2d : 2 * C₁.natDegree ≤ c) :
    parsevalG ψ₀ c (D * C₁) (D * C₂) =
      ((Fintype.card K : ℂ)⁻¹) ^ C₁.natDegree * polyMu C₁ * polyMu C₂ := by
  rw [parsevalG_gcd_cancel ψ₀ c hD h₁ h₂]
  set d := C₁.natDegree; set r := c - 2 * d
  have hsum_deg : d + d + r = c := by omega
  have hABm : (C₁ * C₂).Monic := h₁.mul h₂
  have hABdeg : (C₁ * C₂).natDegree = 2 * d := by rw [h₁.natDegree_mul h₂, ← hdeg]; ring
  let ψ : (Fin (2 * d) → K) × (Fin r → K) → (Fin c → K) := fun uq =>
    vecOfPoly c (polyOfVec uq.1 + (C₁ * C₂) * polyOfVec uq.2)
  have hdeg_s : ∀ uq : (Fin (2 * d) → K) × (Fin r → K),
      ∀ k ≥ c, (polyOfVec uq.1 + (C₁ * C₂) * polyOfVec uq.2).coeff k = 0 := fun uq k hk => by
    rw [coeff_add, coeff_polyOfVec, dite_eq_right (by omega), zero_add]
    by_cases hq0 : polyOfVec uq.2 = 0; · simp [hq0]
    · have hposr : 0 < r := by by_contra hz; exact hq0 (by simp [polyOfVec, show r = 0 by omega])
      have hlt : (C₁ * C₂ * polyOfVec uq.2).natDegree < c := by
        calc (C₁ * C₂ * polyOfVec uq.2).natDegree ≤ (C₁ * C₂).natDegree + (polyOfVec uq.2).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 2 * d + (polyOfVec uq.2).natDegree := by rw [hABdeg]
          _ < 2 * d + r := Nat.add_lt_add_left (natDegree_polyOfVec_lt hposr uq.2) _
          _ = c := by omega
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)
  have hinj : Function.Injective ψ := fun ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ heq => by
    have hpe : polyOfVec u₁ + C₁ * C₂ * polyOfVec q₁ = polyOfVec u₂ + C₁ * C₂ * polyOfVec q₂ :=
      (polyOfVec_vecOfPoly (hdeg_s (u₁, q₁))).symm.trans
        ((congrArg polyOfVec heq).trans (polyOfVec_vecOfPoly (hdeg_s (u₂, q₂))))
    have hm := congrArg (· %ₘ (C₁ * C₂)) hpe
    simp only [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hABm, add_zero] at hm
    have hu : u₁ = u₂ := by
      by_cases hd0 : d = 0; · ext i; exact (by have := i.isLt; omega : False).elim
      · have hlt : ∀ u : Fin (2 * d) → K, (polyOfVec u).degree < (C₁ * C₂).degree := fun u => by
          rw [Polynomial.degree_eq_natDegree hABm.ne_zero, hABdeg]
          by_cases h0 : polyOfVec u = 0; · simp [h0]; exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast natDegree_polyOfVec_lt (by omega) u
        rw [(Polynomial.modByMonic_eq_self_iff hABm).mpr (hlt u₁),
          (Polynomial.modByMonic_eq_self_iff hABm).mpr (hlt u₂)] at hm
        ext i; simpa [coeff_polyOfVec, i.isLt] using congrArg (fun P : K[X] => P.coeff i.val) hm
    subst hu
    have hq := mul_left_cancel₀ hABm.ne_zero (add_left_cancel hpe)
    exact Prod.ext rfl (funext fun i => by simpa [coeff_polyOfVec, i.isLt] using congrArg (fun P : K[X] => P.coeff i.val) hq)
  let eb := Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by simp [← pow_add, show 2 * d + r = c by omega]⟩)
  unfold parsevalG
  rw [← eb.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u : Fin (2 * d) → K) (q : Fin r → K),
      fChar ψ₀ (polyOfVec (eb (u, q))) C₁ * star (fChar ψ₀ (polyOfVec (eb (u, q))) C₂) =
        fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ := fun u q => by
    rw [show polyOfVec (eb (u, q)) = polyOfVec u + C₁ * C₂ * polyOfVec q from
      polyOfVec_vecOfPoly (hdeg_s (u, q))]
    have hc1 : fChar ψ₀ (polyOfVec u + C₁ * C₂ * polyOfVec q) C₁ = fChar ψ₀ (polyOfVec u) C₁ := by
      rw [← fChar_modByMonic ψ₀ _ h₁, ← fChar_modByMonic ψ₀ (polyOfVec u) h₁]
      refine congrArg (fun z => fChar ψ₀ z C₁) ?_
      rw [Polynomial.add_modByMonic, show C₁ * C₂ * polyOfVec q = C₁ * (C₂ * polyOfVec q) by ring,
        Polynomial.self_mul_modByMonic h₁, add_zero]
    have htr2 : polyTr C₂ ((polyOfVec u + C₁ * C₂ * polyOfVec q) ^ 2) =
        polyTr C₂ (polyOfVec u ^ 2) := by
      apply polyTr_eq_polyTr_of_dvd_mod h₂
      have hsq : (polyOfVec u + C₁ * C₂ * polyOfVec q) ^ 2 =
          polyOfVec u ^ 2 + C₂ * (2 * polyOfVec u * C₁ * polyOfVec q + C₁ ^ 2 * C₂ * polyOfVec q ^ 2) := by ring
      rw [hsq, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic h₂, add_zero]
    have hc2 : star (fChar ψ₀ (polyOfVec u + C₁ * C₂ * polyOfVec q) C₂) =
        fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ := by
      rw [fChar, htr2, ← addChar_neg_eq_star, fChar, twistAddChar, AddChar.mulShift_apply,
        show (-1 : K) * polyTr C₂ (polyOfVec u ^ 2) = -polyTr C₂ (polyOfVec u ^ 2) by ring]
    rw [hc1, hc2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [← Finset.mul_sum, sum_fChar_crt_twist ψ₀ h₁ h₂ hcop rfl hdeg.symm]
  have hs1 : ∑ u₁ : Fin d → K, fChar ψ₀ (polyOfVec u₁) C₁ = (-quadGauss ψ₀) ^ d * polyMu C₁ := by
    rw [← asGauss_sqf hp hψ h₁ hsqf₁, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (neg_ne_zero.mpr (quadGauss_ne_zero hp hψ)), one_pow, one_mul]
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hs2 : ∑ u₂ : Fin d → K, fChar (twistAddChar ψ₀ (-1)) (polyOfVec u₂) C₂ =
      star (-quadGauss ψ₀) ^ d * polyMu C₂ := by
    have h := asGauss_sqf hp (twistAddChar_ne_one hψ hneg1) h₂ hsqf₂; rw [← hdeg] at h
    have hg2 : quadGauss (twistAddChar ψ₀ (-1)) = star (quadGauss ψ₀) := by
      rw [quadGauss_twist hp hψ hneg1, star_quadGauss hp hψ]
    have hne : -quadGauss (twistAddChar ψ₀ (-1)) ≠ 0 := by
      rw [hg2]; exact neg_ne_zero.mpr (by simp [quadGauss_ne_zero hp hψ])
    rw [← h, ← mul_assoc, ← mul_pow, star_neg, ← hg2, mul_inv_cancel₀ hne, one_pow, one_mul]
  rw [hs1, hs2]
  set q : ℂ := (Fintype.card K : ℂ)
  have hqne : q ≠ 0 := by simp only [q]; exact_mod_cast Fintype.card_ne_zero (α := K)
  have hgg : (-quadGauss ψ₀) ^ d * star (-quadGauss ψ₀) ^ d = q ^ d := by
    rw [← mul_pow, neg_quadGauss_mul_star hp hψ]
  calc q⁻¹ ^ c * (q ^ r * ((-quadGauss ψ₀) ^ d * polyMu C₁ * (star (-quadGauss ψ₀) ^ d * polyMu C₂)))
      = (q⁻¹ ^ c * q ^ r * ((-quadGauss ψ₀) ^ d * star (-quadGauss ψ₀) ^ d)) * polyMu C₁ * polyMu C₂ := by ring
    _ = (q⁻¹ ^ c * q ^ r * q ^ d) * polyMu C₁ * polyMu C₂ := by rw [hgg]
    _ = q⁻¹ ^ d * polyMu C₁ * polyMu C₂ := by
        congr 2; rw [show c = d + d + r from hsum_deg.symm, inv_pow, inv_pow, pow_add, pow_add]
        field_simp [hqne]

end

end ASGauss
