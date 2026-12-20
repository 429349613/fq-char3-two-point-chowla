import ASGauss.PowerSeriesAux

/-!
# Truncated Logarithmic Derivative Identity in `PowerSeries ℂ` (Author: nap)
Purely algebraic core for quadratic Hasse–Davenport: no `Complex.log`, no analysis.
-/

open scoped BigOperators PowerSeries Classical
open PowerSeries

namespace ASGauss

noncomputable section

lemma coeff_geom_deriv_term (α : ℂ) (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    coeff N ((∑ k ∈ Finset.range (N + 1), C (α ^ k) * X ^ (k * d)) *
        (C ((d : ℂ) * α) * X ^ d)) =
      if d ∣ N then (d : ℂ) * α ^ (N / d) else 0 := by
  have hmul : ∀ k : ℕ, C (α ^ k) * X ^ (k * d) * (C ((d : ℂ) * α) * X ^ d) =
      C ((d : ℂ) * α ^ (k + 1)) * X ^ ((k + 1) * d) := fun k => by
    have hpow : C (α ^ k) * C ((d : ℂ) * α) = C ((d : ℂ) * α ^ (k + 1)) := by
      rw [← map_mul, pow_succ]; congr 1; ring
    have hxp : (X : ℂ⟦X⟧) ^ (k * d) * X ^ d = X ^ ((k + 1) * d) := by
      rw [← pow_add, show (k + 1) * d = k * d + d by ring]
    calc C (α ^ k) * X ^ (k * d) * (C ((d : ℂ) * α) * X ^ d)
        = (C (α ^ k) * C ((d : ℂ) * α)) * (X ^ (k * d) * X ^ d) := by ring
      _ = C ((d : ℂ) * α ^ (k + 1)) * X ^ ((k + 1) * d) := by rw [hpow, hxp]
  rw [Finset.sum_mul, map_sum]
  simp_rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by nlinarith
    have hmem : q - 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by
      have : q ≤ N := by nlinarith
      omega)
    rw [Finset.sum_eq_single (q - 1)]
    · rw [show q - 1 + 1 = q by omega, ite_eq_left (by rw [hq, mul_comm]),
        mul_one, hq, Nat.mul_div_cancel_left q (by omega)]
    · intro k _ hne
      have hne_e : N ≠ (k + 1) * d := fun he => by
        have : q * d = (k + 1) * d := by rw [← he, hq, mul_comm]
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this
        exact hne (by omega)
      rw [ite_eq_right hne_e, mul_zero]
    · intro h; exact absurd hmem h
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne_e : N ≠ (k + 1) * d := fun he => hdvd ⟨k + 1, by rw [he, mul_comm]⟩
    rw [ite_eq_right hne_e, mul_zero]

theorem coeff_logDeriv_truncated {ι : Type*} (s : Finset ι) (α : ι → ℂ) (deg : ι → ℕ)
    (hdeg : ∀ i ∈ s, 1 ≤ deg i) (g : ℂ) (N : ℕ) (hN : 1 ≤ N)
    (hinv : ∀ m ≤ N, coeff m
      ((1 + C g * X) * ∏ i ∈ s, (1 - C (α i) * X ^ (deg i))) = coeff m 1) :
    ∑ i ∈ s.filter (fun i => deg i ∣ N), (deg i : ℂ) * α i ^ (N / deg i) =
      (-1 : ℂ) ^ (N - 1) * g ^ N := by
  set S : ℂ⟦X⟧ := 1 + C g * X
  set P : ℂ⟦X⟧ := ∏ i ∈ s, (1 - C (α i) * X ^ (deg i))
  have hleib : coeff N (X * d⁄dX (S * P)) = 0 := by
    rw [coeff_X_mul_deriv, hinv N le_rfl, PowerSeries.coeff_one, ite_eq_right (by omega), mul_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  have hbal : coeff N (-(S * (X * d⁄dX P))) = coeff N ((X * d⁄dX S) * P) := by
    have h0 : coeff N (S * (X * d⁄dX P)) + coeff N ((X * d⁄dX S) * P) = 0 := by
      rw [← map_add]; convert hleib using 2; ring
    rw [map_neg]; exact neg_eq_of_add_eq_zero_left (by rwa [add_comm])
  set Gg : ℂ⟦X⟧ := ∑ k ∈ Finset.range (N + 1), C ((-g) ^ k) * X ^ k
  have hSG : ∀ m ≤ N, coeff m (S * Gg) = coeff m 1 := by
    simpa [S, Gg, sub_eq_add_neg, neg_mul] using geom_mul_one_sub (-g) 1 N le_rfl
  have hRHS : coeff N ((X * d⁄dX S) * P) = (-1 : ℂ) ^ (N - 1) * g ^ N := by
    rw [mul_comm, coeff_mul_congr_le (coeff_trunc_inv_unique hinv hSG) N le_rfl,
      show X * d⁄dX S = C g * X by simp [S, map_add, mul_comm],
      Finset.sum_mul, map_sum, Finset.sum_eq_single (N - 1)]
    · rw [show C ((-g) ^ (N - 1)) * X ^ (N - 1) * (C g * X) =
          C ((-1 : ℂ) ^ (N - 1) * g ^ N) * X ^ N by
        have hg : (-g) ^ (N - 1) * g = (-1 : ℂ) ^ (N - 1) * g ^ N := by
          rw [show (-g) ^ (N - 1) = (-1 : ℂ) ^ (N - 1) * g ^ (N - 1) by rw [← mul_pow]; simp,
            mul_assoc, show g ^ (N - 1) * g = g ^ N by
              rw [← pow_succ, show N - 1 + 1 = N by omega]]
        rw [← hg, map_mul, show C ((-g) ^ (N - 1)) * X ^ (N - 1) * (C g * X) =
            (C ((-g) ^ (N - 1)) * C g) * (X ^ (N - 1) * X) by ring,
          show (X : ℂ⟦X⟧) ^ (N - 1) * X = X ^ N by
            rw [← pow_succ, show N - 1 + 1 = N by omega]],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hne
      rw [show C ((-g) ^ k) * X ^ k * (C g * X) = C ((-g) ^ k * g) * X ^ (k + 1) by
        rw [map_mul, pow_succ]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hLHS : coeff N (-(S * (X * d⁄dX P))) =
      ∑ i ∈ s.filter (fun i => deg i ∣ N), (deg i : ℂ) * α i ^ (N / deg i) := by
    rw [show d⁄dX P = ∑ i ∈ s, d⁄dX (1 - C (α i) * X ^ (deg i)) *
        ∏ j ∈ s.erase i, (1 - C (α j) * X ^ (deg j)) from deriv_finset_prod s _,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    set Q : ℂ⟦X⟧ := S * ∏ j ∈ s.erase i, (1 - C (α j) * X ^ (deg j))
    have hQi : ∀ m ≤ N, coeff m ((1 - C (α i) * X ^ (deg i)) * Q) = coeff m 1 := fun m hm => by
      have heq : (1 - C (α i) * X ^ (deg i)) * Q = S * P := by
        simp only [Q, P]
        calc (1 - C (α i) * X ^ (deg i)) * (S * ∏ j ∈ s.erase i, (1 - C (α j) * X ^ (deg j)))
            = S * ((1 - C (α i) * X ^ (deg i)) * ∏ j ∈ s.erase i, (1 - C (α j) * X ^ (deg j))) := by ring
          _ = S * ∏ j ∈ s, (1 - C (α j) * X ^ (deg j)) := by
                congr 1; exact Finset.mul_prod_erase s (fun j => 1 - C (α j) * X ^ (deg j)) hi
      rw [heq]; exact hinv m hm
    have hdterm : -(X * d⁄dX (1 - C (α i) * X ^ (deg i))) =
        C ((deg i : ℂ) * α i) * X ^ (deg i) := by
      have hdi := hdeg i hi
      rw [map_sub, PowerSeries.derivative_one, zero_sub, mul_neg, neg_neg,
        PowerSeries.derivative_C_mul_X_pow,
        show X * (C (α i * (deg i : ℂ)) * X ^ (deg i - 1)) =
          C ((deg i : ℂ) * α i) * (X * X ^ (deg i - 1)) by rw [mul_comm (deg i : ℂ)]; ring,
        ← pow_succ', show deg i - 1 + 1 = deg i by omega]
    rw [show -(S * (X * (d⁄dX (1 - C (α i) * X ^ (deg i)) *
          ∏ j ∈ s.erase i, (1 - C (α j) * X ^ (deg j))))) =
        Q * (-(X * d⁄dX (1 - C (α i) * X ^ (deg i)))) by simp only [Q]; ring,
      hdterm, coeff_mul_congr_le (coeff_trunc_inv_unique hQi
        (geom_mul_one_sub (α i) (deg i) N (hdeg i hi))) N le_rfl]
    exact coeff_geom_deriv_term (α i) (deg i) N (hdeg i hi) hN
  rw [← hLHS, hbal, hRHS]

end

end ASGauss
