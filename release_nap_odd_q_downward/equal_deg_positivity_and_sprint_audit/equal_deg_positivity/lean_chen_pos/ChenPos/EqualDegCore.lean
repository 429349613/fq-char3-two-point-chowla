import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Equal-Degree `F_q[T]` Algebraic Patches `[EQ-PATCH-1, 3]` (Author: nap)
Over ANY odd finite field `K` (`CharP K p`, `p ≠ 2`), for `λ ≠ 0` and monic `X, Y : K[X]`
of degree `n` with `X + C λ · Y = F`:
- `eq_deg_twin_target`: `λ = -1 → F = 0 ∨ F.natDegree < n`
- `eq_deg_goldbach_target`: `λ ≠ -1 → F.natDegree = n ∧ F.leadingCoeff = 1 + λ`
- `eq_deg_goldbach_lt_empty`: `λ ≠ -1 → F.natDegree < n → False`
- `existsUnique_pth_root`: `∃! μ : K, μ ^ p = λ⁻¹`
- `eq_deg_diag_twin_empty` / `eq_deg_diag_goldbach_unique`: diagonal `X = Y` bounds
-/

open Polynomial

namespace ChenPos

variable {K : Type*} [Field K]

/-- Twin-prime target constraint (`λ = -1`): monic `P, Q` of degree `n` force `F = 0 ∨ deg F < n`. -/
theorem eq_deg_twin_target {n : ℕ} {P Q F : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdegP : P.natDegree = n) (hdegQ : Q.natDegree = n)
    (heq : P + C (-1 : K) * Q = F) :
    F = 0 ∨ F.natDegree < n := by
  by_cases hF : F = 0
  · exact Or.inl hF
  · right
    have hsub : P - Q = F := by
      simpa [sub_eq_add_neg] using heq
    have hdeg_le : F.natDegree ≤ n := by
      rw [← hsub]
      exact (natDegree_sub_le P Q).trans (max_le hdegP.le hdegQ.le)
    have hne : F.natDegree ≠ n := by
      intro hd
      have hc : F.coeff n = 0 := by
        rw [← hsub, coeff_sub, ← hdegP, hP.coeff_natDegree, hdegP, ← hdegQ, hQ.coeff_natDegree,
          sub_self]
      have hlc : F.leadingCoeff = 0 := by rw [leadingCoeff, hd, hc]
      exact hF (leadingCoeff_eq_zero.mp hlc)
    exact lt_of_le_of_ne hdeg_le hne

/-- Goldbach target constraint (`λ ≠ -1`): monic `P, Q` of degree `n` force `deg F = n` and `lc F = 1 + λ`. -/
theorem eq_deg_goldbach_target {n : ℕ} {lam : K} {P Q F : K[X]}
    (hlam1 : lam ≠ -1) (hP : P.Monic) (hQ : Q.Monic)
    (hdegP : P.natDegree = n) (hdegQ : Q.natDegree = n)
    (heq : P + C lam * Q = F) :
    F.natDegree = n ∧ F.leadingCoeff = 1 + lam := by
  have h1lam : 1 + lam ≠ 0 := fun h => hlam1 (eq_neg_of_add_eq_zero_right h)
  have hdeg_le : F.natDegree ≤ n := by
    rw [← heq]
    refine (natDegree_add_le P (C lam * Q)).trans (max_le hdegP.le ?_)
    exact (natDegree_C_mul_le lam Q).trans hdegQ.le
  have hcn : F.coeff n = 1 + lam := by
    rw [← heq, coeff_add, coeff_C_mul, ← hdegP, hP.coeff_natDegree, hdegP, ← hdegQ,
      hQ.coeff_natDegree, mul_one]
  have hdeg_ge : n ≤ F.natDegree := le_natDegree_of_ne_zero (by rw [hcn]; exact h1lam)
  have hdeg : F.natDegree = n := le_antisymm hdeg_le hdeg_ge
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcn]⟩

/-- For `λ ≠ -1`, `deg F < n` has zero equal-degree monic solutions. -/
theorem eq_deg_goldbach_lt_empty {n : ℕ} {lam : K} {P Q F : K[X]}
    (hlam1 : lam ≠ -1) (hP : P.Monic) (hQ : Q.Monic)
    (hdegP : P.natDegree = n) (hdegQ : Q.natDegree = n)
    (heq : P + C lam * Q = F) (hlt : F.natDegree < n) : False := by
  have ⟨hd, _⟩ := eq_deg_goldbach_target hlam1 hP hQ hdegP hdegQ heq
  exact absurd hd (ne_of_lt hlt)

/-- For `λ ≠ -1`, equal-degree Goldbach targets are automatically nonzero. -/
theorem eq_deg_goldbach_ne_zero {n : ℕ} {lam : K} {P Q F : K[X]}
    (hlam1 : lam ≠ -1) (hP : P.Monic) (hQ : Q.Monic)
    (hdegP : P.natDegree = n) (hdegQ : Q.natDegree = n)
    (heq : P + C lam * Q = F) : F ≠ 0 := by
  intro h0
  have ⟨_, hlc⟩ := eq_deg_goldbach_target hlam1 hP hQ hdegP hdegQ heq
  rw [h0, leadingCoeff_zero] at hlc
  exact hlam1 (eq_neg_of_add_eq_zero_right hlc.symm)

/-- Unique `p`-th root scaling in any finite field `K` of characteristic `p`. -/
theorem existsUnique_pth_root [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {lam : K} (_hlam : lam ≠ 0) : ∃! μ : K, μ ^ p = lam⁻¹ := by
  have hinj : Function.Injective (fun x : K => x ^ p) := by
    intro a b hab; dsimp only at hab
    have hsub : (a - b) ^ p = 0 := by rw [sub_pow_char, hab, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hbij : Function.Bijective (fun x : K => x ^ p) :=
    Finite.injective_iff_bijective.mp hinj
  exact hbij.existsUnique lam⁻¹

/-- Explicit Frobenius inverse formula `((λ⁻¹)^(q/p))^p = λ⁻¹` in a finite field of order `q`. -/
theorem explicit_pth_root [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] (lam : K) :
    ((lam⁻¹) ^ (Fintype.card K / p)) ^ p = lam⁻¹ := by
  have hdvd : p ∣ Fintype.card K := by
    have ⟨k, _, hk⟩ := FiniteField.card K p
    rw [hk]; exact dvd_pow_self p k.ne_zero
  rw [← pow_mul, Nat.div_mul_cancel hdvd, FiniteField.pow_card]

/-- Diagonal `P = Q` has zero solutions when `λ = -1` and `F ≠ 0`. -/
theorem eq_deg_diag_twin_empty {P F : K[X]} (hF : F ≠ 0)
    (heq : P + C (-1 : K) * P = F) : False := by
  have : P + C (-1 : K) * P = 0 := by simp
  exact hF (heq.symm.trans this)

/-- Diagonal `P = Q` forces `P = C (1 + λ)⁻¹ * F` when `λ ≠ -1` (at most `1` solution). -/
theorem eq_deg_diag_goldbach_eq {lam : K} {P F : K[X]}
    (hlam1 : lam ≠ -1) (heq : P + C lam * P = F) :
    P = C (1 + lam)⁻¹ * F := by
  have h1lam : 1 + lam ≠ 0 := fun h => hlam1 (eq_neg_of_add_eq_zero_right h)
  have hfac : C (1 + lam) * P = F := by
    rw [map_add, map_one, add_mul, one_mul]; exact heq
  rw [← hfac, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h1lam, map_one, one_mul]

/-- Uniqueness of diagonal solutions `P = Q` when `λ ≠ -1`. -/
theorem eq_deg_diag_goldbach_unique {lam : K} {P₁ P₂ F : K[X]}
    (hlam1 : lam ≠ -1)
    (h1 : P₁ + C lam * P₁ = F) (h2 : P₂ + C lam * P₂ = F) : P₁ = P₂ := by
  rw [eq_deg_diag_goldbach_eq hlam1 h1, eq_deg_diag_goldbach_eq hlam1 h2]

end ChenPos
