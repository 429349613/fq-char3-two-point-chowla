import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Power-Series Truncated Inverse & Product Derivative Helpers (Author: nap)
Elementary algebraic lemmas in `ℂ⟦X⟧` supporting `PowerSeriesLogDeriv`.
-/

open scoped BigOperators PowerSeries Classical
open PowerSeries

namespace ASGauss

noncomputable section

lemma coeff_mul_congr_le {u v w : ℂ⟦X⟧} {N : ℕ}
    (h : ∀ m ≤ N, coeff m u = coeff m v) :
    ∀ m ≤ N, coeff m (u * w) = coeff m (v * w) := fun m hm => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun q hq => by
    rw [h q.1 (by have := Finset.mem_antidiagonal.mp hq; omega)]

lemma coeff_X_mul_deriv (f : ℂ⟦X⟧) (m : ℕ) :
    coeff m (X * d⁄dX f) = (m : ℂ) * coeff m f := by
  cases m with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma geom_mul_one_sub (α : ℂ) (d N : ℕ) (hd : 1 ≤ d) :
    ∀ m ≤ N, coeff m ((1 - C α * X ^ d) *
        ∑ k ∈ Finset.range (N + 1), C (α ^ k) * X ^ (k * d)) = coeff m 1 := by
  intro m hm
  have htele : ∀ r : ℕ, (1 - C α * X ^ d) * ∑ k ∈ Finset.range r, C (α ^ k) * X ^ (k * d) =
      1 - C (α ^ r) * X ^ (r * d) := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        show (1 - C α * X ^ d) * (C (α ^ r) * X ^ (r * d)) =
          C (α ^ r) * X ^ (r * d) - C (α ^ (r + 1)) * X ^ ((r + 1) * d) by
          rw [show (r + 1) * d = r * d + d by ring, pow_succ', map_mul, pow_add]; ring]
      ring
  rw [htele (N + 1), map_sub]
  have hlt : m < (N + 1) * d := by nlinarith
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero]

lemma coeff_trunc_inv_unique {a b c : ℂ⟦X⟧} {N : ℕ}
    (hab : ∀ m ≤ N, coeff m (a * b) = coeff m 1)
    (hac : ∀ m ≤ N, coeff m (a * c) = coeff m 1) :
    ∀ m ≤ N, coeff m b = coeff m c := fun m hm => by
  have h1 : coeff m (c * (a * b)) = coeff m c := by
    rw [mul_comm c, coeff_mul_congr_le hab m hm, one_mul]
  have h2 : coeff m (b * (a * c)) = coeff m b := by
    rw [mul_comm b, coeff_mul_congr_le hac m hm, one_mul]
  rw [← h2, ← h1]; congr 1; ring

lemma deriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) :
    d⁄dX (∏ i ∈ s, f i) = ∑ i ∈ s, d⁄dX (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (by rwa [h])
      have hna : a ∉ s.erase i := fun hm => ha (Finset.mem_of_mem_erase hm)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hna]; ring

end

end ASGauss
