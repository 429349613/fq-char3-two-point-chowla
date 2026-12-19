module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace OddTwin.Track4

/-- Algebraic norm step for the degree-k complete Hecke shell, once its
identification with the Satake sum is available. The variable R is a
common bound on the absolute values of the two parameters. -/
theorem satake_sum_bound (k : ℕ) (α β : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hα : ‖α‖ ≤ R) (hβ : ‖β‖ ≤ R) :
    ‖∑ u : Fin (k+1), α^u.val * β^(k-u.val)‖ ≤ (k+1 : ℝ) * R^k := by
  calc
    _ ≤ ∑ u : Fin (k+1), ‖α^u.val * β^(k-u.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (k+1), R^k := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_mul, norm_pow, norm_pow]
      calc
        _ ≤ R^u.val * R^(k-u.val) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_left₀ (norm_nonneg _) hβ _)
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
        _ = R^k := by
          rw [← pow_add, Nat.add_sub_of_le]
          exact Nat.le_of_lt_succ u.isLt
    _ = _ := by simp

/-- With unit-modulus Satake parameters, the usual complete-shell scaling
q^(k/2) costs exactly k+1 multiplicatively. -/
theorem tempered_shell_bound (q : ℝ) (hq : 0 ≤ q) (k : ℕ) (α β : ℂ)
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖(q^((k : ℝ)/2) : ℝ) *
      (∑ u : Fin (k+1), α^u.val * β^(k-u.val))‖ ≤ (k+1 : ℝ)*q^((k : ℝ)/2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq _)]
  have h := satake_sum_bound k α β 1 zero_le_one hα hβ
  simp only [one_pow, mul_one] at h
  rw [mul_comm (k+1 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hq _)

/-- Cancellation of the geometric and arithmetic degree exponents once the
three spectral-to-geometric norms are multiplied. -/
theorem half_degree_budget (i j h e d : ℕ) (hh : i+j+h+e = 2*d) :
    ((i : ℝ)+j)/2 + (h : ℝ)/2 + (e : ℝ)/2 = d := by
  have hcast : (i : ℝ)+j+h+e = 2*d := by exact_mod_cast hh
  linarith

end OddTwin.Track4

#print axioms OddTwin.Track4.satake_sum_bound
#print axioms OddTwin.Track4.tempered_shell_bound
#print axioms OddTwin.Track4.half_degree_budget
