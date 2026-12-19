module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

@[expose] public section

namespace OddTwin.Track4

/-- Radial recurrence of the rank-one spherical function at the tempered
edge. The hypothesis encodes q=s², valency q+1, and eigenvalue 2s.
This lemma solves the exact recurrence; it does not assert that a given
automorphic representation is tempered. -/
theorem spherical_edge_formula (s : ℝ) (hs : 1 ≤ s) (ξ : ℕ → ℝ)
    (h0 : ξ 0 = 1) (h1 : (s^2+1)*ξ 1 = 2*s)
    (hr : ∀ n : ℕ, s^2 * ξ (n+2) + ξ n = 2*s*ξ (n+1)) (n : ℕ) :
    ξ n = (1 + (n : ℝ)*((s^2-1)/(s^2+1))) / s^n := by
  let A := (s^2-1)/(s^2+1)
  let u (k : ℕ) := s^k * ξ k
  have hpos : 0 < s := zero_lt_one.trans_le hs
  have hden : 0 < s^2+1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
  have hu0 : u 0 = 1 := by simp [u,h0]
  have hu1 : u 1 = 1+A := by
    dsimp [u,A]
    rw [pow_one]
    field_simp
    linear_combination s * h1
  have hrec (k : ℕ) : u (k+2) + u k = 2*u (k+1) := by
    dsimp [u]
    rw [pow_add s k 2, pow_succ s k]
    linear_combination s^k * hr k
  have hpair : ∀ k : ℕ,
      u k = 1 + (k : ℝ)*A ∧ u (k+1) = 1 + ((k+1 : ℕ) : ℝ)*A := by
    intro k
    induction k with
    | zero => simpa using And.intro hu0 hu1
    | succ k hk =>
      refine ⟨hk.2, ?_⟩
      change u (k+2) = 1 + ((k+1+1 : ℕ) : ℝ)*A
      have hh := hrec k
      rw [hk.1,hk.2] at hh
      push_cast at hh ⊢
      linarith
  apply (eq_div_iff (pow_ne_zero n hpos.ne')).mpr
  rw [mul_comm]
  exact (hpair n).1

/-- Explicit radial decay envelope (1+n)q^{-n/2} from the tempered-edge
recurrence. The comparison with matrix coefficients is separate. -/
theorem spherical_edge_decay (s : ℝ) (hs : 1 ≤ s) (ξ : ℕ → ℝ)
    (h0 : ξ 0 = 1) (h1 : (s^2+1)*ξ 1 = 2*s)
    (hr : ∀ n : ℕ, s^2 * ξ (n+2) + ξ n = 2*s*ξ (n+1)) (n : ℕ) :
    |ξ n| ≤ (1+(n : ℝ)) / s^n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpos : 0 < s := zero_lt_one.trans_le hs
  have hden : 0 < s^2+1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
  have hA0 : 0 ≤ (s^2-1)/(s^2+1) := by
    apply div_nonneg _ hden.le
    nlinarith [sq_nonneg (s-1)]
  have hA1 : (s^2-1)/(s^2+1) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith
  rw [spherical_edge_formula s hs ξ h0 h1 hr n,
    abs_of_nonneg (div_nonneg (add_nonneg zero_le_one (mul_nonneg hn hA0)) (pow_nonneg hpos.le _))]
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hA1 hn) 1)
    (pow_nonneg hpos.le _)

end OddTwin.Track4

#print axioms OddTwin.Track4.spherical_edge_formula
#print axioms OddTwin.Track4.spherical_edge_decay
