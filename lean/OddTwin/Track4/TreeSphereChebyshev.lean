module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.Linarith

@[expose] public section

open Polynomial Polynomial.Chebyshev
open scoped ContinuousFunctionalCalculus

namespace OddTwin.Track4

/-- The degree-one and degree-two initialization distinguish the distance
sphere polynomial from the radial spherical recurrence. -/
noncomputable def spherePolynomial (q : ℝ) (n : ℤ) : ℝ[X] :=
  U ℝ n - C q⁻¹ * U ℝ (n-2)

theorem spherePolynomial_one (q : ℝ) : spherePolynomial q 1 = 2*X := by
  simp [spherePolynomial]

theorem spherePolynomial_two (q : ℝ) :
    spherePolynomial q 2 = 2*X*(2*X) - 1 - C q⁻¹ := by
  rw [spherePolynomial]
  norm_num [U_two]
  ring

/-- The normalized distance polynomial obeys the Chebyshev recurrence. -/
theorem spherePolynomial_recurrence (q : ℝ) (n : ℤ) :
    spherePolynomial q (n+2) = 2*X*spherePolynomial q (n+1) - spherePolynomial q n := by
  simp only [spherePolynomial]
  rw [show n+2-2 = n by omega, show n+1-2 = n-1 by omega, U_add_two ℝ n]
  have h := U_add_two ℝ (n-2)
  rw [show n-2+2 = n by omega, show n-2+1 = n-1 by omega] at h
  rw [h]
  ring

/-- Uniform interval bound for U_n. It follows from U_(n+2)=2T_(n+2)+U_n
rather than from division by sin θ, so the endpoints need no exceptions. -/
theorem chebyshevU_eval_bound (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(U ℝ (n : ℤ)).eval x| ≤ (n : ℝ)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h : (2 : ℝ)*|x| ≤ 1+1 := by linarith
    simpa only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] using h
  | more n ih₁ _ =>
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [U_eq_two_mul_T_add_U ℝ (n : ℤ), eval_add, eval_mul, eval_ofNat]
    calc
      _ ≤ |2 * (T ℝ ((n : ℤ)+2)).eval x| + |(U ℝ (n : ℤ)).eval x| := abs_add_le _ _
      _ ≤ 2 + ((n : ℝ)+1) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        exact add_le_add
          (by linarith [abs_eval_T_real_le_one ((n : ℤ)+2) hx])
          ih₁
      _ = _ := by ring

/-- For radii at least two, the normalized sphere-polynomial scalar envelope. -/
theorem spherePolynomial_eval_bound (q : ℝ) (hq : 0 < q) (n : ℕ)
    {x : ℝ} (hx : |x| ≤ 1) :
    |(spherePolynomial q ((n:ℤ)+2)).eval x| ≤
      (n : ℝ)+3 + q⁻¹*((n : ℝ)+1) := by
  rw [spherePolynomial, show (n : ℤ)+2-2 = n by omega, eval_sub, eval_mul, eval_C]
  calc
    _ ≤ |(U ℝ ((n : ℤ)+2)).eval x| + |q⁻¹ * (U ℝ (n : ℤ)).eval x| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
      apply add_le_add
      · have h := chebyshevU_eval_bound (n+2) hx
        push_cast at h
        linarith
      · exact mul_le_mul_of_nonneg_left (chebyshevU_eval_bound n hx) (inv_nonneg.mpr hq.le)

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Operator norm via real isometric functional calculus, conditional on
the normalized adjacency spectrum lying in [-1,1]. This does not assert
that an arithmetic operator has that spectrum. -/
theorem sphere_polynomial_cfc_bound (q : ℝ) (hq : 0 < q) (n : ℕ) (a : A)
    (hspec : ∀ x ∈ spectrum ℝ a, |x| ≤ 1) :
    ‖cfc (fun x : ℝ => (spherePolynomial q ((n:ℤ)+2)).eval x) a‖ ≤
      (n : ℝ)+3 + q⁻¹*((n : ℝ)+1) := by
  apply norm_cfc_le (by positivity)
  intro x hx
  rw [Real.norm_eq_abs]
  exact spherePolynomial_eval_bound q hq n (hspec x hx)

/-- In a real isometric functional calculus the abstract selfadjoint
normalized adjacency can be supplied as a contraction. The resulting
scaled norm is the distance-(n+2) tree estimate, once the geometric
sphere has been identified with this polynomial. -/
theorem scaled_sphere_polynomial_bound (s : ℝ) (hs : 0 < s) (n : ℕ)
    (a : A) (ha : IsSelfAdjoint a) (hnorm : ‖a‖ ≤ 1) :
    ‖s^(n+2) • aeval a (spherePolynomial (s^2) ((n:ℤ)+2))‖ ≤
      s^(n+2) * ((n : ℝ)+3 + (s^2)⁻¹*((n : ℝ)+1)) := by
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ a) : |x| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (IsometricContinuousFunctionalCalculus.norm_spectrum_le a hx ha).trans hnorm
  rw [← cfc_polynomial _ a ha]
  refine (norm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.le _)]
  exact mul_le_mul_of_nonneg_left
    (sphere_polynomial_cfc_bound _ (pow_pos hs _) n a hspec) (pow_nonneg hs.le _)

end OddTwin.Track4

#print axioms OddTwin.Track4.spherePolynomial_recurrence
#print axioms OddTwin.Track4.chebyshevU_eval_bound
#print axioms OddTwin.Track4.sphere_polynomial_cfc_bound

#print axioms OddTwin.Track4.scaled_sphere_polynomial_bound
