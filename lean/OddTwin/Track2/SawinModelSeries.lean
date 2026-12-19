module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open scoped PowerSeries
open PowerSeries

namespace OddTwin.SawinModelSeries

/-- The integral of 1+X+⋯+X^(y−1), with zero constant coefficient. -/
noncomputable def smallLog (y : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range y, C (((i+1 : ℕ) : ℚ)⁻¹) * X^(i+1)

/-- Exp(Σ_{1≤j≤y} X^j/j), entirely formal over ℚ. -/
noncomputable def smallCycles (y : ℕ) : PowerSeries ℚ := (exp ℚ).subst (smallLog y)

/-- Its signed rough-comparison series (large cycle sign −1). -/
noncomputable def signedRough (y : ℕ) : PowerSeries ℚ := (1-X) * smallCycles y

theorem derivative_smallLog (y : ℕ) :
    d⁄dX (smallLog y) = ∑ i ∈ Finset.range y, (X : PowerSeries ℚ)^i := by
  rw [smallLog, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow]
  have h : ((i+1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [inv_mul_cancel₀ h, map_one, one_mul, Nat.add_sub_cancel]

theorem derivative_smallCycles (y : ℕ) :
    d⁄dX (smallCycles y) = smallCycles y * ∑ i ∈ Finset.range y, (X : PowerSeries ℚ)^i := by
  have hsub : HasSubst (smallLog y) :=
    HasSubst.of_constantCoeff_zero' (by simp [smallLog])
  unfold smallCycles
  rw [derivative_subst hsub, derivative_exp, derivative_smallLog]

theorem derivative_signedRough (y : ℕ) :
    d⁄dX (signedRough y) = -(X^y * smallCycles y) := by
  unfold signedRough
  rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, derivative_smallCycles]
  simp only [smul_eq_mul]
  calc
    _ = smallCycles y * ((∑ i ∈ Finset.range y, (X : PowerSeries ℚ)^i) * (1-X) - 1) := by ring
    _ = _ := by rw [geom_sum_mul_neg]; ring

/-- Exact signed-model recurrence, including the small-degree zero branch.
No analytic convergence, geometry, or shift parameter occurs. -/
theorem signedRough_recurrence (y k : ℕ) :
    coeff (k+1) (signedRough y) * (k+1 : ℚ) =
      -(if y ≤ k then coeff (k-y) (smallCycles y) else 0) := by
  rw [← coeff_derivative, derivative_signedRough, map_neg, coeff_X_pow_mul']

theorem smallCycles_constantCoeff (y : ℕ) : constantCoeff (smallCycles y) = 1 := by
  unfold smallCycles
  have hz : (smallLog y).constantCoeff = 0 := by simp [smallLog]
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hz, constantCoeff_exp, map_one]

/-- Local binomial splitting in the exact random-partition comparison
weight: choosing a out of m labels of degree j separates the two
factorial denominators. The chosen and complementary signs/weights can
then be supplied independently. -/
theorem split_type_weight (j m a : ℕ) (hj : 0 < j) (ha : a ≤ m) :
    (m.choose a : ℚ) / ((j : ℚ)^m * m.factorial) =
      1/((j : ℚ)^a * a.factorial) * (1/((j : ℚ)^(m-a) * (m-a).factorial)) := by
  have hm : (m.choose a : ℚ)*a.factorial*(m-a).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hj0 : (j : ℚ) ≠ 0 := by positivity
  have ha0 : (a.factorial : ℚ) ≠ 0 := by positivity
  have hb0 : ((m-a).factorial : ℚ) ≠ 0 := by positivity
  have hc0 : (m.choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos ha).ne'
  have hp : (j : ℚ)^m = (j : ℚ)^a * (j : ℚ)^(m-a) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [hp, ← hm]
  field_simp [hj0,ha0,hb0,hc0]

#print axioms split_type_weight
#print axioms derivative_smallCycles
#print axioms signedRough_recurrence
#print axioms smallCycles_constantCoeff

end OddTwin.SawinModelSeries
