module
public import OddTwin.Core.Prop69TernaryQuarticFirstMoment

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.Prop69PositiveMarkKummerEtale
namespace OddTwin.Prop69TernaryQuarticTransform

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

/-- Characteristic-three summed-mark cancellation, without Hasse or a
cohomological trace comparison. -/
theorem correlation_quadratic_bound :
    |∑ k : K, secondCorrelation k * firstCorrelation k| ≤ 7*(Fintype.card K : ℤ)^2 := by
  classical
  let _ : Algebra (ZMod 3) K := ZMod.algebra K 3
  let q : ℤ := Fintype.card K
  let S := ∑ k : K, secondCorrelation k * firstCorrelation k
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℤ) Finset.univ
    (fun k : K => secondCorrelation k) (fun k : K => firstCorrelation k)
  have hm := mul_le_mul (secondCorrelation_moment_bound (K := K))
    (firstCorrelation_moment_bound (K := K))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (show 0 ≤ 3*q^2 by positivity)
  have hS : S^2 ≤ 48*q^4 := by nlinarith [hc.trans hm]
  change |S| ≤ 7*q^2
  by_contra! h
  have hp : 0 < (|S|-7*q^2)*(|S|+7*q^2) := by
    exact mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt (by positivity) h) (by positivity))
  nlinarith [sq_abs S,show (0:ℤ) ≤ q^4 by positivity]

/-- Absolute discrepancy of the literal affine cover and base over any
finite field of characteristic three, of order q². -/
theorem cover_minus_base_quadratic_bound :
    |(Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ)| ≤
      10*(Fintype.card K : ℤ)^2 := by
  let q : ℤ := Fintype.card K
  have hq : (0:ℤ)<q := by positivity
  have hqq : q ≤ q^2 := by nlinarith [mul_nonneg hq.le (show 0 ≤ q-1 by omega)]
  rw [cover_minus_base_main_plus_correlation]
  calc
    _ ≤ |2*q^2+q| + |∑ k : K, secondCorrelation k * firstCorrelation k| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0 ≤ 2*q^2+q by positivity)]
      linarith [correlation_quadratic_bound (K := K)]

end OddTwin.Prop69TernaryQuarticTransform
