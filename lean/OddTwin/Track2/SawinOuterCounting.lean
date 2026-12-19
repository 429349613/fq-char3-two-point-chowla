module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace OddTwin.SawinOuterCounting

/-- At fixed shorter sieve tuple, outer enumeration of the monic cofactors of
degree a is absorbed by m = a + w and the original q^n normalization. -/
theorem absorb_outer_cofactors {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (z : ι → E) {q B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (n N a w : ℕ) (hN : N ≤ n) (hm : a + w ≤ N)
    (hc : (s.card : ℝ) ≤ q ^ a)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ q ^ (N - (a + w)) * B) :
    ‖∑ i ∈ s, z i‖ / q ^ n ≤ B := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  apply (div_le_iff₀ (pow_pos hq0 n)).2
  calc
    _ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, q ^ (N - (a + w)) * B := Finset.sum_le_sum hz
    _ = (s.card : ℝ) * (q ^ (N - (a + w)) * B) := by simp [nsmul_eq_mul]
    _ ≤ q ^ a * (q ^ (N - (a + w)) * B) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hq0.le _) hB)
    _ = q ^ (a + (N - (a + w))) * B := by rw [pow_add]; ring
    _ ≤ q ^ n * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) hB
    _ = B * q ^ n := mul_comm _ _

#print axioms absorb_outer_cofactors

end OddTwin.SawinOuterCounting
