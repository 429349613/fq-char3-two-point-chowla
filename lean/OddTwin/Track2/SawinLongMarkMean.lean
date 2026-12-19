module

public import OddTwin.Track2.SawinCoprimeMobius

@[expose] public section

open Polynomial
open OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark OddTwin.SawinCoprimeMainFactor
open OddTwin.SawinCoprimeMobius
open scoped BigOperators Classical

namespace OddTwin.SawinLongMarkMean

variable {F : Type*} [Field F] [Fintype F]

/-- When the mark is long, the actual row equals its comparison mean. Its
mean, unlike the discrepancy, need not vanish. It is small whenever the
complement retains a positive degree margin. No Acta input is involved. -/
theorem longMark_normalized_actual (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N d : ℕ), d ≤ N →
      ∀ g a : F[X], g.Monic → IsCoprime a g → g.natDegree ≤ d →
      |atResidue F N d g a| / (Fintype.card F : ℝ) ^ (N - g.natDegree) ≤
        B * (Fintype.card F : ℝ) ^ ((d : ℝ) - N + ε * N) := by
  obtain ⟨B,hB,hμ⟩ := coprimeMoebiusSum_subexp (F := F) ε hε
  refine ⟨B,hB,?_⟩
  intro N d hd g a hg ha hgd
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hgn := hgd.trans hd
  have hmean := atResidue_long_mark_eq F N d hd hg ha hgd
  change atResidue F N d g a = q ^ (d - g.natDegree) * coprimeMoebiusSum F (N-d) g at hmean
  rw [hmean, abs_mul, abs_of_nonneg (pow_nonneg hq.le _)]
  have h := hμ N (N-d) g hg (Nat.sub_le _ _) hgn
  calc
    _ ≤ q ^ (d - g.natDegree) * (B * q ^ (ε * N)) / q ^ (N - g.natDegree) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (pow_nonneg hq.le _))
        (pow_nonneg hq.le _)
    _ = B * q ^ ((d : ℝ) - N + ε * N) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub hgd, Nat.cast_sub hgn]
      have he : (d : ℝ) - N + ε * N = ((d : ℝ) - g.natDegree + ε * N) -
          ((N : ℝ) - g.natDegree) := by ring
      conv_rhs => rw [he, Real.rpow_sub hq, Real.rpow_add hq]
      ring

#print axioms longMark_normalized_actual

end OddTwin.SawinLongMarkMean
