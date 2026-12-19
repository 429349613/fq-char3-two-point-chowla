module

public import OddTwin.Track2.SawinCoprimeMobius
public import OddTwin.Track2.SawinTotientCRT
public import OddTwin.Track2.SawinShiftTransport

@[expose] public section

open Polynomial
open OddTwin.Certs OddTwin.Certs.Section5 OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark
open OddTwin.SawinCoprimeMainFactor OddTwin.SawinCoprimeMobius OddTwin.SawinTotientCRT
open OddTwin.SawinShiftTransport

namespace OddTwin.SawinShortMarkPointwise

variable {F : Type*} [Field F] [Fintype F]

/-- Mathematical Acta specialization is the only external premise of this
isolated short-mark progression estimate. It is uniformly pointwise in the
unit class and modulus, not a bound on the final prime-pair relative error. -/
theorem shortMark_pointwise_after_normalization (HActa : ShortMarkProgressionBound F)
    {M : ℝ} (hM : M < Real.log (Fintype.card F : ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (N m d : ℕ), 2 ≤ m → m < N → d < m →
      ∀ (g a : F[X]), g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
      1 / 3 ≤ 1 - (m : ℝ) / (N : ℝ) →
      sawinPsi ((d : ℝ) / (N : ℝ)) (1 - (m : ℝ) / (N : ℝ)) ≤ M →
      |atResidue F N d g a| / (Fintype.card F : ℝ) ^ (N - m : ℕ) ≤
        2 * (1 + 2 * (N : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
          Real.exp (-(Real.log (Fintype.card F : ℝ) - M) / 6 * (N : ℝ)) +
        A * (Fintype.card F : ℝ) ^ (-(N : ℝ) / 4) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨B, hB, hμ⟩ := coprimeMoebiusSum_subexp (F := F) (1 / 24) (by norm_num)
  obtain ⟨C, hC, hφ⟩ := inv_totient_subexp (F := F) (1 / 24) (by norm_num)
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro N m d hm hmN hdm g a hg hsq hdeg ha hv hψ
  have hActaFull := (markProgressionBound_iff_short (F := F)).mpr HActa
  have hres := normalized_of_markProgressionBound F hActaFull hm hmN.le
    (hdm.le.trans hmN.le) hg hsq hdeg ha
  have hdecay := (hres.trans
    (normalized_decay_of_threshold hq hM hm hmN hdm.le hv hψ))
  have hmu := hμ N (N - d) g hg (Nat.sub_le _ _) (by omega)
  have hphi := hφ N g hg (by omega)
  rw [hdeg] at hphi
  have hmean := normalized_coprime_main_bound F N m d (by omega) g hB.le hmu hphi
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hm_le : (m : ℝ) ≤ 2 * N / 3 := by
    have hh : (m : ℝ) / N ≤ 2 / 3 := by linarith
    have ht := (div_le_iff₀ hn).mp hh
    linarith
  have hd_le : (d : ℝ) ≤ 2 * N / 3 := (Nat.cast_le.mpr hdm.le).trans hm_le
  have hnat : (↑(N - m) : ℝ) = (N : ℝ) - m := Nat.cast_sub hmN.le
  have hmean' :
      |sumCoprime F N d g / (totient F m g : ℝ)| / q ^ (N - m : ℕ) ≤
        (B * C) * q ^ (-(N : ℝ) / 4) := by
    have hfirst := div_le_div_of_nonneg_right hmean (by positivity : (0 : ℝ) ≤ q ^ (N - m : ℕ))
    apply hfirst.trans
    rw [← Real.rpow_natCast, mul_div_assoc, ← Real.rpow_sub hq0, hnat]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hC.le)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith
  have heq : atResidue F N d g a =
      discrepancy F N m d g a + sumCoprime F N d g / (totient F m g : ℝ) := by
    unfold discrepancy
    ring
  calc
    _ ≤ (|discrepancy F N m d g a| + |sumCoprime F N d g / (totient F m g : ℝ)|) /
        q ^ (N - m : ℕ) := by
      rw [heq]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = |discrepancy F N m d g a| / q ^ (N - m : ℕ) +
        |sumCoprime F N d g / (totient F m g : ℝ)| / q ^ (N - m : ℕ) := add_div _ _ _
    _ ≤ _ := add_le_add hdecay hmean'

#print axioms shortMark_pointwise_after_normalization

end OddTwin.SawinShortMarkPointwise
