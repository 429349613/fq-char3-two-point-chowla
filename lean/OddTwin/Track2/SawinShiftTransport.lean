module

public import OddTwin.Certs.Section5LargeOddAssembly
public import OddTwin.Track2.SawinResidualBudget
public import OddTwin.Track2.SawinEntropyThickening
import Mathlib.Tactic.GCongr

@[expose] public section

open Metric OddTwin.Certs OddTwin.Certs.Section5
open OddTwin.SawinEntropyThickening OddTwin.SawinResidualBudget

namespace OddTwin.SawinShiftTransport

/-- In a true thickened region it suffices to have two scalar bounds: the free
degree ratio is at least 1/3, and the entropy is bounded strictly below log q. -/
theorem normalized_decay_of_threshold {q M : ℝ} (hq : 1 < q) (hM : M < Real.log q)
    {n m d : ℕ} (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m)
    (hv : 1 / 3 ≤ 1 - (m : ℝ) / n)
    (hψ : sawinPsi ((d : ℝ) / n) (1 - (m : ℝ) / n) ≤ M) :
    sawinNormalizedError q n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
        Real.exp (-(Real.log q - M) / 6 * (n : ℝ)) := by
  refine (sawinNormalizedError_le_exp_psi hq hm hmn hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h1 : (n : ℝ) / 6 ≤ (n : ℝ) * (1 - (m : ℝ) / n) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv hn]
  have h2 : Real.log q - M ≤ Real.log q - sawinPsi ((d : ℝ) / n) (1 - (m : ℝ) / n) :=
    sub_le_sub_left hψ _
  have hp := mul_le_mul h1 h2 (sub_nonneg.mpr hM.le)
    (le_trans (by positivity : 0 ≤ (n : ℝ) / 6) h1)
  linarith

/-- Translate the normalized degree bounds to the sup-metric neighborhood. -/
theorem mem_thickening_of_small_shift
    (S : Set (ℝ × ℝ)) {n m d n' m' d' τ δ : ℝ}
    (hR : (d / n, 1 - m / n) ∈ S) (hn : 0 < n) (hn' : n / 2 ≤ n')
    (hτ : 0 ≤ τ) (hδ : 4 * τ < δ) (hd : |d| ≤ n) (hm : |m| ≤ n)
    (hnshift : |n' - n| ≤ τ * n) (hmshift : |m' - m| ≤ τ * n) (hdshift : |d' - d| ≤ τ * n) :
    (d' / n', 1 - m' / n') ∈ Metric.thickening δ S := by
  have ⟨h₁, h₂⟩ := coordinate_perturbation hn hn' hτ hd hm hnshift hmshift hdshift
  apply Metric.mem_thickening_iff.mpr
  refine ⟨_, hR, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa only [Real.dist_eq] using h₁.trans_lt hδ,
    by simpa only [Real.dist_eq] using h₂.trans_lt hδ⟩

/-- Mark progression errors decay uniformly on the neighborhood of the exact
large odd residual set. This packages entropy/normalization only: the raw
progression estimate and arithmetic transport are still inputs. -/
theorem large_normalized_decay_on_thickening {q : ℝ} (hq : 1087 ≤ q) :
    ∃ (δ γ : ℝ), 0 < δ ∧ 0 < γ ∧ ∀ (n m d : ℕ),
      2 ≤ m → m < n → d ≤ m →
      ((d : ℝ) / n, 1 - (m : ℝ) / n) ∈
        Metric.thickening δ {x : ℝ × ℝ | entropyResidualLarge x.1 x.2} →
      sawinNormalizedError q n m d ≤
        2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * Real.exp (-γ * (n : ℝ)) := by
  obtain ⟨δ, M, hδ, hM, hth⟩ := large_margin_thickens
  have hq1 : 1 < q := by linarith
  have hMq : M < Real.log q := hM.trans_le (Real.log_le_log (by norm_num) hq)
  refine ⟨δ, (Real.log q - M) / 6, hδ, by positivity, ?_⟩
  intro n m d hm hmn hd hmem
  obtain ⟨hv, -, hψ⟩ := hth _ hmem
  simpa only [neg_div] using normalized_decay_of_threshold hq1 hMq hm hmn hd hv.le hψ.le

theorem five_normalized_decay_on_thickening :
    ∃ (δ γ : ℝ), 0 < δ ∧ 0 < γ ∧ ∀ (n m d : ℕ),
      2 ≤ m → m < n → d ≤ m →
      ((d : ℝ) / n, 1 - (m : ℝ) / n) ∈
        Metric.thickening δ {x : ℝ × ℝ | entropyResidualFive x.1 x.2} →
      sawinNormalizedError 625 n m d ≤
        2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) * Real.exp (-γ * (n : ℝ)) := by
  obtain ⟨δ, M, hδ, hM, hth⟩ := five_margin_thickens
  refine ⟨δ, (Real.log 625 - M) / 6, hδ, by positivity, ?_⟩
  intro n m d hm hmn hd hmem
  obtain ⟨hv, -, hψ⟩ := hth _ hmem
  simpa only [neg_div] using normalized_decay_of_threshold
    (by norm_num : (1 : ℝ) < 625) hM hm hmn hd hv.le hψ.le

#print axioms normalized_decay_of_threshold
#print axioms mem_thickening_of_small_shift
#print axioms large_normalized_decay_on_thickening
#print axioms five_normalized_decay_on_thickening

end OddTwin.SawinShiftTransport
