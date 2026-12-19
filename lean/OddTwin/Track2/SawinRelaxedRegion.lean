module

public import OddTwin.Track2.SawinEntropyThickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open OddTwin.Certs
open Metric

namespace OddTwin.SawinRelaxedRegion

/-- All five defining affine inequalities of the exact large residual region
are relaxed by delta, inside the unit degree box. -/
def largeRelaxed (δ u v : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
  1 / 3 - δ ≤ u ∧ u ≤ v + δ ∧ v ≤ 4 * u - 1 + δ ∧
  5 * v + 2 * u ≤ 3 + δ ∧ 3 / 8 - δ ≤ v

/-- The analogous relaxed residual set for the characteristic-five wedge. -/
def fiveRelaxed (δ u v : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
  1 / 3 - δ ≤ u ∧ u ≤ v + δ ∧ v ≤ 4 * u - 1 + δ ∧
  5 * v + 2 * u ≤ 3 + δ ∧ 1 - δ ≤ 5 * v - 3 * u

private def mix (δ x a : ℝ) : ℝ := (1 - 100 * δ) * x + 100 * δ * a

private theorem mix_le {δ x a b : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hx : x ≤ b + δ) (ha : a ≤ b - 1 / 100) :
    mix δ x a ≤ b := by
  have h1 : 0 ≤ 1 - 100 * δ := by linarith
  have h2 : 0 ≤ 100 * δ := by positivity
  unfold mix
  calc
    _ ≤ (1 - 100 * δ) * (b + δ) + 100 * δ * (b - 1 / 100) :=
      add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left ha h2)
    _ = b - 100 * δ ^ 2 := by ring
    _ ≤ b := sub_le_self _ (by positivity)

private theorem mix_dist {δ x a : ℝ} (hδ : 0 ≤ δ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    dist x (mix δ x a) ≤ 100 * δ := by
  have he : x - mix δ x a = 100 * δ * (x - a) := by unfold mix; ring
  rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 100 * δ)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |x - a| ≤ 1)
    (by positivity : 0 ≤ 100 * δ)

private theorem mix_residual_base {δ u v a b : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hu : 1 / 3 - δ ≤ u) (huv : u ≤ v + δ) (hside : v ≤ 4 * u - 1 + δ)
    (hg : 5 * v + 2 * u ≤ 3 + δ) (ha : 1 / 3 + 1 / 100 ≤ a)
    (hab : a + 1 / 100 ≤ b) (hside' : b ≤ 4 * a - 1 - 1 / 100)
    (hg' : 5 * b + 2 * a ≤ 3 - 1 / 100) :
    entropyResidual (mix δ u a) (mix δ v b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have H := mix_le (b := -(1 / 3 : ℝ)) hδ hδ1 (x := -u) (a := -a)
      (by linarith) (by linarith)
    unfold mix at H ⊢
    nlinarith
  · have H := mix_le (b := 0) hδ hδ1 (x := u - v) (a := a - b)
      (by linarith) (by linarith)
    unfold mix at H ⊢
    nlinarith
  · have H := mix_le (b := -1) hδ hδ1 (x := v - 4 * u) (a := b - 4 * a)
      (by linarith) (by linarith)
    unfold mix at H ⊢
    nlinarith
  · have H := mix_le (b := 3) hδ hδ1 (x := 5 * v + 2 * u) (a := 5 * b + 2 * a)
      hg hg'
    unfold mix at H ⊢
    nlinarith

/-- Constructive bound for the relaxed linear strip transport, using a rational
strict interior point. Every surviving cell moves by at most 100*delta. -/
theorem large_relaxed_mem_thickening {δ u v r : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hr : 100 * δ < r) (h : largeRelaxed δ u v) :
    (u, v) ∈ Metric.thickening r {x : ℝ × ℝ | entropyResidualLarge x.1 x.2} := by
  rcases h with ⟨hu0, hu1, hv0, hv1, hu, huv, hs, hg, hlast⟩
  let a : ℝ := 3 / 8
  let b : ℝ := 2 / 5
  refine Metric.mem_thickening_iff.mpr ⟨(mix δ u a, mix δ v b), ?_, ?_⟩
  · change entropyResidualLarge (mix δ u a) (mix δ v b)
    refine ⟨mix_residual_base hδ hδ1 hu huv hs hg
      (by norm_num [a]) (by norm_num [a, b]) (by norm_num [a, b]) (by norm_num [a, b]), ?_⟩
    have H := mix_le (b := -(3 / 8 : ℝ)) hδ hδ1 (x := -v) (a := -b)
      (by linarith) (by norm_num [b])
    unfold mix at H ⊢
    nlinarith
  · rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mix_dist hδ hu0 hu1 (by norm_num [a]) (by norm_num [a])).trans_lt hr,
      (mix_dist hδ hv0 hv1 (by norm_num [b]) (by norm_num [b])).trans_lt hr⟩

theorem five_relaxed_mem_thickening {δ u v r : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hr : 100 * δ < r) (h : fiveRelaxed δ u v) :
    (u, v) ∈ Metric.thickening r {x : ℝ × ℝ | entropyResidualFive x.1 x.2} := by
  rcases h with ⟨hu0, hu1, hv0, hv1, hu, huv, hs, hg, hlast⟩
  let a : ℝ := 3 / 8
  let b : ℝ := 7 / 16
  refine Metric.mem_thickening_iff.mpr ⟨(mix δ u a, mix δ v b), ?_, ?_⟩
  · change entropyResidualFive (mix δ u a) (mix δ v b)
    refine ⟨mix_residual_base hδ hδ1 hu huv hs hg
      (by norm_num [a]) (by norm_num [a, b]) (by norm_num [a, b]) (by norm_num [a, b]), ?_⟩
    have H := mix_le (b := -1) hδ hδ1 (x := 3 * u - 5 * v) (a := 3 * a - 5 * b)
      (by linarith) (by norm_num [a, b])
    unfold mix at H ⊢
    nlinarith
  · rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mix_dist hδ hu0 hu1 (by norm_num [a]) (by norm_num [a])).trans_lt hr,
      (mix_dist hδ hv0 hv1 (by norm_num [b]) (by norm_num [b])).trans_lt hr⟩

#print axioms large_relaxed_mem_thickening
#print axioms five_relaxed_mem_thickening

end OddTwin.SawinRelaxedRegion
