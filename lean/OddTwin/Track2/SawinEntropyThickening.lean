module

public import OddTwin.Certs.SawinEntropyCert
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FunProp

@[expose] public section

open Set Metric Filter OddTwin.Certs
open scoped Topology

namespace OddTwin.SawinEntropyThickening

theorem isClosed_residual : IsClosed {x : ℝ × ℝ | entropyResidual x.1 x.2} := by
  change IsClosed ({x : ℝ × ℝ | 1 / 3 ≤ x.1} ∩
    ({x : ℝ × ℝ | x.1 ≤ x.2} ∩
      ({x : ℝ × ℝ | x.2 ≤ 4 * x.1 - 1} ∩
        {x : ℝ × ℝ | x.2 ≤ (3 - 2 * x.1) / 5})))
  have h1 : Continuous fun x : ℝ × ℝ => 4 * x.1 - 1 := by fun_prop
  have h2 : Continuous fun x : ℝ × ℝ => (3 - 2 * x.1) / 5 := by fun_prop
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      ((isClosed_le continuous_snd h1).inter (isClosed_le continuous_snd h2)))

theorem residual_bounds {u v : ℝ} (h : entropyResidual u v) :
    0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v < 1 / 2 := by
  rcases h with ⟨hu, huv, hu2, hv⟩
  have dummy : v ≤ 5 / 11 := by linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem compact_large : IsCompact {x : ℝ × ℝ | entropyResidualLarge x.1 x.2} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · exact isClosed_residual.inter (isClosed_le continuous_const continuous_snd)
  · intro ⟨u, v⟩ h
    have b := residual_bounds h.1
    exact ⟨⟨b.1, b.2.1⟩, ⟨b.2.2.1, by linarith [b.2.2.2]⟩⟩

theorem compact_five : IsCompact {x : ℝ × ℝ | entropyResidualFive x.1 x.2} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · have hf : Continuous fun x : ℝ × ℝ => 5 * x.2 - 3 * x.1 := by fun_prop
    exact isClosed_residual.inter (isClosed_le continuous_const hf)
  · intro ⟨u, v⟩ h
    have b := residual_bounds h.1
    exact ⟨⟨b.1, b.2.1⟩, ⟨b.2.2.1, by linarith [b.2.2.2]⟩⟩

theorem continuousAt_psi (x : ℝ × ℝ) (h1 : 1 / 3 < x.2) (h2 : x.2 < 1 / 2) :
    ContinuousAt (fun y : ℝ × ℝ => sawinPsi y.1 y.2) x := by
  have h0 : x.2 ≠ 0 := by linarith
  have h1' : 1 - x.2 ≠ 0 := by linarith
  have h2' : 2 - x.2 ≠ 0 := by linarith
  unfold sawinPsi
  exact (continuousAt_const.div continuous_snd.continuousAt h0).mul
    (((continuousAt_const.sub continuous_snd.continuousAt).mul
      (Real.binEntropy_continuous.continuousAt.comp
        (continuous_fst.continuousAt.div
          (continuousAt_const.sub continuous_snd.continuousAt) h1'))).add
      ((continuousAt_const.sub continuous_snd.continuousAt).mul
        (Real.binEntropy_continuous.continuousAt.comp
          ((continuousAt_const.sub (continuousAt_const.mul continuous_snd.continuousAt)).div
            (continuousAt_const.sub continuous_snd.continuousAt) h2'))))

theorem strict_margin_on_neighborhood (S : Set (ℝ × ℝ)) (hS : IsCompact S) {M : ℝ}
    (h : ∀ x ∈ S, 1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.thickening δ S,
      1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M := by
  let U := {x : ℝ × ℝ | 1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change 1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M at hx
    have e1 := continuousAt_const.eventually_lt continuous_snd.continuousAt hx.1
    have e2 := continuous_snd.continuousAt.eventually_lt continuousAt_const hx.2.1
    have e3 := (continuousAt_psi x hx.1 hx.2.1).eventually_lt continuousAt_const hx.2.2
    filter_upwards [e1, e2, e3] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, hy3⟩
  exact hS.exists_thickening_subset_open hU h

private theorem psi_le_large_max {u v : ℝ} (h : entropyResidualLarge u v) :
    sawinPsi u v ≤ sawinPsi (11 / 32) (3 / 8) := by
  by_cases hu : u = 11 / 32
  · by_cases hv : v = 3 / 8
    · rw [hu, hv]
    · exact (Real.exp_lt_exp.mp
        (sawin_entropy_large_maximum.2.2 u v h (Or.inr hv))).le
  · exact (Real.exp_lt_exp.mp
      (sawin_entropy_large_maximum.2.2 u v h (Or.inl hu))).le

private theorem psi_le_five_max {u v : ℝ} (h : entropyResidualFive u v) :
    sawinPsi u v ≤ sawinPsi (6 / 17) (7 / 17) := by
  by_cases hu : u = 6 / 17
  · by_cases hv : v = 7 / 17
    · rw [hu, hv]
    · exact (Real.exp_lt_exp.mp
        (sawin_entropy_five_maximum.2.2 u v h (Or.inr hv))).le
  · exact (Real.exp_lt_exp.mp
      (sawin_entropy_five_maximum.2.2 u v h (Or.inl hu))).le

theorem large_margin_thickens :
    ∃ (δ M : ℝ), 0 < δ ∧ M < Real.log 1087 ∧
      ∀ x ∈ Metric.thickening δ {x : ℝ × ℝ | entropyResidualLarge x.1 x.2},
        1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M := by
  let M := (sawinPsi (11 / 32) (3 / 8) + Real.log 1087) / 2
  have hp : sawinPsi (11 / 32) (3 / 8) < Real.log 1087 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_large_maximum.2.1
  obtain ⟨δ, hδ, hh⟩ := strict_margin_on_neighborhood _ compact_large (M := M) (by
    intro x hx
    change entropyResidualLarge x.1 x.2 at hx
    exact ⟨by linarith [hx.2], (residual_bounds hx.1).2.2.2,
      (psi_le_large_max hx).trans_lt (by dsimp [M]; linarith)⟩)
  exact ⟨δ, M, hδ, by dsimp [M]; linarith, hh⟩

theorem five_margin_thickens :
    ∃ (δ M : ℝ), 0 < δ ∧ M < Real.log 625 ∧
      ∀ x ∈ Metric.thickening δ {x : ℝ × ℝ | entropyResidualFive x.1 x.2},
        1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M := by
  let M := (sawinPsi (6 / 17) (7 / 17) + Real.log 625) / 2
  have hp : sawinPsi (6 / 17) (7 / 17) < Real.log 625 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_five_maximum.2.1
  obtain ⟨δ, hδ, hh⟩ := strict_margin_on_neighborhood _ compact_five (M := M) (by
    intro x hx
    change entropyResidualFive x.1 x.2 at hx
    exact ⟨by linarith [hx.2, hx.1.1], (residual_bounds hx.1).2.2.2,
      (psi_le_five_max hx).trans_lt (by dsimp [M]; linarith)⟩)
  exact ⟨δ, M, hδ, by dsimp [M]; linarith, hh⟩

#print axioms large_margin_thickens
#print axioms five_margin_thickens

end OddTwin.SawinEntropyThickening
