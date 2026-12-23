module

public import OddTwin.Core.Basic
public import OddTwin.Core.MainTheoremAssembly
public import OddTwin.Certs.SawinEntropyCert
public import OddTwin.Certs.Section5LargeOddAssembly
public import OddTwin.Track2.SawinEntropyThickening
public import OddTwin.Track2.SawinRelaxedRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drinfeld-free Section 5 assembly: Theorem 1.1(3) without `PGL2Deleted`

Author: nap

This module completely decouples Theorem 1.1(3) (exact `1 + o_q(1)` asymptotics
for all `q ≥ 1087` and `q = 625`) from the double-cusp `PGL₂` deletion cut
`PGL2Deleted` (`5v + 2u > 3`, Drinfeld 1983/1988). It replaces `PGL2Deleted`
solely with the zero-automorphic four-margin reflection cut
`FourMarginReflDeleted` (`9v + 2u > 5`) together with the Sawin entropy bounds:

1. **Definitions** of `FourMarginReflDeleted`, `zeroAutoResidual`,
   `zeroAutoResidualLarge`, and `zeroAutoResidualFive`.
2. **Complete domain coverage** of `PostSieveOrdered` and the full ordered
   region `u ≤ v` using only `UpperLeftDeleted`, `FourMarginReflDeleted`, and
   `BelowThreeEighths` (resp. `BranchIFiveDeleted`).
3. **Zero-automorphic four-margin validity** on the replaced upper strip
   `5 + δ ≤ 9v + 2u` (with the exact rational minimum `5/16 ≤ 1 - 3v + 2u`,
   attained at `(59/160, 19/40)`).
4. **Coordinate bounds, inclusions, and corner membership** for the enlarged
   residual regions (including `entropyResidual ⊆ zeroAutoResidual`).
5. **Extended Sawin entropy maxima** on `v ∈ [3/8, 9/19]`, reusing the exact
   rational threshold certificates from `SawinEntropyCert`.
6. **Uniform exponential decay, compact thickening, constructive interior
   shrinking** (via `(3/8, 2/5)` and `(3/8, 7/16)`), and the `v = 3/8`
   boundary-overlap cover without `PGL2Deleted`.
7. **End-to-end Drinfeld-free Theorem 1.1(3)** and exact `1 ± ε` twin-prime and
   same-degree binary Goldbach asymptotics via
   `OddTwin.MainTheoremAssembly.exact_asymptotics_of_E_eq_zero`.
-/

@[expose] public section

open Filter Polynomial Set Metric
open scoped Topology ENNReal Classical

namespace OddTwin.Certs.Section5DrinfeldFree

open OddTwin.Certs
open OddTwin.Certs.Section5

/-! ## Section 1: Zero-automorphic definitions and complete domain coverage -/

/-- The zero-automorphic four-margin reflection deletion region `9v + 2u > 5`,
replacing `PGL2Deleted` (`5v + 2u > 3`). -/
def FourMarginReflDeleted (u v : ℝ) : Prop :=
  5 < 9 * v + 2 * u

/-- The enlarged closed residual region after replacing `5v + 2u ≤ 3` by `9v + 2u ≤ 5`. -/
def zeroAutoResidual (u v : ℝ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ 9 * v + 2 * u ≤ 5

/-- The enlarged residual trapezoid for the general threshold `q ≥ 1087`. -/
def zeroAutoResidualLarge (u v : ℝ) : Prop :=
  zeroAutoResidual u v ∧ 3 / 8 ≤ v

/-- The enlarged residual region after the characteristic-five Branch I cut. -/
def zeroAutoResidualFive (u v : ℝ) : Prop :=
  zeroAutoResidual u v ∧ 1 ≤ 5 * v - 3 * u

/-- Complete domain coverage of `PostSieveOrdered` for `q ≥ 1087` without `PGL2Deleted`. -/
theorem zeroAuto_postSieve_cover_large {u v : ℝ} (h : PostSieveOrdered u v) :
    UpperLeftDeleted u v ∨ FourMarginReflDeleted u v ∨ BelowThreeEighths u v ∨
      zeroAutoResidualLarge u v := by
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : 5 < 9 * v + 2 * u
  · exact Or.inr (Or.inl h2)
  by_cases h3 : v < 3 / 8
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr ⟨⟨h.1, h.2.1, not_lt.mp h1, not_lt.mp h2⟩, not_lt.mp h3⟩))

/-- Complete domain coverage of `PostSieveOrdered` for `q = 625` without `PGL2Deleted`. -/
theorem zeroAuto_postSieve_cover_five {u v : ℝ} (h : PostSieveOrdered u v) :
    UpperLeftDeleted u v ∨ FourMarginReflDeleted u v ∨ BranchIFiveDeleted u v ∨
      zeroAutoResidualFive u v := by
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : 5 < 9 * v + 2 * u
  · exact Or.inr (Or.inl h2)
  by_cases h3 : 5 * v - 3 * u < 1
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr ⟨⟨h.1, h.2.1, not_lt.mp h1, not_lt.mp h2⟩, not_lt.mp h3⟩))

/-- Complete coverage of the ordered region `u ≤ v` for `q ≥ 1087` without `PGL2Deleted`. -/
theorem zeroAuto_fullOrdered_cover_large {u v : ℝ} (huv : u ≤ v) :
    u < 6 / 25 ∨ 19 / 40 < v ∨ (6 / 25 ≤ u ∧ u < 1 / 3) ∨
      UpperLeftDeleted u v ∨ FourMarginReflDeleted u v ∨ BelowThreeEighths u v ∨
      zeroAutoResidualLarge u v := by
  by_cases hs : u < 6 / 25
  · exact Or.inl hs
  by_cases hh : 19 / 40 < v
  · exact Or.inr (Or.inl hh)
  by_cases hc : u < 1 / 3
  · exact Or.inr (Or.inr (Or.inl ⟨not_lt.mp hs, hc⟩))
  have hp : PostSieveOrdered u v := ⟨not_lt.mp hc, huv, not_lt.mp hh⟩
  rcases zeroAuto_postSieve_cover_large hp with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))

/-- Complete coverage of the ordered region `u ≤ v` for `q = 625` without `PGL2Deleted`. -/
theorem zeroAuto_fullOrdered_cover_five {u v : ℝ} (huv : u ≤ v) :
    u < 6 / 25 ∨ 19 / 40 < v ∨ (6 / 25 ≤ u ∧ u < 1 / 3) ∨
      UpperLeftDeleted u v ∨ FourMarginReflDeleted u v ∨ BranchIFiveDeleted u v ∨
      zeroAutoResidualFive u v := by
  by_cases hs : u < 6 / 25
  · exact Or.inl hs
  by_cases hh : 19 / 40 < v
  · exact Or.inr (Or.inl hh)
  by_cases hc : u < 1 / 3
  · exact Or.inr (Or.inr (Or.inl ⟨not_lt.mp hs, hc⟩))
  have hp : PostSieveOrdered u v := ⟨not_lt.mp hc, huv, not_lt.mp hh⟩
  rcases zeroAuto_postSieve_cover_five hp with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))

/-! ## Section 2: Four-margin reflection validity on the replaced upper strip -/

/-- Exact validity of all four reflection margins on the strip
`PostSieveOrdered u v ∧ ¬ UpperLeftDeleted u v ∧ 3/8 ≤ v ∧ 5 + δ ≤ 9v + 2u`.

Note: the exact minimum of `1 - 3v + 2u` on this strip is `5/16` (attained at
`(u, v) = (59/160, 19/40)`, where `4u - 1 = v` and `9v + 2u = 5 + 1/80`),
so `5/16` is proved here (strictly positive, refining `63/200 = 0.315` by `1/400`). -/
theorem fourMarginRefl_margins_valid {u v δ : ℝ} (hδ : 0 < δ)
    (hp : PostSieveOrdered u v) (hUL : ¬ UpperLeftDeleted u v)
    (hv : 3 / 8 ≤ v) (hrefl : 5 + δ ≤ 9 * v + 2 * u) :
    17 / 50 ≤ u ∧ v ≤ 11 / 20 ∧
      1 / 19 ≤ 2 * v + 3 * u - 2 ∧
      δ / 2 ≤ 4 * v + 3 * u - 3 ∧
      δ ≤ 9 * v + 2 * u - 5 ∧
      5 / 16 ≤ 1 - 3 * v + 2 * u := by
  have hside : v ≤ 4 * u - 1 := not_lt.mp hUL
  have hv_hi : v ≤ 19 / 40 := hp.2.2
  refine ⟨by linarith [hv, hside], by linarith [hv_hi], by linarith [hside, hrefl],
    by linarith [hside, hrefl], by linarith [hrefl], by linarith [hside, hv_hi]⟩

/-! ## Section 3: Coordinate bounds, inclusions, and corner membership -/

/-- Coordinate bounds on the enlarged residual region `zeroAutoResidual`. -/
theorem zeroAutoResidual_bounds {u v : ℝ} (h : zeroAutoResidual u v) :
    1 / 3 ≤ u ∧ u ≤ 5 / 11 ∧ 1 / 3 ≤ v ∧ v ≤ 9 / 19 ∧ u + v ≤ 10 / 11 := by
  rcases h with ⟨hu, huv, h1, h2⟩
  exact ⟨hu, by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate bounds on `zeroAutoResidualLarge`, including the strict margins
`u ≥ 11/32 > 1/3`, `u + v ≤ 10/11 < 1`, and `v - (1 - v)/2 ≥ 1/16 > 0`. -/
theorem zeroAutoResidualLarge_margins {u v : ℝ} (h : zeroAutoResidualLarge u v) :
    11 / 32 ≤ u ∧ u ≤ 5 / 11 ∧ 3 / 8 ≤ v ∧ v ≤ 9 / 19 ∧ u + v ≤ 10 / 11 ∧
      (1 - v) / 2 + 1 / 16 ≤ v := by
  rcases h with ⟨hr, hv⟩
  have hb := zeroAutoResidual_bounds hr
  exact ⟨by linarith [hr.2.2.1], hb.2.1, hv, hb.2.2.2.1, hb.2.2.2.2, by linarith⟩

/-- Coordinate bounds on `zeroAutoResidualFive`, showing `v ≥ 7/17 > 3/8` automatically
and hence `zeroAutoResidualFive ⊆ zeroAutoResidualLarge`. -/
theorem zeroAutoResidualFive_margins {u v : ℝ} (h : zeroAutoResidualFive u v) :
    6 / 17 ≤ u ∧ u ≤ 5 / 11 ∧ 7 / 17 ≤ v ∧ v ≤ 9 / 19 ∧ u + v ≤ 10 / 11 ∧
      zeroAutoResidualLarge u v := by
  rcases h with ⟨hr, h5⟩
  have hb := zeroAutoResidual_bounds hr
  have hu_lo : 6 / 17 ≤ u := by linarith [hr.2.2.1]
  have hv_lo : 7 / 17 ≤ v := by linarith [hr.2.2.1]
  exact ⟨hu_lo, hb.2.1, hv_lo, hb.2.2.2.1, hb.2.2.2.2, ⟨hr, by linarith⟩⟩

/-- The original `PGL₂`-cut residual region sits strictly inside `zeroAutoResidual`. -/
theorem entropyResidual_subset_zeroAutoResidual {u v : ℝ} (h : entropyResidual u v) :
    zeroAutoResidual u v := by
  rcases h with ⟨hu, huv, h1, h2⟩
  exact ⟨hu, huv, h1, by linarith⟩

/-- Extreme corners of `zeroAutoResidualLarge` and `zeroAutoResidualFive` lie in their regions. -/
theorem zeroAuto_residual_corners_mem :
    zeroAutoResidualLarge (11 / 32) (3 / 8) ∧
    zeroAutoResidualLarge (7 / 19) (9 / 19) ∧
    zeroAutoResidualLarge (5 / 11) (5 / 11) ∧
    zeroAutoResidualFive (6 / 17) (7 / 17) ∧
    zeroAutoResidualFive (7 / 19) (9 / 19) := by
  norm_num [zeroAutoResidualLarge, zeroAutoResidualFive, zeroAutoResidual]

/-! ## Section 4: Extended Sawin entropy maxima on `[3/8, 9/19]` -/

private noncomputable def zEntropyEdge (v : ℝ) : ℝ := (1 + v) / 4

private lemma zEntropy_edge_ratio_mem (v : ℝ) (hv : v ∈ Set.Icc (3 / 8 : ℝ) (9 / 19)) :
    zEntropyEdge v / (1 - v) ∈ Set.Ioo ((2 : ℝ)⁻¹) 1 := by
  rcases hv with ⟨hv₁, hv₂⟩
  have h : 0 < 1 - v := by linarith
  constructor
  · change (2 : ℝ)⁻¹ < zEntropyEdge v / (1 - v)
    apply (lt_div_iff₀ h).2
    unfold zEntropyEdge
    linarith
  · change zEntropyEdge v / (1 - v) < 1
    apply (div_lt_iff₀ h).2
    unfold zEntropyEdge
    linarith

private lemma zEntropy_ratio_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    Real.binEntropy y / y < Real.binEntropy x / x := by
  have hy₀ : 0 < y := hx.trans hxy
  have hb : 0 < x / y := div_pos hx hy₀
  have ha : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hy₀).2 hxy)
  have hb' : (1 - x / y) + x / y = 1 := by ring
  have hconv := Real.strictConcave_binEntropy.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show y ∈ Set.Icc 0 1 from ⟨hy₀.le, hy⟩)
    hy₀.ne ha hb hb'
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add,
    div_mul_cancel₀ _ hy₀.ne'] at hconv
  apply (div_lt_div_iff₀ hy₀ hx).2
  have hh := mul_lt_mul_of_pos_right hconv hy₀
  linarith [show x / y * Real.binEntropy y * y = Real.binEntropy y * x by
    field_simp [hy₀.ne']]

private noncomputable def zEntropyFirst (v : ℝ) : ℝ :=
  ((1 - v) / v) * Real.binEntropy (zEntropyEdge v / (1 - v))

private noncomputable def zEntropySecond (v : ℝ) : ℝ :=
  Real.binEntropy (v / (2 - v)) / (v / (2 - v))

private lemma sawinPsi_zEdge (v : ℝ) (hv : v ∈ Set.Icc (3 / 8 : ℝ) (9 / 19)) :
    sawinPsi (zEntropyEdge v) v = 2 * (zEntropyFirst v + zEntropySecond v) := by
  rcases hv with ⟨hv₁, hv₂⟩
  have hv₀ : v ≠ 0 := by linarith
  have h₂ : 2 - v ≠ 0 := by linarith
  have hm : (2 - 2 * v) / (2 - v) = 1 - v / (2 - v) := by field_simp; ring
  rw [sawinPsi, hm, Real.binEntropy_one_sub, zEntropyFirst, zEntropySecond]
  field_simp

private lemma zEntropyFirst_strictAnti :
    StrictAntiOn zEntropyFirst (Set.Icc (3 / 8 : ℝ) (9 / 19)) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := by linarith [hx.1]
  have hy₀ : 0 < y := hx₀.trans hxy
  have hxd : 0 < 1 - x := by linarith [hx.2]
  have hyd : 0 < 1 - y := by linarith [hy.2]
  have hfac : (1 - y) / y < (1 - x) / x :=
    (div_lt_div_iff₀ hy₀ hx₀).2 (by nlinarith)
  have hx' := zEntropy_edge_ratio_mem x hx
  have hy' := zEntropy_edge_ratio_mem y hy
  have hrat : zEntropyEdge x / (1 - x) < zEntropyEdge y / (1 - y) := by
    apply (div_lt_div_iff₀ hxd hyd).2
    unfold zEntropyEdge
    nlinarith
  have hval := Real.binEntropy_strictAntiOn
    (show zEntropyEdge x / (1 - x) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hx'.1.le, hx'.2.le⟩)
    (show zEntropyEdge y / (1 - y) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hy'.1.le, hy'.2.le⟩)
    hrat
  have hHy := Real.binEntropy_pos ((by norm_num : (0 : ℝ) < 2⁻¹).trans hy'.1) hy'.2
  exact mul_lt_mul'' hfac hval (div_nonneg hyd.le hy₀.le) hHy.le

private lemma zEntropySecond_strictAnti :
    StrictAntiOn zEntropySecond (Set.Icc (3 / 8 : ℝ) (9 / 19)) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := by linarith [hx.1]
  have hxd : 0 < 2 - x := by linarith [hx.2]
  have hyd : 0 < 2 - y := by linarith [hy.2]
  apply zEntropy_ratio_strictAnti (div_pos hx₀ hxd)
  · apply (div_lt_div_iff₀ hxd hyd).2
    nlinarith
  · apply (div_le_iff₀ hyd).2
    linarith [hy.2]

private lemma zEntropy_edge_strictAnti :
    StrictAntiOn (fun v ↦ sawinPsi (zEntropyEdge v) v) (Set.Icc (3 / 8 : ℝ) (9 / 19)) := by
  intro x hx y hy hxy
  change sawinPsi (zEntropyEdge y) y < sawinPsi (zEntropyEdge x) x
  rw [sawinPsi_zEdge x hx, sawinPsi_zEdge y hy]
  exact mul_lt_mul_of_pos_left
    (add_lt_add (zEntropyFirst_strictAnti hx hy hxy) (zEntropySecond_strictAnti hx hy hxy))
    (by norm_num)

private lemma zEntropy_fixed_strict {u v : ℝ} (h : zeroAutoResidual u v)
    (hv : v ∈ Set.Icc (3 / 8 : ℝ) (9 / 19)) (hu : zEntropyEdge v < u) :
    sawinPsi u v < sawinPsi (zEntropyEdge v) v := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hd : 0 < 1 - v := by linarith [hv.2]
  have hx := zEntropy_edge_ratio_mem v hv
  have hy₁ : zEntropyEdge v / (1 - v) < u / (1 - v) := by gcongr
  have hy₂ : u / (1 - v) < 1 := by
    apply (div_lt_iff₀ hd).2
    linarith [h.2.1, hv.2]
  have hval := Real.binEntropy_strictAntiOn
    (show zEntropyEdge v / (1 - v) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hx.1.le, hx.2.le⟩)
    (show u / (1 - v) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨(hx.1.trans hy₁).le, hy₂.le⟩) hy₁
  unfold sawinPsi
  exact mul_lt_mul_of_pos_left
    (add_lt_add_left (mul_lt_mul_of_pos_left hval hd) _) (by positivity)

private lemma zEntropy_residual_strict {u v v₀ : ℝ} (h : zeroAutoResidual u v)
    (hv₀ : v₀ ∈ Set.Icc (3 / 8 : ℝ) (9 / 19)) (hv : v₀ ≤ v)
    (hne : u ≠ zEntropyEdge v₀ ∨ v ≠ v₀) :
    sawinPsi u v < sawinPsi (zEntropyEdge v₀) v₀ := by
  have hv' : v ∈ Set.Icc (3 / 8 : ℝ) (9 / 19) :=
    ⟨hv₀.1.trans hv, (zeroAutoResidual_bounds h).2.2.2.1⟩
  have hu : zEntropyEdge v ≤ u := by unfold zEntropyEdge; linarith [h.2.2.1]
  rcases lt_or_eq_of_le hv with hvlt | hveq
  · have hle : sawinPsi u v ≤ sawinPsi (zEntropyEdge v) v := by
      rcases lt_or_eq_of_le hu with hult | hueq
      · exact (zEntropy_fixed_strict h hv' hult).le
      · rw [hueq]
    exact hle.trans_lt (zEntropy_edge_strictAnti hv₀ hv' hvlt)
  · subst v₀
    have hne' : u ≠ zEntropyEdge v := hne.resolve_right (not_not_intro rfl)
    exact zEntropy_fixed_strict h hv' (lt_of_le_of_ne hu hne'.symm)

/-- Unique Sawin entropy maximizer on `zeroAutoResidualLarge` with threshold `< 1087`. -/
theorem zeroAuto_sawin_entropy_large_maximum :
    zeroAutoResidualLarge (11 / 32) (3 / 8) ∧
      Real.exp (sawinPsi (11 / 32) (3 / 8)) < 1087 ∧
      ∀ u v, zeroAutoResidualLarge u v → (u ≠ 11 / 32 ∨ v ≠ 3 / 8) →
        Real.exp (sawinPsi u v) < Real.exp (sawinPsi (11 / 32) (3 / 8)) := by
  refine ⟨zeroAuto_residual_corners_mem.1, sawin_entropy_large_maximum.2.1, ?_⟩
  intro u v h hne
  have he : zEntropyEdge (3 / 8) = 11 / 32 := by norm_num [zEntropyEdge]
  apply Real.exp_lt_exp.mpr
  rw [← he] at hne ⊢
  exact zEntropy_residual_strict h.1 (by norm_num) h.2 hne

/-- Unique Sawin entropy maximizer on `zeroAutoResidualFive` with threshold `< 625`. -/
theorem zeroAuto_sawin_entropy_five_maximum :
    zeroAutoResidualFive (6 / 17) (7 / 17) ∧
      Real.exp (sawinPsi (6 / 17) (7 / 17)) < 625 ∧
      ∀ u v, zeroAutoResidualFive u v → (u ≠ 6 / 17 ∨ v ≠ 7 / 17) →
        Real.exp (sawinPsi u v) < Real.exp (sawinPsi (6 / 17) (7 / 17)) := by
  refine ⟨zeroAuto_residual_corners_mem.2.2.2.1, sawin_entropy_five_maximum.2.1, ?_⟩
  intro u v h hne
  have hv : 7 / 17 ≤ v := (zeroAutoResidualFive_margins h).2.2.1
  have he : zEntropyEdge (7 / 17) = 6 / 17 := by norm_num [zEntropyEdge]
  apply Real.exp_lt_exp.mpr
  rw [← he] at hne ⊢
  exact zEntropy_residual_strict h.1 (by norm_num) hv hne

/-- Uniform upper bound on `sawinPsi` across `zeroAutoResidualLarge`. -/
theorem zeroAuto_sawinPsi_le_large_max {u v : ℝ} (h : zeroAutoResidualLarge u v) :
    sawinPsi u v ≤ sawinPsi (11 / 32) (3 / 8) := by
  by_cases heq : u = 11 / 32 ∧ v = 3 / 8
  · rw [heq.1, heq.2]
  · have hne : u ≠ 11 / 32 ∨ v ≠ 3 / 8 := by
      by_contra hcon
      push Not at hcon
      exact heq hcon
    exact Real.exp_le_exp.mp (zeroAuto_sawin_entropy_large_maximum.2.2 u v h hne).le

/-- Uniform upper bound on `sawinPsi` across `zeroAutoResidualFive`. -/
theorem zeroAuto_sawinPsi_le_five_max {u v : ℝ} (h : zeroAutoResidualFive u v) :
    sawinPsi u v ≤ sawinPsi (6 / 17) (7 / 17) := by
  by_cases heq : u = 6 / 17 ∧ v = 7 / 17
  · rw [heq.1, heq.2]
  · have hne : u ≠ 6 / 17 ∨ v ≠ 7 / 17 := by
      by_contra hcon
      push Not at hcon
      exact heq hcon
    exact Real.exp_le_exp.mp (zeroAuto_sawin_entropy_five_maximum.2.2 u v h hne).le

/-! ## Section 5: Uniform decay, compactness, thickening, and `v = 3/8` overlap cover -/

/-- Uniform exponential decay of `sawinNormalizedError` across `zeroAutoResidualLarge`
for every `q ≥ 1087`. -/
theorem zeroAuto_sawinNormalizedError_large_decay {q : ℝ} (hq : 1087 ≤ q) {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m)
    (hmem : zeroAutoResidualLarge ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :
    sawinNormalizedError q n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-sawinLargeMargin q * (n : ℝ)) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hbase := sawinNormalizedError_le_exp_psi hq1 hm hmn hd
  have hpsi := zeroAuto_sawinPsi_le_large_max hmem
  have hv : 3 / 8 ≤ 1 - (m : ℝ) / (n : ℝ) := hmem.2
  have hdiff_pos : 0 < Real.log q - sawinPsi (11 / 32) (3 / 8) := by
    have h1 := (Real.lt_log_iff_exp_lt (by norm_num)).2 zeroAuto_sawin_entropy_large_maximum.2.1
    have h2 := Real.log_le_log (by norm_num) hq
    linarith
  have hdiff_le : Real.log q - sawinPsi (11 / 32) (3 / 8) ≤
      Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) := by
    linarith
  have hexp_le :
      -((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) ≤
        (-sawinLargeMargin q * (n : ℝ)) * Real.log q := by
    unfold sawinLargeMargin
    have hcancel :
        (-(3 / 16 * (Real.log q - sawinPsi (11 / 32) (3 / 8)) / Real.log q) * (n : ℝ)) *
          Real.log q = -((n : ℝ) * (3 / 8) / 2) * (Real.log q - sawinPsi (11 / 32) (3 / 8)) := by
      field_simp [hlogq.ne']
      ring
    rw [hcancel]
    have hprod :
        ((n : ℝ) * (3 / 8) / 2) * (Real.log q - sawinPsi (11 / 32) (3 / 8)) ≤
          ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :=
      mul_le_mul (by nlinarith) hdiff_le hdiff_pos.le (by nlinarith)
    linarith
  calc
    sawinNormalizedError q n m d
        ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) := hbase
    _ ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp ((-sawinLargeMargin q * (n : ℝ)) * Real.log q) := by
          gcongr
    _ = 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-sawinLargeMargin q * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]

/-- Uniform exponential decay of `sawinNormalizedError` across `zeroAutoResidualFive`
for `q = 625`. -/
theorem zeroAuto_sawinNormalizedError_five_decay {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m)
    (hmem : zeroAutoResidualFive ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :
    sawinNormalizedError 625 n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) * (625 : ℝ) ^ (-sawinFiveMargin * (n : ℝ)) := by
  have hlogq : 0 < Real.log 625 := Real.log_pos (by norm_num)
  have hbase := sawinNormalizedError_le_exp_psi (q := 625) (by norm_num) hm hmn hd
  have hpsi := zeroAuto_sawinPsi_le_five_max hmem
  have hv : 7 / 17 ≤ 1 - (m : ℝ) / (n : ℝ) := (zeroAutoResidualFive_margins hmem).2.2.1
  have hdiff_pos : 0 < Real.log 625 - sawinPsi (6 / 17) (7 / 17) := by
    have h1 := (Real.lt_log_iff_exp_lt (by norm_num)).2 zeroAuto_sawin_entropy_five_maximum.2.1
    linarith
  have hdiff_le : Real.log 625 - sawinPsi (6 / 17) (7 / 17) ≤
      Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) := by
    linarith
  have hexp_le :
      -((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) ≤
        (-sawinFiveMargin * (n : ℝ)) * Real.log 625 := by
    unfold sawinFiveMargin
    have hcancel :
        (-(7 / 34 * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) / Real.log 625) * (n : ℝ)) *
          Real.log 625 = -((n : ℝ) * (7 / 17) / 2) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) := by
      field_simp [hlogq.ne']
      ring
    rw [hcancel]
    have hprod :
        ((n : ℝ) * (7 / 17) / 2) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) ≤
          ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :=
      mul_le_mul (by nlinarith) hdiff_le hdiff_pos.le (by nlinarith)
    linarith
  calc
    sawinNormalizedError 625 n m d
        ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) *
            Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) := hbase
    _ ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) *
            Real.exp ((-sawinFiveMargin * (n : ℝ)) * Real.log 625) := by
          gcongr
    _ = 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) * (625 : ℝ) ^ (-sawinFiveMargin * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 625)]

private theorem zeroAuto_isClosed_residual :
    IsClosed {x : ℝ × ℝ | zeroAutoResidual x.1 x.2} := by
  change IsClosed ({x : ℝ × ℝ | 1 / 3 ≤ x.1} ∩
    ({x : ℝ × ℝ | x.1 ≤ x.2} ∩
      ({x : ℝ × ℝ | x.2 ≤ 4 * x.1 - 1} ∩
        {x : ℝ × ℝ | 9 * x.2 + 2 * x.1 ≤ 5})))
  have h1 : Continuous fun x : ℝ × ℝ => 4 * x.1 - 1 := by fun_prop
  have h2 : Continuous fun x : ℝ × ℝ => 9 * x.2 + 2 * x.1 := by fun_prop
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      ((isClosed_le continuous_snd h1).inter (isClosed_le h2 continuous_const)))

/-- Compactness of `zeroAutoResidualLarge` in `ℝ × ℝ`. -/
theorem zeroAuto_compact_large :
    IsCompact {x : ℝ × ℝ | zeroAutoResidualLarge x.1 x.2} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · exact zeroAuto_isClosed_residual.inter (isClosed_le continuous_const continuous_snd)
  · intro ⟨u, v⟩ h
    have hb := zeroAutoResidual_bounds h.1
    exact ⟨⟨by linarith [hb.1], by linarith [hb.2.1]⟩,
      ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2.1]⟩⟩

/-- Compactness of `zeroAutoResidualFive` in `ℝ × ℝ`. -/
theorem zeroAuto_compact_five :
    IsCompact {x : ℝ × ℝ | zeroAutoResidualFive x.1 x.2} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · have hf : Continuous fun x : ℝ × ℝ => 5 * x.2 - 3 * x.1 := by fun_prop
    exact zeroAuto_isClosed_residual.inter (isClosed_le continuous_const hf)
  · intro ⟨u, v⟩ h
    have hb := zeroAutoResidual_bounds h.1
    exact ⟨⟨by linarith [hb.1], by linarith [hb.2.1]⟩,
      ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2.1]⟩⟩

/-- Strict entropy margin `< log 1087` persists on a uniform metric thickening
of `zeroAutoResidualLarge`. -/
theorem zeroAuto_large_margin_thickens :
    ∃ (δ M : ℝ), 0 < δ ∧ M < Real.log 1087 ∧
      ∀ x ∈ Metric.thickening δ {x : ℝ × ℝ | zeroAutoResidualLarge x.1 x.2},
        1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M := by
  let M := (sawinPsi (11 / 32) (3 / 8) + Real.log 1087) / 2
  have hp : sawinPsi (11 / 32) (3 / 8) < Real.log 1087 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 zeroAuto_sawin_entropy_large_maximum.2.1
  obtain ⟨δ, hδ, hh⟩ :=
    OddTwin.SawinEntropyThickening.strict_margin_on_neighborhood _ zeroAuto_compact_large (M := M) (by
      intro x hx
      change zeroAutoResidualLarge x.1 x.2 at hx
      have hb := zeroAutoResidual_bounds hx.1
      exact ⟨by linarith [hx.2], by linarith [hb.2.2.2.1],
        (zeroAuto_sawinPsi_le_large_max hx).trans_lt (by dsimp [M]; linarith)⟩)
  exact ⟨δ, M, hδ, by dsimp [M]; linarith, hh⟩

/-- Strict entropy margin `< log 625` persists on a uniform metric thickening
of `zeroAutoResidualFive`. -/
theorem zeroAuto_five_margin_thickens :
    ∃ (δ M : ℝ), 0 < δ ∧ M < Real.log 625 ∧
      ∀ x ∈ Metric.thickening δ {x : ℝ × ℝ | zeroAutoResidualFive x.1 x.2},
        1 / 3 < x.2 ∧ x.2 < 1 / 2 ∧ sawinPsi x.1 x.2 < M := by
  let M := (sawinPsi (6 / 17) (7 / 17) + Real.log 625) / 2
  have hp : sawinPsi (6 / 17) (7 / 17) < Real.log 625 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 zeroAuto_sawin_entropy_five_maximum.2.1
  obtain ⟨δ, hδ, hh⟩ :=
    OddTwin.SawinEntropyThickening.strict_margin_on_neighborhood _ zeroAuto_compact_five (M := M) (by
      intro x hx
      change zeroAutoResidualFive x.1 x.2 at hx
      have hm := zeroAutoResidualFive_margins hx
      exact ⟨by linarith [hm.2.2.1], by linarith [hm.2.2.2.1],
        (zeroAuto_sawinPsi_le_five_max hx).trans_lt (by dsimp [M]; linarith)⟩)
  exact ⟨δ, M, hδ, by dsimp [M]; linarith, hh⟩

/-- All five defining affine inequalities of `zeroAutoResidualLarge` relaxed by `δ`,
inside the unit degree box. -/
def zeroAutoLargeRelaxed (δ u v : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
  1 / 3 - δ ≤ u ∧ u ≤ v + δ ∧ v ≤ 4 * u - 1 + δ ∧
  9 * v + 2 * u ≤ 5 + δ ∧ 3 / 8 - δ ≤ v

/-- The analogous `δ`-relaxed residual region for the characteristic-five wedge. -/
def zeroAutoFiveRelaxed (δ u v : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
  1 / 3 - δ ≤ u ∧ u ≤ v + δ ∧ v ≤ 4 * u - 1 + δ ∧
  9 * v + 2 * u ≤ 5 + δ ∧ 1 - δ ≤ 5 * v - 3 * u

private def zMix (δ x a : ℝ) : ℝ := (1 - 100 * δ) * x + 100 * δ * a

private theorem zMix_le {δ x a b : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hx : x ≤ b + δ) (ha : a ≤ b - 1 / 100) :
    zMix δ x a ≤ b := by
  have h1 : 0 ≤ 1 - 100 * δ := by linarith
  have h2 : 0 ≤ 100 * δ := by positivity
  unfold zMix
  calc
    _ ≤ (1 - 100 * δ) * (b + δ) + 100 * δ * (b - 1 / 100) :=
      add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left ha h2)
    _ = b - 100 * δ ^ 2 := by ring
    _ ≤ b := sub_le_self _ (by positivity)

private theorem zMix_dist {δ x a : ℝ} (hδ : 0 ≤ δ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    dist x (zMix δ x a) ≤ 100 * δ := by
  have he : x - zMix δ x a = 100 * δ * (x - a) := by unfold zMix; ring
  rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 100 * δ)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |x - a| ≤ 1)
    (by positivity : 0 ≤ 100 * δ)

private theorem zMix_residual_base {δ u v a b : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hu : 1 / 3 - δ ≤ u) (huv : u ≤ v + δ) (hside : v ≤ 4 * u - 1 + δ)
    (hg : 9 * v + 2 * u ≤ 5 + δ) (ha : 1 / 3 + 1 / 100 ≤ a)
    (hab : a + 1 / 100 ≤ b) (hside' : b ≤ 4 * a - 1 - 1 / 100)
    (hg' : 9 * b + 2 * a ≤ 5 - 1 / 100) :
    zeroAutoResidual (zMix δ u a) (zMix δ v b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have H := zMix_le (b := -(1 / 3 : ℝ)) hδ hδ1 (x := -u) (a := -a)
      (by linarith) (by linarith)
    unfold zMix at H ⊢
    nlinarith
  · have H := zMix_le (b := 0) hδ hδ1 (x := u - v) (a := a - b)
      (by linarith) (by linarith)
    unfold zMix at H ⊢
    nlinarith
  · have H := zMix_le (b := -1) hδ hδ1 (x := v - 4 * u) (a := b - 4 * a)
      (by linarith) (by linarith)
    unfold zMix at H ⊢
    nlinarith
  · have H := zMix_le (b := 5) hδ hδ1 (x := 9 * v + 2 * u) (a := 9 * b + 2 * a)
      hg hg'
    unfold zMix at H ⊢
    nlinarith

/-- Constructive interior shrinking into `zeroAutoResidualLarge` using `(3/8, 2/5)`. -/
theorem zeroAuto_large_relaxed_mem_thickening {δ u v r : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hr : 100 * δ < r) (h : zeroAutoLargeRelaxed δ u v) :
    (u, v) ∈ Metric.thickening r {x : ℝ × ℝ | zeroAutoResidualLarge x.1 x.2} := by
  rcases h with ⟨hu0, hu1, hv0, hv1, hu, huv, hs, hg, hlast⟩
  let a : ℝ := 3 / 8
  let b : ℝ := 2 / 5
  refine Metric.mem_thickening_iff.mpr ⟨(zMix δ u a, zMix δ v b), ?_, ?_⟩
  · change zeroAutoResidualLarge (zMix δ u a) (zMix δ v b)
    refine ⟨zMix_residual_base hδ hδ1 hu huv hs hg
      (by norm_num [a]) (by norm_num [a, b]) (by norm_num [a, b]) (by norm_num [a, b]), ?_⟩
    have H := zMix_le (b := -(3 / 8 : ℝ)) hδ hδ1 (x := -v) (a := -b)
      (by linarith) (by norm_num [b])
    unfold zMix at H ⊢
    nlinarith
  · rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(zMix_dist hδ hu0 hu1 (by norm_num [a]) (by norm_num [a])).trans_lt hr,
      (zMix_dist hδ hv0 hv1 (by norm_num [b]) (by norm_num [b])).trans_lt hr⟩

/-- Constructive interior shrinking into `zeroAutoResidualFive` using `(3/8, 7/16)`. -/
theorem zeroAuto_five_relaxed_mem_thickening {δ u v r : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100)
    (hr : 100 * δ < r) (h : zeroAutoFiveRelaxed δ u v) :
    (u, v) ∈ Metric.thickening r {x : ℝ × ℝ | zeroAutoResidualFive x.1 x.2} := by
  rcases h with ⟨hu0, hu1, hv0, hv1, hu, huv, hs, hg, hlast⟩
  let a : ℝ := 3 / 8
  let b : ℝ := 7 / 16
  refine Metric.mem_thickening_iff.mpr ⟨(zMix δ u a, zMix δ v b), ?_, ?_⟩
  · change zeroAutoResidualFive (zMix δ u a) (zMix δ v b)
    refine ⟨zMix_residual_base hδ hδ1 hu huv hs hg
      (by norm_num [a]) (by norm_num [a, b]) (by norm_num [a, b]) (by norm_num [a, b]), ?_⟩
    have H := zMix_le (b := -1) hδ hδ1 (x := 3 * u - 5 * v) (a := 3 * a - 5 * b)
      (by linarith) (by norm_num [a, b])
    unfold zMix at H ⊢
    nlinarith
  · rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(zMix_dist hδ hu0 hu1 (by norm_num [a]) (by norm_num [a])).trans_lt hr,
      (zMix_dist hδ hv0 hv1 (by norm_num [b]) (by norm_num [b])).trans_lt hr⟩

/-- Drinfeld-free `v = 3/8` boundary-overlap cover: every point of `PostSieveOrdered`
is either deleted by `UpperLeftDeleted` or `FourMarginReflDeleted`, or annihilated by
the below-`3/8` bilinear kernel, or else satisfies `sawinPsi u v ≤ M < log 1087` on
the `ε`-thickened zero-automorphic residual region. -/
theorem zeroAuto_exists_below38_thickening_cover :
    ∃ ε > (0 : ℝ), ∃ M : ℝ, M < Real.log 1087 ∧
      ∀ u v : ℝ, PostSieveOrdered u v →
        UpperLeftDeleted u v ∨ FourMarginReflDeleted u v ∨
          section5Kernel (1 / 3) (below38Profile ε) u v = 0 ∨
          (zeroAutoResidual u v ∧ 3 / 8 - ε ≤ v ∧ sawinPsi u v ≤ M) := by
  let edgePsi : ℝ → ℝ := fun v => sawinPsi ((1 + v) / 4) v
  have hcont_bin : ∀ x : ℝ, x ≠ 0 → 1 - x ≠ 0 → ContinuousAt Real.binEntropy x := by
    intro x hx0 hx1
    have heq : Real.binEntropy = fun t : ℝ => -t * Real.log t + -(1 - t) * Real.log (1 - t) := by
      funext t
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    rw [heq]
    refine (continuousAt_id.neg.mul (Real.continuousAt_log hx0)).add ?_
    exact (continuousAt_const.sub continuousAt_id).neg.mul
      ((Real.continuousAt_log hx1).comp (continuousAt_const.sub continuousAt_id))
  have hcont : ContinuousAt edgePsi (3 / 8) := by
    unfold edgePsi sawinPsi
    have hc1 : ContinuousAt (fun v : ℝ => 2 / v) (3 / 8) :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have hc2 : ContinuousAt (fun v : ℝ => (1 - v) * Real.binEntropy (((1 + v) / 4) / (1 - v))) (3 / 8) := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      refine ContinuousAt.comp (hcont_bin _ (by norm_num) (by norm_num)) ?_
      exact ((continuousAt_const.add continuousAt_id).div_const 4).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hc3 : ContinuousAt (fun v : ℝ => (2 - v) * Real.binEntropy ((2 - 2 * v) / (2 - v))) (3 / 8) := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      refine ContinuousAt.comp (hcont_bin _ (by norm_num) (by norm_num)) ?_
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact hc1.mul (hc2.add hc3)
  have hpsi_lt : sawinPsi (11 / 32) (3 / 8) < Real.log 1087 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 zeroAuto_sawin_entropy_large_maximum.2.1
  let M : ℝ := (sawinPsi (11 / 32) (3 / 8) + Real.log 1087) / 2
  have hM_gt : sawinPsi (11 / 32) (3 / 8) < M := by dsimp [M]; linarith
  have hM_lt : M < Real.log 1087 := by dsimp [M]; linarith
  have hedge_val : edgePsi (3 / 8) = sawinPsi (11 / 32) (3 / 8) := by
    dsimp [edgePsi]
    norm_num
  have hdist_pos : 0 < M - edgePsi (3 / 8) := by rw [hedge_val]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (M - edgePsi (3 / 8)) hdist_pos
  let ε : ℝ := min (δ / 2) (1 / 48)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_48 : ε ≤ 1 / 48 := min_le_right _ _
  refine ⟨ε, hε_pos, M, hM_lt, fun u v hp => ?_⟩
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : 5 < 9 * v + 2 * u
  · exact Or.inr (Or.inl h2)
  by_cases h3 : v ≤ 3 / 8 - ε
  · refine Or.inr (Or.inr (Or.inl ?_))
    exact section5Kernel_eq_zero_below ε u v ⟨hp.1, hp.2.1.trans h3⟩ ⟨hp.1.trans hp.2.1, h3⟩
  have hres : zeroAutoResidual u v := ⟨hp.1, hp.2.1, not_lt.mp h1, not_lt.mp h2⟩
  have hv_ge : 3 / 8 - ε ≤ v := (not_le.mp h3).le
  refine Or.inr (Or.inr (Or.inr ⟨hres, hv_ge, ?_⟩))
  by_cases hv38 : 3 / 8 ≤ v
  · exact (zeroAuto_sawinPsi_le_large_max ⟨hres, hv38⟩).trans hM_gt.le
  · have hv_lt : v < 3 / 8 := not_le.mp hv38
    have hv_gt13 : 1 / 3 < v := by linarith
    have hv_pos : 0 < v := by linarith
    have h1v_pos : 0 < 1 - v := by linarith
    have hu_edge : (1 + v) / 4 ≤ u := by linarith [hres.2.2.1]
    have h_edge_ge_half : (2 : ℝ)⁻¹ ≤ ((1 + v) / 4) / (1 - v) := by
      rw [le_div_iff₀ h1v_pos]
      linarith
    have h_u_le_one : u / (1 - v) ≤ 1 := by
      rw [div_le_one h1v_pos]
      linarith [hres.2.1, hv_lt]
    have h_rat_le : ((1 + v) / 4) / (1 - v) ≤ u / (1 - v) :=
      div_le_div_of_nonneg_right hu_edge h1v_pos.le
    have h_edge_le_one : ((1 + v) / 4) / (1 - v) ≤ 1 := h_rat_le.trans h_u_le_one
    have hH_le : Real.binEntropy (u / (1 - v)) ≤ Real.binEntropy (((1 + v) / 4) / (1 - v)) := by
      rcases eq_or_lt_of_le h_rat_le with heq | hlt
      · rw [heq]
      · exact (Real.binEntropy_strictAntiOn
          ⟨h_edge_ge_half, h_edge_le_one⟩ ⟨h_edge_ge_half.trans hlt.le, h_u_le_one⟩ hlt).le
    have hpsi_le_edge : sawinPsi u v ≤ edgePsi v := by
      unfold edgePsi sawinPsi
      gcongr
    have hclose : dist v (3 / 8) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hval_lt : edgePsi v < M := by
      have hd := hδ hclose
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self (edgePsi v - edgePsi (3 / 8))).trans_lt hd]
    exact hpsi_le_edge.trans hval_lt.le

/-! ## Section 6: End-to-end Drinfeld-free Theorem 1.1(3) -/

/-- **Drinfeld-free Theorem 5.3(1) (`q ≥ 1087`).**
Replaces `PGL2Deleted` / `entropyResidualLarge` entirely by the zero-automorphic
region `zeroAutoResidualLarge` (four-margin reflection cut `9v + 2u ≤ 5`). -/
theorem theorem_5_3_large_odd_drinfeld_free (F : Type*) [Field F] [Fintype F]
    (hq : 1087 ≤ Fintype.card F)
    (hinput : SawinProgressionInput F zeroAutoResidualLarge) :
    OddTwin.E F = 0 := by
  have hqR : (1087 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  exact E_eq_zero_of_sawin_margin F zeroAutoResidualLarge (sawinLargeMargin_pos hqR)
    (fun n m d hm hmn hd hmem => zeroAuto_sawinNormalizedError_large_decay hqR hm hmn hd hmem)
    hinput

/-- **Drinfeld-free Theorem 5.3(2) (`q = 625`).**
Replaces `PGL2Deleted` / `entropyResidualFive` entirely by the zero-automorphic
region `zeroAutoResidualFive`. -/
theorem theorem_5_3_char_five_625_drinfeld_free (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 625)
    (hinput : SawinProgressionInput F zeroAutoResidualFive) :
    OddTwin.E F = 0 := by
  have hqR : (Fintype.card F : ℝ) = 625 := by exact_mod_cast hq
  exact E_eq_zero_of_sawin_margin F zeroAutoResidualFive sawinFiveMargin_pos
    (fun n m d hm hmn hd hmem => by
      rw [hqR]
      exact zeroAuto_sawinNormalizedError_five_decay hm hmn hd hmem)
    hinput

/-- **Drinfeld-free Theorem 1.1(3):** for every finite field `F` with `|F| ≥ 1087`
or `|F| = 625`, supplying the zero-automorphic Sawin progression input yields
`OddTwin.E F = 0` without any `PGL2Deleted` (Drinfeld 1983/1988) cut. -/
theorem theorem_1_1_part3_drinfeld_free (F : Type*) [Field F] [Fintype F]
    (hcase : (1087 ≤ Fintype.card F ∧ SawinProgressionInput F zeroAutoResidualLarge) ∨
      (Fintype.card F = 625 ∧ SawinProgressionInput F zeroAutoResidualFive)) :
    OddTwin.E F = 0 := by
  rcases hcase with ⟨hq, hi⟩ | ⟨hq, hi⟩
  · exact theorem_5_3_large_odd_drinfeld_free F hq hi
  · exact theorem_5_3_char_five_625_drinfeld_free F hq hi

/-- **Exact `1 ± ε` asymptotics for twin primes and same-degree binary Goldbach
under the Drinfeld-free Theorem 1.1(3):** combines `theorem_1_1_part3_drinfeld_free`
with `OddTwin.MainTheoremAssembly.exact_asymptotics_of_E_eq_zero` (valid for all
`ε > 0`, yielding both `1 ± ε` Hardy–Littlewood counts and asymptotic existence
for `slope = 1` twin primes and `slope = -1` same-degree binary Goldbach). -/
theorem exact_asymptotics_part3_drinfeld_free (F : Type*) [Field F] [Fintype F]
    (hcase : (1087 ≤ Fintype.card F ∧ SawinProgressionInput F zeroAutoResidualLarge) ∨
      (Fintype.card F = 625 ∧ SawinProgressionInput F zeroAutoResidualFive))
    {ε : ℝ} (hε : 0 < ε) :
    OddTwin.E F = 0 ∧
      ∀ᶠ n in atTop,
        (∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          relativeError F n slope h < ε ∧
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n slope h : ℝ) ∧
          (pairCount F n slope h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2)) ∧
        (∀ h : F[X], h ≠ 0 → h ∈ V F n →
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (1 : Fˣ) h : ℝ) ∧
          (pairCount F n (1 : Fˣ) h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ∧
          0 < pairCount F n (1 : Fˣ) h ∧
          (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
        (∀ h : F[X], h ∈ admissibleShift F n (-1 : Fˣ) →
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (-1 : Fˣ) h : ℝ) ∧
          (pairCount F n (-1 : Fˣ) h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ∧
          0 < pairCount F n (-1 : Fˣ) h ∧
          (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)) := by
  have hE : OddTwin.E F = 0 := theorem_1_1_part3_drinfeld_free F hcase
  have hq : 2 < Fintype.card F := by
    rcases hcase with ⟨hq, _⟩ | ⟨hq, _⟩ <;> omega
  have hgen := OddTwin.MainTheoremAssembly.exact_asymptotics_of_E_eq_zero F hq hε hE
  have hpos_ev := OddTwin.MainTheoremAssembly.asymptotic_pairCount_lower_and_pos_of_E_le
    F hq le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) + 1 / 2 < 1 by norm_num)
    (by simp [hE])
  refine ⟨hE, ?_⟩
  filter_upwards [hgen, hpos_ev] with n hgn hpn
  refine ⟨hgn, ?_, ?_⟩
  · intro h hne hV
    have hh : h ∈ admissibleShift F n (1 : Fˣ) :=
      (OddTwin.MainTheoremAssembly.mem_admissibleShift_one_iff F).mpr ⟨hne, hV⟩
    obtain ⟨_, hlo, hhi⟩ := hgn (1 : Fˣ) h hh
    obtain ⟨_, _, hpos, ⟨f, hf1, hf2⟩⟩ := hpn (1 : Fˣ) h hh
    rw [OddTwin.MainTheoremAssembly.affine_one_eq] at hf2
    exact ⟨hlo, hhi, hpos, ⟨f, hf1, hf2⟩⟩
  · intro h hh
    obtain ⟨_, hlo, hhi⟩ := hgn (-1 : Fˣ) h hh
    obtain ⟨_, _, hpos, ⟨f, hf1, hf2⟩⟩ := hpn (-1 : Fˣ) h hh
    exact ⟨hlo, hhi, hpos,
      ⟨f, affine F (-1 : Fˣ) h f, hf1, hf2, OddTwin.MainTheoremAssembly.add_affine_neg_one F h f⟩⟩

#print axioms zeroAuto_postSieve_cover_large
#print axioms zeroAuto_postSieve_cover_five
#print axioms zeroAuto_fullOrdered_cover_large
#print axioms zeroAuto_fullOrdered_cover_five
#print axioms fourMarginRefl_margins_valid
#print axioms zeroAutoResidual_bounds
#print axioms zeroAutoResidualLarge_margins
#print axioms zeroAutoResidualFive_margins
#print axioms entropyResidual_subset_zeroAutoResidual
#print axioms zeroAuto_residual_corners_mem
#print axioms zeroAuto_sawin_entropy_large_maximum
#print axioms zeroAuto_sawin_entropy_five_maximum
#print axioms zeroAuto_sawinPsi_le_large_max
#print axioms zeroAuto_sawinPsi_le_five_max
#print axioms zeroAuto_sawinNormalizedError_large_decay
#print axioms zeroAuto_sawinNormalizedError_five_decay
#print axioms zeroAuto_compact_large
#print axioms zeroAuto_compact_five
#print axioms zeroAuto_large_margin_thickens
#print axioms zeroAuto_five_margin_thickens
#print axioms zeroAuto_large_relaxed_mem_thickening
#print axioms zeroAuto_five_relaxed_mem_thickening
#print axioms zeroAuto_exists_below38_thickening_cover
#print axioms theorem_5_3_large_odd_drinfeld_free
#print axioms theorem_5_3_char_five_625_drinfeld_free
#print axioms theorem_1_1_part3_drinfeld_free
#print axioms exact_asymptotics_part3_drinfeld_free

end OddTwin.Certs.Section5DrinfeldFree
