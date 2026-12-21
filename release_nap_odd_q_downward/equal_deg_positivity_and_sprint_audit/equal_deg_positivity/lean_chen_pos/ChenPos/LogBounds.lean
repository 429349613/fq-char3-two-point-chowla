import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigorous `N`-Term `atanh` Enclosure for `Real.log` (Author: nap)
Proved from scratch via Mathlib calculus (`monotoneOn_of_deriv_nonneg`):
- `log_1_2_bounds`: `log12LoQ N v ≤ Real.log v ≤ log12HiQ N v` for `1 ≤ v ≤ 2`.
- `ln2_lo_gt`, `ln2_hi_lt`: `693147/1000000 < Real.log 2 < 693148/1000000`.
-/

open scoped BigOperators
open Finset Real

namespace ChenPos

/-- `N`-term `atanh` partial sum `2 ∑_{i=0}^{N-1} x^{2i+1}/(2i+1)`. -/
noncomputable def atanhPoly (N : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range N, x ^ (2 * i + 1) / (2 * i + 1 : ℝ)

/-- Exact rational lower endpoint for `log(v)`, `1 ≤ v ≤ 2`. -/
def log12LoQ (N : ℕ) (v : ℚ) : ℚ :=
  let w := (v - 1) / (v + 1)
  2 * ∑ i ∈ Finset.range N, w ^ (2 * i + 1) / (2 * i + 1 : ℚ)

/-- Exact rational upper endpoint for `log(v)`, `1 ≤ v ≤ 2`. -/
def log12HiQ (N : ℕ) (v : ℚ) : ℚ :=
  let w := (v - 1) / (v + 1)
  log12LoQ N v + 2 * w ^ (2 * N + 1) / ((2 * N + 1 : ℚ) * (1 - w ^ 2))

private lemma hasDerivAt_atanhPoly (N : ℕ) (x : ℝ) :
    HasDerivAt (atanhPoly N) (2 * ∑ i ∈ Finset.range N, x ^ (2 * i)) x := by
  unfold atanhPoly
  have hsum : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range N, t ^ (2 * i + 1) / (2 * i + 1 : ℝ))
      (∑ i ∈ Finset.range N, x ^ (2 * i)) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    convert (hasDerivAt_pow (2 * i + 1) x).div_const (2 * i + 1 : ℝ) using 1
    have hne : (2 * i + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  exact hsum.const_mul 2

private lemma hasDerivAt_log_atanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have hp : 1 + x ≠ 0 := by linarith
  have hm : 1 - x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + x)⁻¹) x := by
    have hcomp := (Real.hasDerivAt_log hp).comp x ((hasDerivAt_id x).const_add 1)
    simpa only [Function.comp_def, mul_one] using hcomp
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
    have hcomp := (Real.hasDerivAt_log hm).comp x ((hasDerivAt_id x).const_sub 1)
    simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
  have hmem : ∀ᶠ t in nhds x, 0 < 1 + t ∧ 0 < 1 - t :=
    Filter.Eventually.and
      ((isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
        (show (0 : ℝ) < 1 + x by linarith))
      ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds
        (show (0 : ℝ) < 1 - x by linarith))
  have heq : (fun t : ℝ => Real.log ((1 + t) / (1 - t))) =ᶠ[nhds x]
      (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t)) :=
    hmem.mono fun t ⟨ht1, ht2⟩ => Real.log_div ht1.ne' ht2.ne'
  refine (h1.sub h2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]; field_simp [hp, hm]; ring

private lemma geom_diff (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    2 / (1 - t ^ 2) - 2 * ∑ i ∈ Finset.range N, t ^ (2 * i) = 2 * t ^ (2 * N) / (1 - t ^ 2) := by
  have hsum : ∑ i ∈ Finset.range N, t ^ (2 * i) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
    simp_rw [pow_mul, geom_sum_eq ht, ← pow_mul]
    field_simp [sub_ne_zero.mpr ht, sub_ne_zero.mpr ht.symm]; ring
  field_simp [sub_ne_zero.mpr ht.symm]; rw [hsum]; field_simp [sub_ne_zero.mpr ht.symm]; ring

private lemma atanhPoly_zero (N : ℕ) : atanhPoly N 0 = 0 := by
  unfold atanhPoly; simp

lemma log_atanh_bounds (N : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    atanhPoly N w ≤ Real.log ((1 + w) / (1 - w)) ∧
      Real.log ((1 + w) / (1 - w)) ≤
        atanhPoly N w + 2 * w ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - w ^ 2)) := by
  constructor
  · let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPoly N t
    have hhd : ∀ t ∈ Set.Icc 0 w, HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ⟨ht0, htw⟩
      have hsub := (hasDerivAt_log_atanh ht0 (lt_of_le_of_lt htw hw1)).sub (hasDerivAt_atanhPoly N t)
      rwa [geom_diff N (by nlinarith [lt_of_le_of_lt htw hw1] : t ^ 2 ≠ 1)] at hsub
    have h0 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
      (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hhd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        have ht' := Set.Ioo_subset_Icc_self ht; rw [(hhd t ht').deriv]
        have h1 : 0 ≤ t := ht'.1; have h2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, lt_of_le_of_lt ht'.2 hw1]
        positivity) ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
    dsimp only [g] at h0; rw [atanhPoly_zero] at h0; norm_num at h0; linarith
  · let c : ℝ := 2 / ((2 * N + 1 : ℝ) * (1 - w ^ 2))
    let h : ℝ → ℝ := fun t => atanhPoly N t + c * t ^ (2 * N + 1) - Real.log ((1 + t) / (1 - t))
    have hhd : ∀ t ∈ Set.Icc 0 w,
        HasDerivAt h (2 * t ^ (2 * N) / (1 - w ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ⟨ht0, htw⟩
      have hterm : HasDerivAt (fun s => c * s ^ (2 * N + 1)) (2 * t ^ (2 * N) / (1 - w ^ 2)) t := by
        convert (hasDerivAt_pow (2 * N + 1) t).const_mul c using 1
        have hne1 : (2 * N + 1 : ℝ) ≠ 0 := by positivity
        have hne2 : 1 - w ^ 2 ≠ 0 := by nlinarith
        dsimp [c]; push_cast; field_simp [hne1, hne2]
      convert ((hasDerivAt_atanhPoly N t).add hterm).sub
        (hasDerivAt_log_atanh ht0 (lt_of_le_of_lt htw hw1)) using 1
      linarith [geom_diff N (by nlinarith [lt_of_le_of_lt htw hw1] : t ^ 2 ≠ 1)]
    have h0 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
      (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hhd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        have ⟨ht0, htw⟩ := Set.Ioo_subset_Icc_self ht; rw [(hhd t ⟨ht0, htw⟩).deriv]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity)
          (by nlinarith : 0 < 1 - w ^ 2) (by nlinarith : 1 - w ^ 2 ≤ 1 - t ^ 2)))
      ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
    dsimp only [h] at h0; rw [atanhPoly_zero] at h0; norm_num at h0
    linarith [show c * w ^ (2 * N + 1) =
      2 * w ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - w ^ 2)) by dsimp [c]; ring]

/-- Exact rational enclosure for `Real.log (v : ℝ)` with `1 ≤ v ≤ 2`. -/
theorem log_1_2_bounds (N : ℕ) {v : ℚ} (h1 : 1 ≤ v) (h2 : v ≤ 2) :
    (log12LoQ N v : ℝ) ≤ Real.log (v : ℝ) ∧ Real.log (v : ℝ) ≤ (log12HiQ N v : ℝ) := by
  let w : ℝ := ((v : ℝ) - 1) / ((v : ℝ) + 1)
  have h1r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1
  have h2r : (v : ℝ) ≤ 2 := by exact_mod_cast h2
  have hb := log_atanh_bounds N (div_nonneg (by linarith) (by linarith) : 0 ≤ w)
    ((div_lt_one (by linarith)).mpr (by linarith) : w < 1)
  have hveq : (1 + w) / (1 - w) = (v : ℝ) := by
    dsimp [w]; field_simp [show (v : ℝ) + 1 ≠ 0 by linarith]; ring
  rw [hveq] at hb
  have hlo : (log12LoQ N v : ℝ) = atanhPoly N w := by simp [log12LoQ, atanhPoly, w]
  have hhi : (log12HiQ N v : ℝ) =
      atanhPoly N w + 2 * w ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - w ^ 2)) := by
    simp [log12HiQ, log12LoQ, atanhPoly, w]
  rwa [hlo, hhi]

/-- Exact rational lower bound `693147/1000000 < Real.log 2`. -/
theorem ln2_lo_gt : ((693147 : ℚ) / 1000000 : ℝ) < Real.log 2 := by
  have hb := (log_1_2_bounds 6 (v := 2) (by norm_num) (by norm_num)).1
  have hq : ((693147 : ℚ) / 1000000) < log12LoQ 6 2 := by norm_num [log12LoQ, Finset.sum_range_succ]
  have hqr : (((693147 : ℚ) / 1000000 : ℚ) : ℝ) < (log12LoQ 6 2 : ℝ) := by exact_mod_cast hq
  push_cast at hqr hb ⊢; linarith

/-- Exact rational upper bound `Real.log 2 < 693148/1000000`. -/
theorem ln2_hi_lt : Real.log 2 < ((693148 : ℚ) / 1000000 : ℝ) := by
  have hb := (log_1_2_bounds 6 (v := 2) (by norm_num) (by norm_num)).2
  have hq : log12HiQ 6 2 < (693148 : ℚ) / 1000000 := by
    norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
  have hqr : (log12HiQ 6 2 : ℝ) < (((693148 : ℚ) / 1000000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hqr hb ⊢; linarith

end ChenPos
