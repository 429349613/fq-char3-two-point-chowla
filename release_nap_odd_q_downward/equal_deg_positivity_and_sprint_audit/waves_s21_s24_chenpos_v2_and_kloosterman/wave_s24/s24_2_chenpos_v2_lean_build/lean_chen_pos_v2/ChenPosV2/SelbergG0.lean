import ChenPosV2.LogAux

/-!
# Appendix A Selberg Sieve Identities & `G₀` / `M₀` Bounds (Author: nap)
- `selberg_weight_eq`: `w/(1-w) = 1/(N-2)` for `w = 1/(N-1)`, `N ≥ 3`.
- `selberg_euler_factor`: `(1 - 1/N)(1 + 1/(N-2)) = (1 - 1/N)^2/(1 - 2/N)`.
- `G0`, `M0`: real Selberg function `G₀(s)` and upper bound `M₀(s) = G₀(s)⁻¹`.
- `one_sub_log_five_halves_pos`, `G0_five_halves_gt`, `G0_pos`, `G0_mono`, `M0_three_halves_lt`.
- `M0_le_of_log_hi`: exact certificate bridge from rational `log` upper bounds to `M₀(s)`.
-/

open Real

namespace ChenPos

/-- Selberg weight identity `w/(1-w) = 1/(N-2)` for `w = 1/(N-1)`, `N ≥ 3`. -/
theorem selberg_weight_eq {N : ℚ} (hN : 3 ≤ N) :
    let w := 1 / (N - 1)
    w / (1 - w) = 1 / (N - 2) := by
  dsimp
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  rw [show 1 - 1 / (N - 1) = (N - 2) / (N - 1) by field_simp [h1]; ring]
  field_simp [h1, h2]

/-- Selberg Euler factor equals `S_q(F)^{-1}` locally: `(1-1/N)(1+1/(N-2)) = (1-1/N)^2/(1-2/N)`. -/
theorem selberg_euler_factor {N : ℚ} (hN : 3 ≤ N) :
    (1 - 1 / N) * (1 + 1 / (N - 2)) = (1 - 1 / N) ^ 2 / (1 - 2 / N) := by
  field_simp [show N ≠ 0 by linarith, show N - 2 ≠ 0 by linarith]; ring

/-- Appendix A Selberg denominator `G₀(s)` on `(0, ∞)`. -/
noncomputable def G0 (s : ℝ) : ℝ :=
  if s ≤ 1 then s
  else
    let s0 := min s (5 / 2)
    2 * s0 - 1 - s0 * Real.log s0

/-- Appendix A Selberg upper-sieve factor `M₀(s) = 1 / G₀(s)`. -/
noncomputable def M0 (s : ℝ) : ℝ := (G0 s)⁻¹

/-- Derivative of `G₀` at `5/2` is strictly positive: `1 - log(5/2) > 0`. -/
theorem one_sub_log_five_halves_pos : 0 < 1 - Real.log (5 / 2) := by
  have hb := log_rat_hi_of_div2 4 (x := 5 / 2) (by norm_num) (by norm_num)
  have hq : ((693148 : ℚ) / 1000000 + log12HiQ 4 ((5 / 2) / 2)) < 1 := by
    norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
  have hqr : (((693148 : ℚ) / 1000000 + log12HiQ 4 ((5 / 2) / 2) : ℚ) : ℝ) < 1 := by
    exact_mod_cast hq
  push_cast at hb hqr ⊢; linarith

/-- Explicit Appendix A lower bound `G₀(5/2) > 1.709`. -/
theorem G0_five_halves_gt : (1709 : ℝ) / 1000 < G0 (5 / 2) := by
  unfold G0; rw [ite_eq_right (by norm_num : ¬((5 / 2 : ℝ) ≤ 1))]
  simp only [min_self]
  have hb := log_rat_hi_of_div2 4 (x := 5 / 2) (by norm_num) (by norm_num)
  have hq : (1709 : ℚ) / 1000 <
      2 * (5 / 2) - 1 - (5 / 2) * ((693148 : ℚ) / 1000000 + log12HiQ 4 ((5 / 2) / 2)) := by
    norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
  have hqr : ((1709 : ℚ) / 1000 : ℝ) <
      (2 * (5 / 2 : ℚ) - 1 - (5 / 2) * ((693148 : ℚ) / 1000000 + log12HiQ 4 ((5 / 2) / 2)) : ℚ) := by
    exact_mod_cast hq
  push_cast at hb hqr ⊢; linarith

private lemma G0_core_mono :
    MonotoneOn (fun t : ℝ => 2 * t - 1 - t * Real.log t) (Set.Icc 1 (5 / 2)) := by
  let f : ℝ → ℝ := fun t => 2 * t - 1 - t * Real.log t
  have hhd : ∀ t ∈ Set.Icc (1 : ℝ) (5 / 2), HasDerivAt f (1 - Real.log t) t := by
    intro t ⟨ht1, _⟩
    have ht0 : t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).congr_deriv (by simp [ht0, add_comm])
    convert h1.sub h2 using 1; ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc 1 (5 / 2))
    (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hhd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      rw [interior_Icc] at ht
      have ⟨ht1, ht2⟩ := Set.Ioo_subset_Icc_self ht; rw [(hhd t ⟨ht1, ht2⟩).deriv]
      have hlog := Real.log_le_log (by linarith) ht2
      linarith [one_sub_log_five_halves_pos]

/-- `G₀` is monotonically nondecreasing on `(0, ∞)`. -/
theorem G0_mono : MonotoneOn G0 (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold G0
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · simp [ha1, hb1, hab]
    · simp only [ha1, hb1, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ min b (5 / 2) := le_min (le_of_not_ge hb1) (by norm_num)
      have h2 : min b (5 / 2) ≤ 5 / 2 := min_le_right b (5 / 2)
      have hm := G0_core_mono ⟨le_rfl, by norm_num⟩ ⟨h1, h2⟩ h1
      simp only [Real.log_one, mul_zero, sub_zero] at hm; linarith
  · have hb1 : ¬(b ≤ 1) := by linarith
    simp only [ha1, hb1, ↓reduceIte]
    have ha_l : (1 : ℝ) ≤ min a (5 / 2) := le_min (le_of_not_ge ha1) (by norm_num)
    have hb_l : (1 : ℝ) ≤ min b (5 / 2) := le_min (le_of_not_ge hb1) (by norm_num)
    exact G0_core_mono ⟨ha_l, min_le_right _ _⟩ ⟨hb_l, min_le_right _ _⟩ (min_le_min_right _ hab)

/-- `G₀(s) > 0` for all `s > 0`. -/
theorem G0_pos {s : ℝ} (hs : 0 < s) : 0 < G0 s := by
  by_cases h1 : s ≤ 1
  · unfold G0; rw [ite_eq_left h1]; exact hs
  · have hge := G0_mono (a := 1) (b := s) (by norm_num) hs (le_of_not_ge h1)
    have hg1 : G0 1 = 1 := by simp [G0]
    linarith

/-- `M₀(s)` is monotonically nonincreasing on `(0, ∞)`. -/
theorem M0_antitone : AntitoneOn M0 (Set.Ioi 0) :=
  fun _ ha _ hb hab => inv_anti₀ (G0_pos ha) (G0_mono ha hb hab)

/-- Certificate bridge: if `log(min s (5/2)) ≤ lhi` and `g_lo = 2 s₀ - 1 - s₀ lhi > 0`, then `M₀(s) ≤ 1/g_lo`. -/
theorem M0_le_of_log_hi {s lhi : ℝ} (hs : 0 < s) (hgt : 1 < s)
    (hlog : Real.log (min s (5 / 2)) ≤ lhi)
    (hpos : 0 < 2 * min s (5 / 2) - 1 - min s (5 / 2) * lhi) :
    M0 s ≤ (2 * min s (5 / 2) - 1 - min s (5 / 2) * lhi)⁻¹ := by
  unfold M0 G0; rw [ite_eq_right (not_le.mpr hgt)]
  have hs0_pos : 0 ≤ min s (5 / 2) := le_min hs.le (by norm_num)
  exact inv_anti₀ hpos (by nlinarith)

/-- Exact Appendix A bound `M₀(3/2) < 73/100`. -/
theorem M0_three_halves_lt : M0 (3 / 2) < (73 : ℝ) / 100 := by
  have hlog := (log_1_2_bounds 4 (v := 3 / 2) (by norm_num) (by norm_num)).2
  have hm : M0 (3 / 2) ≤
      (2 * (3 / 2 : ℝ) - 1 - (3 / 2 : ℝ) * (log12HiQ 4 (3 / 2) : ℝ))⁻¹ := by
    have := M0_le_of_log_hi (s := 3 / 2) (lhi := (log12HiQ 4 (3 / 2) : ℝ))
      (by norm_num) (by norm_num)
      (by
        rw [min_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)]
        have hcast : ((3 / 2 : ℚ) : ℝ) = (3 / 2 : ℝ) := by norm_num
        rwa [← hcast])
      (by
        norm_num [min_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)]
        have hq : 0 < 2 * (3 / 2 : ℚ) - 1 - (3 / 2) * log12HiQ 4 (3 / 2) := by
          norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
        have hr : (0 : ℝ) < ((2 * (3 / 2 : ℚ) - 1 - (3 / 2) * log12HiQ 4 (3 / 2) : ℚ) : ℝ) := by
          exact_mod_cast hq
        push_cast at hr; linarith)
    simpa [min_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)] using this
  have hq : (2 * (3 / 2 : ℚ) - 1 - (3 / 2) * log12HiQ 4 (3 / 2))⁻¹ < (73 : ℚ) / 100 := by
    norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
  have hqr : (((2 * (3 / 2 : ℚ) - 1 - (3 / 2) * log12HiQ 4 (3 / 2))⁻¹ : ℚ) : ℝ) <
      ((73 : ℚ) / 100 : ℝ) := by exact_mod_cast hq
  push_cast at hqr ⊢; linarith

end ChenPos
