import ChenPosV2.SelbergG0

/-!
# Exact `ℕ` Checkers for `Real.log` and `M₀` Certificates (Author: nap)
Proves `log12Hi4_le_of_check` and `M0_le_of_check` using kernel `decide` (zero `native_decide`).
-/

open Real

namespace ChenPos

/-- Exact `ℕ` checker for `log12HiQ 4 (p / q) ≤ lnum / lden` (`q ≤ p ≤ 2q`). -/
def checkLog12Hi4 (p q lnum lden : ℕ) : Bool :=
  let a := p - q; let b := p + q; let a2 := a * a; let b2 := b * b
  let D := 315 * b ^ 7 * (4 * p * q)
  let N := 8 * p * q * a * (315 * b2 ^ 3 + 105 * a2 * b2 ^ 2 + 63 * a2 ^ 2 * b2 + 45 * a2 ^ 3) +
    70 * a ^ 9
  decide (0 < q ∧ q ≤ p ∧ p ≤ 2 * q ∧ 0 < lden ∧ N * lden ≤ lnum * D)

lemma log12Hi4_le_of_check {p q lnum lden : ℕ} (h : checkLog12Hi4 p q lnum lden = true) :
    Real.log ((p : ℝ) / (q : ℝ)) ≤ (lnum : ℝ) / (lden : ℝ) := by
  have ⟨hq, hqp, hp2, hlpos, hND⟩ := of_decide_eq_true h
  have h1 : (1 : ℚ) ≤ (p : ℚ) / (q : ℚ) := (one_le_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hqp)
  have h2 : (p : ℚ) / (q : ℚ) ≤ 2 := (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hp2)
  have hb := (log_1_2_bounds 4 (v := (p : ℚ) / (q : ℚ)) h1 h2).2
  have hrat : log12HiQ 4 ((p : ℚ) / (q : ℚ)) ≤ (lnum : ℚ) / (lden : ℚ) := by
    let a := p - q; let b := p + q; let a2 := a * a; let b2 := b * b
    let D := 315 * b ^ 7 * (4 * p * q)
    let N := 8 * p * q * a * (315 * b2 ^ 3 + 105 * a2 * b2 ^ 2 + 63 * a2 ^ 2 * b2 + 45 * a2 ^ 3) +
      70 * a ^ 9
    have heq_w : ((p : ℚ) / (q : ℚ) - 1) / ((p : ℚ) / (q : ℚ) + 1) = (a : ℚ) / (b : ℚ) := by
      have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [a, b]; rw [Nat.cast_sub hqp, Nat.cast_add]; field_simp [hq', hb']
    have hdiff : (b : ℚ) ^ 2 - (a : ℚ) ^ 2 = 4 * (p : ℚ) * (q : ℚ) := by
      dsimp [a, b]; rw [Nat.cast_sub hqp, Nat.cast_add]; ring
    have heq : log12HiQ 4 ((p : ℚ) / (q : ℚ)) = (N : ℚ) / (D : ℚ) := by
      unfold log12HiQ log12LoQ; dsimp only
      rw [heq_w, show (1 - ((a : ℚ) / (b : ℚ)) ^ 2) = (4 * (p : ℚ) * (q : ℚ)) / (b : ℚ) ^ 2 by
        have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hb']; exact hdiff]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [N, D, a2, b2]; push_cast; field_simp [hp', hq', hb']; ring
    rw [heq]
    have hDp : (0 : ℚ) < (D : ℚ) := by
      dsimp [D]
      have : 0 < 315 * b ^ 7 * (4 * p * q) :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
          (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hq)
      exact Nat.cast_pos.mpr this
    have hlp : (0 : ℚ) < (lden : ℚ) := Nat.cast_pos.mpr hlpos
    exact (div_le_div_iff₀ hDp hlp).mpr (by exact_mod_cast hND)
  have hr : (log12HiQ 4 ((p : ℚ) / (q : ℚ)) : ℝ) ≤ (((lnum : ℚ) / (lden : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hrat
  push_cast at hb hr; exact hb.trans hr

/-- Exact `ℕ` checker for `M₀(sN / sD) ≤ u / 100000`. -/
def checkM0 (sN sD lhiN u : ℕ) : Bool :=
  if sN ≤ sD then
    decide (0 < sN ∧ 0 < sD ∧ 100000 * sD ≤ u * sN)
  else
    let s0N := if 2 * sN ≤ 5 * sD then sN else 5
    let s0D := if 2 * sN ≤ 5 * sD then sD else 2
    let logOk :=
      if s0N ≤ 2 * s0D then checkLog12Hi4 s0N s0D lhiN 1000000
      else decide (693148 ≤ lhiN) && checkLog12Hi4 s0N (2 * s0D) (lhiN - 693148) 1000000
    logOk && decide (0 < sD ∧ s0N * lhiN + 1000000 * s0D < 2000000 * s0N ∧
      100000000000 * s0D ≤ u * (2000000 * s0N - 1000000 * s0D - s0N * lhiN))

theorem M0_le_of_check {sN sD lhiN u : ℕ} (h : checkM0 sN sD lhiN u = true) :
    M0 ((sN : ℝ) / (sD : ℝ)) ≤ (u : ℝ) / 100000 := by
  unfold checkM0 at h
  by_cases h1 : sN ≤ sD
  · rw [ite_eq_left h1] at h
    have ⟨hN, hD, hle⟩ := of_decide_eq_true h
    have hs_le1 : (sN : ℝ) / (sD : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast h1)
    unfold M0 G0; rw [ite_eq_left hs_le1, inv_div]
    have hq : (100000 : ℝ) * (sD : ℝ) ≤ (u : ℝ) * (sN : ℝ) := by exact_mod_cast hle
    exact (div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)).mpr (by linarith)
  · rw [ite_eq_right h1] at h; dsimp only at h
    have ⟨hlogOk, hrest⟩ := Bool.and_eq_true _ _ |>.mp h
    have ⟨hD, hgpos_n, hule⟩ := of_decide_eq_true hrest
    set s0N := if 2 * sN ≤ 5 * sD then sN else 5
    set s0D := if 2 * sN ≤ 5 * sD then sD else 2
    have hs0_eq : min ((sN : ℝ) / (sD : ℝ)) (5 / 2 : ℝ) = (s0N : ℝ) / (s0D : ℝ) := by
      dsimp only [s0N, s0D]; by_cases h52 : 2 * sN ≤ 5 * sD
      · rw [ite_eq_left h52, ite_eq_left h52, min_eq_left]
        have hq : (2 : ℝ) * (sN : ℝ) ≤ 5 * (sD : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr h52; push_cast at this; exact this
        exact (div_le_div_iff₀ (Nat.cast_pos.mpr hD) (by norm_num)).mpr (by linarith)
      · have hlt : 5 * sD < 2 * sN := Nat.lt_of_not_ge h52
        have hlt_r : (5 : ℝ) * (sD : ℝ) < (sN : ℝ) * 2 := by
          have := Nat.cast_lt (α := ℝ).mpr hlt; push_cast at this; linarith
        have hge52 : (5 : ℝ) / 2 ≤ (sN : ℝ) / (sD : ℝ) :=
          le_of_lt ((div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hD)).mpr hlt_r)
        rw [ite_eq_right h52, ite_eq_right h52]; push_cast; exact min_eq_right hge52
    have hlog : Real.log ((s0N : ℝ) / (s0D : ℝ)) ≤ (lhiN : ℝ) / 1000000 := by
      by_cases h2 : s0N ≤ 2 * s0D
      · rw [ite_eq_left h2] at hlogOk; exact log12Hi4_le_of_check hlogOk
      · rw [ite_eq_right h2] at hlogOk
        have ⟨hlge, hlchk⟩ := Bool.and_eq_true _ _ |>.mp hlogOk
        have hge : 693148 ≤ lhiN := of_decide_eq_true hlge
        have hstep := log12Hi4_le_of_check hlchk
        have hs0D_pos : (0 : ℝ) < (s0D : ℝ) := by
          dsimp [s0D]; split_ifs <;> [exact Nat.cast_pos.mpr hD; norm_num]
        have hmul : (s0N : ℝ) / (s0D : ℝ) = 2 * ((s0N : ℝ) / ((2 * s0D : ℕ) : ℝ)) := by
          push_cast; field_simp [hs0D_pos.ne']
        have hpos2 : (0 : ℝ) < (s0N : ℝ) / ((2 * s0D : ℕ) : ℝ) :=
          div_pos (by dsimp [s0N]; split_ifs <;> [exact Nat.cast_pos.mpr (by omega); norm_num])
            (by push_cast; linarith)
        rw [hmul, Real.log_mul (by norm_num) hpos2.ne']
        have hln2 := ln2_hi_lt; push_cast at hln2
        have hsub : ((lhiN - 693148 : ℕ) : ℝ) = (lhiN : ℝ) - 693148 := by
          rw [Nat.cast_sub hge]; norm_num
        rw [hsub] at hstep; linarith
    have hs0D_pos : (0 : ℝ) < (s0D : ℝ) := by
      dsimp [s0D]; split_ifs <;> [exact Nat.cast_pos.mpr hD; norm_num]
    have hs_gt : (1 : ℝ) < (sN : ℝ) / (sD : ℝ) :=
      (one_lt_div (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast Nat.lt_of_not_ge h1)
    have hgp : (s0N : ℝ) * (lhiN : ℝ) + 1000000 * (s0D : ℝ) < 2000000 * (s0N : ℝ) := by
      exact_mod_cast hgpos_n
    have hg_pos : 0 < 2 * ((s0N : ℝ) / (s0D : ℝ)) - 1 - ((s0N : ℝ) / (s0D : ℝ)) * ((lhiN : ℝ) / 1000000) := by
      rw [show 2 * ((s0N : ℝ) / (s0D : ℝ)) - 1 - ((s0N : ℝ) / (s0D : ℝ)) * ((lhiN : ℝ) / 1000000) =
          (2000000 * (s0N : ℝ) - 1000000 * (s0D : ℝ) - (s0N : ℝ) * (lhiN : ℝ)) / (1000000 * (s0D : ℝ)) by
          field_simp [hs0D_pos.ne']; ring]
      exact div_pos (by linarith) (by linarith)
    have hm := M0_le_of_log_hi (s := (sN : ℝ) / (sD : ℝ)) (lhi := (lhiN : ℝ) / 1000000)
      (by linarith) hs_gt (by rwa [hs0_eq]) (by rwa [hs0_eq])
    rw [hs0_eq] at hm; refine hm.trans ?_
    have hq : (100000000000 : ℝ) * (s0D : ℝ) ≤
        (u : ℝ) * (2000000 * (s0N : ℝ) - 1000000 * (s0D : ℝ) - (s0N : ℝ) * (lhiN : ℝ)) := by
      have hcast : ((100000000000 * s0D : ℕ) : ℝ) ≤
          ((u * (2000000 * s0N - 1000000 * s0D - s0N * lhiN) : ℕ) : ℝ) := by exact_mod_cast hule
      have hsub : ((2000000 * s0N - 1000000 * s0D - s0N * lhiN : ℕ) : ℝ) =
          2000000 * (s0N : ℝ) - 1000000 * (s0D : ℝ) - (s0N : ℝ) * (lhiN : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hcast; rwa [hsub] at hcast
    rw [show (2 * ((s0N : ℝ) / (s0D : ℝ)) - 1 - ((s0N : ℝ) / (s0D : ℝ)) * ((lhiN : ℝ) / 1000000))⁻¹ =
        (1000000 * (s0D : ℝ)) / (2000000 * (s0N : ℝ) - 1000000 * (s0D : ℝ) - (s0N : ℝ) * (lhiN : ℝ)) by
        field_simp [hs0D_pos.ne']; ring]
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

end ChenPos
