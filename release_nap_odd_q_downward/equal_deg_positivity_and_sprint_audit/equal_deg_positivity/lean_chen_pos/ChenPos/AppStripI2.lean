import ChenPos.AppStripDefs
import Mathlib.Tactic.IntervalCases

/-!
# Appendix A Certified Upper Bound: I₂* < 3077/1000 (Author: nap)
All 30 M₀(s) and 5 Real.log queries verified via pure-ℕ checkers + kernel decide.
-/

namespace ChenPos

def i2Certs : List (ℕ × ℕ × ℕ × ℕ) := [
  (3296, 995, 916292, 58505), (1746, 995, 562341, 65670), (1296, 995, 264296, 79317),
  (3097, 995, 916292, 58505), (1547, 995, 441331, 70256), (1097, 995, 97592, 91123),
  (2898, 995, 916292, 58505), (1348, 995, 303635, 77031), (898, 995, 0, 110802),
  (2699, 995, 916292, 58505), (1149, 995, 143905, 87461), (699, 995, 0, 142347),
  (500, 199, 916292, 58505), (190, 199, 0, 104737), (100, 199, 0, 199000),
  (245821, 103679, 863305, 58995), (90821, 103679, 0, 114158), (45821, 103679, 0, 226270),
  (120821, 53929, 806643, 59753), (43321, 53929, 0, 124487), (20821, 53929, 0, 259013),
  (237463, 112037, 751184, 60722), (82463, 112037, 0, 135864), (37463, 112037, 0, 299061),
  (58321, 29054, 696807, 61884), (19571, 29054, 0, 148455), (8321, 29054, 0, 349165),
  (45821, 24079, 643403, 63230), (14821, 24079, 0, 162466), (5821, 24079, 0, 413658)
]

def i2Logs : List (ℕ × ℕ × ℕ) := [
  (521, 500, 41142), (542, 521, 39516), (563, 542, 38014), (584, 563, 36622), (605, 584, 35328)
]

def i2tN (k : ℕ) : ℕ := if k < 5 then (k + 1) * 100 else 500 + (k - 4) * 21
def i2xN (j : ℕ) : ℕ := if j = 0 then 360 else if j = 1 then 422 else 440
def i2T (k : ℕ) : ℚ := (i2tN k : ℚ) / 500
def i2X (j : ℕ) : ℚ := (i2xN j : ℚ) / 1000

def checkI2Entry (idx : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let tN := i2tN (idx / 3); let xN := i2xN (idx % 3)
  let num := 1249500 - 2500 * xN - 199 * tN
  let den := 199 * max tN 500
  checkM0 p.1 p.2.1 p.2.2.1 p.2.2.2 &&
    decide (0 < p.2.1 ∧ 2500 * xN + 199 * tN < 1249500 ∧ num * p.2.1 = p.1 * den)

theorem i2Certs_ok :
    (List.range 30).all (fun idx =>
      match i2Certs[idx]? with
      | some p => checkI2Entry idx p
      | none => false) = true := by
  decide

theorem i2Logs_ok : i2Logs.all (fun t => checkLog12Hi4 t.1 t.2.1 t.2.2 1000000) = true := by decide
private lemma i2_bound_pt (k j : ℕ) (hk : k < 10) (hj : j < 3) :
    UReal ((i2X j : ℝ) + 2 * (i2T k : ℝ) * (zA : ℝ)) (max (i2T k : ℝ) 1) ≤
      ((i2Certs.getD (3 * k + j) (0, 0, 0, 0)).2.2.2 : ℝ) / 100000 := by
  have hlen : i2Certs.length = 30 := by decide
  have hlt : 3 * k + j < 30 := by omega
  have hok := (List.all_eq_true.mp i2Certs_ok) (3 * k + j) (List.mem_range.mpr hlt)
  have hsome : i2Certs[3 * k + j]? = some (i2Certs[3 * k + j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [hsome] at hok; dsimp only [checkI2Entry] at hok
  have ⟨hc, hnat⟩ := Bool.and_eq_true _ _ |>.mp hok
  rw [show (3 * k + j) / 3 = k by omega, show (3 * k + j) % 3 = j by omega] at hnat
  have ⟨hDpos, hsub, heq_n⟩ := of_decide_eq_true hnat
  set p := i2Certs[3 * k + j]'(by omega)
  have hmax : max ((i2tN k : ℝ) / 500) (1 : ℝ) = ((max (i2tN k) 500 : ℕ) : ℝ) / 500 := by
    rw [show (1 : ℝ) = (500 : ℝ) / 500 by norm_num]
    by_cases h : i2tN k ≤ 500
    · have hr : (i2tN k : ℝ) / 500 ≤ 500 / 500 := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      rw [max_eq_right h, max_eq_right hr]; norm_num
    · have h' : 500 ≤ i2tN k := Nat.le_of_not_ge h
      have hr : (500 : ℝ) / 500 ≤ (i2tN k : ℝ) / 500 := div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
      rw [max_eq_left h', max_eq_left hr]
  have hden_ne : ((max (i2tN k) 500 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le (by decide : 0 < 500) (le_max_right _ _)).ne'
  have hD_ne : (p.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have heq_r : (4998 / 10000 - ((i2X j : ℝ) + 2 * (i2T k : ℝ) * (zA : ℝ))) /
      (2 * (zA : ℝ) * max (i2T k : ℝ) 1) = (p.1 : ℝ) / (p.2.1 : ℝ) := by
    unfold i2X i2T; norm_num [zA, AA]; rw [hmax]
    have hmul : ((1249500 - 2500 * i2xN j - 199 * i2tN k : ℕ) : ℝ) * (p.2.1 : ℝ) =
        (p.1 : ℝ) * (199 * ((max (i2tN k) 500 : ℕ) : ℝ)) := by
      have := congrArg (Nat.cast (R := ℝ)) heq_n
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this; exact this
    have hsub_r : ((1249500 - 2500 * i2xN j - 199 * i2tN k : ℕ) : ℝ) =
        1249500 - 2500 * (i2xN j : ℝ) - 199 * (i2tN k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub_r] at hmul
    rw [div_eq_div_iff (by positivity) hD_ne]; linarith
  unfold UReal; rw [heq_r]
  rw [show i2Certs.getD (3 * k + j) (0, 0, 0, 0) = p by simp [List.getD, hsome, p]]
  exact M0_le_of_check hc

def J2BoundQ (k : ℕ) : ℚ :=
  (2 * gammaA + 1) * (i2Certs.getD (3 * k) (0, 0, 0, 0)).2.2.2 / 100000 +
  |1 - etaA| * (i2Certs.getD (3 * k + 1) (0, 0, 0, 0)).2.2.2 / 100000 +
  etaA * (i2Certs.getD (3 * k + 2) (0, 0, 0, 0)).2.2.2 / 100000

private lemma J2Real_le_slice (k : ℕ) (hk : k < 10) : J2Real (i2T k : ℝ) ≤ (J2BoundQ k : ℝ) := by
  have h0 := i2_bound_pt k 0 hk (by omega); have h1 := i2_bound_pt k 1 hk (by omega)
  have h2 := i2_bound_pt k 2 hk (by omega)
  rw [show (i2X 0 : ℝ) = (BA : ℝ) by norm_num [i2X, i2xN, BA]] at h0
  rw [show (i2X 1 : ℝ) = (CA : ℝ) + (rpA : ℝ) by norm_num [i2X, i2xN, CA, rpA]] at h1
  rw [show (i2X 2 : ℝ) = (AA : ℝ) by norm_num [i2X, i2xN, AA]] at h2
  simp only [Nat.add_zero] at h0
  unfold J2Real J2BoundQ; push_cast
  have hc0 : (0 : ℝ) ≤ 2 * (gammaA : ℝ) + 1 := by norm_num [gammaA, m1A, cA, b2A, BA, rA, l0A]
  have hc1 : (0 : ℝ) ≤ |1 - (etaA : ℝ)| := abs_nonneg _
  have hc2 : (0 : ℝ) ≤ (etaA : ℝ) := by norm_num [etaA, cA, b3A, b4A, CA, AA, rpA]
  linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1,
    mul_le_mul_of_nonneg_left h2 hc2]

def i2BoundQ : ℚ :=
  (568 / 1000) *
    (((List.range 5).map (fun k : ℕ => ((((k : ℚ) + 1) / 5) ^ 2 - ((k : ℚ) / 5) ^ 2) / 2 * J2BoundQ k)).sum +
     ((List.range 5).map (fun k : ℕ => (((i2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * J2BoundQ (k + 5))).sum)

theorem I2Real_lt : I2Real < (3077 : ℝ) / 1000 := by
  have hlog : ∀ k : ℕ, k < 5 →
      Real.log ((1 + ((k : ℝ) + 1) * ((betaA : ℝ) - 1) / 5) / (1 + (k : ℝ) * ((betaA : ℝ) - 1) / 5)) ≤
      (((i2Logs.getD k (0, 0, 0)).2.2 : ℕ) : ℝ) / 1000000 := by
    intro k hk
    have hidx : k < i2Logs.length := by rw [show i2Logs.length = 5 by decide]; exact hk
    have hsome : i2Logs[k]? = some (i2Logs[k]'hidx) := List.getElem?_eq_getElem hidx
    have hok := log12Hi4_le_of_check ((List.all_eq_true.mp i2Logs_ok) _ (List.getElem_mem hidx))
    rw [show i2Logs.getD k (0, 0, 0) = i2Logs[k]'hidx by simp [List.getD, hsome]]
    have heq : (1 + ((k : ℝ) + 1) * ((betaA : ℝ) - 1) / 5) / (1 + (k : ℝ) * ((betaA : ℝ) - 1) / 5) =
        ((i2Logs[k]'hidx).1 : ℝ) / ((i2Logs[k]'hidx).2.1 : ℝ) := by
      interval_cases k <;> norm_num [i2Logs, betaA]
    rw [heq]; exact hok
  have hJ2nn_k : ∀ k : ℕ, k < 5 → 0 ≤ J2Real (i2T (k + 5) : ℝ) := fun k hk => by
    unfold J2Real UReal
    have hc0 : (0 : ℝ) ≤ 2 * (gammaA : ℝ) + 1 := by norm_num [gammaA, m1A, cA, b2A, BA, rA, l0A]
    have hc1 : (0 : ℝ) ≤ |1 - (etaA : ℝ)| := abs_nonneg _
    have hc2 : (0 : ℝ) ≤ (etaA : ℝ) := by norm_num [etaA, cA, b3A, b4A, CA, AA, rpA]
    have h0 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((BA : ℝ) + 2 * (i2T (k + 5) : ℝ) * (zA : ℝ))) /
        (2 * (zA : ℝ) * max (i2T (k + 5) : ℝ) 1))
      (by interval_cases k <;> norm_num [i2T, i2tN, BA, CA, AA, betaA, zA]))).le
    have h1 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((CA : ℝ) + (rpA : ℝ) + 2 * (i2T (k + 5) : ℝ) * (zA : ℝ))) /
        (2 * (zA : ℝ) * max (i2T (k + 5) : ℝ) 1))
      (by interval_cases k <;> norm_num [i2T, i2tN, BA, CA, AA, rpA, betaA, zA]))).le
    have h2 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((AA : ℝ) + 2 * (i2T (k + 5) : ℝ) * (zA : ℝ))) /
        (2 * (zA : ℝ) * max (i2T (k + 5) : ℝ) 1))
      (by interval_cases k <;> norm_num [i2T, i2tN, BA, CA, AA, betaA, zA]))).le
    exact add_nonneg (add_nonneg (mul_nonneg hc0 h0) (mul_nonneg hc1 h1)) (mul_nonneg hc2 h2)
  have hle : I2Real ≤ (i2BoundQ : ℝ) := by
    have s := fun k (hk : k < 10) => J2Real_le_slice k hk
    have hS0 := s 0 (by omega); have hS1 := s 1 (by omega); have hS2 := s 2 (by omega); have hS3 := s 3 (by omega); have hS4 := s 4 (by omega)
    have hS5 := s 5 (by omega); have hS6 := s 6 (by omega); have hS7 := s 7 (by omega); have hS8 := s 8 (by omega); have hS9 := s 9 (by omega)
    have hl := fun k (hk : k < 5) => mul_le_mul_of_nonneg_right (hlog k hk) (hJ2nn_k k hk)
    have hl0 := hl 0 (by omega); have hl1 := hl 1 (by omega); have hl2 := hl 2 (by omega); have hl3 := hl 3 (by omega); have hl4 := hl 4 (by omega)
    norm_num [i2T, i2tN, betaA, AA] at hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9 hl0 hl1 hl2 hl3 hl4
    unfold I2Real i2BoundQ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.range_succ,
      List.map_nil, List.map_append, List.map_cons, List.sum_nil,
      List.sum_append, List.sum_cons, add_zero]
    push_cast; norm_num [betaA, i2Logs, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero] at hl0 hl1 hl2 hl3 hl4 ⊢
    linarith
  have hq : i2BoundQ < 3077 / 1000 := by
    norm_num [i2BoundQ, J2BoundQ, i2Certs, i2Logs, List.range_succ, List.range_zero,
      List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      gammaA, m1A, etaA, cA, b2A, b3A, b4A, BA, CA, AA, rA, l0A, rpA]
  exact hle.trans_lt (by have := Rat.cast_lt (K := ℝ).mpr hq; push_cast at this; exact this)

end ChenPos
