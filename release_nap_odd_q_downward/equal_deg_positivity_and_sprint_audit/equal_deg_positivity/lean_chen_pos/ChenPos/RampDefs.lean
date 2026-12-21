import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A Smooth Ramp `w(t)` Definitions & Safety (Author: nap)
Defines the 4-uniform ramp `w(t)` matching `c - t` on `[B, C] = [0.360, 0.417]`,
supported on `[0.254, 0.440]`, with exact rational parameters `m₁, γ, η, D, H₁, H₂`.
Proves `wRamp_eq_on_BC`, `wRamp_nonneg`, `wRamp_supp`, and all Appendix A safety inequalities.
-/

namespace ChenPos

/-- Appendix A rational parameters. -/
def cA : ℚ := 46 / 100
def BA : ℚ := 360 / 1000
def CA : ℚ := 417 / 1000
def AA : ℚ := 440 / 1000
def rA : ℚ := 26 / 1000
def l0A : ℚ := 80 / 1000
def rpA : ℚ := 5 / 1000
def dA : ℚ := 119 / 1000
def zA : ℚ := (4997 / 10000 - AA) / 3
def alphaA : ℚ := 2
def betaA : ℚ := 121 / 100

def b1A : ℚ := BA - l0A - rA / 2
def b2A : ℚ := BA - rA / 2
def b3A : ℚ := CA + rpA / 2
def b4A : ℚ := AA - rpA / 2
def m1A : ℚ := cA - b2A
def gammaA : ℚ := m1A / l0A
def etaA : ℚ := (cA - b3A) / (b4A - b3A)
def DrampA : ℚ := etaA * (1 - etaA) * (AA - CA - rpA) ^ 2
def H1A : ℚ := (m1A * (m1A + l0A) + DrampA + (rpA ^ 2 - rA ^ 2) / 12) / 2
def H2A (x : ℚ) : ℚ := ((cA - x) ^ 2 + max 0 DrampA + rpA ^ 2 / 12) / 2

theorem appA_exact_params :
    zA = 199 / 10000 ∧ m1A = 113 / 1000 ∧ gammaA = 113 / 80 ∧
    etaA = 9 / 4 ∧ DrampA = -729 / 800000 ∧ H1A = 41687 / 4000000 := by
  norm_num [zA, m1A, gammaA, etaA, DrampA, H1A, cA, BA, CA, AA, rA, l0A, rpA, b2A, b3A, b4A]

theorem appA_safety :
    BA < CA ∧ CA < cA ∧ 2 * rpA ≤ AA - CA ∧ rA ≤ l0A ∧ 0 < etaA ∧
    BA - rA - l0A > 7 * zA ∧ 2 * zA < dA ∧ dA + 2 * AA < 1 ∧ dA < 1 / 4 ∧
    8 * (49 / 100 : ℚ) + 5 * CA > 6 ∧
    (26 / 100 : ℚ) < (1 + 24 / 100) / 4 ∧ (26 / 100 : ℚ) + 2 * BA < 1 ∧
    cA - BA ≤ 2 * m1A ∧ rpA < zA / 2 := by
  norm_num [cA, BA, CA, AA, rA, l0A, rpA, dA, zA, b2A, b3A, b4A, m1A, etaA]

/-- Uniform-averaged tail kernel `E₊(lo, hi, t)` over `ℝ`. -/
noncomputable def Epos (lo hi t : ℝ) : ℝ :=
  if hi ≤ t then 0
  else if t ≤ lo then (lo + hi) / 2 - t
  else (hi - t) ^ 2 / (2 * (hi - lo))

/-- Appendix A 4-uniform ramp `w(t)` over `ℝ`. -/
noncomputable def wRamp (t : ℝ) : ℝ :=
  (gammaA : ℝ) * Epos ((BA - l0A - rA : ℚ) : ℝ) ((BA - l0A : ℚ) : ℝ) t -
  (1 + (gammaA : ℝ)) * Epos ((BA - rA : ℚ) : ℝ) (BA : ℝ) t +
  (1 - (etaA : ℝ)) * Epos (CA : ℝ) ((CA + rpA : ℚ) : ℝ) t +
  (etaA : ℝ) * Epos ((AA - rpA : ℚ) : ℝ) (AA : ℝ) t

private lemma Epos_zero_of_ge {lo hi t : ℝ} (h : hi ≤ t) : Epos lo hi t = 0 := by
  unfold Epos; exact ite_eq_left h

private lemma Epos_lin_of_le {lo hi t : ℝ} (hlh : lo < hi) (h : t ≤ lo) :
    Epos lo hi t = (lo + hi) / 2 - t := by
  unfold Epos; rw [ite_eq_right (by linarith), ite_eq_left h]

private lemma Epos_quad_of_mem {lo hi t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    Epos lo hi t = (hi - t) ^ 2 / (2 * (hi - lo)) := by
  unfold Epos
  by_cases hh : hi ≤ t
  · rw [ite_eq_left hh, show t = hi by linarith]; ring
  · rw [ite_eq_right hh]
    by_cases hl : t ≤ lo
    · rw [ite_eq_left hl, show t = lo by linarith]; field_simp [show hi - lo ≠ 0 by linarith]; ring
    · rw [ite_eq_right hl]

private lemma wRamp_eq_explicit (t : ℝ) :
    wRamp t = 113 / 80 * Epos (127 / 500) (7 / 25) t - 193 / 80 * Epos (167 / 500) (9 / 25) t -
      5 / 4 * Epos (417 / 1000) (211 / 500) t + 9 / 4 * Epos (87 / 200) (11 / 25) t := by
  unfold wRamp; norm_num [BA, CA, AA, rA, l0A, rpA, gammaA, etaA, m1A, cA, b2A, b3A, b4A]; ring

/-- `w(t) = 0` outside `[B - l₀ - r, A] = [0.254, 0.440]`. -/
theorem wRamp_supp {t : ℝ} (h : t ≤ ((BA - l0A - rA : ℚ) : ℝ) ∨ (AA : ℝ) ≤ t) :
    wRamp t = 0 := by
  rw [wRamp_eq_explicit]; norm_num [BA, l0A, rA, AA] at h
  rcases h with hl | hr
  · rw [Epos_lin_of_le (by norm_num) hl, Epos_lin_of_le (by norm_num) (by linarith),
        Epos_lin_of_le (by norm_num) (by linarith), Epos_lin_of_le (by norm_num) (by linarith)]; ring
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_zero_of_ge hr]; ring

/-- `w(t) = c - t` identically on `[B, C] = [0.360, 0.417]`. -/
theorem wRamp_eq_on_BC {t : ℝ} (hB : (BA : ℝ) ≤ t) (hC : t ≤ (CA : ℝ)) :
    wRamp t = (cA : ℝ) - t := by
  rw [wRamp_eq_explicit]; norm_num [BA, CA, cA] at hB hC ⊢
  rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge hB,
      Epos_lin_of_le (by norm_num) hC, Epos_lin_of_le (by norm_num) (by linarith)]; ring

/-- `w(t) ≥ 0` everywhere on `ℝ` (exact 9-interval check). -/
theorem wRamp_nonneg (t : ℝ) : 0 ≤ wRamp t := by
  rw [wRamp_eq_explicit]
  by_cases h1 : t ≤ 127 / 500
  · rw [Epos_lin_of_le (by norm_num) h1, Epos_lin_of_le (by norm_num) (by linarith),
        Epos_lin_of_le (by norm_num) (by linarith), Epos_lin_of_le (by norm_num) (by linarith)]; linarith
  by_cases h2 : t ≤ 7 / 25
  · rw [Epos_quad_of_mem (by linarith) h2, Epos_lin_of_le (by norm_num) (by linarith),
        Epos_lin_of_le (by norm_num) (by linarith), Epos_lin_of_le (by norm_num) (by linarith)]
    have heq : 113 / 80 * ((7 / 25 - t) ^ 2 / (2 * (7 / 25 - 127 / 500))) -
        193 / 80 * ((167 / 500 + 9 / 25) / 2 - t) -
        5 / 4 * ((417 / 1000 + 211 / 500) / 2 - t) +
        9 / 4 * ((87 / 200 + 11 / 25) / 2 - t) = 2825 / 104 * (t - 127 / 500) ^ 2 := by ring
    rw [heq]; positivity
  by_cases h3 : t ≤ 167 / 500
  · rw [Epos_zero_of_ge (by linarith), Epos_lin_of_le (by norm_num) h3,
        Epos_lin_of_le (by norm_num) (by linarith), Epos_lin_of_le (by norm_num) (by linarith)]; linarith
  by_cases h4 : t ≤ 9 / 25
  · rw [Epos_zero_of_ge (by linarith), Epos_quad_of_mem (by linarith) h4,
        Epos_lin_of_le (by norm_num) (by linarith), Epos_lin_of_le (by norm_num) (by linarith)]
    have heq : -193 / 80 * ((9 / 25 - t) ^ 2 / (2 * (9 / 25 - 167 / 500))) -
        5 / 4 * ((417 / 1000 + 211 / 500) / 2 - t) +
        9 / 4 * ((87 / 200 + 11 / 25) / 2 - t) =
        (4825 / 104) * (9 / 25 - t) * (t - 167 / 500) +
        1 / 10 * ((t - 167 / 500) / (13 / 500)) + (7571 / 80000) * ((9 / 25 - t) / (13 / 500)) := by ring
    have ha : 0 ≤ 9 / 25 - t := by linarith
    have hb : 0 ≤ t - 167 / 500 := by linarith
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4825 / 104) ha) hb]
  by_cases h5 : t ≤ 417 / 1000
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_lin_of_le (by norm_num) h5, Epos_lin_of_le (by norm_num) (by linarith)]; linarith
  by_cases h6 : t ≤ 211 / 500
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_quad_of_mem (by linarith) h6, Epos_lin_of_le (by norm_num) (by linarith)]
    have heq : -(5 / 4 * ((211 / 500 - t) ^ 2 / (2 * (211 / 500 - 417 / 1000)))) +
        9 / 4 * ((87 / 200 + 11 / 25) / 2 - t) =
        125 * (211 / 500 - t) * (t - 417 / 1000) +
        (279 / 40) * (t - 417 / 1000) + (43 / 5) * (211 / 500 - t) := by ring
    have ha : 0 ≤ 211 / 500 - t := by linarith
    have hb : 0 ≤ t - 417 / 1000 := by linarith
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 125) ha) hb]
  by_cases h7 : t ≤ 87 / 200
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_lin_of_le (by norm_num) h7]; linarith
  by_cases h8 : t ≤ 11 / 25
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_quad_of_mem (by linarith) h8]
    have heq : 9 / 4 * ((11 / 25 - t) ^ 2 / (2 * (11 / 25 - 87 / 200))) =
        225 * (11 / 25 - t) ^ 2 := by ring
    rw [heq]; positivity
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith)]; norm_num

end ChenPos
