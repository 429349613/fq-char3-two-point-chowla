import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Appendix A Smooth Ramp `w(t)` — Parametric V2 Definitions & Safety (Author: nap)
Parametrizes the 4-uniform ramp `w(p, t)` via `structure RampParams`, keeping strict
verbatim `A ≤ 45/100` (`lem:row-tworows-half` `L6211`), generalized `(alpha, beta)`,
and relaxed `U₁_left` killed by generalized `L6674` deletion against `H = [h0, 1/2]`.
-/

namespace ChenPosV2

/-- Parametric Appendix A ramp configuration (`ℚ`). -/
structure RampParams where
  c : ℚ
  h0 : ℚ
  B : ℚ
  C : ℚ
  A : ℚ
  r : ℚ
  l0 : ℚ
  rp : ℚ
  d : ℚ
  alpha : ℚ
  beta : ℚ
  deriving Repr

namespace RampParams

def b1 (p : RampParams) : ℚ := p.B - p.l0 - p.r / 2
def b2 (p : RampParams) : ℚ := p.B - p.r / 2
def b3 (p : RampParams) : ℚ := p.C + p.rp / 2
def b4 (p : RampParams) : ℚ := p.A - p.rp / 2
def m1 (p : RampParams) : ℚ := p.c - p.b2
def gamma (p : RampParams) : ℚ := p.m1 / p.l0
def eta (p : RampParams) : ℚ := (p.c - p.b3) / (p.b4 - p.b3)
def z (p : RampParams) : ℚ := (4997 / 10000 - p.A) / 3
def u1Left (p : RampParams) : ℚ := p.B - p.r - p.l0
def Dramp (p : RampParams) : ℚ := p.eta * (1 - p.eta) * (p.A - p.C - p.rp) ^ 2
def H1 (p : RampParams) : ℚ := (p.m1 * (p.m1 + p.l0) + p.Dramp + (p.rp ^ 2 - p.r ^ 2) / 12) / 2
def H2 (p : RampParams) (x : ℚ) : ℚ := ((p.c - x) ^ 2 + max 0 p.Dramp + p.rp ^ 2 / 12) / 2
def Jh (p : RampParams) : ℚ := ((1 / 2 - p.c) ^ 2 - (p.h0 - p.c) ^ 2) / 2

/-- Full validity & Appendix A / `L6674` / `lem:row-tworows-half` safety predicate (`ε = 1/10000`). -/
def Valid (p : RampParams) : Prop :=
  let eps : ℚ := 1 / 10000
  0 < p.B ∧ p.B < p.C ∧ p.C < p.c ∧ p.c ≤ p.h0 ∧ p.h0 ≤ 1 / 2 ∧
  0 < p.r ∧ p.r ≤ p.l0 ∧ 0 < p.rp ∧ 2 * p.rp ≤ p.A - p.C ∧ 0 < p.d ∧
  p.A ≤ 45 / 100 ∧
  6 + eps ≤ 8 * p.h0 + 5 * p.C ∧
  p.d + 2 * p.A ≤ 1 - eps ∧ p.d ≤ 1 / 4 - eps ∧
  0 < p.z ∧ p.alpha * p.z < p.d ∧ 2 * p.z < p.d ∧
  (3 + 2 * p.alpha) * p.z < p.u1Left ∧
  1 - 2 * p.h0 + 6 * eps ≤ p.u1Left ∧
  1 < p.beta ∧ p.beta < p.alpha ∧ p.alpha ≤ 3 ∧ 2 * p.beta ≤ 3 ∧
  p.B + 3 * p.z < 4998 / 10000 ∧ p.A + p.alpha * p.z < 4998 / 10000 ∧
  4 * p.B ≤ 1 + p.h0 - eps ∧
  0 < p.gamma ∧ 1 ≤ p.eta ∧ p.c - p.B ≤ 2 * p.m1 ∧ p.H2 p.B ≤ p.H1

end RampParams

/-- Clean `M = 1000` ramp parameters for `p = 3` (`c = 0.492`, `h₀ = 0.496`). -/
def p3Params : RampParams :=
  { c := 492 / 1000, h0 := 496 / 1000, B := 3738 / 10000, C := 4065 / 10000,
    A := 43 / 100, r := 343 / 10000, l0 := 1944 / 10000, rp := 7 / 1000,
    d := 1398 / 10000, alpha := 16 / 10, beta := 112 / 100 }

/-- Clean `M = 1000` ramp parameters for `p = 5` (`c = 0.482`, `h₀ = 0.496`). -/
def p5Params : RampParams := { p3Params with c := 482 / 1000 }

/-- Clean `M = 1000` ramp parameters for `p = 7` (`c = 0.476`, `h₀ = 0.496`). -/
def p7Params : RampParams := { p3Params with c := 476 / 1000 }

/-- Clean `M = 1000` ramp parameters for all odd `p ≥ 3` (`c = 0.460`, `h₀ = 0.496`). -/
def allOddParams : RampParams :=
  { c := 46 / 100, h0 := 496 / 1000, B := 3738 / 10000, C := 4065 / 10000,
    A := 43 / 100, r := 336 / 10000, l0 := 1905 / 10000, rp := 7 / 1000,
    d := 1398 / 10000, alpha := 17 / 10, beta := 115 / 100 }

theorem p3Params_valid : p3Params.Valid := by
  simp only [RampParams.Valid, RampParams.b2, RampParams.b3, RampParams.b4, RampParams.m1,
    RampParams.gamma, RampParams.eta, RampParams.z, RampParams.u1Left, RampParams.Dramp,
    RampParams.H1, RampParams.H2]
  norm_num [p3Params]

theorem p5Params_valid : p5Params.Valid := by
  simp only [RampParams.Valid, RampParams.b2, RampParams.b3, RampParams.b4, RampParams.m1,
    RampParams.gamma, RampParams.eta, RampParams.z, RampParams.u1Left, RampParams.Dramp,
    RampParams.H1, RampParams.H2]
  norm_num [p5Params, p3Params]

theorem p7Params_valid : p7Params.Valid := by
  simp only [RampParams.Valid, RampParams.b2, RampParams.b3, RampParams.b4, RampParams.m1,
    RampParams.gamma, RampParams.eta, RampParams.z, RampParams.u1Left, RampParams.Dramp,
    RampParams.H1, RampParams.H2]
  norm_num [p7Params, p3Params]

theorem allOddParams_valid : allOddParams.Valid := by
  simp only [RampParams.Valid, RampParams.b2, RampParams.b3, RampParams.b4, RampParams.m1,
    RampParams.gamma, RampParams.eta, RampParams.z, RampParams.u1Left, RampParams.Dramp,
    RampParams.H1, RampParams.H2]
  norm_num [allOddParams]

/-- Uniform-averaged tail kernel `E₊(lo, hi, t)` over `ℝ`. -/
noncomputable def Epos (lo hi t : ℝ) : ℝ :=
  if hi ≤ t then 0
  else if t ≤ lo then (lo + hi) / 2 - t
  else (hi - t) ^ 2 / (2 * (hi - lo))

/-- Parametric 4-uniform ramp `w(p, t)` over `ℝ`. -/
noncomputable def wRamp (p : RampParams) (t : ℝ) : ℝ :=
  (p.gamma : ℝ) * Epos ((p.B - p.l0 - p.r : ℚ) : ℝ) ((p.B - p.l0 : ℚ) : ℝ) t -
  (1 + (p.gamma : ℝ)) * Epos ((p.B - p.r : ℚ) : ℝ) (p.B : ℝ) t +
  (1 - (p.eta : ℝ)) * Epos (p.C : ℝ) ((p.C + p.rp : ℚ) : ℝ) t +
  (p.eta : ℝ) * Epos ((p.A - p.rp : ℚ) : ℝ) (p.A : ℝ) t

lemma Epos_zero_of_ge {lo hi t : ℝ} (h : hi ≤ t) : Epos lo hi t = 0 := by
  unfold Epos; exact ite_eq_left h

lemma Epos_lin_of_le {lo hi t : ℝ} (hlh : lo < hi) (h : t ≤ lo) :
    Epos lo hi t = (lo + hi) / 2 - t := by
  unfold Epos; rw [ite_eq_right (by linarith), ite_eq_left h]

lemma Epos_quad_of_mem {lo hi t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    Epos lo hi t = (hi - t) ^ 2 / (2 * (hi - lo)) := by
  unfold Epos
  by_cases hh : hi ≤ t
  · rw [ite_eq_left hh, show t = hi by linarith]; ring
  · rw [ite_eq_right hh]
    by_cases hl : t ≤ lo
    · rw [ite_eq_left hl, show t = lo by linarith]; field_simp [show hi - lo ≠ 0 by linarith]; ring
    · rw [ite_eq_right hl]

private lemma ramp_key_eqs (p : RampParams) (hp : p.Valid) :
    (p.gamma : ℝ) * ((p.b1 : ℝ) - (p.b2 : ℝ)) = -(p.m1 : ℝ) ∧
    (p.gamma : ℝ) * (p.l0 : ℝ) = (p.m1 : ℝ) ∧
    (p.eta : ℝ) * ((p.b4 : ℝ) - (p.b3 : ℝ)) = (p.c : ℝ) - (p.b3 : ℝ) := by
  have hl0 : (p.l0 : ℝ) ≠ 0 := by
    have : 0 < p.l0 := lt_of_lt_of_le hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
    exact_mod_cast this.ne'
  have hb34 : (p.b4 : ℝ) - (p.b3 : ℝ) ≠ 0 := by
    have hrp : 0 < p.rp := hp.2.2.2.2.2.2.2.1
    have h2rp : 2 * p.rp ≤ p.A - p.C := hp.2.2.2.2.2.2.2.2.1
    have : 0 < p.b4 - p.b3 := by unfold RampParams.b4 RampParams.b3; linarith
    exact_mod_cast this.ne'
  have hg : (p.gamma : ℝ) = (p.m1 : ℝ) / (p.l0 : ℝ) := by unfold RampParams.gamma; push_cast; ring
  have he : (p.eta : ℝ) = ((p.c : ℝ) - (p.b3 : ℝ)) / ((p.b4 : ℝ) - (p.b3 : ℝ)) := by
    unfold RampParams.eta; push_cast; ring
  have hb : (p.b1 : ℝ) - (p.b2 : ℝ) = -(p.l0 : ℝ) := by
    unfold RampParams.b1 RampParams.b2; push_cast; ring
  exact ⟨by rw [hb, hg]; field_simp [hl0], by rw [hg]; field_simp [hl0],
    by rw [he]; field_simp [hb34]⟩

/-- Support property: `w(p, t) = 0` outside `[B - l₀ - r, A]`. -/
theorem wRamp_supp (p : RampParams) (hp : p.Valid) {t : ℝ}
    (h : t ≤ ((p.B - p.l0 - p.r : ℚ) : ℝ) ∨ (p.A : ℝ) ≤ t) :
    wRamp p t = 0 := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hBC : (p.B : ℝ) < (p.C : ℝ) := by exact_mod_cast hp.2.1
  have ⟨_, hgl, heb⟩ := ramp_key_eqs p hp
  unfold RampParams.m1 RampParams.b2 at hgl
  unfold RampParams.b3 RampParams.b4 at heb
  push_cast at hgl heb
  unfold wRamp; push_cast at h ⊢
  rcases h with hl | hr_t
  · rw [Epos_lin_of_le (by linarith) hl, Epos_lin_of_le (by linarith) (by linarith),
        Epos_lin_of_le (by linarith) (by linarith), Epos_lin_of_le (by linarith) (by linarith)]
    linear_combination -hgl + heb
  · rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_zero_of_ge hr_t]; ring

/-- Exact match: `w(p, t) = c - t` identically on `[B, C]`. -/
theorem wRamp_eq_on_BC (p : RampParams) (hp : p.Valid) {t : ℝ}
    (hB : (p.B : ℝ) ≤ t) (hC : t ≤ (p.C : ℝ)) :
    wRamp p t = (p.c : ℝ) - t := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have ⟨_, _, heb⟩ := ramp_key_eqs p hp
  unfold RampParams.b3 RampParams.b4 at heb; push_cast at heb
  unfold wRamp; push_cast
  rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge hB,
      Epos_lin_of_le (by linarith) hC, Epos_lin_of_le (by linarith) (by linarith)]
  linear_combination heb

/-- Nonnegativity `w(p, t) ≥ 0` on all of `ℝ` for every valid `RampParams` (`γ > 0`, `η ≥ 1`). -/
theorem wRamp_nonneg (p : RampParams) (hp : p.Valid) (t : ℝ) : 0 ≤ wRamp p t := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hBC : (p.B : ℝ) < (p.C : ℝ) := by exact_mod_cast hp.2.1
  have hCc : (p.C : ℝ) < (p.c : ℝ) := by exact_mod_cast hp.2.2.1
  have hgam : (0 : ℝ) < (p.gamma : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heta1 : (1 : ℝ) ≤ (p.eta : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heta : (0 : ℝ) < (p.eta : ℝ) := by linarith
  have ⟨_, hgl, heb⟩ := ramp_key_eqs p hp
  unfold RampParams.m1 RampParams.b2 at hgl
  unfold RampParams.b3 RampParams.b4 at heb
  push_cast at hgl heb
  have hr_ne : (p.r : ℝ) ≠ 0 := hr.ne'
  have hrp_ne : (p.rp : ℝ) ≠ 0 := hrp.ne'
  have hlin0 : (p.gamma : ℝ) * ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ) / 2 - t) -
      (1 + (p.gamma : ℝ)) * ((p.B : ℝ) - (p.r : ℝ) / 2 - t) +
      (1 - (p.eta : ℝ)) * ((p.C : ℝ) + (p.rp : ℝ) / 2 - t) +
      (p.eta : ℝ) * ((p.A : ℝ) - (p.rp : ℝ) / 2 - t) = 0 := by
    linear_combination -hgl + heb
  by_cases h1 : t ≤ ((p.B - p.l0 - p.r : ℚ) : ℝ)
  · rw [wRamp_supp p hp (Or.inl h1)]
  by_cases h2 : t ≤ ((p.B - p.l0 : ℚ) : ℝ)
  · unfold wRamp; push_cast at h1 h2 ⊢
    rw [Epos_quad_of_mem (by linarith) h2, Epos_lin_of_le (by linarith) (by linarith),
        Epos_lin_of_le (by linarith) (by linarith), Epos_lin_of_le (by linarith) (by linarith)]
    have hdiff : ((p.B : ℝ) - (p.l0 : ℝ) - t) ^ 2 /
          (2 * (((p.B : ℝ) - (p.l0 : ℝ)) - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ)))) -
        ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ) / 2 - t) =
        (t - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ))) ^ 2 / (2 * (p.r : ℝ)) := by
      field_simp [hr_ne]; ring
    have heq : (p.gamma : ℝ) * (((p.B : ℝ) - (p.l0 : ℝ) - t) ^ 2 / (2 * (((p.B : ℝ) - (p.l0 : ℝ)) - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ))))) -
        (1 + (p.gamma : ℝ)) * ((((p.B : ℝ) - (p.r : ℝ)) + (p.B : ℝ)) / 2 - t) +
        (1 - (p.eta : ℝ)) * (((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - t) +
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) =
        (p.gamma : ℝ) * (t - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ))) ^ 2 / (2 * (p.r : ℝ)) := by
      linear_combination hlin0 + (p.gamma : ℝ) * hdiff
    rw [heq]; positivity
  by_cases h3 : t ≤ ((p.B - p.r : ℚ) : ℝ)
  · unfold wRamp; push_cast at h2 h3 ⊢
    rw [Epos_zero_of_ge (by linarith), Epos_lin_of_le (by linarith) h3,
        Epos_lin_of_le (by linarith) (by linarith), Epos_lin_of_le (by linarith) (by linarith)]
    have heq : (p.gamma : ℝ) * 0 - (1 + (p.gamma : ℝ)) * ((((p.B : ℝ) - (p.r : ℝ)) + (p.B : ℝ)) / 2 - t) +
        (1 - (p.eta : ℝ)) * (((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - t) +
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) =
        (p.gamma : ℝ) * (t - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ) / 2)) := by
      linear_combination hlin0
    rw [heq]; exact mul_nonneg hgam.le (by linarith)
  by_cases h4 : t ≤ (p.B : ℝ)
  · unfold wRamp; push_cast at h3 h4 ⊢
    rw [Epos_zero_of_ge (by linarith), Epos_quad_of_mem (by linarith) h4,
        Epos_lin_of_le (by linarith) (by linarith), Epos_lin_of_le (by linarith) (by linarith)]
    have hs1 : 0 ≤ (p.B : ℝ) - t := by linarith
    have hs2 : 0 ≤ t - ((p.B : ℝ) - (p.r : ℝ)) := by linarith
    have hBC_tail : (1 - (p.eta : ℝ)) * (((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - t) +
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) = (p.c : ℝ) - t := by
      linear_combination heb
    have hstep : (p.gamma : ℝ) * 0 -
        (1 + (p.gamma : ℝ)) * (((p.B : ℝ) - t) ^ 2 / (2 * ((p.B : ℝ) - ((p.B : ℝ) - (p.r : ℝ))))) +
        (1 - (p.eta : ℝ)) * (((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - t) +
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) =
        ((p.c : ℝ) - t) - (1 + (p.gamma : ℝ)) * (((p.B : ℝ) - t) ^ 2 / (2 * (p.r : ℝ))) := by
      rw [show (p.B : ℝ) - ((p.B : ℝ) - (p.r : ℝ)) = (p.r : ℝ) by ring]
      linear_combination hBC_tail
    have hquad_id : ((p.c : ℝ) - t) - (1 + (p.gamma : ℝ)) * (((p.B : ℝ) - t) ^ 2 / (2 * (p.r : ℝ))) =
        (((p.B : ℝ) - t) / (p.r : ℝ)) * ((p.gamma : ℝ) * ((p.l0 : ℝ) - (p.r : ℝ) / 2)) +
        ((t - ((p.B : ℝ) - (p.r : ℝ))) / (p.r : ℝ)) * ((p.c : ℝ) - (p.B : ℝ)) +
        ((1 + (p.gamma : ℝ)) / (2 * (p.r : ℝ))) * (((p.B : ℝ) - t) * (t - ((p.B : ℝ) - (p.r : ℝ)))) := by
      field_simp [hr_ne]; linear_combination ((p.B : ℝ) - t) * (-2 * hgl)
    rw [hstep, hquad_id]
    have t1 : 0 ≤ (((p.B : ℝ) - t) / (p.r : ℝ)) * ((p.gamma : ℝ) * ((p.l0 : ℝ) - (p.r : ℝ) / 2)) :=
      mul_nonneg (div_nonneg hs1 hr.le) (mul_nonneg hgam.le (by linarith))
    have t2 : 0 ≤ ((t - ((p.B : ℝ) - (p.r : ℝ))) / (p.r : ℝ)) * ((p.c : ℝ) - (p.B : ℝ)) :=
      mul_nonneg (div_nonneg hs2 hr.le) (by linarith)
    have t3 : 0 ≤ ((1 + (p.gamma : ℝ)) / (2 * (p.r : ℝ))) * (((p.B : ℝ) - t) * (t - ((p.B : ℝ) - (p.r : ℝ)))) :=
      mul_nonneg (by positivity) (mul_nonneg hs1 hs2)
    linarith
  by_cases h5 : t ≤ (p.C : ℝ)
  · rw [wRamp_eq_on_BC p hp (le_of_not_ge h4) h5]; linarith
  by_cases h6 : t ≤ ((p.C + p.rp : ℚ) : ℝ)
  · unfold wRamp; push_cast at h5 h6 ⊢
    rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_quad_of_mem (by linarith) h6, Epos_lin_of_le (by linarith) (by linarith)]
    have hs1 : 0 ≤ (p.C : ℝ) + (p.rp : ℝ) - t := by linarith
    have hs2 : 0 ≤ t - (p.C : ℝ) := by linarith
    have hq_id : (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) +
        (1 - (p.eta : ℝ)) * ((((p.C : ℝ) + (p.rp : ℝ)) - t) ^ 2 / (2 * (p.rp : ℝ))) =
        (((p.C : ℝ) + (p.rp : ℝ) - t) / (p.rp : ℝ)) * ((p.c : ℝ) - (p.C : ℝ)) +
        ((t - (p.C : ℝ)) / (p.rp : ℝ)) * ((p.eta : ℝ) * ((p.A : ℝ) - (p.C : ℝ) - 3 * (p.rp : ℝ) / 2)) +
        (((p.eta : ℝ) - 1) / (2 * (p.rp : ℝ))) * (((p.C : ℝ) + (p.rp : ℝ) - t) * (t - (p.C : ℝ))) := by
      field_simp [hrp_ne]
      have hsub : (p.c : ℝ) - (p.C : ℝ) = (p.eta : ℝ) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) + (p.rp : ℝ) / 2 := by
        linear_combination -heb
      rw [hsub]; ring
    have hstep : (p.gamma : ℝ) * 0 - (1 + (p.gamma : ℝ)) * 0 +
        (1 - (p.eta : ℝ)) * ((((p.C : ℝ) + (p.rp : ℝ)) - t) ^ 2 / (2 * (((p.C : ℝ) + (p.rp : ℝ)) - (p.C : ℝ)))) +
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) =
        (p.eta : ℝ) * ((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t) +
        (1 - (p.eta : ℝ)) * ((((p.C : ℝ) + (p.rp : ℝ)) - t) ^ 2 / (2 * (p.rp : ℝ))) := by
      rw [show (p.C : ℝ) + (p.rp : ℝ) - (p.C : ℝ) = (p.rp : ℝ) by ring]; ring
    rw [hstep, hq_id]
    have t1 : 0 ≤ (((p.C : ℝ) + (p.rp : ℝ) - t) / (p.rp : ℝ)) * ((p.c : ℝ) - (p.C : ℝ)) :=
      mul_nonneg (div_nonneg hs1 hrp.le) (by linarith)
    have t2 : 0 ≤ ((t - (p.C : ℝ)) / (p.rp : ℝ)) * ((p.eta : ℝ) * ((p.A : ℝ) - (p.C : ℝ) - 3 * (p.rp : ℝ) / 2)) :=
      mul_nonneg (div_nonneg hs2 hrp.le) (mul_nonneg heta.le (by linarith))
    have t3 : 0 ≤ (((p.eta : ℝ) - 1) / (2 * (p.rp : ℝ))) * (((p.C : ℝ) + (p.rp : ℝ) - t) * (t - (p.C : ℝ))) :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) (mul_nonneg hs1 hs2)
    linarith
  by_cases h7 : t ≤ ((p.A - p.rp : ℚ) : ℝ)
  · unfold wRamp; push_cast at h6 h7 ⊢
    rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_lin_of_le (by linarith) h7]
    simp only [mul_zero, sub_zero, zero_add]
    exact mul_nonneg heta.le (by linarith)
  by_cases h8 : t ≤ (p.A : ℝ)
  · unfold wRamp; push_cast at h7 h8 ⊢
    rw [Epos_zero_of_ge (by linarith), Epos_zero_of_ge (by linarith),
        Epos_zero_of_ge (by linarith), Epos_quad_of_mem (by linarith) h8]
    simp only [mul_zero, sub_zero, zero_add]
    exact mul_nonneg heta.le (div_nonneg (sq_nonneg _) (by linarith))
  · rw [wRamp_supp p hp (Or.inr (le_of_not_ge h8))]

end ChenPosV2
