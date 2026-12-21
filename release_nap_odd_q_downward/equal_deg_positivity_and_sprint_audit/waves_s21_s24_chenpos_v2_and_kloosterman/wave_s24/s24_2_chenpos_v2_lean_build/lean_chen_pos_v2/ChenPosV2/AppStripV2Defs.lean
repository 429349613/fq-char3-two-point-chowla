import ChenPosV2.AppStripCheck
import ChenPosV2.RampV2Defs

/-!
# Appendix A Real Integrals `I₀*..I₃*` — Parametric V2 (`n_sub` arbitrary) (Author: nap)
Generalizes `AppStripDefs` to any `p : RampParams` and arbitrary subdivision count `nSub ≥ 1`.
-/

open scoped BigOperators
open Finset Real

namespace ChenPosV2

open ChenPos

noncomputable def UReal (p : RampParams) (x t : ℝ) : ℝ :=
  M0 ((4998 / 10000 - x) / (2 * (p.z : ℝ) * t))

noncomputable def H2Real (p : RampParams) (x : ℝ) : ℝ :=
  ((p.c : ℝ) - x) ^ 2 / 2 + (p.rp : ℝ) ^ 2 / 24

def tPt (p : RampParams) (nSub k : ℕ) : ℚ :=
  p.B + (k : ℚ) * (p.C - p.B) / (nSub : ℚ)

/-- Generalized Abel-summation upper bound on `∫_B^A U(x) (-dH(x))` with `nSub` equal steps on `[B, C]`. -/
noncomputable def TReal (p : RampParams) (nSub : ℕ) (U : ℝ → ℝ) (J : ℝ) (H : ℝ → ℝ) : ℝ :=
  (J - H (tPt p nSub 0 : ℝ)) * U (tPt p nSub 0 : ℝ) +
  (∑ k ∈ Finset.range nSub,
    (H (tPt p nSub k : ℝ) - H (tPt p nSub (k + 1) : ℝ)) * U (tPt p nSub (k + 1) : ℝ)) +
  H (p.C : ℝ) * U (p.A : ℝ)

noncomputable def J1Real (p : RampParams) (nSub : ℕ) (t : ℝ) : ℝ :=
  TReal p nSub (fun x => UReal p (x + t * (p.z : ℝ)) (max t (p.beta : ℝ)))
    (2 * (p.m1 : ℝ)) (fun x => (p.c : ℝ) - x)

noncomputable def J2Real (p : RampParams) (t : ℝ) : ℝ :=
  (2 * (p.gamma : ℝ) + 1) * UReal p ((p.B : ℝ) + 2 * t * (p.z : ℝ)) (max t 1) +
  |1 - (p.eta : ℝ)| * UReal p ((p.C : ℝ) + (p.rp : ℝ) + 2 * t * (p.z : ℝ)) (max t 1) +
  (p.eta : ℝ) * UReal p ((p.A : ℝ) + 2 * t * (p.z : ℝ)) (max t 1)

noncomputable def LReal (x lv : ℝ) : ℝ := if x ≤ lv then x / lv else 1 + Real.log (x / lv)

noncomputable def I0Real (p : RampParams) (nSub : ℕ) : ℝ :=
  (568 / 1000 : ℝ) / ((p.alpha : ℝ) * (p.z : ℝ)) ^ 2 *
    TReal p nSub (fun x => UReal p x (p.alpha : ℝ)) (p.H1 : ℝ) (H2Real p)

noncomputable def I1Real (p : RampParams) (nSub : ℕ) : ℝ :=
  (568 / 1000 : ℝ) / (p.z : ℝ) *
    ((∑ k ∈ Finset.range nSub,
        ((p.beta : ℝ) / (nSub : ℝ)) / (p.beta : ℝ) ^ 2 *
        J1Real p nSub ((k + 1 : ℝ) * (p.beta : ℝ) / (nSub : ℝ))) +
     (∑ k ∈ Finset.range nSub,
        (1 / ((p.beta : ℝ) + (k : ℝ) * ((p.alpha : ℝ) - (p.beta : ℝ)) / (nSub : ℝ)) -
         1 / ((p.beta : ℝ) + (k + 1 : ℝ) * ((p.alpha : ℝ) - (p.beta : ℝ)) / (nSub : ℝ))) *
        J1Real p nSub ((p.beta : ℝ) + (k + 1 : ℝ) * ((p.alpha : ℝ) - (p.beta : ℝ)) / (nSub : ℝ))))

noncomputable def I2Real (p : RampParams) (nSub : ℕ) : ℝ :=
  (568 / 1000 : ℝ) *
    ((∑ k ∈ Finset.range nSub,
        (((k + 1 : ℝ) / (nSub : ℝ)) ^ 2 - ((k : ℝ) / (nSub : ℝ)) ^ 2) / 2 *
        J2Real p ((k + 1 : ℝ) / (nSub : ℝ))) +
     (∑ k ∈ Finset.range nSub,
        Real.log ((1 + (k + 1 : ℝ) * ((p.beta : ℝ) - 1) / (nSub : ℝ)) /
                  (1 + (k : ℝ) * ((p.beta : ℝ) - 1) / (nSub : ℝ))) *
        J2Real p (1 + (k + 1 : ℝ) * ((p.beta : ℝ) - 1) / (nSub : ℝ))))

noncomputable def I3Real (p : RampParams) : ℝ :=
  (568 / 1000 : ℝ) *
    ((2 * (p.gamma : ℝ) + 1) * min (16 * (1 - Real.log 2) ^ 2) (UReal p ((p.B : ℝ) + 3 * (p.z : ℝ)) 1) *
        LReal (p.z : ℝ) (p.r : ℝ) +
     (|1 - (p.eta : ℝ)| + (p.eta : ℝ)) *
        (M0 (3 / 2) * LReal ((p.z : ℝ) / 2) (p.rp : ℝ) +
         16 * (1 - Real.log 2) ^ 2 * (LReal (p.z : ℝ) (p.rp : ℝ) - LReal ((p.z : ℝ) / 2) (p.rp : ℝ))))

noncomputable def stripBoundReal (p : RampParams) (nSub : ℕ) : ℝ :=
  (I0Real p nSub + I1Real p nSub + I2Real p nSub + I3Real p) *
    (568 / 1000 : ℝ) ^ 2 / (p.d : ℝ) ^ 2 * (p.Jh : ℝ)

/-- Rational checker helper for `TReal`. -/
def TBoundQ (p : RampParams) (nSub : ℕ) (us : List ℕ) (J : ℚ) (H : ℚ → ℚ) : ℚ :=
  (J - H (tPt p nSub 0)) * ((us.getD 0 0 : ℚ) / 100000) +
  ((List.range nSub).map fun k =>
    (H (tPt p nSub k) - H (tPt p nSub (k + 1))) * ((us.getD (k + 1) 0 : ℚ) / 100000)).sum +
  H p.C * ((us.getD (nSub + 1) 0 : ℚ) / 100000)

/-- General bridge: given rational bounds `u[k]` on `U(tPt k)` and `u[nSub+1]` on `U(A)`,
`TReal ≤ TBoundQ` provided `H` is nonincreasing on `[B, C]` and `H C ≥ 0`, `H B ≤ J`. -/
theorem TReal_le_TBoundQ (p : RampParams) (nSub : ℕ) (U : ℝ → ℝ) (J : ℚ) (H : ℚ → ℚ) (HR : ℝ → ℝ)
    (us : List ℕ)
    (hH_eq : ∀ q : ℚ, (H q : ℝ) = HR (q : ℝ))
    (hH0 : H (tPt p nSub 0) ≤ J)
    (hH_dec : ∀ k < nSub, H (tPt p nSub (k + 1)) ≤ H (tPt p nSub k))
    (hHC : 0 ≤ H p.C)
    (hU_pt : ∀ k ≤ nSub, U (tPt p nSub k : ℝ) ≤ ((us.getD k 0 : ℚ) : ℝ) / 100000)
    (hU_A : U (p.A : ℝ) ≤ ((us.getD (nSub + 1) 0 : ℚ) : ℝ) / 100000)
    (_htC : tPt p nSub nSub = p.C) :
    TReal p nSub U (J : ℝ) HR ≤ (TBoundQ p nSub us J H : ℝ) := by
  unfold TReal TBoundQ
  push_cast
  have h1 : ((J : ℝ) - HR (tPt p nSub 0 : ℝ)) * U (tPt p nSub 0 : ℝ) ≤
      ((J : ℝ) - (H (tPt p nSub 0) : ℝ)) * (((us.getD 0 0 : ℚ) : ℝ) / 100000) := by
    rw [← hH_eq]
    have hcoeff : (0 : ℝ) ≤ (J : ℝ) - (H (tPt p nSub 0) : ℝ) := by
      have : (H (tPt p nSub 0) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hH0
      linarith
    exact mul_le_mul_of_nonneg_left (hU_pt 0 (Nat.zero_le _)) hcoeff
  have h2 : (∑ k ∈ Finset.range nSub,
        (HR (tPt p nSub k : ℝ) - HR (tPt p nSub (k + 1) : ℝ)) * U (tPt p nSub (k + 1) : ℝ)) ≤
      (((List.range nSub).map fun k =>
        (H (tPt p nSub k) - H (tPt p nSub (k + 1))) * ((us.getD (k + 1) 0 : ℚ) / 100000)).sum : ℚ) := by
    have hlist : ∀ m : ℕ, m ≤ nSub →
        (∑ k ∈ Finset.range m,
          (HR (tPt p nSub k : ℝ) - HR (tPt p nSub (k + 1) : ℝ)) * U (tPt p nSub (k + 1) : ℝ)) ≤
        ((((List.range m).map fun k =>
          (H (tPt p nSub k) - H (tPt p nSub (k + 1))) * ((us.getD (k + 1) 0 : ℚ) / 100000)).sum : ℚ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, Rat.cast_add]
        have hstep : (HR (tPt p nSub m : ℝ) - HR (tPt p nSub (m + 1) : ℝ)) * U (tPt p nSub (m + 1) : ℝ) ≤
            (((H (tPt p nSub m) - H (tPt p nSub (m + 1))) * ((us.getD (m + 1) 0 : ℚ) / 100000) : ℚ) : ℝ) := by
          rw [← hH_eq, ← hH_eq]; push_cast
          have hcoeff : (0 : ℝ) ≤ (H (tPt p nSub m) : ℝ) - (H (tPt p nSub (m + 1)) : ℝ) := by
            have := hH_dec m (by omega)
            have : (H (tPt p nSub (m + 1)) : ℝ) ≤ (H (tPt p nSub m) : ℝ) := by exact_mod_cast this
            linarith
          exact mul_le_mul_of_nonneg_left (hU_pt (m + 1) (by omega)) hcoeff
        exact add_le_add (ih (by omega)) hstep
    exact hlist nSub le_rfl
  have h3 : HR (p.C : ℝ) * U (p.A : ℝ) ≤ (H p.C : ℝ) * (((us.getD (nSub + 1) 0 : ℚ) : ℝ) / 100000) := by
    rw [← hH_eq]
    have hcoeff : (0 : ℝ) ≤ (H p.C : ℝ) := by exact_mod_cast hHC
    exact mul_le_mul_of_nonneg_left hU_A hcoeff
  have hlist_cast :
      (((List.range nSub).map fun k =>
        (H (tPt p nSub k) - H (tPt p nSub (k + 1))) * ((us.getD (k + 1) 0 : ℚ) / 100000)).sum : ℚ) =
      (((List.range nSub).map fun k =>
        ((H (tPt p nSub k) : ℝ) - (H (tPt p nSub (k + 1)) : ℝ)) * (((us.getD (k + 1) 0 : ℕ) : ℝ) / 100000)).sum : ℝ) := by
    have : ∀ l : List ℕ,
        (((l.map fun k => (H (tPt p nSub k) - H (tPt p nSub (k + 1))) * ((us.getD (k + 1) 0 : ℚ) / 100000)).sum : ℚ) : ℝ) =
        (l.map fun k => ((H (tPt p nSub k) : ℝ) - (H (tPt p nSub (k + 1)) : ℝ)) * (((us.getD (k + 1) 0 : ℕ) : ℝ) / 100000)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]; push_cast; ring
    exact this (List.range nSub)
  rw [hlist_cast] at h2
  -- Handle `TBoundQ` cast match explicitly
  have hcast_rhs : (TBoundQ p nSub us J H : ℝ) =
      ((J : ℝ) - (H (tPt p nSub 0) : ℝ)) * (((us.getD 0 0 : ℕ) : ℝ) / 100000) +
      ((List.range nSub).map fun k => ((H (tPt p nSub k) : ℝ) - (H (tPt p nSub (k + 1)) : ℝ)) * (((us.getD (k + 1) 0 : ℕ) : ℝ) / 100000)).sum +
      (H p.C : ℝ) * (((us.getD (nSub + 1) 0 : ℕ) : ℝ) / 100000) := by
    unfold TBoundQ
    rw [Rat.cast_add, Rat.cast_add, hlist_cast]
    push_cast; ring
  have hgoal : (TReal p nSub U (J : ℝ) HR) ≤ (TBoundQ p nSub us J H : ℝ) := by
    rw [hcast_rhs]; unfold TReal; push_cast at h1 h3
    exact add_le_add (add_le_add h1 h2) h3
  rw [hcast_rhs] at hgoal
  rw [show (List.map Rat.cast (List.map (fun k => (H (tPt p nSub k) - H (tPt p nSub (k + 1))) *
        ((us.getD (k + 1) 0 : ℚ) / 100000)) (List.range nSub))).sum =
      ((List.range nSub).map fun k => ((H (tPt p nSub k) : ℝ) - (H (tPt p nSub (k + 1)) : ℝ)) *
        (((us.getD (k + 1) 0 : ℕ) : ℝ) / 100000)).sum from by
    rw [← Rat.cast_list_sum]; exact hlist_cast]
  exact hgoal

end ChenPosV2
