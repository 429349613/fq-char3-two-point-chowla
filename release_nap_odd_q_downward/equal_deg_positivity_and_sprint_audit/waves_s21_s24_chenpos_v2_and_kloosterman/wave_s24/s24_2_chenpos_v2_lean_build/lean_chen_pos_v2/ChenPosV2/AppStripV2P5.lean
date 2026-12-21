import ChenPosV2.AppStripV2A

/-! # Appendix A V2 Certified Strip Bound `P5` (`n_sub = 20`) (Author: nap) -/

namespace ChenPosV2

open ChenPos Finset
open scoped BigOperators

private lemma strip_P5_I0_le : I0Real p5Params 20 ≤
    (((568 / 1000 : ℚ) / (p5Params.alpha * p5Params.z) ^ 2 *
      TBoundQ p5Params 20 gAI0U p5Params.H1 p5Params.H2 : ℚ) : ℝ) := by
  unfold I0Real
  have hH_eq : ∀ q : ℚ, (p5Params.H2 q : ℝ) = H2Real p5Params (q : ℝ) := by
    intro q; unfold RampParams.H2 H2Real
    have hd : max (0 : ℚ) p5Params.Dramp = 0 := by
      norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
    rw [hd]; push_cast; ring
  have hH0 : p5Params.H2 (tPt p5Params 20 0) ≤ p5Params.H1 := by
    norm_num [RampParams.H2, RampParams.H1, RampParams.Dramp, RampParams.eta, RampParams.m1,
      RampParams.b2, RampParams.b3, RampParams.b4, tPt, p5Params, p3Params]
  have hH_dec : ∀ k < 20, p5Params.H2 (tPt p5Params 20 (k + 1)) ≤ p5Params.H2 (tPt p5Params 20 k) := by
    intro k hk; unfold RampParams.H2 tPt
    have hd : max (0 : ℚ) p5Params.Dramp = 0 := by
      norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
    rw [hd]
    have hB : p5Params.B = 3738 / 10000 := by norm_num [p5Params, p3Params]
    have hC : p5Params.C = 4065 / 10000 := by norm_num [p5Params, p3Params]
    have hcle : p5Params.C ≤ p5Params.c := by norm_num [p5Params, p3Params]
    have hkq : (k : ℚ) + 1 ≤ 20 := by exact_mod_cast hk
    have h0q : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    rw [hB, hC] at *; push_cast; nlinarith
  have hHC : 0 ≤ p5Params.H2 p5Params.C := by
    norm_num [RampParams.H2, RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
  have hU_pt : ∀ k ≤ 20, UReal p5Params (tPt p5Params 20 k : ℝ) (p5Params.alpha : ℝ) ≤
      ((gAI0U.getD k 0 : ℚ) : ℝ) / 100000 := fun k hk => by
    simpa [Nat.le_of_lt_succ (by omega : k < 21)] using
      gA_U0_le p5Params (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params]) k (by omega)
  have hU_A : UReal p5Params (p5Params.A : ℝ) (p5Params.alpha : ℝ) ≤
      ((gAI0U.getD (20 + 1) 0 : ℚ) : ℝ) / 100000 := by
    simpa [show ¬(20 + 1 ≤ 20) by omega] using
      gA_U0_le p5Params (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params]) (20 + 1) (by omega)
  have htC : tPt p5Params 20 20 = p5Params.C := by
    norm_num [tPt, p5Params, p3Params]
  have hT := TReal_le_TBoundQ p5Params 20 (fun x => UReal p5Params x (p5Params.alpha : ℝ))
    p5Params.H1 p5Params.H2 (H2Real p5Params) gAI0U hH_eq hH0 hH_dec hHC hU_pt hU_A htC
  have hcoef : (0 : ℝ) ≤ (568 / 1000 : ℝ) / ((p5Params.alpha : ℝ) * (p5Params.z : ℝ)) ^ 2 := by
    norm_num [RampParams.z, p5Params, p3Params]
  have hm := mul_le_mul_of_nonneg_left hT hcoef
  push_cast at hm ⊢; exact hm

private lemma strip_P5_I1_le : I1Real p5Params 20 ≤
    (((568 / 1000 : ℚ) / p5Params.z *
      (((List.range 20).map fun (k : ℕ) => (p5Params.beta / 20) / p5Params.beta ^ 2 *
          TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum +
       ((List.range 20).map fun (k : ℕ) =>
          (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
           1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
          TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum) : ℚ) : ℝ) := by
  have hJ1 : ∀ (k : ℕ), k < 40 →
      let tQ : ℚ := if k < 20 then ((k : ℚ) + 1) * p5Params.beta / 20
                    else p5Params.beta + ((k - 20 : ℕ) + 1 : ℚ) * (p5Params.alpha - p5Params.beta) / 20
      J1Real p5Params 20 (tQ : ℝ) ≤
        (TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x) : ℝ) := by
    intro k hk tQ
    have hU := fun j (hj : j < 22) =>
      gA_U1_le p5Params (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) k j hk hj
    unfold J1Real
    refine TReal_le_TBoundQ p5Params 20 _ (2 * p5Params.m1) (fun x => p5Params.c - x)
      (fun x => (p5Params.c : ℝ) - x) (gAI1U k) (fun q => by push_cast; ring)
      (by norm_num [tPt, RampParams.m1, RampParams.b2, p5Params, p3Params])
      (fun j hj => by
        unfold tPt; have hBC : p5Params.B < p5Params.C := by norm_num [p5Params, p3Params]
        push_cast; nlinarith [div_pos (sub_pos.mpr hBC) (by norm_num : (0 : ℚ) < 20)])
      (by norm_num [p5Params, p3Params])
      (fun j hj => by simpa [tQ, hj] using hU j (by omega))
      (by simpa [tQ, show ¬(20 + 1 ≤ 20) by omega] using hU (20 + 1) (by omega))
      (by norm_num [tPt, p5Params, p3Params])
  unfold I1Real
  have hA : (∑ k ∈ Finset.range 20,
        ((p5Params.beta : ℝ) / 20) / (p5Params.beta : ℝ) ^ 2 *
        J1Real p5Params 20 ((k + 1 : ℝ) * (p5Params.beta : ℝ) / 20)) ≤
      ((((List.range 20).map fun (k : ℕ) => (p5Params.beta / 20) / p5Params.beta ^ 2 *
          TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum : ℚ) : ℝ) := by
    have hL : ∀ m ≤ 20,
        (∑ k ∈ Finset.range m, ((p5Params.beta : ℝ) / 20) / (p5Params.beta : ℝ) ^ 2 *
          J1Real p5Params 20 ((k + 1 : ℝ) * (p5Params.beta : ℝ) / 20)) ≤
        ((((List.range m).map fun (k : ℕ) => (p5Params.beta / 20) / p5Params.beta ^ 2 *
          TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum : ℚ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]
        have h1 := hJ1 m (by omega); simp only [show m < 20 by omega, ite_true] at h1
        have hc : (0 : ℝ) ≤ ((p5Params.beta : ℝ) / 20) / (p5Params.beta : ℝ) ^ 2 := by norm_num [p5Params, p3Params]
        have hstep : ((p5Params.beta : ℝ) / 20) / (p5Params.beta : ℝ) ^ 2 *
            J1Real p5Params 20 ((m + 1 : ℝ) * (p5Params.beta : ℝ) / 20) ≤
            (((p5Params.beta / 20) / p5Params.beta ^ 2 *
              TBoundQ p5Params 20 (gAI1U m) (2 * p5Params.m1) (fun x => p5Params.c - x) : ℚ) : ℝ) := by
          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc
        exact add_le_add (ih (by omega)) hstep
    exact hL 20 le_rfl
  have hB : (∑ k ∈ Finset.range 20,
        (1 / ((p5Params.beta : ℝ) + (k : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) -
         1 / ((p5Params.beta : ℝ) + (k + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20)) *
        J1Real p5Params 20 ((p5Params.beta : ℝ) + (k + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20)) ≤
      ((((List.range 20).map fun (k : ℕ) =>
          (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
           1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
          TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum : ℚ) : ℝ) := by
    have hL : ∀ m ≤ 20,
        (∑ k ∈ Finset.range m,
          (1 / ((p5Params.beta : ℝ) + (k : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) -
           1 / ((p5Params.beta : ℝ) + (k + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20)) *
          J1Real p5Params 20 ((p5Params.beta : ℝ) + (k + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20)) ≤
        ((((List.range m).map fun (k : ℕ) =>
          (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
           1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
          TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum : ℚ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]
        have h1 := hJ1 (m + 20) (by omega)
        simp only [show ¬(m + 20 < 20) by omega, ite_false, show m + 20 - 20 = m by omega] at h1
        have hpos1 : (0 : ℝ) < (p5Params.beta : ℝ) + (m : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20 := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; norm_num [p5Params, p3Params]; positivity
        have hle12 : (p5Params.beta : ℝ) + (m : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20 ≤
            (p5Params.beta : ℝ) + (m + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20 := by
          norm_num [p5Params, p3Params]; linarith
        have hc : (0 : ℝ) ≤ 1 / ((p5Params.beta : ℝ) + (m : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) -
            1 / ((p5Params.beta : ℝ) + (m + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) := by
          have := one_div_le_one_div_of_le hpos1 hle12; linarith
        have hstep : (1 / ((p5Params.beta : ℝ) + (m : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) -
              1 / ((p5Params.beta : ℝ) + (m + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20)) *
            J1Real p5Params 20 ((p5Params.beta : ℝ) + (m + 1 : ℝ) * ((p5Params.alpha : ℝ) - (p5Params.beta : ℝ)) / 20) ≤
            (((1 / (p5Params.beta + (m : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
               1 / (p5Params.beta + ((m : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
              TBoundQ p5Params 20 (gAI1U (m + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x) : ℚ) : ℝ) := by
          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc
        exact add_le_add (ih (by omega)) hstep
    exact hL 20 le_rfl
  have hcoef : (0 : ℝ) ≤ (568 / 1000 : ℝ) / (p5Params.z : ℝ) := by norm_num [RampParams.z, p5Params, p3Params]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hA hB) hcoef
  rw [Rat.cast_mul, Rat.cast_add]
  have hzc : (((568 / 1000 : ℚ) / p5Params.z : ℚ) : ℝ) = (568 / 1000 : ℝ) / (p5Params.z : ℝ) := by push_cast; rfl
  rw [hzc]; simpa only [Nat.cast_ofNat] using hm

private def j2Q_P5 (k : ℕ) : ℚ :=
  (2 * p5Params.gamma + 1) * ((gAI2Certs.getD (3 * k) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000 +
  |1 - p5Params.eta| * ((gAI2Certs.getD (3 * k + 1) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000 +
  p5Params.eta * ((gAI2Certs.getD (3 * k + 2) (0, 0, 0, 0)).2.2.2 : ℚ) / 100000

private lemma strip_P5_I2_le : I2Real p5Params 20 ≤
    (((568 / 1000 : ℚ) *
      (((List.range 20).map fun (k : ℕ) => ((((k : ℚ) + 1) / 20) ^ 2 - ((k : ℚ) / 20) ^ 2) / 2 * j2Q_P5 k).sum +
       ((List.range 20).map fun (k : ℕ) => (((gAI2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (k + 20)).sum) : ℚ) : ℝ) := by
  have hJ2 : ∀ (k : ℕ), k < 40 →
      let tQ : ℚ := if k < 20 then ((k : ℚ) + 1) / 20
                    else 1 + ((k - 20 : ℕ) + 1 : ℚ) * (p5Params.beta - 1) / 20
      J2Real p5Params (tQ : ℝ) ≤ (j2Q_P5 k : ℝ) := by
    intro k hk tQ
    have hU := fun j (hj : j < 3) =>
      gA_U2_le p5Params (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
        (by norm_num [p5Params, p3Params]) k j hk hj
    have h0 := hU 0 (by omega); have h1 := hU 1 (by omega); have h2 := hU 2 (by omega)
    simp only [↓reduceIte, Nat.add_zero] at h0
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2
    unfold J2Real j2Q_P5; push_cast
    have hc0 : (0 : ℝ) ≤ 2 * (p5Params.gamma : ℝ) + 1 := by norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, p5Params, p3Params]
    have hc1 : (0 : ℝ) ≤ |1 - (p5Params.eta : ℝ)| := abs_nonneg _
    have hc2 : (0 : ℝ) ≤ (p5Params.eta : ℝ) := by norm_num [RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
    dsimp only [tQ] at h0 h1 h2 ⊢; push_cast at h0 h1 h2
    linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2]
  have hJ2nn : ∀ (k : ℕ), k < 20 → 0 ≤ J2Real p5Params (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) := by
    intro k hk; unfold J2Real UReal
    have hc0 : (0 : ℝ) ≤ 2 * (p5Params.gamma : ℝ) + 1 := by norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, p5Params, p3Params]
    have hc1 : (0 : ℝ) ≤ |1 - (p5Params.eta : ℝ)| := abs_nonneg _
    have hc2 : (0 : ℝ) ≤ (p5Params.eta : ℝ) := by norm_num [RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
    have hB : (p5Params.B : ℝ) = 3738 / 10000 := by norm_num [p5Params, p3Params]
    have hC : (p5Params.C : ℝ) = 4065 / 10000 := by norm_num [p5Params, p3Params]
    have hA : (p5Params.A : ℝ) = 43 / 100 := by norm_num [p5Params, p3Params]
    have hrp : (p5Params.rp : ℝ) = 7 / 1000 := by norm_num [p5Params, p3Params]
    have hz : (p5Params.z : ℝ) = 697 / 30000 := by norm_num [RampParams.z, p5Params, p3Params]
    have hbe : (p5Params.beta : ℝ) = (112 : ℝ) / 100 := by norm_num [p5Params, p3Params]
    have hkq : (k : ℝ) + 1 ≤ 20 := by exact_mod_cast hk
    have h0q : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_pos : (0 : ℝ) < max (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht_ub : 1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20 ≤ (112 : ℝ) / 100 := by rw [hbe]; nlinarith
    have m0 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((p5Params.B : ℝ) + 2 * (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) * (p5Params.z : ℝ))) / (2 * (p5Params.z : ℝ) * max (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) 1)) (div_pos (by rw [hB, hz]; linarith) (by rw [hz]; positivity)))).le
    have m1 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((p5Params.C : ℝ) + (p5Params.rp : ℝ) + 2 * (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) * (p5Params.z : ℝ))) / (2 * (p5Params.z : ℝ) * max (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) 1)) (div_pos (by rw [hC, hrp, hz]; linarith) (by rw [hz]; positivity)))).le
    have m2 := (inv_pos.mpr (G0_pos (s := (4998 / 10000 - ((p5Params.A : ℝ) + 2 * (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) * (p5Params.z : ℝ))) / (2 * (p5Params.z : ℝ) * max (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) 1)) (div_pos (by rw [hA, hz]; linarith) (by rw [hz]; positivity)))).le
    exact add_nonneg (add_nonneg (mul_nonneg hc0 m0) (mul_nonneg hc1 m1)) (mul_nonneg hc2 m2)
  unfold I2Real
  have hA : (∑ k ∈ Finset.range 20, ((((k : ℝ) + 1) / 20) ^ 2 - ((k : ℝ) / 20) ^ 2) / 2 *
        J2Real p5Params (((k : ℝ) + 1) / 20)) ≤
      ((((List.range 20).map fun (k : ℕ) => ((((k : ℚ) + 1) / 20) ^ 2 - ((k : ℚ) / 20) ^ 2) / 2 * j2Q_P5 k).sum : ℚ) : ℝ) := by
    have hL : ∀ m ≤ 20,
        (∑ k ∈ Finset.range m, ((((k : ℝ) + 1) / 20) ^ 2 - ((k : ℝ) / 20) ^ 2) / 2 *
          J2Real p5Params (((k : ℝ) + 1) / 20)) ≤
        ((((List.range m).map fun (k : ℕ) => ((((k : ℚ) + 1) / 20) ^ 2 - ((k : ℚ) / 20) ^ 2) / 2 * j2Q_P5 k).sum : ℚ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]
        have h1 := hJ2 m (by omega); simp only [show m < 20 by omega, ite_true] at h1
        have hc : (0 : ℝ) ≤ ((((m : ℝ) + 1) / 20) ^ 2 - ((m : ℝ) / 20) ^ 2) / 2 := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
        have hstep : ((((m : ℝ) + 1) / 20) ^ 2 - ((m : ℝ) / 20) ^ 2) / 2 *
            J2Real p5Params (((m : ℝ) + 1) / 20) ≤
            (((((m : ℚ) + 1) / 20) ^ 2 - ((m : ℚ) / 20) ^ 2) / 2 * j2Q_P5 m : ℚ) := by
          push_cast at h1 ⊢; exact mul_le_mul_of_nonneg_left h1 hc
        exact add_le_add (ih (by omega)) hstep
    exact hL 20 le_rfl
  have hB : (∑ k ∈ Finset.range 20,
        Real.log ((1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) /
                  (1 + (k : ℝ) * ((p5Params.beta : ℝ) - 1) / 20)) *
        J2Real p5Params (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20)) ≤
      ((((List.range 20).map fun (k : ℕ) => (((gAI2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (k + 20)).sum : ℚ) : ℝ) := by
    have hL : ∀ m ≤ 20,
        (∑ k ∈ Finset.range m,
          Real.log ((1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) /
                    (1 + (k : ℝ) * ((p5Params.beta : ℝ) - 1) / 20)) *
          J2Real p5Params (1 + ((k : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20)) ≤
        ((((List.range m).map fun (k : ℕ) => (((gAI2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (k + 20)).sum : ℚ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Rat.cast_add]
        have h1 := hJ2 (m + 20) (by omega)
        simp only [show ¬(m + 20 < 20) by omega, ite_false, show m + 20 - 20 = m by omega] at h1
        have hlg := gA_log_le m (by omega)
        have hbe : (p5Params.beta : ℝ) = (112 : ℝ) / 100 := by norm_num [p5Params, p3Params]
        rw [← hbe] at hlg
        have hlg_nn : (0 : ℝ) ≤ (((gAI2Logs.getD m (0, 0, 0)).2.2 : ℚ) / 1000000 : ℝ) := by positivity
        have hstep : Real.log ((1 + ((m : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) /
              (1 + (m : ℝ) * ((p5Params.beta : ℝ) - 1) / 20)) *
            J2Real p5Params (1 + ((m : ℝ) + 1) * ((p5Params.beta : ℝ) - 1) / 20) ≤
            (((((gAI2Logs.getD m (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (m + 20) : ℚ) : ℝ) := by
          have h := (mul_le_mul_of_nonneg_right hlg (hJ2nn m (by omega))).trans
            (mul_le_mul_of_nonneg_left (by push_cast at h1 ⊢; exact h1) (by push_cast at hlg_nn ⊢; exact hlg_nn))
          push_cast at h ⊢; exact h
        exact add_le_add (ih (by omega)) hstep
    exact hL 20 le_rfl
  have hm := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num : (0 : ℝ) ≤ 568 / 1000)
  rw [Rat.cast_mul, Rat.cast_add]
  have hcc : ((568 / 1000 : ℚ) : ℝ) = (568 / 1000 : ℝ) := by norm_num
  rw [hcc]; simpa only [Nat.cast_ofNat] using hm

private lemma strip_P5_I3_le : I3Real p5Params ≤
    (((568 / 1000 : ℚ) *
      ((2 * p5Params.gamma + 1) * min (151 / 100) ((gAI3Cert.2.2.2 : ℚ) / 100000) * (p5Params.z / p5Params.r) +
       (|1 - p5Params.eta| + p5Params.eta) *
         ((73 / 100) * (1 + (gAI3Log.2.2 : ℚ) / 1000000) + (151 / 100) * (693148 / 1000000))) : ℚ) : ℝ) := by
  have hu : UReal p5Params ((p5Params.B : ℝ) + 3 * (p5Params.z : ℝ)) 1 ≤ (gAI3Cert.2.2.2 : ℝ) / 100000 := by
    have h := M0_le_of_check gAI3Cert_ok
    unfold UReal
    rw [show (4998 / 10000 - ((p5Params.B : ℝ) + 3 * (p5Params.z : ℝ))) / (2 * (p5Params.z : ℝ) * 1) =
        (gAI3Cert.1 : ℝ) / (gAI3Cert.2.1 : ℝ) by norm_num [gAI3Cert, RampParams.z, p5Params, p3Params]]
    exact h
  have hlog : Real.log (((p5Params.z : ℝ) / 2) / (p5Params.rp : ℝ)) ≤ (gAI3Log.2.2 : ℝ) / 1000000 := by
    have h := log12Hi4_le_of_check gAI3Log_ok
    rw [show ((p5Params.z : ℝ) / 2) / (p5Params.rp : ℝ) = (gAI3Log.1 : ℝ) / (gAI3Log.2.1 : ℝ) by
        norm_num [gAI3Log, RampParams.z, p5Params, p3Params]]
    exact h
  have hL1 : LReal (p5Params.z : ℝ) (p5Params.r : ℝ) = ((p5Params.z / p5Params.r : ℚ) : ℝ) := by
    unfold LReal; rw [ite_eq_left (by norm_num [RampParams.z, p5Params, p3Params])]; push_cast; ring
  have hL2 : LReal ((p5Params.z : ℝ) / 2) (p5Params.rp : ℝ) ≤ 1 + (gAI3Log.2.2 : ℝ) / 1000000 := by
    unfold LReal; rw [ite_eq_right (by norm_num [RampParams.z, p5Params, p3Params])]; linarith
  have hLdiff : LReal (p5Params.z : ℝ) (p5Params.rp : ℝ) - LReal ((p5Params.z : ℝ) / 2) (p5Params.rp : ℝ) = Real.log 2 := by
    unfold LReal
    rw [ite_eq_right (by norm_num [RampParams.z, p5Params, p3Params]),
        ite_eq_right (by norm_num [RampParams.z, p5Params, p3Params])]
    have hdiv : ((p5Params.z : ℝ) / (p5Params.rp : ℝ)) = 2 * (((p5Params.z : ℝ) / 2) / (p5Params.rp : ℝ)) := by ring
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num [RampParams.z, p5Params, p3Params])]; ring
  have hL2_nn : 0 ≤ LReal ((p5Params.z : ℝ) / 2) (p5Params.rp : ℝ) := by
    unfold LReal; rw [ite_eq_right (by norm_num [RampParams.z, p5Params, p3Params])]
    linarith [Real.log_nonneg (by norm_num [RampParams.z, p5Params, p3Params] : (1 : ℝ) ≤ ((p5Params.z : ℝ) / 2) / (p5Params.rp : ℝ))]
  have hmin : min (16 * (1 - Real.log 2) ^ 2) (UReal p5Params ((p5Params.B : ℝ) + 3 * (p5Params.z : ℝ)) 1) ≤
      min (151 / 100 : ℝ) ((gAI3Cert.2.2.2 : ℝ) / 100000) := min_le_min agm_const_lt.le hu
  have hm2 : M0 (3 / 2) * LReal ((p5Params.z : ℝ) / 2) (p5Params.rp : ℝ) ≤
      (73 / 100 : ℝ) * (1 + (gAI3Log.2.2 : ℝ) / 1000000) :=
    mul_le_mul M0_three_halves_lt.le hL2 hL2_nn (by norm_num)
  have hln2 := ln2_hi_lt; push_cast at hln2
  have hm3 : 16 * (1 - Real.log 2) ^ 2 * Real.log 2 ≤ (151 / 100 : ℝ) * (693148 / 1000000) :=
    mul_le_mul agm_const_lt.le hln2.le (Real.log_nonneg (by norm_num)) (by norm_num)
  unfold I3Real; rw [hL1, hLdiff]
  have hc1 : (0 : ℝ) ≤ (2 * (p5Params.gamma : ℝ) + 1) * ((p5Params.z / p5Params.r : ℚ) : ℝ) := by
    norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, RampParams.z, p5Params, p3Params]
  have hc2 : (0 : ℝ) ≤ |1 - (p5Params.eta : ℝ)| + (p5Params.eta : ℝ) := by
    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
  have hm1 := mul_le_mul_of_nonneg_left hmin hc1
  have hm23 := mul_le_mul_of_nonneg_left (add_le_add hm2 hm3) hc2
  push_cast at hm1 hm23 ⊢; linarith

private def j1NumNat_P5 (us : List ℕ) : ℕ :=
  28500 * us.getD 0 0 +
  327 * ((List.range 20).map fun k => us.getD (k + 1) 0).sum +
  15100 * us.getD 21 0

private lemma tboundQ_J1_eq_P5 (us : List ℕ) :
    TBoundQ p5Params 20 us (2 * p5Params.m1) (fun x => p5Params.c - x) =
    (j1NumNat_P5 us : ℚ) / 20000000000 := by
  unfold TBoundQ j1NumNat_P5
  have h0 : 2 * p5Params.m1 - (p5Params.c - tPt p5Params 20 0) = (1425 : ℚ) / 10000 := by
    norm_num [RampParams.m1, RampParams.b2, tPt, p5Params, p3Params]
  have hC : p5Params.c - p5Params.C = (755 : ℚ) / 10000 := by
    norm_num [p5Params, p3Params]
  have hstep : ∀ k : ℕ, (p5Params.c - tPt p5Params 20 k) - (p5Params.c - tPt p5Params 20 (k + 1)) =
      (327 : ℚ) / 200000 := by
    intro k; unfold tPt
    have hB : p5Params.B = 3738 / 10000 := by norm_num [p5Params, p3Params]
    have hC' : p5Params.C = 4065 / 10000 := by norm_num [p5Params, p3Params]
    rw [hB, hC']; push_cast; ring
  have hsum : ∀ l : List ℕ,
      (l.map fun k => ((p5Params.c - tPt p5Params 20 k) - (p5Params.c - tPt p5Params 20 (k + 1))) *
        ((us.getD (k + 1) 0 : ℚ) / 100000)).sum =
      (327 : ℚ) / 20000000000 * (((l.map fun k => us.getD (k + 1) 0).sum : ℕ) : ℚ) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, hstep a, ih]; push_cast; ring
  dsimp only; rw [h0, hC, hsum (List.range 20)]; push_cast; ring

private def j2Nat_P5 (k : ℕ) : ℕ :=
  48961 * (gAI2Certs.getD (3 * k) (0, 0, 0, 0)).2.2.2 +
  71928 * (gAI2Certs.getD (3 * k + 1) (0, 0, 0, 0)).2.2.2 +
  93312 * (gAI2Certs.getD (3 * k + 2) (0, 0, 0, 0)).2.2.2

private lemma j2Q_eq_P5 (k : ℕ) : j2Q_P5 k = (j2Nat_P5 k : ℚ) / 2138400000 := by
  unfold j2Q_P5 j2Nat_P5
  have hc0 : 2 * p5Params.gamma + 1 = (48961 : ℚ) / 21384 := by
    norm_num [RampParams.gamma, RampParams.m1, RampParams.b2, p5Params, p3Params]
  have hc1 : |1 - p5Params.eta| = (71928 : ℚ) / 21384 := by
    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
  have hc2 : p5Params.eta = (93312 : ℚ) / 21384 := by
    norm_num [RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
  rw [hc0, hc1, hc2]; push_cast; ring

private def s1bUbs_P5 : List ℕ := [38769424, 38021921, 37329878, 36688478, 36094422, 35543951, 35034306, 34562964, 34127130, 33724768, 33353991, 33012815, 32699826, 32413282, 32152247, 31915263, 31701583, 31509984, 31340101, 31190874]

set_option maxRecDepth 4096 in
private lemma s1bUbs_P5_ok : (List.range 20).all (fun k =>
    decide (((48 * 100 * 20) * j1NumNat_P5 (gAI1U (k + 20)) * 10000000000) ≤
      s1bUbs_P5.getD k 0 * (2240 + k * 48) *
        (2240 + (k + 1) * 48) * 20000000000)) = true := by decide

private lemma strip_P5_I0Q_le :
    (568 / 1000 : ℚ) / (p5Params.alpha * p5Params.z) ^ 2 * TBoundQ p5Params 20 gAI0U p5Params.H1 p5Params.H2 ≤
    (5487941 : ℚ) / 1000000 := by
  have hmid : ∀ l : List ℕ, (∀ k ∈ l, k < 20) →
      (l.map fun k => (p5Params.H2 (tPt p5Params 20 k) - p5Params.H2 (tPt p5Params 20 (k + 1))) *
        ((gAI0U.getD (k + 1) 0 : ℚ) / 100000)).sum =
      (((l.map fun k => (43280 - (2 * k + 1) * 327) * 327 * gAI0U.getD (k + 1) 0).sum : ℕ) : ℚ) /
        8000000000000000 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have ha : a < 20 := hl a (by simp)
      have hd : max (0 : ℚ) p5Params.Dramp = 0 := by
        norm_num [RampParams.Dramp, RampParams.eta, RampParams.b3, RampParams.b4, p5Params, p3Params]
      have hsub_nat : (2 * a + 1) * 327 ≤ 43280 := by omega
      have hdiff : p5Params.H2 (tPt p5Params 20 a) - p5Params.H2 (tPt p5Params 20 (a + 1)) =
          (((43280 - (2 * a + 1) * 327) * 327 : ℕ) : ℚ) / 80000000000 := by
        unfold RampParams.H2 tPt; rw [hd, Nat.cast_mul, Nat.cast_sub hsub_nat]
        have hB : p5Params.B = 3738 / 10000 := by norm_num [p5Params, p3Params]
        have hC : p5Params.C = 4065 / 10000 := by norm_num [p5Params, p3Params]
        have hc : p5Params.c = 482 / 1000 := by norm_num [p5Params, p3Params]
        rw [hB, hC, hc]; push_cast; ring
      simp only [List.map_cons, List.sum_cons, hdiff, ih (fun k hk => hl k (by simp [hk]))]
      push_cast; ring
  unfold TBoundQ
  rw [hmid (List.range 20) (fun k hk => List.mem_range.mp hk)]
  have hmid_val : ((List.range 20).map fun k => (43280 - (2 * k + 1) * 327) * 327 * gAI0U.getD (k + 1) 0).sum = 17565355420461 := by decide
  have hu0 : gAI0U.getD 0 0 = 66869 := by decide
  have huA : gAI0U.getD 21 0 = 106514 := by decide
  rw [hmid_val, hu0, huA]
  norm_num [RampParams.H1, RampParams.H2, RampParams.Dramp, RampParams.eta, RampParams.m1,
    RampParams.b2, RampParams.b3, RampParams.b4, RampParams.z, tPt, p5Params, p3Params]

set_option maxRecDepth 4096 in
private lemma strip_P5_I1Q_le :
    (568 / 1000 : ℚ) / p5Params.z *
      (((List.range 20).map fun (k : ℕ) => (p5Params.beta / 20) / p5Params.beta ^ 2 *
          TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum +
       ((List.range 20).map fun (k : ℕ) =>
          (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
           1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
          TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum) ≤
    (5583402 : ℚ) / 1000000 := by
  have hsA : ((List.range 20).map fun (k : ℕ) => (p5Params.beta / 20) / p5Params.beta ^ 2 *
        TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum =
      (100 : ℚ) / 44800000000000 *
        (((List.range 20).map fun k => j1NumNat_P5 (gAI1U k)).sum : ℕ) := by
    have hc : (p5Params.beta / 20) / p5Params.beta ^ 2 = (100 : ℚ) / 2240 := by
      norm_num [p5Params, p3Params]
    have : ∀ l : List ℕ, (l.map fun k => (p5Params.beta / 20) / p5Params.beta ^ 2 *
          TBoundQ p5Params 20 (gAI1U k) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum =
        (100 : ℚ) / 44800000000000 * ((l.map fun k => j1NumNat_P5 (gAI1U k)).sum : ℕ) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih, hc, tboundQ_J1_eq_P5, List.map_cons, List.sum_cons, Nat.cast_add]; ring
    exact this (List.range 20)
  have hsA_val : ((List.range 20).map fun k => j1NumNat_P5 (gAI1U k)).sum = 71797991630 := by decide
  have hsB : ((List.range 20).map fun (k : ℕ) =>
        (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
         1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
        TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum ≤
      (((List.range 20).map fun k => s1bUbs_P5.getD k 0).sum : ℕ) / 10000000000 := by
    have hall := List.all_eq_true.mp s1bUbs_P5_ok
    have hL : ∀ l : List ℕ, (∀ k ∈ l, k < 20) →
        (l.map fun (k : ℕ) =>
          (1 / (p5Params.beta + (k : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
           1 / (p5Params.beta + ((k : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) *
          TBoundQ p5Params 20 (gAI1U (k + 20)) (2 * p5Params.m1) (fun x => p5Params.c - x)).sum ≤
        ((l.map fun k => s1bUbs_P5.getD k 0).sum : ℕ) / 10000000000 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hl
        have ha : a < 20 := hl a (by simp)
        have hnat := of_decide_eq_true (hall a (List.mem_range.mpr ha))
        have hlo_pos : (0 : ℚ) < (2240 : ℚ) + (a : ℚ) * 48 := by positivity
        have hhi_pos : (0 : ℚ) < (2240 : ℚ) + ((a : ℚ) + 1) * 48 := by positivity
        have hcoef : (1 / (p5Params.beta + (a : ℚ) * (p5Params.alpha - p5Params.beta) / 20) -
            1 / (p5Params.beta + ((a : ℚ) + 1) * (p5Params.alpha - p5Params.beta) / 20)) =
            (96000 : ℚ) / ((2240 + (a : ℚ) * 48) * (2240 + ((a : ℚ) + 1) * 48)) := by
          have hal : p5Params.alpha = 160 / 100 := by norm_num [p5Params, p3Params]
          have hbe : p5Params.beta = 112 / 100 := by norm_num [p5Params, p3Params]
          rw [hal, hbe]; field_simp [hlo_pos.ne', hhi_pos.ne']; ring
        have hterm : (96000 : ℚ) / ((2240 + (a : ℚ) * 48) * (2240 + ((a : ℚ) + 1) * 48)) *
            ((j1NumNat_P5 (gAI1U (a + 20)) : ℚ) / 20000000000) ≤
            (s1bUbs_P5.getD a 0 : ℚ) / 10000000000 := by
          have hq : (((48 * 100 * 20) * j1NumNat_P5 (gAI1U (a + 20)) * 10000000000 : ℕ) : ℚ) ≤
              ((s1bUbs_P5.getD a 0 * (2240 + a * 48) *
                (2240 + (a + 1) * 48) * 20000000000 : ℕ) : ℚ) := by exact_mod_cast hnat
          have hden_pos : (0 : ℚ) < (2240 + (a : ℚ) * 48) * (2240 + ((a : ℚ) + 1) * 48) * 20000000000 := by positivity
          rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 10000000000)]
          push_cast at hq ⊢; linarith
        rw [List.map_cons, List.sum_cons, hcoef, tboundQ_J1_eq_P5, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        exact add_le_add hterm (ih (fun k hk => hl k (by simp [hk])))
    exact hL (List.range 20) (fun k hk => List.mem_range.mp hk)
  have hsB_val : ((List.range 20).map fun k => s1bUbs_P5.getD k 0).sum = 681187208 := by decide
  rw [hsA, hsA_val]; rw [hsB_val] at hsB
  have hc_nn : (0 : ℚ) ≤ (568 / 1000 : ℚ) / p5Params.z := by norm_num [RampParams.z, p5Params, p3Params]
  calc (568 / 1000 : ℚ) / p5Params.z * _ ≤
      (568 / 1000 : ℚ) / p5Params.z * ((100 : ℚ) / 44800000000000 * 71797991630 + 681187208 / 10000000000) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsB) hc_nn
    _ ≤ (5583402 : ℚ) / 1000000 := by norm_num [RampParams.z, p5Params, p3Params]

private lemma strip_P5_I2Q_le :
    (568 / 1000 : ℚ) *
      (((List.range 20).map fun (k : ℕ) => ((((k : ℚ) + 1) / 20) ^ 2 - ((k : ℚ) / 20) ^ 2) / 2 * j2Q_P5 k).sum +
       ((List.range 20).map fun (k : ℕ) => (((gAI2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (k + 20)).sum) ≤
    (4011405 : ℚ) / 1000000 := by
  have hsA : ∀ l : List ℕ, (l.map fun (k : ℕ) => ((((k : ℚ) + 1) / 20) ^ 2 - ((k : ℚ) / 20) ^ 2) / 2 * j2Q_P5 k).sum =
      (((l.map fun k => (2 * k + 1) * j2Nat_P5 k).sum : ℕ) : ℚ) / 1710720000000 := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, j2Q_eq_P5, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  have hsB : ∀ l : List ℕ, (l.map fun (k : ℕ) => (((gAI2Logs.getD k (0, 0, 0)).2.2 : ℚ) / 1000000) * j2Q_P5 (k + 20)).sum =
      (((l.map fun k => (gAI2Logs.getD k (0, 0, 0)).2.2 * j2Nat_P5 (k + 20)).sum : ℕ) : ℚ) / 2138400000000000 := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, j2Q_eq_P5, ih, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]; ring
  rw [hsA (List.range 20), hsB (List.range 20)]
  have hA_val : ((List.range 20).map fun k => (2 * k + 1) * j2Nat_P5 k).sum = 8836958542126 := by decide
  have hB_val : ((List.range 20).map fun k => (gAI2Logs.getD k (0, 0, 0)).2.2 * j2Nat_P5 (k + 20)).sum = 4055893489934428 := by decide
  rw [hA_val, hB_val]; norm_num

private lemma strip_P5_I3Q_le :
    (568 / 1000 : ℚ) *
      ((2 * p5Params.gamma + 1) * min (151 / 100) ((gAI3Cert.2.2.2 : ℚ) / 100000) * (p5Params.z / p5Params.r) +
       (|1 - p5Params.eta| + p5Params.eta) *
         ((73 / 100) * (1 + (gAI3Log.2.2 : ℚ) / 1000000) + (151 / 100) * (693148 / 1000000))) ≤
    (10160689 : ℚ) / 1000000 := by
  norm_num [gAI3Cert, gAI3Log, RampParams.gamma, RampParams.m1, RampParams.b2,
    RampParams.eta, RampParams.b3, RampParams.b4, RampParams.z, p5Params, p3Params]

theorem stripBoundReal_P5_lt : stripBoundReal p5Params 20 < (26670 : ℝ) / 1000000 := by
  have h0 := strip_P5_I0_le.trans (Rat.cast_le (K := ℝ).mpr strip_P5_I0Q_le)
  have h1 := strip_P5_I1_le.trans (Rat.cast_le (K := ℝ).mpr strip_P5_I1Q_le)
  have h2 := strip_P5_I2_le.trans (Rat.cast_le (K := ℝ).mpr strip_P5_I2Q_le)
  have h3 := strip_P5_I3_le.trans (Rat.cast_le (K := ℝ).mpr strip_P5_I3Q_le)
  have hIsum : I0Real p5Params 20 + I1Real p5Params 20 + I2Real p5Params 20 + I3Real p5Params < (25244 : ℝ) / 1000 := by
    push_cast at h0 h1 h2 h3; norm_num at h0 h1 h2 h3; linarith
  unfold stripBoundReal
  have hcoef : (568 / 1000 : ℝ) ^ 2 / (p5Params.d : ℝ) ^ 2 * (p5Params.Jh : ℝ) =
      (322624 : ℝ) / 305375625 := by
    norm_num [RampParams.Jh, p5Params, p3Params]
  rw [show (I0Real p5Params 20 + I1Real p5Params 20 + I2Real p5Params 20 + I3Real p5Params) *
      (568 / 1000 : ℝ) ^ 2 / (p5Params.d : ℝ) ^ 2 * (p5Params.Jh : ℝ) =
      (I0Real p5Params 20 + I1Real p5Params 20 + I2Real p5Params 20 + I3Real p5Params) *
      ((568 / 1000 : ℝ) ^ 2 / (p5Params.d : ℝ) ^ 2 * (p5Params.Jh : ℝ)) by ring, hcoef]; linarith

end ChenPosV2
