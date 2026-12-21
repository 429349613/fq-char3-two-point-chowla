import ChenPosV2.RampV2Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Exact Calculus Integrals of `w(p, t)` — Parametric V2 (Author: nap)
Generic FTC proofs for ANY valid `RampParams` (`γ > 0`, `η ≥ 1`, `r ≤ l₀`, `2 r' ≤ A - C`):
- `wRamp_integral_total`: `∫ t in (B - l₀ - r)..A, wRamp p t = p.H1`
- `wRamp_tail_le_H2`: `∀ x ∈ [B, C], ∫ t in x..A, wRamp p t ≤ p.H2 x`
-/

open MeasureTheory intervalIntegral

namespace ChenPosV2

/-- Exact `C¹` antiderivative of `Epos lo hi` (vanishes on `[hi, ∞)`). -/
noncomputable def EposAnti (lo hi t : ℝ) : ℝ :=
  if hi ≤ t then 0
  else if t ≤ lo then -(((lo + hi) / 2 - t) ^ 2) / 2 - (hi - lo) ^ 2 / 24
  else -(hi - t) ^ 3 / (6 * (hi - lo))

lemma hasDerivAt_EposAnti {lo hi : ℝ} (h : lo < hi) (t : ℝ) :
    HasDerivAt (EposAnti lo hi) (Epos lo hi t) t := by
  have hd : hi - lo ≠ 0 := by linarith
  have hlin : ∀ s, HasDerivAt (fun x : ℝ => -(((lo + hi) / 2 - x) ^ 2) / 2 - (hi - lo) ^ 2 / 24)
      ((lo + hi) / 2 - s) s := fun s =>
    ((((((hasDerivAt_id s).const_sub ((lo + hi) / 2)).pow 2).neg).div_const 2).sub_const _).congr_deriv (by norm_num)
  have hcub : ∀ s, HasDerivAt (fun x : ℝ => -(hi - x) ^ 3 / (6 * (hi - lo)))
      ((hi - s) ^ 2 / (2 * (hi - lo))) s := fun s =>
    (((((hasDerivAt_id s).const_sub hi).pow 3).neg).div_const (6 * (hi - lo))).congr_deriv
      (by norm_num; field_simp [hd]; ring)
  by_cases hgt : hi < t
  · unfold Epos; rw [ite_eq_left hgt.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
        unfold EposAnti; rw [ite_eq_left (le_of_lt (Set.mem_Ioi.mp hs))]
  by_cases hlt : t < lo
  · unfold Epos; rw [ite_eq_right (by linarith), ite_eq_left hlt.le]
    exact (hlin t).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
        have hsl := Set.mem_Iio.mp hs; unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_left hsl.le]
  by_cases hmid : lo < t ∧ t < hi
  · unfold Epos; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact (hcub t).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hmid.1 hmid.2) fun s hs => by
        have ⟨hs1, hs2⟩ := Set.mem_Ioo.mp hs
        unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hcase : t = lo ∨ t = hi := by
    by_cases h1 : t = lo; · exact Or.inl h1
    · right; linarith [not_and.mp hmid (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1))]
  rcases hcase with hlo | hhi
  · subst t
    unfold Epos; rw [ite_eq_right (by linarith), ite_eq_left le_rfl]
    have hval : EposAnti lo hi lo = -(((lo + hi) / 2 - lo) ^ 2) / 2 - (hi - lo) ^ 2 / 24 := by
      simp [EposAnti, show ¬(hi ≤ lo) by linarith]
    have hval_r : EposAnti lo hi lo = -(hi - lo) ^ 3 / (6 * (hi - lo)) := by
      rw [hval]; field_simp [hd]; ring
    have hL : HasDerivWithinAt (EposAnti lo hi) ((lo + hi) / 2 - lo) (Set.Iic lo) lo :=
      (hlin lo).hasDerivWithinAt.congr (fun s hs => by
        unfold EposAnti; rw [ite_eq_right (by linarith [Set.mem_Iic.mp hs]),
          ite_eq_left (Set.mem_Iic.mp hs)]) hval
    have hR : HasDerivWithinAt (EposAnti lo hi) ((lo + hi) / 2 - lo) (Set.Ici lo) lo := by
      have hsub : HasDerivWithinAt (fun x : ℝ => -(hi - x) ^ 3 / (6 * (hi - lo)))
          ((hi - lo) ^ 2 / (2 * (hi - lo))) (Set.Icc lo hi) lo := (hcub lo).hasDerivWithinAt
      have heq_d : (hi - lo) ^ 2 / (2 * (hi - lo)) = (lo + hi) / 2 - lo := by field_simp [hd]; ring
      rw [heq_d] at hsub
      have hIcc : HasDerivWithinAt (EposAnti lo hi) ((lo + hi) / 2 - lo) (Set.Icc lo hi) lo :=
        hsub.congr (fun s ⟨hs1, _⟩ => by
          by_cases hse : s = lo
          · rw [hse, hval_r]
          · by_cases hsh : hi ≤ s
            · unfold EposAnti; rw [ite_eq_left hsh]
              have : s = hi := by linarith
              rw [this]; ring
            · unfold EposAnti; rw [ite_eq_right hsh,
                ite_eq_right (by linarith [lt_of_le_of_ne hs1 (Ne.symm hse)])]) hval_r
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h)
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := lo) ▸ hL.union hR)
  · subst t
    unfold Epos; rw [ite_eq_left le_rfl]
    have hval : EposAnti lo hi hi = 0 := by simp [EposAnti]
    have hR : HasDerivWithinAt (EposAnti lo hi) 0 (Set.Ici hi) hi :=
      (hasDerivAt_const hi (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs => by unfold EposAnti; rw [ite_eq_left (Set.mem_Ici.mp hs)]) hval
    have hL : HasDerivWithinAt (EposAnti lo hi) 0 (Set.Iic hi) hi := by
      have hsub : HasDerivWithinAt (fun x : ℝ => -(hi - x) ^ 3 / (6 * (hi - lo)))
          0 (Set.Icc lo hi) hi := by simpa using (hcub hi).hasDerivWithinAt
      have hIcc : HasDerivWithinAt (EposAnti lo hi) 0 (Set.Icc lo hi) hi :=
        hsub.congr (fun s ⟨hs1, hs2⟩ => by
          by_cases hsh : hi ≤ s
          · unfold EposAnti; rw [ite_eq_left hsh]
            have : s = hi := by linarith
            rw [this]; ring
          · by_cases hsl : s ≤ lo
            · have : s = lo := by linarith
              rw [this]; unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_left le_rfl]
              field_simp [hd]; ring
            · unfold EposAnti; rw [ite_eq_right hsh, ite_eq_right hsl]) (by simp [EposAnti])
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h)
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := hi) ▸ hL.union hR)

/-- Exact `C¹` antiderivative of `wRamp p`. -/
noncomputable def wAnti (p : RampParams) (t : ℝ) : ℝ :=
  (p.gamma : ℝ) * EposAnti ((p.B - p.l0 - p.r : ℚ) : ℝ) ((p.B - p.l0 : ℚ) : ℝ) t -
  (1 + (p.gamma : ℝ)) * EposAnti ((p.B - p.r : ℚ) : ℝ) (p.B : ℝ) t +
  (1 - (p.eta : ℝ)) * EposAnti (p.C : ℝ) ((p.C + p.rp : ℚ) : ℝ) t +
  (p.eta : ℝ) * EposAnti ((p.A - p.rp : ℚ) : ℝ) (p.A : ℝ) t

theorem hasDerivAt_wAnti (p : RampParams) (hp : p.Valid) (t : ℝ) :
    HasDerivAt (wAnti p) (wRamp p t) t := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h1 := (hasDerivAt_EposAnti (lo := ((p.B - p.l0 - p.r : ℚ) : ℝ))
    (hi := ((p.B - p.l0 : ℚ) : ℝ)) (by push_cast; linarith) t).const_mul (p.gamma : ℝ)
  have h2 := (hasDerivAt_EposAnti (lo := ((p.B - p.r : ℚ) : ℝ))
    (hi := (p.B : ℝ)) (by push_cast; linarith) t).const_mul (1 + (p.gamma : ℝ))
  have h3 := (hasDerivAt_EposAnti (lo := (p.C : ℝ))
    (hi := ((p.C + p.rp : ℚ) : ℝ)) (by push_cast; linarith) t).const_mul (1 - (p.eta : ℝ))
  have h4 := (hasDerivAt_EposAnti (lo := ((p.A - p.rp : ℚ) : ℝ))
    (hi := (p.A : ℝ)) (by push_cast; linarith) t).const_mul (p.eta : ℝ)
  exact ((h1.sub h2).add h3).add h4

private lemma continuous_wRamp (p : RampParams) (hp : p.Valid) : Continuous (wRamp p) := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have hE : ∀ {lo hi : ℝ}, lo < hi → Continuous (Epos lo hi) := fun {lo hi} h => by
    have h1 : Continuous (fun t : ℝ => if t ≤ lo then (lo + hi) / 2 - t
        else (hi - t) ^ 2 / (2 * (hi - lo))) :=
      Continuous.if_le (by continuity) (by continuity) continuous_id continuous_const
        fun t ht => by rw [ht]; field_simp [show hi - lo ≠ 0 by linarith]; ring
    exact Continuous.if_le continuous_const h1 continuous_const continuous_id
      fun t ht => by rw [← ht, ite_eq_right (by linarith)]; ring
  unfold wRamp
  have c1 := hE (lo := ((p.B - p.l0 - p.r : ℚ) : ℝ)) (hi := ((p.B - p.l0 : ℚ) : ℝ)) (by push_cast; linarith)
  have c2 := hE (lo := ((p.B - p.r : ℚ) : ℝ)) (hi := (p.B : ℝ)) (by push_cast; linarith)
  have c3 := hE (lo := (p.C : ℝ)) (hi := ((p.C + p.rp : ℚ) : ℝ)) (by push_cast; linarith)
  have c4 := hE (lo := ((p.A - p.rp : ℚ) : ℝ)) (hi := (p.A : ℝ)) (by push_cast; linarith)
  exact (((continuous_const.mul c1).sub (continuous_const.mul c2)).add
    (continuous_const.mul c3)).add (continuous_const.mul c4)

private lemma wAnti_at_A (p : RampParams) (hp : p.Valid) : wAnti p (p.A : ℝ) = 0 := by
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hBC : (p.B : ℝ) < (p.C : ℝ) := by exact_mod_cast hp.2.1
  unfold wAnti EposAnti; push_cast
  simp only [ite_eq_left (by linarith : (p.B : ℝ) - (p.l0 : ℝ) ≤ (p.A : ℝ)),
    ite_eq_left (by linarith : (p.B : ℝ) ≤ (p.A : ℝ)),
    ite_eq_left (by linarith : (p.C : ℝ) + (p.rp : ℝ) ≤ (p.A : ℝ)),
    ite_eq_left (le_refl (p.A : ℝ))]
  ring

/-- Generic exact Appendix A integral: `∫ t in (B - l₀ - r)..A, w(p, t) dt = p.H1`. -/
theorem wRamp_integral_total (p : RampParams) (hp : p.Valid) :
    ∫ t in ((p.B - p.l0 - p.r : ℚ) : ℝ)..(p.A : ℝ), wRamp p t = (p.H1 : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_wAnti p hp t)
    ((continuous_wRamp p hp).intervalIntegrable _ _), wAnti_at_A p hp, zero_sub]
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hBC : (p.B : ℝ) < (p.C : ℝ) := by exact_mod_cast hp.2.1
  have hl0_ne : (p.l0 : ℝ) ≠ 0 := by linarith
  have hb34_ne : (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) ≠ 0 := by linarith
  have hg : (p.gamma : ℝ) * (p.l0 : ℝ) = (p.m1 : ℝ) := by
    unfold RampParams.gamma; push_cast; field_simp [hl0_ne]
  have he : (p.eta : ℝ) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) = (p.c : ℝ) - (p.C : ℝ) - (p.rp : ℝ) / 2 := by
    unfold RampParams.eta RampParams.b3 RampParams.b4; push_cast
    rw [show (p.A : ℝ) - (p.rp : ℝ) / 2 - ((p.C : ℝ) + (p.rp : ℝ) / 2) = (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) by ring]
    field_simp [hb34_ne]; ring
  unfold wAnti EposAnti RampParams.H1 RampParams.Dramp RampParams.m1 RampParams.b2 at *
  push_cast at *
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith),
      ite_eq_right (by linarith), ite_eq_left (by linarith),
      ite_eq_right (by linarith), ite_eq_left (by linarith),
      ite_eq_right (by linarith), ite_eq_left (by linarith)]
  set t0 : ℝ := (p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ)
  set b2r : ℝ := (p.B : ℝ) - (p.r : ℝ) / 2
  set b3r : ℝ := (p.C : ℝ) + (p.rp : ℝ) / 2
  set b4r : ℝ := (p.A : ℝ) - (p.rp : ℝ) / 2
  set m1r : ℝ := (p.c : ℝ) - b2r
  have hL : (p.gamma : ℝ) * (p.l0 : ℝ) = m1r := hg
  have hE : (p.eta : ℝ) * (b4r - b3r) = (p.c : ℝ) - b3r := by dsimp [b3r, b4r]; linear_combination he
  have hD : (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) = b4r - b3r := by dsimp [b3r, b4r]; ring
  have h1 : ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ) + ((p.B : ℝ) - (p.l0 : ℝ))) / 2 - t0 = (p.r : ℝ) / 2 := by dsimp [t0]; ring
  have h2 : (((p.B : ℝ) - (p.r : ℝ)) + (p.B : ℝ)) / 2 - t0 = (p.l0 : ℝ) + (p.r : ℝ) / 2 := by dsimp [t0]; ring
  have h3 : ((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - t0 = b3r - t0 := by dsimp [b3r, t0]; ring
  have h4 : (((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - t0 = b4r - t0 := by dsimp [b4r, t0]; ring
  have hd1 : (p.B : ℝ) - (p.l0 : ℝ) - ((p.B : ℝ) - (p.l0 : ℝ) - (p.r : ℝ)) = (p.r : ℝ) := by ring
  have hd2 : (p.B : ℝ) - ((p.B : ℝ) - (p.r : ℝ)) = (p.r : ℝ) := by ring
  have hd3 : (p.C : ℝ) + (p.rp : ℝ) - (p.C : ℝ) = (p.rp : ℝ) := by ring
  have hd4 : (p.A : ℝ) - ((p.A : ℝ) - (p.rp : ℝ)) = (p.rp : ℝ) := by ring
  have hct0 : (p.c : ℝ) - t0 = m1r + (p.l0 : ℝ) + (p.r : ℝ) / 2 := by dsimp [m1r, b2r, t0]; ring
  have hpart1 : (p.gamma : ℝ) * ((p.r : ℝ) / 2) ^ 2 - (1 + (p.gamma : ℝ)) * ((p.l0 : ℝ) + (p.r : ℝ) / 2) ^ 2 +
      ((p.c : ℝ) - t0) ^ 2 = m1r * (m1r + (p.l0 : ℝ)) := by
    rw [hct0]; linear_combination -((p.l0 : ℝ) + (p.r : ℝ)) * hL
  have hpart2 : (1 - (p.eta : ℝ)) * (b3r - t0) ^ 2 + (p.eta : ℝ) * (b4r - t0) ^ 2 =
      ((p.c : ℝ) - t0) ^ 2 + (p.eta : ℝ) * (1 - (p.eta : ℝ)) * (b4r - b3r) ^ 2 := by
    have hct : (p.c : ℝ) - t0 = (b3r - t0) + (p.eta : ℝ) * (b4r - b3r) := by linear_combination -hE
    rw [hct]; ring
  rw [h1, h2, h3, h4, hd1, hd2, hd3, hd4, hD]
  linear_combination (hpart1 + hpart2) / 2

/-- Generic exact Appendix A tail bound: `∀ x ∈ [B, C], ∫ t in x..A, w(p, t) dt ≤ p.H2 x`. -/
theorem wRamp_tail_le_H2 (p : RampParams) (hp : p.Valid) {x : ℝ}
    (hB : (p.B : ℝ) ≤ x) (hC : x ≤ (p.C : ℝ)) :
    ∫ t in x..(p.A : ℝ), wRamp p t ≤
      (((p.c : ℝ) - x) ^ 2 + max 0 (p.Dramp : ℝ) + (p.rp : ℝ) ^ 2 / 12) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_wAnti p hp t)
    ((continuous_wRamp p hp).intervalIntegrable _ _), wAnti_at_A p hp, zero_sub]
  have hr : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hp.2.2.2.2.2.1
  have hrl : (p.r : ℝ) ≤ (p.l0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hrp : (0 : ℝ) < (p.rp : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.1
  have h2rp : 2 * (p.rp : ℝ) ≤ (p.A : ℝ) - (p.C : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hb34_ne : (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) ≠ 0 := by linarith
  have he : (p.eta : ℝ) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) = (p.c : ℝ) - (p.C : ℝ) - (p.rp : ℝ) / 2 := by
    unfold RampParams.eta RampParams.b3 RampParams.b4; push_cast
    rw [show (p.A : ℝ) - (p.rp : ℝ) / 2 - ((p.C : ℝ) + (p.rp : ℝ) / 2) = (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) by ring]
    field_simp [hb34_ne]; ring
  unfold wAnti EposAnti RampParams.Dramp; push_cast
  rw [ite_eq_left (by linarith : (p.B : ℝ) - (p.l0 : ℝ) ≤ x),
      ite_eq_left hB,
      ite_eq_right (by linarith : ¬((p.C : ℝ) + (p.rp : ℝ) ≤ x)),
      ite_eq_left hC,
      ite_eq_right (by linarith : ¬((p.A : ℝ) ≤ x)),
      ite_eq_left (by linarith : x ≤ (p.A : ℝ) - (p.rp : ℝ))]
  set b3r : ℝ := (p.C : ℝ) + (p.rp : ℝ) / 2
  set b4r : ℝ := (p.A : ℝ) - (p.rp : ℝ) / 2
  have hD : (p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ) = b4r - b3r := by dsimp [b3r, b4r]; ring
  have hE : (p.eta : ℝ) * (b4r - b3r) = (p.c : ℝ) - b3r := by rw [← hD]; dsimp [b3r]; linear_combination he
  have hpart : (1 - (p.eta : ℝ)) * (b3r - x) ^ 2 + (p.eta : ℝ) * (b4r - x) ^ 2 =
      ((p.c : ℝ) - x) ^ 2 + (p.eta : ℝ) * (1 - (p.eta : ℝ)) * (b4r - b3r) ^ 2 := by
    have hcx : (p.c : ℝ) - x = (b3r - x) + (p.eta : ℝ) * (b4r - b3r) := by linear_combination -hE
    rw [hcx]; ring
  have h1 : ((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - x = b3r - x := by dsimp [b3r]; ring
  have h2 : (((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - x = b4r - x := by dsimp [b4r]; ring
  have hd1 : (p.C : ℝ) + (p.rp : ℝ) - (p.C : ℝ) = (p.rp : ℝ) := by ring
  have hd2 : (p.A : ℝ) - ((p.A : ℝ) - (p.rp : ℝ)) = (p.rp : ℝ) := by ring
  have hexact :
      -((p.gamma : ℝ) * 0 - (1 + (p.gamma : ℝ)) * 0 +
        (1 - (p.eta : ℝ)) * (-(((p.C : ℝ) + ((p.C : ℝ) + (p.rp : ℝ))) / 2 - x) ^ 2 / 2 - (((p.C : ℝ) + (p.rp : ℝ)) - (p.C : ℝ)) ^ 2 / 24) +
        (p.eta : ℝ) * (-((((p.A : ℝ) - (p.rp : ℝ)) + (p.A : ℝ)) / 2 - x) ^ 2 / 2 - ((p.A : ℝ) - ((p.A : ℝ) - (p.rp : ℝ))) ^ 2 / 24)) =
      (((p.c : ℝ) - x) ^ 2 + (p.eta : ℝ) * (1 - (p.eta : ℝ)) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) ^ 2 + (p.rp : ℝ) ^ 2 / 12) / 2 := by
    rw [h1, h2, hd1, hd2, hD]; linear_combination hpart / 2
  rw [hexact]
  have hle : (p.eta : ℝ) * (1 - (p.eta : ℝ)) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) ^ 2 ≤
      max 0 ((p.eta : ℝ) * (1 - (p.eta : ℝ)) * ((p.A : ℝ) - (p.C : ℝ) - (p.rp : ℝ)) ^ 2) :=
    le_max_right _ _
  linarith

end ChenPosV2
