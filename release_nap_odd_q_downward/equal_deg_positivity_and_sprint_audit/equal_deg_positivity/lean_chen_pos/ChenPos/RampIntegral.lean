import ChenPos.RampDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Appendix A Exact Calculus Integrals of `w(t)` (Author: nap)
Proves via `intervalIntegral.integral_eq_sub_of_hasDerivAt` using the `C¹` piecewise-cubic
antiderivative `wAnti`:
- `wRamp_integral_total`: `∫ t in (B - l₀ - r)..A, wRamp t = 41687 / 4000000 = H₁`
- `wRamp_tail_le_H2`: `∀ x ∈ [B, C], ∫ t in x..A, wRamp t ≤ H2A x`
-/

open MeasureTheory intervalIntegral

namespace ChenPos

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
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
      unfold EposAnti; rw [ite_eq_left (le_of_lt (Set.mem_Ioi.mp hs))]
  by_cases hlt : t < lo
  · unfold Epos; rw [ite_eq_right (by linarith), ite_eq_left hlt.le]
    exact (hlin t).congr_of_eventuallyEq <| Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
      have hsl := Set.mem_Iio.mp hs; unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_left hsl.le]
  by_cases hmid : lo < t ∧ t < hi
  · unfold Epos; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact (hcub t).congr_of_eventuallyEq <| Filter.eventually_of_mem (Ioo_mem_nhds hmid.1 hmid.2) fun s hs => by
      have ⟨hs1, hs2⟩ := Set.mem_Ioo.mp hs; unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hcase : t = lo ∨ t = hi := by
    by_cases h1 : t = lo; · exact Or.inl h1
    · right; linarith [not_and.mp hmid (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1))]
  rcases hcase with hlo | hhi
  · -- Corner `t = lo`: match left and right derivatives (`= (hi - lo)/2`).
    subst t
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
                ite_eq_right (by linarith [lt_of_le_of_ne hs1 (Ne.symm hse)])])
          hval_r
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h)
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := lo) ▸ hL.union hR)
  · -- Corner `t = hi`: match left and right derivatives (`= 0`).
    subst t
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
          · unfold EposAnti; rw [ite_eq_left hsh]; have : s = hi := by linarith
            rw [this]; ring
          · by_cases hsl : s ≤ lo
            · have : s = lo := by linarith
              rw [this]; unfold EposAnti; rw [ite_eq_right (by linarith), ite_eq_left le_rfl]
              field_simp [hd]; ring
            · unfold EposAnti; rw [ite_eq_right hsh, ite_eq_right hsl]) (by simp [EposAnti])
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h)
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := hi) ▸ hL.union hR)

/-- Exact `C¹` antiderivative of `wRamp`. -/
noncomputable def wAnti (t : ℝ) : ℝ :=
  (gammaA : ℝ) * EposAnti ((BA - l0A - rA : ℚ) : ℝ) ((BA - l0A : ℚ) : ℝ) t -
  (1 + (gammaA : ℝ)) * EposAnti ((BA - rA : ℚ) : ℝ) (BA : ℝ) t +
  (1 - (etaA : ℝ)) * EposAnti (CA : ℝ) ((CA + rpA : ℚ) : ℝ) t +
  (etaA : ℝ) * EposAnti ((AA - rpA : ℚ) : ℝ) (AA : ℝ) t

theorem hasDerivAt_wAnti (t : ℝ) : HasDerivAt wAnti (wRamp t) t := by
  have h1 := (hasDerivAt_EposAnti (lo := ((BA - l0A - rA : ℚ) : ℝ)) (hi := ((BA - l0A : ℚ) : ℝ))
    (by norm_num [BA, l0A, rA]) t).const_mul (gammaA : ℝ)
  have h2 := (hasDerivAt_EposAnti (lo := ((BA - rA : ℚ) : ℝ)) (hi := (BA : ℝ))
    (by norm_num [BA, rA]) t).const_mul (1 + (gammaA : ℝ))
  have h3 := (hasDerivAt_EposAnti (lo := (CA : ℝ)) (hi := ((CA + rpA : ℚ) : ℝ))
    (by norm_num [CA, rpA]) t).const_mul (1 - (etaA : ℝ))
  have h4 := (hasDerivAt_EposAnti (lo := ((AA - rpA : ℚ) : ℝ)) (hi := (AA : ℝ))
    (by norm_num [AA, rpA]) t).const_mul (etaA : ℝ)
  exact ((h1.sub h2).add h3).add h4

private lemma continuous_wRamp : Continuous wRamp := by
  have hE : ∀ {lo hi : ℝ}, lo < hi → Continuous (Epos lo hi) := fun {lo hi} h => by
    have h1 : Continuous (fun t : ℝ => if t ≤ lo then (lo + hi) / 2 - t
        else (hi - t) ^ 2 / (2 * (hi - lo))) :=
      Continuous.if_le (by continuity) (by continuity) continuous_id continuous_const
        fun t ht => by
          rw [ht]; field_simp [show hi - lo ≠ 0 by linarith]; ring
    exact Continuous.if_le continuous_const h1 continuous_const continuous_id
      fun t ht => by rw [← ht, ite_eq_right (by linarith)]; ring
  unfold wRamp
  have c1 := hE (lo := ((BA - l0A - rA : ℚ) : ℝ)) (hi := ((BA - l0A : ℚ) : ℝ))
    (by norm_num [BA, l0A, rA])
  have c2 := hE (lo := ((BA - rA : ℚ) : ℝ)) (hi := (BA : ℝ)) (by norm_num [BA, rA])
  have c3 := hE (lo := (CA : ℝ)) (hi := ((CA + rpA : ℚ) : ℝ)) (by norm_num [CA, rpA])
  have c4 := hE (lo := ((AA - rpA : ℚ) : ℝ)) (hi := (AA : ℝ)) (by norm_num [AA, rpA])
  exact (((continuous_const.mul c1).sub (continuous_const.mul c2)).add
    (continuous_const.mul c3)).add (continuous_const.mul c4)

/-- Exact Appendix A integral: `∫ t in (B - l₀ - r)..A, w(t) dt = 41687/4000000 = H₁`. -/
theorem wRamp_integral_total :
    ∫ t in ((BA - l0A - rA : ℚ) : ℝ)..(AA : ℝ), wRamp t = (H1A : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_wAnti t)
    (continuous_wRamp.intervalIntegrable _ _)]
  unfold wAnti EposAnti
  norm_num [BA, CA, AA, rA, l0A, rpA, gammaA, etaA, m1A, cA, b2A, b3A, b4A, H1A, DrampA]

/-- Exact Appendix A tail bound: `∀ x ∈ [B, C], ∫ t in x..A, w(t) dt ≤ H₂(x)`. -/
theorem wRamp_tail_le_H2 {x : ℝ} (hB : (BA : ℝ) ≤ x) (hC : x ≤ (CA : ℝ)) :
    ∫ t in x..(AA : ℝ), wRamp t ≤
      (((cA : ℝ) - x) ^ 2 + max 0 (DrampA : ℝ) + (rpA : ℝ) ^ 2 / 12) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_wAnti t)
    (continuous_wRamp.intervalIntegrable _ _)]
  unfold wAnti EposAnti
  norm_num [BA, CA, AA, rA, l0A, rpA, gammaA, etaA, m1A, cA, b2A, b3A, b4A, DrampA] at hB hC ⊢
  rw [ite_eq_left (by linarith : (7 / 25 : ℝ) ≤ x), ite_eq_left (by linarith : (9 / 25 : ℝ) ≤ x),
      ite_eq_right (by linarith : ¬((211 / 500 : ℝ) ≤ x)), ite_eq_left hC,
      ite_eq_right (by linarith : ¬((11 / 25 : ℝ) ≤ x)), ite_eq_left (by linarith : x ≤ 87 / 200)]
  nlinarith

end ChenPos
