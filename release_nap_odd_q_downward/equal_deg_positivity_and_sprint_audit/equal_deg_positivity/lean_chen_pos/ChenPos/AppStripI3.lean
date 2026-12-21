import ChenPos.AppStripI0
import ChenPos.AppStripI1
import ChenPos.AppStripI2

/-!
# Appendix A Certified Upper Bound: I₃* < 5560/1000, ∑ I_k* < 18, Strip < 15/100 (Author: nap)
Links I₃* directly to proved `agm_const_lt`, M0_three_halves_lt, ln2_hi_lt,
checkM0, and checkLog12Hi4 via kernel decide.
-/

namespace ChenPos

def i3Cert : ℕ × ℕ × ℕ × ℕ := (801, 398, 699410, 61824)
def i3Log : ℕ × ℕ × ℕ := (199, 100, 688135)

theorem i3Cert_ok : checkM0 i3Cert.1 i3Cert.2.1 i3Cert.2.2.1 i3Cert.2.2.2 = true := by decide
theorem i3Log_ok : checkLog12Hi4 i3Log.1 i3Log.2.1 i3Log.2.2 1000000 = true := by decide

theorem I3Real_lt : I3Real < (5560 : ℝ) / 1000 := by
  have hu : UReal ((BA : ℝ) + 3 * (zA : ℝ)) 1 ≤ (61824 : ℝ) / 100000 := by
    have h := M0_le_of_check i3Cert_ok
    unfold UReal
    have heq : (4998 / 10000 - ((BA : ℝ) + 3 * (zA : ℝ))) / (2 * (zA : ℝ) * 1) =
        (i3Cert.1 : ℝ) / (i3Cert.2.1 : ℝ) := by norm_num [i3Cert, BA, zA, AA]
    rw [heq]; exact h
  have hlog : Real.log (((zA : ℝ) / 2) / (rpA : ℝ)) ≤ (688135 : ℝ) / 1000000 := by
    have h := log12Hi4_le_of_check i3Log_ok
    have heq : ((zA : ℝ) / 2) / (rpA : ℝ) = (i3Log.1 : ℝ) / (i3Log.2.1 : ℝ) := by
      norm_num [i3Log, zA, rpA, AA]
    rw [heq]; exact h
  have hL1 : LReal (zA : ℝ) (rA : ℝ) = 199 / 260 := by
    unfold LReal; rw [ite_eq_left (by norm_num [zA, rA, AA])]; norm_num [zA, rA, AA]
  have hL2 : LReal ((zA : ℝ) / 2) (rpA : ℝ) ≤ 1 + (688135 : ℝ) / 1000000 := by
    unfold LReal; rw [ite_eq_right (by norm_num [zA, rpA, AA])]; linarith
  have hmin : min (16 * (1 - Real.log 2) ^ 2) (UReal ((BA : ℝ) + 3 * (zA : ℝ)) 1) ≤
      min (151 / 100 : ℝ) (61824 / 100000) :=
    min_le_min agm_const_lt.le hu
  have hagm := agm_const_lt
  have hln2 := ln2_hi_lt
  have hm32 := M0_three_halves_lt
  have hL2_nn : 0 ≤ LReal ((zA : ℝ) / 2) (rpA : ℝ) := by
    unfold LReal; rw [ite_eq_right (by norm_num [zA, rpA, AA])]
    linarith [Real.log_nonneg (by norm_num [zA, rpA, AA] : (1 : ℝ) ≤ ((zA : ℝ) / 2) / (rpA : ℝ))]
  unfold I3Real; rw [hL1]
  have hc1 : (0 : ℝ) ≤ 2 * (gammaA : ℝ) + 1 := by norm_num [gammaA, m1A, cA, b2A, BA, rA, l0A]
  have hc2 : (0 : ℝ) ≤ |1 - (etaA : ℝ)| + (etaA : ℝ) := by
    norm_num [etaA, cA, b2A, b3A, b4A, BA, CA, AA, rpA, m1A, rA, l0A]
  have hm1 := mul_le_mul_of_nonneg_left hmin hc1
  have hm2 : M0 (3 / 2) * LReal ((zA : ℝ) / 2) (rpA : ℝ) ≤ (73 / 100 : ℝ) * (1 + 688135 / 1000000) :=
    mul_le_mul hm32.le hL2 hL2_nn (by norm_num)
  have hm3 : 16 * (1 - Real.log 2) ^ 2 * Real.log 2 ≤ (151 / 100 : ℝ) * (693148 / 1000000) :=
    mul_le_mul hagm.le (by push_cast at hln2; linarith) (Real.log_nonneg (by norm_num)) (by norm_num)
  norm_num [gammaA, m1A, etaA, cA, b2A, b3A, b4A, BA, CA, AA, rA, l0A, rpA] at hm1 hm2 hm3 ⊢
  linarith

theorem sum_I_lt_18 : I0Real + I1Real + I2Real + I3Real < 18 := by
  linarith [I0Real_lt, I1Real_lt, I2Real_lt, I3Real_lt]

/-- Final Appendix A strip bound: < 15/100. -/
theorem stripBoundReal_lt : stripBoundReal < (15 : ℝ) / 100 := by
  unfold stripBoundReal
  have hS := sum_I_lt_18
  norm_num [dA, cA] at ⊢
  linarith

end ChenPos
