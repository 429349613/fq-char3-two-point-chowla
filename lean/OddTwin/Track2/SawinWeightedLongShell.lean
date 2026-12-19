module

public import OddTwin.Track2.SawinPackedMarkInput
public import OddTwin.Track2.SawinShiftedLongKTail

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.SawinPackedMarkInput OddTwin.SawinGlobalKTally OddTwin.SawinShiftedLongKTail
open scoped BigOperators Classical

namespace OddTwin.SawinWeightedLongShell

variable {F : Type*} [Field F] [Fintype F]

theorem abs_gamma_le_monic_divisor_card (d : ℕ) (Y : F[X]) (hY : Y ≠ 0) :
    |gamma F d Y| ≤ (Nat.card (MonicDivisor Y) : ℝ) := by
  classical
  let s := Finset.univ.filter fun J : OddTwin.M F d => (J : F[X]) ∣ Y
  let z (J : OddTwin.M F d) := (OddTwin.moebius F (Y / J.1) : ℝ)
  have he : gamma F d Y = ∑ J ∈ s, z J := by
    unfold gamma
    rw [Finset.sum_filter]
  let f : s → MonicDivisor Y := fun J =>
    ⟨J.1.1, J.1.2.1, (Finset.mem_filter.mp J.2).2⟩
  have hf : Function.Injective f := fun J J' h => Subtype.ext
    (Subtype.ext (congrArg (fun D : MonicDivisor Y => D.1) h))
  let g : MonicDivisor Y → GlobalK (normalize Y) Y.natDegree := fun A =>
    ⟨A.1, A.2.1, natDegree_le_of_dvd A.2.2 hY,
      fun p hp => dvd_normalize_iff.mpr ((dvd_of_mem_normalizedFactors hp).trans A.2.2)⟩
  have hg : Function.Injective g := fun A A' h => Subtype.ext
    (congrArg (fun K : GlobalK (normalize Y) Y.natDegree => K.1) h)
  let _ : Finite (MonicDivisor Y) := Finite.of_injective g hg
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := s), Fintype.card_coe] at hc
  rw [he]
  calc
    _ ≤ ∑ J ∈ s, |z J| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro J _
      unfold z OddTwin.moebius UniqueFactorizationMonoid.moebius
      split <;> simp
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using (by exact_mod_cast hc :
      (s.card : ℝ) ≤ (Nat.card (MonicDivisor Y) : ℝ))

/-- The complete positive long-K shell, including the true inner marked
divisor multiplicity, not merely one term per Y. The exponent pays η/4 for
this multiplicity, in addition to the checked shifted pair count. -/
theorem weighted_long_K_double_sum (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n d : ℕ) (T : F[X]), T.Monic → T.natDegree ≤ n →
      ∀ (slope : Fˣ) (h : F[X]), h ∈ OddTwin.admissibleShift F n slope →
      (∑ K : GlobalK T n, if
        η * (n : ℝ) ≤ (K.1.natDegree : ℝ) ∧ T.natDegree + K.1.natDegree ≤ n
        then ∑ Y : OddTwin.M F (n - (T.natDegree + K.1.natDegree)),
          |gamma F d Y.1| * (Nat.card (MonicDivisor (T * K.1 * Y.1 - h)) : ℝ)
        else 0) ≤ B * (Fintype.card F : ℝ) ^ ((1 - η / 4) * (n : ℝ)) := by
  obtain ⟨BA,hBA,hA⟩ := monic_divisor_card_bound (F := F) (η / 4) (by positivity)
  obtain ⟨BK,hBK,hK⟩ := shifted_long_K_double_sum (F := F) η hη
  refine ⟨BA*BK,mul_pos hBA hBK,?_⟩
  intro n d T hTm hTn slope h hh
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let c := BA * q ^ (η / 4 * (n : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let long (K : GlobalK T n) :=
    if η * (n : ℝ) ≤ (K.1.natDegree : ℝ) ∧ T.natDegree + K.1.natDegree ≤ n
    then ∑ Y : OddTwin.M F (n - (T.natDegree + K.1.natDegree)),
      (Nat.card (MonicDivisor (T * K.1 * Y.1 - h)) : ℝ) else 0
  calc
    _ ≤ ∑ K : GlobalK T n, c * long K := by
      apply Finset.sum_le_sum
      intro K _
      dsimp only [long]
      split_ifs
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro Y _
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (abs_gamma_le_monic_divisor_card d Y.1 Y.2.1.ne_zero).trans
          (hA n Y.1 Y.2.1.ne_zero (Y.2.2.trans_le (Nat.sub_le ..)))
      · simp
    _ = c * (∑ K : GlobalK T n, long K) := (Finset.mul_sum ..).symm
    _ ≤ c * (BK * q ^ ((1 - η / 2) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (hK n T hTm hTn slope h hh) hc
    _ = _ := by
      dsimp [c]
      rw [show (1 - η / 4) * (n : ℝ) = η / 4 * n + (1 - η / 2) * n by ring,
        Real.rpow_add hq]
      ring

#print axioms abs_gamma_le_monic_divisor_card
#print axioms weighted_long_K_double_sum

end OddTwin.SawinWeightedLongShell
