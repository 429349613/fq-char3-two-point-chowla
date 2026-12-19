module

public import OddTwin.Track2.SawinGlobalKTally
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinGlobalKTally
open scoped BigOperators Classical

namespace OddTwin.SawinShiftedLongKTail

variable {F : Type*} [Field F] [Fintype F]

/-- Monic divisors of an arbitrary nonzero polynomial, with no primality cutoff. -/
abbrev MonicDivisor (P : F[X]) := {A : F[X] // A.Monic ∧ A ∣ P}

theorem monic_divisor_card_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (P : F[X]), P ≠ 0 → P.natDegree ≤ n →
      (Nat.card (MonicDivisor P) : ℝ) ≤ B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  obtain ⟨B, hB, H⟩ := global_K_card_le_subexponential (F := F) ε hε
  refine ⟨B, hB, ?_⟩
  intro n P hP hn
  let f : MonicDivisor P → GlobalK (normalize P) n := fun A =>
    ⟨A.1, A.2.1, (natDegree_le_of_dvd A.2.2 hP).trans hn,
      fun p hp => dvd_normalize_iff.mpr ((dvd_of_mem_normalizedFactors hp).trans A.2.2)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun K : GlobalK (normalize P) n => K.1) h)
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := GlobalK (normalize P) n)] at hb
  have hn' : (normalize P).natDegree ≤ n := by simpa only [natDegree_normalize] using hn
  exact (by exact_mod_cast hb : (Nat.card (MonicDivisor P) : ℝ) ≤
    (Fintype.card (GlobalK (normalize P) n) : ℝ)).trans (H n (normalize P) (monic_normalize hP) hn')

omit [Fintype F] in
private theorem shifted_payload_degree {n : ℕ} {slope : Fˣ} {h P : F[X]}
    (hh : h ∈ OddTwin.admissibleShift F n slope) (hP : P ∈ OddTwin.M F n) :
    P - h ≠ 0 ∧ (P - h).natDegree = n := by
  let Y : OddTwin.M F n := ⟨P, hP⟩
  let E := OddTwin.affineMonicEquiv F hh
  let X := E.symm Y
  have he := congrArg (fun Z : OddTwin.M F n => Z.1) (E.apply_symm_apply Y)
  change C (slope : F) * X.1 + h = P at he
  have hs : P - h = C (slope : F) * X.1 := by rw [← he, add_sub_cancel_right]
  rw [hs]
  exact ⟨mul_ne_zero (C_ne_zero.mpr (Units.ne_zero slope)) X.2.1.ne_zero,
    (natDegree_C_mul (Units.ne_zero slope)).trans X.2.2⟩

/-- Actual normalized degree budget for the high-K shifted-divisor double sum.
This counts every possible outer A divisor and every monic Y-cofactor;
all further sieve restrictions only reduce this positive counting bound. -/
theorem shifted_long_K_double_sum (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (T : F[X]), T.Monic → T.natDegree ≤ n →
      ∀ (slope : Fˣ) (h : F[X]), h ∈ OddTwin.admissibleShift F n slope →
      (∑ K : GlobalK T n, if
        η * (n : ℝ) ≤ (K.1.natDegree : ℝ) ∧ T.natDegree + K.1.natDegree ≤ n
        then ∑ Y : OddTwin.M F (n - (T.natDegree + K.1.natDegree)),
          (Nat.card (MonicDivisor (T * K.1 * (Y : F[X]) - h)) : ℝ) else 0) ≤
        B * (Fintype.card F : ℝ) ^ ((1 - η / 2) * (n : ℝ)) := by
  let ε := η / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨BA, hBA, hA⟩ := monic_divisor_card_bound (F := F) ε hε
  obtain ⟨BK, hBK, hK⟩ := global_K_card_le_subexponential (F := F) ε hε
  refine ⟨BA * BK, mul_pos hBA hBK, ?_⟩
  intro n T hT hTn slope h hh
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  have hpoint (K : GlobalK T n) :
      (if η * (n : ℝ) ≤ (K.1.natDegree : ℝ) ∧ T.natDegree + K.1.natDegree ≤ n then
          ∑ Y : OddTwin.M F (n - (T.natDegree + K.1.natDegree)),
            (Nat.card (MonicDivisor (T * K.1 * (Y : F[X]) - h)) : ℝ)
        else 0) ≤ BA * q ^ ((1 - η + ε) * (n : ℝ)) := by
    split_ifs with hL
    · let d := n - (T.natDegree + K.1.natDegree)
      have hY (Y : OddTwin.M F d) :
          (Nat.card (MonicDivisor (T * K.1 * (Y : F[X]) - h)) : ℝ) ≤
            BA * q ^ (ε * (n : ℝ)) := by
        have hm : (T * K.1 * (Y : F[X])).Monic := (hT.mul K.2.1).mul Y.2.1
        have hdeg : (T * K.1 * (Y : F[X])).natDegree = n := by
          rw [(hT.mul K.2.1).natDegree_mul Y.2.1, hT.natDegree_mul K.2.1, Y.2.2]
          exact Nat.add_sub_of_le hL.2
        have hs := shifted_payload_degree hh (⟨hm, hdeg⟩ :
            T * K.1 * (Y : F[X]) ∈ OddTwin.M F n)
        exact hA n _ hs.1 hs.2.le
      have hd : (d : ℝ) ≤ (1 - η) * (n : ℝ) := by
        dsimp [d]
        rw [Nat.cast_sub hL.2, Nat.cast_add]
        linarith [hL.1, Nat.cast_nonneg (α := ℝ) T.natDegree]
      calc
        _ ≤ ∑ _Y : OddTwin.M F d, BA * q ^ (ε * (n : ℝ)) :=
          Finset.sum_le_sum (fun Y _ => hY Y)
        _ = BA * q ^ ((d : ℝ) + ε * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, OddTwin.card_M]
          simp only [nsmul_eq_mul, Nat.cast_pow]
          rw [Real.rpow_add hq0, Real.rpow_natCast]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hBA.le
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          linarith
    · positivity
  calc
    _ ≤ ∑ _K : GlobalK T n, BA * q ^ ((1 - η + ε) * (n : ℝ)) :=
      Finset.sum_le_sum (fun K _ => hpoint K)
    _ = (Fintype.card (GlobalK T n) : ℝ) * (BA * q ^ ((1 - η + ε) * (n : ℝ))) := by
      simp [nsmul_eq_mul]
    _ ≤ (BK * q ^ (ε * (n : ℝ))) * (BA * q ^ ((1 - η + ε) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right (hK n T hT hTn) (by positivity)
    _ = _ := by
      have he : ε * (n : ℝ) + (1 - η + ε) * (n : ℝ) = (1 - η / 2) * (n : ℝ) := by
        dsimp [ε]
        ring
      rw [← he, Real.rpow_add hq0]
      ring

#print axioms monic_divisor_card_bound
#print axioms shifted_long_K_double_sum

end OddTwin.SawinShiftedLongKTail
