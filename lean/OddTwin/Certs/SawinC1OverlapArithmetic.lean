module

public import OddTwin.Certs.SchurWeylC2
public import OddTwin.Certs.SawinC1Positive

/-!
# Overlap arithmetic and the leading alternating C1 derivative

This module proves the finite overlap reindexings, including the
exact cancellation of the adjacent derivative binomials. The model
here is not an assertion that it equals the trace on the restricted
representation; that assertion requires the corresponding diagonal
transport theorem.
-/

@[expose] public section

noncomputable section

open Finset

namespace OddTwin.Certs.SawinC1

/-- Sum the contribution of the terms in one prescribed overlap. -/
def overlapSum (d k r : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ a ∈ range (d + 1), ∑ b ∈ range (k + 1), if a + b = r then f a b else 0

theorem overlapSum_by_left (d k r : ℕ) (f : ℕ → ℕ → ℤ) :
    overlapSum d k r f = ∑ a ∈ range (d + 1),
      if a ≤ r ∧ r - a ≤ k then f a (r - a) else 0 := by
  unfold overlapSum
  apply sum_congr rfl
  intro a _
  by_cases ha : a ≤ r
  · have he (b : ℕ) : a + b = r ↔ b = r - a := by omega
    simp [he, ha]
  · have he (b : ℕ) : a + b ≠ r := by omega
    simp [he, ha]

theorem overlapSum_by_right (d k r : ℕ) (f : ℕ → ℕ → ℤ) :
    overlapSum d k r f = ∑ b ∈ range (k + 1),
      if b ≤ r ∧ r - b ≤ d then f (r - b) b else 0 := by
  unfold overlapSum
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : b ≤ r
  · have he (a : ℕ) : a + b = r ↔ a = r - b := by omega
    simp [he, hb]
  · have he (a : ℕ) : a + b ≠ r := by omega
    simp [he, hb]

/-- The sign of the removed overlap is the product of the two removed-degree signs. -/
theorem overlapSum_alternating (d k : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ r ∈ range (d + k + 1), (-1 : ℤ)^r * overlapSum d k r f) =
      ∑ a ∈ range (d + 1), (-1 : ℤ)^a *
        ∑ b ∈ range (k + 1), (-1 : ℤ)^b * f a b := by
  calc
    _ = ∑ r ∈ range (d + k + 1), ∑ a ∈ range (d + 1), ∑ b ∈ range (k + 1),
        if a + b = r then (-1 : ℤ)^r * f a b else 0 := by
      simp only [overlapSum, mul_sum, mul_ite, mul_zero]
    _ = ∑ a ∈ range (d + 1), ∑ b ∈ range (k + 1), ∑ r ∈ range (d + k + 1),
        if a + b = r then (-1 : ℤ)^r * f a b else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have hs : a + b ∈ range (d + k + 1) := by
        simp only [mem_range] at *
        omega
      rw [sum_eq_single_of_mem (a + b) hs]
      · rw [ite_eq_left rfl, pow_add, mul_assoc]
      · intro r _ hr
        exact ite_eq_right (Ne.symm hr)

theorem sum_range_supported_zero_one (k : ℕ) (f : ℕ → ℤ) (h : ∀ b, 2 ≤ b → f b = 0) :
    (∑ b ∈ range (k + 1), f b) = f 0 + (if 0 < k then f 1 else 0) := by
  calc
    _ = ∑ b ∈ range (k + 1), ((if b = 0 then f 0 else 0) + (if b = 1 then f 1 else 0)) := by
      apply sum_congr rfl
      intro b _
      by_cases h0 : b = 0
      · subst b
        simp
      · by_cases h1 : b = 1
        · subst b
          simp
        · simp [h0, h1, h b (by omega)]
    _ = _ := by simp [sum_add_distrib]

end OddTwin.Certs.SawinC1

namespace OddTwin.Certs.SchurWeyl

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A mixed derivative in every letter vanishes when the total degree is
less than the number of letters. -/
theorem mixedWeightNumber_eq_zero_of_degree_lt (d k : ℕ) (h : d + k < Fintype.card A) :
    mixedWeightNumber A d k = 0 := by
  unfold mixedWeightNumber
  refine sum_eq_zero fun s _ => sum_eq_zero fun c _ => ?_
  by_contra hn
  have hh (a : A) : 1 ≤ c.val a + exteriorExponent s.val a := by
    by_contra ha
    exact hn (prod_eq_zero (mem_univ a) (by omega))
  have hcard : Fintype.card A ≤ k + d := by
    calc
      _ = ∑ a : A, (1 : ℕ) := by simp
      _ ≤ ∑ a : A, (c.val a + exteriorExponent s.val a) := sum_le_sum fun a _ => hh a
      _ = k + d := by rw [sum_add_distrib, c.property, sum_exteriorExponent, s.property]
  omega

/-- The unsigned mixed derivative count in all degrees, including the
vanishing range not needed for C2. -/
theorem mixedWeightNumber_fin_eq_choose (m d k : ℕ) (hm : 1 ≤ m) :
    mixedWeightNumber (Fin m) d k = m.choose d * (d + k + m - 1).choose (2 * m - 1) := by
  by_cases h : m ≤ d + k
  · simpa only [Fintype.card_fin] using
      mixedWeightNumber_eq_choose (A := Fin m) d k (by rw [Fintype.card_fin]; omega) (by simpa using h)
  · rw [mixedWeightNumber_eq_zero_of_degree_lt (A := Fin m) d k
      (by simpa using Nat.lt_of_not_ge h)]
    rw [Nat.choose_eq_zero_of_lt (show d + k + m - 1 < 2 * m - 1 by omega), mul_zero]

/-- The adjacent derivative binomials collapse by Pascal's identity. -/
theorem mixedWeightNumber_first_difference (m p k : ℕ) (hm : 2 ≤ m) :
    (mixedWeightNumber (Fin m) p k : ℤ) -
      (if 0 < k then (mixedWeightNumber (Fin m) p (k - 1) : ℤ) else 0) =
      SawinC1.leadingC1Count m p k := by
  by_cases hk : 0 < k
  · rw [ite_eq_left hk, mixedWeightNumber_fin_eq_choose _ _ _ (by omega),
      mixedWeightNumber_fin_eq_choose _ _ _ (by omega), SawinC1.leadingC1Count]
    push_cast
    have h₀ : p + k + m - 1 = (p + k + m - 2) + 1 := by omega
    have h₁ : p + (k - 1) + m - 1 = p + k + m - 2 := by omega
    have h₂ : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [h₀, h₁, h₂, Nat.choose_succ_succ]
    push_cast
    ring
  · have hk0 : k = 0 := by omega
    subst k
    rw [ite_eq_right hk, sub_zero, mixedWeightNumber_fin_eq_choose _ _ _ (by omega),
      SawinC1.leadingC1Count]
    push_cast
    rcases lt_trichotomy p m with h | rfl | h
    · rw [Nat.choose_eq_zero_of_lt (show p + 0 + m - 1 < 2 * m - 1 by omega),
        Nat.choose_eq_zero_of_lt (show p + 0 + m - 2 < 2 * m - 2 by omega)]
    · rw [show p + 0 + p - 1 = 2 * p - 1 by omega,
        show p + 0 + p - 2 = 2 * p - 2 by omega]
      simp
    · rw [Nat.choose_eq_zero_of_lt h]
      simp

/-- The finite model of the derivative in one genuinely feasible overlap. -/
def restrictedMixedDerivativeModel (m d k r : ℕ) : ℤ :=
  SawinC1.overlapSum d k r fun a b =>
    if b ≤ 1 then (mixedWeightNumber (Fin m) (d - a) (k - b) : ℤ) else 0

/-- The alternating leading finite derivative model in exactly the
form needed by the already verified positive C1 series. -/
theorem restrictedMixedDerivative_alternating (m d k : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ range (d + k + 1), (-1 : ℤ)^r * restrictedMixedDerivativeModel m d k r) =
      SawinC1.alternateInFirst (fun j => SawinC1.leadingC1Count m j k) d := by
  unfold restrictedMixedDerivativeModel
  rw [SawinC1.overlapSum_alternating]
  unfold SawinC1.alternateInFirst
  rw [← sum_range_reflect (fun j => (-1 : ℤ) ^ (d - j) * SawinC1.leadingC1Count m j k) (d + 1)]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ d := by simpa using ha
  have hd : d - (d - a) = a := by omega
  simp only [Nat.add_sub_cancel, hd]
  congr 1
  rw [SawinC1.sum_range_supported_zero_one]
  · by_cases hk : 0 < k <;>
      simpa [sub_eq_add_neg, hk] using mixedWeightNumber_first_difference m (d - a) k hm
  · intro b hb
    simp [show ¬ b ≤ 1 by omega]

/-- The complete finite overlap model now matches the positive formula,
once the actual restricted dimension and trace are transported to it. -/
theorem restrictedC1Model_eq_positive (m d k : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ range (d + k + 1), (-1 : ℤ)^r * restrictedMixedDerivativeModel m d k r) -
      SawinC1.sawinDimensionCorrection m (d + k) (SawinC1.removedDimensionModel m d k) =
      SawinC1.positiveC1Count m d k := by
  rw [restrictedMixedDerivative_alternating _ _ _ hm, ← SawinC1.correctedC1Count,
    SawinC1.correctedC1Count_eq_positive _ _ _ hm]

end OddTwin.Certs.SchurWeyl

end
