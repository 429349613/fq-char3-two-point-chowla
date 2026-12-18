module

public import OddTwin.Core.TwoCopySquareSupport
public import Mathlib.Algebra.Polynomial.Inductions

import Mathlib.Tactic

/-!
# Complementary Frobenius jet coordinates

Aside from the derivative-free residue class, we isolate another class of
coefficients. The one-zero bound on each jet line then gives an actual
finite cardinality bound for the exceptional complementary coordinates.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.TwoCopyCollisionCount (kernelLength mem_box_mul_expand_iff kernelLength_le_half_rounded movingWronskian)
open OddTwin.TwoCopyDerivativeExceptional (FrobComplement numFrobSlots card_frob_complement
  lt_numFrobSlots_iff_mul_lt frobSplit ratioIsPower)
open OddTwin.TwoCopySquareSupport (selfCandidate card_selfCandidate_zero_jet_one_le
  card_selfCandidate_zero_jet_two_le)

namespace OddTwin.FrobeniusJetExceptional

@[expose] public section

variable {F : Type*} [Field F]

noncomputable def jetCoeff (p j : ℕ) (x : F[X]) : F[X] :=
  contract p ((Polynomial.divX^[j]) x)

noncomputable def liftJet (p j : ℕ) (x : F[X]) : F[X] :=
  X ^ j * expand F p x

abbrev numJetSlots (p m j : ℕ) : ℕ := numFrobSlots p (m - j)

private theorem coeff_iterate_divX (j n : ℕ) (x : F[X]) :
    ((Polynomial.divX^[j]) x).coeff n = x.coeff (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem coeff_jetCoeff {p : ℕ} (hp : 0 < p) (j n : ℕ) (x : F[X]) :
    (jetCoeff p j x).coeff n = x.coeff (n * p + j) := by
  rw [jetCoeff, coeff_contract hp.ne', coeff_iterate_divX]

theorem jetCoeff_sub {p : ℕ} (hp : 0 < p) (j : ℕ) (x y : F[X]) :
    jetCoeff p j (x - y) = jetCoeff p j x - jetCoeff p j y := by
  ext n
  simp only [coeff_jetCoeff hp, coeff_sub]

theorem jetCoeff_add {p : ℕ} (hp : 0 < p) (j : ℕ) (x y : F[X]) :
    jetCoeff p j (x + y) = jetCoeff p j x + jetCoeff p j y := by
  ext n
  simp only [coeff_jetCoeff hp, coeff_add]

theorem jetCoeff_liftJet {p : ℕ} (hp : 0 < p) (j : ℕ) (x : F[X]) :
    jetCoeff p j (liftJet p j x) = x := by
  ext n
  rw [coeff_jetCoeff hp, liftJet, coeff_X_pow_mul, coeff_expand_mul hp]

theorem contract_liftJet_eq_zero {p j : ℕ} (hj : 0 < j) (hj' : j < p) (x : F[X]) :
    contract p (liftJet p j x) = 0 := by
  have hp := hj.trans hj'
  ext n
  rw [coeff_contract hp.ne', liftJet, coeff_X_pow_mul', coeff_zero]
  by_cases hle : j ≤ n * p
  · rw [ite_eq_left hle, coeff_expand hp]
    refine ite_eq_right_iff.mpr fun hd => ?_
    have hs : p ∣ (n * p - j) + j := by rw [Nat.sub_add_cancel hle]; exact dvd_mul_left p n
    exact ((not_le_of_gt hj') (Nat.le_of_dvd hj ((Nat.dvd_add_iff_right hd).mpr hs))).elim
  · exact ite_eq_right hle

theorem jetCoeff_mem_box {p m j : ℕ} (hp : 0 < p) {x : F[X]} (hx : x ∈ V F m) :
    jetCoeff p j x ∈ V F (numJetSlots p m j) := by
  rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hx ⊢
  intro i hi
  rw [coeff_jetCoeff hp]
  apply hx
  have hd : m - j ≤ i * p := not_lt.mp (fun hz =>
    (not_lt_of_ge hi) ((lt_numFrobSlots_iff_mul_lt hp).mpr hz))
  omega

theorem liftJet_mem_box {p m j : ℕ} (hp : 0 < p) {x : F[X]}
    (hx : x ∈ V F (numJetSlots p m j)) : liftJet p j x ∈ V F m := by
  apply (mem_box_mul_expand_iff (D := (X : F[X]) ^ j) (pow_ne_zero _ X_ne_zero) hp).mpr
  simpa only [natDegree_X_pow, numJetSlots, numFrobSlots, kernelLength, Nat.sub_zero] using hx

theorem contract_sub_eq {p : ℕ} (hp : 0 < p) (x y : F[X]) :
    contract p (x - y) = contract p x - contract p y := by
  ext n
  simp only [coeff_sub, coeff_contract hp.ne']

abbrev JetComplement (F : Type*) [Field F] (p m j : ℕ) :=
  {u : FrobComplement F p m // jetCoeff p j u.1.1 = 0}

/-- Each complementary Frobenius coordinate belongs to a unique jet line. -/
noncomputable def complementJetSplit {p m j : ℕ} (hj : 0 < j) (hj' : j < p) :
    FrobComplement F p m ≃ JetComplement F p m j × V F (numJetSlots p m j) where
  toFun x := by
    let hp := hj.trans hj'
    let z : V F (numJetSlots p m j) := ⟨jetCoeff p j x.1.1, jetCoeff_mem_box hp x.1.2⟩
    let w : V F m := ⟨liftJet p j z.1, liftJet_mem_box hp z.2⟩
    refine ⟨⟨⟨x.1 - w, ?_⟩, ?_⟩, z⟩
    · change contract p (x.1.1 - liftJet p j z.1) = 0
      rw [contract_sub_eq hp, x.2, contract_liftJet_eq_zero hj hj', sub_zero]
    · change jetCoeff p j (x.1.1 - liftJet p j (jetCoeff p j x.1.1)) = 0
      rw [jetCoeff_sub hp, jetCoeff_liftJet hp, sub_self]
  invFun u := by
    let w : V F m := ⟨liftJet p j u.2.1, liftJet_mem_box (hj.trans hj') u.2.2⟩
    refine ⟨u.1.1.1 + w, ?_⟩
    change contract p (u.1.1.1.1 + liftJet p j u.2.1) = 0
    rw [contract_add (hj.trans hj').ne', u.1.1.2, contract_liftJet_eq_zero hj hj', zero_add]
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change x.1.1 - liftJet p j (jetCoeff p j x.1.1) +
      liftJet p j (jetCoeff p j x.1.1) = x.1.1
    exact sub_add_cancel ..
  right_inv u := by
    have hp := hj.trans hj'
    have h : jetCoeff p j (u.1.1.1.1 + liftJet p j u.2.1) = u.2.1 := by
      rw [jetCoeff_add hp, u.1.2, jetCoeff_liftJet hp, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      change u.1.1.1.1 + liftJet p j u.2.1 -
        liftJet p j (jetCoeff p j (u.1.1.1.1 + liftJet p j u.2.1)) = u.1.1.1.1
      rw [h, add_sub_cancel_right]
    · apply Subtype.ext
      exact h

private theorem card_V_nat (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Nat.card (V F m) = (Fintype.card F) ^ m := by
  rw [Nat.card_eq_fintype_card, card_V]

theorem numFrobSlots_monotone {p m m' : ℕ} (h : m ≤ m') :
    numFrobSlots p m ≤ numFrobSlots p m' := by
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le_sub_right h 0) _)

theorem card_jet_complement [Fintype F] {p m j : ℕ} (hj : 0 < j) (hj' : j < p) :
    Nat.card (JetComplement F p m j) =
      (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m j) := by
  have hp := hj.trans hj'
  have h := Nat.card_congr (complementJetSplit (F := F) (m := m) hj hj')
  rw [card_frob_complement hp, Nat.card_prod, card_V_nat] at h
  have hpos : 0 < (Fintype.card F) ^ numJetSlots p m j := pow_pos Fintype.card_pos _
  have ht := TwoCopyDerivativeExceptional.numFrobSlots_le (m := m) hp
  have htj : numJetSlots p m j ≤ m - numFrobSlots p m := by
    have hm : m - j ≤ m - 1 := by omega
    have hcomp : numJetSlots p m j ≤ numFrobSlots p (m - 1) := numFrobSlots_monotone hm
    have hp2 : 2 ≤ p := by omega
    have hhalf := kernelLength_le_half_rounded (m := m) (d := 0) hp2
    have hhalf' := kernelLength_le_half_rounded (m := m - 1) (d := 0) hp2
    change numFrobSlots p m ≤ (m + 1) / 2 at hhalf
    change numFrobSlots p (m - 1) ≤ (m - 1 + 1) / 2 at hhalf'
    omega
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← h, ← pow_add, Nat.sub_add_cancel htj]

/-- Lift a per-line bound to all complementary coordinates for this jet. -/
theorem card_complement_test_le [Fintype F] {p m j : ℕ} (hj : 0 < j) (hj' : j < p)
    (P : F[X] → Prop)
    (h : ∀ u : JetComplement F p m j,
      Nat.card {v : V F (numJetSlots p m j) // P (u.1.1.1 + liftJet p j v.1)} ≤ 1) :
    Nat.card {u : FrobComplement F p m // P u.1.1} ≤
      (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m j) := by
  classical
  let I := JetComplement F p m j
  let Q (u : I) (v : V F (numJetSlots p m j)) : Prop := P (u.1.1.1 + liftJet p j v.1)
  let e := (complementJetSplit (F := F) (m := m) hj hj').subtypeEquivOfSubtype'
    (p := fun u : FrobComplement F p m => P u.1.1)
  have he := e.trans (Equiv.subtypeProdEquivSigmaSubtype Q)
  let : Fintype I := Fintype.ofFinite _
  rw [Nat.card_congr he, Nat.card_sigma]
  calc
    _ ≤ ∑ _u : I, 1 := Finset.sum_le_sum fun u _ => h u
    _ = _ := by
      have hI : Fintype.card I =
          (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m j) :=
        Fintype.card_eq_nat_card.trans (card_jet_complement hj hj')
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hI, mul_one]

/-- Uniform bound outside a fraction one over the length-2 jet box. -/
theorem card_bad_selfCandidate_complement_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 3 ≤ p) {D G C : F[X]} (hD : D ≠ 0) (hG : G ≠ 0)
    (hD' : D.derivative ≠ 0) (hodd : (2 : F) ≠ 0) :
    Nat.card {u : FrobComplement F p m // selfCandidate D G C u.1.1 = 0} ≤
      (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m 2) := by
  have hp0 : 0 < p := by omega
  by_cases hD'' : D.derivative.derivative = 0
  · refine card_complement_test_le (j := 2) (p := p) (m := m)
      (by decide) (by omega) (fun u => selfCandidate D G C u = 0) ?_
    intro u
    exact card_selfCandidate_zero_jet_two_le (x := u.1.1.1) hp0 hD hG hD' hD'' hodd
  · have h1 : Nat.card {u : FrobComplement F p m // selfCandidate D G C u.1.1 = 0} ≤
          (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m 1) := by
      refine card_complement_test_le (j := 1) (p := p) (m := m)
        (by decide) (by omega) (fun u => selfCandidate D G C u = 0) ?_
      intro u
      simpa only [liftJet, pow_one] using
        (card_selfCandidate_zero_jet_one_le (x := u.1.1.1) hp0 hD hG hD'')
    refine h1.trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
    exact Nat.sub_le_sub_left (numFrobSlots_monotone (show m - 2 ≤ m - 1 by omega)) _


/-- Global finite aggregation of the square-ratio count. On the good
complementary coordinates, use the elementary support bound for each
line. The bad coordinates require no cancellation or sieve: they have
their own smaller cardinality, and we give them a full line each. -/
theorem card_square_ratio_row_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 3 ≤ p) {D G₁ G₂ C₁ C₂ : F[X]}
    (hD : D ≠ 0) (hG₁ : G₁ ≠ 0) (hD' : D.derivative ≠ 0) (hodd : (2 : F) ≠ 0)
    (B : ℕ)
    (hgood : ∀ u : FrobComplement F p m, selfCandidate D G₁ C₁ u.1.1 ≠ 0 →
      Nat.card {v : V F (numFrobSlots p m) //
        ratioIsPower 2 (movingWronskian D G₁ C₁ (u.1.1 + expand F p v.1))
          (movingWronskian D G₂ C₂ (u.1.1 + expand F p v.1))} ≤ B) :
    Nat.card {x : V F m // ratioIsPower 2 (movingWronskian D G₁ C₁ x.1)
      (movingWronskian D G₂ C₂ x.1)} ≤
      (Fintype.card F) ^ (m - numFrobSlots p m) * B +
        (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m 2) *
          (Fintype.card F) ^ (numFrobSlots p m) := by
  classical
  have hp0 : 0 < p := by omega
  let I := FrobComplement F p m
  let t := numFrobSlots p m
  let J := V F t
  let P (u : I) (v : J) : Prop :=
    ratioIsPower 2 (movingWronskian D G₁ C₁ (u.1.1 + expand F p v.1))
      (movingWronskian D G₂ C₂ (u.1.1 + expand F p v.1))
  let e := (frobSplit (F := F) (m := m) hp0).subtypeEquivOfSubtype'
    (p := fun x : V F m => ratioIsPower 2 (movingWronskian D G₁ C₁ x.1)
      (movingWronskian D G₂ C₂ x.1))
  have he := e.trans (Equiv.subtypeProdEquivSigmaSubtype P)
  let : Fintype I := Fintype.ofFinite _
  let bad (u : I) : Prop := selfCandidate D G₁ C₁ u.1.1 = 0
  have hI : Fintype.card I = (Fintype.card F) ^ (m - t) :=
    Fintype.card_eq_nat_card.trans (card_frob_complement hp0)
  have hbad : (univ.filter bad).card ≤ (Fintype.card F) ^ (m - t - numJetSlots p m 2) := by
    have h := card_bad_selfCandidate_complement_le (m := m) (p := p) (C := C₁)
      hp hD hG₁ hD' hodd
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  have hbound (u : I) :
      Nat.card {v : J // P u v} ≤ B + if bad u then (Fintype.card F) ^ t else 0 := by
    by_cases hu : bad u
    · rw [ite_eq_left hu]
      exact (Nat.card_le_card_of_injective
        (Subtype.val : {v : J // P u v} → J) Subtype.val_injective).trans
        ((card_V_nat F t).le.trans (Nat.le_add_left _ _))
    · simpa only [ite_eq_right hu, add_zero] using hgood u hu
  rw [Nat.card_congr he, Nat.card_sigma]
  calc
    _ ≤ ∑ u : I, (B + if bad u then (Fintype.card F) ^ t else 0) :=
      sum_le_sum fun u _ => hbound u
    _ = Fintype.card I * B + (univ.filter bad).card * (Fintype.card F) ^ t := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := add_le_add (Nat.mul_le_mul_right _ hI.le) (Nat.mul_le_mul_right _ hbad)


/-- Using either of the two complementary jets loses at most one
slot compared to the derivative-free residue class. -/
theorem numFrobSlots_le_numJetSlots_two_add_one {p m : ℕ} (hp : 3 ≤ p) :
    numFrobSlots p m ≤ numJetSlots p m 2 + 1 := by
  have hp0 : 0 < p := by omega
  by_contra h
  have h₁ := (lt_numFrobSlots_iff_mul_lt hp0).mp (not_le.mp h)
  have h₂ : m - 2 ≤ numJetSlots p m 2 * p := by
    apply not_lt.mp
    intro hh
    exact (Nat.lt_irrefl (numJetSlots p m 2)) ((lt_numFrobSlots_iff_mul_lt hp0).mpr hh)
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega


/-- The global finite bound on the actual doubled marked affine equations.
The good-line input is supplied by the fixed-support degree count. -/
theorem card_marked_square_ratio_le [Fintype F] {p N : ℕ} [CharP F p]
    (hp : 3 ≤ p) {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hD : D ≠ 0) (hG₁ : E₁ * J₂ ≠ 0) (hD' : D.derivative ≠ 0) (hodd : (2 : F) ≠ 0)
    (B : ℕ) (m : ℕ) (hm : m = N - (J₁ * J₂).natDegree)
    (hgood : ∀ u : FrobComplement F p m, selfCandidate D (E₁ * J₂) C₁₀ u.1.1 ≠ 0 →
      Nat.card {v : V F (numFrobSlots p m) //
        ratioIsPower 2 (movingWronskian D (E₁ * J₂) C₁₀ (u.1.1 + expand F p v.1))
          (movingWronskian D (E₂ * J₁) C₂₀ (u.1.1 + expand F p v.1))} ≤ B) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      ratioIsPower 2 (OddTwin.CartierWronskian.wronskian (D * (E₁ * J₂)) z.2.1)
        (OddTwin.CartierWronskian.wronskian (D * (E₂ * J₁)) z.2.2)} ≤
      (Fintype.card F) ^ (m - numFrobSlots p m) * B +
        (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m 2) *
          (Fintype.card F) ^ (numFrobSlots p m) := by
  classical
  subst m
  let X := {z : (M F N) × F[X] × F[X] //
    E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      ratioIsPower 2 (OddTwin.CartierWronskian.wronskian (D * (E₁ * J₂)) z.2.1)
        (OddTwin.CartierWronskian.wronskian (D * (E₂ * J₁)) z.2.2)}
  let Y := {x : V F (N - (J₁ * J₂).natDegree) //
    ratioIsPower 2 (movingWronskian D (E₁ * J₂) C₁₀ x.1)
      (movingWronskian D (E₂ * J₁) C₂₀ x.1)}
  let e (z : X) := TwoCopyCollisionCount.marked_copy_parameter A₀ z.1.1
    hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀ z.2.1 z.2.2.1
  let f (z : X) : Y := ⟨(e z).choose, by
    simp only [movingWronskian]
    rw [← (e z).choose_spec.2.1, ← (e z).choose_spec.2.2]
    exact z.2.2.2⟩
  have hf : Function.Injective f := by
    intro z w he
    have heq := congrArg (fun x : Y => x.1.1) he
    change (e z).choose.1 = (e w).choose.1 at heq
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [(e z).choose_spec.1, (e w).choose_spec.1, heq]
    · apply Prod.ext
      · rw [(e z).choose_spec.2.1, (e w).choose_spec.2.1, heq]
      · rw [(e z).choose_spec.2.2, (e w).choose_spec.2.2, heq]
  exact (Nat.card_le_card_of_injective f hf).trans
    (card_square_ratio_row_le hp hD hG₁ hD' hodd B hgood)

end
end OddTwin.FrobeniusJetExceptional
