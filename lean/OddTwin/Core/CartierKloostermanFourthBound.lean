module

public import OddTwin.Core.CartierKloostermanFourthReduction

import Mathlib.Tactic

/-!
# Pairing count and elementary pointwise fourth-power bound

When a normalized tuple sums to zero both before and after inversion,
one pair must consist of negatives. Bounding the union of the three
possible pairings and retaining the exact fourth-moment reduction
gives a uniform bound of order q^(3/4) for an individual Kloosterman
trace, over any finite field. No character-sum estimate is assumed.
-/

@[expose] public section

open Finset
open scoped Polynomial BigOperators Classical
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients
open OddTwin.CartierTwoPoleRadius OddTwin.CartierKloostermanFourthReduction

namespace OddTwin.CartierKloostermanFourthBound

noncomputable section

variable {F : Type*} [Field F]

/-- With first point normalized to 1, some point is -1 if both
the ordinary and reciprocal four-point sums vanish. -/
theorem normalized_negative_pair {a b c : F} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hS : 1+(a+b+c)=0) (hR : 1+(a⁻¹+b⁻¹+c⁻¹)=0) :
    a=-1 ∨ b=-1 ∨ c=-1 := by
  have ht := congrArg (fun z : F => z*(a*b*c)) hR
  have hA : a⁻¹*(a*b*c)=b*c := by field_simp [ha]
  have hB : b⁻¹*(a*b*c)=a*c := by field_simp [hb]
  have hC : c⁻¹*(a*b*c)=a*b := by field_simp [hc]
  simp only [add_mul,one_mul,zero_mul,hA,hB,hC] at ht
  have hC' : c=-(1+a+b) := by linear_combination hS
  rw [hC'] at ht
  have hT : (1+a)*(1+b)*(a+b)=0 := by linear_combination -ht
  rcases mul_eq_zero.mp hT with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination h))
  · exact Or.inr (Or.inr (by linear_combination hS-h))

def minusOneNZ : Nonzero F := ⟨-1,neg_ne_zero.mpr one_ne_zero⟩

def pairingA (a : Nonzero F) : Triple F :=
  (minusOneNZ,a,nonzeroNegEquiv a)

def pairingB (a : Nonzero F) : Triple F :=
  (a,minusOneNZ,nonzeroNegEquiv a)

def pairingC (a : Nonzero F) : Triple F :=
  (a,nonzeroNegEquiv a,minusOneNZ)

def nzScaleEquiv (a : Nonzero F) : Equiv.Perm (Nonzero F) where
  toFun b := nzMul a b
  invFun b := nzDiv b a
  left_inv := nzDiv_nzMul a
  right_inv := nzMul_nzDiv a

variable [Fintype F]

def fourthGoodTriples (F : Type*) [Field F] [Fintype F] : Finset (Triple F) :=
  Finset.univ.filter fun u => 1+tripleRecipSum u=0 ∧ 1+tripleSum u=0

theorem fourthGoodTriples_subset_pairings :
    fourthGoodTriples F ⊆
      ((Finset.univ : Finset (Nonzero F)).image pairingA ∪ Finset.univ.image pairingB) ∪
        Finset.univ.image pairingC := by
  intro u hu
  have h := (Finset.mem_filter.mp hu).2
  have hR := h.1
  have hS := h.2
  change (1:F)+(u.1.1⁻¹+u.2.1.1⁻¹+u.2.2.1⁻¹)=0 at hR
  change (1:F)+(u.1.1+u.2.1.1+u.2.2.1)=0 at hS
  rcases normalized_negative_pair u.1.2 u.2.1.2 u.2.2.2 hS hR with ha|hb|hc
  · have h' : u.2.2.1 = -u.2.1.1 := by linear_combination hS-ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨u.2.1,Finset.mem_univ _,
        Prod.ext (Subtype.ext ha.symm) (Prod.ext rfl (Subtype.ext h'.symm))⟩))
  · have h' : u.2.2.1 = -u.1.1 := by linear_combination hS-hb
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u.1,Finset.mem_univ _,
        Prod.ext rfl (Prod.ext (Subtype.ext hb.symm) (Subtype.ext h'.symm))⟩))
  · have h' : u.2.1.1 = -u.1.1 := by linear_combination hS-hc
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u.1,Finset.mem_univ _,
      Prod.ext rfl (Prod.ext (Subtype.ext h'.symm) (Subtype.ext hc.symm))⟩)

theorem card_fourthGoodTriples_le :
    (fourthGoodTriples F).card≤3*(Fintype.card F-1) := by
  let A := (Finset.univ : Finset (Nonzero F)).image pairingA
  let B := (Finset.univ : Finset (Nonzero F)).image pairingB
  let C := (Finset.univ : Finset (Nonzero F)).image pairingC
  have hA : A.card≤Fintype.card F-1 := by
    simpa only [A,Finset.card_univ,card_nonzero] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Nonzero F))) (f := pairingA))
  have hB : B.card≤Fintype.card F-1 := by
    simpa only [B,Finset.card_univ,card_nonzero] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Nonzero F))) (f := pairingB))
  have hC : C.card≤Fintype.card F-1 := by
    simpa only [C,Finset.card_univ,card_nonzero] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Nonzero F))) (f := pairingC))
  calc
    _ ≤ ((A∪B)∪C).card := Finset.card_le_card fourthGoodTriples_subset_pairings
    _ ≤ (A∪B).card+C.card := Finset.card_union_le _ _
    _ ≤ A.card+B.card+C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := by omega

theorem fourthContribution_le_positive_term (u : Triple F) :
    fourthContribution u ≤ (if u∈fourthGoodTriples F then (Fintype.card F:ℝ)-1 else 0) := by
  by_cases hR : 1+tripleRecipSum u=0 <;> by_cases hS : 1+tripleSum u=0 <;>
    simp [fourthContribution,fourthGoodTriples,hR,hS]

theorem fourthMoment_le_pairing_bound (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ s : F, ‖normalizedKloosterman φ s‖^4)≤
      3*(Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1)^2 := by
  let q : ℝ := Fintype.card F
  have hqN : 1≤Fintype.card F := Nat.succ_le_of_lt (Fintype.card_pos (α := F))
  have hq : 1≤q := by
    change (1:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast hqN
  have hq₀ : 0≤q := zero_le_one.trans hq
  have hsize : ((fourthGoodTriples F).card:ℝ)≤3*(q-1) := by
    have hc : ((fourthGoodTriples F).card:ℝ)≤3*((Fintype.card F-1:ℕ):ℝ) := by
      exact_mod_cast (card_fourthGoodTriples_le (F := F))
    simpa only [Nat.cast_sub hqN,Nat.cast_one] using hc
  rw [fourthMoment_eq_normalized φ hφ]
  change q*(∑ u : Triple F, fourthContribution u)≤3*q*(q-1)^2
  calc
    _ ≤ q*(∑ u : Triple F, if u∈fourthGoodTriples F then q-1 else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => fourthContribution_le_positive_term u) hq₀
    _ = q*((fourthGoodTriples F).card*(q-1)) := by
      have hA : (Finset.univ : Finset (Triple F)).filter (fun u => u∈fourthGoodTriples F) =
          fourthGoodTriples F := by ext u; simp
      rw [← Finset.sum_filter,hA,Finset.sum_const,nsmul_eq_mul]
    _ ≤ q*((3*(q-1))*(q-1)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsize (sub_nonneg.mpr hq)) hq₀
    _ = _ := by ring

theorem kloostermanSum_eq_normalized (φ : AddChar F ℂ) {α : F} (hα : α≠0) (β : F) :
    kloostermanSum φ α β = normalizedKloosterman φ (α*β) := by
  let e := nzScaleEquiv (⟨α,hα⟩ : Nonzero F)
  rw [kloostermanSum,normalizedKloosterman,kloostermanSum,
    ← Equiv.sum_comp e (fun x : Nonzero F => φ (kloostermanArgument 1 (α*β) x.1))]
  refine Finset.sum_congr rfl fun x _ => congrArg φ ?_
  change α*x.1-β/x.1=1*(α*x.1)-(α*β)/(α*x.1)
  field_simp [hα,x.2]

theorem norm_kloostermanSum_pow_four_le_pairing_bound (φ : AddChar F ℂ) (hφ : φ≠1)
    {α : F} (hα : α≠0) (β : F) :
    ‖kloostermanSum φ α β‖^4≤3*(Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1)^2 := by
  rw [kloostermanSum_eq_normalized φ hα β]
  exact (Finset.single_le_sum
    (s := Finset.univ) (f := fun s : F => ‖normalizedKloosterman φ s‖^4)
    (fun _ _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ (α*β))).trans
    (fourthMoment_le_pairing_bound φ hφ)

end

end OddTwin.CartierKloostermanFourthBound
