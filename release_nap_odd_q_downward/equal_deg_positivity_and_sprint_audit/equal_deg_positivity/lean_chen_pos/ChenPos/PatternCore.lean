import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Chen §19.1 Pattern Basics & Complement Helpers (Author: nap)
Defines `muFin`, `halfWeight`, `mass`, `sPrime`, `pInd`, `Tval`, `Zval` and complement lemmas.
-/

open scoped BigOperators
open Finset

namespace ChenPos

variable {ι : Type*} [DecidableEq ι]

/-- Möbius sign `(-1)^|S|` on a finite set of prime parts. -/
def muFin (S : Finset ι) : ℚ := (-1 : ℚ) ^ S.card

/-- Half-weight indicator for `s ≤ 1/2` (`1` if `< 1/2`, `1/2` if `= 1/2`, `0` if `> 1/2`). -/
def halfWeight (s : ℚ) : ℚ :=
  if s < (1 / 2 : ℚ) then 1 else if s = (1 / 2 : ℚ) then 1 / 2 else 0

/-- Mass sum of a subset `S`. -/
def mass (w : ι → ℚ) (S : Finset ι) : ℚ := ∑ i ∈ S, w i

/-- Truncated signed sum `∑'_{s ≤ 1/2} μ(S) f(s)` with half-weight at `s = 1/2`. -/
def sPrime (X : Finset ι) (w : ι → ℚ) (f : ℚ → ℚ) : ℚ :=
  ∑ S ∈ X.powerset, halfWeight (mass w S) * muFin S * f (mass w S)

/-- One-part (prime) pattern indicator. -/
def pInd (X : Finset ι) : ℚ := if X.card = 1 then 1 else 0

/-- Boundary tail `T = ∑'_{s ≤ 1/2} μ(S)`. -/
def Tval (X : Finset ι) (w : ι → ℚ) : ℚ := sPrime X w (fun _ => 1)

/-- Truncated Möbius linear form `Z = -μ ∑'_{s ≤ 1/2} μ(S) (c - s)`. -/
def Zval (c : ℚ) (X : Finset ι) (w : ι → ℚ) : ℚ :=
  -muFin X * sPrime X w (fun s => c - s)

lemma muFin_sdiff {X S : Finset ι} (hS : S ⊆ X) :
    muFin (X \ S) = muFin X * muFin S := by
  unfold muFin; rw [card_sdiff_of_subset hS]
  have hsplit : X.card = X.card - S.card + S.card := (Nat.sub_add_cancel (card_le_card hS)).symm
  conv_rhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
  norm_num

omit [DecidableEq ι] in
lemma muFin_sq (S : Finset ι) : muFin S * muFin S = 1 := by
  unfold muFin; rw [← mul_pow]; norm_num

lemma mass_sdiff {X S : Finset ι} {w : ι → ℚ} (hS : S ⊆ X) (hsum : mass w X = 1) :
    mass w (X \ S) = 1 - mass w S := by
  unfold mass at hsum ⊢; linarith [sum_sdiff hS (f := w)]

lemma halfWeight_add_compl (s : ℚ) : halfWeight s + halfWeight (1 - s) = 1 := by
  unfold halfWeight
  by_cases h1 : s < (1 / 2 : ℚ)
  · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num
  · by_cases h2 : s = (1 / 2 : ℚ)
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by linarith), ite_eq_left (by linarith)]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_left (by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)])]; norm_num

lemma sum_powerset_sdiff (X : Finset ι) (g : Finset ι → ℚ) :
    ∑ S ∈ X.powerset, g (X \ S) = ∑ S ∈ X.powerset, g S := by
  refine sum_bij (fun S _ => X \ S) (fun _ _ => mem_powerset.mpr sdiff_subset) ?_ ?_ (fun _ _ => rfl)
  · intro S₁ h₁ S₂ h₂ heq
    have h1 := congrArg (fun T => X \ T) heq
    rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₁),
         Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₂)] at h1
  · intro T hT
    exact ⟨X \ T, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)⟩

lemma sum_powerset_muFin {X : Finset ι} (hX : X.Nonempty) :
    ∑ S ∈ X.powerset, muFin S = 0 := by
  obtain ⟨a, ha⟩ := hX
  have hpart : X.powerset = (X.erase a).powerset ∪ ((X.erase a).powerset.image (insert a)) := by
    ext S; simp only [mem_powerset, mem_union, mem_image]
    refine ⟨fun hS => ?_, fun h => h.elim (fun hS => hS.trans (erase_subset a X))
      (fun ⟨_, hT, heq⟩ => heq ▸ insert_subset ha (hT.trans (erase_subset a X)))⟩
    by_cases haS : a ∈ S
    · exact Or.inr ⟨S.erase a, erase_subset_erase a hS, insert_erase haS⟩
    · exact Or.inl (subset_erase.mpr ⟨hS, haS⟩)
  have hdisj : Disjoint (X.erase a).powerset ((X.erase a).powerset.image (insert a)) := by
    rw [disjoint_left]; intro S h1 h2
    obtain ⟨T, _, rfl⟩ := mem_image.mp h2
    exact notMem_erase a X (mem_powerset.mp h1 (mem_insert_self a T))
  rw [hpart, sum_union hdisj, sum_image]
  · rw [← sum_add_distrib]
    refine sum_eq_zero fun T hT => ?_
    unfold muFin
    rw [card_insert_of_notMem (fun h => notMem_erase a X (mem_powerset.mp hT h)), pow_succ]; ring
  · intro T₁ h₁ T₂ h₂ heq
    have h := congrArg (fun S => S.erase a) heq
    rwa [erase_insert (fun hm => notMem_erase a X (mem_powerset.mp h₁ hm)),
         erase_insert (fun hm => notMem_erase a X (mem_powerset.mp h₂ hm))] at h

lemma sum_powerset_muFin_mass {X : Finset ι} {w : ι → ℚ} (hsum : mass w X = 1) :
    ∑ S ∈ X.powerset, muFin S * mass w S = if X.card = 1 then -1 else 0 := by
  have hswap : ∑ S ∈ X.powerset, muFin S * mass w S =
      ∑ i ∈ X, w i * ∑ S ∈ X.powerset with i ∈ S, muFin S := by
    calc ∑ S ∈ X.powerset, muFin S * mass w S
        = ∑ S ∈ X.powerset, ∑ i ∈ X, (if i ∈ S then muFin S * w i else 0) := by
          refine sum_congr rfl fun S hS => ?_
          have hsub := mem_powerset.mp hS
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
          unfold mass; rw [mul_sum]
      _ = ∑ i ∈ X, ∑ S ∈ X.powerset, (if i ∈ S then muFin S * w i else 0) := Finset.sum_comm
      _ = ∑ i ∈ X, w i * ∑ S ∈ X.powerset with i ∈ S, muFin S := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun S _ => by
            split_ifs <;> ring
  rw [hswap]
  have hinner : ∀ i ∈ X, ∑ S ∈ X.powerset with i ∈ S, muFin S =
      if X.card = 1 then -1 else 0 := by
    intro i hi
    have hbij : ∑ S ∈ X.powerset with i ∈ S, muFin S =
        -∑ T ∈ (X.erase i).powerset, muFin T := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        exact mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp (mem_filter.mp hS).1))
      · intro S₁ h₁ S₂ h₂ heq
        have := congrArg (insert i) heq
        rwa [insert_erase (mem_filter.mp h₁).2, insert_erase (mem_filter.mp h₂).2] at this
      · intro T hT
        exact ⟨insert i T, mem_filter.mpr ⟨mem_powerset.mpr
          (insert_subset hi ((mem_powerset.mp hT).trans (erase_subset i X))), mem_insert_self i T⟩,
          erase_insert (fun h => notMem_erase i X (mem_powerset.mp hT h))⟩
      · intro S hS; unfold muFin
        rw [show S.card = (S.erase i).card + 1 from (card_erase_add_one (mem_filter.mp hS).2).symm,
          pow_succ]; ring
    rw [hbij]
    by_cases hc : X.card = 1
    · simp [hc, card_eq_zero.mp (by rw [card_erase_of_mem hi, hc] : (X.erase i).card = 0), muFin]
    · simp [hc, sum_powerset_muFin (card_pos.mp (by
        rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i, hi⟩; omega))]
  rw [sum_congr rfl fun i hi => by rw [hinner i hi], ← sum_mul]
  change mass w X * _ = _; rw [hsum, one_mul]

end ChenPos
