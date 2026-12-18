module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Finite even Bonferroni sieve and its positive error witnesses

The blockwise product error is bounded by a nonnegative selected-subset
witness. No estimates for primes, polynomial pairs, or asymptotic errors
occur in this module.
-/

open Finset
open scoped BigOperators
namespace OddTwin.Bonferroni

@[expose] public section

noncomputable def upper (b k : ℕ) : ℝ :=
  ∑ r ∈ range (2 * k + 1), (-1 : ℝ) ^ r * (b.choose r : ℝ)

def avoid (b : ℕ) : ℝ := if b = 0 then 1 else 0

theorem upper_zero (k : ℕ) : upper 0 k = 1 := by
  unfold upper
  rw [sum_range_succ']
  simp

theorem upper_succ (b k : ℕ) : upper (b + 1) k = (b.choose (2 * k) : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := b) (m := 2 * k)
  have hsign : (-1 : ℤ) ^ (2 * k) = 1 := by
    rw [pow_mul]; norm_num
  rw [hsign, one_mul] at h
  unfold upper
  exact_mod_cast h

theorem block_bounds (b k : ℕ) :
    0 ≤ avoid b ∧ avoid b ≤ upper b k ∧
      upper b k - avoid b ≤ (b.choose (2 * k + 1) : ℝ) := by
  cases b with
  | zero =>
    simp [avoid, upper_zero]
  | succ b =>
    rw [avoid, ite_eq_right (by omega), upper_succ, sub_zero]
    refine ⟨le_rfl, by positivity, ?_⟩
    rw [Nat.choose_succ_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)

/-- Positive local error bounds telescope without dividing by any upper factor. -/
theorem product_bounds {ι : Type*} [DecidableEq ι] (S : Finset ι) (I U E : ι → ℝ)
    (hI : ∀ i ∈ S, 0 ≤ I i) (hIU : ∀ i ∈ S, I i ≤ U i)
    (hE : ∀ i ∈ S, U i - I i ≤ E i) :
    0 ≤ (∏ i ∈ S, U i) - (∏ i ∈ S, I i) ∧
      (∏ i ∈ S, U i) - (∏ i ∈ S, I i) ≤
        ∑ i ∈ S, E i * ∏ j ∈ S.erase i, U j := by
  refine ⟨sub_nonneg.mpr (prod_le_prod₀ hI hIU), ?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hIa : 0 ≤ I a := hI _ (mem_insert_self ..)
    have hIUa : I a ≤ U a := hIU _ (mem_insert_self ..)
    have hEa : U a - I a ≤ E a := hE _ (mem_insert_self ..)
    have hUa : 0 ≤ U a := hIa.trans hIUa
    have hEa0 : 0 ≤ E a := (sub_nonneg.mpr hIUa).trans hEa
    have hIS : ∀ i ∈ S, 0 ≤ I i := fun i hi => hI i (mem_insert_of_mem hi)
    have hIUS : ∀ i ∈ S, I i ≤ U i := fun i hi => hIU i (mem_insert_of_mem hi)
    have hES : ∀ i ∈ S, U i - I i ≤ E i := fun i hi => hE i (mem_insert_of_mem hi)
    have hpI : 0 ≤ ∏ i ∈ S, I i := prod_nonneg hIS
    have hpIU : (∏ i ∈ S, I i) ≤ ∏ i ∈ S, U i := prod_le_prod₀ hIS hIUS
    have ih' := ih hIS hIUS hES
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hs : (∑ i ∈ S, E i * ∏ j ∈ (insert a S).erase i, U j) =
      U a * ∑ i ∈ S, E i * ∏ j ∈ S.erase i, U j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      have haw : a ∉ S.erase i := fun h => ha (erase_subset i S h)
      rw [erase_insert_of_ne hia, prod_insert haw]
      ring
    rw [hs]
    calc
      U a * (∏ x ∈ S, U x) - I a * ∏ x ∈ S, I x =
        U a * ((∏ x ∈ S, U x) - ∏ x ∈ S, I x) + (U a - I a) * ∏ x ∈ S, I x := by ring
      _ ≤ U a * (∑ i ∈ S, E i * ∏ j ∈ S.erase i, U j) + E a * ∏ j ∈ S, U j := by
        gcongr
      _ = _ := add_comm ..

theorem block_product_error {ι : Type*} [DecidableEq ι] (S : Finset ι) (b k : ι → ℕ) :
    0 ≤ (∏ i ∈ S, upper (b i) (k i)) - (∏ i ∈ S, avoid (b i)) ∧
      (∏ i ∈ S, upper (b i) (k i)) - (∏ i ∈ S, avoid (b i)) ≤
        ∑ i ∈ S, (b i).choose (2 * k i + 1) * ∏ j ∈ S.erase i, upper (b j) (k j) := by
  exact product_bounds S _ _ _ (fun i _ => (block_bounds (b i) (k i)).1)
    (fun i _ => (block_bounds (b i) (k i)).2.1) (fun i _ => (block_bounds (b i) (k i)).2.2)

/-- The factorial moment is the unsigned selected-subset witness. -/
theorem choose_eq_subset_witness {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (r : ℕ) :
    ((S.filter P).card.choose r : ℝ) =
      ∑ L ∈ S.powersetCard r, if ∀ p ∈ L, P p then 1 else 0 := by
  have hS : (S.filter P).powersetCard r =
      (S.powersetCard r).filter (fun L => ∀ p ∈ L, P p) := by
    ext L
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h, hr⟩
      exact ⟨⟨fun p hp => (mem_filter.mp (h hp)).1, hr⟩, fun p hp => (mem_filter.mp (h hp)).2⟩
    · rintro ⟨⟨h, hr⟩, hP⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨h hp, hP p hp⟩, hr⟩
  rw [← card_powersetCard r, hS, ← sum_filter]
  simp

/-- Truncated block coefficients expanded over actual subsets rather than counts. -/
theorem upper_eq_subset_sum {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (k : ℕ) :
    upper (S.filter P).card k =
      ∑ r ∈ range (2 * k + 1), ∑ L ∈ S.powersetCard r,
        if ∀ p ∈ L, P p then (-1 : ℝ) ^ r else 0 := by
  unfold upper
  refine sum_congr rfl fun r _ => ?_
  rw [choose_eq_subset_witness, mul_sum]
  refine sum_congr rfl fun L _ => ?_
  split <;> simp_all

/-- Same error bound parameterized by the actual finite sieve blocks and event. -/
theorem event_block_error {ι α : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → Finset α) (P : α → Prop) [DecidablePred P] (k : ι → ℕ) :
    0 ≤ (∏ i ∈ S, upper ((B i).filter P).card (k i)) -
          (∏ i ∈ S, avoid ((B i).filter P).card) ∧
      (∏ i ∈ S, upper ((B i).filter P).card (k i)) -
        (∏ i ∈ S, avoid ((B i).filter P).card) ≤
        ∑ i ∈ S, (∑ L ∈ (B i).powersetCard (2 * k i + 1),
          if ∀ p ∈ L, P p then (1 : ℝ) else 0) *
          ∏ j ∈ S.erase i, upper ((B j).filter P).card (k j) := by
  simpa only [choose_eq_subset_witness] using block_product_error S (fun i => ((B i).filter P).card) k

/-- A tail witness cannot be rooted at two different blocks. -/
theorem tail_block_unique {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (r b : ι → ℕ) {i j : ι}
    (hi : i ∈ T ∧ b i = r i + 1 ∧ ∀ l ∈ T.erase i, b l ≤ r l)
    (hj : j ∈ T ∧ b j = r j + 1 ∧ ∀ l ∈ T.erase j, b l ≤ r l) : i = j := by
  by_contra hn
  have h := hi.2.2 j (mem_erase.mpr ⟨Ne.symm hn, hj.1⟩)
  have heq := hj.2.1
  omega

/-- After a right-rough selected subset is merged with a lower band, its
high primes and its sieve primes are separately recoverable from the merged subset. -/
theorem recover_selected_and_band {α : Type*} [DecidableEq α] (J L : Finset α)
    (P : α → Prop) [DecidablePred P]
    (hJ : ∀ x ∈ J, P x) (hL : ∀ x ∈ L, ¬P x) :
    (J ∪ L).filter P = J ∧ (J ∪ L).filter (fun x => ¬P x) = L := by
  constructor
  · ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hp⟩
      · exact hx
      · exact (hL x hx hp).elim
    · exact fun hx => ⟨Or.inl hx, hJ x hx⟩
  · ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hp⟩
      · exact (hp (hJ x hx)).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hL x hx⟩

/-- Selecting at most the ordinary truncation ranks, except for one extra
prime in the distinguished block, adds at most that block's maximum degree. -/
theorem tail_degree_allowance {ι α : Type*} [DecidableEq ι] (S : Finset ι)
    (L : ι → Finset α) (d : α → ℕ) (D r : ι → ℕ) (a : ι)
    (hdeg : ∀ i ∈ S, ∀ x ∈ L i, d x ≤ D i)
    (hcard : ∀ i ∈ S, (L i).card ≤ r i + if i = a then 1 else 0) :
    (∑ i ∈ S, ∑ x ∈ L i, d x) ≤ (∑ i ∈ S, r i * D i) + D a := by
  calc
    _ ≤ ∑ i ∈ S, (r i + if i = a then 1 else 0) * D i := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ _x ∈ L i, D i := sum_le_sum (hdeg i hi)
        _ = (L i).card * D i := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hcard i hi)
    _ = (∑ i ∈ S, r i * D i) + if a ∈ S then D a else 0 := by
      simp [add_mul, sum_add_distrib, ite_mul]
    _ ≤ _ := Nat.add_le_add_left (by split <;> simp) _

theorem dyadic_sum_identity (r : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (r + 2 * (i : ℝ) + 1) * (1 / 2 : ℝ) ^ i) =
      2 * r + 6 - (2 * r + 4 * (m : ℝ) + 6) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- With block cap `y/2^i` and ranks `r+2i`, the total selected degree,
even allowing one additional prime in every block, is at most `(2r+6)y`. -/
theorem dyadic_degree_allowance (r y : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y) (m : ℕ)
    (D : ℕ → ℝ) (hD : ∀ i < m, D i ≤ y * (1 / 2 : ℝ) ^ i) :
    (∑ i ∈ range m, (r + 2 * (i : ℝ) + 1) * D i) ≤ (2 * r + 6) * y := by
  calc
    _ ≤ ∑ i ∈ range m, (r + 2 * (i : ℝ) + 1) * (y * (1 / 2 : ℝ) ^ i) := by
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hD i (mem_range.mp hi)) (by positivity)
    _ = (∑ i ∈ range m, (r + 2 * (i : ℝ) + 1) * (1 / 2 : ℝ) ^ i) * y := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hy
      rw [dyadic_sum_identity]
      exact sub_le_self _ (by positivity)

end
end OddTwin.Bonferroni
