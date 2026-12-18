module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact mark identities on labelled degree partitions

A function `w : α → ℝ` assigns each labelled part its normalized degree. Distinct labels
may have the same degree. A subset of the labels is a sub-multiset in the paper's sense,
and the analytic statements use partitions of total mass one.
-/

open scoped BigOperators
open Finset

namespace OddTwin.Mark

@[expose] public section

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The mass of a sub-multiset of labelled degrees. -/
def mass (w : α → ℝ) (s : Finset α) : ℝ := ∑ i ∈ s, w i

/-- The Möbius sign of a subset of distinct factor labels. -/
def mobiusSign (s : Finset α) : ℝ := (-1 : ℝ) ^ s.card

/-- The Möbius sign of the full factorization. -/
def totalSign (α : Type*) [Fintype α] : ℝ := mobiusSign (univ : Finset α)

/-- The half-weight convention at the central degree. -/
def tieWeight (t : ℝ) : ℝ := if t = 1 / 2 then 1 / 2 else 1

/-- The central half-band, with half-weight on its boundary. -/
def lowerWeight (t : ℝ) : ℝ := if t ≤ 1 / 2 then tieWeight t else 0

/-- The unsigned interval mark of the paper. A weight on the interval can be extended
arbitrarily outside it. -/
def U (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : ℝ := by
  classical
  exact ∑ s : Finset α, if mass w s ∈ I then tieWeight (mass w s) * f (mass w s) else 0

/-- The signed interval mark, with the Möbius sign of the complementary subset. -/
def Z (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : ℝ := by
  classical
  exact ∑ s : Finset α,
    if mass w s ∈ I then tieWeight (mass w s) * f (mass w s) * mobiusSign sᶜ else 0

/-- The interval mark with its normalized degree as weight. -/
abbrev degreeMark (w : α → ℝ) (I : Set ℝ) : ℝ := Z w I id

/-- The signed mark of weight one on the central half-band. -/
def T (w : α → ℝ) : ℝ :=
  ∑ s : Finset α, lowerWeight (mass w s) * mobiusSign s

/-- The signed linear-weight mark on the central half-band. -/
def Uc (w : α → ℝ) (c : ℝ) : ℝ :=
  ∑ s : Finset α, lowerWeight (mass w s) * mobiusSign s * (c - mass w s)

/-- The complementary linear-weight mark. -/
def Zc (w : α → ℝ) (c : ℝ) : ℝ := -totalSign α * Uc w c

/-- Indicator of a factorization with one labelled part. -/
def p1 (α : Type*) [Fintype α] : ℝ := if Fintype.card α = 1 then 1 else 0

/-- The signed sum over positive subset masses at most the given endpoint. -/
def cutoffSigned (w : α → ℝ) (cutoff : ℝ) : ℝ :=
  ∑ s : Finset α, if 0 < mass w s ∧ mass w s ≤ cutoff then mobiusSign s else 0

/-- Weighted number of subsets of cardinality `j` in the central half-band. -/
def N (w : α → ℝ) (j : ℕ) : ℝ :=
  ∑ s : Finset α, if s.card = j then lowerWeight (mass w s) else 0

/-- The auxiliary function used for the small-mark deletion in §4.1. -/
def Q0 (w : α → ℝ) : ℝ := (2 - totalSign α - N w 1 - N w 2) / 3

/-- The four-part indicator with every degree at least `b`. -/
def D4 (w : α → ℝ) (b : ℝ) : ℝ := by
  classical
  exact if Fintype.card α = 4 ∧ (∀ i, b ≤ w i) then 1 else 0

private def comp : Finset α ≃ Finset α :=
  ⟨compl, compl, compl_compl, compl_compl⟩

private theorem mass_compl (w : α → ℝ) (hn : ∑ i, w i = 1) (s : Finset α) :
    mass w sᶜ = 1 - mass w s := by
  have h := Finset.sum_compl_add_sum s w
  rw [hn] at h
  unfold mass
  linarith

private theorem mobiusSign_compl (s : Finset α) :
    mobiusSign sᶜ = totalSign α * mobiusSign s := by
  have h : mobiusSign sᶜ * mobiusSign s = totalSign α := by
    simp only [mobiusSign, totalSign, ← pow_add, Finset.card_compl_add_card, card_univ]
  have hs : mobiusSign s * mobiusSign s = 1 := by
    rw [mobiusSign, ← mul_pow]
    norm_num
  calc
    mobiusSign sᶜ = mobiusSign sᶜ * (mobiusSign s * mobiusSign s) := by rw [hs, mul_one]
    _ = totalSign α * mobiusSign s := by rw [← mul_assoc, h]

/-- Equation (2.4) is the lower-half interval mark with the linear weight `t - c`. -/
theorem Zc_eq_Z_lower (w : α → ℝ) (c : ℝ) :
    Zc w c = Z w (Set.Iic (1 / 2)) (fun t => t - c) := by
  unfold Zc Uc Z
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Iic]
  by_cases h : mass w s ≤ 1 / 2
  · simp only [lowerWeight, ite_eq_left h, mobiusSign_compl]
    ring
  · simp only [lowerWeight, ite_eq_right h, zero_mul, mul_zero]

private theorem lowerWeight_reflect (t : ℝ) :
    lowerWeight t + lowerWeight (1 - t) = 1 := by
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · have hl : 1 / 2 < 1 - t := by linarith
    unfold lowerWeight tieWeight
    rw [ite_eq_left h.le, ite_eq_right h.ne, ite_eq_right (not_le_of_gt hl), add_zero]
  · rw [h]
    norm_num [lowerWeight, tieWeight]
  · have hl : 1 - t < 1 / 2 := by linarith
    unfold lowerWeight tieWeight
    rw [ite_eq_right (not_le_of_gt h), ite_eq_left hl.le, ite_eq_right hl.ne, zero_add]

private theorem lowerWeight_of_gt {t : ℝ} (h : 1 / 2 < t) : lowerWeight t = 0 := by
  exact ite_eq_right (not_le_of_gt h)

private theorem sumSplit (w : α → ℝ) (hn : ∑ i, w i = 1) (g : Finset α → ℝ) :
    (∑ s : Finset α, g s) =
      ∑ s : Finset α, lowerWeight (mass w s) * (g s + g sᶜ) := by
  symm
  simp only [mul_add, Finset.sum_add_distrib]
  have hc : (∑ s : Finset α, lowerWeight (mass w s) * g sᶜ) =
      ∑ s : Finset α, lowerWeight (mass w sᶜ) * g s := by
    simpa only [comp, Equiv.coe_fn_mk, compl_compl] using
      ((comp : Finset α ≃ Finset α).sum_comp
        (fun s => lowerWeight (mass w s) * g sᶜ)).symm
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← add_mul, mass_compl w hn s, lowerWeight_reflect, one_mul]

omit [Fintype α] in
private theorem signedPowersetSum (s : Finset α) :
    (∑ t ∈ s.powerset, mobiusSign t) = if s = ∅ then 1 else 0 := by
  by_cases h : s = ∅
  · simp [h, mobiusSign]
  · have hs := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr h)
    simp only [mobiusSign, ite_eq_right h]
    exact_mod_cast hs

private theorem signedSum [Nonempty α] : (∑ s : Finset α, mobiusSign s) = 0 := by
  simpa [Finset.univ_nonempty.ne_empty] using signedPowersetSum (univ : Finset α)

/-- The signed full-partition expansion of the prime indicator preceding (2.5). -/
theorem signedFullPrime (w : α → ℝ) (hn : ∑ i, w i = 1) :
    (∑ s : Finset α, mobiusSign s * (1 - mass w s)) = p1 α := by
  calc
    _ = ∑ s : Finset α, ∑ i : α, if i ∉ s then w i * mobiusSign s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mass_compl w hn, mass, Finset.mul_sum, ← Finset.sum_filter]
      have he : univ.filter (fun i : α => i ∉ s) = sᶜ := by ext i; simp
      rw [he]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ i : α, ∑ s : Finset α, if i ∉ s then w i * mobiusSign s else 0 :=
      Finset.sum_comm
    _ = ∑ i : α, w i * (if (univ.erase i : Finset α) = ∅ then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      have he : univ.filter (fun s : Finset α => i ∉ s) = (univ.erase i).powerset := by
        ext s
        simp [Finset.subset_erase]
      rw [he, ← Finset.mul_sum, signedPowersetSum]
    _ = p1 α := by
      have he (i : α) : (univ.erase i : Finset α) = ∅ ↔ Fintype.card α = 1 := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i), card_univ]
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      simp_rw [he]
      by_cases hc : Fintype.card α = 1 <;> simp [p1, hc, hn]

private theorem T_mul (w : α → ℝ) [Nonempty α] (hn : ∑ i, w i = 1) :
    (1 + totalSign α) * T w = 0 := by
  have e := sumSplit w hn (@mobiusSign α)
  rw [signedSum] at e
  calc
    _ = ∑ s : Finset α, lowerWeight (mass w s) * (mobiusSign s + mobiusSign sᶜ) := by
      rw [T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mobiusSign_compl]
      ring
    _ = 0 := e.symm

/-- The first complement identity of (2.5). -/
theorem totalSign_mul_T (w : α → ℝ) [Nonempty α] (hn : ∑ i, w i = 1) :
    totalSign α * T w = -T w := by
  have h := T_mul w hn
  rw [add_mul, one_mul] at h
  linarith

/-- The half-weight linear decomposition of the prime indicator in (2.5). -/
theorem prime_eq_U_half (w : α → ℝ) [Nonempty α] (hn : ∑ i, w i = 1) :
    p1 α = (1 - totalSign α) * Uc w (1 / 2) := by
  have h := sumSplit w hn (fun s => mobiusSign s * (1 - mass w s))
  rw [signedFullPrime w hn] at h
  calc
    p1 α = ∑ s : Finset α, lowerWeight (mass w s) *
      (mobiusSign s * (1 - mass w s) + mobiusSign sᶜ * (1 - mass w sᶜ)) := h
    _ = (1 - totalSign α) * Uc w (1 / 2) + (1 / 2) * ((1 + totalSign α) * T w) := by
      unfold Uc T
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mobiusSign_compl, mass_compl w hn s]
      ring
    _ = _ := by rw [T_mul w hn, mul_zero, add_zero]

omit [DecidableEq α] in
private theorem Uc_eq (w : α → ℝ) (c : ℝ) :
    Uc w c = Uc w (1 / 2) + (c - 1 / 2) * T w := by
  unfold Uc T
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The linear-weight complement identity of (2.5), for every real parameter. -/
theorem prime_sub_Zc (w : α → ℝ) [Nonempty α] (hn : ∑ i, w i = 1) (c : ℝ) :
    p1 α - Zc w c = Uc w c + (1 - 2 * c) * T w := by
  rw [prime_eq_U_half w hn, Zc, Uc_eq w c]
  have h := totalSign_mul_T w hn
  calc
    _ = Uc w (1 / 2) + (c - 1 / 2) * (totalSign α * T w) := by ring
    _ = _ := by rw [h]; ring

/-- The remainder in (2.5) uses only the marked subset, not its complementary Möbius
sign, and is supported on marked subsets of mass at most one half. Its value need not
be nonnegative or bounded by one half. -/
theorem prime_sub_Zc_marked_only (w : α → ℝ) [Nonempty α]
    (hn : ∑ i, w i = 1) (c : ℝ) :
    p1 α - Zc w c = ∑ s : Finset α,
      lowerWeight (mass w s) * mobiusSign s * (1 - c - mass w s) := by
  rw [prime_sub_Zc w hn c]
  unfold Uc T
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- For a one-part partition, the exact remainder is `1 - c`. This illustrates that
the half-mass condition on the marked subset is not a bound on the remainder's value. -/
theorem prime_sub_Zc_of_singleton (w : α → ℝ) (hn : ∑ i, w i = 1)
    (hc : Fintype.card α = 1) (c : ℝ) :
    p1 α - Zc w c = 1 - c := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by rw [hc]; decide)
  rw [prime_sub_Zc_marked_only w hn c, Finset.sum_eq_single (∅ : Finset α)]
  · norm_num [mass, lowerWeight, tieWeight, mobiusSign]
  · intro s _ hne
    have hle := Finset.card_le_univ s
    have h0 : s.card ≠ 0 := fun hh => hne (Finset.card_eq_zero.mp hh)
    have hs : s.card = Fintype.card α := by omega
    rw [s.eq_univ_of_card hs, mass, hn]
    norm_num [lowerWeight]
  · simp

private def twoPartWeights (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else 1 - x
private def threePartWeights (x y : ℝ) (i : Fin 3) : ℝ := if i = 0 then x else if i = 1 then y else 1 - x - y

private theorem allSubsets_fin_one : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
private theorem allSubsets_fin_two : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0,1}} := by decide
private theorem allSubsets_fin_three : (univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}} := by decide

private theorem twoPart_total (x : ℝ) : ∑ i, twoPartWeights x i = 1 := by
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide]
  norm_num (config := { decide := true }) [twoPartWeights, Finset.sum_insert]
private theorem threePart_total (x y : ℝ) : ∑ i, threePartWeights x y i = 1 := by
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  norm_num (config := { decide := true }) [threePartWeights, Finset.sum_insert]

/-- A mass-only weight in the literal interval operator `U` cannot represent the
remainder in (2.5). The one- and two-part partitions identify the weight at four
points; two three-part partitions then impose incompatible values of `c`.
This is compatible with the marked-subset-only formula, which uses the number
of selected parts as well as their combined mass. -/
theorem no_mass_only_remainder (c : ℝ) :
    ¬ ∃ f : ℝ → ℝ, ∀ (n : ℕ) (w : Fin n → ℝ),
      (∀ i, 0 < w i) → (∑ i, w i = 1) →
      p1 (Fin n) - Zc w c = U w (Set.Icc 0 (1 / 2)) f := by
  rintro ⟨f, h⟩
  have h1 : (∑ _i : Fin 1, (1 : ℝ)) = 1 := by simp
  have e1 := h 1 (fun _ => 1) (fun _ => by norm_num) h1
  rw [prime_sub_Zc_of_singleton _ h1 (by decide)] at e1
  unfold U at e1
  rw [allSubsets_fin_one] at e1
  norm_num (config := { decide := true }) [mass, tieWeight, Finset.sum_insert] at e1
  have e2a := h 2 (twoPartWeights (1/6)) (fun i => by unfold twoPartWeights; split <;> norm_num) (twoPart_total _)
  rw [prime_sub_Zc_marked_only _ (twoPart_total _)] at e2a
  unfold U at e2a
  rw [allSubsets_fin_two] at e2a
  norm_num (config := { decide := true })
    [mass, twoPartWeights, tieWeight, lowerWeight, mobiusSign, Finset.sum_insert] at e2a
  have e2b := h 2 (twoPartWeights (1/3)) (fun i => by unfold twoPartWeights; split <;> norm_num) (twoPart_total _)
  rw [prime_sub_Zc_marked_only _ (twoPart_total _)] at e2b
  unfold U at e2b
  rw [allSubsets_fin_two] at e2b
  norm_num (config := { decide := true })
    [mass, twoPartWeights, tieWeight, lowerWeight, mobiusSign, Finset.sum_insert] at e2b
  have e2c := h 2 (twoPartWeights (1/2)) (fun i => by unfold twoPartWeights; split <;> norm_num) (twoPart_total _)
  rw [prime_sub_Zc_marked_only _ (twoPart_total _)] at e2c
  unfold U at e2c
  rw [allSubsets_fin_two] at e2c
  norm_num (config := { decide := true })
    [mass, twoPartWeights, tieWeight, lowerWeight, mobiusSign, Finset.sum_insert] at e2c
  have e3a := h 3 (threePartWeights (1/6) (1/6))
    (fun i => by unfold threePartWeights; split <;> (try split) <;> norm_num) (threePart_total _ _)
  rw [prime_sub_Zc_marked_only _ (threePart_total _ _)] at e3a
  unfold U at e3a
  rw [allSubsets_fin_three] at e3a
  norm_num (config := { decide := true })
    [mass, threePartWeights, tieWeight, lowerWeight, mobiusSign, Finset.sum_insert] at e3a
  have e3b := h 3 (threePartWeights (1/6) (1/3))
    (fun i => by unfold threePartWeights; split <;> (try split) <;> norm_num) (threePart_total _ _)
  rw [prime_sub_Zc_marked_only _ (threePart_total _ _)] at e3b
  unfold U at e3b
  rw [allSubsets_fin_three] at e3b
  norm_num (config := { decide := true })
    [mass, threePartWeights, tieWeight, lowerWeight, mobiusSign, Finset.sum_insert] at e3b
  linarith


omit [Fintype α] [DecidableEq α] in
private theorem card_mul_le_mass (w : α → ℝ) {b : ℝ} (hw : ∀ i, b ≤ w i) (s : Finset α) :
    (s.card : ℝ) * b ≤ mass w s := by
  simpa [mass, nsmul_eq_mul] using
    (Finset.sum_le_sum fun (i : α) (_ : i ∈ s) => hw i :
      (∑ i ∈ s, b) ≤ ∑ i ∈ s, w i)

omit [DecidableEq α] in
private theorem card_lt_of_lower (w : α → ℝ) (hn : ∑ i, w i = 1)
    {b : ℝ} (hb : 0 ≤ b) (hw : ∀ i, b ≤ w i) {k : ℕ} (hk : 1 < (k : ℝ) * b) :
    Fintype.card α < k := by
  by_contra! h
  have hc : (k : ℝ) ≤ Fintype.card α := by exact_mod_cast h
  have hmass := card_mul_le_mass w hw univ
  rw [mass, hn, card_univ] at hmass
  linarith [mul_le_mul_of_nonneg_right hc hb]

omit [DecidableEq α] in
private theorem card_pos_of_mass (w : α → ℝ) (hn : ∑ i, w i = 1) :
    0 < Fintype.card α := by
  by_contra! h
  have he : (univ : Finset α) = ∅ := by
    rw [← card_eq_zero, card_univ]
    omega
  rw [he, sum_empty] at hn
  norm_num at hn

private theorem sum_singleton_sign (α : Type*) [Fintype α] :
    (∑ s : Finset α, if s.card = 1 then mobiusSign s else 0) = -(Fintype.card α : ℝ) := by
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq]
  calc
    _ = ∑ _s ∈ (univ : Finset α).powersetCard 1, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp [mobiusSign, (Finset.mem_powersetCard.1 hs).2]
    _ = _ := by simp [nsmul_eq_mul]

/-- The first exact small-factor identity of §3.3, at the cutoff `61/200`. -/
theorem char3_first_mark_identity (w : α → ℝ) (hn : ∑ i, w i = 1)
    (hw : ∀ i, (61 / 200 : ℝ) ≤ w i) :
    6 * p1 α = (1 - totalSign α) * (3 + cutoffSigned w (79 / 200)) := by
  have hpos := card_pos_of_mass w hn
  have hlt : Fintype.card α < 4 := card_lt_of_lower w hn (by norm_num) hw (by norm_num)
  rcases (show Fintype.card α = 1 ∨ Fintype.card α = 2 ∨ Fintype.card α = 3 by omega) with
    hc | hc | hc
  · have hs : cutoffSigned w (79 / 200) = 0 := by
      unfold cutoffSigned
      refine Finset.sum_eq_zero fun s _ => ?_
      have hle := Finset.card_le_univ s
      rcases (show s.card = 0 ∨ s.card = Fintype.card α by omega) with h | h
      · rw [Finset.card_eq_zero.mp h, mass, sum_empty]
        simp
      · rw [s.eq_univ_of_card h, mass, hn]
        norm_num
    norm_num [p1, totalSign, mobiusSign, hc, hs]
  · norm_num [p1, totalSign, mobiusSign, hc]
  · have hs : cutoffSigned w (79 / 200) = -(Fintype.card α : ℝ) := by
      unfold cutoffSigned
      rw [← sum_singleton_sign α]
      refine Finset.sum_congr rfl fun s _ => ?_
      have he : (0 < mass w s ∧ mass w s ≤ 79 / 200) ↔ s.card = 1 := by
        constructor
        · intro hh
          by_contra hbad
          rcases (show s.card = 0 ∨ 2 ≤ s.card by omega) with hz | hl
          · simp [card_eq_zero.mp hz, mass] at hh
          · have hcast : (2 : ℝ) ≤ s.card := by exact_mod_cast hl
            have hge := card_mul_le_mass w hw s
            linarith [mul_le_mul_of_nonneg_right hcast (show (0 : ℝ) ≤ 61 / 200 by norm_num)]
        · intro h
          have hge := card_mul_le_mass w hw s
          have hcomp := card_mul_le_mass w hw sᶜ
          have hcard : sᶜ.card = 2 := by rw [Finset.card_compl, hc, h]
          rw [h, Nat.cast_one, one_mul] at hge
          rw [hcard, mass_compl w hn s] at hcomp
          constructor <;> linarith
      simp only [he]
    norm_num [p1, totalSign, mobiusSign, hc, hs]

private def lowerCount (w : α → ℝ) : ℝ := ∑ s : Finset α, lowerWeight (mass w s)

private theorem lowerCount_double (w : α → ℝ) (hn : ∑ i, w i = 1) :
    2 * lowerCount w = (2 : ℝ) ^ Fintype.card α := by
  have h := sumSplit w hn (fun _ => (1 : ℝ))
  have h' : (∑ _s : Finset α, (1 : ℝ)) = 2 * lowerCount w := by
    unfold lowerCount
    rw [Finset.mul_sum]
    exact h.trans (Finset.sum_congr rfl fun _ _ => by ring)
  simpa [Finset.sum_const, nsmul_eq_mul] using h'.symm

omit [DecidableEq α] in
private theorem T_eq_two_sub_lowerCount (w : α → ℝ) (hw : ∀ s : Finset α,
    2 ≤ s.card → 1 / 2 < mass w s) : T w = 2 - lowerCount w := by
  have h : T w + lowerCount w = 2 := by
    unfold T lowerCount
    rw [← Finset.sum_add_distrib]
    calc
      _ = lowerWeight (mass w ∅) * mobiusSign (∅ : Finset α) + lowerWeight (mass w ∅) := by
        apply Finset.sum_eq_single (∅ : Finset α)
        · intro s _ hne
          have hz : s.card ≠ 0 := fun hz => hne (Finset.card_eq_zero.mp hz)
          rcases (show s.card = 1 ∨ 2 ≤ s.card by omega) with h | h
          · simp [mobiusSign, h]
          · simp [lowerWeight_of_gt (hw s h)]
        · simp
      _ = 2 := by norm_num [mass, lowerWeight, tieWeight, mobiusSign]
  linarith

/-- The second exact small-factor identity of §3.3, at the cutoff `41/162`. -/
theorem char3_second_mark_identity (w : α → ℝ) (hn : ∑ i, w i = 1)
    (hw : ∀ i, (41 / 162 : ℝ) ≤ w i) :
    3 * p1 α = T w + 1 - totalSign α := by
  have hpos := card_pos_of_mass w hn
  have : Nonempty α := Fintype.card_pos_iff.mp hpos
  have hlt : Fintype.card α < 4 := card_lt_of_lower w hn (by norm_num) hw (by norm_num)
  have hg (s : Finset α) (h : 2 ≤ s.card) : (1 / 2 : ℝ) < mass w s := by
    have hcast : (2 : ℝ) ≤ s.card := by exact_mod_cast h
    have hh := card_mul_le_mass w hw s
    linarith [mul_le_mul_of_nonneg_right hcast (show (0 : ℝ) ≤ 41 / 162 by norm_num)]
  have hcount := lowerCount_double w hn
  have hT := T_eq_two_sub_lowerCount w hg
  rcases (show Fintype.card α = 1 ∨ Fintype.card α = 2 ∨ Fintype.card α = 3 by omega) with
    hc | hc | hc
  · norm_num [p1, totalSign, mobiusSign, hc] at hcount ⊢
    linarith
  · have h := T_mul w hn
    norm_num [p1, totalSign, mobiusSign, hc] at h ⊢
    linarith
  · norm_num [p1, totalSign, mobiusSign, hc] at hcount ⊢
    linarith

omit [DecidableEq α] in
private theorem lowerCount_eq_N (w : α → ℝ) (hw : ∀ s : Finset α,
    3 ≤ s.card → 1 / 2 < mass w s) : lowerCount w = 1 + N w 1 + N w 2 := by
  have h : lowerCount w - N w 1 - N w 2 = 1 := by
    unfold lowerCount N
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc
      _ = lowerWeight (mass w ∅) - (if (∅ : Finset α).card = 1 then lowerWeight (mass w ∅) else 0) -
          (if (∅ : Finset α).card = 2 then lowerWeight (mass w ∅) else 0) := by
        apply Finset.sum_eq_single (∅ : Finset α)
        · intro s _ hne
          have hz : s.card ≠ 0 := fun hz => hne (Finset.card_eq_zero.mp hz)
          rcases (show s.card = 1 ∨ s.card = 2 ∨ 3 ≤ s.card by omega) with h | h | h
          · simp [h]
          · simp [h]
          · have h1 : s.card ≠ 1 := by omega
            have h2 : s.card ≠ 2 := by omega
            simp [h1, h2, lowerWeight_of_gt (hw s h)]
        · simp
      _ = 1 := by norm_num [mass, lowerWeight, tieWeight]
  linarith

/-- The exact four-part correction of §4.1. The upper endpoint condition is not needed for
this identity, so the theorem applies in particular throughout the paper's cutoff interval. -/
theorem prime_eq_Q0_add_two_D4 (w : α → ℝ) (hn : ∑ i, w i = 1)
    (b : ℝ) (hb : (119 / 500 : ℝ) ≤ b) (hw : ∀ i, b ≤ w i) :
    p1 α = Q0 w + 2 * D4 w b := by
  have hpos := card_pos_of_mass w hn
  have hp : (0 : ℝ) ≤ b := by linarith
  have ht : (1 : ℝ) < (5 : ℕ) * b := by norm_num; linarith
  have hlt : Fintype.card α < 5 := card_lt_of_lower w hn hp hw ht
  have hg (s : Finset α) (h : 3 ≤ s.card) : (1 / 2 : ℝ) < mass w s := by
    have hcast : (3 : ℝ) ≤ s.card := by exact_mod_cast h
    have hh := card_mul_le_mass w hw s
    linarith [mul_le_mul_of_nonneg_right hcast hp]
  have hn' := lowerCount_eq_N w hg
  have hcount := lowerCount_double w hn
  rcases (show Fintype.card α = 1 ∨ Fintype.card α = 2 ∨ Fintype.card α = 3 ∨
    Fintype.card α = 4 by omega) with hc | hc | hc | hc <;>
    norm_num [p1, Q0, D4, totalSign, mobiusSign, hc, hw] at hcount ⊢ <;> linarith

end

end

end OddTwin.Mark
