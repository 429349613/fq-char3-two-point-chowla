module

public import OddTwin.Core.MarkAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Localized transport for the corrected mark remainder

The marked Möbius sign in the prime remainder depends on the selected
subset. Complementation sends that sign to the *unselected* subset,
returning exactly to the paper's mass-weighted signed test.
-/

open scoped BigOperators
open Finset

namespace OddTwin.Mark
@[expose] public section
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A lower-half selected-subset test, not necessarily a function of mass alone. -/
def selected (w : α → ℝ) (I : Set ℝ) (a : Finset α → ℝ) : ℝ := by
  classical
  exact
  ∑ s : Finset α, if mass w s ∈ I then tieWeight (mass w s) * a s else 0

/-- Localization of the exact prime remainder from equation (2.5). -/
def remainderOn (w : α → ℝ) (I : Set ℝ) (c : ℝ) : ℝ :=
  selected w I (fun s => mobiusSign s * (1 - c - mass w s))

theorem remainderOn_lower (w : α → ℝ) [Nonempty α]
    (hn : ∑ i, w i = 1) (c : ℝ) :
    p1 α - Zc w c = remainderOn w (Set.Iic (1 / 2)) c := by
  rw [prime_sub_Zc_marked_only w hn]
  unfold remainderOn selected lowerWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Iic]
  split <;> simp_all [mul_assoc]

private theorem mass_compl_scope (w : α → ℝ) (hn : ∑ i, w i = 1) (s : Finset α) :
    mass w sᶜ = 1 - mass w s := by
  have h := Finset.sum_compl_add_sum s w
  rw [hn] at h
  unfold mass
  linarith

private theorem tieWeight_reflect_scope (x : ℝ) : tieWeight (1 - x) = tieWeight x := by
  unfold tieWeight
  have hx : 1 - x = 1 / 2 ↔ x = 1 / 2 := by constructor <;> intro h <;> linarith
  simp only [hx]

/-- The transported test uses precisely the existing definition of a signed mark.
The proof holds on arbitrary localized intervals and preserves the half tie. -/
theorem remainderOn_reflect (w : α → ℝ) (hn : ∑ i, w i = 1)
    (I : Set ℝ) (c : ℝ) :
    remainderOn w I c =
      Z w {u | 1 - u ∈ I} (fun u => u - c) := by
  classical
  let e : Finset α ≃ Finset α := ⟨compl, compl, compl_compl, compl_compl⟩
  unfold remainderOn selected Z
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (if mass w sᶜ ∈ I then
      tieWeight (mass w sᶜ) * (mobiusSign sᶜ * (1 - c - mass w sᶜ)) else 0) = _
  rw [mass_compl_scope w hn, tieWeight_reflect_scope]
  simp only [Set.mem_ofPred_eq]
  split <;> ring

theorem remainderOn_high_reflect (w : α → ℝ) (hn : ∑ i, w i = 1) (c : ℝ) :
    remainderOn w (Set.Ioc (9/20) (1/2)) c =
      Z w (Set.Ico (1/2) (11/20)) (fun u => u-c) := by
  rw [remainderOn_reflect w hn]
  have h : {u : ℝ | 1-u ∈ Set.Ioc (9/20 : ℝ) (1/2)} = Set.Ico (1/2) (11/20) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [h]

omit [DecidableEq α] in
/-- Exact split used when applying strict-margin unsigned comparison on
the lower part and reflection on the upper part. -/
theorem remainderOn_split (w : α → ℝ) (c b : ℝ) (hb : b ≤ 1/2) :
    remainderOn w (Set.Iic (1/2)) c =
      remainderOn w (Set.Iic b) c + remainderOn w (Set.Ioc b (1/2)) c := by
  classical
  unfold remainderOn selected
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Iic, Set.mem_Ioc]
  by_cases hs : mass w s ≤ b
  · have ht : mass w s ≤ (1/2 : ℝ) := hs.trans hb
    rw [ite_eq_left ht, ite_eq_left hs, ite_eq_right (show ¬ (b < mass w s ∧ mass w s ≤ 1 / 2) from fun h => (not_lt.mpr hs) h.1), add_zero]
  · have hs' : b < mass w s := lt_of_not_ge hs
    simp only [hs, hs', true_and, ite_false, zero_add]

omit [Fintype α] [DecidableEq α] in
/-- The selected coefficient is bounded independently of the total factorization size. -/
theorem abs_selected_coefficient (w : α → ℝ) (c : ℝ) (s : Finset α)
    (hw : 0 ≤ mass w s) (hs : mass w s ≤ 1/2) :
    |mobiusSign s * (1 - c - mass w s)| ≤ max |1-c| |1/2-c| := by
  rw [abs_mul]
  have hsign : |mobiusSign s| = 1 := by simp [mobiusSign, abs_pow]
  rw [hsign, one_mul]
  apply abs_le.2
  constructor
  · have h' : c - (1/2 : ℝ) ≤ |1/2-c| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h := h'.trans (le_max_right |1-c| |1/2-c|)
    linarith
  · have h := (le_abs_self (1-c)).trans (le_max_left |1-c| |1/2-c|)
    linarith

omit [DecidableEq α] in
/-- Positive unweighted support dominates any selected-subset test. The test
is not required to be nonnegative, a function of mass, or a function of the
number of parts alone. -/
theorem abs_selected_le_unsigned (w : α → ℝ) (I : Set ℝ) (a : Finset α → ℝ)
    (B : ℝ) (hB : ∀ s, mass w s ∈ I → |a s| ≤ B) :
    |selected w I a| ≤ B * U w I (fun _ => 1) := by
  classical
  unfold selected U
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  by_cases hs : mass w s ∈ I
  · simp only [ite_eq_left hs, mul_one, abs_mul]
    have ht : 0 ≤ tieWeight (mass w s) := by unfold tieWeight; split <;> norm_num
    rw [abs_of_nonneg ht, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB s hs) ht
  · simp [hs]


/-- A signed selected test multiplied by a square on its complement. -/
def squareMark (w : α → ℝ) (a : Finset α → ℝ) (F : ℝ → ℝ) : ℝ :=
  ∑ u : Finset α, a u * mobiusSign uᶜ *
    (∑ v ∈ (uᶜ : Finset α).powerset, mobiusSign v * F (mass w v)) ^ 2

/-- The coefficient associated with the union of the old mark and the two
new parts of the square. All three summation subsets live inside the union. -/
def unionCoefficient (w : α → ℝ) (a : Finset α → ℝ) (F : ℝ → ℝ)
    (s : Finset α) : ℝ :=
  ∑ u ∈ s.powerset, ∑ v ∈ (s \ u).powerset, ∑ z ∈ (s \ u).powerset,
    if u ∪ v ∪ z = s then
      a u * mobiusSign (s \ u) *
        (mobiusSign v * F (mass w v)) * (mobiusSign z * F (mass w z))
    else 0

private theorem mobiusSign_sdiff_mul_compl {u s : Finset α} (h : u ⊆ s) :
    mobiusSign (s \ u) * mobiusSign sᶜ = mobiusSign uᶜ := by
  have hcard : (s \ u).card + sᶜ.card = uᶜ.card := by
    rw [card_sdiff_of_subset h, card_compl, card_compl]
    have h1 := Finset.card_le_card h
    have h2 := Finset.card_le_univ s
    omega
  simp only [mobiusSign, ← pow_add, hcard]

private theorem unionRestriction {s u v z : Finset α} :
    (u ⊆ s ∧ v ⊆ s \ u ∧ z ⊆ s \ u ∧ u ∪ v ∪ z = s) ↔
      (v ⊆ uᶜ ∧ z ⊆ uᶜ ∧ u ∪ v ∪ z = s) := by
  constructor
  · rintro ⟨hu,hv,hz,he⟩
    exact ⟨by intro i hi; simpa using (mem_sdiff.mp (hv hi)).2,
      by intro i hi; simpa using (mem_sdiff.mp (hz hi)).2, he⟩
  · rintro ⟨hv,hz,rfl⟩
    refine ⟨by intro i hi; simp [hi], ?_, ?_, rfl⟩
    · intro i hi
      have hh := hv hi
      simp only [mem_compl] at hh
      simp [hi, hh]
    · intro i hi
      have hh := hz hi
      simp only [mem_compl] at hh
      simp [hi, hh]

/-- The square insertion keeps exactly the same residual Möbius sign on the
merged selected set. No residual-cofactor weight is introduced. -/
theorem squareMark_eq_union (w : α → ℝ) (a : Finset α → ℝ) (F : ℝ → ℝ) :
    squareMark w a F = ∑ s : Finset α, unionCoefficient w a F s * mobiusSign sᶜ := by
  classical
  let f := fun v : Finset α => mobiusSign v * F (mass w v)
  have pf (s : Finset α) : s.powerset = univ.filter (fun u : Finset α => u ⊆ s) := by
    ext u
    simp
  have hreindex (u v z : Finset α) :
      (∑ s : Finset α, if v ⊆ uᶜ ∧ z ⊆ uᶜ ∧ u ∪ v ∪ z = s then
           a u * mobiusSign uᶜ * f v * f z else 0) =
        if v ⊆ uᶜ ∧ z ⊆ uᶜ then a u * mobiusSign uᶜ * f v * f z else 0 := by
    by_cases h : v ⊆ uᶜ ∧ z ⊆ uᶜ
    · rw [ite_eq_left h, Finset.sum_eq_single (u ∪ v ∪ z)]
      · simp [h.1, h.2]
      · intro s _ hs
        simp only [Ne.symm hs, and_false, ite_false]
      · simp
    · simp only [← and_assoc, h, false_and, ite_false, Finset.sum_const_zero]
  calc
    squareMark w a F =
        ∑ u : Finset α, ∑ v : Finset α, ∑ z : Finset α, if v ⊆ uᶜ ∧ z ⊆ uᶜ then
            a u * mobiusSign uᶜ * f v * f z else 0 := by
      unfold squareMark
      refine Finset.sum_congr rfl (fun u _ => ?_)
      change a u * mobiusSign uᶜ * (∑ v ∈ (uᶜ : Finset α).powerset, f v)^2 = _
      rw [pow_two]
      simp_rw [Finset.mul_sum, Finset.sum_mul, pf, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : v ⊆ uᶜ
      · simp only [hv, ite_true, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases hz : z ⊆ uᶜ
        · simp only [hz, ite_true]
          ring_nf
        · simp only [hz, ite_false, mul_zero]
      · simp only [hv, false_and, ite_false, Finset.sum_const_zero]
    _ = ∑ u : Finset α, ∑ v : Finset α, ∑ z : Finset α, ∑ s : Finset α, if v ⊆ uᶜ ∧ z ⊆ uᶜ ∧ u ∪ v ∪ z = s then
            a u * mobiusSign uᶜ * f v * f z else 0 := by simp_rw [hreindex]
    _ = ∑ s : Finset α, ∑ u : Finset α, ∑ v : Finset α, ∑ z : Finset α, if v ⊆ uᶜ ∧ z ⊆ uᶜ ∧ u ∪ v ∪ z = s then
            a u * mobiusSign uᶜ * f v * f z else 0 := by
      conv_lhs =>
        enter [2, u, 2, v]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, u]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold unionCoefficient
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp_rw [Finset.sum_mul, pf, Finset.sum_filter, Finset.ite_sum_zero,
        ite_mul, zero_mul, ← ite_and]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ =>
          Finset.sum_congr rfl (fun z _ => ?_)))
      simp only [unionRestriction]
      by_cases h : v ⊆ uᶜ ∧ z ⊆ uᶜ ∧ u ∪ v ∪ z = s
      · simp only [h, f]
        have hu := (unionRestriction.mpr h).1
        rw [← mobiusSign_sdiff_mul_compl hu]
        ring_nf
      · simp only [h, ite_false]

/-- The reflected high-high rectangle and reflected/signed mixed rectangle
both satisfy the four margins of the paper. -/
theorem high_reflection_margins (u v : ℝ)
    (hu : 9/20 ≤ u) (hv : 1/2 ≤ v) (hv' : v ≤ 11/20) :
    1/4 ≤ 2*v+3*u-2 ∧ 1/4 ≤ 4*v+3*u-3 ∧
    1/4 ≤ 9*v+2*u-5 ∧ 1/4 ≤ 1-3*v+2*u := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem double_reflection_margins (u v : ℝ)
    (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) (hv' : v ≤ 11/20) :
    7/20 ≤ 2*v+3*u-2 ∧ 7/20 ≤ 4*v+3*u-3 ∧
    7/20 ≤ 9*v+2*u-5 ∧ 7/20 ≤ 1-3*v+2*u := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end
end
end OddTwin.Mark
