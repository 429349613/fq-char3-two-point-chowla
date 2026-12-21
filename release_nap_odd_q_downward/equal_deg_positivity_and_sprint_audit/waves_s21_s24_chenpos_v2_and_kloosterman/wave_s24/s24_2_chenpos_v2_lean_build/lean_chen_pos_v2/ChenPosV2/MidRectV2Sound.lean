import ChenPosV2.MidRectV2Defs
import Mathlib.Tactic.FieldSimp

/-!
# Chen §19.3 Middle-Square Soundness Theorems — V2 (Author: nap)
Connects kernel-`decide` `ℕ` checks to exact `ℚ` theorems:
- `l6674Safe_of_check`: proves all physical invariants of generalized `L6674` deletion.
- `delInterval_sound`: `O(1)` monotonicity check certifying contiguous deleted `j`-intervals.
- `rectSafeQ_of_check` & `rectTermQ_le_of_check`: exact `ℚ` safety and upper bound per retained rect.
- `rangeSumQ_le_of_checkChunk`: proves full range `[lo, hi]` `ℚ` upper bound from one `decide`.
-/

open scoped BigOperators

namespace ChenPosV2

private lemma max_div_div_right_q {a b c : ℚ} (hc : 0 < c) : max (a / c) (b / c) = max a b / c := by
  simp only [max_def]; split_ifs with h1 h2 h2 <;> try rfl
  · exfalso; exact h2 ((div_le_div_iff_of_pos_right hc).mp h1)
  · exfalso; exact h1 ((div_le_div_iff_of_pos_right hc).mpr h2)

private lemma min_div_div_right_q {a b c : ℚ} (hc : 0 < c) : min (a / c) (b / c) = min a b / c := by
  simp only [min_def]; split_ifs with h1 h2 h2 <;> try rfl
  · exfalso; exact h2 ((div_le_div_iff_of_pos_right hc).mp h1)
  · exfalso; exact h1 ((div_le_div_iff_of_pos_right hc).mpr h2)

private lemma DQ_eq {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) :
    max ((1 : ℚ) / ((a : ℚ) / (b : ℚ))) (((omNum : ℚ) / (omDen : ℚ)) / ((c : ℚ) / (d : ℚ))) =
    ((max (omDen * b * c) (omNum * d * a) : ℕ) : ℚ) / ((omDen * a * c : ℕ) : ℚ) := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hom : (omDen : ℚ) ≠ 0 := by norm_num [omDen]
  have h1 : (1 : ℚ) / ((a : ℚ) / (b : ℚ)) = ((omDen * b * c : ℕ) : ℚ) / ((omDen * a * c : ℕ) : ℚ) := by
    push_cast; field_simp [ha', hc', hom]
  have h2 : (((omNum : ℚ) / (omDen : ℚ)) / ((c : ℚ) / (d : ℚ))) =
      ((omNum * d * a : ℕ) : ℚ) / ((omDen * a * c : ℕ) : ℚ) := by
    push_cast; field_simp [ha', hc', hom]
  have hm : max ((omDen * b * c : ℕ) : ℚ) ((omNum * d * a : ℕ) : ℚ) =
      ((max (omDen * b * c) (omNum * d * a) : ℕ) : ℚ) := by
    by_cases h : omDen * b * c ≤ omNum * d * a
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
    · have h' : omNum * d * a ≤ omDen * b * c := Nat.le_of_not_ge h
      rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]
  rw [h1, h2, max_div_div_right_q (by exact_mod_cast (by unfold omDen; positivity : 0 < omDen * a * c)), hm]

lemma dYpQ_ge_of_nat (pChar : Option ℕ)
    (hvalidP : ∀ p, pChar = some p → 3 ≤ p) {i : ℕ} (hi : i ≤ 495) :
    (dYpN pChar i : ℚ) / lDen ≤ dYpQ pChar i := by
  have h1 : (1 - 2 * ((i + 1 : ℚ) / 1000)) = ((lDen - 2 * ((i + 1) * kUnit) : ℕ) : ℚ) / lDen := by
    rw [Nat.cast_sub (by unfold lDen kUnit; omega)]; unfold lDen kUnit; push_cast; ring
  have hdiv_le : ∀ n d : ℕ, 0 < d → ((n / d : ℕ) : ℚ) ≤ (n : ℚ) / (d : ℚ) := fun n d hd =>
    (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have hA : (((lDen + i * kUnit) / 4 : ℕ) : ℚ) / (lDen : ℚ) ≤ (1 + (i : ℚ) / 1000) / 4 := by
    calc (((lDen + i * kUnit) / 4 : ℕ) : ℚ) / (lDen : ℚ)
        ≤ (((lDen + i * kUnit : ℕ) : ℚ) / 4) / (lDen : ℚ) :=
          div_le_div_of_nonneg_right (hdiv_le (lDen + i * kUnit) 4 (by decide)) (by norm_num [lDen])
      _ = (1 + (i : ℚ) / 1000) / 4 := by norm_num [lDen, kUnit]; ring
  have h2n : epsU ≤ (lDen + i * kUnit) / 4 := by simp only [lDen, kUnit, epsU]; omega
  have h1n : epsU ≤ lDen - 2 * ((i + 1) * kUnit) := by simp only [lDen, kUnit, epsU]; omega
  cases pChar with
  | none =>
    change ((min (lDen - 2 * ((i + 1) * kUnit)) ((lDen + i * kUnit) / 4) - epsU : ℕ) : ℚ) / lDen ≤
      min (1 - 2 * ((i + 1 : ℚ) / 1000)) ((1 + (i : ℚ) / 1000) / 4) - 1 / 10000
    rw [Nat.cast_sub (le_min h1n h2n), sub_div,
      show (epsU : ℚ) / lDen = 1 / 10000 by norm_num [epsU, lDen],
      Nat.cast_min, ← min_div_div_right_q (by norm_num [lDen] : (0 : ℚ) < lDen), ← h1]
    exact sub_le_sub_right (min_le_min_left _ hA) _
  | some p =>
    have hp3 : 3 ≤ p := hvalidP p rfl
    have hB : (((lDen + (p - 2) * (i * kUnit)) / p : ℕ) : ℚ) / (lDen : ℚ) ≤
        (1 + ((p : ℚ) - 2) * ((i : ℚ) / 1000)) / (p : ℚ) := by
      calc (((lDen + (p - 2) * (i * kUnit)) / p : ℕ) : ℚ) / (lDen : ℚ)
          ≤ (((lDen + (p - 2) * (i * kUnit) : ℕ) : ℚ) / (p : ℚ)) / (lDen : ℚ) :=
            div_le_div_of_nonneg_right (hdiv_le (lDen + (p - 2) * (i * kUnit)) p (by omega)) (by norm_num [lDen])
        _ = (1 + ((p : ℚ) - 2) * ((i : ℚ) / 1000)) / (p : ℚ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
            norm_num [lDen, kUnit]; ring
    have hbase : ((max ((lDen + i * kUnit) / 4) ((lDen + (p - 2) * (i * kUnit)) / p) : ℕ) : ℚ) / lDen ≤
        max ((1 + (i : ℚ) / 1000) / 4) ((1 + ((p : ℚ) - 2) * ((i : ℚ) / 1000)) / (p : ℚ)) := by
      rw [Nat.cast_max, ← max_div_div_right_q (by norm_num [lDen] : (0 : ℚ) < lDen)]
      exact max_le_max hA hB
    change ((min (lDen - 2 * ((i + 1) * kUnit)) (max ((lDen + i * kUnit) / 4) ((lDen + (p - 2) * (i * kUnit)) / p)) - epsU : ℕ) : ℚ) / lDen ≤
      min (1 - 2 * ((i + 1 : ℚ) / 1000)) (max ((1 + (i : ℚ) / 1000) / 4) ((1 + ((p : ℚ) - 2) * ((i : ℚ) / 1000)) / (p : ℚ))) - 1 / 10000
    rw [Nat.cast_sub (le_min h1n (h2n.trans (le_max_left _ _))), sub_div,
      show (epsU : ℚ) / lDen = 1 / 10000 by norm_num [epsU, lDen],
      Nat.cast_min, ← min_div_div_right_q (by norm_num [lDen] : (0 : ℚ) < lDen), ← h1]
    exact sub_le_sub_right (min_le_min_left _ hbase) _

lemma JQ_eq (cNum i : ℕ) :
    JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) = (jN cNum i : ℚ) / (2 * (lDen : ℚ) ^ 2) := by
  unfold JQ jN; dsimp only
  by_cases h1 : (i + 1) * kUnit ≤ cNum * kUnit
  · rw [ite_eq_left h1]
    have hle : i + 1 ≤ cNum := Nat.le_of_mul_le_mul_right h1 (by decide : 0 < kUnit)
    have h1q : ((i + 1 : ℚ) / 1000) - (cNum : ℚ) / 1000 ≤ 0 := by
      have : (i : ℚ) + 1 ≤ cNum := by exact_mod_cast hle
      linarith
    have h2q : ((i : ℚ) / 1000) - (cNum : ℚ) / 1000 ≤ 0 := by
      have : (i : ℚ) ≤ cNum := by exact_mod_cast (by omega : i ≤ cNum)
      linarith
    have hsub_le : cNum * kUnit - (i + 1) * kUnit ≤ cNum * kUnit - i * kUnit :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right kUnit (by omega)) _
    rw [abs_of_nonpos h1q, abs_of_nonpos h2q,
      Nat.cast_sub (Nat.mul_le_mul hsub_le hsub_le),
      Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by exact Nat.mul_le_mul_right kUnit (by omega : i ≤ cNum)),
      Nat.cast_sub h1]
    unfold lDen kUnit; push_cast; ring
  · rw [ite_eq_right h1]
    by_cases h2 : cNum * kUnit ≤ i * kUnit
    · rw [ite_eq_left h2]
      have hle : cNum ≤ i := Nat.le_of_mul_le_mul_right h2 (by decide : 0 < kUnit)
      have h1q : 0 ≤ ((i + 1 : ℚ) / 1000) - (cNum : ℚ) / 1000 := by
        have : (cNum : ℚ) ≤ (i : ℚ) + 1 := by exact_mod_cast (by omega : cNum ≤ i + 1)
        linarith
      have h2q : 0 ≤ ((i : ℚ) / 1000) - (cNum : ℚ) / 1000 := by
        have : (cNum : ℚ) ≤ (i : ℚ) := by exact_mod_cast hle
        linarith
      have hsub_le : i * kUnit - cNum * kUnit ≤ (i + 1) * kUnit - cNum * kUnit :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right kUnit (by omega)) _
      rw [abs_of_nonneg h1q, abs_of_nonneg h2q,
        Nat.cast_sub (Nat.mul_le_mul hsub_le hsub_le),
        Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.mul_le_mul_right kUnit (by omega : cNum ≤ i + 1)),
        Nat.cast_sub h2]
      unfold lDen kUnit; push_cast; ring
    · rw [ite_eq_right h2]
      have hgt1 : i < cNum := Nat.lt_of_not_ge (fun h => h2 (Nat.mul_le_mul_right kUnit h))
      have hgt2 : cNum < i + 1 := Nat.lt_of_not_ge (fun h => h1 (Nat.mul_le_mul_right kUnit h))
      have h1q : 0 ≤ ((i + 1 : ℚ) / 1000) - (cNum : ℚ) / 1000 := by
        have : (cNum : ℚ) ≤ (i : ℚ) + 1 := by exact_mod_cast hgt2.le
        linarith
      have h2q : ((i : ℚ) / 1000) - (cNum : ℚ) / 1000 ≤ 0 := by
        have : (i : ℚ) ≤ (cNum : ℚ) := by exact_mod_cast hgt1.le
        linarith
      rw [abs_of_nonneg h1q, abs_of_nonpos h2q,
        Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.mul_le_mul_right kUnit hgt2.le),
        Nat.cast_sub (Nat.mul_le_mul_right kUnit hgt1.le)]
      unfold lDen kUnit; push_cast; ring

/-- Exact physical safety of generalized `L6674` deletion (`lem:row-tworows-half` + `Rule 3`). -/
theorem l6674Safe_of_check (pChar : Option ℕ) {i j : ℕ} (hi : i ≤ 495)
    (h : delL6674 pChar i j = true) : l6674SafeQ pChar i j := by
  unfold delL6674 at h
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  have ⟨he45, hdk2e⟩ := of_decide_eq_true h1
  have hdk_ge : lDen - i * kUnit + epsU ≤ 2 * dkN i := by unfold dkN; omega
  have hdk_gt_q : (1 / 4 : ℚ) < (dkN i : ℚ) / lDen := by
    have hn : 1 * lDen < dkN i * 4 := by unfold lDen kUnit epsU dkN at *; omega
    exact (div_lt_div_iff₀ (by norm_num) (by norm_num [lDen])).mpr (by exact_mod_cast hn)
  have hdk_eq : dkQ i = (dkN i : ℚ) / lDen := rfl
  have hi_le : i * kUnit ≤ lDen :=
    Nat.le_trans (Nat.mul_le_mul_right kUnit (Nat.le_trans hi (by decide : 495 ≤ 1000))) (by decide)
  unfold l6674SafeQ; rw [hdk_eq]
  have h1_sub_2dk : 1 - 2 * ((dkN i : ℚ) / lDen) ≤ (i : ℚ) / 1000 - 1 / 10000 := by
    have hq : ((lDen - i * kUnit + epsU : ℕ) : ℚ) ≤ ((2 * dkN i : ℕ) : ℚ) := by exact_mod_cast hdk_ge
    rw [Nat.cast_add, Nat.cast_sub hi_le] at hq
    simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  have he45_q : ((j + 1 : ℚ) / 1000) ≤ 45 / 100 - 1 / 10000 := by
    have hq : ((j + 1) * kUnit : ℚ) ≤ (e45U : ℚ) := by exact_mod_cast he45
    simp only [kUnit, e45U] at hq; push_cast at hq; linarith
  have hdk2e_q : (dkN i : ℚ) / lDen + 2 * ((j + 1 : ℚ) / 1000) ≤ 1 - 1 / 10000 := by
    have hq : (dkN i : ℚ) + 2 * ((j + 1) * kUnit : ℚ) + epsU ≤ (lDen : ℚ) := by exact_mod_cast hdk2e
    simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  refine ⟨he45_q, hdk_gt_q, h1_sub_2dk, hdk2e_q, ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp h2 with h12 | hp
  · rcases Bool.or_eq_true _ _ |>.mp h12 with hv1 | hv2
    · left
      have hq : (dkN i : ℚ) + (epsU : ℚ) ≤ ((j * kUnit : ℕ) : ℚ) := by exact_mod_cast of_decide_eq_true hv1
      simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
    · right; left
      have hq : 4 * (dkN i : ℚ) + (epsU : ℚ) ≤ (lDen : ℚ) + ((j * kUnit : ℕ) : ℚ) := by
        exact_mod_cast of_decide_eq_true hv2
      simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  · right; right
    cases pChar with
    | none => simp at hp
    | some p =>
      have ⟨hp3, hpi⟩ := of_decide_eq_true hp
      refine ⟨hp3, ?_⟩
      have hq : (p : ℚ) * (dkN i : ℚ) + (epsU : ℚ) ≤
          (lDen : ℚ) + ((p - 2 : ℕ) : ℚ) * ((j * kUnit : ℕ) : ℚ) := by exact_mod_cast hpi
      rw [Nat.cast_sub (by omega : 2 ≤ p)] at hq
      simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith

/-- Monotonicity: `checkDelInterval pChar i j0 j1 = true` proves every `j ∈ [j0, j1]` is deleted. -/
theorem delInterval_sound (pChar : Option ℕ) {i j0 j1 j : ℕ}
    (hlo : j0 ≤ j) (hhi : j ≤ j1) (hchk : checkDelInterval pChar i j0 j1 = true) :
    rectDeletedNat pChar i j = true := by
  unfold checkDelInterval at hchk
  have ⟨_, hrule⟩ := Bool.and_eq_true _ _ |>.mp hchk
  unfold rectDeletedNat
  have hm0 : j0 * kUnit ≤ j * kUnit := Nat.mul_le_mul_right kUnit hlo
  have hm1 : (j + 1) * kUnit ≤ (j1 + 1) * kUnit := Nat.mul_le_mul_right kUnit (by omega)
  have h1 : delRule4 i j0 = true ∨ delOddBand i j0 = true ∨ delRowMult pChar i j0 = true ∨
      delL6674Interval pChar i j0 j1 = true ∨ delDYp pChar i j1 = true := by
    rcases Bool.or_eq_true _ _ |>.mp hrule with h1234 | hdy
    · rcases Bool.or_eq_true _ _ |>.mp h1234 with h123 | hl66
      · rcases Bool.or_eq_true _ _ |>.mp h123 with h12 | hrm
        · rcases Bool.or_eq_true _ _ |>.mp h12 with hr4 | hob
          · exact Or.inl hr4
          · exact Or.inr (Or.inl hob)
        · exact Or.inr (Or.inr (Or.inl hrm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hl66)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hdy)))
  rcases h1 with hr4 | hob | hrm | hl66 | hdy
  · have hok : delRule4 i j = true := by
      unfold delRule4 at hr4 ⊢
      exact decide_eq_true (le_trans (of_decide_eq_true hr4) (by omega))
    simp [hok]
  · have hok : delOddBand i j = true := by
      unfold delOddBand at hob ⊢
      exact decide_eq_true (le_trans (of_decide_eq_true hob) (by omega))
    simp [hok]
  · have hok : delRowMult pChar i j = true := by
      cases pChar with
      | none => simp [delRowMult] at hrm
      | some p =>
        simp only [delRowMult, decide_eq_true_eq] at hrm ⊢
        exact ⟨hrm.1, le_trans hrm.2 (Nat.add_le_add_left (Nat.mul_le_mul_left (p - 2) hm0) lDen)⟩
    simp [hok]
  · have hok : delL6674 pChar i j = true := by
      unfold delL6674Interval at hl66; unfold delL6674
      have ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp hl66
      have ⟨he1, hdk1⟩ := of_decide_eq_true ha
      refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨le_trans hm1 he1,
        le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm1) (dkN i)) epsU) hdk1⟩, ?_⟩
      rcases Bool.or_eq_true _ _ |>.mp hb with h12 | hp
      · rcases Bool.or_eq_true _ _ |>.mp h12 with hv1 | hv2
        · have : decide (dkN i + epsU ≤ j * kUnit) = true :=
            decide_eq_true (le_trans (of_decide_eq_true hv1) hm0)
          simp [this]
        · have : decide (4 * dkN i + epsU ≤ lDen + j * kUnit) = true :=
            decide_eq_true (le_trans (of_decide_eq_true hv2) (Nat.add_le_add_left hm0 lDen))
          simp [this]
      · cases pChar with
        | none => simp at hp
        | some p =>
          simp only [decide_eq_true_eq] at hp
          exact Bool.or_eq_true _ _ |>.mpr
            (Or.inr (decide_eq_true ⟨hp.1, le_trans hp.2 (Nat.add_le_add_left (Nat.mul_le_mul_left (p - 2) hm0) lDen)⟩))
    simp [hok]
  · have hok : delDYp pChar i j = true := by
      unfold delDYp at hdy ⊢
      exact decide_eq_true (le_trans hm1 (of_decide_eq_true hdy))
    simp [hok]

/-- Exact safety of any retained rectangle passing `checkRetEntry`. -/
theorem rectSafeQ_of_check (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum : ℕ) (t : ℕ × ℕ × ℕ) (ht : checkRetEntry pChar cNum t = true) :
    rectSafeQ pChar t.1 t.2.1 := by
  rcases t with ⟨i, j, u⟩
  have ⟨hsb, _⟩ := Bool.and_eq_true _ _ |>.mp ht
  dsimp [checkSafeNat] at hsb
  rcases of_decide_eq_true hsb with
    ⟨_, _, hi495, hdy, hr1, hhr, hdx, heR, hdxl, hdxR, hdyB⟩
  have hdy_ge := dYpQ_ge_of_nat pChar hvalidP hi495
  unfold rectSafeQ R1Q dXpQ
  have hdy_q : (0 : ℚ) < (dYpN pChar i : ℚ) / lDen :=
    div_pos (Nat.cast_pos.mpr hdy) (by norm_num [lDen])
  have hr1_q : (0 : ℚ) < (R1N pChar i j : ℚ) / lDen :=
    div_pos (Nat.cast_pos.mpr hr1) (by norm_num [lDen])
  have hdx_q : (0 : ℚ) < (dXpN pChar i j : ℚ) / lDen :=
    div_pos (Nat.cast_pos.mpr hdx) (by norm_num [lDen])
  have hhr_q : (R1N pChar i j : ℚ) / lDen / 2 < (dYpN pChar i : ℚ) / lDen := by
    have : (2 * R1N pChar i j : ℚ) < 4 * (dYpN pChar i : ℚ) := by exact_mod_cast hhr
    have hl : (0 : ℚ) < lDen := by norm_num [lDen]
    linarith [div_lt_div_of_pos_right this (by positivity : (0 : ℚ) < 4 * lDen)]
  have heR_q : ((j + 1 : ℚ) / 1000) + (R1N pChar i j : ℚ) / lDen < 1 / 2 := by
    have hq : 2 * ((j + 1) * kUnit : ℚ) + 2 * (R1N pChar i j : ℚ) + 2 + epsU ≤ (lDen : ℚ) := by
      exact_mod_cast heR
    simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  have hdxl_q : (dXpN pChar i j : ℚ) / lDen < (j : ℚ) / 1000 := by
    have hq : (dXpN pChar i j : ℚ) + epsU ≤ (j * kUnit : ℚ) := by exact_mod_cast hdxl
    simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  have hdxR_q : (dXpN pChar i j : ℚ) / lDen + 2 * (((j + 1 : ℚ) / 1000) + (R1N pChar i j : ℚ) / lDen) < 1 := by
    have hq : (dXpN pChar i j : ℚ) + 2 * ((j + 1) * kUnit : ℚ) + 2 * (R1N pChar i j : ℚ) + epsU < (lDen : ℚ) := by
      exact_mod_cast hdxR
    simp only [lDen, kUnit, epsU] at hq ⊢; push_cast at hq ⊢; linarith
  have hdy_q_ub : dYpQ pChar i + 2 * ((i + 1 : ℚ) / 1000) < 1 := by
    cases pChar with
    | none =>
      have hmin := min_le_left (1 - 2 * ((i + 1 : ℚ) / 1000)) ((1 + (i : ℚ) / 1000) / 4)
      dsimp only [dYpQ]; linarith
    | some p =>
      have hmin := min_le_left (1 - 2 * ((i + 1 : ℚ) / 1000))
        (max ((1 + (i : ℚ) / 1000) / 4) ((1 + ((p : ℚ) - 2) * ((i : ℚ) / 1000)) / (p : ℚ)))
      dsimp only [dYpQ]; linarith
  exact ⟨lt_of_lt_of_le hdy_q hdy_ge, hr1_q, lt_of_lt_of_le hhr_q hdy_ge, hdx_q,
    heR_q, hdxl_q, hdxR_q, hdy_q_ub⟩

/-- Exact `ℚ` upper bound on a single rectangle passing `checkRetEntry`. -/
theorem rectTermQ_le_of_check (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum : ℕ) (t : ℕ × ℕ × ℕ) (ht : checkRetEntry pChar cNum t = true) :
    rectTermQ pChar cNum t.1 t.2.1 ≤ (t.2.2 : ℚ) / mmScale := by
  rcases t with ⟨i, j, u⟩
  have ⟨hsb, hub⟩ := Bool.and_eq_true _ _ |>.mp ht
  dsimp [checkSafeNat] at hsb
  rcases of_decide_eq_true hsb with
    ⟨hj240, hji, hi495, hdy, hr1, _, hdx, _, _, _, _⟩
  unfold rectTermQ
  by_cases hdel : rectDeletedNat pChar i j = true
  · rw [ite_eq_left hdel]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num [mmScale])
  · rw [ite_eq_right hdel]
    have hdy_ge := dYpQ_ge_of_nat pChar hvalidP hi495
    have hDQ_mono : DQ ((j : ℚ) / 1000) (dYpQ pChar i) ≤
        DQ ((j : ℚ) / 1000) ((dYpN pChar i : ℚ) / lDen) := by
      unfold DQ
      refine max_le_max_left _ ?_
      have hpos : (0 : ℚ) < (dYpN pChar i : ℚ) / lDen :=
        div_pos (Nat.cast_pos.mpr hdy) (by norm_num [lDen])
      exact div_le_div_of_nonneg_left (by norm_num) hpos hdy_ge
    have hpref_nn : 0 ≤ (if i = j then (1 / 2 : ℚ) else 1) *
        JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) *
        JQ cNum ((j : ℚ) / 1000) (((j + 1 : ℚ) / 1000)) *
        DQ ((i : ℚ) / 1000) (dXpQ pChar i j) *
        DQ (1 - ((i + 1 : ℚ) / 1000)) (dXpQ pChar i j) := by
      have hw : (0 : ℚ) ≤ if i = j then 1 / 2 else 1 := by split_ifs <;> norm_num
      have hJi : 0 ≤ JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) := by
        rw [JQ_eq]; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hJj : 0 ≤ JQ cNum ((j : ℚ) / 1000) (((j + 1 : ℚ) / 1000)) := by
        rw [JQ_eq]; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hd1 : 0 ≤ DQ ((i : ℚ) / 1000) (dXpQ pChar i j) :=
        le_trans (div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by norm_num))) (le_max_left _ _)
      have hd2 : 0 ≤ DQ (1 - ((i + 1 : ℚ) / 1000)) (dXpQ pChar i j) :=
        le_trans (div_nonneg zero_le_one (by
          have : (i : ℚ) + 1 ≤ 496 := by exact_mod_cast (by omega : i + 1 ≤ 496)
          linarith)) (le_max_left _ _)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw hJi) hJj) hd1) hd2
    have hR1_pos : (0 : ℚ) < R1Q pChar i j := by
      unfold R1Q; exact div_pos (Nat.cast_pos.mpr hr1) (by norm_num [lDen])
    have hstep1 :
        (if i = j then (1 / 2 : ℚ) else 1) *
          JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) *
          JQ cNum ((j : ℚ) / 1000) (((j + 1 : ℚ) / 1000)) *
          DQ ((i : ℚ) / 1000) (dXpQ pChar i j) *
          DQ (1 - ((i + 1 : ℚ) / 1000)) (dXpQ pChar i j) *
          DQ ((j : ℚ) / 1000) (dYpQ pChar i) * 2 / R1Q pChar i j ≤
        (if i = j then (1 / 2 : ℚ) else 1) *
          JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) *
          JQ cNum ((j : ℚ) / 1000) (((j + 1 : ℚ) / 1000)) *
          DQ ((i : ℚ) / 1000) (dXpQ pChar i j) *
          DQ (1 - ((i + 1 : ℚ) / 1000)) (dXpQ pChar i j) *
          DQ ((j : ℚ) / 1000) ((dYpN pChar i : ℚ) / lDen) * 2 / R1Q pChar i j := by
      refine div_le_div_of_nonneg_right ?_ hR1_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDQ_mono hpref_nn) (by norm_num)
    have hfactor : ∀ x y : ℕ, max (omDen * lDen * x) (omNum * lDen * y) =
        lDen * max (omDen * x) (omNum * y) := fun x y => by
      by_cases h : omDen * x ≤ omNum * y
      · rw [max_eq_right h, max_eq_right (by nlinarith)]; ring
      · have h' : omNum * y ≤ omDen * x := Nat.le_of_not_ge h
        rw [max_eq_left h', max_eq_left (by nlinarith)]; ring
    have heq_rat :
        (if i = j then (1 / 2 : ℚ) else 1) *
          JQ cNum ((i : ℚ) / 1000) (((i + 1 : ℚ) / 1000)) *
          JQ cNum ((j : ℚ) / 1000) (((j + 1 : ℚ) / 1000)) *
          DQ ((i : ℚ) / 1000) (dXpQ pChar i j) *
          DQ (1 - ((i + 1 : ℚ) / 1000)) (dXpQ pChar i j) *
          DQ ((j : ℚ) / 1000) ((dYpN pChar i : ℚ) / lDen) * 2 / R1Q pChar i j =
        (rectNum pChar cNum i j : ℚ) / (rectDen pChar i j : ℚ) := by
      rw [JQ_eq cNum i, JQ_eq cNum j]
      have hai : ((i : ℚ) / 1000) = ((i * kUnit : ℕ) : ℚ) / (lDen : ℚ) := by
        unfold lDen kUnit; push_cast; ring
      have hbi : (1 - ((i + 1 : ℚ) / 1000)) = ((lDen - (i + 1) * kUnit : ℕ) : ℚ) / (lDen : ℚ) := by
        rw [Nat.cast_sub (by unfold lDen kUnit; omega)]; unfold lDen kUnit; push_cast; ring
      have hlj : ((j : ℚ) / 1000) = ((j * kUnit : ℕ) : ℚ) / (lDen : ℚ) := by
        unfold lDen kUnit; push_cast; ring
      have hdx_e : dXpQ pChar i j = (dXpN pChar i j : ℚ) / (lDen : ℚ) := rfl
      have hr1_e : R1Q pChar i j = (R1N pChar i j : ℚ) / (lDen : ℚ) := rfl
      have h71 : ((71 : ℚ) / 125) = ((omNum : ℚ) / (omDen : ℚ)) := by norm_num [omNum, omDen]
      rw [hai, hbi, hlj, hdx_e, hr1_e]
      unfold DQ; rw [h71]
      rw [DQ_eq (by unfold kUnit; omega) hdx,
          DQ_eq (by unfold lDen kUnit; omega) hdx,
          DQ_eq (by unfold kUnit; omega) hdy]
      rw [hfactor (dXpN pChar i j) (i * kUnit),
          hfactor (dXpN pChar i j) (lDen - (i + 1) * kUnit),
          hfactor (dYpN pChar i) (j * kUnit)]
      unfold rectNum rectDen
      have h1 : ((i * kUnit : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold kUnit; omega)
      have h2 : ((lDen - (i + 1) * kUnit : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by unfold lDen kUnit; omega)
      have h3 : ((j * kUnit : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold kUnit; omega)
      have h4 : (dXpN pChar i j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx.ne'
      have h5 : (dYpN pChar i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy.ne'
      have h6 : (R1N pChar i j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
      have hL : (lDen : ℚ) ≠ 0 := by norm_num [lDen]
      have hO : (omDen : ℚ) ≠ 0 := by norm_num [omDen]
      split_ifs <;> (push_cast; field_simp [h1, h2, h3, h4, h5, h6, hL, hO]; first | done | ring)
    have hden_pos : (0 : ℚ) < (rectDen pChar i j : ℚ) := by
      unfold rectDen
      have hw : 0 < if i = j then 4 else 2 := by split_ifs <;> decide
      have : 0 < (if i = j then 4 else 2) * omDen ^ 3 * (i * kUnit) * dXpN pChar i j *
          (lDen - (i + 1) * kUnit) * dXpN pChar i j * (j * kUnit) * dYpN pChar i * R1N pChar i j :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hw (by unfold omDen; decide)) (by unfold kUnit; omega))
          hdx) (by unfold lDen kUnit; omega)) hdx) (by unfold kUnit; omega)) hdy) hr1
      exact Nat.cast_pos.mpr this
    have hbd : (rectNum pChar cNum i j : ℚ) * mmScale ≤ (u : ℚ) * (rectDen pChar i j : ℚ) := by
      exact_mod_cast of_decide_eq_true hub
    refine hstep1.trans (heq_rat.le.trans ?_)
    exact (div_le_div_iff₀ hden_pos (by norm_num [mmScale])).mpr (by linarith)

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b) (hb : 0 < b) (hbc : b - 1 ≤ c) (f : ℕ → ℚ) :
    (Finset.Icc a c).sum f = (Finset.Icc a (b - 1)).sum f + (Finset.Icc b c).sum f := by
  have hdisj : Disjoint (Finset.Icc a (b - 1)) (Finset.Icc b c) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc a (b - 1) ∪ Finset.Icc b c = Finset.Icc a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma checkRetsFrom_sound (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum i : ℕ) (us : List ℕ) :
    ∀ cur acc endJ acc',
      checkRetsFrom pChar cNum i cur us acc = some (endJ, acc') →
      cur ≤ endJ ∧
      (cur = 0 ∨ (Finset.Icc cur (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) ≤
        ((acc' - acc : ℕ) : ℚ) / mmScale) ∧
      acc ≤ acc' := by
  induction us with
  | nil =>
    intro cur acc endJ acc' h
    simp only [checkRetsFrom, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨le_rfl, ?_, le_rfl⟩
    by_cases h0 : cur = 0
    · exact Or.inl h0
    · right
      have hempty : Finset.Icc cur (cur - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [hempty]
  | cons u us ih =>
    intro cur acc endJ acc' h
    unfold checkRetsFrom at h
    split at h
    · rename_i hok
      have ⟨hle1, hsum1, hacc1⟩ := ih (cur + 1) (acc + u) endJ acc' h
      have hterm := rectTermQ_le_of_check pChar hvalidP cNum (i, cur, u) hok
      have hsum1' := hsum1.resolve_left (Nat.succ_ne_zero cur)
      have hsplit : (Finset.Icc cur (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) =
          rectTermQ pChar cNum i cur +
          (Finset.Icc (cur + 1) (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) := by
        have hs := sum_Icc_split (a := cur) (b := cur + 1) (c := endJ - 1)
          (Nat.le_succ cur) (Nat.succ_pos cur) (by omega) (fun j => rectTermQ pChar cNum i j)
        simpa using hs
      have hsub : ((acc' - acc : ℕ) : ℚ) = (u : ℚ) + ((acc' - (acc + u) : ℕ) : ℚ) := by
        have : acc' - acc = u + (acc' - (acc + u)) := by omega
        rw [this, Nat.cast_add]
      refine ⟨by omega, Or.inr ?_, by omega⟩
      rw [hsplit, hsub, add_div]
      exact add_le_add hterm hsum1'
    · contradiction

private lemma checkRowBlocks_sound (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum i : ℕ) (blocks : List RowBlock) :
    ∀ cur acc endJ acc',
      0 < cur →
      checkRowBlocks pChar cNum i cur blocks acc = some (endJ, acc') →
      cur ≤ endJ ∧
      (Finset.Icc cur (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) ≤
        ((acc' - acc : ℕ) : ℚ) / mmScale ∧
      acc ≤ acc' := by
  induction blocks with
  | nil =>
    intro cur acc endJ acc' hcur h
    simp only [checkRowBlocks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨le_rfl, ?_, le_rfl⟩
    have hempty : Finset.Icc cur (cur - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  | cons b rest ih =>
    intro cur acc endJ acc' hcur h
    cases b with
    | del j1 =>
      unfold checkRowBlocks at h
      split at h
      · rename_i hdel
        have hle_j : cur ≤ j1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hdel).1
        have ⟨hle2, hsum2, hacc2⟩ := ih (j1 + 1) acc endJ acc' (Nat.succ_pos j1) h
        have hzero : (Finset.Icc cur j1).sum (fun j => rectTermQ pChar cNum i j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_Icc] at hj
            unfold rectTermQ; rw [ite_eq_left (delInterval_sound pChar hj.1 hj.2 hdel)]
        have hsplit : (Finset.Icc cur (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) =
            (Finset.Icc cur j1).sum (fun j => rectTermQ pChar cNum i j) +
            (Finset.Icc (j1 + 1) (endJ - 1)).sum (fun j => rectTermQ pChar cNum i j) := by
          have hs := sum_Icc_split (a := cur) (b := j1 + 1) (c := endJ - 1)
            (by omega) (Nat.succ_pos j1) (by omega) (fun j => rectTermQ pChar cNum i j)
          simpa using hs
        refine ⟨by omega, ?_, hacc2⟩
        rw [hsplit, hzero, zero_add]; exact hsum2
      · contradiction
    | rets us =>
      unfold checkRowBlocks at h
      split at h
      · rename_i cur1 acc1 hrets
        have ⟨hle1, hsum1, hacc1⟩ := checkRetsFrom_sound pChar hvalidP cNum i us cur acc cur1 acc1 hrets
        have hsum1' := hsum1.resolve_left hcur.ne'
        have ⟨hle2, hsum2, hacc2⟩ := ih cur1 acc1 endJ acc' (lt_of_lt_of_le hcur hle1) h
        have hsplit := sum_Icc_split (a := cur) (b := cur1) (c := endJ - 1)
          hle1 (lt_of_lt_of_le hcur hle1) (by omega) (fun j => rectTermQ pChar cNum i j)
        have hsub : ((acc' - acc : ℕ) : ℚ) = ((acc1 - acc : ℕ) : ℚ) + ((acc' - acc1 : ℕ) : ℚ) := by
          have : acc' - acc = (acc1 - acc) + (acc' - acc1) := by omega
          rw [this, Nat.cast_add]
        refine ⟨by omega, ?_, by omega⟩
        rw [hsplit, hsub, add_div]
        exact add_le_add hsum1' hsum2
      · contradiction

theorem rowSumQ_le_of_checkRowCert (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum i rowU : ℕ) (blocks : List RowBlock)
    (h : checkRowCert pChar cNum i rowU blocks = true) :
    rowSumQ pChar cNum i ≤ (rowU : ℚ) / mmScale := by
  unfold checkRowCert at h
  split at h
  · rename_i endJ acc hrb
    have ⟨hend, hacc⟩ := of_decide_eq_true h
    rw [hend, hacc] at hrb
    have ⟨_, hsum, _⟩ := checkRowBlocks_sound pChar hvalidP cNum i blocks 240 0 (i + 1) rowU (by decide) hrb
    simpa [rowSumQ] using hsum
  · contradiction

private lemma checkRowsFrom_sound (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum : ℕ) (rows : List (ℕ × List RowBlock)) :
    ∀ cur acc endI acc',
      0 < cur →
      checkRowsFrom pChar cNum cur rows acc = some (endI, acc') →
      cur ≤ endI ∧
      (Finset.Icc cur (endI - 1)).sum (fun i => rowSumQ pChar cNum i) ≤
        ((acc' - acc : ℕ) : ℚ) / mmScale ∧
      acc ≤ acc' := by
  induction rows with
  | nil =>
    intro cur acc endI acc' hcur h
    simp only [checkRowsFrom, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨le_rfl, ?_, le_rfl⟩
    have hempty : Finset.Icc cur (cur - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  | cons r rest ih =>
    intro cur acc endI acc' hcur h
    rcases r with ⟨rowU, blocks⟩
    unfold checkRowsFrom at h
    split at h
    · rename_i hrow
      have ⟨hle2, hsum2, hacc2⟩ := ih (cur + 1) (acc + rowU) endI acc' (Nat.succ_pos cur) h
      have h1 := rowSumQ_le_of_checkRowCert pChar hvalidP cNum cur rowU blocks hrow
      have hsplit : (Finset.Icc cur (endI - 1)).sum (fun i => rowSumQ pChar cNum i) =
          rowSumQ pChar cNum cur +
          (Finset.Icc (cur + 1) (endI - 1)).sum (fun i => rowSumQ pChar cNum i) := by
        have hs := sum_Icc_split (a := cur) (b := cur + 1) (c := endI - 1)
          (Nat.le_succ cur) (Nat.succ_pos cur) (by omega) (fun i => rowSumQ pChar cNum i)
        simpa using hs
      have hsub : ((acc' - acc : ℕ) : ℚ) = (rowU : ℚ) + ((acc' - (acc + rowU) : ℕ) : ℚ) := by
        have : acc' - acc = rowU + (acc' - (acc + rowU)) := by omega
        rw [this, Nat.cast_add]
      refine ⟨by omega, ?_, by omega⟩
      rw [hsplit, hsub, add_div]
      exact add_le_add h1 hsum2
    · contradiction

/-- Main chunk certificate theorem: one `decide` proves `rangeSumQ lo hi ≤ chunkU / 10^12`. -/
theorem rangeSumQ_le_of_checkChunk (pChar : Option ℕ) (hvalidP : ∀ p, pChar = some p → 3 ≤ p)
    (cNum lo hi chunkU : ℕ) (hlo : 0 < lo) (rows : List (ℕ × List RowBlock))
    (h : checkChunk pChar cNum lo hi chunkU rows = true) :
    rangeSumQ pChar cNum lo hi ≤ (chunkU : ℚ) / mmScale := by
  unfold checkChunk at h
  split at h
  · rename_i endI acc hr
    have ⟨hend, hacc⟩ := of_decide_eq_true h
    rw [hend, hacc] at hr
    have ⟨_, hsum, _⟩ := checkRowsFrom_sound pChar hvalidP cNum rows lo 0 (hi + 1) chunkU hlo hr
    simpa [rangeSumQ] using hsum
  · contradiction

theorem rangeSumQ_split {pChar : Option ℕ} {cNum a b c : ℕ}
    (hab : a ≤ b) (hb : 0 < b) (hbc : b - 1 ≤ c) :
    rangeSumQ pChar cNum a c = rangeSumQ pChar cNum a (b - 1) + rangeSumQ pChar cNum b c :=
  sum_Icc_split hab hb hbc (fun i => rowSumQ pChar cNum i)

end ChenPosV2
