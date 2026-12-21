import ChenPos.MidRectDefs
import Mathlib.Tactic.FieldSimp

/-!
# Chen §19.3 Middle-Square Soundness Theorems (Author: nap)
Connects kernel-`decide` `ℕ` checks to exact `ℚ` safety and upper-bound theorems.
-/

namespace ChenPos

private lemma max_div_div_right_q {a b c : ℚ} (hc : 0 < c) : max (a / c) (b / c) = max a b / c := by
  simp only [max_def]; split_ifs with h1 h2 h2 <;> try rfl
  · exfalso; exact h2 ((div_le_div_iff_of_pos_right hc).mp h1)
  · exfalso; exact h1 ((div_le_div_iff_of_pos_right hc).mpr h2)

private lemma DQ_eq {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) :
    max ((1 : ℚ) / ((a : ℚ) / (b : ℚ))) ((568 / 1000 : ℚ) / ((c : ℚ) / (d : ℚ))) =
    ((max (1000 * b * c) (568 * d * a) : ℕ) : ℚ) / ((1000 * a * c : ℕ) : ℚ) := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h1 : (1 : ℚ) / ((a : ℚ) / (b : ℚ)) = ((1000 * b * c : ℕ) : ℚ) / ((1000 * a * c : ℕ) : ℚ) := by
    push_cast; field_simp [ha', hc']
  have h2 : ((568 / 1000 : ℚ) / ((c : ℚ) / (d : ℚ))) =
      ((568 * d * a : ℕ) : ℚ) / ((1000 * a * c : ℕ) : ℚ) := by
    push_cast; field_simp [ha', hc']
  have hm : max ((1000 * b * c : ℕ) : ℚ) ((568 * d * a : ℕ) : ℚ) =
      ((max (1000 * b * c) (568 * d * a) : ℕ) : ℚ) := by
    by_cases h : 1000 * b * c ≤ 568 * d * a
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
    · have h' : 568 * d * a ≤ 1000 * b * c := Nat.le_of_not_ge h
      rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]
  rw [h1, h2, max_div_div_right_q (by exact_mod_cast (by positivity : 0 < 1000 * a * c)), hm]

private lemma max_mul_1000 {a b : ℕ} : max (1000 * a) (1000 * b) = 1000 * max a b := by omega

private lemma dXp_sub_le {i j : ℕ} (hdx : 0 < dXpN i j) (heR : 30000 * (j + 1) + R1N i j < 1500000) :
    30000 * (j + 1) + R1N i j + 150 ≤ 1500000 := by
  unfold dXpN at hdx
  have hmin : 150 < min (15000 * j) (1500000 - 30000 * (j + 1) - R1N i j) := by omega
  have h2 : 150 < 1500000 - 30000 * (j + 1) - R1N i j := lt_of_lt_of_le hmin (min_le_right _ _)
  omega

theorem rectSafeQ_of_check (t : ℕ × ℕ × ℕ) (ht : checkEntry t = true) : rectSafeQ t.1 t.2.1 := by
  rcases t with ⟨i, j, u⟩
  have ⟨hsb, _⟩ := Bool.and_eq_true _ _ |>.mp ht
  dsimp [checkSafeNat] at hsb
  rcases of_decide_eq_true hsb with
    ⟨hj24, hji, hi48, _, hdy, hr1, hhr, hdx, heR, hdxl, hdxR, hdyA, hdyB⟩
  have hj48 : j ≤ 48 := hji.trans hi48
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 24) hj24
  unfold rectSafeQ HQ
  rw [dYpQ_eq hi48, R1Q_eq hi48 hj48, dXpQ_eq hi48 ⟨hj1, hj48⟩ (dXp_sub_le hdx heR)]
  have h1 : (0 : ℚ) < (dYpN i : ℚ) := Nat.cast_pos.mpr hdy
  have h2 : (0 : ℚ) < (R1N i j : ℚ) := Nat.cast_pos.mpr hr1
  have h3 : (0 : ℚ) < (dXpN i j : ℚ) := Nat.cast_pos.mpr hdx
  have h4 : (R1N i j : ℚ) < 600 * (dYpN i : ℚ) := by exact_mod_cast hhr
  have h5 : (30000 * (j + 1) + R1N i j : ℚ) < 1500000 := by exact_mod_cast heR
  have h6 : (dXpN i j : ℚ) < 15000 * (j : ℚ) := by exact_mod_cast hdxl
  have h7 : (dXpN i j + 30000 * (j + 1) + R1N i j : ℚ) < 1500000 := by exact_mod_cast hdxR
  have h8 : (dYpN i : ℚ) < 25 * (100 + (i : ℚ)) := by exact_mod_cast hdyA
  have h9 : (dYpN i + 200 * (i + 1) : ℚ) < 10000 := by exact_mod_cast hdyB
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem rectTermQ_le_of_check (t : ℕ × ℕ × ℕ) (ht : checkEntry t = true) :
    rectTermQ t.1 t.2.1 ≤ (t.2.2 : ℚ) / 1000000000 := by
  rcases t with ⟨i, j, u⟩
  have ⟨hsb, hub⟩ := Bool.and_eq_true _ _ |>.mp ht
  dsimp [checkSafeNat] at hsb
  rcases of_decide_eq_true hsb with ⟨hj24, hji, hi48, h85, hdy, hr1, _, hdx, heR, _, _, _, _⟩
  have hj48 : j ≤ 48 := hji.trans hi48
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 24) hj24
  have hi1 : 1 ≤ i := le_trans hj1 hji
  have hdy_eq := dYpQ_eq hi48
  have hr1_eq := R1Q_eq hi48 hj48
  have hdx_eq := dXpQ_eq hi48 ⟨hj1, hj48⟩ (dXp_sub_le hdx heR)
  unfold rectTermQ rectRetained
  by_cases hret : dYpN i < 100 * (j + 1)
  · rw [ite_eq_left hret] at hub
    have hret_q : dYpQ i < (j + 1 : ℚ) / 100 := by
      rw [hdy_eq]; have : (dYpN i : ℚ) < 100 * (j + 1 : ℚ) := by exact_mod_cast hret
      linarith
    rw [ite_eq_left (by simp [h85, hret_q])]
    have heq_rat :
        JQ ((i : ℚ) / 100) ((i + 1 : ℚ) / 100) * JQ ((j : ℚ) / 100) ((j + 1 : ℚ) / 100) *
          DQ ((i : ℚ) / 100) (dXpQ i j) * DQ (1 - ((i + 1 : ℚ) / 100)) (dXpQ i j) *
          DQ ((j : ℚ) / 100) (dYpQ i) * 2 / R1Q i j =
        (rectNum i j : ℚ) / (rectDen i j : ℚ) := by
      rw [JQ_eq hi48, JQ_eq hj48, hdx_eq, hdy_eq, hr1_eq,
        show (1 - ((i + 1 : ℚ) / 100)) = ((99 - i : ℕ) : ℚ) / 100 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
      unfold DQ rectNum rectDen
      rw [show (100 : ℚ) = ((100 : ℕ) : ℚ) by norm_num,
          show (10000 : ℚ) = ((10000 : ℕ) : ℚ) by norm_num,
          show (1500000 : ℚ) = ((1500000 : ℕ) : ℚ) by norm_num,
          DQ_eq hi1 hdx, DQ_eq (by omega) hdx, DQ_eq hj1 hdy,
        show max (1000 * 100 * dXpN i j) (568 * 1500000 * i) =
          1000 * max (100 * dXpN i j) (852000 * i) by
          rw [show 1000 * 100 * dXpN i j = 1000 * (100 * dXpN i j) by ring,
              show 568 * 1500000 * i = 1000 * (852000 * i) by ring]; exact max_mul_1000,
        show max (1000 * 100 * dXpN i j) (568 * 1500000 * (99 - i)) =
          1000 * max (100 * dXpN i j) (852000 * (99 - i)) by
          rw [show 1000 * 100 * dXpN i j = 1000 * (100 * dXpN i j) by ring,
              show 568 * 1500000 * (99 - i) = 1000 * (852000 * (99 - i)) by ring]; exact max_mul_1000,
        show max (1000 * 100 * dYpN i) (568 * 10000 * j) =
          1000 * max (100 * dYpN i) (5680 * j) by
          rw [show 1000 * 100 * dYpN i = 1000 * (100 * dYpN i) by ring,
              show 568 * 10000 * j = 1000 * (5680 * j) by ring]; exact max_mul_1000]
      have h1 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((99 - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h4 : (dXpN i j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx.ne'
      have h5 : (dYpN i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy.ne'
      have h6 : (R1N i j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
      push_cast; field_simp [h1, h2, h3, h4, h5, h6]; ring
    rw [heq_rat]
    have hden_pos : (0 : ℚ) < (rectDen i j : ℚ) := by
      unfold rectDen
      have : 0 < 400000000 * i * dXpN i j * (99 - i) * dXpN i j * j * dYpN i * R1N i j :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.mul_pos (by decide) (by omega)) hdx) (by omega)) hdx) (by omega)) hdy) hr1
      exact Nat.cast_pos.mpr this
    have hbd : (rectNum i j : ℚ) * 1000000000 ≤ (u : ℚ) * (rectDen i j : ℚ) := by
      exact_mod_cast of_decide_eq_true hub
    exact (div_le_div_iff₀ hden_pos (by norm_num)).mpr (by linarith)
  · rw [ite_eq_right hret] at hub
    have hnot : ¬(dYpQ i < (j + 1 : ℚ) / 100) := by
      rw [hdy_eq]; intro hlt
      exact hret (by exact_mod_cast (by linarith : (dYpN i : ℚ) < 100 * (j + 1 : ℚ)))
    simp [hnot, of_decide_eq_true hub]

theorem groupSumQ_le_of_check {lo hi : ℕ} (xs : List (ℕ × ℕ × ℕ))
    (hcomp : xs.map (fun t => (t.1, t.2.1)) = activePairs lo hi)
    (hchk : checkEntries xs = true) :
    groupSumQ lo hi ≤ (sumU xs : ℚ) / 1000000000 := by
  unfold groupSumQ; rw [← hcomp, List.map_map]
  have hle : ∀ l : List (ℕ × ℕ × ℕ), checkEntries l = true →
      (l.map (fun t => rectTermQ t.1 t.2.1)).sum ≤ ((sumU l : ℕ) : ℚ) / 1000000000 := by
    intro l; induction l with
    | nil => intro _; simp [sumU]
    | cons a l ih =>
      intro h; have ⟨ha, hl⟩ := Bool.and_eq_true _ _ |>.mp h
      have hsu : ((sumU (a :: l) : ℕ) : ℚ) = (a.2.2 : ℚ) + ((sumU l : ℕ) : ℚ) := by
        unfold sumU; simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [hsu, add_div]; simp only [List.map_cons, List.sum_cons]
      exact add_le_add (rectTermQ_le_of_check a ha) (ih hl)
  exact hle xs hchk

end ChenPos
