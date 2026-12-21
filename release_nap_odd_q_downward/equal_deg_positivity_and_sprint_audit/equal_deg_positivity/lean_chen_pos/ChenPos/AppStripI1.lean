import ChenPos.AppStripDefs
import Mathlib.Tactic.IntervalCases

/-!
# Appendix A Certified Upper Bound: I₁* < 6027/1000 (Author: nap)
All 70 M₀(s) queries verified against true real M0 via pure-ℕ checkI1Entry + kernel decide.
-/

namespace ChenPos

def i1Certs : List (ℕ × ℕ × ℕ × ℕ) := [
  (674921, 240790, 916292, 58505), (617921, 240790, 916292, 58505), (560921, 240790, 845656, 59205),
  (45811, 21890, 738496, 60974), (446921, 240790, 618457, 63930), (389921, 240790, 482019, 68582),
  (274921, 240790, 132559, 88329), (325421, 120395, 916292, 58505), (296921, 120395, 902689, 58610),
  (268421, 120395, 801780, 59829), (21811, 10945, 689532, 62055), (211421, 120395, 563074, 65646),
  (182921, 120395, 418277, 71267), (125421, 120395, 40899, 96073), (626763, 240790, 916292, 58505),
  (569763, 240790, 861297, 59018), (512763, 240790, 755890, 60631), (41433, 21890, 638048, 63377),
  (398763, 240790, 504443, 67717), (341763, 240790, 350193, 74536), (226763, 240790, 0, 106186),
  (301342, 120395, 916292, 58505), (272842, 120395, 818116, 59581), (244342, 120395, 707792, 61632),
  (19622, 10945, 583769, 64978), (187342, 120395, 442158, 70220), (158842, 120395, 277132, 78552),
  (101342, 120395, 0, 118801), (115721, 48158, 876696, 58850), (104321, 48158, 772987, 60315),
  (92921, 48158, 657263, 62861), (7411, 4378, 526374, 66911), (70121, 48158, 375736, 73259),
  (58721, 48158, 198311, 83552), (35721, 48158, 0, 134818), (46907, 22686, 726420, 61225),
  (42157, 22686, 619653, 63895), (12469, 7562, 500110, 67881), (32657, 22686, 364312, 73823),
  (27907, 22686, 207130, 82955), (7719, 7562, 20550, 97987), (40721, 68058, 0, 167133),
  (547163, 303674, 588793, 64821), (490163, 303674, 478784, 68710), (433163, 303674, 355160, 74283),
  (376163, 303674, 214068, 82492), (319163, 303674, 49748, 95264), (262163, 303674, 0, 115835),
  (147163, 303674, 0, 206353), (265721, 167558, 461118, 69424), (237221, 167558, 347663, 74666),
  (208721, 167558, 219669, 82123), (180221, 167558, 72855, 93216), (151721, 167558, 0, 110439),
  (123221, 167558, 0, 135982), (65721, 167558, 0, 254954), (171907, 122186, 341410, 74990),
  (152907, 122186, 224286, 81822), (133907, 122186, 91602, 91620), (114907, 122186, 0, 106335),
  (95907, 122186, 0, 127401), (76907, 122186, 0, 158876), (115721, 366558, 0, 316761),
  (250, 199, 228157, 81571), (443, 398, 107118, 90343), (193, 199, 0, 103109),
  (329, 398, 0, 120973), (136, 199, 0, 146324), (215, 398, 0, 185117),
  (50, 199, 0, 398000)
]

def i1tN (k : ℕ) : ℕ := if k < 5 then (k + 1) * 605 else 3025 + (k - 4) * 395
def i1xN (j : ℕ) : ℕ := if j < 6 then 1800 + j * 57 else 2200
def i1T (k : ℕ) : ℚ := (i1tN k : ℚ) / 2500
def i1X (j : ℕ) : ℚ := (i1xN j : ℚ) / 5000

def checkI1Entry (idx : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let tN := i1tN (idx / 7); let xN := i1xN (idx % 7)
  let num := 12495000 - 5000 * xN - 199 * tN
  let den := 398 * max tN 3025
  checkM0 p.1 p.2.1 p.2.2.1 p.2.2.2 &&
    decide (0 < p.2.1 ∧ 5000 * xN + 199 * tN < 12495000 ∧ num * p.2.1 = p.1 * den)

theorem i1Certs_ok :
    (List.range 70).all (fun idx =>
      match i1Certs[idx]? with
      | some p => checkI1Entry idx p
      | none => false) = true := by
  decide

private lemma i1_bound_pt (k j : ℕ) (hk : k < 10) (hj : j < 7) :
    UReal ((i1X j : ℝ) + (i1T k : ℝ) * (zA : ℝ)) (max (i1T k : ℝ) (betaA : ℝ)) ≤
      ((i1Certs.getD (7 * k + j) (0, 0, 0, 0)).2.2.2 : ℝ) / 100000 := by
  have hlen : i1Certs.length = 70 := by decide
  have hlt : 7 * k + j < 70 := by omega
  have hok := (List.all_eq_true.mp i1Certs_ok) (7 * k + j) (List.mem_range.mpr hlt)
  have hsome : i1Certs[7 * k + j]? = some (i1Certs[7 * k + j]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  rw [hsome] at hok; dsimp only [checkI1Entry] at hok
  have ⟨hc, hnat⟩ := Bool.and_eq_true _ _ |>.mp hok
  rw [show (7 * k + j) / 7 = k by omega, show (7 * k + j) % 7 = j by omega] at hnat
  have ⟨hDpos, hsub, heq_n⟩ := of_decide_eq_true hnat
  set p := i1Certs[7 * k + j]'(by omega)
  have hmax : max ((i1tN k : ℝ) / 2500) (121 / 100 : ℝ) = ((max (i1tN k) 3025 : ℕ) : ℝ) / 2500 := by
    rw [show (121 / 100 : ℝ) = (3025 : ℝ) / 2500 by norm_num]
    by_cases h : i1tN k ≤ 3025
    · have hr : (i1tN k : ℝ) / 2500 ≤ 3025 / 2500 := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      rw [max_eq_right h, max_eq_right hr]; norm_num
    · have h' : 3025 ≤ i1tN k := Nat.le_of_not_ge h
      have hr : (3025 : ℝ) / 2500 ≤ (i1tN k : ℝ) / 2500 := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
      rw [max_eq_left h', max_eq_left hr]
  have hden_ne : ((max (i1tN k) 3025 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le (by decide : 0 < 3025) (le_max_right _ _)).ne'
  have hD_ne : (p.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have heq_r : (4998 / 10000 - ((i1X j : ℝ) + (i1T k : ℝ) * (zA : ℝ))) /
      (2 * (zA : ℝ) * max (i1T k : ℝ) (betaA : ℝ)) = (p.1 : ℝ) / (p.2.1 : ℝ) := by
    unfold i1X i1T; norm_num [betaA, zA, AA]; rw [hmax]
    have hmul : ((12495000 - 5000 * i1xN j - 199 * i1tN k : ℕ) : ℝ) * (p.2.1 : ℝ) =
        (p.1 : ℝ) * (398 * ((max (i1tN k) 3025 : ℕ) : ℝ)) := by
      have := congrArg (Nat.cast (R := ℝ)) heq_n
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this; exact this
    have hsub_r : ((12495000 - 5000 * i1xN j - 199 * i1tN k : ℕ) : ℝ) =
        12495000 - 5000 * (i1xN j : ℝ) - 199 * (i1tN k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub_r] at hmul
    rw [div_eq_div_iff (by positivity) hD_ne]; linarith
  unfold UReal; rw [heq_r]
  rw [show i1Certs.getD (7 * k + j) (0, 0, 0, 0) = p by simp [List.getD, hsome, p]]
  exact M0_le_of_check hc

def i1SliceQ (k : ℕ) : ℚ :=
  TBoundQ ((List.range 7).map (fun j => (i1Certs.getD (7 * k + j) (0, 0, 0, 0)).2.2.2))
    (2 * m1A) [cA - tPt 0, cA - tPt 1, cA - tPt 2, cA - tPt 3, cA - tPt 4, cA - tPt 5]

private lemma J1Real_le_slice (k : ℕ) (hk : k < 10) : J1Real (i1T k : ℝ) ≤ (i1SliceQ k : ℝ) := by
  have hb := fun j (hj : j < 7) => i1_bound_pt k j hk hj
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h5c : tPt 5 = CA := by norm_num [tPt, BA, CA]
  have hx : ∀ j < 6, i1X j = tPt j := fun j hj => by
    interval_cases j <;> norm_num [i1X, i1xN, tPt, BA, CA]
  rw [hx 0 (by omega)] at h0; rw [hx 1 (by omega)] at h1; rw [hx 2 (by omega)] at h2
  rw [hx 3 (by omega)] at h3; rw [hx 4 (by omega)] at h4; rw [hx 5 (by omega), h5c] at h5
  rw [show i1X 6 = AA by norm_num [i1X, i1xN, AA]] at h6
  unfold J1Real TReal i1SliceQ TBoundQ
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons,
    List.nil_append, List.cons_append, h5c]
  push_cast
  have hc0 : (0 : ℝ) ≤ 2 * (m1A : ℝ) - ((cA : ℝ) - (tPt 0 : ℝ)) := by norm_num [m1A, cA, b2A, BA, rA, tPt]
  have hc1 : (0 : ℝ) ≤ ((cA : ℝ) - (tPt 0 : ℝ)) - ((cA : ℝ) - (tPt 1 : ℝ)) := by norm_num [tPt, BA, CA]
  have hc2 : (0 : ℝ) ≤ ((cA : ℝ) - (tPt 1 : ℝ)) - ((cA : ℝ) - (tPt 2 : ℝ)) := by norm_num [tPt, BA, CA]
  have hc3 : (0 : ℝ) ≤ ((cA : ℝ) - (tPt 2 : ℝ)) - ((cA : ℝ) - (tPt 3 : ℝ)) := by norm_num [tPt, BA, CA]
  have hc4 : (0 : ℝ) ≤ ((cA : ℝ) - (tPt 3 : ℝ)) - ((cA : ℝ) - (tPt 4 : ℝ)) := by norm_num [tPt, BA, CA]
  have hc5 : (0 : ℝ) ≤ ((cA : ℝ) - (tPt 4 : ℝ)) - ((cA : ℝ) - (CA : ℝ)) := by norm_num [tPt, BA, CA]
  have hc6 : (0 : ℝ) ≤ (cA : ℝ) - (CA : ℝ) := by norm_num [cA, CA]
  linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1,
    mul_le_mul_of_nonneg_left h2 hc2, mul_le_mul_of_nonneg_left h3 hc3,
    mul_le_mul_of_nonneg_left h4 hc4, mul_le_mul_of_nonneg_left h5 hc5,
    mul_le_mul_of_nonneg_left h6 hc6]

def i1BoundQ : ℚ :=
  (568 / 1000) / zA *
    (((List.range 5).map (fun k : ℕ => ((betaA / 5) / betaA ^ 2) * i1SliceQ k)).sum +
     ((List.range 5).map (fun k : ℕ =>
       (1 / (betaA + (k : ℚ) * (alphaA - betaA) / 5) -
        1 / (betaA + ((k : ℚ) + 1) * (alphaA - betaA) / 5)) * i1SliceQ (k + 5))).sum)

theorem I1Real_lt : I1Real < (6027 : ℝ) / 1000 := by
  have hle : I1Real ≤ (i1BoundQ : ℝ) := by
    have s := fun k (hk : k < 10) => J1Real_le_slice k hk
    have s0 := s 0 (by omega); have s1 := s 1 (by omega); have s2 := s 2 (by omega)
    have s3 := s 3 (by omega); have s4 := s 4 (by omega); have s5 := s 5 (by omega)
    have s6 := s 6 (by omega); have s7 := s 7 (by omega); have s8 := s 8 (by omega)
    have s9 := s 9 (by omega)
    norm_num [i1T, i1tN, alphaA, betaA, zA, AA] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    unfold I1Real i1BoundQ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.range_succ,
      List.map_nil, List.map_append, List.map_cons, List.sum_nil,
      List.sum_append, List.sum_cons, add_zero]
    push_cast; norm_num [alphaA, betaA, zA, AA]; linarith
  have hq : i1BoundQ < 6027 / 1000 := by
    norm_num [i1BoundQ, i1SliceQ, TBoundQ, i1Certs, List.range_succ, List.range_zero,
      List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      m1A, cA, b2A, BA, CA, AA, rA, alphaA, betaA, zA, tPt]
  exact hle.trans_lt (by have := Rat.cast_lt (K := ℝ).mpr hq; push_cast at this; exact this)

end ChenPos
