import ChenPos.MidRectSound

/-!
# Chen §19.3 Middle-Square Group 3 (i ∈ [34, 38], Author: nap)
All active pairs (i, j) with 8i + 5j ≤ 600 (65 pairs, 56 retained).
Certified via kernel decide on exact ℕ arithmetic (zero 
ative_decide).
-/

namespace ChenPos

/-- Certified (i, j, ceil(rectTerm(i,j) · 10⁹)) table for i ∈ [34, 38]. -/
def midGroup3Data : List (ℕ × ℕ × ℕ) := [
  (34, 24, 0), (34, 25, 0), (34, 26, 0), (34, 27, 0),
  (34, 28, 0), (34, 29, 1230180), (34, 30, 1237812), (34, 31, 1248597),
  (34, 32, 1262576), (34, 33, 1279793), (34, 34, 1300270), (35, 24, 0),
  (35, 25, 0), (35, 26, 0), (35, 27, 1179787), (35, 28, 1087123),
  (35, 29, 1091117), (35, 30, 1097885), (35, 31, 1107451), (35, 32, 1119850),
  (35, 33, 1135121), (35, 34, 1153283), (35, 35, 1251303), (36, 24, 0),
  (36, 25, 1229581), (36, 26, 1128361), (36, 27, 1037775), (36, 28, 956266),
  (36, 29, 959779), (36, 30, 965733), (36, 31, 974147), (36, 32, 985053),
  (36, 33, 998486), (36, 34, 1037705), (36, 35, 1132131), (36, 36, 1243903),
  (37, 24, 1169429), (37, 25, 1070418), (37, 26, 982300), (37, 27, 903440),
  (37, 28, 832482), (37, 29, 835540), (37, 30, 840723), (37, 31, 848048),
  (37, 32, 857543), (37, 33, 869237), (37, 34, 928473), (37, 35, 1012960),
  (37, 36, 1112966), (37, 37, 1231987), (38, 24, 1004695), (38, 25, 919632),
  (38, 26, 843927), (38, 27, 776176), (38, 28, 715213), (38, 29, 717840),
  (38, 30, 722293), (38, 31, 728586), (38, 32, 736744), (38, 33, 755919),
  (38, 34, 819241), (38, 35, 893788), (38, 36, 982029), (38, 37, 1087047),
  (38, 38, 1212618)
]

theorem midGroup3_complete :
    midGroup3Data.map (fun t => (t.1, t.2.1)) = activePairs 34 38 := by
  decide

theorem midGroup3_safe_and_bound :
    checkEntries midGroup3Data = true := by
  decide

theorem midGroup3_retained_count :
    countRetained 34 38 = 56 := by
  decide

theorem midGroup3_sum_le :
    sumU midGroup3Data ≤ 56900000 := by
  decide

theorem midGroup3_exact_le :
    groupSumQ 34 38 ≤ 569 / 10000 := by
  have h1 := groupSumQ_le_of_check (lo := 34) (hi := 38) midGroup3Data
    midGroup3_complete midGroup3_safe_and_bound
  have h2 : (sumU midGroup3Data : ℚ) / 1000000000 ≤ 569 / 10000 := by
    have hs : (sumU midGroup3Data : ℚ) ≤ 56900000 := by
      exact_mod_cast midGroup3_sum_le
    linarith
  exact h1.trans h2

end ChenPos
