import ChenPos.MidRectSound

/-!
# Chen §19.3 Middle-Square Group 2 (i ∈ [29, 33], Author: nap)
All active pairs (i, j) with 8i + 5j ≤ 600 (40 pairs, 4 retained).
Certified via kernel decide on exact ℕ arithmetic (zero 
ative_decide).
-/

namespace ChenPos

/-- Certified (i, j, ceil(rectTerm(i,j) · 10⁹)) table for i ∈ [29, 33]. -/
def midGroup2Data : List (ℕ × ℕ × ℕ) := [
  (29, 24, 0), (29, 25, 0), (29, 26, 0), (29, 27, 0),
  (29, 28, 0), (29, 29, 0), (30, 24, 0), (30, 25, 0),
  (30, 26, 0), (30, 27, 0), (30, 28, 0), (30, 29, 0),
  (30, 30, 0), (31, 24, 0), (31, 25, 0), (31, 26, 0),
  (31, 27, 0), (31, 28, 0), (31, 29, 0), (31, 30, 0),
  (31, 31, 0), (32, 24, 0), (32, 25, 0), (32, 26, 0),
  (32, 27, 0), (32, 28, 0), (32, 29, 0), (32, 30, 0),
  (32, 31, 0), (32, 32, 1574789), (33, 24, 0), (33, 25, 0),
  (33, 26, 0), (33, 27, 0), (33, 28, 0), (33, 29, 0),
  (33, 30, 0), (33, 31, 1398297), (33, 32, 1413952), (33, 33, 1433233)
]

theorem midGroup2_complete :
    midGroup2Data.map (fun t => (t.1, t.2.1)) = activePairs 29 33 := by
  decide

theorem midGroup2_safe_and_bound :
    checkEntries midGroup2Data = true := by
  decide

theorem midGroup2_retained_count :
    countRetained 29 33 = 4 := by
  decide

theorem midGroup2_sum_le :
    sumU midGroup2Data ≤ 5900000 := by
  decide

theorem midGroup2_exact_le :
    groupSumQ 29 33 ≤ 59 / 10000 := by
  have h1 := groupSumQ_le_of_check (lo := 29) (hi := 33) midGroup2Data
    midGroup2_complete midGroup2_safe_and_bound
  have h2 : (sumU midGroup2Data : ℚ) / 1000000000 ≤ 59 / 10000 := by
    have hs : (sumU midGroup2Data : ℚ) ≤ 5900000 := by
      exact_mod_cast midGroup2_sum_le
    linarith
  exact h1.trans h2

end ChenPos
