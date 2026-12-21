import ChenPos.MidRectSound

/-!
# Chen §19.3 Middle-Square Group 1 (i ∈ [24, 28], Author: nap)
All active pairs (i, j) with 8i + 5j ≤ 600 (15 pairs, 0 retained).
Certified via kernel decide on exact ℕ arithmetic (zero 
ative_decide).
-/

namespace ChenPos

/-- Certified (i, j, ceil(rectTerm(i,j) · 10⁹)) table for i ∈ [24, 28]. -/
def midGroup1Data : List (ℕ × ℕ × ℕ) := [
  (24, 24, 0), (25, 24, 0), (25, 25, 0), (26, 24, 0),
  (26, 25, 0), (26, 26, 0), (27, 24, 0), (27, 25, 0),
  (27, 26, 0), (27, 27, 0), (28, 24, 0), (28, 25, 0),
  (28, 26, 0), (28, 27, 0), (28, 28, 0)
]

theorem midGroup1_complete :
    midGroup1Data.map (fun t => (t.1, t.2.1)) = activePairs 24 28 := by
  decide

theorem midGroup1_safe_and_bound :
    checkEntries midGroup1Data = true := by
  decide

theorem midGroup1_retained_count :
    countRetained 24 28 = 0 := by
  decide

theorem midGroup1_sum_le :
    sumU midGroup1Data ≤ 0 := by
  decide

theorem midGroup1_exact_le :
    groupSumQ 24 28 ≤ 0 := by
  have h1 := groupSumQ_le_of_check (lo := 24) (hi := 28) midGroup1Data
    midGroup1_complete midGroup1_safe_and_bound
  have h2 : (sumU midGroup1Data : ℚ) / 1000000000 ≤ 0 := by
    have hs : (sumU midGroup1Data : ℚ) ≤ 0 := by
      exact_mod_cast midGroup1_sum_le
    linarith
  exact h1.trans h2

end ChenPos
