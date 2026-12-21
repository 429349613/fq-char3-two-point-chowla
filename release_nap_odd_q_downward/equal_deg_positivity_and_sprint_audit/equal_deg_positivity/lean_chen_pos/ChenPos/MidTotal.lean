import ChenPos.MidRectSound
import ChenPos.MidGroup1
import ChenPos.MidGroup2
import ChenPos.MidGroup3
import ChenPos.MidGroup4
import ChenPos.MidGroup5

/-!
# Chen §19.3 Middle-Square Total Certification (Author: nap)
Aggregates all 5 groups (`i ∈ [24, 48]`, `24 ≤ j ≤ i`):
- `317` active pairs (`8i + 5j ≤ 600`), `8` Rule-4 pairs (`8i + 5j ≥ 601`), `257` retained.
- Every active pair satisfies all `rectSafeQ` inequalities.
- Every Rule-4 pair satisfies `8a + 5l ≥ 60001/10000 > 6`.
- `midTotalQ = ∑ groupSumQ ≤ 2501/10000 < 251/1000`.
-/

namespace ChenPos

/-- Exact sum of all 5 §19.3 middle-square group contributions. -/
def midTotalQ : ℚ :=
  groupSumQ 24 28 + groupSumQ 29 33 + groupSumQ 34 38 + groupSumQ 39 43 + groupSumQ 44 48

theorem mid_retained_total_eq_257 :
    countRetained 24 28 + countRetained 29 33 + countRetained 34 38 +
      countRetained 39 43 + countRetained 44 48 = 257 := by
  rw [midGroup1_retained_count, midGroup2_retained_count, midGroup3_retained_count,
      midGroup4_retained_count, midGroup5_retained_count]

theorem mid_active_total_eq_317 :
    (activePairs 24 28).length + (activePairs 29 33).length + (activePairs 34 38).length +
      (activePairs 39 43).length + (activePairs 44 48).length = 317 := by
  decide

theorem mid_rule4_pairs_check :
    let r4 := ((List.range 25).flatMap fun d =>
      let i := 24 + d
      (List.range (i + 1 - 24)).filterMap fun k =>
        let j := 24 + k
        if 8 * i + 5 * j > 600 then some (i, j) else none)
    r4.length = 8 ∧ r4.all (fun p => decide (60001 ≤ 800 * p.1 + 500 * p.2)) = true := by
  decide

theorem mid_all_active_safe :
    ∀ p ∈ (activePairs 24 28 ++ activePairs 29 33 ++ activePairs 34 38 ++
      activePairs 39 43 ++ activePairs 44 48), rectSafeQ p.1 p.2 := by
  intro p hp
  have hall : (midGroup1Data ++ midGroup2Data ++ midGroup3Data ++
      midGroup4Data ++ midGroup5Data).all checkEntry = true := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨midGroup1_safe_and_bound, midGroup2_safe_and_bound⟩,
      midGroup3_safe_and_bound⟩, midGroup4_safe_and_bound⟩, midGroup5_safe_and_bound⟩
  have hmap : (midGroup1Data ++ midGroup2Data ++ midGroup3Data ++
      midGroup4Data ++ midGroup5Data).map (fun t => (t.1, t.2.1)) =
      activePairs 24 28 ++ activePairs 29 33 ++ activePairs 34 38 ++
      activePairs 39 43 ++ activePairs 44 48 := by
    simp only [List.map_append, midGroup1_complete, midGroup2_complete,
      midGroup3_complete, midGroup4_complete, midGroup5_complete]
  rw [← hmap, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact rectSafeQ_of_check t ((List.all_eq_true.mp hall) t ht)

theorem midTotalQ_le_2501 : midTotalQ ≤ 2501 / 10000 := by
  unfold midTotalQ
  linarith [midGroup1_exact_le, midGroup2_exact_le, midGroup3_exact_le,
            midGroup4_exact_le, midGroup5_exact_le]

/-- Final §19.3 upper bound: total middle-square contribution `< 251/1000`. -/
theorem midTotalQ_lt : midTotalQ < 251 / 1000 := by
  linarith [midTotalQ_le_2501]

end ChenPos
