import ChenPosV2.MidV2P7C0
import ChenPosV2.MidV2P7C1
import ChenPosV2.MidV2P7C2
import ChenPosV2.MidV2P7C3
import ChenPosV2.MidV2P7C4
import ChenPosV2.MidV2P7C5
import ChenPosV2.MidV2P7C6
import ChenPosV2.MidV2P7C7
import ChenPosV2.MidV2P7C8
import ChenPosV2.MidV2P7C9
import ChenPosV2.MidV2P7C10
import ChenPosV2.MidV2P7C11
import ChenPosV2.MidV2P7C12
import ChenPosV2.MidV2P7C13
import ChenPosV2.MidV2P7C14
import ChenPosV2.MidV2P7C15
import ChenPosV2.MidV2P7C16
import ChenPosV2.MidV2P7C17
import ChenPosV2.MidV2P7C18
import ChenPosV2.MidV2P7C19

/-! # `M × M` V2 Total Bound `P7` (`5231` retained, `16010` L6674-deleted) (Author: nap) -/

namespace ChenPosV2

theorem midSumQ_P7_le : midSumQ (some 7) 476 ≤ (70739934082 : ℚ) / mmScale := by
  unfold midSumQ
  rw [rangeSumQ_split (b := 494) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 486) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 480) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 475) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 470) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 466) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 462) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 458) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 453) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 448) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 442) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 435) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 427) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 417) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 400) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 368) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 336) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 304) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 272) (by decide) (by decide) (by decide)]
  have h0 := midP7C0_le
  have h1 := midP7C1_le
  have h2 := midP7C2_le
  have h3 := midP7C3_le
  have h4 := midP7C4_le
  have h5 := midP7C5_le
  have h6 := midP7C6_le
  have h7 := midP7C7_le
  have h8 := midP7C8_le
  have h9 := midP7C9_le
  have h10 := midP7C10_le
  have h11 := midP7C11_le
  have h12 := midP7C12_le
  have h13 := midP7C13_le
  have h14 := midP7C14_le
  have h15 := midP7C15_le
  have h16 := midP7C16_le
  have h17 := midP7C17_le
  have h18 := midP7C18_le
  have h19 := midP7C19_le
  norm_num [mmScale] at *
  linarith

theorem midSumQ_P7_lt : midSumQ (some 7) 476 < (70740 : ℚ) / 1000000 := by
  have h := midSumQ_P7_le
  have hq : (70739934082 : ℚ) / mmScale < (70740 : ℚ) / 1000000 := by norm_num [mmScale]
  linarith

end ChenPosV2
