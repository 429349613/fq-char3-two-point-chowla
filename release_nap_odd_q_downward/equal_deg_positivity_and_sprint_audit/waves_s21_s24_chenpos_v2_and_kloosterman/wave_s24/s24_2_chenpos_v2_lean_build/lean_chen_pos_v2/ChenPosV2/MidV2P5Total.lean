import ChenPosV2.MidV2P5C0
import ChenPosV2.MidV2P5C1
import ChenPosV2.MidV2P5C2
import ChenPosV2.MidV2P5C3
import ChenPosV2.MidV2P5C4
import ChenPosV2.MidV2P5C5
import ChenPosV2.MidV2P5C6
import ChenPosV2.MidV2P5C7
import ChenPosV2.MidV2P5C8
import ChenPosV2.MidV2P5C9
import ChenPosV2.MidV2P5C10
import ChenPosV2.MidV2P5C11
import ChenPosV2.MidV2P5C12
import ChenPosV2.MidV2P5C13
import ChenPosV2.MidV2P5C14
import ChenPosV2.MidV2P5C15
import ChenPosV2.MidV2P5C16

/-! # `M × M` V2 Total Bound `P5` (`4058` retained, `14265` L6674-deleted) (Author: nap) -/

namespace ChenPosV2

theorem midSumQ_P5_le : midSumQ (some 5) 482 ≤ (59093377350 : ℚ) / mmScale := by
  unfold midSumQ
  rw [rangeSumQ_split (b := 493) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 485) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 479) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 474) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 469) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 465) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 460) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 455) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 449) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 442) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 432) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 400) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 368) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 336) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 304) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 272) (by decide) (by decide) (by decide)]
  have h0 := midP5C0_le
  have h1 := midP5C1_le
  have h2 := midP5C2_le
  have h3 := midP5C3_le
  have h4 := midP5C4_le
  have h5 := midP5C5_le
  have h6 := midP5C6_le
  have h7 := midP5C7_le
  have h8 := midP5C8_le
  have h9 := midP5C9_le
  have h10 := midP5C10_le
  have h11 := midP5C11_le
  have h12 := midP5C12_le
  have h13 := midP5C13_le
  have h14 := midP5C14_le
  have h15 := midP5C15_le
  have h16 := midP5C16_le
  norm_num [mmScale] at *
  linarith

theorem midSumQ_P5_lt : midSumQ (some 5) 482 < (59094 : ℚ) / 1000000 := by
  have h := midSumQ_P5_le
  have hq : (59093377350 : ℚ) / mmScale < (59094 : ℚ) / 1000000 := by norm_num [mmScale]
  linarith

end ChenPosV2
