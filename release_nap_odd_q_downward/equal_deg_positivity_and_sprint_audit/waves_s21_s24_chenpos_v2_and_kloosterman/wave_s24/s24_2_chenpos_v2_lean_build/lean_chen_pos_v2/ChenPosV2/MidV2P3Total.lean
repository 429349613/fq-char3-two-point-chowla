import ChenPosV2.MidV2P3C0
import ChenPosV2.MidV2P3C1
import ChenPosV2.MidV2P3C2
import ChenPosV2.MidV2P3C3
import ChenPosV2.MidV2P3C4
import ChenPosV2.MidV2P3C5
import ChenPosV2.MidV2P3C6
import ChenPosV2.MidV2P3C7
import ChenPosV2.MidV2P3C8
import ChenPosV2.MidV2P3C9
import ChenPosV2.MidV2P3C10
import ChenPosV2.MidV2P3C11

/-! # `M × M` V2 Total Bound `P3` (`1756` retained, `7959` L6674-deleted) (Author: nap) -/

namespace ChenPosV2

theorem midSumQ_P3_le : midSumQ (some 3) 492 ≤ (28660730342 : ℚ) / mmScale := by
  unfold midSumQ
  rw [rangeSumQ_split (b := 493) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 485) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 479) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 473) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 464) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 432) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 400) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 368) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 336) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 304) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 272) (by decide) (by decide) (by decide)]
  have h0 := midP3C0_le
  have h1 := midP3C1_le
  have h2 := midP3C2_le
  have h3 := midP3C3_le
  have h4 := midP3C4_le
  have h5 := midP3C5_le
  have h6 := midP3C6_le
  have h7 := midP3C7_le
  have h8 := midP3C8_le
  have h9 := midP3C9_le
  have h10 := midP3C10_le
  have h11 := midP3C11_le
  norm_num [mmScale] at *
  linarith

theorem midSumQ_P3_lt : midSumQ (some 3) 492 < (28661 : ℚ) / 1000000 := by
  have h := midSumQ_P3_le
  have hq : (28660730342 : ℚ) / mmScale < (28661 : ℚ) / 1000000 := by norm_num [mmScale]
  linarith

end ChenPosV2
