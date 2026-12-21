import ChenPosV2.MidV2AllOddC0
import ChenPosV2.MidV2AllOddC1
import ChenPosV2.MidV2AllOddC2
import ChenPosV2.MidV2AllOddC3
import ChenPosV2.MidV2AllOddC4
import ChenPosV2.MidV2AllOddC5
import ChenPosV2.MidV2AllOddC6
import ChenPosV2.MidV2AllOddC7
import ChenPosV2.MidV2AllOddC8
import ChenPosV2.MidV2AllOddC9
import ChenPosV2.MidV2AllOddC10
import ChenPosV2.MidV2AllOddC11
import ChenPosV2.MidV2AllOddC12
import ChenPosV2.MidV2AllOddC13
import ChenPosV2.MidV2AllOddC14
import ChenPosV2.MidV2AllOddC15
import ChenPosV2.MidV2AllOddC16
import ChenPosV2.MidV2AllOddC17
import ChenPosV2.MidV2AllOddC18
import ChenPosV2.MidV2AllOddC19
import ChenPosV2.MidV2AllOddC20
import ChenPosV2.MidV2AllOddC21
import ChenPosV2.MidV2AllOddC22
import ChenPosV2.MidV2AllOddC23
import ChenPosV2.MidV2AllOddC24
import ChenPosV2.MidV2AllOddC25
import ChenPosV2.MidV2AllOddC26

/-! # `M × M` V2 Total Bound `AllOdd` (`8800` retained, `16097` L6674-deleted) (Author: nap) -/

namespace ChenPosV2

theorem midSumQ_AllOdd_le : midSumQ none 460 ≤ (102783893924 : ℚ) / mmScale := by
  unfold midSumQ
  rw [rangeSumQ_split (b := 489) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 482) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 476) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 471) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 467) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 463) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 459) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 455) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 451) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 447) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 443) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 439) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 434) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 429) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 424) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 419) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 413) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 407) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 400) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 392) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 383) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 373) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 360) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 336) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 304) (by decide) (by decide) (by decide)]
  rw [rangeSumQ_split (b := 272) (by decide) (by decide) (by decide)]
  have h0 := midAllOddC0_le
  have h1 := midAllOddC1_le
  have h2 := midAllOddC2_le
  have h3 := midAllOddC3_le
  have h4 := midAllOddC4_le
  have h5 := midAllOddC5_le
  have h6 := midAllOddC6_le
  have h7 := midAllOddC7_le
  have h8 := midAllOddC8_le
  have h9 := midAllOddC9_le
  have h10 := midAllOddC10_le
  have h11 := midAllOddC11_le
  have h12 := midAllOddC12_le
  have h13 := midAllOddC13_le
  have h14 := midAllOddC14_le
  have h15 := midAllOddC15_le
  have h16 := midAllOddC16_le
  have h17 := midAllOddC17_le
  have h18 := midAllOddC18_le
  have h19 := midAllOddC19_le
  have h20 := midAllOddC20_le
  have h21 := midAllOddC21_le
  have h22 := midAllOddC22_le
  have h23 := midAllOddC23_le
  have h24 := midAllOddC24_le
  have h25 := midAllOddC25_le
  have h26 := midAllOddC26_le
  norm_num [mmScale] at *
  linarith

theorem midSumQ_AllOdd_lt : midSumQ none 460 < (102784 : ℚ) / 1000000 := by
  have h := midSumQ_AllOdd_le
  have hq : (102783893924 : ℚ) / mmScale < (102784 : ℚ) / 1000000 := by norm_num [mmScale]
  linarith

end ChenPosV2
