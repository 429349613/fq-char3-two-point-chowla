import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `AllOdd` rows `[304, 335]` (Author: nap) -/

namespace ChenPosV2

private def rowsAllOddC2 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 304]),
  (0, [RowBlock.del 305]),
  (0, [RowBlock.del 306]),
  (0, [RowBlock.del 307]),
  (0, [RowBlock.del 308]),
  (0, [RowBlock.del 309]),
  (0, [RowBlock.del 310]),
  (0, [RowBlock.del 311]),
  (0, [RowBlock.del 312]),
  (0, [RowBlock.del 313]),
  (0, [RowBlock.del 314]),
  (0, [RowBlock.del 315]),
  (0, [RowBlock.del 316]),
  (0, [RowBlock.del 317]),
  (0, [RowBlock.del 318]),
  (0, [RowBlock.del 319]),
  (0, [RowBlock.del 320]),
  (0, [RowBlock.del 321]),
  (0, [RowBlock.del 322]),
  (0, [RowBlock.del 323]),
  (0, [RowBlock.del 324]),
  (0, [RowBlock.del 325]),
  (0, [RowBlock.del 326]),
  (0, [RowBlock.del 327]),
  (0, [RowBlock.del 328]),
  (0, [RowBlock.del 329]),
  (0, [RowBlock.del 330]),
  (0, [RowBlock.del 331]),
  (6761420, [RowBlock.del 331, RowBlock.rets [6761420]]),
  (33433898, [RowBlock.del 330, RowBlock.rets [13361587, 13376486, 6695825]]),
  (72713395, [RowBlock.del 328, RowBlock.rets [13187643, 13201821, 13216273, 13231011, 13246008, 6630639]]),
  (84930497, [RowBlock.del 326, RowBlock.rets [13016270, 13029748, 13043510, 13057533], RowBlock.del 332, RowBlock.rets [13101237, 13116339, 6565860]])
]

private theorem chkAllOddC2 : checkChunk none 460 304 335 197839210 rowsAllOddC2 = true := by
  decide

theorem midAllOddC2_le : rangeSumQ none 460 304 335 ≤ (197839210 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk none (fun _ h => by cases h) 460 304 335 197839210 (by decide) rowsAllOddC2 chkAllOddC2

end ChenPosV2
