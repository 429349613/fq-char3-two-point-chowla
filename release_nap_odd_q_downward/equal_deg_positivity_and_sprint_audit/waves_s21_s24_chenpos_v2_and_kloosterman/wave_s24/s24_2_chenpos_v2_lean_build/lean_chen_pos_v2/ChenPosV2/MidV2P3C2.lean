import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P3` rows `[304, 335]` (Author: nap) -/

namespace ChenPosV2

private def rowsP3C2 : List (ℕ × List RowBlock) := [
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
  (0, [RowBlock.del 332]),
  (0, [RowBlock.del 333]),
  (0, [RowBlock.del 334]),
  (0, [RowBlock.del 335])
]

private theorem chkP3C2 : checkChunk (some 3) 492 304 335 0 rowsP3C2 = true := by
  decide

theorem midP3C2_le : rangeSumQ (some 3) 492 304 335 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 3) (fun _ h => by injection h with hp; subst hp; decide) 492 304 335 0 (by decide) rowsP3C2 chkP3C2

end ChenPosV2
