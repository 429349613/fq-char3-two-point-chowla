import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P5` rows `[272, 303]` (Author: nap) -/

namespace ChenPosV2

private def rowsP5C1 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 272]),
  (0, [RowBlock.del 273]),
  (0, [RowBlock.del 274]),
  (0, [RowBlock.del 275]),
  (0, [RowBlock.del 276]),
  (0, [RowBlock.del 277]),
  (0, [RowBlock.del 278]),
  (0, [RowBlock.del 279]),
  (0, [RowBlock.del 280]),
  (0, [RowBlock.del 281]),
  (0, [RowBlock.del 282]),
  (0, [RowBlock.del 283]),
  (0, [RowBlock.del 284]),
  (0, [RowBlock.del 285]),
  (0, [RowBlock.del 286]),
  (0, [RowBlock.del 287]),
  (0, [RowBlock.del 288]),
  (0, [RowBlock.del 289]),
  (0, [RowBlock.del 290]),
  (0, [RowBlock.del 291]),
  (0, [RowBlock.del 292]),
  (0, [RowBlock.del 293]),
  (0, [RowBlock.del 294]),
  (0, [RowBlock.del 295]),
  (0, [RowBlock.del 296]),
  (0, [RowBlock.del 297]),
  (0, [RowBlock.del 298]),
  (0, [RowBlock.del 299]),
  (0, [RowBlock.del 300]),
  (0, [RowBlock.del 301]),
  (0, [RowBlock.del 302]),
  (0, [RowBlock.del 303])
]

private theorem chkP5C1 : checkChunk (some 5) 482 272 303 0 rowsP5C1 = true := by
  decide

theorem midP5C1_le : rangeSumQ (some 5) 482 272 303 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 5) (fun _ h => by injection h with hp; subst hp; decide) 482 272 303 0 (by decide) rowsP5C1 chkP5C1

end ChenPosV2
