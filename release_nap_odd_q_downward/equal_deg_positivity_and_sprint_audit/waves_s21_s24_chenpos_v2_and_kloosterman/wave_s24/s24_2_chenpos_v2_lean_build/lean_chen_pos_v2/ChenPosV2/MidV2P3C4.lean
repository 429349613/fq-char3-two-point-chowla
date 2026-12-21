import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P3` rows `[368, 399]` (Author: nap) -/

namespace ChenPosV2

private def rowsP3C4 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 368]),
  (0, [RowBlock.del 369]),
  (0, [RowBlock.del 370]),
  (0, [RowBlock.del 371]),
  (0, [RowBlock.del 372]),
  (0, [RowBlock.del 373]),
  (0, [RowBlock.del 374]),
  (0, [RowBlock.del 375]),
  (0, [RowBlock.del 376]),
  (0, [RowBlock.del 377]),
  (0, [RowBlock.del 378]),
  (0, [RowBlock.del 379]),
  (0, [RowBlock.del 380]),
  (0, [RowBlock.del 381]),
  (0, [RowBlock.del 382]),
  (0, [RowBlock.del 383]),
  (0, [RowBlock.del 384]),
  (0, [RowBlock.del 385]),
  (0, [RowBlock.del 386]),
  (0, [RowBlock.del 387]),
  (0, [RowBlock.del 388]),
  (0, [RowBlock.del 389]),
  (0, [RowBlock.del 390]),
  (0, [RowBlock.del 391]),
  (0, [RowBlock.del 392]),
  (0, [RowBlock.del 393]),
  (0, [RowBlock.del 394]),
  (0, [RowBlock.del 395]),
  (0, [RowBlock.del 396]),
  (0, [RowBlock.del 397]),
  (0, [RowBlock.del 398]),
  (0, [RowBlock.del 399])
]

private theorem chkP3C4 : checkChunk (some 3) 492 368 399 0 rowsP3C4 = true := by
  decide

theorem midP3C4_le : rangeSumQ (some 3) 492 368 399 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 3) (fun _ h => by injection h with hp; subst hp; decide) 492 368 399 0 (by decide) rowsP3C4 chkP3C4

end ChenPosV2
