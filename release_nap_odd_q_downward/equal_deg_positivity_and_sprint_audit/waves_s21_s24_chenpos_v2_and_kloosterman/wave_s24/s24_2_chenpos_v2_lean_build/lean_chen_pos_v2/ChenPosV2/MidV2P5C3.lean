import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P5` rows `[336, 367]` (Author: nap) -/

namespace ChenPosV2

private def rowsP5C3 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 336]),
  (0, [RowBlock.del 337]),
  (0, [RowBlock.del 338]),
  (0, [RowBlock.del 339]),
  (0, [RowBlock.del 340]),
  (0, [RowBlock.del 341]),
  (0, [RowBlock.del 342]),
  (0, [RowBlock.del 334, RowBlock.del 343]),
  (0, [RowBlock.del 334, RowBlock.del 344]),
  (0, [RowBlock.del 335, RowBlock.del 345]),
  (0, [RowBlock.del 335, RowBlock.del 346]),
  (0, [RowBlock.del 335, RowBlock.del 347]),
  (0, [RowBlock.del 335, RowBlock.del 348]),
  (0, [RowBlock.del 336, RowBlock.del 349]),
  (0, [RowBlock.del 336, RowBlock.del 350]),
  (0, [RowBlock.del 336, RowBlock.del 351]),
  (0, [RowBlock.del 336, RowBlock.del 352]),
  (0, [RowBlock.del 337, RowBlock.del 353]),
  (0, [RowBlock.del 337, RowBlock.del 354]),
  (0, [RowBlock.del 337, RowBlock.del 355]),
  (0, [RowBlock.del 337, RowBlock.del 356]),
  (0, [RowBlock.del 338, RowBlock.del 357]),
  (0, [RowBlock.del 338, RowBlock.del 358]),
  (0, [RowBlock.del 338, RowBlock.del 359]),
  (0, [RowBlock.del 338, RowBlock.del 360]),
  (0, [RowBlock.del 339, RowBlock.del 361]),
  (0, [RowBlock.del 339, RowBlock.del 362]),
  (0, [RowBlock.del 339, RowBlock.del 363]),
  (0, [RowBlock.del 339, RowBlock.del 364]),
  (0, [RowBlock.del 340, RowBlock.del 365]),
  (0, [RowBlock.del 340, RowBlock.del 366]),
  (0, [RowBlock.del 340, RowBlock.del 367])
]

private theorem chkP5C3 : checkChunk (some 5) 482 336 367 0 rowsP5C3 = true := by
  decide

theorem midP5C3_le : rangeSumQ (some 5) 482 336 367 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 5) (fun _ h => by injection h with hp; subst hp; decide) 482 336 367 0 (by decide) rowsP5C3 chkP5C3

end ChenPosV2
