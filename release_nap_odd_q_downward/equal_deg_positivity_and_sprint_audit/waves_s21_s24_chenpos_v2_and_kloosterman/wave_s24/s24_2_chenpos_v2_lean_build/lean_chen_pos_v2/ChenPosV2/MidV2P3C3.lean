import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P3` rows `[336, 367]` (Author: nap) -/

namespace ChenPosV2

private def rowsP3C3 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 336]),
  (0, [RowBlock.del 337]),
  (0, [RowBlock.del 338]),
  (0, [RowBlock.del 339]),
  (0, [RowBlock.del 340]),
  (0, [RowBlock.del 341]),
  (0, [RowBlock.del 342]),
  (0, [RowBlock.del 343]),
  (0, [RowBlock.del 344]),
  (0, [RowBlock.del 345]),
  (0, [RowBlock.del 346]),
  (0, [RowBlock.del 347]),
  (0, [RowBlock.del 348]),
  (0, [RowBlock.del 349]),
  (0, [RowBlock.del 350]),
  (0, [RowBlock.del 351]),
  (0, [RowBlock.del 352]),
  (0, [RowBlock.del 353]),
  (0, [RowBlock.del 354]),
  (0, [RowBlock.del 355]),
  (0, [RowBlock.del 356]),
  (0, [RowBlock.del 357]),
  (0, [RowBlock.del 358]),
  (0, [RowBlock.del 359]),
  (0, [RowBlock.del 360]),
  (0, [RowBlock.del 361]),
  (0, [RowBlock.del 362]),
  (0, [RowBlock.del 363]),
  (0, [RowBlock.del 364]),
  (0, [RowBlock.del 365]),
  (0, [RowBlock.del 366]),
  (0, [RowBlock.del 367])
]

private theorem chkP3C3 : checkChunk (some 3) 492 336 367 0 rowsP3C3 = true := by
  decide

theorem midP3C3_le : rangeSumQ (some 3) 492 336 367 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 3) (fun _ h => by injection h with hp; subst hp; decide) 492 336 367 0 (by decide) rowsP3C3 chkP3C3

end ChenPosV2
