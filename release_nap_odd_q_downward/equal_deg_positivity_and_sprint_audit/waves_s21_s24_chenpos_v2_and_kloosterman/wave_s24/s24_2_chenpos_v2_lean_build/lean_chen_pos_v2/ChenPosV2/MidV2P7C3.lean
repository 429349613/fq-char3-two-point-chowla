import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P7` rows `[336, 367]` (Author: nap) -/

namespace ChenPosV2

private def rowsP7C3 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 324, RowBlock.del 336]),
  (0, [RowBlock.del 322, RowBlock.del 337]),
  (0, [RowBlock.del 320, RowBlock.del 338]),
  (0, [RowBlock.del 318, RowBlock.del 339]),
  (0, [RowBlock.del 316, RowBlock.del 340]),
  (0, [RowBlock.del 314, RowBlock.del 341]),
  (0, [RowBlock.del 312, RowBlock.del 342]),
  (0, [RowBlock.del 310, RowBlock.del 343]),
  (0, [RowBlock.del 308, RowBlock.del 344]),
  (0, [RowBlock.del 306, RowBlock.del 345]),
  (0, [RowBlock.del 304, RowBlock.del 346]),
  (0, [RowBlock.del 302, RowBlock.del 347]),
  (0, [RowBlock.del 300, RowBlock.del 348]),
  (0, [RowBlock.del 298, RowBlock.del 349]),
  (0, [RowBlock.del 296, RowBlock.del 350]),
  (0, [RowBlock.del 294, RowBlock.del 351]),
  (0, [RowBlock.del 292, RowBlock.del 336, RowBlock.del 352]),
  (0, [RowBlock.del 290, RowBlock.del 337, RowBlock.del 353]),
  (0, [RowBlock.del 288, RowBlock.del 337, RowBlock.del 354]),
  (0, [RowBlock.del 286, RowBlock.del 337, RowBlock.del 355]),
  (0, [RowBlock.del 284, RowBlock.del 337, RowBlock.del 356]),
  (0, [RowBlock.del 282, RowBlock.del 338, RowBlock.del 357]),
  (0, [RowBlock.del 280, RowBlock.del 338, RowBlock.del 358]),
  (0, [RowBlock.del 278, RowBlock.del 338, RowBlock.del 359]),
  (0, [RowBlock.del 276, RowBlock.del 338, RowBlock.del 360]),
  (0, [RowBlock.del 274, RowBlock.del 339, RowBlock.del 361]),
  (0, [RowBlock.del 272, RowBlock.del 339, RowBlock.del 362]),
  (0, [RowBlock.del 270, RowBlock.del 339, RowBlock.del 363]),
  (0, [RowBlock.del 268, RowBlock.del 339, RowBlock.del 364]),
  (0, [RowBlock.del 266, RowBlock.del 340, RowBlock.del 365]),
  (0, [RowBlock.del 264, RowBlock.del 340, RowBlock.del 366]),
  (0, [RowBlock.del 262, RowBlock.del 340, RowBlock.del 367])
]

private theorem chkP7C3 : checkChunk (some 7) 476 336 367 0 rowsP7C3 = true := by
  decide

theorem midP7C3_le : rangeSumQ (some 7) 476 336 367 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 7) (fun _ h => by injection h with hp; subst hp; decide) 476 336 367 0 (by decide) rowsP7C3 chkP7C3

end ChenPosV2
