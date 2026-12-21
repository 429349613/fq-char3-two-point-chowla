import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P3` rows `[400, 431]` (Author: nap) -/

namespace ChenPosV2

private def rowsP3C5 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 400]),
  (0, [RowBlock.del 401]),
  (0, [RowBlock.del 402]),
  (0, [RowBlock.del 403]),
  (0, [RowBlock.del 404]),
  (0, [RowBlock.del 405]),
  (0, [RowBlock.del 406]),
  (0, [RowBlock.del 407]),
  (0, [RowBlock.del 408]),
  (0, [RowBlock.del 409]),
  (0, [RowBlock.del 410]),
  (0, [RowBlock.del 411]),
  (0, [RowBlock.del 412]),
  (0, [RowBlock.del 352, RowBlock.del 413]),
  (0, [RowBlock.del 352, RowBlock.del 414]),
  (0, [RowBlock.del 352, RowBlock.del 415]),
  (0, [RowBlock.del 352, RowBlock.del 416]),
  (0, [RowBlock.del 353, RowBlock.del 417]),
  (0, [RowBlock.del 353, RowBlock.del 418]),
  (0, [RowBlock.del 353, RowBlock.del 419]),
  (0, [RowBlock.del 353, RowBlock.del 420]),
  (0, [RowBlock.del 354, RowBlock.del 421]),
  (0, [RowBlock.del 354, RowBlock.del 422]),
  (0, [RowBlock.del 354, RowBlock.del 423]),
  (0, [RowBlock.del 354, RowBlock.del 424]),
  (0, [RowBlock.del 355, RowBlock.del 425]),
  (0, [RowBlock.del 355, RowBlock.del 426]),
  (0, [RowBlock.del 355, RowBlock.del 427]),
  (0, [RowBlock.del 355, RowBlock.del 428]),
  (0, [RowBlock.del 356, RowBlock.del 429]),
  (0, [RowBlock.del 356, RowBlock.del 430]),
  (0, [RowBlock.del 356, RowBlock.del 431])
]

private theorem chkP3C5 : checkChunk (some 3) 492 400 431 0 rowsP3C5 = true := by
  decide

theorem midP3C5_le : rangeSumQ (some 3) 492 400 431 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 3) (fun _ h => by injection h with hp; subst hp; decide) 492 400 431 0 (by decide) rowsP3C5 chkP3C5

end ChenPosV2
