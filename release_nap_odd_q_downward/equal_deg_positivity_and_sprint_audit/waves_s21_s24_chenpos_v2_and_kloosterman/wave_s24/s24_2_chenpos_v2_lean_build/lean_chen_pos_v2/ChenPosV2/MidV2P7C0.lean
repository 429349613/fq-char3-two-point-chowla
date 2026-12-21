import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P7` rows `[240, 271]` (Author: nap) -/

namespace ChenPosV2

private def rowsP7C0 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 240]),
  (0, [RowBlock.del 241]),
  (0, [RowBlock.del 242]),
  (0, [RowBlock.del 243]),
  (0, [RowBlock.del 244]),
  (0, [RowBlock.del 245]),
  (0, [RowBlock.del 246]),
  (0, [RowBlock.del 247]),
  (0, [RowBlock.del 248]),
  (0, [RowBlock.del 249]),
  (0, [RowBlock.del 250]),
  (0, [RowBlock.del 251]),
  (0, [RowBlock.del 252]),
  (0, [RowBlock.del 253]),
  (0, [RowBlock.del 254]),
  (0, [RowBlock.del 255]),
  (0, [RowBlock.del 256]),
  (0, [RowBlock.del 257]),
  (0, [RowBlock.del 258]),
  (0, [RowBlock.del 259]),
  (0, [RowBlock.del 260]),
  (0, [RowBlock.del 261]),
  (0, [RowBlock.del 262]),
  (0, [RowBlock.del 263]),
  (0, [RowBlock.del 264]),
  (0, [RowBlock.del 265]),
  (0, [RowBlock.del 266]),
  (0, [RowBlock.del 267]),
  (0, [RowBlock.del 268]),
  (0, [RowBlock.del 269]),
  (0, [RowBlock.del 270]),
  (0, [RowBlock.del 271])
]

private theorem chkP7C0 : checkChunk (some 7) 476 240 271 0 rowsP7C0 = true := by
  decide

theorem midP7C0_le : rangeSumQ (some 7) 476 240 271 ≤ (0 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 7) (fun _ h => by injection h with hp; subst hp; decide) 476 240 271 0 (by decide) rowsP7C0 chkP7C0

end ChenPosV2
