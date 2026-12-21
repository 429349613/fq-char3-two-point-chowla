import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P7` rows `[368, 399]` (Author: nap) -/

namespace ChenPosV2

private def rowsP7C4 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 260, RowBlock.del 340, RowBlock.del 368]),
  (0, [RowBlock.del 258, RowBlock.del 341, RowBlock.del 369]),
  (0, [RowBlock.del 256, RowBlock.del 341, RowBlock.del 370]),
  (0, [RowBlock.del 254, RowBlock.del 341, RowBlock.del 371]),
  (0, [RowBlock.del 341, RowBlock.del 372]),
  (0, [RowBlock.del 342, RowBlock.del 373]),
  (0, [RowBlock.del 342, RowBlock.del 374]),
  (0, [RowBlock.del 342, RowBlock.del 375]),
  (0, [RowBlock.del 342, RowBlock.del 376]),
  (0, [RowBlock.del 343, RowBlock.del 377]),
  (0, [RowBlock.del 343, RowBlock.del 378]),
  (0, [RowBlock.del 343, RowBlock.del 379]),
  (0, [RowBlock.del 343, RowBlock.del 380]),
  (0, [RowBlock.del 344, RowBlock.del 381]),
  (0, [RowBlock.del 344, RowBlock.del 382]),
  (0, [RowBlock.del 344, RowBlock.del 383]),
  (0, [RowBlock.del 344, RowBlock.del 384]),
  (0, [RowBlock.del 345, RowBlock.del 385]),
  (0, [RowBlock.del 345, RowBlock.del 386]),
  (0, [RowBlock.del 345, RowBlock.del 387]),
  (0, [RowBlock.del 345, RowBlock.del 388]),
  (0, [RowBlock.del 346, RowBlock.del 389]),
  (9826730, [RowBlock.del 346, RowBlock.rets [9826730], RowBlock.del 390]),
  (19512555, [RowBlock.del 346, RowBlock.rets [9711797, 9800758], RowBlock.del 391]),
  (38921229, [RowBlock.del 346, RowBlock.rets [9596865, 9684773, 9774252, 9865339], RowBlock.del 392]),
  (38811985, [RowBlock.del 347, RowBlock.rets [9568787, 9657195, 9747191, 9838812], RowBlock.del 393]),
  (58058783, [RowBlock.del 347, RowBlock.rets [9452802, 9540138, 9629044, 9719554, 9811706, 9905539], RowBlock.del 394]),
  (67224782, [RowBlock.del 347, RowBlock.rets [9336817, 9423081, 9510896, 9600295, 9691317, 9783998, 9878378], RowBlock.del 395]),
  (76240283, [RowBlock.del 347, RowBlock.rets [9220832, 9306025, 9392748, 9481037, 9570928, 9662458, 9755665, 9850590], RowBlock.del 396]),
  (85917980, [RowBlock.del 348, RowBlock.rets [9188968, 9274600, 9361779, 9450539, 9540918, 9632953, 9726683, 9822149, 9919391], RowBlock.del 397]),
  (94842335, [RowBlock.del 348, RowBlock.rets [9071911, 9156452, 9242520, 9330150, 9419377, 9510240, 9602776, 9711819, 9835520, 9961570], RowBlock.del 398]),
  (114326782, [RowBlock.del 348, RowBlock.rets [8954854, 9038305, 9123262, 9211419, 9325930, 9442565, 9561377, 9682418, 9805744, 9931413, 10059482, 10190013], RowBlock.del 399])
]

private theorem chkP7C4 : checkChunk (some 7) 476 368 399 603683444 rowsP7C4 = true := by
  decide

theorem midP7C4_le : rangeSumQ (some 7) 476 368 399 ≤ (603683444 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 7) (fun _ h => by injection h with hp; subst hp; decide) 476 368 399 603683444 (by decide) rowsP7C4 chkP7C4

end ChenPosV2
