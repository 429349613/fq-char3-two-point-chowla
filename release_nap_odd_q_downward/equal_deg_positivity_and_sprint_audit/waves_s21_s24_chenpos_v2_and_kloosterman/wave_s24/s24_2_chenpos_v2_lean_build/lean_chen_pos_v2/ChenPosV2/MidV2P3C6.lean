import ChenPosV2.MidRectV2Sound

/-! # `M × M` V2 Chunk `P3` rows `[432, 463]` (Author: nap) -/

namespace ChenPosV2

private def rowsP3C6 : List (ℕ × List RowBlock) := [
  (0, [RowBlock.del 356, RowBlock.del 432]),
  (0, [RowBlock.del 357, RowBlock.del 433]),
  (0, [RowBlock.del 357, RowBlock.del 434]),
  (0, [RowBlock.del 357, RowBlock.del 435]),
  (0, [RowBlock.del 357, RowBlock.del 436]),
  (0, [RowBlock.del 358, RowBlock.del 437]),
  (0, [RowBlock.del 358, RowBlock.del 438]),
  (0, [RowBlock.del 358, RowBlock.del 439]),
  (0, [RowBlock.del 358, RowBlock.del 440]),
  (0, [RowBlock.del 359, RowBlock.del 441]),
  (0, [RowBlock.del 359, RowBlock.del 442]),
  (0, [RowBlock.del 359, RowBlock.del 443]),
  (0, [RowBlock.del 359, RowBlock.del 444]),
  (0, [RowBlock.del 360, RowBlock.del 445]),
  (0, [RowBlock.del 360, RowBlock.del 446]),
  (0, [RowBlock.del 360, RowBlock.del 447]),
  (0, [RowBlock.del 360, RowBlock.del 448]),
  (0, [RowBlock.del 361, RowBlock.del 449]),
  (0, [RowBlock.del 361, RowBlock.del 450]),
  (0, [RowBlock.del 361, RowBlock.del 451]),
  (0, [RowBlock.del 361, RowBlock.del 452]),
  (0, [RowBlock.del 362, RowBlock.del 453]),
  (40155873, [RowBlock.del 362, RowBlock.rets [13193404, 13383907, 13578562], RowBlock.del 454]),
  (81731729, [RowBlock.del 362, RowBlock.rets [13133766, 13323408, 13517183, 13715212, 13917621, 14124539], RowBlock.del 455]),
  (124798097, [RowBlock.del 362, RowBlock.rets [13071351, 13260091, 13452945, 13650033, 13851480, 14057415, 14267973, 14483292, 14703517], RowBlock.del 456]),
  (156423539, [RowBlock.del 363, RowBlock.rets [13193756, 13385646, 13581748, 13782187, 13987092, 14196596, 14410838, 14629961, 14854116, 15083456, 15318143], RowBlock.del 457]),
  (202767184, [RowBlock.del 363, RowBlock.rets [13124182, 13315059, 13510127, 13709509, 13913334, 14121733, 14334845, 14552813, 14775785, 15003916, 15237365, 15476300, 15720893, 15971323], RowBlock.del 458]),
  (250840805, [RowBlock.del 363, RowBlock.rets [13051124, 13240939, 13434921, 13633193, 13835883, 14043122, 14255048, 14471802, 14693533, 14920394, 15152544, 15390149, 15633380, 15882416, 16137444, 16398657, 16666256], RowBlock.del 459]),
  (300731868, [RowBlock.del 363, RowBlock.rets [12974315, 13163012, 13355853, 13552958, 13754455, 13960475, 14171153, 14386632, 14607058, 14832584, 15063368, 15299574, 15541373, 15788944, 16042471, 16302147, 16568171, 16840753, 17120108, 17406464], RowBlock.del 460]),
  (339638739, [RowBlock.del 364, RowBlock.rets [13080979, 13272618, 13468495, 13668736, 13873472, 14082837, 14296973, 14516026, 14740146, 14969491, 15204225, 15444518, 15690546, 15942493, 16200550, 16464917, 16735800, 17013414, 17297985, 17589747, 17888943, 18195828], RowBlock.del 461]),
  (393529691, [RowBlock.del 364, RowBlock.rets [12994506, 13184878, 13379460, 13578377, 13781759, 13989741, 14202462, 14420066, 14642704, 14870534, 15103716, 15342420, 15586822, 15837103, 16093455, 16356074, 16625166, 16900945, 17183635, 17473468, 17770686, 18075543, 18388301, 18709236, 19038634], RowBlock.del 462]),
  (449530984, [RowBlock.del 364, RowBlock.rets [12903222, 13092256, 13285472, 13482992, 13684945, 13891466, 14102692, 14318767, 14539842, 14766071, 14997615, 15234642, 15477327, 15725851, 15980401, 16241175, 16508377, 16782219, 17062923, 17350720, 17645850, 17948565, 18259126, 18577807, 18904891, 19240678, 19585477, 19939615], RowBlock.del 463])
]

private theorem chkP3C6 : checkChunk (some 3) 492 432 463 2340148509 rowsP3C6 = true := by
  decide

theorem midP3C6_le : rangeSumQ (some 3) 492 432 463 ≤ (2340148509 : ℚ) / mmScale :=
  rangeSumQ_le_of_checkChunk (some 3) (fun _ h => by injection h with hp; subst hp; decide) 492 432 463 2340148509 (by decide) rowsP3C6 chkP3C6

end ChenPosV2
