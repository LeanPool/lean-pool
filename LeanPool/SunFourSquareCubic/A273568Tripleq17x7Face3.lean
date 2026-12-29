/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x7f3` for the tripleq17x7face3 case. -/
noncomputable def q17x7f3 : Tree :=
  (.split [] (.split [o17x900, o17x4748, o17x4757, o17x784, o17x4989, o17x855, o17x1029,
    o17x1030, o17x4759, o17x1003, o17x985, o17x1021, o17x1473, o17x4990, o17x4766, o17x1037,
    o17x1019, o17x4783, o17x1139, o17x4923, o17x1007, o17x4991, o17x4709, o17x4741, o17x4769,
    o17x1495, o17x4940, o17x1400, o17x1402, o17x4992, o17x4770, o17x4932, o17x4784, o17x831,
    o17x1027, o17x4993] (.split [o17x899, o17x4737, o17x838, o17x4758, o17x4727, o17x853,
    o17x983, o17x788, o17x990, o17x4760, o17x991, o17x4669, o17x4994, o17x4676, o17x4742,
    o17x4763, o17x4743] (.split [o17x4995, o17x889, o17x4762] (.leaf [o17x785, o17x4682])
 (.leaf [o17x740])
 (.leaf [o17x4682])
 (.leaf []))
 (.split [o17x740,o17x889,o17x4762] (.leaf [])
 (.leaf [])
 (.leaf [o17x4869,o17x4832])
 (.leaf []))
 (.split [o17x4764,o17x889] (.leaf [o17x4762])
 (.leaf [o17x4869,o17x4832,o17x4734])
 (.leaf [o17x4869,o17x4832,o17x4762])
 (.leaf [o17x1460]))
 (.split [o17x4764] (.leaf [o17x1460])
 (.leaf [o17x889,o17x4762])
 (.leaf [o17x1173,o17x1460,o17x889])
 (.leaf [o17x1173,o17x1460])))
 (.split [o17x4764, o17x919, o17x4869, o17x853, o17x4937, o17x990, o17x4749, o17x1297, o17x851,
   o17x1199, o17x4760, o17x4734, o17x4996, o17x1517, o17x758, o17x4676, o17x912, o17x889,
   o17x872, o17x1439] (.split [o17x4737, o17x740, o17x983] (.leaf [])
 (.leaf [])
 (.leaf [o17x4832])
 (.leaf [o17x4832]))
 (.split [o17x740,o17x983,o17x859,o17x4997] (.leaf [o17x1196])
 (.leaf [o17x4832])
 (.leaf [o17x4832])
 (.leaf [o17x4832]))
 (.split [o17x740,o17x4832,o17x4997,o17x4998] (.leaf [o17x4737])
 (.leaf [o17x859])
 (.leaf [o17x1426])
 (.leaf [o17x859]))
 (.split [o17x4737,o17x4832,o17x983] (.leaf [o17x740])
 (.leaf [o17x740])
 (.leaf [o17x740])
 (.leaf [])))
 (.split [o17x4764, o17x899, o17x4869, o17x4832, o17x4942, o17x4937, o17x990, o17x816, o17x4751,
   o17x1297, o17x1199, o17x4927, o17x4760, o17x4994, o17x1426, o17x912, o17x889, o17x4998,
   o17x1439] (.split [o17x4737, o17x4727, o17x758] (.leaf [o17x983, o17x872])
 (.leaf [o17x4734,o17x872])
 (.leaf [])
 (.leaf [o17x872]))
 (.split [o17x4997,o17x758] (.leaf [o17x4737,o17x4749,o17x872])
 (.leaf [o17x740,o17x4996,o17x872])
 (.leaf [o17x4737,o17x4847])
 (.leaf [o17x4737,o17x4727]))
 (.split [o17x4737,o17x4847,o17x4727] (.leaf [])
 (.leaf [o17x4997])
 (.leaf [o17x4913,o17x1149])
 (.leaf []))
 (.split [o17x4737,o17x4727,o17x758] (.leaf [o17x4999])
 (.leaf [])
 (.leaf [o17x4847,o17x4999])
 (.leaf [o17x4999])))
 (.split [o17x4764, o17x899, o17x4737, o17x4727, o17x853, o17x4942, o17x4999, o17x4760, o17x991,
   o17x4870, o17x758, o17x4994, o17x1460] (.split [o17x983, o17x1173, o17x990, o17x872] (.leaf
   [])
 (.leaf [o17x889])
 (.leaf [o17x5000])
 (.leaf [o17x5000]))
 (.split [o17x4869,o17x990,o17x912,o17x889,o17x872] (.leaf [o17x983,o17x1173])
 (.leaf [o17x983,o17x4998])
 (.leaf [o17x1173])
 (.leaf [o17x983,o17x1173]))
 (.split [o17x4869,o17x1173,o17x5000] (.leaf [o17x990])
 (.leaf [o17x990])
 (.leaf [])
 (.leaf [o17x990]))
 (.split [o17x1173,o17x990,o17x5000] (.leaf [o17x780])
 (.leaf [o17x4869,o17x872])
 (.leaf [o17x4869])
 (.leaf [o17x5001]))))
 (.split [o17x4764, o17x899, o17x4869, o17x4989, o17x4871, o17x923, o17x990, o17x1021, o17x1004,
   o17x818, o17x5002, o17x4865, o17x1199, o17x4997, o17x1019, o17x4723, o17x5003, o17x1417,
   o17x5004, o17x4774, o17x5005, o17x912, o17x1421, o17x1422, o17x1439, o17x982, o17x892,
   o17x5006] (.split [o17x900, o17x740, o17x4729, o17x4832, o17x855, o17x4942, o17x4759,
   o17x4937, o17x4760, o17x4734, o17x1007, o17x4741, o17x4769, o17x889, o17x872, o17x4682] (.leaf
   [o17x962])
 (.leaf [o17x4697])
 (.leaf [o17x962])
 (.leaf [o17x962]))
 (.leaf [o17x962,o17x900])
 (.split [o17x941, o17x740, o17x1275, o17x1276, o17x4847, o17x4884, o17x4832, o17x4913, o17x4778,
   o17x5007, o17x4937, o17x4972, o17x4920, o17x1440, o17x798, o17x5008, o17x1413, o17x5009,
   o17x1410, o17x4933] (.leaf [o17x962])
 (.leaf [o17x962])
 (.leaf [o17x812,o17x859])
 (.leaf [o17x900,o17x4717]))
 (.split [o17x900, o17x4884, o17x4832, o17x855, o17x4942, o17x4759, o17x4937, o17x5010, o17x1440,
   o17x4883, o17x4769, o17x1410, o17x1411, o17x4875, o17x1431, o17x889, o17x4998] (.split
   [o17x740, o17x4847, o17x4734] (.leaf [o17x962])
 (.leaf [o17x962])
 (.leaf [o17x1174])
 (.leaf [o17x4751]))
 (.split [o17x812,o17x740,o17x4734] (.leaf [o17x962])
 (.leaf [o17x962])
 (.leaf [o17x962])
 (.leaf [o17x4913]))
 (.split [o17x4847,o17x4913,o17x1174,o17x1532] (.leaf [o17x740,o17x4734])
 (.leaf [o17x941,o17x740])
 (.leaf [o17x1109,o17x740])
 (.leaf [o17x1109,o17x1124,o17x4933]))
 (.split [o17x784,o17x4847,o17x1174] (.leaf [o17x4737])
 (.leaf [o17x4913,o17x4734,o17x1532])
 (.leaf [o17x4737,o17x4913,o17x4933])
 (.leaf [o17x4737,o17x4913,o17x4933]))))
 (.split [o17x1109, o17x4748, o17x1276, o17x4847, o17x4832, o17x4913, o17x5001, o17x4871,
   o17x4920, o17x4901, o17x1127, o17x4882, o17x4902, o17x4990, o17x4766, o17x1413, o17x1146,
   o17x1174, o17x1426, o17x4885, o17x1427, o17x4930, o17x1430, o17x1266, o17x1203, o17x4875,
   o17x4854, o17x5011, o17x889, o17x4933, o17x5012, o17x1028, o17x1121, o17x5013, o17x1433]
   (.split [o17x900, o17x899, o17x4869, o17x4884, o17x855, o17x1149, o17x4765, o17x4942,
   o17x4759, o17x4937, o17x1096, o17x990, o17x5010, o17x1473, o17x1199, o17x5009, o17x5004,
   o17x4940, o17x4763] (.leaf [o17x4764, o17x4737, o17x1124, o17x1019])
 (.split [o17x4764,o17x1019,o17x1532] (.leaf [o17x4737,o17x1124])
 (.leaf [o17x1041,o17x4841])
 (.leaf [o17x4791])
 (.leaf [o17x4737,o17x1124]))
 (.split [o17x1041,o17x1291,o17x4841,o17x902,o17x1260,o17x1204] (.leaf [o17x4764])
 (.leaf [o17x4764,o17x4791])
 (.leaf [o17x4791,o17x1050,o17x4872,o17x5008])
 (.leaf [o17x4764,o17x1152]))
 (.split [o17x4764,o17x4737,o17x1124] (.leaf [o17x4727])
 (.leaf [])
 (.leaf [o17x1152])
 (.leaf [o17x4727])))
 (.split [o17x899, o17x1041, o17x1275, o17x4884, o17x4778, o17x4881, o17x4937, o17x4972,
   o17x4841, o17x1096, o17x1473, o17x5008, o17x4767, o17x1129, o17x4903, o17x5009, o17x5004,
   o17x4940, o17x904, o17x1204, o17x5005, o17x5014, o17x982] (.leaf [o17x4717, o17x838, o17x4869,
   o17x5010, o17x1019])
 (.leaf [o17x4717,o17x1133,o17x838,o17x4791,o17x859,o17x1199])
 (.split [o17x900,o17x1187,o17x1133,o17x4791,o17x5015] (.leaf [o17x1019])
 (.leaf [o17x1019])
 (.leaf [])
 (.leaf []))
 (.split [o17x900,o17x4791,o17x4872,o17x1260,o17x4877] (.leaf [o17x838])
 (.leaf [o17x838])
 (.leaf [o17x1133,o17x4869,o17x5015])
 (.leaf [o17x4869,o17x1050])))
 (.split [o17x900, o17x4785, o17x1133, o17x1041, o17x4884, o17x1143, o17x1149, o17x4791,
   o17x1173, o17x4841, o17x1096, o17x902, o17x1050, o17x1241, o17x4767, o17x4838, o17x4877]
   (.split [o17x919, o17x4869, o17x4778, o17x4966] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1187,o17x919,o17x5008] (.leaf [])
 (.leaf [])
 (.leaf [o17x962])
 (.leaf [o17x4869]))
 (.split [o17x1187,o17x4966,o17x4879] (.leaf [o17x4869])
 (.leaf [o17x962])
 (.leaf [o17x962])
 (.leaf [o17x962]))
 (.split [o17x919,o17x4869] (.leaf [o17x4966,o17x1225])
 (.leaf [o17x4778,o17x4966,o17x1225])
 (.leaf [o17x4778,o17x4966,o17x1225])
 (.leaf [o17x4878,o17x1051])))
 (.split [o17x900, o17x4785, o17x1041, o17x4869, o17x4884, o17x1124, o17x1149, o17x1291,
   o17x4759, o17x1173, o17x4841, o17x1141, o17x1096, o17x1152, o17x4848, o17x1050, o17x1260,
   o17x4838, o17x1156, o17x1436, o17x4856, o17x5016] (.split [o17x919, o17x855, o17x4942,
   o17x1051] (.leaf [o17x4764])
 (.leaf [o17x4764])
 (.leaf [o17x4851])
 (.leaf [o17x4764]))
 (.split [o17x919,o17x855,o17x902] (.leaf [o17x4942,o17x1051,o17x4940])
 (.leaf [o17x4940,o17x904])
 (.leaf [o17x4789,o17x1051])
 (.leaf [o17x4789,o17x1051]))
 (.split [o17x919,o17x4789,o17x1473,o17x1051,o17x4903] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x4804,o17x4907,o17x1051,o17x1160] (.leaf [o17x4727,o17x1473])
 (.leaf [o17x919,o17x855])
 (.leaf [o17x919])
 (.leaf [o17x4727,o17x4815]))))
 (.split [o17x900, o17x4869, o17x4727, o17x1124, o17x1291, o17x1030, o17x1172, o17x1173,
   o17x1099, o17x1297, o17x4927, o17x4760, o17x991, o17x4870, o17x5017, o17x4994, o17x4923,
   o17x5018, o17x1205, o17x5000, o17x1467, o17x1497, o17x1220, o17x1430, o17x1436, o17x1266,
   o17x4770, o17x1410, o17x5019, o17x1439, o17x4993] (.split [o17x4764, o17x899, o17x4737,
   o17x4989, o17x4942, o17x4999, o17x4938, o17x1021, o17x1473, o17x4741, o17x5020, o17x4932]
   (.split [o17x4758, o17x984, o17x985] (.leaf [o17x990, o17x4769])
 (.leaf [o17x990,o17x4769])
 (.leaf [])
 (.leaf []))
 (.split [o17x4884,o17x855,o17x984] (.leaf [o17x4769])
 (.leaf [o17x4769])
 (.leaf [o17x4908])
 (.leaf []))
 (.split [o17x1109,o17x4884,o17x4908,o17x5021,o17x4859] (.leaf [o17x855])
 (.leaf [o17x855])
 (.leaf [o17x855])
 (.leaf [o17x5022]))
 (.split [o17x4884,o17x4986,o17x5022] (.leaf [o17x1004])
 (.leaf [])
 (.leaf [o17x1109,o17x4908])
 (.leaf [o17x1109,o17x4931])))
 (.split [o17x4764, o17x899, o17x4737, o17x4989, o17x4884, o17x4908, o17x855, o17x4942, o17x1473,
   o17x5021, o17x4741, o17x4932] (.split [o17x4999, o17x816] (.leaf [o17x4769])
 (.leaf [o17x990,o17x4769])
 (.leaf [o17x1109])
 (.leaf [o17x1109]))
 (.split [o17x4913,o17x4871,o17x990,o17x5023,o17x4769] (.leaf [])
 (.leaf [o17x1109])
 (.leaf [o17x1109])
 (.leaf [o17x1109]))
 (.leaf [o17x1109,o17x4913,o17x1149,o17x4871])
 (.leaf [o17x1109,o17x4913,o17x4999,o17x4859]))
 (.split [o17x1109, o17x4785, o17x4847, o17x4884, o17x4832, o17x4913, o17x1149, o17x4881,
   o17x4937, o17x4841, o17x4999, o17x1127, o17x4902, o17x1199, o17x1174, o17x1260, o17x4838,
   o17x1442, o17x4932, o17x4919, o17x4933] (.split [o17x4764, o17x4737, o17x1473] (.leaf
   [o17x4938])
 (.leaf [o17x855])
 (.leaf [o17x1065])
 (.leaf [o17x4938]))
 (.leaf [o17x4764,o17x4737,o17x4871,o17x1473])
 (.split [o17x4737, o17x4748, o17x4804, o17x4871, o17x1141, o17x1096, o17x4848, o17x4914,
   o17x1293, o17x4815, o17x1159, o17x4854, o17x4856] (.leaf [o17x4764])
 (.leaf [o17x4764])
 (.leaf [o17x1160])
 (.leaf [o17x1160]))
 (.leaf [o17x4764,o17x4737,o17x4815,o17x1065]))
 (.split [o17x4764, o17x1109, o17x4737, o17x4785, o17x4884, o17x4913, o17x4942, o17x4999,
   o17x4938, o17x1260, o17x4815, o17x4917, o17x4932] (.split [o17x4741] (.leaf [o17x4989,
   o17x5022, o17x4931])
 (.leaf [o17x4989,o17x4908,o17x5022])
 (.leaf [o17x4989,o17x4832,o17x4908])
 (.leaf [o17x4908,o17x5022]))
 (.split [o17x4989,o17x4832,o17x4908,o17x4933] (.leaf [])
 (.leaf [o17x4881])
 (.leaf [o17x1149])
 (.leaf [o17x4881]))
 (.leaf [o17x4832,o17x4908,o17x4881,o17x1127,o17x1200])
 (.split [o17x4832,o17x1200,o17x5024] (.leaf [])
 (.leaf [o17x4881])
 (.leaf [o17x4881,o17x1127])
 (.leaf [o17x4881,o17x1156])))))
theorem okq17x7f3 : (covered 17 dirs17 (3, 3, 5) (0, -1, 0) (1, 0, 1) q17x7f3 |||
  (sunMask% [
      "1z97/1z241/2108z16/20000020002z181/4z39/4z60/10000012004000012z17/240214580000",
      "000080009000000408z82/800000000020004000004z45/1z70/4z23/88z12/1z99/4202800001",
      "2000004z700/4z1603/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
