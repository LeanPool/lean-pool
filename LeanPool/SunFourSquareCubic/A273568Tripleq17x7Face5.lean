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


/-- Subdivision tree `q17x7f5` for the tripleq17x7face5 case. -/
noncomputable def q17x7f5 : Tree :=
  (.split [] (.split [o17x962, o17x4665, o17x4698, o17x4896, o17x895, o17x963, o17x4868, o17x882,
    o17x883, o17x4972, o17x4900, o17x829, o17x955, o17x5054, o17x4973, o17x801, o17x1516,
    o17x945, o17x1347, o17x1344, o17x4680, o17x5055, o17x5056, o17x931, o17x1358, o17x4904,
    o17x1360, o17x4910, o17x935, o17x5057, o17x1343, o17x1361] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x1187, o17x4731, o17x1241, o17x1364, o17x1511, o17x4734, o17x5058, o17x1221,
   o17x4711, o17x4953, o17x4949, o17x4712, o17x5059, o17x4968, o17x5060, o17x4970, o17x4801]
   (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x1324,o17x4963] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x4715,o17x1354])
 (.leaf [o17x1354,o17x4844,o17x4955,o17x4974]))
 (.split [o17x4974] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x1082,o17x4844])
 (.leaf [o17x1082,o17x1114,o17x4844,o17x1181])))
 (.split [o17x1187, o17x1150, o17x1364, o17x1511, o17x5058, o17x1514, o17x894, o17x4949,
   o17x5059, o17x1181, o17x5061, o17x5060, o17x4974] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x4734,o17x1389,o17x1236,o17x4970,o17x4801] (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [o17x1082,o17x4844])
 (.leaf [o17x1082,o17x4805,o17x4695]))
 (.split [o17x878,o17x885,o17x4695,o17x5062] (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [])
 (.leaf [o17x812]))))
 (.split [o17x812, o17x4717, o17x941, o17x5054, o17x1212, o17x859, o17x4973, o17x4718, o17x1516,
   o17x846, o17x885, o17x1517, o17x4768, o17x1246, o17x4966, o17x5015, o17x1519, o17x1347,
   o17x5063, o17x1514, o17x931, o17x894, o17x906, o17x1521, o17x4772, o17x5059, o17x5064,
   o17x1181, o17x5019, o17x1342, o17x5065, o17x1523, o17x4974] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x962, o17x1187, o17x895, o17x4956, o17x5007, o17x4972, o17x4900, o17x5066, o17x1150,
   o17x858, o17x973, o17x902, o17x4848, o17x798, o17x1217, o17x5008, o17x1230, o17x1364,
   o17x1511, o17x4894, o17x5058, o17x4680, o17x5067, o17x5068, o17x1358, o17x935, o17x5060,
   o17x5069] (.split [o17x4665, o17x4698, o17x4896] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x801])
 (.leaf []))
 (.split [o17x4715,o17x5070,o17x955,o17x904] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x4698,o17x1133])
 (.leaf [o17x1133,o17x1202]))
 (.split [o17x4665,o17x4698,o17x1241] (.leaf [o17x801])
 (.leaf [])
 (.leaf [o17x801])
 (.leaf []))
 (.split [o17x1133, o17x4884, o17x4833, o17x1297, o17x4927, o17x1112, o17x1241, o17x4990,
   o17x1389, o17x4714, o17x1233, o17x4773] (.leaf [o17x4715, o17x4698])
 (.leaf [o17x4715,o17x5070])
 (.leaf [o17x4715,o17x4698])
 (.leaf [o17x740])))
 (.split [o17x1187, o17x940, o17x740, o17x4869, o17x4884, o17x4778, o17x5007, o17x4972, o17x4833,
   o17x798, o17x5008, o17x4927, o17x5071, o17x1511, o17x4714, o17x1129, o17x1182, o17x1008,
   o17x904, o17x1233, o17x1202, o17x1358, o17x4969, o17x982, o17x5006, o17x5069] (.split
   [o17x4715, o17x4989, o17x4732, o17x5070, o17x5066, o17x858, o17x4905, o17x1230] (.leaf
   [o17x895, o17x876])
 (.leaf [o17x4764])
 (.leaf [o17x1133])
 (.leaf [o17x1133,o17x838]))
 (.leaf [o17x962,o17x4764,o17x899,o17x4832,o17x5066,o17x892])
 (.split [o17x1133, o17x5066, o17x4905, o17x4848, o17x1297, o17x5058] (.leaf [o17x4715, o17x5070,
   o17x1199, o17x1348])
 (.leaf [o17x838,o17x5070,o17x4680])
 (.leaf [o17x4821,o17x1041,o17x1241,o17x1436])
 (.leaf [o17x4821,o17x1041,o17x1199,o17x1241]))
 (.split [o17x1133, o17x838, o17x4757, o17x4847, o17x4832, o17x1127, o17x1199, o17x4854, o17x892]
   (.leaf [o17x899])
 (.leaf [o17x899])
 (.leaf [o17x4821])
 (.leaf [o17x899]))))
 (.split [o17x962, o17x4819, o17x4846, o17x1082, o17x895, o17x963, o17x4906, o17x1150, o17x4872,
   o17x4823, o17x1241, o17x1364, o17x1253, o17x1389, o17x1346, o17x1524, o17x1248, o17x5072,
   o17x1126, o17x957, o17x4836, o17x5073, o17x4967, o17x4904, o17x4968, o17x4910, o17x4969,
   o17x5065, o17x5060, o17x1236, o17x5074, o17x1320, o17x4974, o17x5075] (.split [o17x1187,
   o17x1143, o17x4896, o17x4731, o17x4868, o17x883, o17x955, o17x4886, o17x973, o17x4891,
   o17x5008, o17x4973, o17x1230, o17x801, o17x4844, o17x945, o17x1338, o17x5055, o17x4963,
   o17x1358, o17x4858, o17x5059, o17x1374, o17x1343, o17x4801, o17x1361] (.split [o17x4665,
   o17x4698, o17x882, o17x1354, o17x1516, o17x4955, o17x4970] (.leaf [o17x4715])
 (.leaf [])
 (.leaf [o17x1080])
 (.leaf [o17x4881]))
 (.split [o17x4665,o17x4698,o17x882,o17x1516,o17x1181,o17x4970] (.leaf [o17x4955])
 (.leaf [])
 (.leaf [o17x4881,o17x1385])
 (.leaf [o17x4881,o17x1385]))
 (.split [o17x4665, o17x4698, o17x4881, o17x882, o17x1210, o17x1385, o17x4955, o17x4970,
   o17x1384] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x4821]))
 (.split [o17x4881, o17x4972, o17x4914, o17x4907, o17x1385, o17x4919, o17x1528, o17x1181,
   o17x4970] (.leaf [o17x4665, o17x4698, o17x882, o17x1516])
 (.leaf [o17x4665,o17x4698,o17x882,o17x4901,o17x1516])
 (.leaf [o17x4821,o17x882])
 (.leaf [o17x4821,o17x902,o17x5076])))
 (.split [o17x1187, o17x4805, o17x4972, o17x4900, o17x4886, o17x973, o17x902, o17x4891, o17x5008,
   o17x1112, o17x4973, o17x1230, o17x4957, o17x1114, o17x4824, o17x4894, o17x894, o17x1358,
   o17x1191, o17x1528, o17x5059, o17x1360, o17x5076, o17x1181] (.split [o17x4665, o17x4698,
   o17x4896, o17x883, o17x1516, o17x945, o17x4680, o17x4963, o17x4970, o17x1343, o17x4801,
   o17x1361] (.leaf [o17x4734])
 (.leaf [o17x4734])
 (.leaf [o17x4881,o17x4901,o17x1385])
 (.leaf [o17x4881,o17x4901,o17x1385]))
 (.split [o17x4896, o17x883, o17x955, o17x4842, o17x1511, o17x1516, o17x945, o17x4680, o17x5055,
   o17x5069] (.leaf [o17x4665, o17x4698, o17x4970, o17x1343])
 (.leaf [o17x4665,o17x4698,o17x878,o17x858,o17x885,o17x1343])
 (.leaf [o17x4665,o17x4698,o17x4881,o17x4901,o17x1385,o17x4963,o17x4889])
 (.leaf [o17x4821,o17x878,o17x4884]))
 (.split [o17x4821, o17x4896, o17x883, o17x4901, o17x4914, o17x5055, o17x1385, o17x4801] (.leaf
   [o17x4698, o17x1338, o17x4970])
 (.leaf [o17x1511,o17x1338,o17x4889])
 (.leaf [o17x1338,o17x4889])
 (.leaf [o17x4889,o17x1361]))
 (.split [o17x4821, o17x883, o17x4901, o17x4841, o17x4914, o17x1385, o17x4854, o17x4889] (.leaf
   [o17x1511, o17x1338, o17x5055])
 (.leaf [o17x1511,o17x1338,o17x5055])
 (.leaf [])
 (.leaf [o17x1041])))
 (.split [o17x1187, o17x4821, o17x1143, o17x4896, o17x4790, o17x4868, o17x4881, o17x4791,
   o17x1210, o17x1094, o17x4842, o17x4891, o17x4914, o17x4907, o17x4844, o17x4828, o17x1385,
   o17x4954, o17x1191, o17x5059, o17x4899, o17x1067, o17x4861, o17x1361] (.split [o17x4973]
   (.leaf [o17x882, o17x883, o17x4970, o17x1343])
 (.leaf [o17x882,o17x883,o17x4901,o17x4970])
 (.leaf [o17x1286,o17x4889])
 (.leaf [o17x4901,o17x4889]))
 (.split [o17x4900,o17x4901,o17x4889] (.leaf [o17x883])
 (.leaf [o17x4841,o17x5076])
 (.leaf [o17x4841])
 (.leaf [o17x4841]))
 (.split [o17x4900,o17x4901,o17x4889] (.leaf [])
 (.leaf [o17x4841])
 (.leaf [o17x4841])
 (.leaf [o17x1041,o17x4841]))
 (.split [o17x1041,o17x4900,o17x4901,o17x4841,o17x4889] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x4821, o17x1197, o17x4805, o17x1143, o17x4790, o17x4868, o17x4881, o17x4791,
   o17x4900, o17x4901, o17x4841, o17x973, o17x902, o17x4914, o17x1178, o17x1160, o17x1385,
   o17x1191, o17x1067, o17x1164, o17x4889] (.split [o17x1187, o17x1127, o17x5059, o17x4899,
   o17x5076, o17x1361] (.leaf [o17x4973])
 (.leaf [o17x1041,o17x4973])
 (.leaf [o17x1041,o17x4973])
 (.leaf [o17x1041]))
 (.split [o17x1187,o17x1041,o17x5059,o17x5076] (.leaf [o17x1127,o17x4973,o17x4899,o17x1361])
 (.leaf [o17x4891])
 (.leaf [o17x1127,o17x4899,o17x1361])
 (.leaf [o17x1127,o17x1204]))
 (.split [o17x1041, o17x1210, o17x1127, o17x4822, o17x4888, o17x5059, o17x4899, o17x1215,
   o17x1361] (.leaf [o17x5076, o17x1523])
 (.leaf [o17x1187,o17x5076])
 (.leaf [])
 (.leaf []))
 (.split [o17x1187,o17x1041,o17x1127,o17x1204,o17x1361] (.leaf [])
 (.leaf [o17x1436])
 (.leaf [])
 (.leaf [o17x1436]))))
 (.split [o17x1187, o17x1133, o17x1209, o17x4791, o17x5007, o17x4833, o17x902, o17x1217,
   o17x1241, o17x1230, o17x1114, o17x1389, o17x1129, o17x1182, o17x5015, o17x5004, o17x1233,
   o17x948, o17x1530, o17x4894, o17x5072, o17x4963, o17x1532, o17x5068, o17x4836, o17x1132,
   o17x4857, o17x1191, o17x5077, o17x4968, o17x1136, o17x1166, o17x1534, o17x5060, o17x4889,
   o17x4862, o17x5078, o17x5006, o17x5069] (.split [o17x962, o17x4846, o17x4884, o17x4972,
   o17x4900, o17x1150, o17x4841, o17x4886, o17x5008, o17x1112, o17x1511, o17x1260, o17x1348,
   o17x894, o17x5067, o17x1521, o17x1528, o17x5059, o17x5064, o17x1359, o17x5076, o17x4933,
   o17x1181, o17x1236, o17x4974] (.split [o17x878, o17x1082, o17x883, o17x4842, o17x4973,
   o17x4718, o17x1516, o17x885, o17x935] (.leaf [o17x4698, o17x858])
 (.leaf [o17x858,o17x798,o17x1253])
 (.leaf [o17x4821])
 (.leaf [o17x4821]))
 (.leaf [o17x4821,o17x878,o17x5066,o17x4973,o17x4718,o17x1422])
 (.split [o17x4821,o17x1041,o17x1082,o17x4805] (.leaf [o17x878])
 (.leaf [o17x878])
 (.leaf [o17x900,o17x4973])
 (.leaf [o17x900]))
 (.leaf [o17x4821,o17x1041,o17x1082,o17x4805,o17x4997,o17x5079,o17x1204,o17x5080]))
 (.split [o17x4821, o17x940, o17x1041, o17x1276, o17x4884, o17x4778, o17x4871, o17x4972,
   o17x4901, o17x4841, o17x5008, o17x4927, o17x1511, o17x1413, o17x1174, o17x1246, o17x1436,
   o17x5081, o17x1204, o17x4969, o17x1433] (.leaf [o17x962, o17x878])
 (.split [o17x4920,o17x1127,o17x5071,o17x1293,o17x4767,o17x1019] (.leaf [o17x4869])
 (.leaf [o17x4869])
 (.leaf [o17x4848])
 (.leaf []))
 (.split [o17x962,o17x1293,o17x5079] (.leaf [o17x4718])
 (.leaf [o17x4718])
 (.leaf [o17x4877])
 (.leaf [o17x4877]))
 (.split [o17x900,o17x5001,o17x1127,o17x1293,o17x4767,o17x4879,o17x4877] (.leaf [o17x962])
 (.leaf [])
 (.leaf [o17x962])
 (.leaf [])))
 (.split [o17x962, o17x4821, o17x1041, o17x4846, o17x1082, o17x4847, o17x4805, o17x963, o17x4868,
   o17x4881, o17x4900, o17x1150, o17x4901, o17x4841, o17x4882, o17x1260, o17x1204, o17x4817,
   o17x4860, o17x5065, o17x1236] (.split [o17x900, o17x1436, o17x1385] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x4856]))
 (.split [o17x900,o17x1436,o17x4856,o17x4877] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x900,o17x1436,o17x1385] (.leaf [])
 (.leaf [o17x4856])
 (.leaf [o17x4856])
 (.leaf [o17x4856]))
 (.split [o17x900,o17x1436,o17x1385,o17x4856] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x962, o17x900, o17x4821, o17x1041, o17x4847, o17x4868, o17x1293, o17x1436, o17x1204,
   o17x4856, o17x4877] (.split [] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x4879])
 (.split [] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x4879]))))
theorem okq17x7f5 : (covered 17 dirs17 (3, 3, 5) (0, 0, -1) (1, 1, 0) q17x7f5 |||
  (sunMask% [
      "2z803/2z855/1z31/1z13/12z23/4z13/9z23/2000812400000248z17/200001z19/4z18/2z24/",
      "1400000001z110/21000008z140/420000004z167/80000000002z43/84z30/900000100004z32",
      "/4z136/4z391/1z27/cz15/20802z12/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
