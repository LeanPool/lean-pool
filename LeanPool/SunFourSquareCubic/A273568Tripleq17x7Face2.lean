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


/-- Subdivision tree `q17x7f2` for the tripleq17x7face2 case. -/
noncomputable def q17x7f2 : Tree :=
  (.split [] (.split [o17x4803, o17x1077, o17x814, o17x1080, o17x4687, o17x785, o17x1085,
    o17x4806, o17x4705, o17x792, o17x959, o17x4689, o17x4792, o17x1101, o17x1253, o17x804,
    o17x4691, o17x805, o17x4943, o17x4944, o17x807, o17x1336, o17x4945, o17x4946, o17x4678,
    o17x4947, o17x1308, o17x4701, o17x1309, o17x1310, o17x1105, o17x4948, o17x1036, o17x1340]
    (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x4786, o17x954, o17x1091, o17x4810, o17x794, o17x1444, o17x1378, o17x811, o17x1100,
   o17x4897, o17x4781, o17x4931, o17x824, o17x4949] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.split [o17x777, o17x1110, o17x780, o17x4688, o17x1090, o17x4811, o17x4707, o17x4822, o17x4929,
   o17x4950, o17x1383] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x810])))
 (.split [o17x810, o17x1110, o17x780, o17x4786, o17x1444, o17x1285, o17x1378, o17x4675, o17x4816,
   o17x4931] (.split [] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x1137])
 (.leaf [o17x1137,o17x1086]))
 (.leaf [o17x4697])
 (.split [o17x4949] (.leaf [o17x1086])
 (.leaf [o17x4697])
 (.leaf [o17x1086])
 (.leaf [o17x1086]))
 (.leaf [o17x1137,o17x1086])))
 (.leaf [o17x4697])
 (.split [o17x1187, o17x4895, o17x4787, o17x1043, o17x4896, o17x895, o17x4906, o17x1210,
   o17x4891, o17x1354, o17x1253, o17x945, o17x4951, o17x4897, o17x4893, o17x4952, o17x1371,
   o17x1324, o17x4953, o17x4954, o17x4899, o17x4955, o17x1374, o17x1376, o17x1236, o17x1274,
   o17x4801, o17x1361] (.split [o17x777, o17x1080, o17x4786, o17x1137, o17x1085, o17x954,
   o17x4956, o17x1091, o17x4810, o17x1046, o17x955, o17x1217, o17x4907, o17x4716, o17x1286,
   o17x1378, o17x4957, o17x1100, o17x4958, o17x4959, o17x4944, o17x1261, o17x4710, o17x4894,
   o17x4960, o17x1343] (.split [o17x4803, o17x785, o17x4806, o17x4961, o17x794, o17x1092] (.leaf
   [o17x4697])
 (.leaf [o17x4697])
 (.leaf [o17x4715])
 (.leaf [o17x4805,o17x4811]))
 (.split [o17x4715, o17x4806, o17x4731, o17x4733, o17x1241, o17x833, o17x4962, o17x4963,
   o17x4964] (.leaf [o17x4697])
 (.leaf [o17x4697])
 (.leaf [])
 (.leaf [o17x1308]))
 (.split [o17x4845, o17x4788, o17x4961, o17x4731, o17x833, o17x4844, o17x1383, o17x4965,
   o17x1308, o17x1530, o17x4963] (.leaf [o17x4806, o17x4823])
 (.leaf [o17x4715,o17x4823,o17x1338])
 (.leaf [o17x4823])
 (.leaf [o17x4686,o17x4806,o17x794,o17x1092]))
 (.split [o17x4803,o17x4805,o17x4806,o17x4788,o17x4811,o17x1092,o17x833] (.leaf [o17x785,o17x794])
 (.leaf [o17x785,o17x4961,o17x794,o17x1530])
 (.leaf [o17x1530])
 (.leaf [o17x785,o17x1530,o17x1225])))
 (.split [o17x4731, o17x4956, o17x4868, o17x882, o17x955, o17x1352, o17x1217, o17x4872, o17x4823,
   o17x4907, o17x1241, o17x4892, o17x4716, o17x801, o17x1364, o17x4957, o17x4844, o17x4959,
   o17x4944, o17x4966, o17x1261, o17x807, o17x949, o17x1338, o17x4963, o17x957, o17x4967,
   o17x1358, o17x4904, o17x4968, o17x4969, o17x890, o17x4970, o17x1343] (.split [o17x4715,
   o17x777, o17x941, o17x4961, o17x954, o17x1286, o17x1100] (.leaf [o17x4958, o17x4971])
 (.leaf [o17x4698,o17x4971])
 (.leaf [o17x4958,o17x1385])
 (.leaf [o17x4878,o17x4958]))
 (.split [o17x4715, o17x4665, o17x4698, o17x940, o17x954, o17x4972, o17x1383] (.leaf [o17x1100,
   o17x4971])
 (.leaf [o17x4971])
 (.leaf [o17x1100,o17x1385])
 (.leaf [o17x1286,o17x1100,o17x1385]))
 (.split [o17x4665, o17x4845, o17x4666, o17x4846, o17x1082, o17x4881, o17x883, o17x1046,
   o17x4973, o17x1100, o17x1383, o17x1385, o17x4858, o17x4974] (.leaf [o17x4715, o17x1286])
 (.leaf [o17x4715])
 (.leaf [o17x1286])
 (.leaf [o17x4715,o17x1286]))
 (.split [o17x777, o17x4845, o17x4786, o17x954, o17x4878, o17x1046, o17x1286, o17x1100, o17x4958,
   o17x4858] (.leaf [o17x4715, o17x1308])
 (.leaf [o17x4715])
 (.leaf [o17x4881,o17x4914,o17x1389,o17x1308,o17x4974])
 (.leaf [o17x1080,o17x4686,o17x1308])))
 (.split [o17x4821, o17x1133, o17x4788, o17x4789, o17x1045, o17x4790, o17x4956, o17x4868,
   o17x4881, o17x1046, o17x955, o17x1352, o17x4843, o17x1141, o17x4914, o17x1217, o17x1212,
   o17x4823, o17x4907, o17x1241, o17x4892, o17x4716, o17x1286, o17x1364, o17x1293, o17x4844,
   o17x1383, o17x4944, o17x1385, o17x957, o17x4967, o17x4858, o17x1067, o17x4904] (.split
   [o17x777, o17x4686, o17x1137] (.leaf [o17x4731, o17x882, o17x4959])
 (.leaf [o17x4846,o17x4731,o17x882])
 (.leaf [o17x4846,o17x4731])
 (.leaf [o17x4731,o17x1285,o17x4975]))
 (.split [o17x777,o17x4846,o17x4731,o17x882,o17x4970,o17x1343] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x4846,o17x1137,o17x4861,o17x4889] (.leaf [o17x777,o17x4731,o17x4901])
 (.leaf [o17x777,o17x4731,o17x4900])
 (.leaf [o17x4731,o17x4900,o17x4841])
 (.leaf [o17x777,o17x1041,o17x4900]))
 (.split [o17x777,o17x4686,o17x1137,o17x1285] (.leaf [o17x4975])
 (.leaf [o17x4846])
 (.leaf [o17x1041,o17x4846])
 (.leaf [o17x1041])))
 (.split [o17x777, o17x4821, o17x4686, o17x1137, o17x4804, o17x4788, o17x4789, o17x4790,
   o17x4976, o17x1046, o17x1217, o17x4907, o17x1285, o17x4892, o17x1230, o17x1286, o17x4844,
   o17x1383, o17x4824, o17x4826, o17x1261, o17x4894, o17x4967, o17x4975, o17x4858, o17x1164]
   (.split [o17x781, o17x4956, o17x4710, o17x4977, o17x1530, o17x1225, o17x4978] (.leaf [])
 (.leaf [])
 (.leaf [o17x1050])
 (.leaf [o17x1050]))
 (.split [o17x4956,o17x4914,o17x1241,o17x4957,o17x4965,o17x1530,o17x4979] (.leaf [])
 (.leaf [o17x4731,o17x4823])
 (.leaf [o17x4823])
 (.leaf [o17x1225]))
 (.split [o17x4956,o17x955,o17x1050,o17x1212,o17x944,o17x1241,o17x4978] (.leaf [o17x1225])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1225]))
 (.split [o17x1041,o17x781,o17x1378,o17x4852] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o17x4803, o17x777, o17x1110, o17x4786, o17x4806, o17x954, o17x4688, o17x1091, o17x4810,
   o17x1092, o17x4822, o17x1444, o17x4950, o17x1286, o17x1378, o17x811, o17x1383, o17x4980,
   o17x4981, o17x1247, o17x1265, o17x849, o17x4982, o17x4983, o17x1314, o17x1308, o17x1391,
   o17x1309, o17x4984, o17x4931, o17x4985, o17x824, o17x4949, o17x825] (.split [o17x810, o17x814,
   o17x1080, o17x785, o17x4804, o17x1086, o17x4705, o17x1090, o17x4811, o17x1100, o17x1101,
   o17x4812, o17x1336, o17x4675, o17x1453] (.leaf [o17x4818, o17x780])
 (.split [o17x780] (.leaf [o17x4818])
 (.leaf [o17x938])
 (.leaf [o17x4787])
 (.leaf [o17x4818]))
 (.leaf [o17x4787,o17x4986])
 (.leaf [o17x4818,o17x780]))
 (.split [o17x1080, o17x785, o17x4804, o17x4705, o17x4896, o17x1090, o17x4929, o17x1100, o17x938,
   o17x4893, o17x4710, o17x4977, o17x4781, o17x1252, o17x1310] (.split [o17x814, o17x4687,
   o17x1086, o17x4811, o17x959, o17x4689, o17x4987, o17x1036] (.leaf [o17x810, o17x780])
 (.leaf [o17x780])
 (.leaf [o17x810,o17x4787])
 (.leaf [o17x810,o17x780]))
 (.split [o17x814, o17x4687, o17x4805, o17x4787, o17x4811, o17x4987, o17x934, o17x1036] (.leaf
   [o17x1101])
 (.leaf [o17x4697])
 (.leaf [o17x4807])
 (.leaf [o17x4807]))
 (.split [o17x4805, o17x1143, o17x4807, o17x4811, o17x4716, o17x1278, o17x4826] (.leaf [o17x1187,
   o17x833, o17x1225, o17x4987])
 (.leaf [o17x4895,o17x833,o17x4987,o17x1036])
 (.leaf [o17x4895,o17x1225])
 (.leaf [o17x1187,o17x810,o17x4987]))
 (.split [o17x810,o17x4805,o17x4787,o17x4811,o17x4812,o17x4987] (.leaf [o17x814,o17x959])
 (.leaf [o17x814])
 (.leaf [o17x4716,o17x4824])
 (.leaf [o17x4808,o17x4986,o17x1453])))
 (.split [o17x1137, o17x4804, o17x4805, o17x4787, o17x4788, o17x1043, o17x4790, o17x4807,
   o17x1090, o17x4811, o17x1050, o17x4824, o17x945, o17x1056, o17x938, o17x4826, o17x4710,
   o17x1225, o17x1160, o17x4953, o17x4955] (.split [o17x810, o17x1080, o17x785, o17x4808,
   o17x1101, o17x4812, o17x4893] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1187, o17x4896, o17x1100, o17x4670, o17x4893, o17x4977, o17x4781, o17x4952,
   o17x4700, o17x4967] (.leaf [o17x810, o17x1080, o17x785, o17x4987])
 (.leaf [o17x4821,o17x4895,o17x785])
 (.leaf [o17x810,o17x4821])
 (.leaf [o17x810,o17x4821,o17x785,o17x4987]))
 (.split [o17x1187,o17x810,o17x4821,o17x4785] (.leaf [o17x1101])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1101]))
 (.split [o17x810,o17x4785,o17x1080,o17x1101,o17x4812] (.leaf [o17x785])
 (.leaf [o17x785])
 (.leaf [])
 (.leaf [])))
 (.split [o17x810, o17x1080, o17x785, o17x4804, o17x4805, o17x4787, o17x1043, o17x4808, o17x1090,
   o17x4811, o17x4689, o17x1100, o17x1101, o17x1056, o17x4812, o17x1336, o17x4816, o17x4988]
   (.split [o17x4818, o17x4675] (.leaf [o17x814])
 (.leaf [o17x814])
 (.leaf [o17x4785])
 (.leaf [o17x4785]))
 (.split [o17x4675] (.leaf [o17x1486])
 (.leaf [o17x4893,o17x1453])
 (.leaf [o17x4785])
 (.leaf [o17x4785]))
 (.split [o17x4785] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x4785,o17x4818]))))
theorem okq17x7f2 : (covered 17 dirs17 (3, 3, 5) (0, 1, 0) (1, 0, 1) q17x7f2 |||
  (sunMask% [
      "8z53/2z67/4z117/8z192/8z27/8z116/10202z1079/294z20/1000000000100001c9z21/90400",
      "800004z42/52z21/240002z458/2c000302z59/2z78/1z33/1z398/40000000808001z33/8z147",
      "/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
