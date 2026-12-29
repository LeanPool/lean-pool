/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x1f5` for the tripleq17x1face5 case. -/
noncomputable def q17x1f5 : Tree :=
  (.split [] (.split [o17x962, o17x901, o17x783, o17x895, o17x963, o17x970, o17x882, o17x971,
    o17x883, o17x956, o17x943, o17x801, o17x976, o17x945, o17x993, o17x1347, o17x1344, o17x830,
    o17x1509, o17x931, o17x966, o17x1510, o17x1380, o17x1358, o17x1360] (.split [o17x898,
    o17x812, o17x839, o17x848, o17x942, o17x748, o17x865, o17x764] (.leaf [o17x1187])
 (.leaf [o17x739])
 (.leaf [o17x1187])
 (.leaf [o17x1187]))
 (.split [o17x812, o17x910, o17x839, o17x848, o17x942, o17x748, o17x764, o17x887] (.leaf
   [o17x739, o17x865])
 (.leaf [o17x739,o17x865])
 (.leaf [o17x1187,o17x865])
 (.split [o17x1187] (.leaf [o17x865])
 (.leaf [o17x740])
 (.leaf [])
 (.leaf [o17x740])))
 (.split [o17x1187, o17x898, o17x848, o17x1170, o17x942, o17x1241, o17x1511, o17x1253, o17x1355,
   o17x764, o17x1221] (.split [o17x839, o17x1171, o17x1356] (.leaf [o17x812, o17x865])
 (.leaf [o17x812,o17x865])
 (.leaf [o17x1512,o17x1324])
 (.leaf [o17x1512,o17x1324]))
 (.split [o17x812,o17x748] (.leaf [o17x839,o17x865])
 (.leaf [o17x839])
 (.leaf [o17x1512])
 (.leaf [o17x1512]))
 (.split [o17x1171,o17x1512,o17x1324,o17x1356] (.leaf [o17x779,o17x954])
 (.leaf [o17x871])
 (.leaf [o17x1067,o17x871])
 (.leaf [o17x1067]))
 (.split [o17x1171,o17x1512,o17x1356] (.leaf [o17x1324,o17x871])
 (.leaf [])
 (.leaf [o17x1082,o17x1067])
 (.leaf [o17x1082,o17x1067])))
 (.split [o17x1187, o17x898, o17x942, o17x817, o17x1511, o17x1253, o17x1355, o17x1513, o17x1221,
   o17x1514, o17x1515] (.split [o17x812, o17x1241, o17x764] (.leaf [o17x839])
 (.leaf [o17x839])
 (.leaf [])
 (.leaf [o17x839]))
 (.split [o17x812,o17x839,o17x764] (.leaf [])
 (.leaf [o17x740])
 (.leaf [])
 (.leaf [o17x1133]))
 (.split [o17x1241,o17x1512,o17x764,o17x1356] (.leaf [o17x812])
 (.leaf [o17x812,o17x839])
 (.leaf [o17x1082,o17x1067])
 (.leaf [o17x1082]))
 (.leaf [o17x878,o17x839,o17x1512,o17x764])))
 (.split [o17x898, o17x812, o17x941, o17x839, o17x922, o17x956, o17x942, o17x817, o17x929,
   o17x1189, o17x1516, o17x846, o17x885, o17x1517, o17x947, o17x864, o17x1196, o17x1518, o17x903,
   o17x1519, o17x1347, o17x1520, o17x1514, o17x931, o17x894, o17x906, o17x1521, o17x950, o17x967,
   o17x1522, o17x1181, o17x1342, o17x979, o17x893, o17x1523] (.leaf [o17x962, o17x901, o17x739,
   o17x740])
 (.leaf [o17x877,o17x901,o17x813,o17x739])
 (.split [o17x962,o17x901,o17x1187,o17x1513] (.leaf [o17x1133])
 (.leaf [o17x813])
 (.leaf [o17x1133])
 (.leaf [o17x1133]))
 (.leaf [o17x1187,o17x940,o17x740,o17x1228,o17x1229]))
 (.split [o17x962, o17x901, o17x1082, o17x895, o17x1170, o17x963, o17x1171, o17x970, o17x971,
   o17x1097, o17x944, o17x1241, o17x1253, o17x930, o17x1355, o17x1346, o17x1524, o17x1248,
   o17x1381, o17x1509, o17x1126, o17x1267, o17x1387, o17x1388, o17x1223] (.split [o17x1187,
   o17x898, o17x1143, o17x883, o17x956, o17x1525, o17x1230, o17x976, o17x1356, o17x933, o17x1067]
   (.split [o17x882, o17x1516, o17x1328, o17x1359] (.leaf [o17x764, o17x1160])
 (.leaf [o17x764])
 (.leaf [o17x1080,o17x1238])
 (.leaf [o17x1160]))
 (.split [o17x882,o17x1516,o17x1359] (.leaf [o17x783,o17x764])
 (.leaf [o17x783,o17x764])
 (.leaf [o17x1160,o17x1328])
 (.leaf []))
 (.split [o17x1133,o17x882,o17x1359] (.leaf [o17x1516,o17x1328])
 (.leaf [o17x1516,o17x1328])
 (.leaf [o17x1108,o17x1163])
 (.leaf [o17x1108,o17x1163]))
 (.split [o17x1108,o17x1053] (.leaf [o17x1516])
 (.leaf [o17x1516])
 (.leaf [o17x1133,o17x1163])
 (.leaf [o17x1133])))
 (.split [o17x1187, o17x898, o17x1525, o17x1230, o17x1114, o17x976, o17x1356, o17x1526, o17x933,
   o17x1527, o17x1528] (.split [o17x956, o17x1516, o17x1067, o17x1359] (.leaf [o17x783, o17x764])
 (.leaf [o17x783])
 (.leaf [o17x1108])
 (.leaf [o17x1108,o17x1133]))
 (.leaf [o17x1133,o17x1169,o17x1516,o17x1067])
 (.split [o17x1108,o17x956,o17x1067] (.leaf [])
 (.leaf [o17x1133])
 (.leaf [o17x1133])
 (.leaf [o17x1133]))
 (.split [o17x1108,o17x1133,o17x1067] (.leaf [])
 (.leaf [o17x1040])
 (.leaf [])
 (.leaf [o17x1040])))
 (.split [o17x1187, o17x1108, o17x1133, o17x1143, o17x1230, o17x1053, o17x1163, o17x1067] (.leaf
   [o17x898])
 (.leaf [o17x898])
 (.leaf [o17x898])
 (.leaf [o17x1041]))
 (.split [o17x1108, o17x1133, o17x1197, o17x1143, o17x1230, o17x1053, o17x1067, o17x1181] (.leaf
   [o17x898, o17x1163])
 (.split [o17x898] (.leaf [])
 (.leaf [o17x1040])
 (.leaf [o17x1163])
 (.leaf [o17x1040]))
 (.leaf [o17x1041,o17x1163])
 (.leaf [o17x1041,o17x1163])))
 (.split [o17x1187, o17x1108, o17x1133, o17x1229, o17x1209, o17x902, o17x1217, o17x1241,
   o17x1230, o17x1114, o17x1512, o17x1142, o17x1175, o17x1129, o17x1529, o17x1182, o17x1368,
   o17x1233, o17x948, o17x1530, o17x1531, o17x887, o17x1532, o17x1527, o17x1387, o17x1191,
   o17x1533, o17x1184, o17x1223, o17x1193, o17x1136, o17x909, o17x1166, o17x1534, o17x1535]
   (.split [o17x962, o17x901, o17x898, o17x1536] (.leaf [o17x839])
 (.leaf [o17x839])
 (.leaf [o17x1040])
 (.leaf [o17x1109]))
 (.leaf [o17x898,o17x940,o17x941,o17x1040,o17x1228])
 (.leaf [o17x962,o17x901,o17x1040,o17x1041])
 (.leaf [o17x962,o17x900,o17x1109,o17x1040])))
theorem okq17x1f5 : (covered 17 dirs17 (0, 4, 4) (0, 0, -1) (1, 1, 0) q17x1f5 |||
  (sunMask% [
      "8084000004z19/2z17/2z19/1z272/802000000044z23/800001z32/4z35/442z1150/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
