/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x1f3` for the tripleq19x1face3 case. -/
noncomputable def q19x1f3 : Tree :=
  (.split [] (.split [o19x921, o19x967, o19x888, o19x933, o19x1074, o19x1098, o19x1289, o19x820,
    o19x852, o19x1062, o19x1115, o19x943, o19x899, o19x1065, o19x1526, o19x1527, o19x1528,
    o19x1529, o19x1530, o19x914, o19x1531, o19x1532, o19x1533, o19x1534, o19x1535] (.split
    [o19x969, o19x845, o19x876, o19x1090, o19x1060, o19x1081, o19x1063, o19x1064, o19x932,
    o19x1536, o19x1027, o19x980, o19x1068, o19x1053, o19x1095, o19x928, o19x1056] (.leaf
    [o19x1303, o19x941])
 (.leaf [o19x762,o19x941])
 (.split [o19x1303] (.leaf [o19x941])
 (.leaf [o19x941])
 (.leaf [o19x941])
 (.leaf [o19x1537]))
 (.split [o19x1303] (.leaf [o19x1537])
 (.leaf [])
 (.leaf [o19x1537])
 (.leaf [o19x1537])))
 (.split [o19x845, o19x876, o19x1102, o19x940, o19x1090, o19x941, o19x1081, o19x1064, o19x932,
   o19x1048, o19x1027, o19x964, o19x1538, o19x1053, o19x1095, o19x1056] (.leaf [o19x1093])
 (.leaf [o19x1104])
 (.leaf [o19x1104])
 (.split [] (.leaf [o19x1093])
 (.leaf [o19x1104])
 (.leaf [o19x1104])
 (.leaf [o19x928])))
 (.split [o19x1303, o19x969, o19x935, o19x1274, o19x893, o19x945, o19x1081, o19x1198, o19x1064,
   o19x1302, o19x1536, o19x1539, o19x1540, o19x1541, o19x1542, o19x1095, o19x1382, o19x1012,
   o19x1351] (.split [o19x845] (.leaf [o19x1537])
 (.leaf [o19x941])
 (.leaf [o19x1280])
 (.leaf [o19x1537]))
 (.leaf [o19x845,o19x941])
 (.leaf [o19x923,o19x1280])
 (.leaf [o19x1280,o19x1375,o19x1299,o19x1543,o19x1544]))
 (.split [o19x1303, o19x969, o19x1274, o19x945, o19x1405, o19x1081, o19x1420, o19x1421, o19x1114,
   o19x1198, o19x1064, o19x1299, o19x1536, o19x1537, o19x1541, o19x1543, o19x1542, o19x1360,
   o19x1382, o19x1544] (.split [o19x876, o19x1060, o19x1118] (.leaf [o19x845])
 (.leaf [o19x845])
 (.leaf [])
 (.leaf []))
 (.split [o19x845,o19x1060] (.leaf [o19x1118])
 (.leaf [o19x928])
 (.leaf [o19x1231])
 (.leaf [o19x1118]))
 (.leaf [o19x1231,o19x1375,o19x1152,o19x1545])
 (.split [o19x1172,o19x1060,o19x1375,o19x1545] (.leaf [])
 (.leaf [o19x1231])
 (.leaf [o19x1231])
 (.leaf [o19x1231]))))
 (.split [o19x969, o19x845, o19x1079, o19x876, o19x935, o19x1282, o19x945, o19x1289, o19x1088,
   o19x947, o19x937, o19x1104, o19x1062, o19x1399, o19x1546, o19x960, o19x1092, o19x939, o19x968,
   o19x1302, o19x1065, o19x859, o19x964, o19x1547, o19x1548, o19x1069, o19x965, o19x1549,
   o19x1056, o19x1109] (.leaf [o19x921, o19x967, o19x761, o19x762])
 (.leaf [o19x921,o19x967,o19x844,o19x761])
 (.leaf [o19x1303,o19x1078,o19x761,o19x1387,o19x1388])
 (.leaf [o19x921,o19x967,o19x1303,o19x1276,o19x933,o19x1238,o19x1280,o19x1550,o19x1532,o19x1551]))
 (.split [o19x1303, o19x1191, o19x1221, o19x1388, o19x1276, o19x1287, o19x1395, o19x1279,
   o19x945, o19x1289, o19x941, o19x1104, o19x1399, o19x1280, o19x960, o19x1375, o19x1092,
   o19x1552, o19x968, o19x1302, o19x1378, o19x1411, o19x1300, o19x1550, o19x1369, o19x1553,
   o19x1382, o19x1209, o19x1554, o19x1301] (.leaf [o19x921, o19x967, o19x969, o19x935, o19x1274,
   o19x893, o19x939, o19x1539, o19x1555, o19x1549])
 (.leaf [o19x969,o19x1078,o19x1079,o19x1120,o19x1387])
 (.leaf [o19x921,o19x967,o19x1190,o19x1119])
 (.leaf [o19x921,o19x967,o19x1119,o19x1120]))
 (.split [o19x921, o19x967, o19x1231, o19x1274, o19x1172, o19x945, o19x1386, o19x1405, o19x1239,
   o19x1080, o19x1420, o19x1198, o19x1375, o19x1378, o19x1556, o19x1539, o19x1248, o19x1527,
   o19x1557, o19x1558, o19x1531, o19x1559, o19x1560, o19x1561, o19x1562] (.split [o19x1303,
   o19x969, o19x933, o19x1098, o19x1289, o19x852, o19x1419, o19x1113, o19x1390, o19x1115,
   o19x963, o19x1377, o19x1536, o19x1537, o19x1069, o19x1541, o19x1031, o19x1545, o19x1544,
   o19x1563] (.split [o19x820, o19x1062, o19x1374, o19x1543] (.leaf [o19x888])
 (.leaf [o19x888])
 (.leaf [o19x888])
 (.leaf []))
 (.leaf [o19x888,o19x1062,o19x1543,o19x802])
 (.split [o19x1191,o19x1374] (.leaf [o19x1047])
 (.leaf [o19x888])
 (.leaf [o19x1271])
 (.leaf [o19x1047]))
 (.split [o19x1221,o19x1374,o19x1047] (.leaf [])
 (.leaf [])
 (.leaf [o19x1191])
 (.leaf [o19x1191])))
 (.split [o19x1303, o19x969, o19x1276, o19x933, o19x1238, o19x1289, o19x852, o19x1390, o19x968,
   o19x1377, o19x1537, o19x1069, o19x1402, o19x1335, o19x1031, o19x1532, o19x1564, o19x1544,
   o19x1563] (.leaf [o19x1062, o19x939, o19x963, o19x1541, o19x1545])
 (.leaf [o19x1263,o19x939])
 (.leaf [o19x1191,o19x1282])
 (.split [o19x1191] (.leaf [o19x1536])
 (.leaf [o19x939])
 (.leaf [o19x1282])
 (.leaf [o19x1536])))
 (.split [o19x1191, o19x1409, o19x1221, o19x1281, o19x1282, o19x1398, o19x1390, o19x1377,
   o19x1364, o19x1273, o19x1366, o19x1402, o19x1369, o19x1565, o19x1349, o19x1301] (.split []
   (.leaf [o19x1271])
 (.leaf [o19x960])
 (.leaf [o19x960])
 (.leaf [o19x1271]))
 (.leaf [o19x960])
 (.leaf [o19x960])
 (.leaf [o19x1271]))
 (.split [o19x1303, o19x1191, o19x1221, o19x1398, o19x1374, o19x1390, o19x1376, o19x1377,
   o19x1537, o19x1273, o19x1366, o19x1402, o19x1271, o19x1369, o19x1383, o19x1349, o19x1311]
   (.split [o19x969] (.leaf [o19x1536])
 (.leaf [o19x1536])
 (.leaf [])
 (.leaf [o19x1536]))
 (.split [o19x969] (.leaf [o19x1536])
 (.leaf [o19x1282])
 (.leaf [o19x1282])
 (.leaf [o19x1282]))
 (.leaf [o19x1119,o19x1282])
 (.leaf [o19x969,o19x1282]))))
theorem okq19x1f3 : (covered 19 dirs19 (0, 4, 4) (0, -1, 0) (1, 0, 1) q19x1f3 |||
  (sunMask% [
      "4z22/4z117/1z19/1z1599/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
