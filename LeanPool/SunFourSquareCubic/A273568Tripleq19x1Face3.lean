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
noncomputable def q19x1f3Part0000 : Tree := (.leaf [o19x1303, o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0001 : Tree := (.leaf [o19x762,o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0002 : Tree := (.leaf [o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0003 : Tree := (.leaf [o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0004 : Tree := (.leaf [o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0005 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0006 : Tree := (.split [o19x1303] q19x1f3Part0002
    q19x1f3Part0003 q19x1f3Part0004 q19x1f3Part0005)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0007 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0009 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0010 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0011 : Tree := (.split [o19x1303] q19x1f3Part0007
    q19x1f3Part0008 q19x1f3Part0009 q19x1f3Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0012 : Tree := (.split [o19x969, o19x845, o19x876, o19x1090,
    o19x1060, o19x1081, o19x1063, o19x1064, o19x932,
    o19x1536, o19x1027, o19x980, o19x1068, o19x1053, o19x1095, o19x928, o19x1056] q19x1f3Part0000
    q19x1f3Part0001 q19x1f3Part0006 q19x1f3Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0013 : Tree := (.leaf [o19x1093])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0014 : Tree := (.leaf [o19x1104])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0015 : Tree := (.leaf [o19x1104])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0016 : Tree := (.leaf [o19x1093])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0017 : Tree := (.leaf [o19x1104])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0018 : Tree := (.leaf [o19x1104])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0019 : Tree := (.leaf [o19x928])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0020 : Tree := (.split [] q19x1f3Part0016 q19x1f3Part0017
    q19x1f3Part0018 q19x1f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0021 : Tree := (.split [o19x845, o19x876, o19x1102, o19x940,
    o19x1090, o19x941, o19x1081, o19x1064, o19x932,
   o19x1048, o19x1027, o19x964, o19x1538, o19x1053, o19x1095, o19x1056] q19x1f3Part0013
    q19x1f3Part0014 q19x1f3Part0015 q19x1f3Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0022 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0023 : Tree := (.leaf [o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0024 : Tree := (.leaf [o19x1280])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0025 : Tree := (.leaf [o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0026 : Tree := (.split [o19x845] q19x1f3Part0022
    q19x1f3Part0023 q19x1f3Part0024 q19x1f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0027 : Tree := (.leaf [o19x845,o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0028 : Tree := (.leaf [o19x923,o19x1280])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0029 : Tree := (.leaf
    [o19x1280,o19x1375,o19x1299,o19x1543,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0030 : Tree := (.split [o19x1303, o19x969, o19x935, o19x1274,
    o19x893, o19x945, o19x1081, o19x1198, o19x1064,
   o19x1302, o19x1536, o19x1539, o19x1540, o19x1541, o19x1542, o19x1095, o19x1382, o19x1012,
   o19x1351] q19x1f3Part0026 q19x1f3Part0027 q19x1f3Part0028 q19x1f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0031 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0032 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0035 : Tree := (.split [o19x876, o19x1060, o19x1118]
    q19x1f3Part0031 q19x1f3Part0032 q19x1f3Part0033 q19x1f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0036 : Tree := (.leaf [o19x1118])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0037 : Tree := (.leaf [o19x928])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0038 : Tree := (.leaf [o19x1231])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0039 : Tree := (.leaf [o19x1118])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0040 : Tree := (.split [o19x845,o19x1060] q19x1f3Part0036
    q19x1f3Part0037 q19x1f3Part0038 q19x1f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0041 : Tree := (.leaf [o19x1231,o19x1375,o19x1152,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0043 : Tree := (.leaf [o19x1231])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0044 : Tree := (.leaf [o19x1231])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0045 : Tree := (.leaf [o19x1231])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0046 : Tree := (.split [o19x1172,o19x1060,o19x1375,o19x1545]
    q19x1f3Part0042 q19x1f3Part0043 q19x1f3Part0044 q19x1f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0047 : Tree := (.split [o19x1303, o19x969, o19x1274, o19x945,
    o19x1405, o19x1081, o19x1420, o19x1421, o19x1114,
   o19x1198, o19x1064, o19x1299, o19x1536, o19x1537, o19x1541, o19x1543, o19x1542, o19x1360,
   o19x1382, o19x1544] q19x1f3Part0035 q19x1f3Part0040 q19x1f3Part0041 q19x1f3Part0046)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0048 : Tree := (.split [o19x921, o19x967, o19x888, o19x933,
    o19x1074, o19x1098, o19x1289, o19x820,
    o19x852, o19x1062, o19x1115, o19x943, o19x899, o19x1065, o19x1526, o19x1527, o19x1528,
    o19x1529, o19x1530, o19x914, o19x1531, o19x1532, o19x1533, o19x1534, o19x1535] q19x1f3Part0012
    q19x1f3Part0021 q19x1f3Part0030 q19x1f3Part0047)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0049 : Tree := (.leaf [o19x921, o19x967, o19x761, o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0050 : Tree := (.leaf [o19x921,o19x967,o19x844,o19x761])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0051 : Tree := (.leaf
    [o19x1303,o19x1078,o19x761,o19x1387,o19x1388])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0052 : Tree := (.leaf
    [o19x921,o19x967,o19x1303,o19x1276,o19x933,o19x1238,o19x1280,o19x1550,o19x1532,o19x1551])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0053 : Tree := (.split [o19x969, o19x845, o19x1079, o19x876,
    o19x935, o19x1282, o19x945, o19x1289, o19x1088,
   o19x947, o19x937, o19x1104, o19x1062, o19x1399, o19x1546, o19x960, o19x1092, o19x939, o19x968,
   o19x1302, o19x1065, o19x859, o19x964, o19x1547, o19x1548, o19x1069, o19x965, o19x1549,
   o19x1056, o19x1109] q19x1f3Part0049 q19x1f3Part0050 q19x1f3Part0051 q19x1f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0054 : Tree := (.leaf [o19x921, o19x967, o19x969, o19x935,
    o19x1274,
   o19x893, o19x939, o19x1539, o19x1555, o19x1549])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0055 : Tree := (.leaf
    [o19x969,o19x1078,o19x1079,o19x1120,o19x1387])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0056 : Tree := (.leaf [o19x921,o19x967,o19x1190,o19x1119])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0057 : Tree := (.leaf [o19x921,o19x967,o19x1119,o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0058 : Tree := (.split [o19x1303, o19x1191, o19x1221,
    o19x1388, o19x1276, o19x1287, o19x1395, o19x1279,
   o19x945, o19x1289, o19x941, o19x1104, o19x1399, o19x1280, o19x960, o19x1375, o19x1092,
   o19x1552, o19x968, o19x1302, o19x1378, o19x1411, o19x1300, o19x1550, o19x1369, o19x1553,
   o19x1382, o19x1209, o19x1554, o19x1301] q19x1f3Part0054 q19x1f3Part0055 q19x1f3Part0056
    q19x1f3Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0059 : Tree := (.leaf [o19x888])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0060 : Tree := (.leaf [o19x888])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0061 : Tree := (.leaf [o19x888])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0063 : Tree := (.split [o19x820, o19x1062, o19x1374,
    o19x1543] q19x1f3Part0059 q19x1f3Part0060 q19x1f3Part0061 q19x1f3Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0064 : Tree := (.leaf [o19x888,o19x1062,o19x1543,o19x802])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0065 : Tree := (.leaf [o19x1047])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0066 : Tree := (.leaf [o19x888])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0067 : Tree := (.leaf [o19x1271])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0068 : Tree := (.leaf [o19x1047])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0069 : Tree := (.split [o19x1191,o19x1374] q19x1f3Part0065
    q19x1f3Part0066 q19x1f3Part0067 q19x1f3Part0068)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0072 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0073 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0074 : Tree := (.split [o19x1221,o19x1374,o19x1047]
    q19x1f3Part0070 q19x1f3Part0071 q19x1f3Part0072 q19x1f3Part0073)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0075 : Tree := (.split [o19x1303,
   o19x969, o19x933, o19x1098, o19x1289, o19x852, o19x1419, o19x1113, o19x1390, o19x1115,
   o19x963, o19x1377, o19x1536, o19x1537, o19x1069, o19x1541, o19x1031, o19x1545, o19x1544,
   o19x1563] q19x1f3Part0063 q19x1f3Part0064 q19x1f3Part0069 q19x1f3Part0074)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0076 : Tree := (.leaf [o19x1062, o19x939, o19x963, o19x1541,
    o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0077 : Tree := (.leaf [o19x1263,o19x939])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0078 : Tree := (.leaf [o19x1191,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0079 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0080 : Tree := (.leaf [o19x939])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0081 : Tree := (.leaf [o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0082 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0083 : Tree := (.split [o19x1191] q19x1f3Part0079
    q19x1f3Part0080 q19x1f3Part0081 q19x1f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0084 : Tree := (.split [o19x1303, o19x969, o19x1276, o19x933,
    o19x1238, o19x1289, o19x852, o19x1390, o19x968,
   o19x1377, o19x1537, o19x1069, o19x1402, o19x1335, o19x1031, o19x1532, o19x1564, o19x1544,
   o19x1563] q19x1f3Part0076 q19x1f3Part0077 q19x1f3Part0078 q19x1f3Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0085 : Tree := (.leaf [o19x1271])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0086 : Tree := (.leaf [o19x960])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0087 : Tree := (.leaf [o19x960])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0088 : Tree := (.leaf [o19x1271])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0089 : Tree := (.split [] q19x1f3Part0085 q19x1f3Part0086
    q19x1f3Part0087 q19x1f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0090 : Tree := (.leaf [o19x960])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0091 : Tree := (.leaf [o19x960])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0092 : Tree := (.leaf [o19x1271])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0093 : Tree := (.split [o19x1191, o19x1409, o19x1221,
    o19x1281, o19x1282, o19x1398, o19x1390, o19x1377,
   o19x1364, o19x1273, o19x1366, o19x1402, o19x1369, o19x1565, o19x1349, o19x1301] q19x1f3Part0089
    q19x1f3Part0090 q19x1f3Part0091 q19x1f3Part0092)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0094 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0095 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0097 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0098 : Tree := (.split [o19x969] q19x1f3Part0094
    q19x1f3Part0095 q19x1f3Part0096 q19x1f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0099 : Tree := (.leaf [o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0100 : Tree := (.leaf [o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0101 : Tree := (.leaf [o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0102 : Tree := (.leaf [o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0103 : Tree := (.split [o19x969] q19x1f3Part0099
    q19x1f3Part0100 q19x1f3Part0101 q19x1f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0104 : Tree := (.leaf [o19x1119,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0105 : Tree := (.leaf [o19x969,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0106 : Tree := (.split [o19x1303, o19x1191, o19x1221,
    o19x1398, o19x1374, o19x1390, o19x1376, o19x1377,
   o19x1537, o19x1273, o19x1366, o19x1402, o19x1271, o19x1369, o19x1383, o19x1349, o19x1311]
    q19x1f3Part0098 q19x1f3Part0103 q19x1f3Part0104 q19x1f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0107 : Tree := (.split [o19x921, o19x967, o19x1231, o19x1274,
    o19x1172, o19x945, o19x1386, o19x1405, o19x1239,
   o19x1080, o19x1420, o19x1198, o19x1375, o19x1378, o19x1556, o19x1539, o19x1248, o19x1527,
   o19x1557, o19x1558, o19x1531, o19x1559, o19x1560, o19x1561, o19x1562] q19x1f3Part0075
    q19x1f3Part0084 q19x1f3Part0093 q19x1f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x1f3Part0108 : Tree := (.split [] q19x1f3Part0048 q19x1f3Part0053
    q19x1f3Part0058 q19x1f3Part0107)

/-- Generated certificate tree. -/
noncomputable def q19x1f3 : Tree := q19x1f3Part0108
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
