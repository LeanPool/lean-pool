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


/-- Subdivision tree `q19x1f5` for the tripleq19x1face5 case. -/
noncomputable def q19x1f5_part_0000 : Tree := (.leaf [o19x1296, o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0001 : Tree := (.leaf [o19x761,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0002 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0004 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0005 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0006 : Tree := (.split [o19x1296] q19x1f5_part_0002
    q19x1f5_part_0003 q19x1f5_part_0004 q19x1f5_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0007 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0008 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0009 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0010 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0011 : Tree := (.split [o19x1296] q19x1f5_part_0007
    q19x1f5_part_0008 q19x1f5_part_0009 q19x1f5_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0012 : Tree := (.split [o19x959,
    o19x844, o19x877, o19x946, o19x988, o19x1008, o19x990, o19x992, o19x975, o19x931, o19x1631,
    o19x1022, o19x795, o19x982, o19x996, o19x1455, o19x1054] q19x1f5_part_0000 q19x1f5_part_0001
    q19x1f5_part_0006 q19x1f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0013 : Tree := (.leaf [o19x795])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0014 : Tree := (.leaf [o19x1032])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0015 : Tree := (.leaf [o19x795])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0016 : Tree := (.leaf [o19x1032])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0017 : Tree := (.leaf [o19x795])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0018 : Tree := (.leaf [o19x1032])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0019 : Tree := (.split [] q19x1f5_part_0015 q19x1f5_part_0016
    q19x1f5_part_0017 q19x1f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0020 : Tree := (.leaf [o19x1032])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0021 : Tree := (.split [o19x844, o19x1030, o19x877, o19x935,
    o19x936, o19x946, o19x1008, o19x992, o19x975,
   o19x931, o19x979, o19x1022, o19x982, o19x1632, o19x1099, o19x955] q19x1f5_part_0013
    q19x1f5_part_0014 q19x1f5_part_0019 q19x1f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0022 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0023 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0026 : Tree := (.split [o19x877, o19x988, o19x1037]
    q19x1f5_part_0022 q19x1f5_part_0023 q19x1f5_part_0024 q19x1f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0027 : Tree := (.leaf [o19x1037])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0028 : Tree := (.leaf [o19x795])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0029 : Tree := (.leaf [o19x1037])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0030 : Tree := (.leaf [o19x1227])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0031 : Tree := (.split [o19x844,o19x988] q19x1f5_part_0027
    q19x1f5_part_0028 q19x1f5_part_0029 q19x1f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0033 : Tree := (.leaf [o19x1227])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0034 : Tree := (.leaf [o19x1227])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0035 : Tree := (.leaf [o19x1227])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0036 : Tree := (.split [o19x1173,o19x988,o19x1319,o19x1477]
    q19x1f5_part_0032 q19x1f5_part_0033 q19x1f5_part_0034 q19x1f5_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0037 : Tree := (.leaf [o19x1227,o19x1319,o19x1477,o19x1162])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0038 : Tree := (.split [o19x1296, o19x959, o19x1275,
    o19x1346, o19x961, o19x1008, o19x1317, o19x1034, o19x1353,
   o19x1200, o19x992, o19x1292, o19x1476, o19x1474, o19x1325, o19x1461, o19x1410, o19x1456,
   o19x1479, o19x1471] q19x1f5_part_0026 q19x1f5_part_0031 q19x1f5_part_0036 q19x1f5_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0039 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0040 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0041 : Tree := (.leaf [o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0042 : Tree := (.leaf [o19x1285])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0043 : Tree := (.split [o19x844] q19x1f5_part_0039
    q19x1f5_part_0040 q19x1f5_part_0041 q19x1f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0044 : Tree := (.leaf [o19x844,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0045 : Tree := (.leaf
    [o19x1285,o19x1319,o19x1484,o19x1461,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0046 : Tree := (.leaf [o19x922,o19x1285])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0047 : Tree := (.split [o19x1296, o19x959, o19x940, o19x1275,
    o19x894, o19x961, o19x1008, o19x1200, o19x992,
   o19x1295, o19x1476, o19x1022, o19x1325, o19x1410, o19x1083, o19x1633, o19x1456, o19x1471,
   o19x1634] q19x1f5_part_0043 q19x1f5_part_0044 q19x1f5_part_0045 q19x1f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0048 : Tree := (.split [o19x1018, o19x957, o19x883, o19x934,
    o19x1298, o19x819, o19x1002, o19x1026,
    o19x850, o19x989, o19x938, o19x898, o19x991, o19x993, o19x1625, o19x911, o19x1445, o19x1626,
    o19x1478, o19x1627, o19x1628, o19x1629, o19x1501, o19x1462, o19x1630] q19x1f5_part_0012
    q19x1f5_part_0021 q19x1f5_part_0038 q19x1f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0049 : Tree := (.leaf [o19x1018, o19x957, o19x761, o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0050 : Tree := (.leaf [o19x921,o19x957,o19x845,o19x761])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0051 : Tree := (.leaf
    [o19x1018,o19x957,o19x1296,o19x1281,o19x934,o19x1237,o19x1285,o19x1625,o19x1641,o19x1642])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0052 : Tree := (.leaf
    [o19x1296,o19x1006,o19x762,o19x1330,o19x1331])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0053 : Tree := (.split [o19x959, o19x844, o19x1007, o19x877,
    o19x935, o19x1288, o19x946, o19x1277, o19x1016,
   o19x948, o19x942, o19x1032, o19x989, o19x1635, o19x1636, o19x970, o19x944, o19x1637, o19x958,
   o19x1295, o19x993, o19x954, o19x1638, o19x982, o19x1639, o19x997, o19x864, o19x955, o19x1640,
   o19x1041] q19x1f5_part_0049 q19x1f5_part_0050 q19x1f5_part_0051 q19x1f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0054 : Tree := (.leaf [o19x883])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0055 : Tree := (.leaf [o19x883])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0057 : Tree := (.leaf [o19x883])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0058 : Tree := (.split [o19x819, o19x989, o19x1318, o19x1479]
    q19x1f5_part_0054 q19x1f5_part_0055 q19x1f5_part_0056 q19x1f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0059 : Tree := (.leaf [o19x883,o19x989,o19x796,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0062 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0063 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0064 : Tree := (.split [o19x1220,o19x1318,o19x974]
    q19x1f5_part_0060 q19x1f5_part_0061 q19x1f5_part_0062 q19x1f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0065 : Tree := (.leaf [o19x974])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0066 : Tree := (.leaf [o19x883])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0067 : Tree := (.leaf [o19x974])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0068 : Tree := (.leaf [o19x1161])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0069 : Tree := (.split [o19x1190,o19x1318] q19x1f5_part_0065
    q19x1f5_part_0066 q19x1f5_part_0067 q19x1f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0070 : Tree := (.split [o19x1296,
   o19x959, o19x934, o19x1298, o19x1026, o19x850, o19x1033, o19x1352, o19x1333, o19x991, o19x953,
   o19x1320, o19x1476, o19x1474, o19x1477, o19x1461, o19x1489, o19x1111, o19x997, o19x1456]
    q19x1f5_part_0058 q19x1f5_part_0059 q19x1f5_part_0064 q19x1f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0071 : Tree := (.leaf [o19x989, o19x944, o19x1466, o19x1477,
    o19x1456])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0072 : Tree := (.leaf [o19x1264,o19x944])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0073 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0074 : Tree := (.leaf [o19x944])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0075 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0076 : Tree := (.leaf [o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0077 : Tree := (.split [o19x1190] q19x1f5_part_0073
    q19x1f5_part_0074 q19x1f5_part_0075 q19x1f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0078 : Tree := (.leaf [o19x1190,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0079 : Tree := (.split [o19x1296, o19x959, o19x1281, o19x934,
    o19x1237, o19x1298, o19x850, o19x1333, o19x958,
   o19x1320, o19x1474, o19x1625, o19x1461, o19x1489, o19x1648, o19x997, o19x1344, o19x1103,
   o19x1393] q19x1f5_part_0071 q19x1f5_part_0072 q19x1f5_part_0077 q19x1f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0080 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0081 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0082 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0084 : Tree := (.split [o19x959] q19x1f5_part_0080
    q19x1f5_part_0081 q19x1f5_part_0082 q19x1f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0085 : Tree := (.leaf [o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0086 : Tree := (.leaf [o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0087 : Tree := (.leaf [o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0088 : Tree := (.leaf [o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0089 : Tree := (.split [o19x959] q19x1f5_part_0085
    q19x1f5_part_0086 q19x1f5_part_0087 q19x1f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0090 : Tree := (.leaf [o19x959,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0091 : Tree := (.leaf [o19x1120,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0092 : Tree := (.split [o19x1296, o19x1190, o19x1220,
    o19x1288, o19x1318, o19x1333, o19x1020, o19x1320,
   o19x1272, o19x1307, o19x1431, o19x1367, o19x1326, o19x1649, o19x1344, o19x1161, o19x1313]
    q19x1f5_part_0084 q19x1f5_part_0089 q19x1f5_part_0090 q19x1f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0093 : Tree := (.leaf [o19x1161])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0094 : Tree := (.leaf [o19x970])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0095 : Tree := (.leaf [o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0096 : Tree := (.leaf [o19x970])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0097 : Tree := (.split [] q19x1f5_part_0093 q19x1f5_part_0094
    q19x1f5_part_0095 q19x1f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0098 : Tree := (.leaf [o19x970])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0099 : Tree := (.leaf [o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0100 : Tree := (.leaf [o19x970])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0101 : Tree := (.split [o19x1190, o19x1220, o19x1350,
    o19x1276, o19x1288, o19x1277, o19x1333, o19x1320,
   o19x1272, o19x1307, o19x1408, o19x1293, o19x1650, o19x1310, o19x1344, o19x1313] q19x1f5_part_0097
    q19x1f5_part_0098 q19x1f5_part_0099 q19x1f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0102 : Tree := (.split [o19x1018, o19x957, o19x1227,
    o19x1275, o19x1329, o19x1346, o19x1173, o19x961, o19x1317,
   o19x1240, o19x1009, o19x1200, o19x1319, o19x1321, o19x1643, o19x1445, o19x1644, o19x1454,
   o19x1645, o19x1646, o19x1251, o19x1501, o19x1633, o19x1505, o19x1647] q19x1f5_part_0070
    q19x1f5_part_0079 q19x1f5_part_0092 q19x1f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0103 : Tree := (.leaf [o19x1018, o19x957, o19x959, o19x940,
    o19x1275,
   o19x894, o19x944, o19x1638, o19x1633, o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0104 : Tree := (.leaf
    [o19x959,o19x1006,o19x1007,o19x1119,o19x1330])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0105 : Tree := (.leaf [o19x1018,o19x957,o19x1119,o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0106 : Tree := (.leaf [o19x1018,o19x967,o19x1191,o19x1119])
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0107 : Tree := (.split [o19x1296, o19x1190, o19x1220,
    o19x1331, o19x1276, o19x1286, o19x1338, o19x1284,
   o19x936, o19x1288, o19x946, o19x1032, o19x1285, o19x1636, o19x970, o19x1319, o19x1651,
   o19x1637, o19x958, o19x1295, o19x1321, o19x1355, o19x1204, o19x1652, o19x1293, o19x1653,
   o19x1325, o19x1294, o19x1642, o19x1313] q19x1f5_part_0103 q19x1f5_part_0104 q19x1f5_part_0105
    q19x1f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x1f5_part_0108 : Tree := (.split [] q19x1f5_part_0048 q19x1f5_part_0053
    q19x1f5_part_0102 q19x1f5_part_0107)

/-- Generated certificate tree. -/
noncomputable def q19x1f5 : Tree := q19x1f5_part_0108
theorem okq19x1f5 : (covered 19 dirs19 (0, 4, 4) (0, 0, -1) (1, 1, 0) q19x1f5 |||
  (sunMask% [
      "8z79/2z364/2z65/8z1474/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
