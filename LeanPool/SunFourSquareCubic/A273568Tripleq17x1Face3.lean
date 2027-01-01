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


/-- Subdivision tree `q17x1f3` for the tripleq17x1face3 case. -/
noncomputable def q17x1f3_part_0000 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0001 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0002 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0003 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0004 : Tree := (.split [o17x899, o17x813, o17x838, o17x853,
    o17x1004, o17x750, o17x869, o17x770] q17x1f3_part_0000 q17x1f3_part_0001 q17x1f3_part_0002
    q17x1f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0005 : Tree := (.leaf [o17x740, o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0006 : Tree := (.leaf [o17x740,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0007 : Tree := (.leaf [o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0008 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0009 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0011 : Tree := (.split [o17x1186] q17x1f3_part_0007
    q17x1f3_part_0008 q17x1f3_part_0009 q17x1f3_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0012 : Tree := (.leaf [o17x1186,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0013 : Tree := (.split [o17x813, o17x838, o17x919, o17x853,
    o17x1004, o17x750, o17x770, o17x889] q17x1f3_part_0005 q17x1f3_part_0006 q17x1f3_part_0011
    q17x1f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0014 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0015 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0016 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0018 : Tree := (.split [o17x813, o17x1292, o17x770]
    q17x1f3_part_0014 q17x1f3_part_0015 q17x1f3_part_0016 q17x1f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0020 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0021 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0023 : Tree := (.split [o17x813,o17x838,o17x770]
    q17x1f3_part_0019 q17x1f3_part_0020 q17x1f3_part_0021 q17x1f3_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0024 : Tree := (.leaf [o17x838,o17x879,o17x1413,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0025 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0026 : Tree := (.leaf [o17x813,o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0027 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0028 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0029 : Tree := (.split [o17x1292,o17x1413,o17x770,o17x1414]
    q17x1f3_part_0025 q17x1f3_part_0026 q17x1f3_part_0027 q17x1f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0030 : Tree := (.split [o17x1186, o17x899, o17x1004, o17x818,
    o17x1407, o17x1303, o17x1408, o17x1409, o17x1410,
   o17x1411, o17x1412] q17x1f3_part_0018 q17x1f3_part_0023 q17x1f3_part_0024 q17x1f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0031 : Tree := (.leaf [o17x813, o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0032 : Tree := (.leaf [o17x813,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0033 : Tree := (.leaf [o17x1413,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0034 : Tree := (.leaf [o17x1413,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0035 : Tree := (.split [o17x838, o17x1173, o17x1414]
    q17x1f3_part_0031 q17x1f3_part_0032 q17x1f3_part_0033 q17x1f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0036 : Tree := (.leaf [o17x838,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0037 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0038 : Tree := (.leaf [o17x1413])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0039 : Tree := (.leaf [o17x1413])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0040 : Tree := (.split [o17x813,o17x750] q17x1f3_part_0036
    q17x1f3_part_0037 q17x1f3_part_0038 q17x1f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0041 : Tree := (.leaf [o17x868,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0043 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0044 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0045 : Tree := (.split [o17x1173,o17x1413,o17x1414]
    q17x1f3_part_0041 q17x1f3_part_0042 q17x1f3_part_0043 q17x1f3_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0046 : Tree := (.leaf [o17x780,o17x1017])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0047 : Tree := (.leaf [o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0048 : Tree := (.leaf [o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0049 : Tree := (.leaf [o17x1061,o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0050 : Tree := (.split [o17x1173,o17x1413,o17x1415,o17x1414]
    q17x1f3_part_0046 q17x1f3_part_0047 q17x1f3_part_0048 q17x1f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0051 : Tree := (.split [o17x1186, o17x899, o17x853, o17x1172,
    o17x1004, o17x1292, o17x1407, o17x1303, o17x1409,
   o17x1410, o17x770] q17x1f3_part_0035 q17x1f3_part_0040 q17x1f3_part_0045 q17x1f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0052 : Tree := (.split [o17x877, o17x900, o17x784, o17x1029,
    o17x1030, o17x880, o17x881, o17x897,
    o17x1023, o17x1003, o17x1021, o17x799, o17x1037, o17x1006, o17x1400, o17x1026, o17x1401,
    o17x1402, o17x1403, o17x1404, o17x932, o17x1405, o17x1406, o17x831, o17x996] q17x1f3_part_0004
    q17x1f3_part_0013 q17x1f3_part_0030 q17x1f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0053 : Tree := (.leaf [o17x877,
   o17x900, o17x739, o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0054 : Tree := (.leaf [o17x877,o17x900,o17x812,o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0055 : Tree := (.leaf
    [o17x1186,o17x1001,o17x739,o17x1275,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0056 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0057 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0058 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0059 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0060 : Tree := (.split [o17x877,o17x900,o17x1186,o17x1425]
    q17x1f3_part_0056 q17x1f3_part_0057 q17x1f3_part_0058 q17x1f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0061 : Tree := (.split [o17x899, o17x813, o17x1002, o17x838,
    o17x923, o17x990, o17x1021, o17x1004, o17x818,
   o17x1199, o17x1416, o17x852, o17x1019, o17x841, o17x863, o17x1206, o17x1417, o17x1418,
   o17x1008, o17x1025, o17x1419, o17x1420, o17x1179, o17x1405, o17x912, o17x1421, o17x1422,
   o17x837, o17x996, o17x896, o17x915, o17x1423, o17x982, o17x1424, o17x892] q17x1f3_part_0053
    q17x1f3_part_0054 q17x1f3_part_0055 q17x1f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0062 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0063 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0064 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0065 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0066 : Tree := (.split [o17x877, o17x900, o17x899, o17x1435]
    q17x1f3_part_0062 q17x1f3_part_0063 q17x1f3_part_0064 q17x1f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0067 : Tree := (.leaf
    [o17x899,o17x1001,o17x1002,o17x1041,o17x1275])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0068 : Tree := (.leaf [o17x877,o17x900,o17x1108,o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0069 : Tree := (.leaf [o17x877,o17x900,o17x1040,o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0070 : Tree := (.split [o17x1186, o17x1109, o17x1134,
    o17x1276, o17x1208, o17x911, o17x1292, o17x1277,
   o17x1111, o17x1264, o17x1413, o17x1146, o17x1290, o17x1130, o17x1183, o17x1426, o17x1427,
   o17x1428, o17x1131, o17x1201, o17x1429, o17x1430, o17x1185, o17x1266, o17x1203, o17x1431,
   o17x1281, o17x1009, o17x1432, o17x889, o17x1433, o17x1300, o17x918, o17x1167, o17x1434]
    q17x1f3_part_0066 q17x1f3_part_0067 q17x1f3_part_0068 q17x1f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0071 : Tree := (.leaf [o17x770, o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0072 : Tree := (.leaf [o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0073 : Tree := (.leaf [o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0074 : Tree := (.leaf [o17x1079,o17x1288])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0075 : Tree := (.split [o17x880, o17x1416, o17x1441,
    o17x1409] q17x1f3_part_0071 q17x1f3_part_0072 q17x1f3_part_0073 q17x1f3_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0076 : Tree := (.leaf [o17x784,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0077 : Tree := (.leaf [o17x784,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0079 : Tree := (.leaf [o17x1441,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0080 : Tree := (.split [o17x880,o17x1416,o17x1409]
    q17x1f3_part_0076 q17x1f3_part_0077 q17x1f3_part_0078 q17x1f3_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0081 : Tree := (.leaf [o17x1416])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0082 : Tree := (.leaf [o17x1416])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0083 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0084 : Tree := (.leaf [o17x1134,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0085 : Tree := (.split [o17x1109,o17x1051] q17x1f3_part_0081
    q17x1f3_part_0082 q17x1f3_part_0083 q17x1f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0086 : Tree := (.leaf [o17x1416,o17x1441])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0087 : Tree := (.leaf [o17x1416,o17x1441])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0088 : Tree := (.leaf [o17x1109,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0089 : Tree := (.leaf [o17x1109,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0090 : Tree := (.split [o17x1134,o17x880,o17x1409]
    q17x1f3_part_0086 q17x1f3_part_0087 q17x1f3_part_0088 q17x1f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0091 : Tree := (.split [o17x1186,
   o17x899, o17x1147, o17x881, o17x1021, o17x1440, o17x1277, o17x1037, o17x994, o17x1401,
   o17x1061] q17x1f3_part_0075 q17x1f3_part_0080 q17x1f3_part_0085 q17x1f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0092 : Tree := (.leaf [o17x784,
   o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0093 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0094 : Tree := (.leaf [o17x1109,o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0095 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0096 : Tree := (.split [o17x1021, o17x1416, o17x1061,
    o17x1409] q17x1f3_part_0092 q17x1f3_part_0093 q17x1f3_part_0094 q17x1f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0097 : Tree := (.leaf [o17x1168,o17x1134,o17x1416,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0099 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0100 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0102 : Tree := (.split [o17x1109,o17x1134,o17x1061]
    q17x1f3_part_0098 q17x1f3_part_0099 q17x1f3_part_0100 q17x1f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0104 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0105 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0106 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0107 : Tree := (.split [o17x1109,o17x1021,o17x1061]
    q17x1f3_part_0103 q17x1f3_part_0104 q17x1f3_part_0105 q17x1f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0108 : Tree := (.split [o17x1186, o17x899, o17x1440,
    o17x1277, o17x1111, o17x1037, o17x994, o17x1442, o17x1401,
   o17x1435, o17x1443] q17x1f3_part_0096 q17x1f3_part_0097 q17x1f3_part_0102 q17x1f3_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0109 : Tree := (.leaf [o17x899, o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0111 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0112 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0113 : Tree := (.leaf [o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0114 : Tree := (.split [o17x899] q17x1f3_part_0110
    q17x1f3_part_0111 q17x1f3_part_0112 q17x1f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0115 : Tree := (.leaf [o17x1040,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0116 : Tree := (.leaf [o17x1040,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0117 : Tree := (.split [o17x1109, o17x1207, o17x1134,
    o17x1147, o17x1277, o17x1051, o17x1061, o17x1179] q17x1f3_part_0109 q17x1f3_part_0114
    q17x1f3_part_0115 q17x1f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0118 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0119 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0120 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0121 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0122 : Tree := (.split [o17x1186, o17x1109, o17x1134,
    o17x1147, o17x1277, o17x1051, o17x1159, o17x1061] q17x1f3_part_0118 q17x1f3_part_0119
    q17x1f3_part_0120 q17x1f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0123 : Tree := (.split [o17x877, o17x900, o17x1081, o17x1029,
    o17x1030, o17x897, o17x1172, o17x1173, o17x1023,
   o17x1099, o17x1292, o17x1005, o17x1303, o17x991, o17x1125, o17x1220, o17x1430, o17x1436,
   o17x1266, o17x1404, o17x1437, o17x1410, o17x1295, o17x1438, o17x1439] q17x1f3_part_0091
    q17x1f3_part_0108 q17x1f3_part_0117 q17x1f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f3_part_0124 : Tree := (.split [] q17x1f3_part_0052 q17x1f3_part_0061
    q17x1f3_part_0070 q17x1f3_part_0123)

/-- Generated certificate tree. -/
noncomputable def q17x1f3 : Tree := q17x1f3_part_0124
theorem okq17x1f3 : (covered 17 dirs17 (0, 4, 4) (0, -1, 0) (1, 0, 1) q17x1f3 |||
  (sunMask% [
      "2z25/1080090000001z26/8z44/4z24/4z11/82000000101z15/2z113/24000002z1148/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
