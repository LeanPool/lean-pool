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
noncomputable def q17x1f3Part0000 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0001 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0002 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0003 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0004 : Tree := (.split [o17x899, o17x813, o17x838, o17x853,
    o17x1004, o17x750, o17x869, o17x770] q17x1f3Part0000 q17x1f3Part0001 q17x1f3Part0002
    q17x1f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0005 : Tree := (.leaf [o17x740, o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0006 : Tree := (.leaf [o17x740,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0007 : Tree := (.leaf [o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0008 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0009 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0011 : Tree := (.split [o17x1186] q17x1f3Part0007
    q17x1f3Part0008 q17x1f3Part0009 q17x1f3Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0012 : Tree := (.leaf [o17x1186,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0013 : Tree := (.split [o17x813, o17x838, o17x919, o17x853,
    o17x1004, o17x750, o17x770, o17x889] q17x1f3Part0005 q17x1f3Part0006 q17x1f3Part0011
    q17x1f3Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0014 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0015 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0016 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0018 : Tree := (.split [o17x813, o17x1292, o17x770]
    q17x1f3Part0014 q17x1f3Part0015 q17x1f3Part0016 q17x1f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0020 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0021 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0023 : Tree := (.split [o17x813,o17x838,o17x770]
    q17x1f3Part0019 q17x1f3Part0020 q17x1f3Part0021 q17x1f3Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0024 : Tree := (.leaf [o17x838,o17x879,o17x1413,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0025 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0026 : Tree := (.leaf [o17x813,o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0027 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0028 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0029 : Tree := (.split [o17x1292,o17x1413,o17x770,o17x1414]
    q17x1f3Part0025 q17x1f3Part0026 q17x1f3Part0027 q17x1f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0030 : Tree := (.split [o17x1186, o17x899, o17x1004, o17x818,
    o17x1407, o17x1303, o17x1408, o17x1409, o17x1410,
   o17x1411, o17x1412] q17x1f3Part0018 q17x1f3Part0023 q17x1f3Part0024 q17x1f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0031 : Tree := (.leaf [o17x813, o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0032 : Tree := (.leaf [o17x813,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0033 : Tree := (.leaf [o17x1413,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0034 : Tree := (.leaf [o17x1413,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0035 : Tree := (.split [o17x838, o17x1173, o17x1414]
    q17x1f3Part0031 q17x1f3Part0032 q17x1f3Part0033 q17x1f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0036 : Tree := (.leaf [o17x838,o17x869])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0037 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0038 : Tree := (.leaf [o17x1413])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0039 : Tree := (.leaf [o17x1413])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0040 : Tree := (.split [o17x813,o17x750] q17x1f3Part0036
    q17x1f3Part0037 q17x1f3Part0038 q17x1f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0041 : Tree := (.leaf [o17x868,o17x1415])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0043 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0044 : Tree := (.leaf [o17x1081,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0045 : Tree := (.split [o17x1173,o17x1413,o17x1414]
    q17x1f3Part0041 q17x1f3Part0042 q17x1f3Part0043 q17x1f3Part0044)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0046 : Tree := (.leaf [o17x780,o17x1017])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0047 : Tree := (.leaf [o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0048 : Tree := (.leaf [o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0049 : Tree := (.leaf [o17x1061,o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0050 : Tree := (.split [o17x1173,o17x1413,o17x1415,o17x1414]
    q17x1f3Part0046 q17x1f3Part0047 q17x1f3Part0048 q17x1f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0051 : Tree := (.split [o17x1186, o17x899, o17x853, o17x1172,
    o17x1004, o17x1292, o17x1407, o17x1303, o17x1409,
   o17x1410, o17x770] q17x1f3Part0035 q17x1f3Part0040 q17x1f3Part0045 q17x1f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0052 : Tree := (.split [o17x877, o17x900, o17x784, o17x1029,
    o17x1030, o17x880, o17x881, o17x897,
    o17x1023, o17x1003, o17x1021, o17x799, o17x1037, o17x1006, o17x1400, o17x1026, o17x1401,
    o17x1402, o17x1403, o17x1404, o17x932, o17x1405, o17x1406, o17x831, o17x996] q17x1f3Part0004
    q17x1f3Part0013 q17x1f3Part0030 q17x1f3Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0053 : Tree := (.leaf [o17x877,
   o17x900, o17x739, o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0054 : Tree := (.leaf [o17x877,o17x900,o17x812,o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0055 : Tree := (.leaf
    [o17x1186,o17x1001,o17x739,o17x1275,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0056 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0057 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0058 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0059 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0060 : Tree := (.split [o17x877,o17x900,o17x1186,o17x1425]
    q17x1f3Part0056 q17x1f3Part0057 q17x1f3Part0058 q17x1f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0061 : Tree := (.split [o17x899, o17x813, o17x1002, o17x838,
    o17x923, o17x990, o17x1021, o17x1004, o17x818,
   o17x1199, o17x1416, o17x852, o17x1019, o17x841, o17x863, o17x1206, o17x1417, o17x1418,
   o17x1008, o17x1025, o17x1419, o17x1420, o17x1179, o17x1405, o17x912, o17x1421, o17x1422,
   o17x837, o17x996, o17x896, o17x915, o17x1423, o17x982, o17x1424, o17x892] q17x1f3Part0053
    q17x1f3Part0054 q17x1f3Part0055 q17x1f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0062 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0063 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0064 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0065 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0066 : Tree := (.split [o17x877, o17x900, o17x899, o17x1435]
    q17x1f3Part0062 q17x1f3Part0063 q17x1f3Part0064 q17x1f3Part0065)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0067 : Tree := (.leaf
    [o17x899,o17x1001,o17x1002,o17x1041,o17x1275])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0068 : Tree := (.leaf [o17x877,o17x900,o17x1108,o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0069 : Tree := (.leaf [o17x877,o17x900,o17x1040,o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0070 : Tree := (.split [o17x1186, o17x1109, o17x1134,
    o17x1276, o17x1208, o17x911, o17x1292, o17x1277,
   o17x1111, o17x1264, o17x1413, o17x1146, o17x1290, o17x1130, o17x1183, o17x1426, o17x1427,
   o17x1428, o17x1131, o17x1201, o17x1429, o17x1430, o17x1185, o17x1266, o17x1203, o17x1431,
   o17x1281, o17x1009, o17x1432, o17x889, o17x1433, o17x1300, o17x918, o17x1167, o17x1434]
    q17x1f3Part0066 q17x1f3Part0067 q17x1f3Part0068 q17x1f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0071 : Tree := (.leaf [o17x770, o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0072 : Tree := (.leaf [o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0073 : Tree := (.leaf [o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0074 : Tree := (.leaf [o17x1079,o17x1288])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0075 : Tree := (.split [o17x880, o17x1416, o17x1441,
    o17x1409] q17x1f3Part0071 q17x1f3Part0072 q17x1f3Part0073 q17x1f3Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0076 : Tree := (.leaf [o17x784,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0077 : Tree := (.leaf [o17x784,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0079 : Tree := (.leaf [o17x1441,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0080 : Tree := (.split [o17x880,o17x1416,o17x1409]
    q17x1f3Part0076 q17x1f3Part0077 q17x1f3Part0078 q17x1f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0081 : Tree := (.leaf [o17x1416])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0082 : Tree := (.leaf [o17x1416])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0083 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0084 : Tree := (.leaf [o17x1134,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0085 : Tree := (.split [o17x1109,o17x1051] q17x1f3Part0081
    q17x1f3Part0082 q17x1f3Part0083 q17x1f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0086 : Tree := (.leaf [o17x1416,o17x1441])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0087 : Tree := (.leaf [o17x1416,o17x1441])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0088 : Tree := (.leaf [o17x1109,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0089 : Tree := (.leaf [o17x1109,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0090 : Tree := (.split [o17x1134,o17x880,o17x1409]
    q17x1f3Part0086 q17x1f3Part0087 q17x1f3Part0088 q17x1f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0091 : Tree := (.split [o17x1186,
   o17x899, o17x1147, o17x881, o17x1021, o17x1440, o17x1277, o17x1037, o17x994, o17x1401,
   o17x1061] q17x1f3Part0075 q17x1f3Part0080 q17x1f3Part0085 q17x1f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0092 : Tree := (.leaf [o17x784,
   o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0093 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0094 : Tree := (.leaf [o17x1109,o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0095 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0096 : Tree := (.split [o17x1021, o17x1416, o17x1061,
    o17x1409] q17x1f3Part0092 q17x1f3Part0093 q17x1f3Part0094 q17x1f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0097 : Tree := (.leaf [o17x1168,o17x1134,o17x1416,o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0099 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0100 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0102 : Tree := (.split [o17x1109,o17x1134,o17x1061]
    q17x1f3Part0098 q17x1f3Part0099 q17x1f3Part0100 q17x1f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0104 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0105 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0106 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0107 : Tree := (.split [o17x1109,o17x1021,o17x1061]
    q17x1f3Part0103 q17x1f3Part0104 q17x1f3Part0105 q17x1f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0108 : Tree := (.split [o17x1186, o17x899, o17x1440,
    o17x1277, o17x1111, o17x1037, o17x994, o17x1442, o17x1401,
   o17x1435, o17x1443] q17x1f3Part0096 q17x1f3Part0097 q17x1f3Part0102 q17x1f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0109 : Tree := (.leaf [o17x899, o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0111 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0112 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0113 : Tree := (.leaf [o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0114 : Tree := (.split [o17x899] q17x1f3Part0110
    q17x1f3Part0111 q17x1f3Part0112 q17x1f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0115 : Tree := (.leaf [o17x1040,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0116 : Tree := (.leaf [o17x1040,o17x1159])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0117 : Tree := (.split [o17x1109, o17x1207, o17x1134,
    o17x1147, o17x1277, o17x1051, o17x1061, o17x1179] q17x1f3Part0109 q17x1f3Part0114
    q17x1f3Part0115 q17x1f3Part0116)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0118 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0119 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0120 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0121 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0122 : Tree := (.split [o17x1186, o17x1109, o17x1134,
    o17x1147, o17x1277, o17x1051, o17x1159, o17x1061] q17x1f3Part0118 q17x1f3Part0119
    q17x1f3Part0120 q17x1f3Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0123 : Tree := (.split [o17x877, o17x900, o17x1081, o17x1029,
    o17x1030, o17x897, o17x1172, o17x1173, o17x1023,
   o17x1099, o17x1292, o17x1005, o17x1303, o17x991, o17x1125, o17x1220, o17x1430, o17x1436,
   o17x1266, o17x1404, o17x1437, o17x1410, o17x1295, o17x1438, o17x1439] q17x1f3Part0091
    q17x1f3Part0108 q17x1f3Part0117 q17x1f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f3Part0124 : Tree := (.split [] q17x1f3Part0052 q17x1f3Part0061
    q17x1f3Part0070 q17x1f3Part0123)

/-- Generated certificate tree. -/
noncomputable def q17x1f3 : Tree := q17x1f3Part0124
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
