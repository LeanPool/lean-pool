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


/-- Subdivision tree `q19x1f2` for the tripleq19x1face2 case. -/
noncomputable def q19x1f2_part_0000 : Tree := (.leaf [o19x840, o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0001 : Tree := (.leaf [o19x815,o19x1441])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0002 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0003 : Tree := (.leaf [o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0004 : Tree := (.leaf [o19x1443])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0005 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0006 : Tree := (.split [o19x1441,o19x1442] q19x1f2_part_0002
    q19x1f2_part_0003 q19x1f2_part_0004 q19x1f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0007 : Tree := (.leaf [o19x840,o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0008 : Tree := (.split [o19x811, o19x812, o19x813, o19x883,
    o19x763, o19x764, o19x818, o19x767, o19x819,
    o19x773, o19x889, o19x779, o19x992, o19x782, o19x1438, o19x834, o19x835, o19x788, o19x838,
    o19x793, o19x1184, o19x1439] q19x1f2_part_0000 q19x1f2_part_0001 q19x1f2_part_0006
    q19x1f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0009 : Tree := (.leaf [o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0010 : Tree := (.leaf [o19x833])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0013 : Tree := (.split [o19x812, o19x844, o19x813, o19x818,
   o19x788] q19x1f2_part_0009 q19x1f2_part_0010 q19x1f2_part_0011 q19x1f2_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0014 : Tree := (.leaf [o19x812,o19x959,o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0015 : Tree := (.leaf
    [o19x959,o19x844,o19x986,o19x853,o19x1138])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0016 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0017 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0018 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0019 : Tree := (.leaf [o19x834,o19x1443])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0020 : Tree := (.split
    [o19x812,o19x813,o19x818,o19x777,o19x788] q19x1f2_part_0016 q19x1f2_part_0017 q19x1f2_part_0018
    q19x1f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0021 : Tree := (.split [o19x811, o19x1004, o19x814, o19x883,
    o19x763, o19x1045, o19x767, o19x819, o19x847,
   o19x848, o19x1035, o19x773, o19x831, o19x780, o19x782, o19x832, o19x903, o19x887, o19x835,
   o19x1441, o19x978, o19x837, o19x1444, o19x1445, o19x838, o19x793, o19x1446, o19x1447,
   o19x1448, o19x1449, o19x1450, o19x1439, o19x1451] q19x1f2_part_0013 q19x1f2_part_0014
    q19x1f2_part_0015 q19x1f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0022 : Tree := (.leaf [o19x847, o19x848, o19x1181, o19x834])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0023 : Tree := (.leaf [o19x847,o19x986,o19x848,o19x1185])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0024 : Tree := (.leaf [o19x1171,o19x1329,o19x847,o19x986])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0025 : Tree := (.leaf [o19x1171,o19x834])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0026 : Tree := (.split [o19x811, o19x812, o19x763, o19x1045,
    o19x818, o19x773, o19x992, o19x838, o19x793,
   o19x1449, o19x1184] q19x1f2_part_0022 q19x1f2_part_0023 q19x1f2_part_0024 q19x1f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0027 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0028 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0029 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0030 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0031 : Tree := (.split [o19x811, o19x1004, o19x814, o19x1227,
    o19x763, o19x985, o19x1045, o19x847, o19x986,
   o19x848, o19x853, o19x886, o19x831, o19x992, o19x1269, o19x1445, o19x838, o19x793, o19x1449]
    q19x1f2_part_0027 q19x1f2_part_0028 q19x1f2_part_0029 q19x1f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0032 : Tree := (.leaf [o19x1004, o19x814,
   o19x763, o19x818, o19x1449, o19x1451])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0033 : Tree := (.leaf [o19x959,o19x1350,o19x992,o19x1451])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0034 : Tree := (.leaf [o19x1296,o19x959,o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0035 : Tree := (.leaf
    [o19x1169,o19x1060,o19x1463,o19x1449,o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0036 : Tree := (.split [o19x811, o19x1188, o19x1227,
    o19x1171, o19x985, o19x1329, o19x1173, o19x847, o19x986,
   o19x772, o19x886, o19x831, o19x838, o19x1461, o19x1462, o19x1185] q19x1f2_part_0032
    q19x1f2_part_0033 q19x1f2_part_0034 q19x1f2_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0037 : Tree := (.leaf [o19x812, o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0038 : Tree := (.leaf
    [o19x812,o19x763,o19x986,o19x838,o19x1185])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0039 : Tree := (.leaf [o19x1077,o19x772,o19x1180])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0040 : Tree := (.leaf [o19x812,o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0041 : Tree := (.split [o19x811, o19x1188, o19x814, o19x1227,
    o19x1169, o19x1171, o19x818, o19x1329, o19x1175,
   o19x1060, o19x1464, o19x834, o19x1449, o19x1184, o19x1186] q19x1f2_part_0037 q19x1f2_part_0038
    q19x1f2_part_0039 q19x1f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0042 : Tree := (.split [o19x813, o19x883, o19x1452, o19x1346,
    o19x819, o19x1002, o19x1026, o19x821, o19x1035,
   o19x830, o19x1138, o19x782, o19x1453, o19x835, o19x1441, o19x1442, o19x1444, o19x1454,
   o19x916, o19x1455, o19x1456, o19x1457, o19x1458, o19x1459, o19x1450, o19x1460, o19x1443]
    q19x1f2_part_0026 q19x1f2_part_0031 q19x1f2_part_0036 q19x1f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0043 : Tree := (.leaf [o19x811, o19x812, o19x840, o19x813,
    o19x1170, o19x818, o19x821, o19x1175, o19x834,
   o19x1441, o19x1184, o19x1443, o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0044 : Tree := (.split [o19x843, o19x1076, o19x842, o19x1005,
    o19x822, o19x823, o19x1174, o19x1423,
    o19x1003, o19x825, o19x778, o19x1179, o19x1322, o19x994, o19x1089, o19x1424, o19x1425,
    o19x1426, o19x1427, o19x1428, o19x836, o19x1429, o19x858, o19x1430, o19x1431, o19x791,
    o19x1432, o19x1433, o19x1213, o19x1434, o19x1015, o19x1435, o19x1014, o19x1436, o19x1437]
    q19x1f2_part_0008 q19x1f2_part_0021 q19x1f2_part_0042 q19x1f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0045 : Tree := (.leaf [o19x811, o19x1004, o19x761])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0046 : Tree := (.leaf [o19x811, o19x761])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0047 : Tree := (.leaf [o19x761])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0049 : Tree := (.leaf [o19x1076])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0050 : Tree := (.split [o19x1007, o19x1350, o19x971,
    o19x1016, o19x1009, o19x783, o19x1017, o19x789] q19x1f2_part_0046 q19x1f2_part_0047
    q19x1f2_part_0048 q19x1f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0051 : Tree := (.leaf [o19x1076,o19x1007])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0052 : Tree := (.leaf [o19x1007,o19x1017,o19x1473])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0053 : Tree := (.leaf [o19x1007,o19x1473])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0054 : Tree := (.leaf [o19x1076,o19x1473])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0055 : Tree := (.split
    [o19x1350,o19x1016,o19x1009,o19x1037,o19x1472,o19x911] q19x1f2_part_0051 q19x1f2_part_0052
    q19x1f2_part_0053 q19x1f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0056 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0058 : Tree := (.leaf [o19x1473])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0059 : Tree := (.leaf [o19x813])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0060 : Tree := (.split
    [o19x1076,o19x1004,o19x1350,o19x1138,o19x1322,o19x789] q19x1f2_part_0056 q19x1f2_part_0057
    q19x1f2_part_0058 q19x1f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0061 : Tree := (.split [o19x843, o19x844,
   o19x1005, o19x883, o19x765, o19x817, o19x822, o19x847, o19x952, o19x769, o19x988, o19x989,
   o19x1003, o19x992, o19x993, o19x975, o19x1334, o19x978, o19x788, o19x1445, o19x795, o19x981,
   o19x1015] q19x1f2_part_0045 q19x1f2_part_0050 q19x1f2_part_0055 q19x1f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0062 : Tree := (.leaf [o19x761, o19x936, o19x1012, o19x1015])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0063 : Tree := (.leaf [o19x761,o19x936,o19x1012])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0064 : Tree := (.leaf [o19x934,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0065 : Tree := (.leaf [o19x1005,o19x936,o19x1015])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0066 : Tree := (.split [o19x843, o19x1350] q19x1f2_part_0062
    q19x1f2_part_0063 q19x1f2_part_0064 q19x1f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0067 : Tree := (.leaf [o19x761,o19x1003,o19x1012])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0068 : Tree := (.leaf [o19x1296,o19x1298])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0069 : Tree := (.leaf [o19x1296,o19x1298])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0070 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0071 : Tree := (.split [o19x934,o19x936,o19x1036,o19x1054]
    q19x1f2_part_0067 q19x1f2_part_0068 q19x1f2_part_0069 q19x1f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0073 : Tree := (.leaf [o19x1298,o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0074 : Tree := (.leaf [o19x1298,o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0075 : Tree := (.leaf [o19x1475])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0076 : Tree := (.split [o19x1296,o19x934] q19x1f2_part_0072
    q19x1f2_part_0073 q19x1f2_part_0074 q19x1f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0077 : Tree := (.leaf [o19x1005,o19x1015])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0078 : Tree := (.leaf [o19x1296,o19x934])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0079 : Tree := (.leaf [o19x1296,o19x1005,o19x934,o19x1475])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0080 : Tree := (.leaf [o19x1296,o19x1005,o19x1475,o19x1015])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0081 : Tree := (.split [o19x843,o19x1350,o19x1473]
    q19x1f2_part_0077 q19x1f2_part_0078 q19x1f2_part_0079 q19x1f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0082 : Tree := (.split [o19x844, o19x1006, o19x1007, o19x877,
    o19x883, o19x765, o19x817, o19x1016, o19x847,
   o19x952, o19x769, o19x988, o19x989, o19x1009, o19x857, o19x973, o19x1037, o19x992, o19x1292,
   o19x993, o19x975, o19x1472, o19x911, o19x1445, o19x982, o19x1041] q19x1f2_part_0066
    q19x1f2_part_0071 q19x1f2_part_0076 q19x1f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0083 : Tree := (.leaf [o19x844, o19x813])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0084 : Tree := (.leaf [o19x844,o19x934])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0085 : Tree := (.leaf [o19x813,o19x1482,o19x1381])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0086 : Tree := (.leaf [o19x813,o19x1482,o19x1381])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0087 : Tree := (.split [o19x843,
   o19x922, o19x1005] q19x1f2_part_0083 q19x1f2_part_0084 q19x1f2_part_0085 q19x1f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0088 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0089 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0090 : Tree := (.leaf [o19x1330,o19x1290,o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0091 : Tree := (.leaf [o19x961,o19x1482])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0092 : Tree := (.split [o19x843,o19x883,o19x934,o19x1298]
    q19x1f2_part_0088 q19x1f2_part_0089 q19x1f2_part_0090 q19x1f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0093 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0094 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0095 : Tree := (.leaf [o19x1410])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0097 : Tree := (.split
    [o19x1330,o19x1290,o19x1298,o19x961,o19x1352,o19x1381] q19x1f2_part_0093 q19x1f2_part_0094
    q19x1f2_part_0095 q19x1f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0098 : Tree := (.leaf [o19x1483])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0100 : Tree := (.leaf [o19x1330,o19x1483])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0101 : Tree := (.leaf [o19x1330,o19x1483])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0102 : Tree := (.split
    [o19x843,o19x813,o19x1290,o19x1352,o19x1482,o19x1381] q19x1f2_part_0098 q19x1f2_part_0099
    q19x1f2_part_0100 q19x1f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0103 : Tree := (.split [o19x1296, o19x1006, o19x1007,
    o19x1338, o19x1194, o19x1329, o19x1016, o19x847, o19x850,
   o19x769, o19x988, o19x989, o19x1317, o19x1200, o19x1333, o19x830, o19x1138, o19x1037, o19x992,
   o19x1292, o19x974, o19x993, o19x1476, o19x1269, o19x1327, o19x1477, o19x1478, o19x1475,
   o19x1348, o19x1456, o19x1479, o19x1417, o19x1480, o19x1481, o19x1185] q19x1f2_part_0087
    q19x1f2_part_0092 q19x1f2_part_0097 q19x1f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0104 : Tree := (.leaf [o19x844, o19x789])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0105 : Tree := (.leaf [o19x844,o19x789])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0106 : Tree := (.leaf [o19x1296,o19x1482])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0107 : Tree := (.leaf [o19x1004,o19x1227])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0108 : Tree := (.split [o19x1076, o19x922, o19x822, o19x992,
    o19x993, o19x1322, o19x1476, o19x1334, o19x1453,
   o19x1487, o19x836, o19x1445, o19x1381, o19x1451] q19x1f2_part_0104 q19x1f2_part_0105
    q19x1f2_part_0106 q19x1f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0109 : Tree := (.leaf [o19x844, o19x1076])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0110 : Tree := (.leaf [o19x844,o19x1007])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0111 : Tree := (.leaf [o19x1076,o19x1482,o19x1381])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0112 : Tree := (.leaf [o19x1076,o19x1482,o19x1381])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0113 : Tree := (.split [o19x1296, o19x922, o19x1194, o19x769,
    o19x988, o19x989, o19x992, o19x1476, o19x836,
   o19x1417, o19x1451] q19x1f2_part_0109 q19x1f2_part_0110 q19x1f2_part_0111 q19x1f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0114 : Tree := (.leaf [o19x922])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0115 : Tree := (.leaf [o19x922])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0116 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0117 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0118 : Tree := (.split [o19x1296, o19x1076, o19x1194,
    o19x1173, o19x1482, o19x1317, o19x992, o19x1476,
   o19x1488, o19x1477, o19x1381, o19x1480] q19x1f2_part_0114 q19x1f2_part_0115 q19x1f2_part_0116
    q19x1f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0119 : Tree := (.leaf [o19x992,o19x1451])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0120 : Tree := (.leaf [o19x992,o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0123 : Tree := (.split [o19x811,o19x1296,o19x1194,o19x836]
    q19x1f2_part_0119 q19x1f2_part_0120 q19x1f2_part_0121 q19x1f2_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0124 : Tree := (.split [o19x843, o19x813, o19x1350, o19x1005,
    o19x883, o19x1346, o19x847, o19x952, o19x830,
   o19x1178, o19x1179, o19x1138, o19x1037, o19x1484, o19x1472, o19x901, o19x1089, o19x1269,
   o19x1429, o19x1021, o19x1444, o19x1461, o19x1479, o19x1485, o19x1015, o19x1486, o19x1185]
    q19x1f2_part_0108 q19x1f2_part_0113 q19x1f2_part_0118 q19x1f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0125 : Tree := (.split [o19x959, o19x985, o19x819, o19x1002,
    o19x1026, o19x951, o19x823, o19x986, o19x848,
   o19x1423, o19x987, o19x1008, o19x990, o19x853, o19x772, o19x1035, o19x1034, o19x827, o19x1465,
   o19x1020, o19x991, o19x831, o19x1466, o19x782, o19x994, o19x995, o19x835, o19x979, o19x1467,
   o19x1022, o19x1468, o19x1326, o19x1071, o19x1454, o19x1469, o19x996, o19x998, o19x916,
   o19x797, o19x1455, o19x1470, o19x1462, o19x1471, o19x804, o19x1000] q19x1f2_part_0061
    q19x1f2_part_0082 q19x1f2_part_0103 q19x1f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0128 : Tree := (.leaf [o19x1320,o19x1474])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0129 : Tree := (.leaf [o19x1320,o19x1498])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0130 : Tree := (.split [o19x959, o19x843, o19x848, o19x1186]
    q19x1f2_part_0126 q19x1f2_part_0127 q19x1f2_part_0128 q19x1f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0131 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0132 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0133 : Tree := (.leaf [o19x1264])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0134 : Tree := (.leaf [o19x1264])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0135 : Tree := (.split [o19x959, o19x816, o19x819, o19x848,
    o19x1465, o19x991, o19x1320, o19x1474, o19x1071,
   o19x1499, o19x1479, o19x1500] q19x1f2_part_0131 q19x1f2_part_0132 q19x1f2_part_0133
    q19x1f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0136 : Tree := (.leaf [o19x816, o19x1465, o19x1071])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0137 : Tree := (.leaf [o19x816,o19x1465,o19x1071])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0138 : Tree := (.leaf [o19x1190,o19x1331])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0139 : Tree := (.leaf [o19x1190,o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0140 : Tree := (.split [o19x959, o19x1264, o19x848, o19x1318,
    o19x1133, o19x1319, o19x1320, o19x1474, o19x1498,
   o19x1111, o19x1186] q19x1f2_part_0136 q19x1f2_part_0137 q19x1f2_part_0138 q19x1f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0141 : Tree := (.leaf [o19x815, o19x883])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0142 : Tree := (.leaf [o19x959,o19x1465])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0143 : Tree := (.leaf [o19x1190,o19x1157])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0144 : Tree := (.leaf [o19x1190,o19x1503])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0145 : Tree := (.split [o19x1264, o19x816, o19x1169,
    o19x1320, o19x1321, o19x994, o19x1474, o19x1498, o19x1071,
   o19x1501, o19x1013, o19x1450, o19x1502, o19x1186] q19x1f2_part_0141 q19x1f2_part_0142
    q19x1f2_part_0143 q19x1f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0146 : Tree := (.split [o19x811, o19x1030, o19x813, o19x1005,
    o19x1227, o19x1192, o19x1026,
   o19x1291, o19x830, o19x1178, o19x831, o19x1466, o19x974, o19x782, o19x1492, o19x1426,
   o19x1493, o19x1337, o19x835, o19x1477, o19x1494, o19x1495, o19x1496, o19x1456, o19x1257,
   o19x1497, o19x1396, o19x929] q19x1f2_part_0130 q19x1f2_part_0135 q19x1f2_part_0140
    q19x1f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0147 : Tree := (.leaf [o19x1006,
   o19x1507])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0148 : Tree := (.leaf [o19x1006,o19x1507])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0150 : Tree := (.leaf [o19x1507])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0151 : Tree := (.split [o19x811, o19x1007, o19x813, o19x951,
    o19x1034, o19x1465, o19x1071] q19x1f2_part_0147 q19x1f2_part_0148 q19x1f2_part_0149
    q19x1f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0153 : Tree := (.leaf [o19x1103])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0154 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0155 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0156 : Tree := (.split
    [o19x1006,o19x1007,o19x961,o19x951,o19x1034,o19x1071] q19x1f2_part_0152 q19x1f2_part_0153
    q19x1f2_part_0154 q19x1f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0157 : Tree := (.leaf [o19x1298,o19x1465])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0158 : Tree := (.leaf [o19x1006,o19x1298,o19x951])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0159 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0160 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0161 : Tree := (.split [o19x811,o19x1227,o19x1275,o19x961]
    q19x1f2_part_0157 q19x1f2_part_0158 q19x1f2_part_0159 q19x1f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0162 : Tree := (.leaf [o19x1005,o19x1465,o19x1071])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0163 : Tree := (.leaf [o19x1007,o19x1465,o19x1071])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0164 : Tree := (.leaf [o19x1190,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0165 : Tree := (.leaf [o19x1190,o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0166 : Tree := (.split [o19x811,o19x813,o19x1264]
    q19x1f2_part_0162 q19x1f2_part_0163 q19x1f2_part_0164 q19x1f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0167 : Tree := (.split [o19x959, o19x1330, o19x1331,
    o19x1192, o19x1338, o19x1002, o19x1016, o19x848, o19x850,
   o19x1008, o19x1318, o19x1133, o19x1200, o19x1319, o19x991, o19x1178, o19x1037, o19x953,
   o19x1320, o19x974, o19x782, o19x1321, o19x1474, o19x835, o19x1504, o19x1028, o19x1477,
   o19x1461, o19x1499, o19x1111, o19x998, o19x1479, o19x1505, o19x1506, o19x929] q19x1f2_part_0151
    q19x1f2_part_0156 q19x1f2_part_0161 q19x1f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0168 : Tree := (.leaf [o19x959, o19x813, o19x1337, o19x1506])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0169 : Tree := (.leaf [o19x959,o19x813,o19x1275,o19x1506])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0170 : Tree := (.leaf [o19x959,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0171 : Tree := (.leaf [o19x813,o19x1337])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0172 : Tree := (.split [o19x811, o19x1030, o19x1426]
    q19x1f2_part_0168 q19x1f2_part_0169 q19x1f2_part_0170 q19x1f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0173 : Tree := (.leaf [o19x1506])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0174 : Tree := (.leaf [o19x961,o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0175 : Tree := (.leaf [o19x961,o19x1476])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0177 : Tree := (.split [o19x959,o19x1275] q19x1f2_part_0173
    q19x1f2_part_0174 q19x1f2_part_0175 q19x1f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0178 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0179 : Tree := (.leaf [o19x959,o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0180 : Tree := (.leaf [o19x959,o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0181 : Tree := (.leaf [o19x1120,o19x825,o19x1335])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0182 : Tree := (.split [o19x1275,o19x1277,o19x854,o19x1367]
    q19x1f2_part_0178 q19x1f2_part_0179 q19x1f2_part_0180 q19x1f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0183 : Tree := (.leaf [o19x813,o19x1277,o19x1337])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0184 : Tree := (.leaf [o19x1275,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0185 : Tree := (.leaf [o19x1120,o19x1277,o19x1335])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0186 : Tree := (.leaf [o19x1120,o19x1277,o19x1337,o19x1335])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0187 : Tree := (.split [o19x811,o19x1030] q19x1f2_part_0183
    q19x1f2_part_0184 q19x1f2_part_0185 q19x1f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0188 : Tree := (.split [o19x1190, o19x1220, o19x1330,
    o19x1331, o19x1227, o19x1192, o19x1338, o19x1126,
   o19x1174, o19x1196, o19x1305, o19x938, o19x1318, o19x1133, o19x1291, o19x1319, o19x953,
   o19x1320, o19x974, o19x1321, o19x1307, o19x1355, o19x1251, o19x1501, o19x1313, o19x1497]
    q19x1f2_part_0172 q19x1f2_part_0177 q19x1f2_part_0182 q19x1f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0189 : Tree := (.leaf [o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0190 : Tree := (.leaf [o19x1426])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0192 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0193 : Tree := (.split [o19x1030, o19x816, o19x782,
   o19x994, o19x1503] q19x1f2_part_0189 q19x1f2_part_0190 q19x1f2_part_0191 q19x1f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0194 : Tree := (.leaf [o19x816,o19x1426])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0195 : Tree := (.leaf [o19x1331,o19x1426])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0196 : Tree := (.leaf [o19x1331,o19x1426,o19x1339])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0197 : Tree := (.leaf [o19x816,o19x1331])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0198 : Tree := (.split
    [o19x1030,o19x1338,o19x938,o19x974,o19x1251,o19x1497] q19x1f2_part_0194 q19x1f2_part_0195
    q19x1f2_part_0196 q19x1f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0199 : Tree := (.leaf [o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0201 : Tree := (.leaf [o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0202 : Tree := (.leaf [o19x843,o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0203 : Tree := (.split [o19x1030, o19x1331, o19x1338,
    o19x1304, o19x938, o19x1251, o19x1166, o19x1339] q19x1f2_part_0199 q19x1f2_part_0200
    q19x1f2_part_0201 q19x1f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0204 : Tree := (.leaf [o19x843,o19x1120,o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0205 : Tree := (.split [o19x811, o19x1190, o19x813, o19x1227,
    o19x1192, o19x1169, o19x1126, o19x1174, o19x825,
   o19x1318, o19x1133, o19x1291, o19x1319, o19x1320, o19x1321, o19x1307, o19x1337, o19x1501,
   o19x1312, o19x1161, o19x1013, o19x1316, o19x1168] q19x1f2_part_0193 q19x1f2_part_0198
    q19x1f2_part_0203 q19x1f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0206 : Tree := (.split [o19x1296, o19x1290, o19x1171,
    o19x1194, o19x985, o19x1452, o19x1329, o19x1346,
   o19x1173, o19x986, o19x987, o19x1352, o19x1482, o19x1317, o19x990, o19x1199, o19x1132,
   o19x886, o19x827, o19x1333, o19x1020, o19x1179, o19x1138, o19x1484, o19x1322, o19x1323,
   o19x1467, o19x1431, o19x1149, o19x1246, o19x1326, o19x1327, o19x1454, o19x1489, o19x1154,
   o19x996, o19x1490, o19x1381, o19x1310, o19x1470, o19x1344, o19x1462, o19x1491, o19x1328,
   o19x1185] q19x1f2_part_0146 q19x1f2_part_0167 q19x1f2_part_0188 q19x1f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0207 : Tree := (.leaf [o19x812, o19x840, o19x843, o19x1005,
    o19x1170, o19x818, o19x821, o19x1175, o19x834, o19x1441,
   o19x836, o19x1184, o19x1443])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0208 : Tree := (.leaf [o19x812, o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0209 : Tree := (.leaf [o19x814,o19x1132,o19x832])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0210 : Tree := (.leaf
    [o19x840,o19x1121,o19x985,o19x835,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0211 : Tree := (.leaf [o19x812,o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0212 : Tree := (.split [o19x843, o19x1077, o19x842, o19x883,
    o19x818, o19x1002, o19x822, o19x823,
   o19x1175, o19x1374, o19x1464, o19x834, o19x836, o19x1449, o19x1184] q19x1f2_part_0208
    q19x1f2_part_0209 q19x1f2_part_0210 q19x1f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0213 : Tree := (.leaf [o19x822,
   o19x1374, o19x1464, o19x1520, o19x836])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0214 : Tree := (.leaf [o19x1296,o19x959,o19x836])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0215 : Tree := (.leaf [o19x1296,o19x1030,o19x1320,o19x1498])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0216 : Tree := (.leaf
    [o19x1077,o19x815,o19x1121,o19x1175,o19x1464,o19x1498])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0217 : Tree := (.split [o19x843, o19x842, o19x883, o19x1192,
    o19x985, o19x819, o19x1002, o19x823, o19x986,
   o19x1035, o19x1132, o19x1179, o19x835, o19x1454, o19x1183, o19x1456] q19x1f2_part_0213
    q19x1f2_part_0214 q19x1f2_part_0215 q19x1f2_part_0216)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0218 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0219 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0220 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0221 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0222 : Tree := (.split [o19x843, o19x1077, o19x815, o19x883,
    o19x1121, o19x1192, o19x1194, o19x985, o19x986,
   o19x1363, o19x1035, o19x1199, o19x1179, o19x1320, o19x1464, o19x835, o19x1183, o19x1501,
   o19x1159] q19x1f2_part_0218 q19x1f2_part_0219 q19x1f2_part_0220 q19x1f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0223 : Tree := (.leaf [o19x823, o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0224 : Tree := (.leaf
    [o19x1192,o19x1194,o19x985,o19x1002,o19x823])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0225 : Tree := (.leaf [o19x1192,o19x1194,o19x985,o19x835])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0226 : Tree := (.leaf [o19x1192,o19x1194,o19x833,o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0227 : Tree := (.split [o19x840, o19x843, o19x1121, o19x818,
    o19x1175, o19x1363, o19x1129, o19x1320, o19x1464,
   o19x834, o19x1183, o19x1159] q19x1f2_part_0223 q19x1f2_part_0224 q19x1f2_part_0225
    q19x1f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0228 : Tree := (.split [o19x1005, o19x1227, o19x1170,
    o19x1329, o19x1346, o19x1026, o19x1173, o19x1423,
   o19x886, o19x1178, o19x1138, o19x782, o19x1424, o19x1453, o19x1516, o19x1517, o19x1518,
   o19x1441, o19x1431, o19x1246, o19x1461, o19x1494, o19x1462, o19x1450, o19x1185, o19x1443,
   o19x1519] q19x1f2_part_0212 q19x1f2_part_0217 q19x1f2_part_0222 q19x1f2_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0229 : Tree := (.leaf [o19x1441, o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0230 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0231 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0232 : Tree := (.leaf [o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0233 : Tree := (.split [o19x840, o19x1005,
   o19x1175, o19x1137, o19x1168] q19x1f2_part_0229 q19x1f2_part_0230 q19x1f2_part_0231
    q19x1f2_part_0232)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0234 : Tree := (.leaf
    [o19x1296,o19x1190,o19x985,o19x1199,o19x782])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0235 : Tree := (.leaf [o19x1296,o19x840,o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0238 : Tree := (.leaf [o19x1181])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0239 : Tree := (.leaf [o19x1004])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0240 : Tree := (.split
    [o19x840,o19x1190,o19x1005,o19x1175,o19x1168] q19x1f2_part_0236 q19x1f2_part_0237
    q19x1f2_part_0238 q19x1f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0241 : Tree := (.split [o19x843, o19x1077, o19x815, o19x1227,
    o19x1121, o19x1192, o19x1194, o19x1124, o19x1173,
   o19x1363, o19x1129, o19x886, o19x1179, o19x1138, o19x1140, o19x1180, o19x1464, o19x1453,
   o19x1503, o19x1521, o19x1498, o19x1183, o19x1494, o19x1501, o19x1159, o19x1522, o19x1523,
   o19x1255, o19x1001, o19x1185, o19x1443, o19x1316, o19x1187] q19x1f2_part_0233 q19x1f2_part_0234
    q19x1f2_part_0235 q19x1f2_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0242 : Tree := (.leaf [o19x812, o19x1525])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0243 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0244 : Tree := (.leaf [o19x1441])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0245 : Tree := (.leaf [o19x1004])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0246 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0247 : Tree := (.split [o19x1443,o19x1519] q19x1f2_part_0243
    q19x1f2_part_0244 q19x1f2_part_0245 q19x1f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0248 : Tree := (.leaf [o19x1004,o19x1443])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0249 : Tree := (.leaf [o19x812,o19x1525])
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0250 : Tree := (.split [o19x840, o19x843, o19x1005, o19x1227,
    o19x1121, o19x1122, o19x1124, o19x1173, o19x1175,
   o19x1129, o19x1232, o19x1135, o19x1138, o19x1320, o19x1521, o19x834, o19x1183, o19x1159,
   o19x1524, o19x1184, o19x1185, o19x1168] q19x1f2_part_0242 q19x1f2_part_0247 q19x1f2_part_0248
    q19x1f2_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0251 : Tree := (.split [o19x811, o19x1188, o19x813, o19x816,
    o19x1169, o19x1171, o19x817, o19x1452, o19x1003,
   o19x825, o19x1136, o19x831, o19x1322, o19x994, o19x1508, o19x1230, o19x1337, o19x1427,
   o19x1509, o19x1510, o19x1511, o19x868, o19x1156, o19x1455, o19x1512, o19x1495, o19x1210,
   o19x1513, o19x1514, o19x1473, o19x1396, o19x1460, o19x1436, o19x1515, o19x1186] q19x1f2_part_0207
    q19x1f2_part_0228 q19x1f2_part_0241 q19x1f2_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x1f2_part_0252 : Tree := (.split [] q19x1f2_part_0044 q19x1f2_part_0125
    q19x1f2_part_0206 q19x1f2_part_0251)

/-- Generated certificate tree. -/
noncomputable def q19x1f2 : Tree := q19x1f2_part_0252
theorem okq19x1f2 : (covered 19 dirs19 (0, 4, 4) (0, 1, 0) (1, 0, 1) q19x1f2 |||
  (sunMask% [
      "1800000002z106/2010200000081z24/2z227/8z32/8010004z33/4z31/1z79/8z126/41z30/8z",
      "105/108z181/809z19/9z178/1z31/4z20/4010000002z52/18z12/8z61/4z133/600030001000",
      "1z77/10848z17/800000024z64/12000000004z11/cz56/1000000000802z27/4z23/400000000",
      "1440000000002z64/102002z20/30044010008z79/2400000000012z21/2z152/8z78/8208z362",
      "/2z63/188z196/2000200000001z70/c0000004z166/4z18/4z26/14z19/2z13/4084z15/21z90",
      "/48z123/100010001z134/8z181/8z42/1z89/c0001z90/8z25/4030000006z17/2z97/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
