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


/-- Subdivision tree `q17x1f4` for the tripleq17x1face4 case. -/
noncomputable def q17x1f4_part_0000 : Tree := (.leaf [o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0001 : Tree := (.leaf [o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0002 : Tree := (.leaf [o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0004 : Tree := (.split [o17x815] q17x1f4_part_0000
    q17x1f4_part_0001 q17x1f4_part_0002 q17x1f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0005 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0006 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0008 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0009 : Tree := (.split [o17x782] q17x1f4_part_0005
    q17x1f4_part_0006 q17x1f4_part_0007 q17x1f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0014 : Tree := (.split [o17x815,o17x1455] q17x1f4_part_0010
    q17x1f4_part_0011 q17x1f4_part_0012 q17x1f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0015 : Tree := (.leaf [o17x815,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0016 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0017 : Tree := (.leaf [o17x815,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0018 : Tree := (.leaf [o17x1047,o17x1336,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0019 : Tree := (.split [o17x1102] q17x1f4_part_0015
    q17x1f4_part_0016 q17x1f4_part_0017 q17x1f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0020 : Tree := (.split [o17x777, o17x778, o17x780, o17x1137,
    o17x1085, o17x786, o17x787, o17x1238, o17x796, o17x745,
    o17x746, o17x752, o17x804, o17x805, o17x807, o17x1452, o17x1453, o17x1454] q17x1f4_part_0004
    q17x1f4_part_0009 q17x1f4_part_0014 q17x1f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0021 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0022 : Tree := (.leaf [o17x783,o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0024 : Tree := (.leaf [o17x783,o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0025 : Tree := (.split [o17x777, o17x813, o17x780, o17x744,
    o17x852] q17x1f4_part_0021 q17x1f4_part_0022 q17x1f4_part_0023 q17x1f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0026 : Tree := (.leaf [o17x777,o17x899,o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0027 : Tree := (.leaf [o17x852])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0028 : Tree := (.leaf [o17x852,o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0030 : Tree := (.leaf [o17x1037])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0031 : Tree := (.split [o17x780, o17x1137, o17x1085, o17x853,
    o17x975, o17x1458, o17x807, o17x1453, o17x1454,
   o17x1459] q17x1f4_part_0027 q17x1f4_part_0028 q17x1f4_part_0029 q17x1f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0032 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0033 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0034 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0035 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0036 : Tree := (.split [o17x899,o17x813,o17x1037]
    q17x1f4_part_0032 q17x1f4_part_0033 q17x1f4_part_0034 q17x1f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0037 : Tree := (.split [o17x778, o17x1077, o17x779, o17x787,
    o17x742, o17x983, o17x1238, o17x828, o17x796,
   o17x745, o17x746, o17x752, o17x991, o17x756, o17x825, o17x928, o17x1456, o17x1331, o17x1457]
    q17x1f4_part_0025 q17x1f4_part_0026 q17x1f4_part_0031 q17x1f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0042 : Tree := (.split [o17x1085] q17x1f4_part_0038
    q17x1f4_part_0039 q17x1f4_part_0040 q17x1f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0047 : Tree := (.split [o17x1085] q17x1f4_part_0043
    q17x1f4_part_0044 q17x1f4_part_0045 q17x1f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0052 : Tree := (.split [o17x1085] q17x1f4_part_0048
    q17x1f4_part_0049 q17x1f4_part_0050 q17x1f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0057 : Tree := (.split [o17x1251] q17x1f4_part_0053
    q17x1f4_part_0054 q17x1f4_part_0055 q17x1f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0058 : Tree := (.split [o17x777, o17x778, o17x815, o17x780,
    o17x1137, o17x1086, o17x975, o17x1455] q17x1f4_part_0042 q17x1f4_part_0047 q17x1f4_part_0052
    q17x1f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0059 : Tree := (.leaf [o17x1085, o17x975, o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0060 : Tree := (.leaf [o17x853,o17x746,o17x756,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0061 : Tree := (.leaf [o17x1085,o17x975,o17x1336,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0062 : Tree := (.leaf [o17x746,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0063 : Tree := (.split [o17x777, o17x778, o17x1086, o17x1238,
    o17x796, o17x752, o17x1354, o17x1453, o17x1454,
   o17x1455] q17x1f4_part_0059 q17x1f4_part_0060 q17x1f4_part_0061 q17x1f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0064 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0065 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0066 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0067 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0068 : Tree := (.split [o17x778, o17x1077, o17x779, o17x853,
    o17x1291, o17x1238, o17x828, o17x796, o17x745,
   o17x746, o17x752, o17x928, o17x974, o17x1457] q17x1f4_part_0064 q17x1f4_part_0065
    q17x1f4_part_0066 q17x1f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0069 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0070 : Tree := (.leaf [o17x1020,o17x752])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0071 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0072 : Tree := (.leaf [o17x1080,o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0073 : Tree := (.split [o17x778, o17x779, o17x1140, o17x1086,
    o17x1238, o17x1093, o17x796, o17x1286, o17x1354,
   o17x998, o17x1205, o17x1336, o17x1453, o17x1375, o17x1455] q17x1f4_part_0069 q17x1f4_part_0070
    q17x1f4_part_0071 q17x1f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0074 : Tree := (.leaf [o17x1077, o17x746])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0075 : Tree := (.leaf [o17x899,o17x1296,o17x1423])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0076 : Tree := (.leaf [o17x1092,o17x1006,o17x998,o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0077 : Tree := (.leaf [o17x1186,o17x899,o17x1006])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0078 : Tree := (.split [o17x778, o17x1140, o17x1086,
    o17x1291, o17x1089, o17x1238, o17x1020, o17x1333, o17x752,
   o17x1354, o17x1101, o17x1205, o17x1461, o17x1441, o17x1462, o17x1463, o17x1464, o17x1319]
    q17x1f4_part_0074 q17x1f4_part_0075 q17x1f4_part_0076 q17x1f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0079 : Tree := (.split [o17x780, o17x1137, o17x787, o17x791,
    o17x1090, o17x792, o17x1047, o17x1037, o17x991,
   o17x804, o17x1102, o17x1452, o17x1460, o17x1415, o17x917, o17x1456, o17x1273] q17x1f4_part_0063
    q17x1f4_part_0068 q17x1f4_part_0073 q17x1f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0080 : Tree := (.split [o17x810, o17x1078, o17x814, o17x1079,
    o17x842, o17x1084, o17x1288, o17x793,
    o17x794, o17x795, o17x797, o17x1095, o17x1015, o17x958, o17x959, o17x1444, o17x1303, o17x802,
    o17x803, o17x1445, o17x987, o17x854, o17x1446, o17x1395, o17x1447, o17x1104, o17x1448,
    o17x1119, o17x1120, o17x1449, o17x1450, o17x1451, o17x980, o17x1271, o17x936] q17x1f4_part_0020
    q17x1f4_part_0037 q17x1f4_part_0058 q17x1f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0081 : Tree := (.leaf [o17x778, o17x1077,
   o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0082 : Tree := (.leaf [o17x778, o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0083 : Tree := (.leaf [o17x740,o17x923])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0084 : Tree := (.leaf [o17x1078,o17x743])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0085 : Tree := (.leaf [o17x923])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0086 : Tree := (.split [o17x1002, o17x1207, o17x1291,
    o17x744, o17x745, o17x985, o17x770, o17x997] q17x1f4_part_0082 q17x1f4_part_0083
    q17x1f4_part_0084 q17x1f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0087 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0089 : Tree := (.leaf [o17x778,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0090 : Tree := (.leaf [o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0091 : Tree := (.split
    [o17x1077,o17x1078,o17x1207,o17x1084,o17x794,o17x1444] q17x1f4_part_0087 q17x1f4_part_0088
    q17x1f4_part_0089 q17x1f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0092 : Tree := (.leaf [o17x1078,
   o17x1084, o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0093 : Tree := (.leaf [o17x1473,o17x1176,o17x1437,o17x997])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0094 : Tree := (.leaf [o17x1078,o17x1084,o17x794,o17x1020])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0095 : Tree := (.leaf
    [o17x797,o17x1020,o17x1473,o17x1176,o17x1437])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0096 : Tree := (.split [o17x1207, o17x1291, o17x745,
    o17x1444, o17x1006, o17x1406, o17x770] q17x1f4_part_0092 q17x1f4_part_0093 q17x1f4_part_0094
    q17x1f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0097 : Tree := (.split [o17x810, o17x813, o17x1079, o17x785,
    o17x787, o17x853, o17x741,
   o17x791, o17x828, o17x796, o17x1015, o17x990, o17x958, o17x1004, o17x959, o17x1303, o17x754,
   o17x999, o17x992, o17x939, o17x869, o17x1451, o17x917, o17x826] q17x1f4_part_0081
    q17x1f4_part_0086 q17x1f4_part_0091 q17x1f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0098 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0099 : Tree := (.leaf [o17x740,o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0100 : Tree := (.leaf [o17x1079,o17x1176])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0101 : Tree := (.leaf [o17x784,o17x1437])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0102 : Tree := (.split [o17x810, o17x1207,
   o17x785, o17x923, o17x796, o17x958, o17x1019] q17x1f4_part_0098 q17x1f4_part_0099
    q17x1f4_part_0100 q17x1f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0103 : Tree := (.leaf [o17x810, o17x922, o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0104 : Tree := (.leaf [o17x1186,o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0105 : Tree := (.leaf [o17x1186,o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0106 : Tree := (.leaf [o17x1186,o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0107 : Tree := (.split [o17x784, o17x785, o17x897, o17x1020,
    o17x1019, o17x1476, o17x992, o17x1437] q17x1f4_part_0103 q17x1f4_part_0104 q17x1f4_part_0105
    q17x1f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0108 : Tree := (.leaf [o17x923, o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0109 : Tree := (.leaf [o17x1186,o17x784,o17x897])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0110 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0111 : Tree := (.leaf [o17x784,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0112 : Tree := (.split [o17x810, o17x1207, o17x785, o17x1020,
    o17x1019, o17x1176, o17x999, o17x1125, o17x1437] q17x1f4_part_0108 q17x1f4_part_0109
    q17x1f4_part_0110 q17x1f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0113 : Tree := (.leaf [o17x1186,o17x810,o17x784,o17x897])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0114 : Tree := (.split [o17x813, o17x1001, o17x1002, o17x838,
    o17x853, o17x741, o17x1291, o17x791, o17x880,
   o17x1023, o17x828, o17x744, o17x990, o17x1003, o17x985, o17x1021, o17x1004, o17x959, o17x1473,
   o17x750, o17x850, o17x754, o17x1006, o17x1008, o17x1022, o17x932, o17x1405, o17x1406, o17x869,
   o17x770, o17x1474, o17x1475, o17x996, o17x896, o17x826, o17x873] q17x1f4_part_0102
    q17x1f4_part_0107 q17x1f4_part_0112 q17x1f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0115 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0116 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0117 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0118 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0119 : Tree := (.split [o17x1078, o17x879, o17x1084, o17x853,
    o17x828, o17x745,
   o17x1015, o17x958] q17x1f4_part_0115 q17x1f4_part_0116 q17x1f4_part_0117 q17x1f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0120 : Tree := (.leaf [o17x813,o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0121 : Tree := (.leaf [o17x813,o17x1002])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0122 : Tree := (.leaf [o17x1078,o17x1084,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0123 : Tree := (.leaf [o17x1078,o17x1473])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0124 : Tree := (.split
    [o17x1186,o17x879,o17x853,o17x797,o17x1021] q17x1f4_part_0120 q17x1f4_part_0121
    q17x1f4_part_0122 q17x1f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0125 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0126 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0127 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0128 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0129 : Tree := (.split [o17x1186,o17x778] q17x1f4_part_0125
    q17x1f4_part_0126 q17x1f4_part_0127 q17x1f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0130 : Tree := (.leaf [o17x879,o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0131 : Tree := (.leaf [o17x879])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0132 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0133 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0134 : Tree := (.split
    [o17x1186,o17x1078,o17x1084,o17x853,o17x1173,o17x1092] q17x1f4_part_0130 q17x1f4_part_0131
    q17x1f4_part_0132 q17x1f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0135 : Tree := (.split [o17x810, o17x1207, o17x1079, o17x780,
    o17x785, o17x787, o17x741, o17x1298, o17x1291,
   o17x1088, o17x791, o17x880, o17x795, o17x1047, o17x1020, o17x990, o17x1477, o17x1004, o17x959,
   o17x1444, o17x1303, o17x804, o17x1102, o17x999, o17x1296, o17x1460, o17x1022, o17x1437,
   o17x1415, o17x917, o17x1478] q17x1f4_part_0119 q17x1f4_part_0124 q17x1f4_part_0129
    q17x1f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0136 : Tree := (.leaf [o17x813, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0137 : Tree := (.leaf [o17x813,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0138 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0139 : Tree := (.leaf [o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0140 : Tree := (.split [o17x810, o17x1079, o17x879, o17x785,
    o17x741,
   o17x1088, o17x959] q17x1f4_part_0136 q17x1f4_part_0137 q17x1f4_part_0138 q17x1f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0141 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0142 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0143 : Tree := (.leaf [o17x1079,o17x1288,o17x959])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0144 : Tree := (.leaf [o17x780,o17x1275,o17x1032])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0145 : Tree := (.split [o17x810, o17x784, o17x741, o17x791,
    o17x881, o17x897, o17x1172, o17x828, o17x750,
   o17x754, o17x1019, o17x804, o17x1482, o17x869, o17x996] q17x1f4_part_0141 q17x1f4_part_0142
    q17x1f4_part_0143 q17x1f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0146 : Tree := (.leaf [o17x785,o17x1092])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0147 : Tree := (.leaf [o17x881,o17x1172,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0148 : Tree := (.leaf [o17x1275,o17x1092,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0149 : Tree := (.leaf [o17x1275,o17x881,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0150 : Tree := (.split
    [o17x810,o17x1079,o17x780,o17x741,o17x1288,o17x897,o17x959] q17x1f4_part_0146 q17x1f4_part_0147
    q17x1f4_part_0148 q17x1f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0151 : Tree := (.leaf [o17x810, o17x741])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0152 : Tree := (.leaf [o17x810,o17x1446])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0153 : Tree := (.leaf [o17x741,o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0154 : Tree := (.leaf [o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0155 : Tree := (.split [o17x1079, o17x780, o17x1275, o17x784,
    o17x1288, o17x881, o17x897, o17x1172, o17x1032,
   o17x1292, o17x1297, o17x1277, o17x1483, o17x1445] q17x1f4_part_0151 q17x1f4_part_0152
    q17x1f4_part_0153 q17x1f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0156 : Tree := (.split [o17x1186, o17x1001, o17x1002,
    o17x853, o17x1291, o17x880, o17x1173, o17x1023, o17x1020,
   o17x1479, o17x1021, o17x1004, o17x1473, o17x1099, o17x1480, o17x1325, o17x799, o17x1006,
   o17x1460, o17x1022, o17x1401, o17x1203, o17x1409, o17x1403, o17x1410, o17x770, o17x1474,
   o17x1415, o17x1414, o17x1107, o17x1481] q17x1f4_part_0140 q17x1f4_part_0145 q17x1f4_part_0150
    q17x1f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0157 : Tree := (.split [o17x899, o17x983, o17x1029, o17x1090,
    o17x1017, o17x746, o17x1326, o17x1037, o17x991,
   o17x1465, o17x937, o17x1007, o17x806, o17x1466, o17x1317, o17x854, o17x1467, o17x1468,
   o17x1469, o17x1470, o17x995, o17x1441, o17x868, o17x1039, o17x1471, o17x1463, o17x1423,
   o17x1472, o17x1457] q17x1f4_part_0097 q17x1f4_part_0114 q17x1f4_part_0135 q17x1f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0162 : Tree := (.split [o17x786] q17x1f4_part_0158
    q17x1f4_part_0159 q17x1f4_part_0160 q17x1f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0167 : Tree := (.split [o17x975] q17x1f4_part_0163
    q17x1f4_part_0164 q17x1f4_part_0165 q17x1f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0172 : Tree := (.split [o17x786] q17x1f4_part_0168
    q17x1f4_part_0169 q17x1f4_part_0170 q17x1f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0177 : Tree := (.split [o17x786] q17x1f4_part_0173
    q17x1f4_part_0174 q17x1f4_part_0175 q17x1f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0178 : Tree := (.split [o17x777, o17x810, o17x815, o17x1079,
    o17x842, o17x1251, o17x797, o17x1452] q17x1f4_part_0162 q17x1f4_part_0167 q17x1f4_part_0172
    q17x1f4_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0179 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0180 : Tree := (.leaf [o17x779,o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0181 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0182 : Tree := (.leaf [o17x1291,o17x1048])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0183 : Tree := (.split [o17x810, o17x814, o17x1080, o17x1043,
    o17x1087, o17x954, o17x792, o17x797, o17x1015,
   o17x1333, o17x1336, o17x1452, o17x1490, o17x917, o17x1375, o17x1274] q17x1f4_part_0179
    q17x1f4_part_0180 q17x1f4_part_0181 q17x1f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0184 : Tree := (.leaf [o17x791, o17x991, o17x1336, o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0185 : Tree := (.leaf [o17x1186,o17x899,o17x991])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0186 : Tree := (.leaf [o17x782,o17x1042])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0187 : Tree := (.leaf [o17x1186,o17x1427,o17x1252])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0188 : Tree := (.split [o17x810, o17x814, o17x1043, o17x1291,
    o17x954, o17x794, o17x797, o17x1020, o17x1333,
   o17x1048, o17x1354, o17x803, o17x1491, o17x1492, o17x1307, o17x1447, o17x1415, o17x917,
   o17x1493] q17x1f4_part_0184 q17x1f4_part_0185 q17x1f4_part_0186 q17x1f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0189 : Tree := (.leaf [o17x786, o17x1251, o17x1495,
    o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0190 : Tree := (.leaf [o17x1042,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0191 : Tree := (.leaf [o17x786,o17x1251,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0192 : Tree := (.leaf [o17x1147,o17x1042,o17x1056,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0193 : Tree := (.split [o17x810, o17x815, o17x1043, o17x1087,
    o17x954, o17x797, o17x1333, o17x1048, o17x1452,
   o17x1490, o17x1494] q17x1f4_part_0189 q17x1f4_part_0190 q17x1f4_part_0191 q17x1f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0194 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0195 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0196 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0197 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0198 : Tree := (.split [o17x810, o17x1080, o17x782, o17x1147,
    o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1020, o17x1048, o17x1214, o17x1252, o17x1495] q17x1f4_part_0194 q17x1f4_part_0195
    q17x1f4_part_0196 q17x1f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0199 : Tree := (.split [o17x1079, o17x842, o17x1084, o17x741,
    o17x1092, o17x795, o17x1093, o17x1303, o17x1006,
   o17x804, o17x1102, o17x999, o17x1205, o17x1489, o17x1441, o17x1455, o17x1472] q17x1f4_part_0183
    q17x1f4_part_0188 q17x1f4_part_0193 q17x1f4_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0204 : Tree := (.split [o17x777, o17x1452] q17x1f4_part_0200
    q17x1f4_part_0201 q17x1f4_part_0202 q17x1f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0205 : Tree := (.leaf [o17x777,o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0206 : Tree := (.leaf [o17x741,o17x1452,o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0207 : Tree := (.leaf [o17x777,o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0208 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0209 : Tree := (.split [o17x804] q17x1f4_part_0205
    q17x1f4_part_0206 q17x1f4_part_0207 q17x1f4_part_0208)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0210 : Tree := (.leaf [o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0212 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0213 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0214 : Tree := (.split [o17x777] q17x1f4_part_0210
    q17x1f4_part_0211 q17x1f4_part_0212 q17x1f4_part_0213)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0216 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0217 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0218 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0219 : Tree := (.split [o17x1077] q17x1f4_part_0215
    q17x1f4_part_0216 q17x1f4_part_0217 q17x1f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0220 : Tree := (.split [o17x810, o17x815, o17x1079, o17x842,
    o17x1084, o17x1085, o17x786, o17x1042, o17x1043,
   o17x1087, o17x954, o17x1048, o17x1102, o17x1103, o17x1490, o17x1494, o17x1455] q17x1f4_part_0204
    q17x1f4_part_0209 q17x1f4_part_0214 q17x1f4_part_0219)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0222 : Tree := (.leaf [o17x1303])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0223 : Tree := (.leaf [o17x1146])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0224 : Tree := (.leaf [o17x1146,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0225 : Tree := (.split [o17x1079, o17x842, o17x786, o17x1147,
    o17x1251, o17x1445, o17x1496,
   o17x1490, o17x1494, o17x1106] q17x1f4_part_0221 q17x1f4_part_0222 q17x1f4_part_0223
    q17x1f4_part_0224)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0226 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0227 : Tree := (.leaf [o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0228 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0229 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0230 : Tree := (.split [o17x1186,o17x1109,o17x1303]
    q17x1f4_part_0226 q17x1f4_part_0227 q17x1f4_part_0228 q17x1f4_part_0229)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0232 : Tree := (.leaf [o17x1082,o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0233 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0234 : Tree := (.leaf [o17x1082,o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0235 : Tree := (.split
    [o17x815,o17x1109,o17x1079,o17x1044,o17x1146] q17x1f4_part_0231 q17x1f4_part_0232
    q17x1f4_part_0233 q17x1f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0236 : Tree := (.leaf [o17x1186,o17x815,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0237 : Tree := (.split [o17x810, o17x1080, o17x782, o17x1084,
    o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1046, o17x1257, o17x1048, o17x1006, o17x1056, o17x1489, o17x1214, o17x1395, o17x1495,
   o17x1117] q17x1f4_part_0225 q17x1f4_part_0230 q17x1f4_part_0235 q17x1f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0238 : Tree := (.split [o17x778, o17x1140, o17x780, o17x781,
    o17x1137, o17x787, o17x788, o17x1086, o17x1088,
   o17x1089, o17x1090, o17x1017, o17x1242, o17x1239, o17x1484, o17x1286, o17x1037, o17x1100,
   o17x1101, o17x1458, o17x1255, o17x854, o17x1218, o17x1476, o17x822, o17x823, o17x1485,
   o17x1486, o17x809, o17x1462, o17x1487, o17x1262, o17x1271, o17x1488, o17x1331] q17x1f4_part_0178
    q17x1f4_part_0199 q17x1f4_part_0220 q17x1f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0239 : Tree := (.leaf [o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0240 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0241 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0242 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0243 : Tree := (.split [o17x810, o17x899] q17x1f4_part_0239
    q17x1f4_part_0240 q17x1f4_part_0241 q17x1f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0244 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0245 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0246 : Tree := (.leaf [o17x1168,o17x842])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0247 : Tree := (.leaf [o17x1168])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0248 : Tree := (.split
    [o17x899,o17x781,o17x787,o17x1147,o17x791,o17x880] q17x1f4_part_0244 q17x1f4_part_0245
    q17x1f4_part_0246 q17x1f4_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0249 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0250 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0251 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0252 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0253 : Tree := (.split
    [o17x1168,o17x781,o17x787,o17x1147,o17x1124,o17x1043,o17x1242,o17x1286] q17x1f4_part_0249
    q17x1f4_part_0250 q17x1f4_part_0251 q17x1f4_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0254 : Tree := (.leaf [o17x781,o17x787,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0255 : Tree := (.leaf [o17x781,o17x1483])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0256 : Tree := (.leaf [o17x1109,o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0257 : Tree := (.leaf [o17x1109,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0258 : Tree := (.split
    [o17x899,o17x1168,o17x1147,o17x1086,o17x1292] q17x1f4_part_0254 q17x1f4_part_0255
    q17x1f4_part_0256 q17x1f4_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0259 : Tree := (.split [o17x778, o17x1079, o17x919, o17x780,
    o17x1083, o17x1084, o17x741,
   o17x1291, o17x1090, o17x793, o17x1173, o17x1092, o17x1047, o17x1035, o17x1020, o17x1239,
   o17x1277, o17x1484, o17x1264, o17x1504, o17x1037, o17x804, o17x1102, o17x1205, o17x1505,
   o17x1402, o17x1441, o17x1027, o17x1273, o17x1031, o17x1472] q17x1f4_part_0243 q17x1f4_part_0248
    q17x1f4_part_0253 q17x1f4_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0260 : Tree := (.leaf [o17x1001, o17x791, o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0261 : Tree := (.leaf [o17x1001,o17x791,o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0262 : Tree := (.leaf [o17x1083,o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0263 : Tree := (.leaf [o17x1124,o17x1044,o17x1172])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0264 : Tree := (.split [o17x778, o17x1002, o17x1079,
    o17x1029,
   o17x1017, o17x1047, o17x1239] q17x1f4_part_0260 q17x1f4_part_0261 q17x1f4_part_0262
    q17x1f4_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0265 : Tree := (.leaf [o17x1092, o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0266 : Tree := (.leaf [o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0267 : Tree := (.leaf [o17x778,o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0268 : Tree := (.leaf [o17x778,o17x1488])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0269 : Tree := (.split [o17x1001, o17x1002, o17x1079,
    o17x1081, o17x1044, o17x1029, o17x1017, o17x1172,
   o17x1021, o17x1004, o17x1032, o17x1473, o17x1297, o17x1458] q17x1f4_part_0265 q17x1f4_part_0266
    q17x1f4_part_0267 q17x1f4_part_0268)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0270 : Tree := (.leaf [o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0271 : Tree := (.leaf [o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0272 : Tree := (.leaf [o17x1109,o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0273 : Tree := (.leaf [o17x1109,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0274 : Tree := (.split
    [o17x778,o17x1168,o17x780,o17x1083,o17x793,o17x1047,o17x1239] q17x1f4_part_0270
    q17x1f4_part_0271 q17x1f4_part_0272 q17x1f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0275 : Tree := (.leaf [o17x1079,
   o17x1017, o17x1239])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0276 : Tree := (.leaf [o17x1001,o17x1079,o17x1297])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0277 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0278 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0279 : Tree := (.split [o17x778, o17x1081, o17x1124,
    o17x1044, o17x1029, o17x1172, o17x1092, o17x1047,
   o17x1051, o17x1290, o17x1054, o17x1102, o17x1159, o17x1266, o17x1507] q17x1f4_part_0275
    q17x1f4_part_0276 q17x1f4_part_0277 q17x1f4_part_0278)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0280 : Tree := (.split [o17x899, o17x1275, o17x1276,
    o17x1147, o17x1291, o17x1030, o17x880, o17x1173, o17x1020,
   o17x1479, o17x1099, o17x1326, o17x1292, o17x1480, o17x1277, o17x799, o17x1483, o17x991,
   o17x806, o17x1467, o17x1506, o17x1401, o17x1061, o17x1441, o17x1409, o17x1410, o17x1027,
   o17x915, o17x1414, o17x1439, o17x1472] q17x1f4_part_0264 q17x1f4_part_0269 q17x1f4_part_0274
    q17x1f4_part_0279)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0281 : Tree := (.leaf [o17x810, o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0282 : Tree := (.leaf [o17x741])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0283 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0284 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0285 : Tree := (.split [o17x919, o17x781,
   o17x782, o17x787, o17x1086, o17x1484] q17x1f4_part_0281 q17x1f4_part_0282 q17x1f4_part_0283
    q17x1f4_part_0284)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0286 : Tree := (.leaf [o17x781,
   o17x787, o17x1086, o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0287 : Tree := (.leaf
    [o17x1086,o17x1291,o17x1483,o17x1402,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0288 : Tree := (.leaf [o17x781,o17x787,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0289 : Tree := (.leaf [o17x1483,o17x1265,o17x1402,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0290 : Tree := (.split [o17x919, o17x1043, o17x1020,
    o17x1484, o17x991, o17x1061, o17x1436] q17x1f4_part_0286 q17x1f4_part_0287 q17x1f4_part_0288
    q17x1f4_part_0289)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0291 : Tree := (.leaf [o17x810,o17x1040,o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0292 : Tree := (.leaf [o17x781, o17x1045])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0293 : Tree := (.leaf [o17x1208])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0294 : Tree := (.leaf [o17x810,o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0295 : Tree := (.leaf [o17x1040,o17x1208])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0296 : Tree := (.split [o17x919, o17x1276, o17x1043,
    o17x1044, o17x1020, o17x1259, o17x1265, o17x1061] q17x1f4_part_0292 q17x1f4_part_0293
    q17x1f4_part_0294 q17x1f4_part_0295)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0297 : Tree := (.split [o17x778, o17x1109, o17x780, o17x1083,
    o17x1084, o17x1147, o17x1124, o17x1087, o17x1092,
   o17x1047, o17x1242, o17x1239, o17x1277, o17x1264, o17x1286, o17x1037, o17x1054, o17x1205,
   o17x1116, o17x1159, o17x1225, o17x1486, o17x1269, o17x1273] q17x1f4_part_0285 q17x1f4_part_0290
    q17x1f4_part_0291 q17x1f4_part_0296)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0298 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0299 : Tree := (.leaf [o17x1081,o17x799])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0300 : Tree := (.leaf [o17x1208,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0301 : Tree := (.leaf [o17x899,o17x1081,o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0302 : Tree := (.split [o17x778, o17x919, o17x1083, o17x1291,
    o17x1290, o17x1402, o17x831, o17x891,
   o17x1273] q17x1f4_part_0298 q17x1f4_part_0299 q17x1f4_part_0300 q17x1f4_part_0301)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0303 : Tree := (.leaf [o17x778,o17x899,o17x1081,o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0304 : Tree := (.leaf [o17x780,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0305 : Tree := (.leaf [o17x1081,o17x1402])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0306 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0307 : Tree := (.leaf [o17x1040,o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0308 : Tree := (.split
    [o17x778,o17x919,o17x1083,o17x1208,o17x1087,o17x1242,o17x1290] q17x1f4_part_0304
    q17x1f4_part_0305 q17x1f4_part_0306 q17x1f4_part_0307)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0309 : Tree := (.leaf [o17x778, o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0310 : Tree := (.leaf [o17x778,o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0311 : Tree := (.leaf [o17x778,o17x1209,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0312 : Tree := (.leaf [o17x899,o17x1128])
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0313 : Tree := (.split [o17x1081, o17x1083, o17x1291,
    o17x1029, o17x1290, o17x1402, o17x1449, o17x1269] q17x1f4_part_0309 q17x1f4_part_0310
    q17x1f4_part_0311 q17x1f4_part_0312)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0314 : Tree := (.split [o17x1109, o17x1134, o17x1275,
    o17x1276, o17x1147, o17x1124, o17x1044, o17x1030,
   o17x1173, o17x1092, o17x1047, o17x1020, o17x1144, o17x1292, o17x1239, o17x1277, o17x1051,
   o17x1483, o17x1264, o17x1259, o17x1005, o17x991, o17x1054, o17x1155, o17x1116, o17x1506,
   o17x1508, o17x1159, o17x1061, o17x1220, o17x1430, o17x1436, o17x1185, o17x1266, o17x1027,
   o17x1281] q17x1f4_part_0302 q17x1f4_part_0303 q17x1f4_part_0308 q17x1f4_part_0313)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0315 : Tree := (.split [o17x1186, o17x1042, o17x1288,
    o17x897, o17x795, o17x1257, o17x1325, o17x1303, o17x1006,
   o17x1491, o17x1427, o17x1460, o17x1495, o17x1497, o17x1498, o17x1499, o17x1500, o17x1501,
   o17x1270, o17x1165, o17x1415, o17x1502, o17x1107, o17x1332, o17x1283, o17x1227, o17x1503,
   o17x1271, o17x1481] q17x1f4_part_0259 q17x1f4_part_0280 q17x1f4_part_0297 q17x1f4_part_0314)
/-- Generated certificate helper. -/
noncomputable def q17x1f4_part_0316 : Tree := (.split [] q17x1f4_part_0080 q17x1f4_part_0157
    q17x1f4_part_0238 q17x1f4_part_0315)

/-- Generated certificate tree. -/
noncomputable def q17x1f4 : Tree := q17x1f4_part_0316
theorem okq17x1f4 : (covered 17 dirs17 (0, 4, 4) (0, 0, 1) (1, 1, 0) q17x1f4 |||
  (sunMask% [
      "1z133/1z39/2z35/419z13/190000000002z13/402z35/4z108/6z22/2z277/1z118/21z18/2z2",
      "54/4018000000018z12/10001z28/2z121/22z22/4z100/1010008z21/8018z16/6z16/8z14/4z",
      "20/2000006z10/3z17/c00182z271/1z114/2z501/810000002z31/3z24/2z52/4z148/4z114/8",
      "z148/10c080000000302z13/100000012z118/1z105/4z40/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
