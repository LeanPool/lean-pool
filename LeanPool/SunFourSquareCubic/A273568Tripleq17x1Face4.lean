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
noncomputable def q17x1f4Part0000 : Tree := (.leaf [o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0001 : Tree := (.leaf [o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0002 : Tree := (.leaf [o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0004 : Tree := (.split [o17x815] q17x1f4Part0000
    q17x1f4Part0001 q17x1f4Part0002 q17x1f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0005 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0006 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0008 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0009 : Tree := (.split [o17x782] q17x1f4Part0005
    q17x1f4Part0006 q17x1f4Part0007 q17x1f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0014 : Tree := (.split [o17x815,o17x1455] q17x1f4Part0010
    q17x1f4Part0011 q17x1f4Part0012 q17x1f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0015 : Tree := (.leaf [o17x815,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0016 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0017 : Tree := (.leaf [o17x815,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0018 : Tree := (.leaf [o17x1047,o17x1336,o17x1455])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0019 : Tree := (.split [o17x1102] q17x1f4Part0015
    q17x1f4Part0016 q17x1f4Part0017 q17x1f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0020 : Tree := (.split [o17x777, o17x778, o17x780, o17x1137,
    o17x1085, o17x786, o17x787, o17x1238, o17x796, o17x745,
    o17x746, o17x752, o17x804, o17x805, o17x807, o17x1452, o17x1453, o17x1454] q17x1f4Part0004
    q17x1f4Part0009 q17x1f4Part0014 q17x1f4Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0021 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0022 : Tree := (.leaf [o17x783,o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0024 : Tree := (.leaf [o17x783,o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0025 : Tree := (.split [o17x777, o17x813, o17x780, o17x744,
    o17x852] q17x1f4Part0021 q17x1f4Part0022 q17x1f4Part0023 q17x1f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0026 : Tree := (.leaf [o17x777,o17x899,o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0027 : Tree := (.leaf [o17x852])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0028 : Tree := (.leaf [o17x852,o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0030 : Tree := (.leaf [o17x1037])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0031 : Tree := (.split [o17x780, o17x1137, o17x1085, o17x853,
    o17x975, o17x1458, o17x807, o17x1453, o17x1454,
   o17x1459] q17x1f4Part0027 q17x1f4Part0028 q17x1f4Part0029 q17x1f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0032 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0033 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0034 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0035 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0036 : Tree := (.split [o17x899,o17x813,o17x1037]
    q17x1f4Part0032 q17x1f4Part0033 q17x1f4Part0034 q17x1f4Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0037 : Tree := (.split [o17x778, o17x1077, o17x779, o17x787,
    o17x742, o17x983, o17x1238, o17x828, o17x796,
   o17x745, o17x746, o17x752, o17x991, o17x756, o17x825, o17x928, o17x1456, o17x1331, o17x1457]
    q17x1f4Part0025 q17x1f4Part0026 q17x1f4Part0031 q17x1f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0042 : Tree := (.split [o17x1085] q17x1f4Part0038
    q17x1f4Part0039 q17x1f4Part0040 q17x1f4Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0047 : Tree := (.split [o17x1085] q17x1f4Part0043
    q17x1f4Part0044 q17x1f4Part0045 q17x1f4Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0052 : Tree := (.split [o17x1085] q17x1f4Part0048
    q17x1f4Part0049 q17x1f4Part0050 q17x1f4Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0057 : Tree := (.split [o17x1251] q17x1f4Part0053
    q17x1f4Part0054 q17x1f4Part0055 q17x1f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0058 : Tree := (.split [o17x777, o17x778, o17x815, o17x780,
    o17x1137, o17x1086, o17x975, o17x1455] q17x1f4Part0042 q17x1f4Part0047 q17x1f4Part0052
    q17x1f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0059 : Tree := (.leaf [o17x1085, o17x975, o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0060 : Tree := (.leaf [o17x853,o17x746,o17x756,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0061 : Tree := (.leaf [o17x1085,o17x975,o17x1336,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0062 : Tree := (.leaf [o17x746,o17x1457])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0063 : Tree := (.split [o17x777, o17x778, o17x1086, o17x1238,
    o17x796, o17x752, o17x1354, o17x1453, o17x1454,
   o17x1455] q17x1f4Part0059 q17x1f4Part0060 q17x1f4Part0061 q17x1f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0064 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0065 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0066 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0067 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0068 : Tree := (.split [o17x778, o17x1077, o17x779, o17x853,
    o17x1291, o17x1238, o17x828, o17x796, o17x745,
   o17x746, o17x752, o17x928, o17x974, o17x1457] q17x1f4Part0064 q17x1f4Part0065
    q17x1f4Part0066 q17x1f4Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0069 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0070 : Tree := (.leaf [o17x1020,o17x752])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0071 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0072 : Tree := (.leaf [o17x1080,o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0073 : Tree := (.split [o17x778, o17x779, o17x1140, o17x1086,
    o17x1238, o17x1093, o17x796, o17x1286, o17x1354,
   o17x998, o17x1205, o17x1336, o17x1453, o17x1375, o17x1455] q17x1f4Part0069 q17x1f4Part0070
    q17x1f4Part0071 q17x1f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0074 : Tree := (.leaf [o17x1077, o17x746])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0075 : Tree := (.leaf [o17x899,o17x1296,o17x1423])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0076 : Tree := (.leaf [o17x1092,o17x1006,o17x998,o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0077 : Tree := (.leaf [o17x1186,o17x899,o17x1006])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0078 : Tree := (.split [o17x778, o17x1140, o17x1086,
    o17x1291, o17x1089, o17x1238, o17x1020, o17x1333, o17x752,
   o17x1354, o17x1101, o17x1205, o17x1461, o17x1441, o17x1462, o17x1463, o17x1464, o17x1319]
    q17x1f4Part0074 q17x1f4Part0075 q17x1f4Part0076 q17x1f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0079 : Tree := (.split [o17x780, o17x1137, o17x787, o17x791,
    o17x1090, o17x792, o17x1047, o17x1037, o17x991,
   o17x804, o17x1102, o17x1452, o17x1460, o17x1415, o17x917, o17x1456, o17x1273] q17x1f4Part0063
    q17x1f4Part0068 q17x1f4Part0073 q17x1f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0080 : Tree := (.split [o17x810, o17x1078, o17x814, o17x1079,
    o17x842, o17x1084, o17x1288, o17x793,
    o17x794, o17x795, o17x797, o17x1095, o17x1015, o17x958, o17x959, o17x1444, o17x1303, o17x802,
    o17x803, o17x1445, o17x987, o17x854, o17x1446, o17x1395, o17x1447, o17x1104, o17x1448,
    o17x1119, o17x1120, o17x1449, o17x1450, o17x1451, o17x980, o17x1271, o17x936] q17x1f4Part0020
    q17x1f4Part0037 q17x1f4Part0058 q17x1f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0081 : Tree := (.leaf [o17x778, o17x1077,
   o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0082 : Tree := (.leaf [o17x778, o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0083 : Tree := (.leaf [o17x740,o17x923])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0084 : Tree := (.leaf [o17x1078,o17x743])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0085 : Tree := (.leaf [o17x923])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0086 : Tree := (.split [o17x1002, o17x1207, o17x1291,
    o17x744, o17x745, o17x985, o17x770, o17x997] q17x1f4Part0082 q17x1f4Part0083
    q17x1f4Part0084 q17x1f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0087 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0089 : Tree := (.leaf [o17x778,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0090 : Tree := (.leaf [o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0091 : Tree := (.split
    [o17x1077,o17x1078,o17x1207,o17x1084,o17x794,o17x1444] q17x1f4Part0087 q17x1f4Part0088
    q17x1f4Part0089 q17x1f4Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0092 : Tree := (.leaf [o17x1078,
   o17x1084, o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0093 : Tree := (.leaf [o17x1473,o17x1176,o17x1437,o17x997])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0094 : Tree := (.leaf [o17x1078,o17x1084,o17x794,o17x1020])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0095 : Tree := (.leaf
    [o17x797,o17x1020,o17x1473,o17x1176,o17x1437])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0096 : Tree := (.split [o17x1207, o17x1291, o17x745,
    o17x1444, o17x1006, o17x1406, o17x770] q17x1f4Part0092 q17x1f4Part0093 q17x1f4Part0094
    q17x1f4Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0097 : Tree := (.split [o17x810, o17x813, o17x1079, o17x785,
    o17x787, o17x853, o17x741,
   o17x791, o17x828, o17x796, o17x1015, o17x990, o17x958, o17x1004, o17x959, o17x1303, o17x754,
   o17x999, o17x992, o17x939, o17x869, o17x1451, o17x917, o17x826] q17x1f4Part0081
    q17x1f4Part0086 q17x1f4Part0091 q17x1f4Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0098 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0099 : Tree := (.leaf [o17x740,o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0100 : Tree := (.leaf [o17x1079,o17x1176])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0101 : Tree := (.leaf [o17x784,o17x1437])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0102 : Tree := (.split [o17x810, o17x1207,
   o17x785, o17x923, o17x796, o17x958, o17x1019] q17x1f4Part0098 q17x1f4Part0099
    q17x1f4Part0100 q17x1f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0103 : Tree := (.leaf [o17x810, o17x922, o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0104 : Tree := (.leaf [o17x1186,o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0105 : Tree := (.leaf [o17x1186,o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0106 : Tree := (.leaf [o17x1186,o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0107 : Tree := (.split [o17x784, o17x785, o17x897, o17x1020,
    o17x1019, o17x1476, o17x992, o17x1437] q17x1f4Part0103 q17x1f4Part0104 q17x1f4Part0105
    q17x1f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0108 : Tree := (.leaf [o17x923, o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0109 : Tree := (.leaf [o17x1186,o17x784,o17x897])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0110 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0111 : Tree := (.leaf [o17x784,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0112 : Tree := (.split [o17x810, o17x1207, o17x785, o17x1020,
    o17x1019, o17x1176, o17x999, o17x1125, o17x1437] q17x1f4Part0108 q17x1f4Part0109
    q17x1f4Part0110 q17x1f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0113 : Tree := (.leaf [o17x1186,o17x810,o17x784,o17x897])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0114 : Tree := (.split [o17x813, o17x1001, o17x1002, o17x838,
    o17x853, o17x741, o17x1291, o17x791, o17x880,
   o17x1023, o17x828, o17x744, o17x990, o17x1003, o17x985, o17x1021, o17x1004, o17x959, o17x1473,
   o17x750, o17x850, o17x754, o17x1006, o17x1008, o17x1022, o17x932, o17x1405, o17x1406, o17x869,
   o17x770, o17x1474, o17x1475, o17x996, o17x896, o17x826, o17x873] q17x1f4Part0102
    q17x1f4Part0107 q17x1f4Part0112 q17x1f4Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0115 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0116 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0117 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0118 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0119 : Tree := (.split [o17x1078, o17x879, o17x1084, o17x853,
    o17x828, o17x745,
   o17x1015, o17x958] q17x1f4Part0115 q17x1f4Part0116 q17x1f4Part0117 q17x1f4Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0120 : Tree := (.leaf [o17x813,o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0121 : Tree := (.leaf [o17x813,o17x1002])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0122 : Tree := (.leaf [o17x1078,o17x1084,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0123 : Tree := (.leaf [o17x1078,o17x1473])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0124 : Tree := (.split
    [o17x1186,o17x879,o17x853,o17x797,o17x1021] q17x1f4Part0120 q17x1f4Part0121
    q17x1f4Part0122 q17x1f4Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0125 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0126 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0127 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0128 : Tree := (.leaf [o17x853])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0129 : Tree := (.split [o17x1186,o17x778] q17x1f4Part0125
    q17x1f4Part0126 q17x1f4Part0127 q17x1f4Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0130 : Tree := (.leaf [o17x879,o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0131 : Tree := (.leaf [o17x879])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0132 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0133 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0134 : Tree := (.split
    [o17x1186,o17x1078,o17x1084,o17x853,o17x1173,o17x1092] q17x1f4Part0130 q17x1f4Part0131
    q17x1f4Part0132 q17x1f4Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0135 : Tree := (.split [o17x810, o17x1207, o17x1079, o17x780,
    o17x785, o17x787, o17x741, o17x1298, o17x1291,
   o17x1088, o17x791, o17x880, o17x795, o17x1047, o17x1020, o17x990, o17x1477, o17x1004, o17x959,
   o17x1444, o17x1303, o17x804, o17x1102, o17x999, o17x1296, o17x1460, o17x1022, o17x1437,
   o17x1415, o17x917, o17x1478] q17x1f4Part0119 q17x1f4Part0124 q17x1f4Part0129
    q17x1f4Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0136 : Tree := (.leaf [o17x813, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0137 : Tree := (.leaf [o17x813,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0138 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0139 : Tree := (.leaf [o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0140 : Tree := (.split [o17x810, o17x1079, o17x879, o17x785,
    o17x741,
   o17x1088, o17x959] q17x1f4Part0136 q17x1f4Part0137 q17x1f4Part0138 q17x1f4Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0141 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0142 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0143 : Tree := (.leaf [o17x1079,o17x1288,o17x959])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0144 : Tree := (.leaf [o17x780,o17x1275,o17x1032])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0145 : Tree := (.split [o17x810, o17x784, o17x741, o17x791,
    o17x881, o17x897, o17x1172, o17x828, o17x750,
   o17x754, o17x1019, o17x804, o17x1482, o17x869, o17x996] q17x1f4Part0141 q17x1f4Part0142
    q17x1f4Part0143 q17x1f4Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0146 : Tree := (.leaf [o17x785,o17x1092])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0147 : Tree := (.leaf [o17x881,o17x1172,o17x828])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0148 : Tree := (.leaf [o17x1275,o17x1092,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0149 : Tree := (.leaf [o17x1275,o17x881,o17x1165])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0150 : Tree := (.split
    [o17x810,o17x1079,o17x780,o17x741,o17x1288,o17x897,o17x959] q17x1f4Part0146 q17x1f4Part0147
    q17x1f4Part0148 q17x1f4Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0151 : Tree := (.leaf [o17x810, o17x741])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0152 : Tree := (.leaf [o17x810,o17x1446])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0153 : Tree := (.leaf [o17x741,o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0154 : Tree := (.leaf [o17x1061])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0155 : Tree := (.split [o17x1079, o17x780, o17x1275, o17x784,
    o17x1288, o17x881, o17x897, o17x1172, o17x1032,
   o17x1292, o17x1297, o17x1277, o17x1483, o17x1445] q17x1f4Part0151 q17x1f4Part0152
    q17x1f4Part0153 q17x1f4Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0156 : Tree := (.split [o17x1186, o17x1001, o17x1002,
    o17x853, o17x1291, o17x880, o17x1173, o17x1023, o17x1020,
   o17x1479, o17x1021, o17x1004, o17x1473, o17x1099, o17x1480, o17x1325, o17x799, o17x1006,
   o17x1460, o17x1022, o17x1401, o17x1203, o17x1409, o17x1403, o17x1410, o17x770, o17x1474,
   o17x1415, o17x1414, o17x1107, o17x1481] q17x1f4Part0140 q17x1f4Part0145 q17x1f4Part0150
    q17x1f4Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0157 : Tree := (.split [o17x899, o17x983, o17x1029, o17x1090,
    o17x1017, o17x746, o17x1326, o17x1037, o17x991,
   o17x1465, o17x937, o17x1007, o17x806, o17x1466, o17x1317, o17x854, o17x1467, o17x1468,
   o17x1469, o17x1470, o17x995, o17x1441, o17x868, o17x1039, o17x1471, o17x1463, o17x1423,
   o17x1472, o17x1457] q17x1f4Part0097 q17x1f4Part0114 q17x1f4Part0135 q17x1f4Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0162 : Tree := (.split [o17x786] q17x1f4Part0158
    q17x1f4Part0159 q17x1f4Part0160 q17x1f4Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0167 : Tree := (.split [o17x975] q17x1f4Part0163
    q17x1f4Part0164 q17x1f4Part0165 q17x1f4Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0172 : Tree := (.split [o17x786] q17x1f4Part0168
    q17x1f4Part0169 q17x1f4Part0170 q17x1f4Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0177 : Tree := (.split [o17x786] q17x1f4Part0173
    q17x1f4Part0174 q17x1f4Part0175 q17x1f4Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0178 : Tree := (.split [o17x777, o17x810, o17x815, o17x1079,
    o17x842, o17x1251, o17x797, o17x1452] q17x1f4Part0162 q17x1f4Part0167 q17x1f4Part0172
    q17x1f4Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0179 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0180 : Tree := (.leaf [o17x779,o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0181 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0182 : Tree := (.leaf [o17x1291,o17x1048])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0183 : Tree := (.split [o17x810, o17x814, o17x1080, o17x1043,
    o17x1087, o17x954, o17x792, o17x797, o17x1015,
   o17x1333, o17x1336, o17x1452, o17x1490, o17x917, o17x1375, o17x1274] q17x1f4Part0179
    q17x1f4Part0180 q17x1f4Part0181 q17x1f4Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0184 : Tree := (.leaf [o17x791, o17x991, o17x1336, o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0185 : Tree := (.leaf [o17x1186,o17x899,o17x991])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0186 : Tree := (.leaf [o17x782,o17x1042])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0187 : Tree := (.leaf [o17x1186,o17x1427,o17x1252])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0188 : Tree := (.split [o17x810, o17x814, o17x1043, o17x1291,
    o17x954, o17x794, o17x797, o17x1020, o17x1333,
   o17x1048, o17x1354, o17x803, o17x1491, o17x1492, o17x1307, o17x1447, o17x1415, o17x917,
   o17x1493] q17x1f4Part0184 q17x1f4Part0185 q17x1f4Part0186 q17x1f4Part0187)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0189 : Tree := (.leaf [o17x786, o17x1251, o17x1495,
    o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0190 : Tree := (.leaf [o17x1042,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0191 : Tree := (.leaf [o17x786,o17x1251,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0192 : Tree := (.leaf [o17x1147,o17x1042,o17x1056,o17x1495])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0193 : Tree := (.split [o17x810, o17x815, o17x1043, o17x1087,
    o17x954, o17x797, o17x1333, o17x1048, o17x1452,
   o17x1490, o17x1494] q17x1f4Part0189 q17x1f4Part0190 q17x1f4Part0191 q17x1f4Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0194 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0195 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0196 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0197 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0198 : Tree := (.split [o17x810, o17x1080, o17x782, o17x1147,
    o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1020, o17x1048, o17x1214, o17x1252, o17x1495] q17x1f4Part0194 q17x1f4Part0195
    q17x1f4Part0196 q17x1f4Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0199 : Tree := (.split [o17x1079, o17x842, o17x1084, o17x741,
    o17x1092, o17x795, o17x1093, o17x1303, o17x1006,
   o17x804, o17x1102, o17x999, o17x1205, o17x1489, o17x1441, o17x1455, o17x1472] q17x1f4Part0183
    q17x1f4Part0188 q17x1f4Part0193 q17x1f4Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0204 : Tree := (.split [o17x777, o17x1452] q17x1f4Part0200
    q17x1f4Part0201 q17x1f4Part0202 q17x1f4Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0205 : Tree := (.leaf [o17x777,o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0206 : Tree := (.leaf [o17x741,o17x1452,o17x1375])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0207 : Tree := (.leaf [o17x777,o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0208 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0209 : Tree := (.split [o17x804] q17x1f4Part0205
    q17x1f4Part0206 q17x1f4Part0207 q17x1f4Part0208)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0210 : Tree := (.leaf [o17x1452])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0212 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0213 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0214 : Tree := (.split [o17x777] q17x1f4Part0210
    q17x1f4Part0211 q17x1f4Part0212 q17x1f4Part0213)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0216 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0217 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0218 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0219 : Tree := (.split [o17x1077] q17x1f4Part0215
    q17x1f4Part0216 q17x1f4Part0217 q17x1f4Part0218)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0220 : Tree := (.split [o17x810, o17x815, o17x1079, o17x842,
    o17x1084, o17x1085, o17x786, o17x1042, o17x1043,
   o17x1087, o17x954, o17x1048, o17x1102, o17x1103, o17x1490, o17x1494, o17x1455] q17x1f4Part0204
    q17x1f4Part0209 q17x1f4Part0214 q17x1f4Part0219)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0222 : Tree := (.leaf [o17x1303])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0223 : Tree := (.leaf [o17x1146])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0224 : Tree := (.leaf [o17x1146,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0225 : Tree := (.split [o17x1079, o17x842, o17x786, o17x1147,
    o17x1251, o17x1445, o17x1496,
   o17x1490, o17x1494, o17x1106] q17x1f4Part0221 q17x1f4Part0222 q17x1f4Part0223
    q17x1f4Part0224)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0226 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0227 : Tree := (.leaf [o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0228 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0229 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0230 : Tree := (.split [o17x1186,o17x1109,o17x1303]
    q17x1f4Part0226 q17x1f4Part0227 q17x1f4Part0228 q17x1f4Part0229)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0232 : Tree := (.leaf [o17x1082,o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0233 : Tree := (.leaf [o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0234 : Tree := (.leaf [o17x1082,o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0235 : Tree := (.split
    [o17x815,o17x1109,o17x1079,o17x1044,o17x1146] q17x1f4Part0231 q17x1f4Part0232
    q17x1f4Part0233 q17x1f4Part0234)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0236 : Tree := (.leaf [o17x1186,o17x815,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0237 : Tree := (.split [o17x810, o17x1080, o17x782, o17x1084,
    o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1046, o17x1257, o17x1048, o17x1006, o17x1056, o17x1489, o17x1214, o17x1395, o17x1495,
   o17x1117] q17x1f4Part0225 q17x1f4Part0230 q17x1f4Part0235 q17x1f4Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0238 : Tree := (.split [o17x778, o17x1140, o17x780, o17x781,
    o17x1137, o17x787, o17x788, o17x1086, o17x1088,
   o17x1089, o17x1090, o17x1017, o17x1242, o17x1239, o17x1484, o17x1286, o17x1037, o17x1100,
   o17x1101, o17x1458, o17x1255, o17x854, o17x1218, o17x1476, o17x822, o17x823, o17x1485,
   o17x1486, o17x809, o17x1462, o17x1487, o17x1262, o17x1271, o17x1488, o17x1331] q17x1f4Part0178
    q17x1f4Part0199 q17x1f4Part0220 q17x1f4Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0239 : Tree := (.leaf [o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0240 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0241 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0242 : Tree := (.leaf [o17x1147])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0243 : Tree := (.split [o17x810, o17x899] q17x1f4Part0239
    q17x1f4Part0240 q17x1f4Part0241 q17x1f4Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0244 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0245 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0246 : Tree := (.leaf [o17x1168,o17x842])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0247 : Tree := (.leaf [o17x1168])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0248 : Tree := (.split
    [o17x899,o17x781,o17x787,o17x1147,o17x791,o17x880] q17x1f4Part0244 q17x1f4Part0245
    q17x1f4Part0246 q17x1f4Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0249 : Tree := (.leaf [o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0250 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0251 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0252 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0253 : Tree := (.split
    [o17x1168,o17x781,o17x787,o17x1147,o17x1124,o17x1043,o17x1242,o17x1286] q17x1f4Part0249
    q17x1f4Part0250 q17x1f4Part0251 q17x1f4Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0254 : Tree := (.leaf [o17x781,o17x787,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0255 : Tree := (.leaf [o17x781,o17x1483])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0256 : Tree := (.leaf [o17x1109,o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0257 : Tree := (.leaf [o17x1109,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0258 : Tree := (.split
    [o17x899,o17x1168,o17x1147,o17x1086,o17x1292] q17x1f4Part0254 q17x1f4Part0255
    q17x1f4Part0256 q17x1f4Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0259 : Tree := (.split [o17x778, o17x1079, o17x919, o17x780,
    o17x1083, o17x1084, o17x741,
   o17x1291, o17x1090, o17x793, o17x1173, o17x1092, o17x1047, o17x1035, o17x1020, o17x1239,
   o17x1277, o17x1484, o17x1264, o17x1504, o17x1037, o17x804, o17x1102, o17x1205, o17x1505,
   o17x1402, o17x1441, o17x1027, o17x1273, o17x1031, o17x1472] q17x1f4Part0243 q17x1f4Part0248
    q17x1f4Part0253 q17x1f4Part0258)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0260 : Tree := (.leaf [o17x1001, o17x791, o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0261 : Tree := (.leaf [o17x1001,o17x791,o17x868])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0262 : Tree := (.leaf [o17x1083,o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0263 : Tree := (.leaf [o17x1124,o17x1044,o17x1172])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0264 : Tree := (.split [o17x778, o17x1002, o17x1079,
    o17x1029,
   o17x1017, o17x1047, o17x1239] q17x1f4Part0260 q17x1f4Part0261 q17x1f4Part0262
    q17x1f4Part0263)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0265 : Tree := (.leaf [o17x1092, o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0266 : Tree := (.leaf [o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0267 : Tree := (.leaf [o17x778,o17x1047])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0268 : Tree := (.leaf [o17x778,o17x1488])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0269 : Tree := (.split [o17x1001, o17x1002, o17x1079,
    o17x1081, o17x1044, o17x1029, o17x1017, o17x1172,
   o17x1021, o17x1004, o17x1032, o17x1473, o17x1297, o17x1458] q17x1f4Part0265 q17x1f4Part0266
    q17x1f4Part0267 q17x1f4Part0268)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0270 : Tree := (.leaf [o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0271 : Tree := (.leaf [o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0272 : Tree := (.leaf [o17x1109,o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0273 : Tree := (.leaf [o17x1109,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0274 : Tree := (.split
    [o17x778,o17x1168,o17x780,o17x1083,o17x793,o17x1047,o17x1239] q17x1f4Part0270
    q17x1f4Part0271 q17x1f4Part0272 q17x1f4Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0275 : Tree := (.leaf [o17x1079,
   o17x1017, o17x1239])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0276 : Tree := (.leaf [o17x1001,o17x1079,o17x1297])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0277 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0278 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0279 : Tree := (.split [o17x778, o17x1081, o17x1124,
    o17x1044, o17x1029, o17x1172, o17x1092, o17x1047,
   o17x1051, o17x1290, o17x1054, o17x1102, o17x1159, o17x1266, o17x1507] q17x1f4Part0275
    q17x1f4Part0276 q17x1f4Part0277 q17x1f4Part0278)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0280 : Tree := (.split [o17x899, o17x1275, o17x1276,
    o17x1147, o17x1291, o17x1030, o17x880, o17x1173, o17x1020,
   o17x1479, o17x1099, o17x1326, o17x1292, o17x1480, o17x1277, o17x799, o17x1483, o17x991,
   o17x806, o17x1467, o17x1506, o17x1401, o17x1061, o17x1441, o17x1409, o17x1410, o17x1027,
   o17x915, o17x1414, o17x1439, o17x1472] q17x1f4Part0264 q17x1f4Part0269 q17x1f4Part0274
    q17x1f4Part0279)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0281 : Tree := (.leaf [o17x810, o17x1079])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0282 : Tree := (.leaf [o17x741])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0283 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0284 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0285 : Tree := (.split [o17x919, o17x781,
   o17x782, o17x787, o17x1086, o17x1484] q17x1f4Part0281 q17x1f4Part0282 q17x1f4Part0283
    q17x1f4Part0284)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0286 : Tree := (.leaf [o17x781,
   o17x787, o17x1086, o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0287 : Tree := (.leaf
    [o17x1086,o17x1291,o17x1483,o17x1402,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0288 : Tree := (.leaf [o17x781,o17x787,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0289 : Tree := (.leaf [o17x1483,o17x1265,o17x1402,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0290 : Tree := (.split [o17x919, o17x1043, o17x1020,
    o17x1484, o17x991, o17x1061, o17x1436] q17x1f4Part0286 q17x1f4Part0287 q17x1f4Part0288
    q17x1f4Part0289)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0291 : Tree := (.leaf [o17x810,o17x1040,o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0292 : Tree := (.leaf [o17x781, o17x1045])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0293 : Tree := (.leaf [o17x1208])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0294 : Tree := (.leaf [o17x810,o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0295 : Tree := (.leaf [o17x1040,o17x1208])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0296 : Tree := (.split [o17x919, o17x1276, o17x1043,
    o17x1044, o17x1020, o17x1259, o17x1265, o17x1061] q17x1f4Part0292 q17x1f4Part0293
    q17x1f4Part0294 q17x1f4Part0295)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0297 : Tree := (.split [o17x778, o17x1109, o17x780, o17x1083,
    o17x1084, o17x1147, o17x1124, o17x1087, o17x1092,
   o17x1047, o17x1242, o17x1239, o17x1277, o17x1264, o17x1286, o17x1037, o17x1054, o17x1205,
   o17x1116, o17x1159, o17x1225, o17x1486, o17x1269, o17x1273] q17x1f4Part0285 q17x1f4Part0290
    q17x1f4Part0291 q17x1f4Part0296)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0298 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0299 : Tree := (.leaf [o17x1081,o17x799])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0300 : Tree := (.leaf [o17x1208,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0301 : Tree := (.leaf [o17x899,o17x1081,o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0302 : Tree := (.split [o17x778, o17x919, o17x1083, o17x1291,
    o17x1290, o17x1402, o17x831, o17x891,
   o17x1273] q17x1f4Part0298 q17x1f4Part0299 q17x1f4Part0300 q17x1f4Part0301)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0303 : Tree := (.leaf [o17x778,o17x899,o17x1081,o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0304 : Tree := (.leaf [o17x780,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0305 : Tree := (.leaf [o17x1081,o17x1402])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0306 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0307 : Tree := (.leaf [o17x1040,o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0308 : Tree := (.split
    [o17x778,o17x919,o17x1083,o17x1208,o17x1087,o17x1242,o17x1290] q17x1f4Part0304
    q17x1f4Part0305 q17x1f4Part0306 q17x1f4Part0307)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0309 : Tree := (.leaf [o17x778, o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0310 : Tree := (.leaf [o17x778,o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0311 : Tree := (.leaf [o17x778,o17x1209,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0312 : Tree := (.leaf [o17x899,o17x1128])
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0313 : Tree := (.split [o17x1081, o17x1083, o17x1291,
    o17x1029, o17x1290, o17x1402, o17x1449, o17x1269] q17x1f4Part0309 q17x1f4Part0310
    q17x1f4Part0311 q17x1f4Part0312)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0314 : Tree := (.split [o17x1109, o17x1134, o17x1275,
    o17x1276, o17x1147, o17x1124, o17x1044, o17x1030,
   o17x1173, o17x1092, o17x1047, o17x1020, o17x1144, o17x1292, o17x1239, o17x1277, o17x1051,
   o17x1483, o17x1264, o17x1259, o17x1005, o17x991, o17x1054, o17x1155, o17x1116, o17x1506,
   o17x1508, o17x1159, o17x1061, o17x1220, o17x1430, o17x1436, o17x1185, o17x1266, o17x1027,
   o17x1281] q17x1f4Part0302 q17x1f4Part0303 q17x1f4Part0308 q17x1f4Part0313)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0315 : Tree := (.split [o17x1186, o17x1042, o17x1288,
    o17x897, o17x795, o17x1257, o17x1325, o17x1303, o17x1006,
   o17x1491, o17x1427, o17x1460, o17x1495, o17x1497, o17x1498, o17x1499, o17x1500, o17x1501,
   o17x1270, o17x1165, o17x1415, o17x1502, o17x1107, o17x1332, o17x1283, o17x1227, o17x1503,
   o17x1271, o17x1481] q17x1f4Part0259 q17x1f4Part0280 q17x1f4Part0297 q17x1f4Part0314)
/-- Generated certificate helper. -/
noncomputable def q17x1f4Part0316 : Tree := (.split [] q17x1f4Part0080 q17x1f4Part0157
    q17x1f4Part0238 q17x1f4Part0315)

/-- Generated certificate tree. -/
noncomputable def q17x1f4 : Tree := q17x1f4Part0316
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
