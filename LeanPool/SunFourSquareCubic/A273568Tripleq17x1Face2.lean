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


/-- Subdivision tree `q17x1f2` for the tripleq17x1face2 case. -/
noncomputable def q17x1f2_part_0000 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0001 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0003 : Tree := (.leaf [o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0004 : Tree := (.split [o17x810] q17x1f2_part_0000
    q17x1f2_part_0001 q17x1f2_part_0002 q17x1f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0005 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0006 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0007 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0009 : Tree := (.split [o17x781] q17x1f2_part_0005
    q17x1f2_part_0006 q17x1f2_part_0007 q17x1f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0010 : Tree := (.leaf [o17x810,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0011 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0012 : Tree := (.leaf [o17x1046,o17x1317,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0013 : Tree := (.leaf [o17x810,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0014 : Tree := (.split [o17x1100] q17x1f2_part_0010
    q17x1f2_part_0011 q17x1f2_part_0012 q17x1f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0019 : Tree := (.split [o17x810,o17x1316] q17x1f2_part_0015
    q17x1f2_part_0016 q17x1f2_part_0017 q17x1f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0020 : Tree := (.split [o17x777, o17x778, o17x779, o17x1083,
    o17x1084, o17x786, o17x787, o17x1288, o17x745,
    o17x797, o17x746, o17x751, o17x802, o17x803, o17x806, o17x1313, o17x1314, o17x1315]
    q17x1f2_part_0004 q17x1f2_part_0009 q17x1f2_part_0014 q17x1f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0021 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0022 : Tree := (.leaf [o17x784,o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0023 : Tree := (.leaf [o17x784,o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0025 : Tree := (.split [o17x778, o17x812, o17x779, o17x743,
    o17x846] q17x1f2_part_0021 q17x1f2_part_0022 q17x1f2_part_0023 q17x1f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0026 : Tree := (.leaf [o17x778,o17x898,o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0027 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0028 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0029 : Tree := (.leaf [o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0030 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0031 : Tree := (.split [o17x898,o17x812,o17x976]
    q17x1f2_part_0027 q17x1f2_part_0028 q17x1f2_part_0029 q17x1f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0032 : Tree := (.leaf [o17x846])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0033 : Tree := (.leaf [o17x846,o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0034 : Tree := (.leaf [o17x976])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0036 : Tree := (.split [o17x779, o17x1083, o17x1084, o17x848,
    o17x1035, o17x803, o17x806, o17x1321, o17x1315,
   o17x1322] q17x1f2_part_0032 q17x1f2_part_0033 q17x1f2_part_0034 q17x1f2_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0037 : Tree := (.split [o17x777, o17x1078, o17x780, o17x786,
    o17x741, o17x920, o17x1288, o17x829, o17x745,
   o17x797, o17x746, o17x751, o17x754, o17x930, o17x822, o17x989, o17x1318, o17x1319, o17x1320]
    q17x1f2_part_0025 q17x1f2_part_0026 q17x1f2_part_0031 q17x1f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0038 : Tree := (.leaf [o17x1084, o17x1035, o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0039 : Tree := (.leaf [o17x848,o17x745,o17x754,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0040 : Tree := (.leaf [o17x745,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0041 : Tree := (.leaf [o17x1084,o17x1035,o17x1317,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0042 : Tree := (.split [o17x777,
   o17x778, o17x1087, o17x1288, o17x797, o17x1325, o17x751, o17x1321, o17x1315, o17x1316]
    q17x1f2_part_0038 q17x1f2_part_0039 q17x1f2_part_0040 q17x1f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0043 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0044 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0045 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0046 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0047 : Tree := (.split [o17x777, o17x1078, o17x780, o17x848,
    o17x1240, o17x1288, o17x829, o17x745, o17x797,
   o17x746, o17x751, o17x989, o17x1033, o17x1320] q17x1f2_part_0043 q17x1f2_part_0044
    q17x1f2_part_0045 q17x1f2_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0048 : Tree := (.leaf [o17x1078, o17x745])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0049 : Tree := (.leaf [o17x898,o17x1249,o17x989])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0050 : Tree := (.leaf [o17x1187,o17x898,o17x945])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0051 : Tree := (.leaf [o17x1089,o17x945,o17x937,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0052 : Tree := (.split [o17x777, o17x1110, o17x1087,
    o17x1240, o17x1288, o17x1092, o17x955, o17x1326, o17x1325,
   o17x751, o17x1103, o17x1195, o17x1327, o17x1314, o17x1328, o17x1329, o17x1330, o17x1331]
    q17x1f2_part_0048 q17x1f2_part_0049 q17x1f2_part_0050 q17x1f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0053 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0054 : Tree := (.leaf [o17x955,o17x751])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0055 : Tree := (.leaf [o17x1079,o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0056 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0057 : Tree := (.split [o17x777, o17x1110, o17x780, o17x1087,
    o17x1288, o17x1090, o17x797, o17x1239, o17x1325,
   o17x937, o17x1195, o17x1317, o17x1314, o17x1332, o17x1316] q17x1f2_part_0053 q17x1f2_part_0054
    q17x1f2_part_0055 q17x1f2_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0058 : Tree := (.split [o17x779, o17x1083, o17x786, o17x794,
    o17x795, o17x1093, o17x1046, o17x1100, o17x802,
   o17x976, o17x930, o17x1313, o17x1323, o17x1324, o17x908, o17x1318, o17x1226] q17x1f2_part_0042
    q17x1f2_part_0047 q17x1f2_part_0052 q17x1f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0063 : Tree := (.split [o17x1084] q17x1f2_part_0059
    q17x1f2_part_0060 q17x1f2_part_0061 q17x1f2_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0068 : Tree := (.split [o17x1084] q17x1f2_part_0064
    q17x1f2_part_0065 q17x1f2_part_0066 q17x1f2_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0073 : Tree := (.split [o17x1298] q17x1f2_part_0069
    q17x1f2_part_0070 q17x1f2_part_0071 q17x1f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0078 : Tree := (.split [o17x1084] q17x1f2_part_0074
    q17x1f2_part_0075 q17x1f2_part_0076 q17x1f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0079 : Tree := (.split [o17x777, o17x778, o17x810, o17x779,
    o17x1083, o17x1087, o17x1035, o17x1316] q17x1f2_part_0063 q17x1f2_part_0068 q17x1f2_part_0073
    q17x1f2_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0080 : Tree := (.split [o17x815, o17x1077, o17x847, o17x1080,
    o17x785, o17x1085, o17x790, o17x791,
    o17x792, o17x1238, o17x796, o17x1094, o17x1014, o17x1015, o17x1305, o17x959, o17x1101,
    o17x1253, o17x804, o17x805, o17x926, o17x1306, o17x1307, o17x849, o17x1117, o17x1118,
    o17x1308, o17x1309, o17x1310, o17x1105, o17x1311, o17x1312, o17x968, o17x997, o17x1224]
    q17x1f2_part_0020 q17x1f2_part_0037 q17x1f2_part_0058 q17x1f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0081 : Tree := (.leaf [o17x777, o17x1078, o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0082 : Tree := (.leaf [o17x777, o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0083 : Tree := (.leaf [o17x739,o17x922])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0084 : Tree := (.leaf [o17x922])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0085 : Tree := (.leaf [o17x1077,o17x744])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0086 : Tree := (.split [o17x941, o17x1197, o17x1240, o17x743,
    o17x746, o17x924, o17x764, o17x936] q17x1f2_part_0082 q17x1f2_part_0083 q17x1f2_part_0084
    q17x1f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0087 : Tree := (.leaf [o17x1077,
   o17x1085, o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0088 : Tree := (.leaf [o17x1345,o17x1177,o17x1346,o17x936])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0089 : Tree := (.leaf
    [o17x796,o17x955,o17x1345,o17x1177,o17x1346])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0090 : Tree := (.leaf [o17x1077,o17x1085,o17x791,o17x955])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0091 : Tree := (.split [o17x1197, o17x1240, o17x746,
    o17x1305, o17x945, o17x764, o17x1344] q17x1f2_part_0087 q17x1f2_part_0088 q17x1f2_part_0089
    q17x1f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0092 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0094 : Tree := (.leaf [o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0095 : Tree := (.leaf [o17x777,o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0096 : Tree := (.split
    [o17x1077,o17x1078,o17x1197,o17x1085,o17x791,o17x1305] q17x1f2_part_0092 q17x1f2_part_0093
    q17x1f2_part_0094 q17x1f2_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0097 : Tree := (.split [o17x815, o17x812, o17x1080, o17x842,
    o17x786, o17x848, o17x742, o17x794,
   o17x829, o17x797, o17x1014, o17x1015, o17x942, o17x929, o17x959, o17x1253, o17x756, o17x938,
   o17x865, o17x1000, o17x1310, o17x934, o17x908, o17x827] q17x1f2_part_0081 q17x1f2_part_0086
    q17x1f2_part_0091 q17x1f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0098 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0099 : Tree := (.leaf [o17x739,o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0100 : Tree := (.leaf [o17x783,o17x1346])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0101 : Tree := (.leaf [o17x1080,o17x1177])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0102 : Tree := (.split [o17x815, o17x1197,
   o17x842, o17x922, o17x797, o17x1014, o17x1350] q17x1f2_part_0098 q17x1f2_part_0099
    q17x1f2_part_0100 q17x1f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0103 : Tree := (.leaf [o17x815, o17x923, o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0104 : Tree := (.leaf [o17x1187,o17x861])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0105 : Tree := (.leaf [o17x1187,o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0106 : Tree := (.leaf [o17x1187,o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0107 : Tree := (.split [o17x783, o17x842, o17x895, o17x955,
    o17x885, o17x1346, o17x1351, o17x934] q17x1f2_part_0103 q17x1f2_part_0104 q17x1f2_part_0105
    q17x1f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0108 : Tree := (.leaf [o17x1187,o17x815,o17x783,o17x895])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0109 : Tree := (.leaf [o17x922, o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0110 : Tree := (.leaf [o17x1187,o17x783,o17x895])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0111 : Tree := (.leaf [o17x783,o17x1097])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0112 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0113 : Tree := (.split [o17x815, o17x1197, o17x842, o17x955,
    o17x1350, o17x1177, o17x938, o17x1346, o17x1126] q17x1f2_part_0109 q17x1f2_part_0110
    q17x1f2_part_0111 q17x1f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0114 : Tree := (.split [o17x812, o17x940, o17x941, o17x839,
    o17x848, o17x742, o17x1240, o17x963, o17x882,
   o17x794, o17x829, o17x743, o17x956, o17x1015, o17x942, o17x1345, o17x748, o17x929, o17x943,
   o17x924, o17x845, o17x945, o17x756, o17x865, o17x764, o17x993, o17x1347, o17x1344, o17x1348,
   o17x1349, o17x931, o17x894, o17x957, o17x950, o17x827, o17x874] q17x1f2_part_0102
    q17x1f2_part_0107 q17x1f2_part_0108 q17x1f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0115 : Tree := (.leaf [o17x812, o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0116 : Tree := (.leaf [o17x812,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0117 : Tree := (.leaf [o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0118 : Tree := (.leaf [o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0119 : Tree := (.split [o17x815, o17x878, o17x1080, o17x842,
    o17x742,
   o17x1238, o17x1015] q17x1f2_part_0115 q17x1f2_part_0116 q17x1f2_part_0117 q17x1f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0120 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0121 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0122 : Tree := (.leaf [o17x779,o17x1228,o17x973])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0123 : Tree := (.leaf [o17x779,o17x1238,o17x1015])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0124 : Tree := (.split [o17x815, o17x783, o17x742, o17x895,
    o17x1170, o17x794, o17x883, o17x829, o17x748,
   o17x802, o17x1362, o17x756, o17x865, o17x931, o17x1363] q17x1f2_part_0120 q17x1f2_part_0121
    q17x1f2_part_0122 q17x1f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0125 : Tree := (.leaf [o17x815, o17x742])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0126 : Tree := (.leaf [o17x815,o17x1306])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0127 : Tree := (.leaf [o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0128 : Tree := (.leaf [o17x742,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0129 : Tree := (.split [o17x779, o17x1080, o17x1228, o17x783,
    o17x895, o17x1170, o17x1238, o17x883, o17x973,
   o17x1241, o17x1250, o17x1230, o17x1364, o17x1362] q17x1f2_part_0125 q17x1f2_part_0126
    q17x1f2_part_0127 q17x1f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0130 : Tree := (.leaf [o17x842,o17x1089])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0131 : Tree := (.leaf [o17x1170,o17x883,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0132 : Tree := (.leaf [o17x1228,o17x1089,o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0133 : Tree := (.leaf [o17x1228,o17x1089,o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0134 : Tree := (.split
    [o17x815,o17x779,o17x1080,o17x742,o17x895,o17x1238,o17x1015] q17x1f2_part_0130 q17x1f2_part_0131
    q17x1f2_part_0132 q17x1f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0135 : Tree := (.split [o17x1187, o17x940, o17x941, o17x848,
    o17x1240, o17x963, o17x1171, o17x882, o17x955,
   o17x1352, o17x956, o17x942, o17x1345, o17x1097, o17x1353, o17x1354, o17x801, o17x945,
   o17x1323, o17x1355, o17x764, o17x1348, o17x1324, o17x1356, o17x1357, o17x1358, o17x1359,
   o17x1360, o17x1193, o17x1106, o17x1361] q17x1f2_part_0119 q17x1f2_part_0124 q17x1f2_part_0129
    q17x1f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0136 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0137 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0138 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0139 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0140 : Tree := (.split [o17x1077, o17x878, o17x1085, o17x848,
    o17x829, o17x746,
   o17x1014, o17x959] q17x1f2_part_0136 q17x1f2_part_0137 q17x1f2_part_0138 q17x1f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0141 : Tree := (.leaf [o17x812,o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0142 : Tree := (.leaf [o17x812,o17x941])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0143 : Tree := (.leaf [o17x1077,o17x1345])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0144 : Tree := (.leaf [o17x1077,o17x1085,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0145 : Tree := (.split
    [o17x1187,o17x878,o17x848,o17x796,o17x956] q17x1f2_part_0141 q17x1f2_part_0142 q17x1f2_part_0143
    q17x1f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0146 : Tree := (.leaf [o17x878,o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0147 : Tree := (.leaf [o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0148 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0149 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0150 : Tree := (.split
    [o17x1187,o17x1077,o17x1085,o17x848,o17x1089,o17x1171] q17x1f2_part_0146 q17x1f2_part_0147
    q17x1f2_part_0148 q17x1f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0151 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0152 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0153 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0154 : Tree := (.leaf [o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0155 : Tree := (.split [o17x777,o17x1187] q17x1f2_part_0151
    q17x1f2_part_0152 q17x1f2_part_0153 q17x1f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0156 : Tree := (.split [o17x815, o17x779, o17x1197, o17x1080,
    o17x842, o17x786, o17x742, o17x1251, o17x1240,
   o17x792, o17x1238, o17x882, o17x794, o17x1046, o17x955, o17x1015, o17x942, o17x1305, o17x929,
   o17x1365, o17x1100, o17x802, o17x1253, o17x938, o17x1323, o17x1249, o17x1346, o17x1324,
   o17x957, o17x908, o17x1366] q17x1f2_part_0140 q17x1f2_part_0145 q17x1f2_part_0150
    q17x1f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0157 : Tree := (.split [o17x898, o17x920, o17x954, o17x970,
    o17x1093, o17x745, o17x1333, o17x976, o17x930,
   o17x998, o17x946, o17x1334, o17x1335, o17x807, o17x1336, o17x1337, o17x849, o17x977, o17x1338,
   o17x1339, o17x1340, o17x1328, o17x871, o17x1341, o17x935, o17x1329, o17x1342, o17x1343,
   o17x1320] q17x1f2_part_0097 q17x1f2_part_0114 q17x1f2_part_0135 q17x1f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0158 : Tree := (.leaf [o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0159 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0160 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0161 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0162 : Tree := (.split [o17x898, o17x815] q17x1f2_part_0158
    q17x1f2_part_0159 q17x1f2_part_0160 q17x1f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0163 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0164 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0165 : Tree := (.leaf [o17x1169])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0166 : Tree := (.leaf [o17x1169,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0167 : Tree := (.split
    [o17x898,o17x782,o17x786,o17x1143,o17x882,o17x794] q17x1f2_part_0163 q17x1f2_part_0164
    q17x1f2_part_0165 q17x1f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0168 : Tree := (.leaf [o17x782,o17x786,o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0169 : Tree := (.leaf [o17x782,o17x1364])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0170 : Tree := (.leaf [o17x1108,o17x1229])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0171 : Tree := (.leaf [o17x1108,o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0172 : Tree := (.split
    [o17x898,o17x1169,o17x1143,o17x1087,o17x1241] q17x1f2_part_0168 q17x1f2_part_0169
    q17x1f2_part_0170 q17x1f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0173 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0174 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0175 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0176 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0177 : Tree := (.split
    [o17x1169,o17x782,o17x786,o17x1143,o17x1123,o17x1042,o17x1239,o17x1285] q17x1f2_part_0173
    q17x1f2_part_0174 q17x1f2_part_0175 q17x1f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0178 : Tree := (.split [o17x777, o17x910, o17x779, o17x1080,
    o17x1137, o17x1085, o17x742,
   o17x1240, o17x954, o17x1089, o17x1171, o17x1093, o17x1046, o17x975, o17x955, o17x1217,
   o17x1377, o17x1230, o17x1286, o17x1378, o17x1100, o17x802, o17x976, o17x1195, o17x1379,
   o17x965, o17x1380, o17x1328, o17x1226, o17x1343, o17x972] q17x1f2_part_0162 q17x1f2_part_0167
    q17x1f2_part_0172 q17x1f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0179 : Tree := (.leaf [o17x940, o17x794, o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0180 : Tree := (.leaf [o17x940,o17x1170,o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0181 : Tree := (.leaf [o17x1123,o17x1045,o17x1170])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0182 : Tree := (.leaf [o17x1137,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0183 : Tree := (.split [o17x777, o17x941, o17x779, o17x954,
    o17x970,
   o17x1046, o17x1286] q17x1f2_part_0179 q17x1f2_part_0180 q17x1f2_part_0181 q17x1f2_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0184 : Tree := (.leaf [o17x1089, o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0185 : Tree := (.leaf [o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0186 : Tree := (.leaf [o17x777,o17x1384])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0187 : Tree := (.leaf [o17x777,o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0188 : Tree := (.split [o17x940, o17x941, o17x779, o17x1082,
    o17x1045, o17x954, o17x1170, o17x970, o17x956,
   o17x942, o17x973, o17x1345, o17x1250, o17x1383] q17x1f2_part_0184 q17x1f2_part_0185
    q17x1f2_part_0186 q17x1f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0189 : Tree := (.leaf [o17x779, o17x954,
   o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0190 : Tree := (.leaf [o17x940,o17x1080,o17x1250])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0191 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0192 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0193 : Tree := (.split [o17x777, o17x1082, o17x1123,
    o17x1045, o17x1170, o17x1089, o17x970, o17x1046, o17x1053,
   o17x1100, o17x1383, o17x1056, o17x1385, o17x1163, o17x1223] q17x1f2_part_0189 q17x1f2_part_0190
    q17x1f2_part_0191 q17x1f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0194 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0195 : Tree := (.leaf [o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0196 : Tree := (.leaf [o17x1108,o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0197 : Tree := (.leaf [o17x1108,o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0198 : Tree := (.split
    [o17x777,o17x779,o17x1169,o17x1137,o17x954,o17x1046,o17x1286] q17x1f2_part_0194
    q17x1f2_part_0195 q17x1f2_part_0196 q17x1f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0199 : Tree := (.split [o17x898, o17x1228, o17x1229,
    o17x1143, o17x1240, o17x1171, o17x882, o17x971, o17x955,
   o17x1352, o17x1097, o17x1333, o17x1241, o17x1353, o17x1230, o17x801, o17x1364, o17x930,
   o17x807, o17x1337, o17x1355, o17x1338, o17x1356, o17x1381, o17x906, o17x1382, o17x1358,
   o17x1067, o17x1328, o17x1359, o17x1343] q17x1f2_part_0183 q17x1f2_part_0188 q17x1f2_part_0193
    q17x1f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0200 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0201 : Tree := (.leaf [o17x1082,o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0202 : Tree := (.leaf [o17x898,o17x1082,o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0203 : Tree := (.leaf [o17x1209,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0204 : Tree := (.split [o17x777, o17x910, o17x1137, o17x1240,
    o17x1389, o17x830, o17x1380, o17x890,
   o17x1226] q17x1f2_part_0200 q17x1f2_part_0201 q17x1f2_part_0202 q17x1f2_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0205 : Tree := (.leaf [o17x777,o17x898,o17x1082,o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0206 : Tree := (.leaf [o17x777, o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0207 : Tree := (.leaf [o17x777,o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0208 : Tree := (.leaf [o17x898,o17x1127])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0209 : Tree := (.leaf [o17x777,o17x1208,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0210 : Tree := (.split [o17x1082, o17x1137, o17x1240,
    o17x970, o17x1175, o17x1308, o17x1219, o17x1380] q17x1f2_part_0206 q17x1f2_part_0207
    q17x1f2_part_0208 q17x1f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0211 : Tree := (.leaf [o17x779,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0212 : Tree := (.leaf [o17x1082,o17x1380])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0213 : Tree := (.leaf [o17x1041,o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0214 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0215 : Tree := (.split
    [o17x777,o17x910,o17x1137,o17x1209,o17x1086,o17x1285,o17x1389] q17x1f2_part_0211
    q17x1f2_part_0212 q17x1f2_part_0213 q17x1f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0216 : Tree := (.split [o17x1108, o17x1133, o17x1228,
    o17x1229, o17x1143, o17x1123, o17x1045, o17x1089,
   o17x1171, o17x971, o17x1046, o17x955, o17x1141, o17x1217, o17x1212, o17x944, o17x1241,
   o17x1230, o17x1286, o17x1053, o17x1364, o17x1056, o17x930, o17x1154, o17x1115, o17x1233,
   o17x965, o17x1382, o17x1386, o17x1267, o17x1387, o17x1388, o17x1163, o17x1067, o17x1184,
   o17x1223] q17x1f2_part_0204 q17x1f2_part_0205 q17x1f2_part_0210 q17x1f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0217 : Tree := (.leaf [o17x815, o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0218 : Tree := (.leaf [o17x742])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0220 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0221 : Tree := (.split [o17x910, o17x781,
   o17x782, o17x786, o17x1087, o17x1378] q17x1f2_part_0217 q17x1f2_part_0218 q17x1f2_part_0219
    q17x1f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0222 : Tree := (.leaf [o17x782,
   o17x786, o17x1087, o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0223 : Tree := (.leaf
    [o17x1087,o17x1240,o17x1364,o17x1380,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0224 : Tree := (.leaf [o17x1364,o17x1218,o17x1380,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0225 : Tree := (.leaf [o17x782,o17x786,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0226 : Tree := (.split [o17x910, o17x1042, o17x955, o17x1378,
    o17x930, o17x1388, o17x1067] q17x1f2_part_0222 q17x1f2_part_0223 q17x1f2_part_0224
    q17x1f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0227 : Tree := (.leaf [o17x782, o17x1044])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0228 : Tree := (.leaf [o17x1209])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0229 : Tree := (.leaf [o17x1041,o17x1209])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0230 : Tree := (.leaf [o17x815,o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0231 : Tree := (.split [o17x910, o17x1229, o17x1042,
    o17x1045, o17x955, o17x1212, o17x1218, o17x1067] q17x1f2_part_0227 q17x1f2_part_0228
    q17x1f2_part_0229 q17x1f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0232 : Tree := (.leaf [o17x815,o17x1041,o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0233 : Tree := (.split [o17x777, o17x1108, o17x779, o17x1137,
    o17x1085, o17x1143, o17x1123, o17x1086, o17x1089,
   o17x1046, o17x1239, o17x1217, o17x1285, o17x1230, o17x1286, o17x976, o17x1056, o17x1195,
   o17x1115, o17x1219, o17x1272, o17x1163, o17x1390, o17x1226] q17x1f2_part_0221 q17x1f2_part_0226
    q17x1f2_part_0231 q17x1f2_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0234 : Tree := (.split [o17x1187, o17x1043, o17x895, o17x792,
    o17x1238, o17x1210, o17x1354, o17x1253, o17x945,
   o17x1367, o17x1368, o17x1323, o17x1369, o17x1370, o17x1371, o17x1160, o17x1324, o17x1372,
   o17x1222, o17x1357, o17x1373, o17x1106, o17x1374, o17x1375, o17x1376, o17x1236, o17x1274,
   o17x1361, o17x1224] q17x1f2_part_0178 q17x1f2_part_0199 q17x1f2_part_0216 q17x1f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0238 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0239 : Tree := (.split [o17x787] q17x1f2_part_0235
    q17x1f2_part_0236 q17x1f2_part_0237 q17x1f2_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0244 : Tree := (.split [o17x1035] q17x1f2_part_0240
    q17x1f2_part_0241 q17x1f2_part_0242 q17x1f2_part_0243)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0249 : Tree := (.split [o17x787] q17x1f2_part_0245
    q17x1f2_part_0246 q17x1f2_part_0247 q17x1f2_part_0248)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0254 : Tree := (.split [o17x787] q17x1f2_part_0250
    q17x1f2_part_0251 q17x1f2_part_0252 q17x1f2_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0255 : Tree := (.split [o17x778, o17x810, o17x815, o17x1080,
    o17x785, o17x1298, o17x796, o17x1313] q17x1f2_part_0239 q17x1f2_part_0244 q17x1f2_part_0249
    q17x1f2_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0256 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0257 : Tree := (.leaf [o17x780,o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0258 : Tree := (.leaf [o17x1240,o17x1049])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0259 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0260 : Tree := (.split [o17x815, o17x1079, o17x847, o17x1042,
    o17x1086, o17x1017, o17x795, o17x796, o17x959,
   o17x1326, o17x1317, o17x1313, o17x1311, o17x908, o17x1332, o17x1227] q17x1f2_part_0256
    q17x1f2_part_0257 q17x1f2_part_0258 q17x1f2_part_0259)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0261 : Tree := (.leaf [o17x794, o17x930, o17x1317, o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0262 : Tree := (.leaf [o17x1187,o17x898,o17x930])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0263 : Tree := (.leaf [o17x1187,o17x1261,o17x1299])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0264 : Tree := (.leaf [o17x781,o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0265 : Tree := (.split [o17x815, o17x847, o17x1042, o17x1240,
    o17x791, o17x1017, o17x796, o17x955, o17x1049,
   o17x1326, o17x1325, o17x805, o17x1367, o17x1394, o17x1395, o17x1324, o17x1311, o17x908,
   o17x1396] q17x1f2_part_0261 q17x1f2_part_0262 q17x1f2_part_0263 q17x1f2_part_0264)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0266 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0267 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0268 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0269 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0270 : Tree := (.split [o17x815, o17x1079, o17x781, o17x1143,
    o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x955, o17x1049, o17x1261, o17x1299, o17x1369] q17x1f2_part_0266 q17x1f2_part_0267
    q17x1f2_part_0268 q17x1f2_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0271 : Tree := (.leaf [o17x787, o17x1298, o17x1369,
    o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0272 : Tree := (.leaf [o17x1043,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0273 : Tree := (.leaf [o17x1143,o17x1043,o17x1054,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0274 : Tree := (.leaf [o17x787,o17x1298,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0275 : Tree := (.split [o17x810, o17x815, o17x1042, o17x1086,
    o17x1017, o17x796, o17x1049, o17x1326, o17x1313,
   o17x1397, o17x1398] q17x1f2_part_0271 q17x1f2_part_0272 q17x1f2_part_0273 q17x1f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0276 : Tree := (.split [o17x1080, o17x785, o17x1085, o17x742,
    o17x1089, o17x1090, o17x792, o17x1100, o17x802,
   o17x1253, o17x945, o17x938, o17x1195, o17x1393, o17x1328, o17x1316, o17x1343] q17x1f2_part_0260
    q17x1f2_part_0265 q17x1f2_part_0270 q17x1f2_part_0275)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0278 : Tree := (.leaf [o17x1253])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0279 : Tree := (.leaf [o17x1142,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0280 : Tree := (.leaf [o17x1142])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0281 : Tree := (.split [o17x1080, o17x785, o17x787, o17x1143,
    o17x1298, o17x1101, o17x1399,
   o17x1397, o17x1398, o17x1107] q17x1f2_part_0277 q17x1f2_part_0278 q17x1f2_part_0279
    q17x1f2_part_0280)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0282 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0283 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0284 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0285 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0286 : Tree := (.split [o17x1187,o17x1108,o17x1253]
    q17x1f2_part_0282 q17x1f2_part_0283 q17x1f2_part_0284 q17x1f2_part_0285)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0287 : Tree := (.leaf [o17x1187,o17x810,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0288 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0289 : Tree := (.leaf [o17x1081,o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0290 : Tree := (.leaf [o17x1081,o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0291 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0292 : Tree := (.split
    [o17x810,o17x1108,o17x1080,o17x1045,o17x1142] q17x1f2_part_0288 q17x1f2_part_0289
    q17x1f2_part_0290 q17x1f2_part_0291)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0293 : Tree := (.split [o17x815, o17x1079, o17x781, o17x1085,
    o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x1047, o17x1210, o17x1049, o17x1054, o17x945, o17x1393, o17x1261, o17x1307, o17x1369,
   o17x1120] q17x1f2_part_0281 q17x1f2_part_0286 q17x1f2_part_0287 q17x1f2_part_0292)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0296 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0297 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0298 : Tree := (.split [o17x778, o17x1313] q17x1f2_part_0294
    q17x1f2_part_0295 q17x1f2_part_0296 q17x1f2_part_0297)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0299 : Tree := (.leaf [o17x778,o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0300 : Tree := (.leaf [o17x742,o17x1313,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0301 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0302 : Tree := (.leaf [o17x778,o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0303 : Tree := (.split [o17x802] q17x1f2_part_0299
    q17x1f2_part_0300 q17x1f2_part_0301 q17x1f2_part_0302)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0305 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0306 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0307 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0308 : Tree := (.split [o17x1078] q17x1f2_part_0304
    q17x1f2_part_0305 q17x1f2_part_0306 q17x1f2_part_0307)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0309 : Tree := (.leaf [o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0311 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0312 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0313 : Tree := (.split [o17x778] q17x1f2_part_0309
    q17x1f2_part_0310 q17x1f2_part_0311 q17x1f2_part_0312)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0314 : Tree := (.split [o17x810, o17x815, o17x1080, o17x785,
    o17x1084, o17x1085, o17x787, o17x1042, o17x1086,
   o17x1043, o17x1017, o17x1049, o17x1100, o17x1101, o17x1311, o17x1398, o17x1316] q17x1f2_part_0298
    q17x1f2_part_0303 q17x1f2_part_0308 q17x1f2_part_0313)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0315 : Tree := (.split [o17x777, o17x1110, o17x779, o17x782,
    o17x1083, o17x786, o17x789, o17x1087, o17x954,
   o17x1091, o17x1092, o17x1093, o17x1239, o17x1285, o17x1286, o17x1378, o17x803, o17x976,
   o17x1102, o17x1103, o17x1247, o17x1265, o17x849, o17x1314, o17x808, o17x1391, o17x1351,
   o17x824, o17x825, o17x1392, o17x1390, o17x1215, o17x1384, o17x1319, o17x1224] q17x1f2_part_0255
    q17x1f2_part_0276 q17x1f2_part_0293 q17x1f2_part_0314)
/-- Generated certificate helper. -/
noncomputable def q17x1f2_part_0316 : Tree := (.split [] q17x1f2_part_0080 q17x1f2_part_0157
    q17x1f2_part_0234 q17x1f2_part_0315)

/-- Generated certificate tree. -/
noncomputable def q17x1f2 : Tree := q17x1f2_part_0316
theorem okq17x1f2 : (covered 17 dirs17 (0, 4, 4) (0, 1, 0) (1, 0, 1) q17x1f2 |||
  (sunMask% [
      "44z24/4z91/1z340/az22/4z218/2z165/1z63/2z76/8z30/1002z39/446000000000118z10/8z",
      "158/408z17/1z134/1z20/1z17/10030000000006z16/8z49/4z25/400000803z15/18z12/1000",
      "00000210000002z67/6000cz16/600000000ez153/4z343/2z79/4z115/18z32/4444z11/111z1",
      "0/4z127/4z105/1z44/2z239/802001z225/44z18/4z88/1z106/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
