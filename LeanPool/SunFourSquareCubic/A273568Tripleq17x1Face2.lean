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
noncomputable def q17x1f2Part0000 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0001 : Tree := (.leaf [o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0003 : Tree := (.leaf [o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0004 : Tree := (.split [o17x810] q17x1f2Part0000
    q17x1f2Part0001 q17x1f2Part0002 q17x1f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0005 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0006 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0007 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0009 : Tree := (.split [o17x781] q17x1f2Part0005
    q17x1f2Part0006 q17x1f2Part0007 q17x1f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0010 : Tree := (.leaf [o17x810,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0011 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0012 : Tree := (.leaf [o17x1046,o17x1317,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0013 : Tree := (.leaf [o17x810,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0014 : Tree := (.split [o17x1100] q17x1f2Part0010
    q17x1f2Part0011 q17x1f2Part0012 q17x1f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0019 : Tree := (.split [o17x810,o17x1316] q17x1f2Part0015
    q17x1f2Part0016 q17x1f2Part0017 q17x1f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0020 : Tree := (.split [o17x777, o17x778, o17x779, o17x1083,
    o17x1084, o17x786, o17x787, o17x1288, o17x745,
    o17x797, o17x746, o17x751, o17x802, o17x803, o17x806, o17x1313, o17x1314, o17x1315]
    q17x1f2Part0004 q17x1f2Part0009 q17x1f2Part0014 q17x1f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0021 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0022 : Tree := (.leaf [o17x784,o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0023 : Tree := (.leaf [o17x784,o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0025 : Tree := (.split [o17x778, o17x812, o17x779, o17x743,
    o17x846] q17x1f2Part0021 q17x1f2Part0022 q17x1f2Part0023 q17x1f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0026 : Tree := (.leaf [o17x778,o17x898,o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0027 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0028 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0029 : Tree := (.leaf [o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0030 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0031 : Tree := (.split [o17x898,o17x812,o17x976]
    q17x1f2Part0027 q17x1f2Part0028 q17x1f2Part0029 q17x1f2Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0032 : Tree := (.leaf [o17x846])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0033 : Tree := (.leaf [o17x846,o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0034 : Tree := (.leaf [o17x976])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0036 : Tree := (.split [o17x779, o17x1083, o17x1084, o17x848,
    o17x1035, o17x803, o17x806, o17x1321, o17x1315,
   o17x1322] q17x1f2Part0032 q17x1f2Part0033 q17x1f2Part0034 q17x1f2Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0037 : Tree := (.split [o17x777, o17x1078, o17x780, o17x786,
    o17x741, o17x920, o17x1288, o17x829, o17x745,
   o17x797, o17x746, o17x751, o17x754, o17x930, o17x822, o17x989, o17x1318, o17x1319, o17x1320]
    q17x1f2Part0025 q17x1f2Part0026 q17x1f2Part0031 q17x1f2Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0038 : Tree := (.leaf [o17x1084, o17x1035, o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0039 : Tree := (.leaf [o17x848,o17x745,o17x754,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0040 : Tree := (.leaf [o17x745,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0041 : Tree := (.leaf [o17x1084,o17x1035,o17x1317,o17x1320])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0042 : Tree := (.split [o17x777,
   o17x778, o17x1087, o17x1288, o17x797, o17x1325, o17x751, o17x1321, o17x1315, o17x1316]
    q17x1f2Part0038 q17x1f2Part0039 q17x1f2Part0040 q17x1f2Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0043 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0044 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0045 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0046 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0047 : Tree := (.split [o17x777, o17x1078, o17x780, o17x848,
    o17x1240, o17x1288, o17x829, o17x745, o17x797,
   o17x746, o17x751, o17x989, o17x1033, o17x1320] q17x1f2Part0043 q17x1f2Part0044
    q17x1f2Part0045 q17x1f2Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0048 : Tree := (.leaf [o17x1078, o17x745])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0049 : Tree := (.leaf [o17x898,o17x1249,o17x989])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0050 : Tree := (.leaf [o17x1187,o17x898,o17x945])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0051 : Tree := (.leaf [o17x1089,o17x945,o17x937,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0052 : Tree := (.split [o17x777, o17x1110, o17x1087,
    o17x1240, o17x1288, o17x1092, o17x955, o17x1326, o17x1325,
   o17x751, o17x1103, o17x1195, o17x1327, o17x1314, o17x1328, o17x1329, o17x1330, o17x1331]
    q17x1f2Part0048 q17x1f2Part0049 q17x1f2Part0050 q17x1f2Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0053 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0054 : Tree := (.leaf [o17x955,o17x751])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0055 : Tree := (.leaf [o17x1079,o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0056 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0057 : Tree := (.split [o17x777, o17x1110, o17x780, o17x1087,
    o17x1288, o17x1090, o17x797, o17x1239, o17x1325,
   o17x937, o17x1195, o17x1317, o17x1314, o17x1332, o17x1316] q17x1f2Part0053 q17x1f2Part0054
    q17x1f2Part0055 q17x1f2Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0058 : Tree := (.split [o17x779, o17x1083, o17x786, o17x794,
    o17x795, o17x1093, o17x1046, o17x1100, o17x802,
   o17x976, o17x930, o17x1313, o17x1323, o17x1324, o17x908, o17x1318, o17x1226] q17x1f2Part0042
    q17x1f2Part0047 q17x1f2Part0052 q17x1f2Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0063 : Tree := (.split [o17x1084] q17x1f2Part0059
    q17x1f2Part0060 q17x1f2Part0061 q17x1f2Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0068 : Tree := (.split [o17x1084] q17x1f2Part0064
    q17x1f2Part0065 q17x1f2Part0066 q17x1f2Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0073 : Tree := (.split [o17x1298] q17x1f2Part0069
    q17x1f2Part0070 q17x1f2Part0071 q17x1f2Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0078 : Tree := (.split [o17x1084] q17x1f2Part0074
    q17x1f2Part0075 q17x1f2Part0076 q17x1f2Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0079 : Tree := (.split [o17x777, o17x778, o17x810, o17x779,
    o17x1083, o17x1087, o17x1035, o17x1316] q17x1f2Part0063 q17x1f2Part0068 q17x1f2Part0073
    q17x1f2Part0078)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0080 : Tree := (.split [o17x815, o17x1077, o17x847, o17x1080,
    o17x785, o17x1085, o17x790, o17x791,
    o17x792, o17x1238, o17x796, o17x1094, o17x1014, o17x1015, o17x1305, o17x959, o17x1101,
    o17x1253, o17x804, o17x805, o17x926, o17x1306, o17x1307, o17x849, o17x1117, o17x1118,
    o17x1308, o17x1309, o17x1310, o17x1105, o17x1311, o17x1312, o17x968, o17x997, o17x1224]
    q17x1f2Part0020 q17x1f2Part0037 q17x1f2Part0058 q17x1f2Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0081 : Tree := (.leaf [o17x777, o17x1078, o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0082 : Tree := (.leaf [o17x777, o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0083 : Tree := (.leaf [o17x739,o17x922])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0084 : Tree := (.leaf [o17x922])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0085 : Tree := (.leaf [o17x1077,o17x744])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0086 : Tree := (.split [o17x941, o17x1197, o17x1240, o17x743,
    o17x746, o17x924, o17x764, o17x936] q17x1f2Part0082 q17x1f2Part0083 q17x1f2Part0084
    q17x1f2Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0087 : Tree := (.leaf [o17x1077,
   o17x1085, o17x791])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0088 : Tree := (.leaf [o17x1345,o17x1177,o17x1346,o17x936])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0089 : Tree := (.leaf
    [o17x796,o17x955,o17x1345,o17x1177,o17x1346])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0090 : Tree := (.leaf [o17x1077,o17x1085,o17x791,o17x955])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0091 : Tree := (.split [o17x1197, o17x1240, o17x746,
    o17x1305, o17x945, o17x764, o17x1344] q17x1f2Part0087 q17x1f2Part0088 q17x1f2Part0089
    q17x1f2Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0092 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0094 : Tree := (.leaf [o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0095 : Tree := (.leaf [o17x777,o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0096 : Tree := (.split
    [o17x1077,o17x1078,o17x1197,o17x1085,o17x791,o17x1305] q17x1f2Part0092 q17x1f2Part0093
    q17x1f2Part0094 q17x1f2Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0097 : Tree := (.split [o17x815, o17x812, o17x1080, o17x842,
    o17x786, o17x848, o17x742, o17x794,
   o17x829, o17x797, o17x1014, o17x1015, o17x942, o17x929, o17x959, o17x1253, o17x756, o17x938,
   o17x865, o17x1000, o17x1310, o17x934, o17x908, o17x827] q17x1f2Part0081 q17x1f2Part0086
    q17x1f2Part0091 q17x1f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0098 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0099 : Tree := (.leaf [o17x739,o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0100 : Tree := (.leaf [o17x783,o17x1346])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0101 : Tree := (.leaf [o17x1080,o17x1177])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0102 : Tree := (.split [o17x815, o17x1197,
   o17x842, o17x922, o17x797, o17x1014, o17x1350] q17x1f2Part0098 q17x1f2Part0099
    q17x1f2Part0100 q17x1f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0103 : Tree := (.leaf [o17x815, o17x923, o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0104 : Tree := (.leaf [o17x1187,o17x861])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0105 : Tree := (.leaf [o17x1187,o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0106 : Tree := (.leaf [o17x1187,o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0107 : Tree := (.split [o17x783, o17x842, o17x895, o17x955,
    o17x885, o17x1346, o17x1351, o17x934] q17x1f2Part0103 q17x1f2Part0104 q17x1f2Part0105
    q17x1f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0108 : Tree := (.leaf [o17x1187,o17x815,o17x783,o17x895])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0109 : Tree := (.leaf [o17x922, o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0110 : Tree := (.leaf [o17x1187,o17x783,o17x895])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0111 : Tree := (.leaf [o17x783,o17x1097])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0112 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0113 : Tree := (.split [o17x815, o17x1197, o17x842, o17x955,
    o17x1350, o17x1177, o17x938, o17x1346, o17x1126] q17x1f2Part0109 q17x1f2Part0110
    q17x1f2Part0111 q17x1f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0114 : Tree := (.split [o17x812, o17x940, o17x941, o17x839,
    o17x848, o17x742, o17x1240, o17x963, o17x882,
   o17x794, o17x829, o17x743, o17x956, o17x1015, o17x942, o17x1345, o17x748, o17x929, o17x943,
   o17x924, o17x845, o17x945, o17x756, o17x865, o17x764, o17x993, o17x1347, o17x1344, o17x1348,
   o17x1349, o17x931, o17x894, o17x957, o17x950, o17x827, o17x874] q17x1f2Part0102
    q17x1f2Part0107 q17x1f2Part0108 q17x1f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0115 : Tree := (.leaf [o17x812, o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0116 : Tree := (.leaf [o17x812,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0117 : Tree := (.leaf [o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0118 : Tree := (.leaf [o17x779])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0119 : Tree := (.split [o17x815, o17x878, o17x1080, o17x842,
    o17x742,
   o17x1238, o17x1015] q17x1f2Part0115 q17x1f2Part0116 q17x1f2Part0117 q17x1f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0120 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0121 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0122 : Tree := (.leaf [o17x779,o17x1228,o17x973])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0123 : Tree := (.leaf [o17x779,o17x1238,o17x1015])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0124 : Tree := (.split [o17x815, o17x783, o17x742, o17x895,
    o17x1170, o17x794, o17x883, o17x829, o17x748,
   o17x802, o17x1362, o17x756, o17x865, o17x931, o17x1363] q17x1f2Part0120 q17x1f2Part0121
    q17x1f2Part0122 q17x1f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0125 : Tree := (.leaf [o17x815, o17x742])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0126 : Tree := (.leaf [o17x815,o17x1306])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0127 : Tree := (.leaf [o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0128 : Tree := (.leaf [o17x742,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0129 : Tree := (.split [o17x779, o17x1080, o17x1228, o17x783,
    o17x895, o17x1170, o17x1238, o17x883, o17x973,
   o17x1241, o17x1250, o17x1230, o17x1364, o17x1362] q17x1f2Part0125 q17x1f2Part0126
    q17x1f2Part0127 q17x1f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0130 : Tree := (.leaf [o17x842,o17x1089])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0131 : Tree := (.leaf [o17x1170,o17x883,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0132 : Tree := (.leaf [o17x1228,o17x1089,o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0133 : Tree := (.leaf [o17x1228,o17x1089,o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0134 : Tree := (.split
    [o17x815,o17x779,o17x1080,o17x742,o17x895,o17x1238,o17x1015] q17x1f2Part0130 q17x1f2Part0131
    q17x1f2Part0132 q17x1f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0135 : Tree := (.split [o17x1187, o17x940, o17x941, o17x848,
    o17x1240, o17x963, o17x1171, o17x882, o17x955,
   o17x1352, o17x956, o17x942, o17x1345, o17x1097, o17x1353, o17x1354, o17x801, o17x945,
   o17x1323, o17x1355, o17x764, o17x1348, o17x1324, o17x1356, o17x1357, o17x1358, o17x1359,
   o17x1360, o17x1193, o17x1106, o17x1361] q17x1f2Part0119 q17x1f2Part0124 q17x1f2Part0129
    q17x1f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0136 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0137 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0138 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0139 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0140 : Tree := (.split [o17x1077, o17x878, o17x1085, o17x848,
    o17x829, o17x746,
   o17x1014, o17x959] q17x1f2Part0136 q17x1f2Part0137 q17x1f2Part0138 q17x1f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0141 : Tree := (.leaf [o17x812,o17x1077])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0142 : Tree := (.leaf [o17x812,o17x941])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0143 : Tree := (.leaf [o17x1077,o17x1345])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0144 : Tree := (.leaf [o17x1077,o17x1085,o17x829])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0145 : Tree := (.split
    [o17x1187,o17x878,o17x848,o17x796,o17x956] q17x1f2Part0141 q17x1f2Part0142 q17x1f2Part0143
    q17x1f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0146 : Tree := (.leaf [o17x878,o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0147 : Tree := (.leaf [o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0148 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0149 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0150 : Tree := (.split
    [o17x1187,o17x1077,o17x1085,o17x848,o17x1089,o17x1171] q17x1f2Part0146 q17x1f2Part0147
    q17x1f2Part0148 q17x1f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0151 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0152 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0153 : Tree := (.leaf [o17x848])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0154 : Tree := (.leaf [o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0155 : Tree := (.split [o17x777,o17x1187] q17x1f2Part0151
    q17x1f2Part0152 q17x1f2Part0153 q17x1f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0156 : Tree := (.split [o17x815, o17x779, o17x1197, o17x1080,
    o17x842, o17x786, o17x742, o17x1251, o17x1240,
   o17x792, o17x1238, o17x882, o17x794, o17x1046, o17x955, o17x1015, o17x942, o17x1305, o17x929,
   o17x1365, o17x1100, o17x802, o17x1253, o17x938, o17x1323, o17x1249, o17x1346, o17x1324,
   o17x957, o17x908, o17x1366] q17x1f2Part0140 q17x1f2Part0145 q17x1f2Part0150
    q17x1f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0157 : Tree := (.split [o17x898, o17x920, o17x954, o17x970,
    o17x1093, o17x745, o17x1333, o17x976, o17x930,
   o17x998, o17x946, o17x1334, o17x1335, o17x807, o17x1336, o17x1337, o17x849, o17x977, o17x1338,
   o17x1339, o17x1340, o17x1328, o17x871, o17x1341, o17x935, o17x1329, o17x1342, o17x1343,
   o17x1320] q17x1f2Part0097 q17x1f2Part0114 q17x1f2Part0135 q17x1f2Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0158 : Tree := (.leaf [o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0159 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0160 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0161 : Tree := (.leaf [o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0162 : Tree := (.split [o17x898, o17x815] q17x1f2Part0158
    q17x1f2Part0159 q17x1f2Part0160 q17x1f2Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0163 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0164 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0165 : Tree := (.leaf [o17x1169])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0166 : Tree := (.leaf [o17x1169,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0167 : Tree := (.split
    [o17x898,o17x782,o17x786,o17x1143,o17x882,o17x794] q17x1f2Part0163 q17x1f2Part0164
    q17x1f2Part0165 q17x1f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0168 : Tree := (.leaf [o17x782,o17x786,o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0169 : Tree := (.leaf [o17x782,o17x1364])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0170 : Tree := (.leaf [o17x1108,o17x1229])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0171 : Tree := (.leaf [o17x1108,o17x782])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0172 : Tree := (.split
    [o17x898,o17x1169,o17x1143,o17x1087,o17x1241] q17x1f2Part0168 q17x1f2Part0169
    q17x1f2Part0170 q17x1f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0173 : Tree := (.leaf [o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0174 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0175 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0176 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0177 : Tree := (.split
    [o17x1169,o17x782,o17x786,o17x1143,o17x1123,o17x1042,o17x1239,o17x1285] q17x1f2Part0173
    q17x1f2Part0174 q17x1f2Part0175 q17x1f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0178 : Tree := (.split [o17x777, o17x910, o17x779, o17x1080,
    o17x1137, o17x1085, o17x742,
   o17x1240, o17x954, o17x1089, o17x1171, o17x1093, o17x1046, o17x975, o17x955, o17x1217,
   o17x1377, o17x1230, o17x1286, o17x1378, o17x1100, o17x802, o17x976, o17x1195, o17x1379,
   o17x965, o17x1380, o17x1328, o17x1226, o17x1343, o17x972] q17x1f2Part0162 q17x1f2Part0167
    q17x1f2Part0172 q17x1f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0179 : Tree := (.leaf [o17x940, o17x794, o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0180 : Tree := (.leaf [o17x940,o17x1170,o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0181 : Tree := (.leaf [o17x1123,o17x1045,o17x1170])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0182 : Tree := (.leaf [o17x1137,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0183 : Tree := (.split [o17x777, o17x941, o17x779, o17x954,
    o17x970,
   o17x1046, o17x1286] q17x1f2Part0179 q17x1f2Part0180 q17x1f2Part0181 q17x1f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0184 : Tree := (.leaf [o17x1089, o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0185 : Tree := (.leaf [o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0186 : Tree := (.leaf [o17x777,o17x1384])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0187 : Tree := (.leaf [o17x777,o17x1046])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0188 : Tree := (.split [o17x940, o17x941, o17x779, o17x1082,
    o17x1045, o17x954, o17x1170, o17x970, o17x956,
   o17x942, o17x973, o17x1345, o17x1250, o17x1383] q17x1f2Part0184 q17x1f2Part0185
    q17x1f2Part0186 q17x1f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0189 : Tree := (.leaf [o17x779, o17x954,
   o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0190 : Tree := (.leaf [o17x940,o17x1080,o17x1250])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0191 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0192 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0193 : Tree := (.split [o17x777, o17x1082, o17x1123,
    o17x1045, o17x1170, o17x1089, o17x970, o17x1046, o17x1053,
   o17x1100, o17x1383, o17x1056, o17x1385, o17x1163, o17x1223] q17x1f2Part0189 q17x1f2Part0190
    q17x1f2Part0191 q17x1f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0194 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0195 : Tree := (.leaf [o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0196 : Tree := (.leaf [o17x1108,o17x1123])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0197 : Tree := (.leaf [o17x1108,o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0198 : Tree := (.split
    [o17x777,o17x779,o17x1169,o17x1137,o17x954,o17x1046,o17x1286] q17x1f2Part0194
    q17x1f2Part0195 q17x1f2Part0196 q17x1f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0199 : Tree := (.split [o17x898, o17x1228, o17x1229,
    o17x1143, o17x1240, o17x1171, o17x882, o17x971, o17x955,
   o17x1352, o17x1097, o17x1333, o17x1241, o17x1353, o17x1230, o17x801, o17x1364, o17x930,
   o17x807, o17x1337, o17x1355, o17x1338, o17x1356, o17x1381, o17x906, o17x1382, o17x1358,
   o17x1067, o17x1328, o17x1359, o17x1343] q17x1f2Part0183 q17x1f2Part0188 q17x1f2Part0193
    q17x1f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0200 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0201 : Tree := (.leaf [o17x1082,o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0202 : Tree := (.leaf [o17x898,o17x1082,o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0203 : Tree := (.leaf [o17x1209,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0204 : Tree := (.split [o17x777, o17x910, o17x1137, o17x1240,
    o17x1389, o17x830, o17x1380, o17x890,
   o17x1226] q17x1f2Part0200 q17x1f2Part0201 q17x1f2Part0202 q17x1f2Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0205 : Tree := (.leaf [o17x777,o17x898,o17x1082,o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0206 : Tree := (.leaf [o17x777, o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0207 : Tree := (.leaf [o17x777,o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0208 : Tree := (.leaf [o17x898,o17x1127])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0209 : Tree := (.leaf [o17x777,o17x1208,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0210 : Tree := (.split [o17x1082, o17x1137, o17x1240,
    o17x970, o17x1175, o17x1308, o17x1219, o17x1380] q17x1f2Part0206 q17x1f2Part0207
    q17x1f2Part0208 q17x1f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0211 : Tree := (.leaf [o17x779,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0212 : Tree := (.leaf [o17x1082,o17x1380])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0213 : Tree := (.leaf [o17x1041,o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0214 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0215 : Tree := (.split
    [o17x777,o17x910,o17x1137,o17x1209,o17x1086,o17x1285,o17x1389] q17x1f2Part0211
    q17x1f2Part0212 q17x1f2Part0213 q17x1f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0216 : Tree := (.split [o17x1108, o17x1133, o17x1228,
    o17x1229, o17x1143, o17x1123, o17x1045, o17x1089,
   o17x1171, o17x971, o17x1046, o17x955, o17x1141, o17x1217, o17x1212, o17x944, o17x1241,
   o17x1230, o17x1286, o17x1053, o17x1364, o17x1056, o17x930, o17x1154, o17x1115, o17x1233,
   o17x965, o17x1382, o17x1386, o17x1267, o17x1387, o17x1388, o17x1163, o17x1067, o17x1184,
   o17x1223] q17x1f2Part0204 q17x1f2Part0205 q17x1f2Part0210 q17x1f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0217 : Tree := (.leaf [o17x815, o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0218 : Tree := (.leaf [o17x742])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0220 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0221 : Tree := (.split [o17x910, o17x781,
   o17x782, o17x786, o17x1087, o17x1378] q17x1f2Part0217 q17x1f2Part0218 q17x1f2Part0219
    q17x1f2Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0222 : Tree := (.leaf [o17x782,
   o17x786, o17x1087, o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0223 : Tree := (.leaf
    [o17x1087,o17x1240,o17x1364,o17x1380,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0224 : Tree := (.leaf [o17x1364,o17x1218,o17x1380,o17x890])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0225 : Tree := (.leaf [o17x782,o17x786,o17x1087])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0226 : Tree := (.split [o17x910, o17x1042, o17x955, o17x1378,
    o17x930, o17x1388, o17x1067] q17x1f2Part0222 q17x1f2Part0223 q17x1f2Part0224
    q17x1f2Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0227 : Tree := (.leaf [o17x782, o17x1044])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0228 : Tree := (.leaf [o17x1209])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0229 : Tree := (.leaf [o17x1041,o17x1209])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0230 : Tree := (.leaf [o17x815,o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0231 : Tree := (.split [o17x910, o17x1229, o17x1042,
    o17x1045, o17x955, o17x1212, o17x1218, o17x1067] q17x1f2Part0227 q17x1f2Part0228
    q17x1f2Part0229 q17x1f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0232 : Tree := (.leaf [o17x815,o17x1041,o17x781])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0233 : Tree := (.split [o17x777, o17x1108, o17x779, o17x1137,
    o17x1085, o17x1143, o17x1123, o17x1086, o17x1089,
   o17x1046, o17x1239, o17x1217, o17x1285, o17x1230, o17x1286, o17x976, o17x1056, o17x1195,
   o17x1115, o17x1219, o17x1272, o17x1163, o17x1390, o17x1226] q17x1f2Part0221 q17x1f2Part0226
    q17x1f2Part0231 q17x1f2Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0234 : Tree := (.split [o17x1187, o17x1043, o17x895, o17x792,
    o17x1238, o17x1210, o17x1354, o17x1253, o17x945,
   o17x1367, o17x1368, o17x1323, o17x1369, o17x1370, o17x1371, o17x1160, o17x1324, o17x1372,
   o17x1222, o17x1357, o17x1373, o17x1106, o17x1374, o17x1375, o17x1376, o17x1236, o17x1274,
   o17x1361, o17x1224] q17x1f2Part0178 q17x1f2Part0199 q17x1f2Part0216 q17x1f2Part0233)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0238 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0239 : Tree := (.split [o17x787] q17x1f2Part0235
    q17x1f2Part0236 q17x1f2Part0237 q17x1f2Part0238)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0244 : Tree := (.split [o17x1035] q17x1f2Part0240
    q17x1f2Part0241 q17x1f2Part0242 q17x1f2Part0243)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0249 : Tree := (.split [o17x787] q17x1f2Part0245
    q17x1f2Part0246 q17x1f2Part0247 q17x1f2Part0248)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0254 : Tree := (.split [o17x787] q17x1f2Part0250
    q17x1f2Part0251 q17x1f2Part0252 q17x1f2Part0253)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0255 : Tree := (.split [o17x778, o17x810, o17x815, o17x1080,
    o17x785, o17x1298, o17x796, o17x1313] q17x1f2Part0239 q17x1f2Part0244 q17x1f2Part0249
    q17x1f2Part0254)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0256 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0257 : Tree := (.leaf [o17x780,o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0258 : Tree := (.leaf [o17x1240,o17x1049])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0259 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0260 : Tree := (.split [o17x815, o17x1079, o17x847, o17x1042,
    o17x1086, o17x1017, o17x795, o17x796, o17x959,
   o17x1326, o17x1317, o17x1313, o17x1311, o17x908, o17x1332, o17x1227] q17x1f2Part0256
    q17x1f2Part0257 q17x1f2Part0258 q17x1f2Part0259)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0261 : Tree := (.leaf [o17x794, o17x930, o17x1317, o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0262 : Tree := (.leaf [o17x1187,o17x898,o17x930])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0263 : Tree := (.leaf [o17x1187,o17x1261,o17x1299])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0264 : Tree := (.leaf [o17x781,o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0265 : Tree := (.split [o17x815, o17x847, o17x1042, o17x1240,
    o17x791, o17x1017, o17x796, o17x955, o17x1049,
   o17x1326, o17x1325, o17x805, o17x1367, o17x1394, o17x1395, o17x1324, o17x1311, o17x908,
   o17x1396] q17x1f2Part0261 q17x1f2Part0262 q17x1f2Part0263 q17x1f2Part0264)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0266 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0267 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0268 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0269 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0270 : Tree := (.split [o17x815, o17x1079, o17x781, o17x1143,
    o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x955, o17x1049, o17x1261, o17x1299, o17x1369] q17x1f2Part0266 q17x1f2Part0267
    q17x1f2Part0268 q17x1f2Part0269)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0271 : Tree := (.leaf [o17x787, o17x1298, o17x1369,
    o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0272 : Tree := (.leaf [o17x1043,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0273 : Tree := (.leaf [o17x1143,o17x1043,o17x1054,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0274 : Tree := (.leaf [o17x787,o17x1298,o17x1369])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0275 : Tree := (.split [o17x810, o17x815, o17x1042, o17x1086,
    o17x1017, o17x796, o17x1049, o17x1326, o17x1313,
   o17x1397, o17x1398] q17x1f2Part0271 q17x1f2Part0272 q17x1f2Part0273 q17x1f2Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0276 : Tree := (.split [o17x1080, o17x785, o17x1085, o17x742,
    o17x1089, o17x1090, o17x792, o17x1100, o17x802,
   o17x1253, o17x945, o17x938, o17x1195, o17x1393, o17x1328, o17x1316, o17x1343] q17x1f2Part0260
    q17x1f2Part0265 q17x1f2Part0270 q17x1f2Part0275)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0278 : Tree := (.leaf [o17x1253])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0279 : Tree := (.leaf [o17x1142,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0280 : Tree := (.leaf [o17x1142])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0281 : Tree := (.split [o17x1080, o17x785, o17x787, o17x1143,
    o17x1298, o17x1101, o17x1399,
   o17x1397, o17x1398, o17x1107] q17x1f2Part0277 q17x1f2Part0278 q17x1f2Part0279
    q17x1f2Part0280)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0282 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0283 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0284 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0285 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0286 : Tree := (.split [o17x1187,o17x1108,o17x1253]
    q17x1f2Part0282 q17x1f2Part0283 q17x1f2Part0284 q17x1f2Part0285)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0287 : Tree := (.leaf [o17x1187,o17x810,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0288 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0289 : Tree := (.leaf [o17x1081,o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0290 : Tree := (.leaf [o17x1081,o17x1143])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0291 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0292 : Tree := (.split
    [o17x810,o17x1108,o17x1080,o17x1045,o17x1142] q17x1f2Part0288 q17x1f2Part0289
    q17x1f2Part0290 q17x1f2Part0291)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0293 : Tree := (.split [o17x815, o17x1079, o17x781, o17x1085,
    o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x1047, o17x1210, o17x1049, o17x1054, o17x945, o17x1393, o17x1261, o17x1307, o17x1369,
   o17x1120] q17x1f2Part0281 q17x1f2Part0286 q17x1f2Part0287 q17x1f2Part0292)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0296 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0297 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0298 : Tree := (.split [o17x778, o17x1313] q17x1f2Part0294
    q17x1f2Part0295 q17x1f2Part0296 q17x1f2Part0297)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0299 : Tree := (.leaf [o17x778,o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0300 : Tree := (.leaf [o17x742,o17x1313,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0301 : Tree := (.leaf [o17x1078])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0302 : Tree := (.leaf [o17x778,o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0303 : Tree := (.split [o17x802] q17x1f2Part0299
    q17x1f2Part0300 q17x1f2Part0301 q17x1f2Part0302)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0305 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0306 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0307 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0308 : Tree := (.split [o17x1078] q17x1f2Part0304
    q17x1f2Part0305 q17x1f2Part0306 q17x1f2Part0307)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0309 : Tree := (.leaf [o17x1313])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0311 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0312 : Tree := (.leaf [o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0313 : Tree := (.split [o17x778] q17x1f2Part0309
    q17x1f2Part0310 q17x1f2Part0311 q17x1f2Part0312)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0314 : Tree := (.split [o17x810, o17x815, o17x1080, o17x785,
    o17x1084, o17x1085, o17x787, o17x1042, o17x1086,
   o17x1043, o17x1017, o17x1049, o17x1100, o17x1101, o17x1311, o17x1398, o17x1316] q17x1f2Part0298
    q17x1f2Part0303 q17x1f2Part0308 q17x1f2Part0313)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0315 : Tree := (.split [o17x777, o17x1110, o17x779, o17x782,
    o17x1083, o17x786, o17x789, o17x1087, o17x954,
   o17x1091, o17x1092, o17x1093, o17x1239, o17x1285, o17x1286, o17x1378, o17x803, o17x976,
   o17x1102, o17x1103, o17x1247, o17x1265, o17x849, o17x1314, o17x808, o17x1391, o17x1351,
   o17x824, o17x825, o17x1392, o17x1390, o17x1215, o17x1384, o17x1319, o17x1224] q17x1f2Part0255
    q17x1f2Part0276 q17x1f2Part0293 q17x1f2Part0314)
/-- Generated certificate helper. -/
noncomputable def q17x1f2Part0316 : Tree := (.split [] q17x1f2Part0080 q17x1f2Part0157
    q17x1f2Part0234 q17x1f2Part0315)

/-- Generated certificate tree. -/
noncomputable def q17x1f2 : Tree := q17x1f2Part0316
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
