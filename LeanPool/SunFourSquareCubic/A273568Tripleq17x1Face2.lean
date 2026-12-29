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
noncomputable def q17x1f2 : Tree :=
  (.split [] (.split [o17x815, o17x1077, o17x847, o17x1080, o17x785, o17x1085, o17x790, o17x791,
    o17x792, o17x1238, o17x796, o17x1094, o17x1014, o17x1015, o17x1305, o17x959, o17x1101,
    o17x1253, o17x804, o17x805, o17x926, o17x1306, o17x1307, o17x849, o17x1117, o17x1118,
    o17x1308, o17x1309, o17x1310, o17x1105, o17x1311, o17x1312, o17x968, o17x997, o17x1224]
    (.split [o17x777, o17x778, o17x779, o17x1083, o17x1084, o17x786, o17x787, o17x1288, o17x745,
    o17x797, o17x746, o17x751, o17x802, o17x803, o17x806, o17x1313, o17x1314, o17x1315] (.split
    [o17x810] (.leaf [o17x784])
 (.leaf [o17x784])
 (.leaf [])
 (.leaf [o17x1316]))
 (.split [o17x781] (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf []))
 (.split [o17x1100] (.leaf [o17x810,o17x1316])
 (.leaf [o17x781])
 (.leaf [o17x1046,o17x1317,o17x1316])
 (.leaf [o17x810,o17x1316]))
 (.split [o17x810,o17x1316] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x777, o17x1078, o17x780, o17x786, o17x741, o17x920, o17x1288, o17x829, o17x745,
   o17x797, o17x746, o17x751, o17x754, o17x930, o17x822, o17x989, o17x1318, o17x1319, o17x1320]
   (.split [o17x778, o17x812, o17x779, o17x743, o17x846] (.leaf [o17x781])
 (.leaf [o17x784,o17x848])
 (.leaf [o17x784,o17x848])
 (.leaf []))
 (.leaf [o17x778,o17x898,o17x812])
 (.split [o17x898,o17x812,o17x976] (.leaf [o17x778])
 (.leaf [o17x778])
 (.leaf [o17x779])
 (.leaf [o17x778]))
 (.split [o17x779, o17x1083, o17x1084, o17x848, o17x1035, o17x803, o17x806, o17x1321, o17x1315,
   o17x1322] (.leaf [o17x846])
 (.leaf [o17x846,o17x843])
 (.leaf [o17x976])
 (.leaf [])))
 (.split [o17x779, o17x1083, o17x786, o17x794, o17x795, o17x1093, o17x1046, o17x1100, o17x802,
   o17x976, o17x930, o17x1313, o17x1323, o17x1324, o17x908, o17x1318, o17x1226] (.split [o17x777,
   o17x778, o17x1087, o17x1288, o17x797, o17x1325, o17x751, o17x1321, o17x1315, o17x1316] (.leaf
   [o17x1084, o17x1035, o17x1320])
 (.leaf [o17x848,o17x745,o17x754,o17x1320])
 (.leaf [o17x745,o17x1320])
 (.leaf [o17x1084,o17x1035,o17x1317,o17x1320]))
 (.split [o17x777, o17x1078, o17x780, o17x848, o17x1240, o17x1288, o17x829, o17x745, o17x797,
   o17x746, o17x751, o17x989, o17x1033, o17x1320] (.leaf [o17x898])
 (.leaf [o17x898])
 (.leaf [o17x898])
 (.leaf [o17x898]))
 (.split [o17x777, o17x1110, o17x1087, o17x1240, o17x1288, o17x1092, o17x955, o17x1326, o17x1325,
   o17x751, o17x1103, o17x1195, o17x1327, o17x1314, o17x1328, o17x1329, o17x1330, o17x1331]
   (.leaf [o17x1078, o17x745])
 (.leaf [o17x898,o17x1249,o17x989])
 (.leaf [o17x1187,o17x898,o17x945])
 (.leaf [o17x1089,o17x945,o17x937,o17x1332]))
 (.split [o17x777, o17x1110, o17x780, o17x1087, o17x1288, o17x1090, o17x797, o17x1239, o17x1325,
   o17x937, o17x1195, o17x1317, o17x1314, o17x1332, o17x1316] (.leaf [o17x810])
 (.leaf [o17x955,o17x751])
 (.leaf [o17x1079,o17x1240])
 (.leaf [o17x810])))
 (.split [o17x777, o17x778, o17x810, o17x779, o17x1083, o17x1087, o17x1035, o17x1316] (.split
   [o17x1084] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1084] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1298] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1084] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o17x898, o17x920, o17x954, o17x970, o17x1093, o17x745, o17x1333, o17x976, o17x930,
   o17x998, o17x946, o17x1334, o17x1335, o17x807, o17x1336, o17x1337, o17x849, o17x977, o17x1338,
   o17x1339, o17x1340, o17x1328, o17x871, o17x1341, o17x935, o17x1329, o17x1342, o17x1343,
   o17x1320] (.split [o17x815, o17x812, o17x1080, o17x842, o17x786, o17x848, o17x742, o17x794,
   o17x829, o17x797, o17x1014, o17x1015, o17x942, o17x929, o17x959, o17x1253, o17x756, o17x938,
   o17x865, o17x1000, o17x1310, o17x934, o17x908, o17x827] (.leaf [o17x777, o17x1078, o17x739])
 (.split [o17x941, o17x1197, o17x1240, o17x743, o17x746, o17x924, o17x764, o17x936] (.leaf
   [o17x777, o17x739])
 (.leaf [o17x739,o17x922])
 (.leaf [o17x922])
 (.leaf [o17x1077,o17x744]))
 (.split [o17x1197, o17x1240, o17x746, o17x1305, o17x945, o17x764, o17x1344] (.leaf [o17x1077,
   o17x1085, o17x791])
 (.leaf [o17x1345,o17x1177,o17x1346,o17x936])
 (.leaf [o17x796,o17x955,o17x1345,o17x1177,o17x1346])
 (.leaf [o17x1077,o17x1085,o17x791,o17x955]))
 (.split [o17x1077,o17x1078,o17x1197,o17x1085,o17x791,o17x1305] (.leaf [o17x777])
 (.leaf [])
 (.leaf [o17x1046])
 (.leaf [o17x777,o17x779])))
 (.split [o17x812, o17x940, o17x941, o17x839, o17x848, o17x742, o17x1240, o17x963, o17x882,
   o17x794, o17x829, o17x743, o17x956, o17x1015, o17x942, o17x1345, o17x748, o17x929, o17x943,
   o17x924, o17x845, o17x945, o17x756, o17x865, o17x764, o17x993, o17x1347, o17x1344, o17x1348,
   o17x1349, o17x931, o17x894, o17x957, o17x950, o17x827, o17x874] (.split [o17x815, o17x1197,
   o17x842, o17x922, o17x797, o17x1014, o17x1350] (.leaf [o17x739])
 (.leaf [o17x739,o17x783])
 (.leaf [o17x783,o17x1346])
 (.leaf [o17x1080,o17x1177]))
 (.split [o17x783, o17x842, o17x895, o17x955, o17x885, o17x1346, o17x1351, o17x934] (.leaf
   [o17x815, o17x923, o17x797])
 (.leaf [o17x1187,o17x861])
 (.leaf [o17x1187,o17x815])
 (.leaf [o17x1187,o17x815]))
 (.leaf [o17x1187,o17x815,o17x783,o17x895])
 (.split [o17x815, o17x1197, o17x842, o17x955, o17x1350, o17x1177, o17x938, o17x1346, o17x1126]
   (.leaf [o17x922, o17x797])
 (.leaf [o17x1187,o17x783,o17x895])
 (.leaf [o17x783,o17x1097])
 (.leaf [o17x1187])))
 (.split [o17x1187, o17x940, o17x941, o17x848, o17x1240, o17x963, o17x1171, o17x882, o17x955,
   o17x1352, o17x956, o17x942, o17x1345, o17x1097, o17x1353, o17x1354, o17x801, o17x945,
   o17x1323, o17x1355, o17x764, o17x1348, o17x1324, o17x1356, o17x1357, o17x1358, o17x1359,
   o17x1360, o17x1193, o17x1106, o17x1361] (.split [o17x815, o17x878, o17x1080, o17x842, o17x742,
   o17x1238, o17x1015] (.leaf [o17x812, o17x779])
 (.leaf [o17x812,o17x829])
 (.leaf [o17x829])
 (.leaf [o17x779]))
 (.split [o17x815, o17x783, o17x742, o17x895, o17x1170, o17x794, o17x883, o17x829, o17x748,
   o17x802, o17x1362, o17x756, o17x865, o17x931, o17x1363] (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [o17x779,o17x1228,o17x973])
 (.leaf [o17x779,o17x1238,o17x1015]))
 (.split [o17x779, o17x1080, o17x1228, o17x783, o17x895, o17x1170, o17x1238, o17x883, o17x973,
   o17x1241, o17x1250, o17x1230, o17x1364, o17x1362] (.leaf [o17x815, o17x742])
 (.leaf [o17x815,o17x1306])
 (.leaf [o17x1067])
 (.leaf [o17x742,o17x794]))
 (.split [o17x815,o17x779,o17x1080,o17x742,o17x895,o17x1238,o17x1015] (.leaf [o17x842,o17x1089])
 (.leaf [o17x1170,o17x883,o17x829])
 (.leaf [o17x1228,o17x1089,o17x1160])
 (.leaf [o17x1228,o17x1089,o17x1160])))
 (.split [o17x815, o17x779, o17x1197, o17x1080, o17x842, o17x786, o17x742, o17x1251, o17x1240,
   o17x792, o17x1238, o17x882, o17x794, o17x1046, o17x955, o17x1015, o17x942, o17x1305, o17x929,
   o17x1365, o17x1100, o17x802, o17x1253, o17x938, o17x1323, o17x1249, o17x1346, o17x1324,
   o17x957, o17x908, o17x1366] (.split [o17x1077, o17x878, o17x1085, o17x848, o17x829, o17x746,
   o17x1014, o17x959] (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [o17x1187])
 (.leaf [o17x1078]))
 (.split [o17x1187,o17x878,o17x848,o17x796,o17x956] (.leaf [o17x812,o17x1077])
 (.leaf [o17x812,o17x941])
 (.leaf [o17x1077,o17x1345])
 (.leaf [o17x1077,o17x1085,o17x829]))
 (.split [o17x1187,o17x1077,o17x1085,o17x848,o17x1089,o17x1171] (.leaf [o17x878,o17x1083])
 (.leaf [o17x878])
 (.leaf [o17x777])
 (.leaf [o17x777]))
 (.split [o17x777,o17x1187] (.leaf [o17x848])
 (.leaf [o17x848])
 (.leaf [o17x848])
 (.leaf [o17x1087]))))
 (.split [o17x1187, o17x1043, o17x895, o17x792, o17x1238, o17x1210, o17x1354, o17x1253, o17x945,
   o17x1367, o17x1368, o17x1323, o17x1369, o17x1370, o17x1371, o17x1160, o17x1324, o17x1372,
   o17x1222, o17x1357, o17x1373, o17x1106, o17x1374, o17x1375, o17x1376, o17x1236, o17x1274,
   o17x1361, o17x1224] (.split [o17x777, o17x910, o17x779, o17x1080, o17x1137, o17x1085, o17x742,
   o17x1240, o17x954, o17x1089, o17x1171, o17x1093, o17x1046, o17x975, o17x955, o17x1217,
   o17x1377, o17x1230, o17x1286, o17x1378, o17x1100, o17x802, o17x976, o17x1195, o17x1379,
   o17x965, o17x1380, o17x1328, o17x1226, o17x1343, o17x972] (.split [o17x898, o17x815] (.leaf
   [o17x796])
 (.leaf [o17x1143])
 (.leaf [o17x1143])
 (.leaf [o17x1143]))
 (.split [o17x898,o17x782,o17x786,o17x1143,o17x882,o17x794] (.leaf [o17x815])
 (.leaf [o17x815])
 (.leaf [o17x1169])
 (.leaf [o17x1169,o17x785]))
 (.split [o17x898,o17x1169,o17x1143,o17x1087,o17x1241] (.leaf [o17x782,o17x786,o17x1123])
 (.leaf [o17x782,o17x1364])
 (.leaf [o17x1108,o17x1229])
 (.leaf [o17x1108,o17x782]))
 (.split [o17x1169,o17x782,o17x786,o17x1143,o17x1123,o17x1042,o17x1239,o17x1285] (.leaf [o17x781])
 (.leaf [o17x898])
 (.leaf [o17x1108])
 (.leaf [o17x1108])))
 (.split [o17x898, o17x1228, o17x1229, o17x1143, o17x1240, o17x1171, o17x882, o17x971, o17x955,
   o17x1352, o17x1097, o17x1333, o17x1241, o17x1353, o17x1230, o17x801, o17x1364, o17x930,
   o17x807, o17x1337, o17x1355, o17x1338, o17x1356, o17x1381, o17x906, o17x1382, o17x1358,
   o17x1067, o17x1328, o17x1359, o17x1343] (.split [o17x777, o17x941, o17x779, o17x954, o17x970,
   o17x1046, o17x1286] (.leaf [o17x940, o17x794, o17x871])
 (.leaf [o17x940,o17x1170,o17x871])
 (.leaf [o17x1123,o17x1045,o17x1170])
 (.leaf [o17x1137,o17x794]))
 (.split [o17x940, o17x941, o17x779, o17x1082, o17x1045, o17x954, o17x1170, o17x970, o17x956,
   o17x942, o17x973, o17x1345, o17x1250, o17x1383] (.leaf [o17x1089, o17x1046])
 (.leaf [o17x764])
 (.leaf [o17x777,o17x1384])
 (.leaf [o17x777,o17x1046]))
 (.split [o17x777, o17x1082, o17x1123, o17x1045, o17x1170, o17x1089, o17x970, o17x1046, o17x1053,
   o17x1100, o17x1383, o17x1056, o17x1385, o17x1163, o17x1223] (.leaf [o17x779, o17x954,
   o17x1286])
 (.leaf [o17x940,o17x1080,o17x1250])
 (.leaf [o17x1108])
 (.leaf [o17x1108]))
 (.split [o17x777,o17x779,o17x1169,o17x1137,o17x954,o17x1046,o17x1286] (.leaf [o17x1080])
 (.leaf [o17x1123])
 (.leaf [o17x1108,o17x1123])
 (.leaf [o17x1108,o17x1080])))
 (.split [o17x1108, o17x1133, o17x1228, o17x1229, o17x1143, o17x1123, o17x1045, o17x1089,
   o17x1171, o17x971, o17x1046, o17x955, o17x1141, o17x1217, o17x1212, o17x944, o17x1241,
   o17x1230, o17x1286, o17x1053, o17x1364, o17x1056, o17x930, o17x1154, o17x1115, o17x1233,
   o17x965, o17x1382, o17x1386, o17x1267, o17x1387, o17x1388, o17x1163, o17x1067, o17x1184,
   o17x1223] (.split [o17x777, o17x910, o17x1137, o17x1240, o17x1389, o17x830, o17x1380, o17x890,
   o17x1226] (.leaf [o17x898])
 (.leaf [o17x1082,o17x801])
 (.leaf [o17x898,o17x1082,o17x970])
 (.leaf [o17x1209,o17x1086]))
 (.leaf [o17x777,o17x898,o17x1082,o17x970])
 (.split [o17x1082, o17x1137, o17x1240, o17x970, o17x1175, o17x1308, o17x1219, o17x1380] (.leaf
   [o17x777, o17x898])
 (.leaf [o17x777,o17x898])
 (.leaf [o17x898,o17x1127])
 (.leaf [o17x777,o17x1208,o17x1086]))
 (.split [o17x777,o17x910,o17x1137,o17x1209,o17x1086,o17x1285,o17x1389] (.leaf [o17x779,o17x890])
 (.leaf [o17x1082,o17x1380])
 (.leaf [o17x1041,o17x1082])
 (.leaf [o17x1041])))
 (.split [o17x777, o17x1108, o17x779, o17x1137, o17x1085, o17x1143, o17x1123, o17x1086, o17x1089,
   o17x1046, o17x1239, o17x1217, o17x1285, o17x1230, o17x1286, o17x976, o17x1056, o17x1195,
   o17x1115, o17x1219, o17x1272, o17x1163, o17x1390, o17x1226] (.split [o17x910, o17x781,
   o17x782, o17x786, o17x1087, o17x1378] (.leaf [o17x815, o17x1080])
 (.leaf [o17x742])
 (.leaf [])
 (.leaf [o17x815]))
 (.split [o17x910, o17x1042, o17x955, o17x1378, o17x930, o17x1388, o17x1067] (.leaf [o17x782,
   o17x786, o17x1087, o17x1240])
 (.leaf [o17x1087,o17x1240,o17x1364,o17x1380,o17x890])
 (.leaf [o17x1364,o17x1218,o17x1380,o17x890])
 (.leaf [o17x782,o17x786,o17x1087]))
 (.split [o17x910, o17x1229, o17x1042, o17x1045, o17x955, o17x1212, o17x1218, o17x1067] (.leaf
   [o17x782, o17x1044])
 (.leaf [o17x1209])
 (.leaf [o17x1041,o17x1209])
 (.leaf [o17x815,o17x1041]))
 (.leaf [o17x815,o17x1041,o17x781])))
 (.split [o17x777, o17x1110, o17x779, o17x782, o17x1083, o17x786, o17x789, o17x1087, o17x954,
   o17x1091, o17x1092, o17x1093, o17x1239, o17x1285, o17x1286, o17x1378, o17x803, o17x976,
   o17x1102, o17x1103, o17x1247, o17x1265, o17x849, o17x1314, o17x808, o17x1391, o17x1351,
   o17x824, o17x825, o17x1392, o17x1390, o17x1215, o17x1384, o17x1319, o17x1224] (.split
   [o17x778, o17x810, o17x815, o17x1080, o17x785, o17x1298, o17x796, o17x1313] (.split [o17x787]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1035] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x787] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x787] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1080, o17x785, o17x1085, o17x742, o17x1089, o17x1090, o17x792, o17x1100, o17x802,
   o17x1253, o17x945, o17x938, o17x1195, o17x1393, o17x1328, o17x1316, o17x1343] (.split
   [o17x815, o17x1079, o17x847, o17x1042, o17x1086, o17x1017, o17x795, o17x796, o17x959,
   o17x1326, o17x1317, o17x1313, o17x1311, o17x908, o17x1332, o17x1227] (.leaf [o17x778])
 (.leaf [o17x780,o17x1240])
 (.leaf [o17x1240,o17x1049])
 (.leaf [o17x778]))
 (.split [o17x815, o17x847, o17x1042, o17x1240, o17x791, o17x1017, o17x796, o17x955, o17x1049,
   o17x1326, o17x1325, o17x805, o17x1367, o17x1394, o17x1395, o17x1324, o17x1311, o17x908,
   o17x1396] (.leaf [o17x794, o17x930, o17x1317, o17x1313])
 (.leaf [o17x1187,o17x898,o17x930])
 (.leaf [o17x1187,o17x1261,o17x1299])
 (.leaf [o17x781,o17x1043]))
 (.split [o17x815, o17x1079, o17x781, o17x1143, o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x955, o17x1049, o17x1261, o17x1299, o17x1369] (.leaf [o17x1187])
 (.leaf [o17x1187])
 (.leaf [o17x1187])
 (.leaf [o17x1187]))
 (.split [o17x810, o17x815, o17x1042, o17x1086, o17x1017, o17x796, o17x1049, o17x1326, o17x1313,
   o17x1397, o17x1398] (.leaf [o17x787, o17x1298, o17x1369, o17x1332])
 (.leaf [o17x1043,o17x1369])
 (.leaf [o17x1143,o17x1043,o17x1054,o17x1369])
 (.leaf [o17x787,o17x1298,o17x1369])))
 (.split [o17x815, o17x1079, o17x781, o17x1085, o17x1123, o17x1042, o17x1086, o17x1043, o17x1017,
   o17x1047, o17x1210, o17x1049, o17x1054, o17x945, o17x1393, o17x1261, o17x1307, o17x1369,
   o17x1120] (.split [o17x1080, o17x785, o17x787, o17x1143, o17x1298, o17x1101, o17x1399,
   o17x1397, o17x1398, o17x1107] (.leaf [])
 (.leaf [o17x1253])
 (.leaf [o17x1142,o17x1138])
 (.leaf [o17x1142]))
 (.split [o17x1187,o17x1108,o17x1253] (.leaf [o17x810])
 (.leaf [o17x1080])
 (.leaf [o17x810])
 (.leaf [o17x810]))
 (.leaf [o17x1187,o17x810,o17x1108])
 (.split [o17x810,o17x1108,o17x1080,o17x1045,o17x1142] (.leaf [])
 (.leaf [o17x1081,o17x1143])
 (.leaf [o17x1081,o17x1143])
 (.leaf [o17x1078])))
 (.split [o17x810, o17x815, o17x1080, o17x785, o17x1084, o17x1085, o17x787, o17x1042, o17x1086,
   o17x1043, o17x1017, o17x1049, o17x1100, o17x1101, o17x1311, o17x1398, o17x1316] (.split
   [o17x778, o17x1313] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x802] (.leaf [o17x778,o17x1313])
 (.leaf [o17x742,o17x1313,o17x1332])
 (.leaf [o17x1078])
 (.leaf [o17x778,o17x1313]))
 (.split [o17x1078] (.leaf [])
 (.leaf [o17x1108])
 (.leaf [o17x1108])
 (.leaf [o17x1108]))
 (.split [o17x778] (.leaf [o17x1313])
 (.leaf [])
 (.leaf [o17x1081])
 (.leaf [o17x1081])))))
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
