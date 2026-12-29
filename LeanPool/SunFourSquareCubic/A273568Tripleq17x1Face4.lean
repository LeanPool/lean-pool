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
noncomputable def q17x1f4 : Tree :=
  (.split [] (.split [o17x810, o17x1078, o17x814, o17x1079, o17x842, o17x1084, o17x1288, o17x793,
    o17x794, o17x795, o17x797, o17x1095, o17x1015, o17x958, o17x959, o17x1444, o17x1303, o17x802,
    o17x803, o17x1445, o17x987, o17x854, o17x1446, o17x1395, o17x1447, o17x1104, o17x1448,
    o17x1119, o17x1120, o17x1449, o17x1450, o17x1451, o17x980, o17x1271, o17x936] (.split
    [o17x777, o17x778, o17x780, o17x1137, o17x1085, o17x786, o17x787, o17x1238, o17x796, o17x745,
    o17x746, o17x752, o17x804, o17x805, o17x807, o17x1452, o17x1453, o17x1454] (.split [o17x815]
    (.leaf [o17x783])
 (.leaf [o17x783])
 (.leaf [o17x1455])
 (.leaf []))
 (.split [o17x782] (.leaf [o17x813])
 (.leaf [o17x813])
 (.leaf [])
 (.leaf [o17x813]))
 (.split [o17x815,o17x1455] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1102] (.leaf [o17x815,o17x1455])
 (.leaf [o17x782])
 (.leaf [o17x815,o17x1455])
 (.leaf [o17x1047,o17x1336,o17x1455])))
 (.split [o17x778, o17x1077, o17x779, o17x787, o17x742, o17x983, o17x1238, o17x828, o17x796,
   o17x745, o17x746, o17x752, o17x991, o17x756, o17x825, o17x928, o17x1456, o17x1331, o17x1457]
   (.split [o17x777, o17x813, o17x780, o17x744, o17x852] (.leaf [o17x782])
 (.leaf [o17x783,o17x853])
 (.leaf [])
 (.leaf [o17x783,o17x853]))
 (.leaf [o17x777,o17x899,o17x813])
 (.split [o17x780, o17x1137, o17x1085, o17x853, o17x975, o17x1458, o17x807, o17x1453, o17x1454,
   o17x1459] (.leaf [o17x852])
 (.leaf [o17x852,o17x844])
 (.leaf [])
 (.leaf [o17x1037]))
 (.split [o17x899,o17x813,o17x1037] (.leaf [o17x777])
 (.leaf [o17x777])
 (.leaf [o17x777])
 (.leaf [o17x780])))
 (.split [o17x777, o17x778, o17x815, o17x780, o17x1137, o17x1086, o17x975, o17x1455] (.split
   [o17x1085] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1085] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1085] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1251] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x780, o17x1137, o17x787, o17x791, o17x1090, o17x792, o17x1047, o17x1037, o17x991,
   o17x804, o17x1102, o17x1452, o17x1460, o17x1415, o17x917, o17x1456, o17x1273] (.split
   [o17x777, o17x778, o17x1086, o17x1238, o17x796, o17x752, o17x1354, o17x1453, o17x1454,
   o17x1455] (.leaf [o17x1085, o17x975, o17x1457])
 (.leaf [o17x853,o17x746,o17x756,o17x1457])
 (.leaf [o17x1085,o17x975,o17x1336,o17x1457])
 (.leaf [o17x746,o17x1457]))
 (.split [o17x778, o17x1077, o17x779, o17x853, o17x1291, o17x1238, o17x828, o17x796, o17x745,
   o17x746, o17x752, o17x928, o17x974, o17x1457] (.leaf [o17x899])
 (.leaf [o17x899])
 (.leaf [o17x899])
 (.leaf [o17x899]))
 (.split [o17x778, o17x779, o17x1140, o17x1086, o17x1238, o17x1093, o17x796, o17x1286, o17x1354,
   o17x998, o17x1205, o17x1336, o17x1453, o17x1375, o17x1455] (.leaf [o17x815])
 (.leaf [o17x1020,o17x752])
 (.leaf [o17x815])
 (.leaf [o17x1080,o17x1291]))
 (.split [o17x778, o17x1140, o17x1086, o17x1291, o17x1089, o17x1238, o17x1020, o17x1333, o17x752,
   o17x1354, o17x1101, o17x1205, o17x1461, o17x1441, o17x1462, o17x1463, o17x1464, o17x1319]
   (.leaf [o17x1077, o17x746])
 (.leaf [o17x899,o17x1296,o17x1423])
 (.leaf [o17x1092,o17x1006,o17x998,o17x1375])
 (.leaf [o17x1186,o17x899,o17x1006]))))
 (.split [o17x899, o17x983, o17x1029, o17x1090, o17x1017, o17x746, o17x1326, o17x1037, o17x991,
   o17x1465, o17x937, o17x1007, o17x806, o17x1466, o17x1317, o17x854, o17x1467, o17x1468,
   o17x1469, o17x1470, o17x995, o17x1441, o17x868, o17x1039, o17x1471, o17x1463, o17x1423,
   o17x1472, o17x1457] (.split [o17x810, o17x813, o17x1079, o17x785, o17x787, o17x853, o17x741,
   o17x791, o17x828, o17x796, o17x1015, o17x990, o17x958, o17x1004, o17x959, o17x1303, o17x754,
   o17x999, o17x992, o17x939, o17x869, o17x1451, o17x917, o17x826] (.leaf [o17x778, o17x1077,
   o17x740])
 (.split [o17x1002, o17x1207, o17x1291, o17x744, o17x745, o17x985, o17x770, o17x997] (.leaf
   [o17x778, o17x740])
 (.leaf [o17x740,o17x923])
 (.leaf [o17x1078,o17x743])
 (.leaf [o17x923]))
 (.split [o17x1077,o17x1078,o17x1207,o17x1084,o17x794,o17x1444] (.leaf [o17x778])
 (.leaf [])
 (.leaf [o17x778,o17x780])
 (.leaf [o17x1047]))
 (.split [o17x1207, o17x1291, o17x745, o17x1444, o17x1006, o17x1406, o17x770] (.leaf [o17x1078,
   o17x1084, o17x794])
 (.leaf [o17x1473,o17x1176,o17x1437,o17x997])
 (.leaf [o17x1078,o17x1084,o17x794,o17x1020])
 (.leaf [o17x797,o17x1020,o17x1473,o17x1176,o17x1437])))
 (.split [o17x813, o17x1001, o17x1002, o17x838, o17x853, o17x741, o17x1291, o17x791, o17x880,
   o17x1023, o17x828, o17x744, o17x990, o17x1003, o17x985, o17x1021, o17x1004, o17x959, o17x1473,
   o17x750, o17x850, o17x754, o17x1006, o17x1008, o17x1022, o17x932, o17x1405, o17x1406, o17x869,
   o17x770, o17x1474, o17x1475, o17x996, o17x896, o17x826, o17x873] (.split [o17x810, o17x1207,
   o17x785, o17x923, o17x796, o17x958, o17x1019] (.leaf [o17x740])
 (.leaf [o17x740,o17x784])
 (.leaf [o17x1079,o17x1176])
 (.leaf [o17x784,o17x1437]))
 (.split [o17x784, o17x785, o17x897, o17x1020, o17x1019, o17x1476, o17x992, o17x1437] (.leaf
   [o17x810, o17x922, o17x796])
 (.leaf [o17x1186,o17x859])
 (.leaf [o17x1186,o17x810])
 (.leaf [o17x1186,o17x810]))
 (.split [o17x810, o17x1207, o17x785, o17x1020, o17x1019, o17x1176, o17x999, o17x1125, o17x1437]
   (.leaf [o17x923, o17x796])
 (.leaf [o17x1186,o17x784,o17x897])
 (.leaf [o17x1186])
 (.leaf [o17x784,o17x1099]))
 (.leaf [o17x1186,o17x810,o17x784,o17x897]))
 (.split [o17x810, o17x1207, o17x1079, o17x780, o17x785, o17x787, o17x741, o17x1298, o17x1291,
   o17x1088, o17x791, o17x880, o17x795, o17x1047, o17x1020, o17x990, o17x1477, o17x1004, o17x959,
   o17x1444, o17x1303, o17x804, o17x1102, o17x999, o17x1296, o17x1460, o17x1022, o17x1437,
   o17x1415, o17x917, o17x1478] (.split [o17x1078, o17x879, o17x1084, o17x853, o17x828, o17x745,
   o17x1015, o17x958] (.leaf [o17x813])
 (.leaf [o17x813])
 (.leaf [o17x1077])
 (.leaf [o17x1186]))
 (.split [o17x1186,o17x879,o17x853,o17x797,o17x1021] (.leaf [o17x813,o17x1078])
 (.leaf [o17x813,o17x1002])
 (.leaf [o17x1078,o17x1084,o17x828])
 (.leaf [o17x1078,o17x1473]))
 (.split [o17x1186,o17x778] (.leaf [o17x853])
 (.leaf [o17x853])
 (.leaf [o17x1086])
 (.leaf [o17x853]))
 (.split [o17x1186,o17x1078,o17x1084,o17x853,o17x1173,o17x1092] (.leaf [o17x879,o17x1137])
 (.leaf [o17x879])
 (.leaf [o17x778])
 (.leaf [o17x778])))
 (.split [o17x1186, o17x1001, o17x1002, o17x853, o17x1291, o17x880, o17x1173, o17x1023, o17x1020,
   o17x1479, o17x1021, o17x1004, o17x1473, o17x1099, o17x1480, o17x1325, o17x799, o17x1006,
   o17x1460, o17x1022, o17x1401, o17x1203, o17x1409, o17x1403, o17x1410, o17x770, o17x1474,
   o17x1415, o17x1414, o17x1107, o17x1481] (.split [o17x810, o17x1079, o17x879, o17x785, o17x741,
   o17x1088, o17x959] (.leaf [o17x813, o17x780])
 (.leaf [o17x813,o17x828])
 (.leaf [o17x780])
 (.leaf [o17x828]))
 (.split [o17x810, o17x784, o17x741, o17x791, o17x881, o17x897, o17x1172, o17x828, o17x750,
   o17x754, o17x1019, o17x804, o17x1482, o17x869, o17x996] (.leaf [o17x813])
 (.leaf [o17x813])
 (.leaf [o17x1079,o17x1288,o17x959])
 (.leaf [o17x780,o17x1275,o17x1032]))
 (.split [o17x810,o17x1079,o17x780,o17x741,o17x1288,o17x897,o17x959] (.leaf [o17x785,o17x1092])
 (.leaf [o17x881,o17x1172,o17x828])
 (.leaf [o17x1275,o17x1092,o17x1165])
 (.leaf [o17x1275,o17x881,o17x1165]))
 (.split [o17x1079, o17x780, o17x1275, o17x784, o17x1288, o17x881, o17x897, o17x1172, o17x1032,
   o17x1292, o17x1297, o17x1277, o17x1483, o17x1445] (.leaf [o17x810, o17x741])
 (.leaf [o17x810,o17x1446])
 (.leaf [o17x741,o17x791])
 (.leaf [o17x1061]))))
 (.split [o17x778, o17x1140, o17x780, o17x781, o17x1137, o17x787, o17x788, o17x1086, o17x1088,
   o17x1089, o17x1090, o17x1017, o17x1242, o17x1239, o17x1484, o17x1286, o17x1037, o17x1100,
   o17x1101, o17x1458, o17x1255, o17x854, o17x1218, o17x1476, o17x822, o17x823, o17x1485,
   o17x1486, o17x809, o17x1462, o17x1487, o17x1262, o17x1271, o17x1488, o17x1331] (.split
   [o17x777, o17x810, o17x815, o17x1079, o17x842, o17x1251, o17x797, o17x1452] (.split [o17x786]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x975] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x786] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x786] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1079, o17x842, o17x1084, o17x741, o17x1092, o17x795, o17x1093, o17x1303, o17x1006,
   o17x804, o17x1102, o17x999, o17x1205, o17x1489, o17x1441, o17x1455, o17x1472] (.split
   [o17x810, o17x814, o17x1080, o17x1043, o17x1087, o17x954, o17x792, o17x797, o17x1015,
   o17x1333, o17x1336, o17x1452, o17x1490, o17x917, o17x1375, o17x1274] (.leaf [o17x777])
 (.leaf [o17x779,o17x1291])
 (.leaf [o17x777])
 (.leaf [o17x1291,o17x1048]))
 (.split [o17x810, o17x814, o17x1043, o17x1291, o17x954, o17x794, o17x797, o17x1020, o17x1333,
   o17x1048, o17x1354, o17x803, o17x1491, o17x1492, o17x1307, o17x1447, o17x1415, o17x917,
   o17x1493] (.leaf [o17x791, o17x991, o17x1336, o17x1452])
 (.leaf [o17x1186,o17x899,o17x991])
 (.leaf [o17x782,o17x1042])
 (.leaf [o17x1186,o17x1427,o17x1252]))
 (.split [o17x810, o17x815, o17x1043, o17x1087, o17x954, o17x797, o17x1333, o17x1048, o17x1452,
   o17x1490, o17x1494] (.leaf [o17x786, o17x1251, o17x1495, o17x1375])
 (.leaf [o17x1042,o17x1495])
 (.leaf [o17x786,o17x1251,o17x1495])
 (.leaf [o17x1147,o17x1042,o17x1056,o17x1495]))
 (.split [o17x810, o17x1080, o17x782, o17x1147, o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1020, o17x1048, o17x1214, o17x1252, o17x1495] (.leaf [o17x1186])
 (.leaf [o17x1186])
 (.leaf [o17x1186])
 (.leaf [o17x1186])))
 (.split [o17x810, o17x815, o17x1079, o17x842, o17x1084, o17x1085, o17x786, o17x1042, o17x1043,
   o17x1087, o17x954, o17x1048, o17x1102, o17x1103, o17x1490, o17x1494, o17x1455] (.split
   [o17x777, o17x1452] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x804] (.leaf [o17x777,o17x1452])
 (.leaf [o17x741,o17x1452,o17x1375])
 (.leaf [o17x777,o17x1452])
 (.leaf [o17x1077]))
 (.split [o17x777] (.leaf [o17x1452])
 (.leaf [])
 (.leaf [o17x1082])
 (.leaf [o17x1082]))
 (.split [o17x1077] (.leaf [])
 (.leaf [o17x1109])
 (.leaf [o17x1109])
 (.leaf [o17x1109])))
 (.split [o17x810, o17x1080, o17x782, o17x1084, o17x1124, o17x1042, o17x1043, o17x1087, o17x954,
   o17x1046, o17x1257, o17x1048, o17x1006, o17x1056, o17x1489, o17x1214, o17x1395, o17x1495,
   o17x1117] (.split [o17x1079, o17x842, o17x786, o17x1147, o17x1251, o17x1445, o17x1496,
   o17x1490, o17x1494, o17x1106] (.leaf [])
 (.leaf [o17x1303])
 (.leaf [o17x1146])
 (.leaf [o17x1146,o17x1139]))
 (.split [o17x1186,o17x1109,o17x1303] (.leaf [o17x815])
 (.leaf [o17x1079])
 (.leaf [o17x815])
 (.leaf [o17x815]))
 (.split [o17x815,o17x1109,o17x1079,o17x1044,o17x1146] (.leaf [])
 (.leaf [o17x1082,o17x1147])
 (.leaf [o17x1077])
 (.leaf [o17x1082,o17x1147]))
 (.leaf [o17x1186,o17x815,o17x1109])))
 (.split [o17x1186, o17x1042, o17x1288, o17x897, o17x795, o17x1257, o17x1325, o17x1303, o17x1006,
   o17x1491, o17x1427, o17x1460, o17x1495, o17x1497, o17x1498, o17x1499, o17x1500, o17x1501,
   o17x1270, o17x1165, o17x1415, o17x1502, o17x1107, o17x1332, o17x1283, o17x1227, o17x1503,
   o17x1271, o17x1481] (.split [o17x778, o17x1079, o17x919, o17x780, o17x1083, o17x1084, o17x741,
   o17x1291, o17x1090, o17x793, o17x1173, o17x1092, o17x1047, o17x1035, o17x1020, o17x1239,
   o17x1277, o17x1484, o17x1264, o17x1504, o17x1037, o17x804, o17x1102, o17x1205, o17x1505,
   o17x1402, o17x1441, o17x1027, o17x1273, o17x1031, o17x1472] (.split [o17x810, o17x899] (.leaf
   [o17x797])
 (.leaf [o17x1147])
 (.leaf [o17x1147])
 (.leaf [o17x1147]))
 (.split [o17x899,o17x781,o17x787,o17x1147,o17x791,o17x880] (.leaf [o17x810])
 (.leaf [o17x810])
 (.leaf [o17x1168,o17x842])
 (.leaf [o17x1168]))
 (.split [o17x1168,o17x781,o17x787,o17x1147,o17x1124,o17x1043,o17x1242,o17x1286] (.leaf [o17x782])
 (.leaf [o17x899])
 (.leaf [o17x1109])
 (.leaf [o17x1109]))
 (.split [o17x899,o17x1168,o17x1147,o17x1086,o17x1292] (.leaf [o17x781,o17x787,o17x1124])
 (.leaf [o17x781,o17x1483])
 (.leaf [o17x1109,o17x781])
 (.leaf [o17x1109,o17x1276])))
 (.split [o17x899, o17x1275, o17x1276, o17x1147, o17x1291, o17x1030, o17x880, o17x1173, o17x1020,
   o17x1479, o17x1099, o17x1326, o17x1292, o17x1480, o17x1277, o17x799, o17x1483, o17x991,
   o17x806, o17x1467, o17x1506, o17x1401, o17x1061, o17x1441, o17x1409, o17x1410, o17x1027,
   o17x915, o17x1414, o17x1439, o17x1472] (.split [o17x778, o17x1002, o17x1079, o17x1029,
   o17x1017, o17x1047, o17x1239] (.leaf [o17x1001, o17x791, o17x868])
 (.leaf [o17x1001,o17x791,o17x868])
 (.leaf [o17x1083,o17x791])
 (.leaf [o17x1124,o17x1044,o17x1172]))
 (.split [o17x1001, o17x1002, o17x1079, o17x1081, o17x1044, o17x1029, o17x1017, o17x1172,
   o17x1021, o17x1004, o17x1032, o17x1473, o17x1297, o17x1458] (.leaf [o17x1092, o17x1047])
 (.leaf [o17x770])
 (.leaf [o17x778,o17x1047])
 (.leaf [o17x778,o17x1488]))
 (.split [o17x778,o17x1168,o17x780,o17x1083,o17x793,o17x1047,o17x1239] (.leaf [o17x1079])
 (.leaf [o17x1124])
 (.leaf [o17x1109,o17x1079])
 (.leaf [o17x1109,o17x1124]))
 (.split [o17x778, o17x1081, o17x1124, o17x1044, o17x1029, o17x1172, o17x1092, o17x1047,
   o17x1051, o17x1290, o17x1054, o17x1102, o17x1159, o17x1266, o17x1507] (.leaf [o17x1079,
   o17x1017, o17x1239])
 (.leaf [o17x1001,o17x1079,o17x1297])
 (.leaf [o17x1109])
 (.leaf [o17x1109])))
 (.split [o17x778, o17x1109, o17x780, o17x1083, o17x1084, o17x1147, o17x1124, o17x1087, o17x1092,
   o17x1047, o17x1242, o17x1239, o17x1277, o17x1264, o17x1286, o17x1037, o17x1054, o17x1205,
   o17x1116, o17x1159, o17x1225, o17x1486, o17x1269, o17x1273] (.split [o17x919, o17x781,
   o17x782, o17x787, o17x1086, o17x1484] (.leaf [o17x810, o17x1079])
 (.leaf [o17x741])
 (.leaf [o17x810])
 (.leaf []))
 (.split [o17x919, o17x1043, o17x1020, o17x1484, o17x991, o17x1061, o17x1436] (.leaf [o17x781,
   o17x787, o17x1086, o17x1291])
 (.leaf [o17x1086,o17x1291,o17x1483,o17x1402,o17x891])
 (.leaf [o17x781,o17x787,o17x1086])
 (.leaf [o17x1483,o17x1265,o17x1402,o17x891]))
 (.leaf [o17x810,o17x1040,o17x782])
 (.split [o17x919, o17x1276, o17x1043, o17x1044, o17x1020, o17x1259, o17x1265, o17x1061] (.leaf
   [o17x781, o17x1045])
 (.leaf [o17x1208])
 (.leaf [o17x810,o17x1040])
 (.leaf [o17x1040,o17x1208])))
 (.split [o17x1109, o17x1134, o17x1275, o17x1276, o17x1147, o17x1124, o17x1044, o17x1030,
   o17x1173, o17x1092, o17x1047, o17x1020, o17x1144, o17x1292, o17x1239, o17x1277, o17x1051,
   o17x1483, o17x1264, o17x1259, o17x1005, o17x991, o17x1054, o17x1155, o17x1116, o17x1506,
   o17x1508, o17x1159, o17x1061, o17x1220, o17x1430, o17x1436, o17x1185, o17x1266, o17x1027,
   o17x1281] (.split [o17x778, o17x919, o17x1083, o17x1291, o17x1290, o17x1402, o17x831, o17x891,
   o17x1273] (.leaf [o17x899])
 (.leaf [o17x1081,o17x799])
 (.leaf [o17x1208,o17x1087])
 (.leaf [o17x899,o17x1081,o17x1029]))
 (.leaf [o17x778,o17x899,o17x1081,o17x1029])
 (.split [o17x778,o17x919,o17x1083,o17x1208,o17x1087,o17x1242,o17x1290] (.leaf [o17x780,o17x891])
 (.leaf [o17x1081,o17x1402])
 (.leaf [o17x1040])
 (.leaf [o17x1040,o17x1081]))
 (.split [o17x1081, o17x1083, o17x1291, o17x1029, o17x1290, o17x1402, o17x1449, o17x1269] (.leaf
   [o17x778, o17x899])
 (.leaf [o17x778,o17x899])
 (.leaf [o17x778,o17x1209,o17x1087])
 (.leaf [o17x899,o17x1128])))))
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
