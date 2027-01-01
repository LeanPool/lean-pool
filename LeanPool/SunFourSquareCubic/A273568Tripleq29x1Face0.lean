/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x1f0` for the tripleq29x1face0 case. -/
noncomputable def q29x1f0_part_0000 : Tree := (.leaf [o29x1294, o29x1295, o29x1296,
    o29x1297, o29x1298, o29x1299,
    o29x1300])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0001 : Tree := (.leaf [o29x1301,o29x1302,o29x1303,o29x1304])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0002 : Tree := (.leaf [o29x1295,o29x1301,o29x1304])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0003 : Tree := (.leaf [o29x1294,o29x1302,o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0004 : Tree := (.split [o29x1242, o29x1243, o29x1244,
    o29x1245, o29x1246,
    o29x1247, o29x1248, o29x1249, o29x1250, o29x1251, o29x1252, o29x1253, o29x1254, o29x1255,
    o29x1256, o29x1257, o29x1258, o29x1259, o29x1260, o29x1261, o29x1262, o29x1263, o29x1264,
    o29x1265, o29x1266, o29x1267, o29x1268, o29x1269, o29x1270, o29x1271, o29x1272, o29x1273,
    o29x1274, o29x1275, o29x1276, o29x1277, o29x1278, o29x1279, o29x1280, o29x1281, o29x1282,
    o29x1283, o29x1284, o29x1285, o29x1286, o29x1287, o29x1288, o29x1289, o29x1290, o29x1291,
    o29x1292, o29x1293] q29x1f0_part_0000 q29x1f0_part_0001 q29x1f0_part_0002 q29x1f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0005 : Tree := (.leaf [o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0006 : Tree := (.leaf [o29x1347,o29x1348])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0007 : Tree := (.leaf [o29x1247])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0008 : Tree := (.leaf [o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0009 : Tree := (.split [o29x1242, o29x1243, o29x1341,
    o29x1342,
   o29x1343, o29x1344, o29x1345, o29x1346, o29x1283, o29x1286, o29x1288, o29x1291] q29x1f0_part_0005
    q29x1f0_part_0006 q29x1f0_part_0007 q29x1f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0010 : Tree := (.leaf [o29x1242, o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0011 : Tree := (.leaf
    [o29x1376,o29x1377,o29x1348,o29x1378,o29x1379,o29x1380,o29x1381,o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0012 : Tree := (.leaf [o29x1242,o29x1243,o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0013 : Tree := (.leaf [o29x1242,o29x1243,o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0014 : Tree := (.split [o29x1349, o29x1350, o29x1341,
    o29x1342, o29x1351, o29x1352, o29x1353, o29x1253,
   o29x1354, o29x1355, o29x1255, o29x1356, o29x1357, o29x1358, o29x1359, o29x1360, o29x1361,
   o29x1347, o29x1362, o29x1363, o29x1364, o29x1365, o29x1366, o29x1367, o29x1368, o29x1369,
   o29x1370, o29x1371, o29x1372, o29x1373, o29x1374, o29x1375] q29x1f0_part_0010 q29x1f0_part_0011
    q29x1f0_part_0012 q29x1f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0015 : Tree := (.leaf [o29x1344, o29x1283])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0016 : Tree := (.leaf [o29x1353,o29x1384,o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0018 : Tree := (.leaf [o29x1344,o29x1372,o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0019 : Tree := (.split [o29x1242, o29x1243, o29x1377,
    o29x1341, o29x1343, o29x1348, o29x1346, o29x1383,
   o29x1286] q29x1f0_part_0015 q29x1f0_part_0016 q29x1f0_part_0017 q29x1f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0020 : Tree := (.leaf [o29x1343, o29x1288])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0021 : Tree := (.leaf [o29x1355,o29x1386,o29x1372])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0022 : Tree := (.leaf [o29x1343,o29x1372,o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0024 : Tree := (.split [o29x1242, o29x1243, o29x1376,
    o29x1342, o29x1344, o29x1345, o29x1347, o29x1385,
   o29x1291] q29x1f0_part_0020 q29x1f0_part_0021 q29x1f0_part_0022 q29x1f0_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0025 : Tree := (.split [o29x1301, o29x1302, o29x1252,
    o29x1305, o29x1306, o29x1307, o29x1254, o29x1308,
   o29x1309, o29x1310, o29x1311, o29x1261, o29x1312, o29x1313, o29x1314, o29x1263, o29x1315,
   o29x1316, o29x1266, o29x1267, o29x1268, o29x1317, o29x1318, o29x1271, o29x1272, o29x1274,
   o29x1319, o29x1320, o29x1321, o29x1322, o29x1323, o29x1324, o29x1325, o29x1326, o29x1327,
   o29x1328, o29x1329, o29x1330, o29x1331, o29x1332, o29x1333, o29x1334, o29x1335, o29x1336,
   o29x1337, o29x1338, o29x1339, o29x1340] q29x1f0_part_0009 q29x1f0_part_0014 q29x1f0_part_0019
    q29x1f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0026 : Tree := (.leaf [o29x1295, o29x1304, o29x1395,
    o29x1256, o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0027 : Tree := (.leaf [o29x1295,o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0028 : Tree := (.leaf
    [o29x1295,o29x1304,o29x1395,o29x1256,o29x1396])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0029 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0030 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0031 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0032 : Tree := (.leaf [o29x1334])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0033 : Tree := (.split
    [o29x1302,o29x1247,o29x1255,o29x1345,o29x1269,o29x1272] q29x1f0_part_0029 q29x1f0_part_0030
    q29x1f0_part_0031 q29x1f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0034 : Tree := (.split [o29x1242, o29x1243, o29x1301,
    o29x1303, o29x1244, o29x1341, o29x1249, o29x1308,
   o29x1309, o29x1310, o29x1258, o29x1259, o29x1343, o29x1261, o29x1314, o29x1346, o29x1387,
   o29x1388, o29x1389, o29x1390, o29x1383, o29x1267, o29x1391, o29x1270, o29x1271, o29x1274,
   o29x1299, o29x1288, o29x1289, o29x1291, o29x1333, o29x1392, o29x1337, o29x1393, o29x1394]
    q29x1f0_part_0026 q29x1f0_part_0027 q29x1f0_part_0028 q29x1f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0035 : Tree := (.leaf [o29x1294, o29x1303, o29x1405,
    o29x1257, o29x1296])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0036 : Tree := (.leaf [o29x1294,o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0037 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0038 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0039 : Tree := (.leaf [o29x1324])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0040 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0041 : Tree := (.split
    [o29x1301,o29x1246,o29x1253,o29x1346,o29x1267,o29x1273] q29x1f0_part_0037 q29x1f0_part_0038
    q29x1f0_part_0039 q29x1f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0042 : Tree := (.leaf
    [o29x1294,o29x1303,o29x1406,o29x1257,o29x1407])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0043 : Tree := (.split [o29x1242, o29x1243, o29x1302,
    o29x1304, o29x1245, o29x1342, o29x1248, o29x1305,
   o29x1306, o29x1307, o29x1258, o29x1259, o29x1344, o29x1345, o29x1312, o29x1397, o29x1263,
   o29x1398, o29x1399, o29x1400, o29x1266, o29x1268, o29x1385, o29x1272, o29x1401, o29x1275,
   o29x1298, o29x1323, o29x1283, o29x1284, o29x1286, o29x1402, o29x1339, o29x1403, o29x1404]
    q29x1f0_part_0035 q29x1f0_part_0036 q29x1f0_part_0041 q29x1f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0044 : Tree := (.split [o29x1196, o29x1197, o29x1198,
    o29x1199, o29x1200, o29x1201, o29x1202,
    o29x1203, o29x1204, o29x1205, o29x1206, o29x1207, o29x1208, o29x1209, o29x1210, o29x1211,
    o29x1212, o29x1213, o29x1214, o29x1215, o29x1216, o29x1217, o29x1218, o29x1219, o29x1220,
    o29x1221, o29x1222, o29x1223, o29x1224, o29x1225, o29x1226, o29x1227, o29x1228, o29x1229,
    o29x1230, o29x1231, o29x1232, o29x1233, o29x1234, o29x1235, o29x1236, o29x1237, o29x1238,
    o29x1239, o29x1240, o29x1241] q29x1f0_part_0004 q29x1f0_part_0025 q29x1f0_part_0034
    q29x1f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0045 : Tree := (.leaf [o29x1301, o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0046 : Tree := (.leaf [o29x1301,o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0047 : Tree := (.leaf [o29x1301,o29x1461])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0048 : Tree := (.leaf [o29x1302,o29x1462])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0049 : Tree := (.split [o29x1376, o29x1377, o29x1206,
    o29x1457, o29x1458, o29x1459,
   o29x1358, o29x1360, o29x1224, o29x1460, o29x1369, o29x1371, o29x1236, o29x1404, o29x1239,
   o29x1394] q29x1f0_part_0045 q29x1f0_part_0046 q29x1f0_part_0047 q29x1f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0050 : Tree := (.leaf [o29x1224,o29x1460])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0052 : Tree := (.leaf [o29x1460,o29x1369])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0053 : Tree := (.leaf [o29x1465,o29x1371])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0054 : Tree := (.split
    [o29x1301,o29x1302,o29x1376,o29x1377,o29x1463,o29x1464] q29x1f0_part_0050 q29x1f0_part_0051
    q29x1f0_part_0052 q29x1f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0055 : Tree := (.leaf [o29x1470, o29x1224])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0056 : Tree := (.leaf [o29x1470])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0057 : Tree := (.leaf [o29x1470,o29x1239])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0058 : Tree := (.leaf [o29x1470,o29x1224])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0059 : Tree := (.split [o29x1301, o29x1377, o29x1466,
    o29x1464, o29x1207, o29x1358, o29x1467, o29x1460,
   o29x1369, o29x1468, o29x1339, o29x1469, o29x1394] q29x1f0_part_0055 q29x1f0_part_0056
    q29x1f0_part_0057 q29x1f0_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0060 : Tree := (.leaf [o29x1473, o29x1460])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0061 : Tree := (.leaf [o29x1473])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0062 : Tree := (.leaf [o29x1473,o29x1460])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0063 : Tree := (.leaf [o29x1473,o29x1236])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0064 : Tree := (.split [o29x1302, o29x1376, o29x1471,
    o29x1463, o29x1206, o29x1360, o29x1224, o29x1472,
   o29x1371, o29x1337, o29x1468, o29x1469, o29x1404] q29x1f0_part_0060 q29x1f0_part_0061
    q29x1f0_part_0062 q29x1f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0065 : Tree := (.split [o29x1450, o29x1196, o29x1451,
    o29x1197, o29x1452, o29x1349, o29x1350,
   o29x1453, o29x1454, o29x1252, o29x1203, o29x1254, o29x1205, o29x1347, o29x1312, o29x1455,
   o29x1314, o29x1363, o29x1456, o29x1216, o29x1218, o29x1364, o29x1321, o29x1326, o29x1328,
   o29x1366, o29x1331] q29x1f0_part_0049 q29x1f0_part_0054 q29x1f0_part_0059 q29x1f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0066 : Tree := (.leaf [o29x1484, o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0067 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0068 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0069 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0070 : Tree := (.split [o29x1450, o29x1301, o29x1302,
    o29x1196, o29x1376, o29x1197, o29x1377, o29x1349,
   o29x1350, o29x1474, o29x1475, o29x1476, o29x1477, o29x1466, o29x1478, o29x1471, o29x1479,
   o29x1480, o29x1481, o29x1482, o29x1483] q29x1f0_part_0066 q29x1f0_part_0067 q29x1f0_part_0068
    q29x1f0_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0071 : Tree := (.leaf [o29x1452, o29x1239])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0072 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0073 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0074 : Tree := (.leaf [o29x1452,o29x1499])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0075 : Tree := (.split [o29x1454, o29x1312, o29x1455,
    o29x1218, o29x1389, o29x1497, o29x1498, o29x1460,
   o29x1369, o29x1339] q29x1f0_part_0071 q29x1f0_part_0072 q29x1f0_part_0073 q29x1f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0076 : Tree := (.leaf [o29x1487,o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0077 : Tree := (.leaf [o29x1487,o29x1312])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0078 : Tree := (.leaf
    [o29x1454,o29x1463,o29x1498,o29x1460,o29x1369])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0079 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0080 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0081 : Tree := (.leaf [o29x1474,o29x1500,o29x1483])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0082 : Tree := (.split [o29x1302,o29x1312,o29x1455]
    q29x1f0_part_0078 q29x1f0_part_0079 q29x1f0_part_0080 q29x1f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0083 : Tree := (.split [o29x1450, o29x1301, o29x1196,
    o29x1197, o29x1377, o29x1349, o29x1350, o29x1341,
   o29x1470, o29x1476, o29x1477, o29x1252, o29x1488, o29x1466, o29x1478, o29x1489, o29x1464,
   o29x1207, o29x1480, o29x1490, o29x1491, o29x1492, o29x1493, o29x1494, o29x1495, o29x1496]
    q29x1f0_part_0075 q29x1f0_part_0076 q29x1f0_part_0077 q29x1f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0084 : Tree := (.leaf [o29x1451, o29x1236])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0085 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0086 : Tree := (.leaf [o29x1451,o29x1493])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0087 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0088 : Tree := (.split [o29x1453, o29x1314, o29x1456,
    o29x1216, o29x1399, o29x1509, o29x1465, o29x1500,
   o29x1371, o29x1337] q29x1f0_part_0084 q29x1f0_part_0085 q29x1f0_part_0086 q29x1f0_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0089 : Tree := (.leaf [o29x1486,o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0090 : Tree := (.leaf
    [o29x1453,o29x1464,o29x1465,o29x1500,o29x1371])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0091 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0092 : Tree := (.leaf [o29x1475,o29x1498,o29x1482])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0093 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0094 : Tree := (.split [o29x1301,o29x1314,o29x1456]
    q29x1f0_part_0090 q29x1f0_part_0091 q29x1f0_part_0092 q29x1f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0095 : Tree := (.leaf [o29x1486,o29x1314])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0096 : Tree := (.split [o29x1450, o29x1302, o29x1196,
    o29x1376, o29x1197, o29x1349, o29x1350, o29x1342,
   o29x1473, o29x1476, o29x1477, o29x1501, o29x1254, o29x1502, o29x1471, o29x1479, o29x1463,
   o29x1206, o29x1481, o29x1503, o29x1504, o29x1505, o29x1506, o29x1499, o29x1507, o29x1508]
    q29x1f0_part_0088 q29x1f0_part_0089 q29x1f0_part_0094 q29x1f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0097 : Tree := (.split [o29x1351, o29x1352, o29x1353,
    o29x1306, o29x1408, o29x1409, o29x1253, o29x1354,
   o29x1355, o29x1410, o29x1309, o29x1411, o29x1255, o29x1356, o29x1208, o29x1209, o29x1412,
   o29x1413, o29x1361, o29x1213, o29x1414, o29x1261, o29x1362, o29x1215, o29x1415, o29x1263,
   o29x1416, o29x1417, o29x1315, o29x1379, o29x1316, o29x1380, o29x1418, o29x1419, o29x1420,
   o29x1421, o29x1422, o29x1423, o29x1424, o29x1425, o29x1426, o29x1427, o29x1428, o29x1429,
   o29x1430, o29x1431, o29x1432, o29x1433, o29x1434, o29x1435, o29x1436, o29x1437, o29x1438,
   o29x1439, o29x1440, o29x1441, o29x1442, o29x1443, o29x1368, o29x1370, o29x1372, o29x1444,
   o29x1445, o29x1373, o29x1381, o29x1374, o29x1446, o29x1375, o29x1447, o29x1382, o29x1448,
   o29x1449] q29x1f0_part_0065 q29x1f0_part_0070 q29x1f0_part_0083 q29x1f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0098 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0099 : Tree := (.leaf [o29x1549,o29x1477,o29x1380])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0100 : Tree := (.leaf [o29x1550,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0101 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0102 : Tree := (.split [o29x1242, o29x1484, o29x1295,
    o29x1548, o29x1259, o29x1396] q29x1f0_part_0098 q29x1f0_part_0099 q29x1f0_part_0100
    q29x1f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0103 : Tree := (.leaf [o29x1242, o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0104 : Tree := (.leaf
    [o29x1350,o29x1489,o29x1567,o29x1312,o29x1568,o29x1366,o29x1370,o29x1372,o29x1381])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0105 : Tree := (.leaf
    [o29x1484,o29x1489,o29x1567,o29x1569,o29x1370])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0106 : Tree := (.leaf
    [o29x1242,o29x1350,o29x1312,o29x1366,o29x1381])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0107 : Tree := (.split [o29x1552, o29x1553, o29x1351,
    o29x1554, o29x1555, o29x1306, o29x1408, o29x1556,
   o29x1205, o29x1548, o29x1557, o29x1558, o29x1559, o29x1560, o29x1380, o29x1561, o29x1562,
   o29x1563, o29x1564, o29x1565, o29x1566] q29x1f0_part_0103 q29x1f0_part_0104 q29x1f0_part_0105
    q29x1f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0108 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0109 : Tree := (.leaf [o29x1489,o29x1556,o29x1571])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0110 : Tree := (.leaf [o29x1572,o29x1489,o29x1556,o29x1571])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0111 : Tree := (.leaf [o29x1242,o29x1564])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0112 : Tree := (.split [o29x1484, o29x1295, o29x1553,
    o29x1549, o29x1477, o29x1555, o29x1557, o29x1567,
   o29x1559, o29x1380, o29x1569, o29x1570] q29x1f0_part_0108 q29x1f0_part_0109 q29x1f0_part_0110
    q29x1f0_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0113 : Tree := (.leaf [o29x1243, o29x1484,
   o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0114 : Tree := (.leaf
    [o29x1552,o29x1350,o29x1351,o29x1555,o29x1355,o29x1558,o29x1380,o29x1577])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0115 : Tree := (.leaf [o29x1484,o29x1295,o29x1380,o29x1564])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0116 : Tree := (.leaf
    [o29x1243,o29x1350,o29x1578,o29x1317,o29x1384])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0117 : Tree := (.split [o29x1242, o29x1306, o29x1309,
    o29x1205, o29x1548, o29x1208, o29x1312, o29x1214,
   o29x1573, o29x1574, o29x1330, o29x1563, o29x1575, o29x1576] q29x1f0_part_0113 q29x1f0_part_0114
    q29x1f0_part_0115 q29x1f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0118 : Tree := (.split [o29x1303, o29x1529, o29x1198,
    o29x1199, o29x1530, o29x1200, o29x1531, o29x1252,
   o29x1532, o29x1533, o29x1258, o29x1207, o29x1534, o29x1210, o29x1212, o29x1213, o29x1311,
   o29x1261, o29x1535, o29x1346, o29x1387, o29x1218, o29x1536, o29x1497, o29x1390, o29x1537,
   o29x1538, o29x1383, o29x1539, o29x1318, o29x1271, o29x1299, o29x1540, o29x1224, o29x1541,
   o29x1542, o29x1543, o29x1544, o29x1434, o29x1289, o29x1335, o29x1545, o29x1546, o29x1547,
   o29x1337, o29x1449] q29x1f0_part_0102 q29x1f0_part_0107 q29x1f0_part_0112 q29x1f0_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0119 : Tree := (.leaf [o29x1549, o29x1312, o29x1536])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0120 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0121 : Tree := (.leaf [o29x1591,o29x1549,o29x1536,o29x1592])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0122 : Tree := (.leaf [o29x1309,o29x1593,o29x1312])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0123 : Tree := (.split [o29x1199, o29x1306, o29x1205,
    o29x1533, o29x1589, o29x1558, o29x1262, o29x1346, o29x1218,
   o29x1541, o29x1544, o29x1590, o29x1434] q29x1f0_part_0119 q29x1f0_part_0120 q29x1f0_part_0121
    q29x1f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0124 : Tree := (.leaf [o29x1487,o29x1591,o29x1590,o29x1434])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0125 : Tree := (.leaf [o29x1487,o29x1591,o29x1569,o29x1590])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0126 : Tree := (.leaf [o29x1199,
   o29x1390, o29x1590])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0127 : Tree := (.leaf [o29x1487,o29x1590])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0128 : Tree := (.leaf [o29x1487,o29x1590])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0129 : Tree := (.leaf [o29x1199])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0130 : Tree := (.split [o29x1594, o29x1352, o29x1477,
    o29x1478, o29x1309, o29x1464, o29x1589, o29x1595,
   o29x1414, o29x1593, o29x1312, o29x1455, o29x1218, o29x1434, o29x1596] q29x1f0_part_0126
    q29x1f0_part_0127 q29x1f0_part_0128 q29x1f0_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0131 : Tree := (.split [o29x1579, o29x1350, o29x1580,
    o29x1529, o29x1470, o29x1351, o29x1353, o29x1252,
   o29x1408, o29x1581, o29x1355, o29x1489, o29x1255, o29x1556, o29x1207, o29x1582, o29x1412,
   o29x1583, o29x1213, o29x1261, o29x1362, o29x1573, o29x1584, o29x1559, o29x1585, o29x1586,
   o29x1587, o29x1436, o29x1438, o29x1562, o29x1494, o29x1381, o29x1588, o29x1449] q29x1f0_part_0123
    q29x1f0_part_0124 q29x1f0_part_0125 q29x1f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0132 : Tree := (.leaf [o29x1218, o29x1570])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0133 : Tree := (.leaf [o29x1370,o29x1605,o29x1566])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0134 : Tree := (.leaf [o29x1606,o29x1605])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0135 : Tree := (.leaf [o29x1218,o29x1434])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0136 : Tree := (.split [o29x1303, o29x1572, o29x1199,
    o29x1569] q29x1f0_part_0132 q29x1f0_part_0133 q29x1f0_part_0134 q29x1f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0137 : Tree := (.leaf [o29x1487,o29x1569])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0139 : Tree := (.leaf [o29x1487])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0140 : Tree := (.leaf [o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0142 : Tree := (.split
    [o29x1572,o29x1607,o29x1606,o29x1584,o29x1608,o29x1569,o29x1370,o29x1605] q29x1f0_part_0138
    q29x1f0_part_0139 q29x1f0_part_0140 q29x1f0_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0143 : Tree := (.leaf [o29x1303,o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0144 : Tree := (.leaf [o29x1579,o29x1353,o29x1607,o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0145 : Tree := (.leaf [o29x1607,o29x1605])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0146 : Tree := (.leaf [o29x1353,o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0147 : Tree := (.split
    [o29x1350,o29x1199,o29x1589,o29x1569,o29x1434,o29x1370] q29x1f0_part_0143 q29x1f0_part_0144
    q29x1f0_part_0145 q29x1f0_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0148 : Tree := (.split [o29x1484, o29x1552, o29x1553,
    o29x1549, o29x1580, o29x1529, o29x1477, o29x1198,
   o29x1530, o29x1554, o29x1531, o29x1555, o29x1597, o29x1532, o29x1489, o29x1556, o29x1533,
   o29x1207, o29x1598, o29x1557, o29x1534, o29x1599, o29x1412, o29x1567, o29x1571, o29x1346,
   o29x1600, o29x1536, o29x1559, o29x1538, o29x1380, o29x1601, o29x1541, o29x1586, o29x1602,
   o29x1544, o29x1603, o29x1335, o29x1604] q29x1f0_part_0136 q29x1f0_part_0137 q29x1f0_part_0142
    q29x1f0_part_0147)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0149 : Tree := (.leaf [o29x1302, o29x1303, o29x1272,
    o29x1545])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0150 : Tree := (.leaf [o29x1352, o29x1555, o29x1466,
    o29x1556, o29x1361, o29x1615, o29x1497, o29x1272,
   o29x1545, o29x1381])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0151 : Tree := (.leaf
    [o29x1303,o29x1529,o29x1530,o29x1555,o29x1497,o29x1577,o29x1545,o29x1381,o29x1576])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0152 : Tree := (.leaf
    [o29x1302,o29x1555,o29x1359,o29x1361,o29x1272,o29x1616])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0153 : Tree := (.split [o29x1242,
   o29x1198, o29x1531, o29x1611, o29x1343, o29x1211, o29x1214, o29x1612, o29x1346, o29x1536,
   o29x1390, o29x1383, o29x1542, o29x1543, o29x1329, o29x1289, o29x1443, o29x1564, o29x1613,
   o29x1614] q29x1f0_part_0149 q29x1f0_part_0150 q29x1f0_part_0151 q29x1f0_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0154 : Tree := (.leaf [o29x1583, o29x1390])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0155 : Tree := (.leaf [o29x1410,o29x1464,o29x1583,o29x1420])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0156 : Tree := (.leaf [o29x1464,o29x1583,o29x1390])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0157 : Tree := (.leaf [o29x1452,o29x1420])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0158 : Tree := (.split [o29x1579, o29x1352, o29x1476,
    o29x1353, o29x1408, o29x1466, o29x1354, o29x1414,
   o29x1362, o29x1381, o29x1613] q29x1f0_part_0154 q29x1f0_part_0155 q29x1f0_part_0156
    q29x1f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0159 : Tree := (.leaf [o29x1242, o29x1552, o29x1303,
   o29x1530, o29x1361])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0160 : Tree := (.leaf [o29x1579,o29x1362])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0161 : Tree := (.leaf
    [o29x1242,o29x1552,o29x1553,o29x1303,o29x1580])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0162 : Tree := (.leaf
    [o29x1242,o29x1362,o29x1568,o29x1272,o29x1619,o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0163 : Tree := (.split [o29x1529, o29x1198, o29x1555,
    o29x1353, o29x1408, o29x1258, o29x1534, o29x1412,
   o29x1617, o29x1211, o29x1583, o29x1535, o29x1346, o29x1536, o29x1559, o29x1497, o29x1390,
   o29x1560, o29x1383, o29x1618, o29x1577, o29x1540, o29x1542, o29x1284, o29x1543, o29x1443,
   o29x1564, o29x1370, o29x1545, o29x1381, o29x1588] q29x1f0_part_0159 q29x1f0_part_0160
    q29x1f0_part_0161 q29x1f0_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0164 : Tree := (.leaf [o29x1242, o29x1302,
   o29x1289, o29x1564, o29x1614])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0165 : Tree := (.leaf [o29x1579,o29x1452,o29x1613])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0166 : Tree := (.leaf [o29x1198, o29x1611, o29x1556,
    o29x1534, o29x1617, o29x1622, o29x1540, o29x1542,
   o29x1289, o29x1564, o29x1382, o29x1613, o29x1614])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0167 : Tree := (.leaf [o29x1302,o29x1623,o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0168 : Tree := (.split [o29x1352, o29x1555, o29x1353,
    o29x1408, o29x1354, o29x1254, o29x1359, o29x1361,
   o29x1347, o29x1214, o29x1615, o29x1390, o29x1379, o29x1272, o29x1224, o29x1421, o29x1620,
   o29x1226, o29x1621, o29x1443, o29x1370, o29x1381, o29x1375] q29x1f0_part_0164 q29x1f0_part_0165
    q29x1f0_part_0166 q29x1f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0169 : Tree := (.split [o29x1197, o29x1350, o29x1351,
    o29x1199, o29x1200, o29x1252, o29x1306, o29x1355,
   o29x1309, o29x1205, o29x1207, o29x1413, o29x1212, o29x1213, o29x1311, o29x1261, o29x1312,
   o29x1313, o29x1573, o29x1218, o29x1315, o29x1316, o29x1380, o29x1318, o29x1384, o29x1319,
   o29x1364, o29x1541, o29x1610, o29x1325, o29x1587, o29x1366, o29x1562, o29x1563, o29x1335,
   o29x1368, o29x1234, o29x1372, o29x1337, o29x1374, o29x1566, o29x1449] q29x1f0_part_0153
    q29x1f0_part_0158 q29x1f0_part_0163 q29x1f0_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0170 : Tree := (.split [o29x1301, o29x1196, o29x1377,
    o29x1349, o29x1341, o29x1454, o29x1202, o29x1253,
   o29x1411, o29x1310, o29x1356, o29x1209, o29x1510, o29x1458, o29x1511, o29x1357, o29x1358,
   o29x1512, o29x1513, o29x1348, o29x1314, o29x1363, o29x1456, o29x1490, o29x1389, o29x1461,
   o29x1219, o29x1514, o29x1267, o29x1515, o29x1516, o29x1391, o29x1517, o29x1274, o29x1279,
   o29x1498, o29x1321, o29x1518, o29x1422, o29x1519, o29x1324, o29x1326, o29x1429, o29x1520,
   o29x1521, o29x1460, o29x1328, o29x1522, o29x1435, o29x1523, o29x1332, o29x1524, o29x1369,
   o29x1525, o29x1526, o29x1338, o29x1373, o29x1527, o29x1339, o29x1528, o29x1239, o29x1394]
    q29x1f0_part_0118 q29x1f0_part_0131 q29x1f0_part_0148 q29x1f0_part_0169)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0171 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0172 : Tree := (.leaf [o29x1659,o29x1476,o29x1379])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0173 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0174 : Tree := (.leaf [o29x1660,o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0175 : Tree := (.split [o29x1243, o29x1294, o29x1485,
    o29x1658, o29x1258, o29x1407] q29x1f0_part_0171 q29x1f0_part_0172 q29x1f0_part_0173
    q29x1f0_part_0174)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0176 : Tree := (.leaf [o29x1243, o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0177 : Tree := (.leaf
    [o29x1349,o29x1501,o29x1677,o29x1314,o29x1678,o29x1364,o29x1368,o29x1374,o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0178 : Tree := (.leaf
    [o29x1243,o29x1349,o29x1314,o29x1364,o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0179 : Tree := (.leaf
    [o29x1485,o29x1501,o29x1677,o29x1679,o29x1368])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0180 : Tree := (.split [o29x1662, o29x1663, o29x1352,
    o29x1664, o29x1665, o29x1666, o29x1203, o29x1410,
   o29x1309, o29x1658, o29x1667, o29x1668, o29x1669, o29x1379, o29x1670, o29x1671, o29x1672,
   o29x1673, o29x1674, o29x1675, o29x1676] q29x1f0_part_0176 q29x1f0_part_0177 q29x1f0_part_0178
    q29x1f0_part_0179)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0181 : Tree := (.leaf [o29x1242, o29x1294,
   o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0182 : Tree := (.leaf
    [o29x1662,o29x1349,o29x1352,o29x1665,o29x1353,o29x1668,o29x1379,o29x1684])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0183 : Tree := (.leaf
    [o29x1242,o29x1349,o29x1386,o29x1685,o29x1319])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0184 : Tree := (.leaf [o29x1294,o29x1485,o29x1379,o29x1674])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0185 : Tree := (.split [o29x1243, o29x1306, o29x1203,
    o29x1309, o29x1658, o29x1209, o29x1212, o29x1680,
   o29x1314, o29x1325, o29x1672, o29x1681, o29x1682, o29x1683] q29x1f0_part_0181 q29x1f0_part_0182
    q29x1f0_part_0183 q29x1f0_part_0184)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0186 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0187 : Tree := (.leaf [o29x1501,o29x1666,o29x1687])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0188 : Tree := (.leaf [o29x1243,o29x1674])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0189 : Tree := (.leaf [o29x1688,o29x1501,o29x1666,o29x1687])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0190 : Tree := (.split [o29x1294, o29x1485, o29x1663,
    o29x1659, o29x1476, o29x1665, o29x1677, o29x1667,
   o29x1669, o29x1379, o29x1679, o29x1686] q29x1f0_part_0186 q29x1f0_part_0187 q29x1f0_part_0188
    q29x1f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0191 : Tree := (.split [o29x1304, o29x1642, o29x1198,
    o29x1199, o29x1406, o29x1201, o29x1643, o29x1644,
   o29x1254, o29x1645, o29x1206, o29x1259, o29x1646, o29x1211, o29x1647, o29x1345, o29x1397,
   o29x1214, o29x1215, o29x1313, o29x1263, o29x1216, o29x1648, o29x1400, o29x1509, o29x1649,
   o29x1650, o29x1266, o29x1385, o29x1651, o29x1320, o29x1298, o29x1223, o29x1425, o29x1284,
   o29x1652, o29x1229, o29x1653, o29x1654, o29x1655, o29x1656, o29x1233, o29x1336, o29x1657,
   o29x1339, o29x1448] q29x1f0_part_0175 q29x1f0_part_0180 q29x1f0_part_0185 q29x1f0_part_0190)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0192 : Tree := (.leaf [o29x1659, o29x1314, o29x1648])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0193 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0194 : Tree := (.leaf [o29x1306,o29x1314,o29x1701])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0195 : Tree := (.leaf [o29x1702,o29x1659,o29x1648,o29x1703])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0196 : Tree := (.split [o29x1198, o29x1203, o29x1644,
    o29x1309, o29x1697, o29x1260, o29x1345, o29x1668, o29x1216,
   o29x1698, o29x1425, o29x1699, o29x1700] q29x1f0_part_0192 q29x1f0_part_0193 q29x1f0_part_0194
    q29x1f0_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0197 : Tree := (.leaf [o29x1486,o29x1702,o29x1425,o29x1699])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0198 : Tree := (.leaf [o29x1198, o29x1400,
   o29x1699])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0199 : Tree := (.leaf [o29x1486,o29x1699])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0200 : Tree := (.leaf [o29x1198])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0201 : Tree := (.leaf [o29x1486,o29x1699])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0202 : Tree := (.split [o29x1351, o29x1476, o29x1306,
    o29x1479, o29x1463, o29x1704, o29x1697, o29x1260,
   o29x1415, o29x1314, o29x1456, o29x1216, o29x1425, o29x1705] q29x1f0_part_0198 q29x1f0_part_0199
    q29x1f0_part_0200 q29x1f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0203 : Tree := (.leaf [o29x1486,o29x1702,o29x1679,o29x1699])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0204 : Tree := (.split [o29x1450, o29x1349, o29x1689,
    o29x1473, o29x1642, o29x1352, o29x1353, o29x1501,
   o29x1253, o29x1666, o29x1254, o29x1355, o29x1410, o29x1690, o29x1206, o29x1691, o29x1413,
   o29x1361, o29x1680, o29x1692, o29x1215, o29x1263, o29x1693, o29x1669, o29x1421, o29x1426,
   o29x1671, o29x1506, o29x1694, o29x1695, o29x1472, o29x1382, o29x1696, o29x1448] q29x1f0_part_0196
    q29x1f0_part_0197 q29x1f0_part_0202 q29x1f0_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0205 : Tree := (.leaf [o29x1301, o29x1304, o29x1267,
    o29x1711])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0206 : Tree := (.leaf [o29x1351, o29x1665, o29x1666,
    o29x1471, o29x1362, o29x1712, o29x1509, o29x1267,
   o29x1656, o29x1382])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0207 : Tree := (.leaf
    [o29x1301,o29x1665,o29x1357,o29x1362,o29x1267,o29x1711])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0208 : Tree := (.leaf
    [o29x1304,o29x1642,o29x1406,o29x1665,o29x1509,o29x1684,o29x1711,o29x1382,o29x1683])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0209 : Tree := (.split [o29x1243,
   o29x1199, o29x1643, o29x1707, o29x1344, o29x1210, o29x1212, o29x1708, o29x1345, o29x1648,
   o29x1400, o29x1385, o29x1322, o29x1284, o29x1428, o29x1654, o29x1655, o29x1674, o29x1709,
   o29x1710] q29x1f0_part_0205 q29x1f0_part_0206 q29x1f0_part_0207 q29x1f0_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0210 : Tree := (.leaf [o29x1692, o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0211 : Tree := (.leaf [o29x1408,o29x1463,o29x1692,o29x1435])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0212 : Tree := (.leaf [o29x1451,o29x1435])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0213 : Tree := (.leaf [o29x1463,o29x1692,o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0214 : Tree := (.split [o29x1450, o29x1351, o29x1477,
    o29x1707, o29x1355, o29x1410, o29x1471, o29x1356,
   o29x1361, o29x1415, o29x1709, o29x1382] q29x1f0_part_0210 q29x1f0_part_0211 q29x1f0_part_0212
    q29x1f0_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0215 : Tree := (.leaf [o29x1243, o29x1301,
   o29x1284, o29x1674, o29x1710])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0216 : Tree := (.leaf [o29x1450,o29x1451,o29x1709])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0217 : Tree := (.leaf [o29x1301,o29x1715,o29x1381])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0218 : Tree := (.leaf [o29x1199, o29x1666, o29x1707,
    o29x1716, o29x1646, o29x1717, o29x1284, o29x1652,
   o29x1654, o29x1674, o29x1709, o29x1381, o29x1710])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0219 : Tree := (.split [o29x1351, o29x1665, o29x1252,
    o29x1355, o29x1410, o29x1356, o29x1357, o29x1212,
   o29x1362, o29x1363, o29x1712, o29x1400, o29x1380, o29x1267, o29x1713, o29x1428, o29x1229,
   o29x1436, o29x1714, o29x1231, o29x1368, o29x1373, o29x1382] q29x1f0_part_0215 q29x1f0_part_0216
    q29x1f0_part_0217 q29x1f0_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0220 : Tree := (.leaf [o29x1243, o29x1662, o29x1304,
   o29x1406, o29x1668])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0221 : Tree := (.leaf [o29x1450,o29x1361])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0222 : Tree := (.leaf
    [o29x1243,o29x1361,o29x1678,o29x1719,o29x1267,o29x1381])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0223 : Tree := (.leaf
    [o29x1243,o29x1662,o29x1663,o29x1304,o29x1689])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0224 : Tree := (.split [o29x1642, o29x1199, o29x1665,
    o29x1355, o29x1410, o29x1259, o29x1716, o29x1210,
   o29x1646, o29x1413, o29x1647, o29x1345, o29x1692, o29x1669, o29x1648, o29x1400, o29x1509,
   o29x1670, o29x1718, o29x1385, o29x1684, o29x1428, o29x1652, o29x1289, o29x1654, o29x1655,
   o29x1674, o29x1368, o29x1656, o29x1382, o29x1696] q29x1f0_part_0220 q29x1f0_part_0221
    q29x1f0_part_0222 q29x1f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0225 : Tree := (.split [o29x1196, o29x1349, o29x1352,
    o29x1198, o29x1201, o29x1353, o29x1306, o29x1203,
   o29x1254, o29x1309, o29x1206, o29x1412, o29x1311, o29x1680, o29x1214, o29x1215, o29x1313,
   o29x1314, o29x1263, o29x1216, o29x1315, o29x1379, o29x1316, o29x1386, o29x1317, o29x1320,
   o29x1364, o29x1671, o29x1672, o29x1366, o29x1700, o29x1706, o29x1330, o29x1472, o29x1232,
   o29x1336, o29x1370, o29x1372, o29x1374, o29x1339, o29x1676, o29x1448] q29x1f0_part_0209
    q29x1f0_part_0214 q29x1f0_part_0219 q29x1f0_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0226 : Tree := (.leaf [o29x1216, o29x1686])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0227 : Tree := (.leaf [o29x1368,o29x1727,o29x1676])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0228 : Tree := (.leaf [o29x1216,o29x1425])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0229 : Tree := (.leaf [o29x1728,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0230 : Tree := (.split [o29x1304, o29x1688, o29x1198,
    o29x1679] q29x1f0_part_0226 q29x1f0_part_0227 q29x1f0_part_0228 q29x1f0_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0231 : Tree := (.leaf [o29x1486,o29x1679])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0232 : Tree := (.leaf [o29x1304,o29x1216])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0233 : Tree := (.leaf [o29x1450,o29x1355,o29x1729,o29x1216])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0234 : Tree := (.leaf [o29x1355,o29x1216])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0235 : Tree := (.leaf [o29x1729,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0236 : Tree := (.split
    [o29x1349,o29x1198,o29x1697,o29x1679,o29x1425,o29x1368] q29x1f0_part_0232 q29x1f0_part_0233
    q29x1f0_part_0234 q29x1f0_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0238 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0240 : Tree := (.leaf [o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0241 : Tree := (.split
    [o29x1688,o29x1729,o29x1728,o29x1693,o29x1730,o29x1679,o29x1368,o29x1727] q29x1f0_part_0237
    q29x1f0_part_0238 q29x1f0_part_0239 q29x1f0_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0242 : Tree := (.split [o29x1485, o29x1662, o29x1663,
    o29x1659, o29x1689, o29x1642, o29x1476, o29x1199,
   o29x1406, o29x1664, o29x1643, o29x1665, o29x1720, o29x1501, o29x1666, o29x1644, o29x1645,
   o29x1206, o29x1721, o29x1687, o29x1677, o29x1667, o29x1646, o29x1211, o29x1413, o29x1345,
   o29x1722, o29x1669, o29x1648, o29x1723, o29x1379, o29x1724, o29x1698, o29x1725, o29x1700,
   o29x1695, o29x1726, o29x1336, o29x1527] q29x1f0_part_0230 q29x1f0_part_0231 q29x1f0_part_0236
    q29x1f0_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0243 : Tree := (.split [o29x1302, o29x1376, o29x1197,
    o29x1350, o29x1342, o29x1453, o29x1409, o29x1307,
   o29x1354, o29x1204, o29x1255, o29x1208, o29x1624, o29x1459, o29x1625, o29x1626, o29x1627,
   o29x1359, o29x1360, o29x1347, o29x1312, o29x1455, o29x1378, o29x1503, o29x1399, o29x1462,
   o29x1217, o29x1628, o29x1268, o29x1629, o29x1272, o29x1630, o29x1401, o29x1631, o29x1276,
   o29x1632, o29x1465, o29x1321, o29x1420, o29x1633, o29x1634, o29x1327, o29x1635, o29x1500,
   o29x1328, o29x1636, o29x1437, o29x1331, o29x1334, o29x1637, o29x1440, o29x1638, o29x1639,
   o29x1640, o29x1371, o29x1337, o29x1375, o29x1340, o29x1604, o29x1236, o29x1641, o29x1404]
    q29x1f0_part_0191 q29x1f0_part_0204 q29x1f0_part_0225 q29x1f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x1f0_part_0244 : Tree := (.split [] q29x1f0_part_0044 q29x1f0_part_0097
    q29x1f0_part_0170 q29x1f0_part_0243)

/-- Generated certificate tree. -/
noncomputable def q29x1f0 : Tree := q29x1f0_part_0244
theorem okq29x1f0 : (covered 29 dirs29 (0, 4, 4) (1, 0, 0) (0, 1, 1) q29x1f0 |||
  (sunMask% [
      "10002z20/8z75/2z13/4z89/11042z14/821z18/84z21/8z122/2z505/c02z12/1408204000008",
      "z163/23048z21/3048z12/402001z211/1008004z717/4z10/1z80/400004z16/2z159/8z47/c0",
      "3z13/8060000cz30/1z70/21008z13/24020000201000000001z90/804z15/2z151/44281z23/1",
      "0a04z14/201z16/8z261/42800000000400az30/40d000000000a4z11/800084z37/84004z12/1",
      "z23/a060000000080000001z16/40508z45/250az22/8000000010800001z42/11000201z25/8z",
      "99/800100001z56/1014008z21/5803z35/100200000010004z53/101z16/4008z18/300000008",
      "100088z54/401z30/2z80/900400000002z16/4z39/100160140012814z21/4805z12/12014z18",
      "/1a0500005028814000028z11/4z37/1z82/4z101/1z156/1z664/8z311/8z250/8z669/4z119/",
      "1z67/402z14/8z20/22001z23/8004z21/1z46/4z39/1z54/2z12/1z203/20400000002z98/400",
      "0000008z125/804z75/1408204000008z318/2z42/1z19/8z279/4z80/82z13/8z310/4z14/2z2",
      "7/2z64/40020004z178/4z33/4z22/4z15/180002z20/20000800001z61/4z12/20008z60/2402",
      "0000201000000001z28/1z13/1z157/4z357/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
