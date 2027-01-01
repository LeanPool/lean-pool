/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x1f1` for the tripleq23x1face1 case. -/
noncomputable def q23x1f1_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0001 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0002 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0003 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0004 : Tree := (.split [] q23x1f1_part_0000 q23x1f1_part_0001
    q23x1f1_part_0002 q23x1f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0005 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0006 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0007 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0008 : Tree := (.split [o23x1113, o23x1103, o23x1328,
    o23x1258,
    o23x1329, o23x1259, o23x999, o23x1405, o23x1001, o23x1003, o23x1004, o23x1406, o23x1407,
    o23x1408, o23x1118, o23x1319, o23x1409, o23x1410, o23x1248, o23x1110, o23x1411, o23x1412,
    o23x1413, o23x1414, o23x1415, o23x1416, o23x1417, o23x1418, o23x1419, o23x1420, o23x1421,
    o23x1422, o23x1423, o23x1424, o23x1327, o23x1257, o23x1425, o23x1426, o23x1427, o23x1428,
    o23x1429] q23x1f1_part_0004 q23x1f1_part_0005 q23x1f1_part_0006 q23x1f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0009 : Tree := (.leaf [o23x1328,
   o23x1409, o23x1410])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0010 : Tree := (.leaf [o23x1468,o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0011 : Tree := (.leaf [o23x1328,o23x1409])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0012 : Tree := (.leaf [o23x1258,o23x1410])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0013 : Tree := (.split [o23x1113, o23x1103, o23x999,
    o23x1004, o23x1462, o23x1463, o23x1413,
   o23x1464, o23x1465, o23x1414, o23x1466, o23x1420, o23x1421, o23x1467] q23x1f1_part_0009
    q23x1f1_part_0010 q23x1f1_part_0011 q23x1f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0014 : Tree := (.leaf [o23x1113, o23x1103, o23x999,
    o23x1004])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0015 : Tree := (.leaf
    [o23x1486,o23x1487,o23x1364,o23x1294,o23x1351,o23x1287])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0016 : Tree := (.leaf
    [o23x1113,o23x1103,o23x1486,o23x1294,o23x1004,o23x1468])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0017 : Tree := (.leaf
    [o23x1113,o23x1103,o23x1487,o23x999,o23x1364,o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0018 : Tree := (.split [o23x1470, o23x1471, o23x1472,
    o23x1473, o23x1464, o23x1465, o23x1474, o23x1475,
   o23x1476, o23x1477, o23x1478, o23x1479, o23x1480, o23x1481, o23x1482, o23x1483, o23x1484,
   o23x1485] q23x1f1_part_0014 q23x1f1_part_0015 q23x1f1_part_0016 q23x1f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0019 : Tree := (.leaf [o23x1463, o23x1414, o23x1257])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0021 : Tree := (.leaf [o23x1414,o23x1257])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0022 : Tree := (.leaf [o23x1463,o23x1414,o23x1257])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0023 : Tree := (.split [o23x1113, o23x1103, o23x1486,
    o23x999, o23x1294, o23x1004, o23x1468, o23x1471,
   o23x1472, o23x1488] q23x1f1_part_0019 q23x1f1_part_0020 q23x1f1_part_0021 q23x1f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0024 : Tree := (.leaf [o23x1462, o23x1413, o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0026 : Tree := (.leaf [o23x1462,o23x1413,o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0027 : Tree := (.leaf [o23x1413,o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0028 : Tree := (.split [o23x1113, o23x1103, o23x1487,
    o23x999, o23x1364, o23x1004, o23x1469, o23x1470,
   o23x1473, o23x1489] q23x1f1_part_0024 q23x1f1_part_0025 q23x1f1_part_0026 q23x1f1_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0029 : Tree := (.split [o23x1430, o23x1431, o23x1432,
    o23x1433, o23x1434, o23x1435, o23x1436, o23x1437,
   o23x1438, o23x1439, o23x1440, o23x1441, o23x1442, o23x1443, o23x1411, o23x1412, o23x1444,
   o23x1445, o23x1446, o23x1447, o23x1448, o23x1449, o23x1450, o23x1451, o23x1452, o23x1453,
   o23x1418, o23x1423, o23x1454, o23x1455, o23x1456, o23x1457, o23x1458, o23x1459, o23x1460,
   o23x1461] q23x1f1_part_0013 q23x1f1_part_0018 q23x1f1_part_0023 q23x1f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0030 : Tree := (.leaf [o23x1258])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0031 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0032 : Tree := (.leaf [o23x1494,o23x1495,o23x1496])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0033 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0034 : Tree := (.split [o23x993, o23x1492, o23x1416,
    o23x1493] q23x1f1_part_0030 q23x1f1_part_0031 q23x1f1_part_0032 q23x1f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0035 : Tree := (.leaf [o23x993,o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0036 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0037 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0038 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0039 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0040 : Tree := (.split
    [o23x993,o23x1492,o23x1494,o23x1495,o23x1493,o23x1496] q23x1f1_part_0036 q23x1f1_part_0037
    q23x1f1_part_0038 q23x1f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0041 : Tree := (.leaf
    [o23x1431,o23x1328,o23x1001,o23x1009,o23x1413])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0042 : Tree := (.split [o23x1113, o23x1103, o23x1430,
    o23x1490, o23x1259, o23x1405, o23x1432, o23x1004,
   o23x1406, o23x1434, o23x1407, o23x1468, o23x1408, o23x1437, o23x1462, o23x1409, o23x1411,
   o23x1491, o23x1465, o23x1414, o23x1264, o23x1451, o23x1418, o23x1420, o23x1327, o23x1428,
   o23x1429] q23x1f1_part_0034 q23x1f1_part_0035 q23x1f1_part_0040 q23x1f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0043 : Tree := (.leaf [o23x1328])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0044 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0045 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0046 : Tree := (.leaf [o23x1500,o23x1501,o23x1502])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0047 : Tree := (.split [o23x994, o23x1490, o23x1499,
    o23x1415] q23x1f1_part_0043 q23x1f1_part_0044 q23x1f1_part_0045 q23x1f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0048 : Tree := (.leaf [o23x994,o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0049 : Tree := (.leaf
    [o23x1430,o23x1258,o23x1003,o23x1010,o23x1414])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0050 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0051 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0052 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0053 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0054 : Tree := (.split
    [o23x994,o23x1490,o23x1500,o23x1501,o23x1499,o23x1502] q23x1f1_part_0050 q23x1f1_part_0051
    q23x1f1_part_0052 q23x1f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0055 : Tree := (.split [o23x1113, o23x1103, o23x1431,
    o23x1492, o23x1329, o23x999, o23x1405, o23x1433,
   o23x1406, o23x1407, o23x1408, o23x1469, o23x1435, o23x1410, o23x1463, o23x1443, o23x1412,
   o23x1413, o23x1464, o23x1498, o23x1334, o23x1448, o23x1421, o23x1423, o23x1257, o23x1426,
   o23x1427] q23x1f1_part_0047 q23x1f1_part_0048 q23x1f1_part_0049 q23x1f1_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0056 : Tree := (.split [o23x1367, o23x1368, o23x1369,
    o23x1370, o23x1371, o23x1372, o23x1373,
    o23x1374, o23x1375, o23x1376, o23x1377, o23x1378, o23x1379, o23x1380, o23x1381, o23x1382,
    o23x1383, o23x1384, o23x1385, o23x1386, o23x1387, o23x1388, o23x1389, o23x1390, o23x1391,
    o23x1392, o23x1393, o23x1394, o23x1395, o23x1396, o23x1397, o23x1398, o23x1399, o23x1400,
    o23x1401, o23x1402, o23x1403, o23x1404] q23x1f1_part_0008 q23x1f1_part_0029 q23x1f1_part_0042
    q23x1f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0057 : Tree := (.leaf [o23x1430, o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0058 : Tree := (.leaf [o23x1430,o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0059 : Tree := (.leaf [o23x1430,o23x1471,o23x1564,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0060 : Tree := (.leaf [o23x1431,o23x1470,o23x1566,o23x1567])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0061 : Tree := (.split [o23x1486,
   o23x1487, o23x1364, o23x1294, o23x1554, o23x1555, o23x1556, o23x1557, o23x1558, o23x1559,
   o23x1560, o23x1561, o23x1562, o23x1563] q23x1f1_part_0057 q23x1f1_part_0058 q23x1f1_part_0059
    q23x1f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0062 : Tree := (.leaf [o23x1430, o23x1431, o23x1486,
    o23x1487, o23x1364, o23x1294, o23x1556, o23x1557,
   o23x1562, o23x1563])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0063 : Tree := (.leaf [o23x1468, o23x1471, o23x1557,
    o23x1563])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0064 : Tree := (.leaf
    [o23x1468,o23x1557,o23x1569,o23x1477,o23x1570,o23x1563])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0065 : Tree := (.leaf [o23x1468,o23x1471,o23x1569,o23x1480])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0066 : Tree := (.leaf
    [o23x1487,o23x1557,o23x1564,o23x1569,o23x1563])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0067 : Tree := (.split [o23x1430, o23x1486, o23x1364,
    o23x1294, o23x1407, o23x1554, o23x1555, o23x1568,
   o23x1562, o23x1565] q23x1f1_part_0063 q23x1f1_part_0064 q23x1f1_part_0065 q23x1f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0068 : Tree := (.leaf [o23x1469, o23x1470, o23x1556,
    o23x1562])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0069 : Tree := (.leaf
    [o23x1469,o23x1556,o23x1572,o23x1476,o23x1573,o23x1562])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0070 : Tree := (.leaf
    [o23x1486,o23x1556,o23x1572,o23x1566,o23x1562])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0071 : Tree := (.leaf [o23x1469,o23x1470,o23x1572,o23x1482])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0072 : Tree := (.split [o23x1431, o23x1487, o23x1364,
    o23x1294, o23x1554, o23x1555, o23x1408, o23x1571,
   o23x1567, o23x1563] q23x1f1_part_0068 q23x1f1_part_0069 q23x1f1_part_0070 q23x1f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0073 : Tree := (.split [o23x1191,
   o23x1367, o23x1538, o23x1368, o23x1539, o23x1434, o23x1435, o23x1437, o23x1438, o23x1441,
   o23x1443, o23x1540, o23x1541, o23x1446, o23x1474, o23x1447, o23x1475, o23x1542, o23x1543,
   o23x1449, o23x1450, o23x1544, o23x1545, o23x1546, o23x1547, o23x1548, o23x1549, o23x1478,
   o23x1479, o23x1550, o23x1551, o23x1552, o23x1481, o23x1483, o23x1553] q23x1f1_part_0061
    q23x1f1_part_0062 q23x1f1_part_0067 q23x1f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0074 : Tree := (.leaf [o23x1503, o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0075 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0076 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0077 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0078 : Tree := (.split [o23x1191, o23x1430, o23x1431,
    o23x1486, o23x1367, o23x1487, o23x1368, o23x1434,
   o23x1574, o23x1435, o23x1575, o23x1474, o23x1475, o23x1576, o23x1577, o23x1562, o23x1479,
   o23x1481, o23x1563] q23x1f1_part_0074 q23x1f1_part_0075 q23x1f1_part_0076 q23x1f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0079 : Tree := (.leaf [o23x1538, o23x1441, o23x1568,
    o23x1480, o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0080 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0081 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0082 : Tree := (.leaf
    [o23x1538,o23x1574,o23x1441,o23x1479,o23x1483,o23x1563])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0083 : Tree := (.split [o23x1468, o23x1592, o23x1437,
    o23x1438, o23x1285, o23x1471,
   o23x1593, o23x1594] q23x1f1_part_0079 q23x1f1_part_0080 q23x1f1_part_0081 q23x1f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0084 : Tree := (.leaf [o23x1276,o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0085 : Tree := (.leaf [o23x1276,o23x1471])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0086 : Tree := (.leaf [o23x1487, o23x1438,
   o23x1441, o23x1557])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0087 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0088 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0089 : Tree := (.leaf [o23x1487,o23x1408,o23x1438])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0090 : Tree := (.split [o23x1431, o23x1574, o23x1577,
    o23x1479, o23x1570, o23x1563] q23x1f1_part_0086 q23x1f1_part_0087 q23x1f1_part_0088
    q23x1f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0091 : Tree := (.split [o23x1191, o23x1430, o23x1486,
    o23x1367, o23x1368, o23x1294, o23x1434, o23x1407,
   o23x1435, o23x1578, o23x1446, o23x1474, o23x1566, o23x1475, o23x1569, o23x1543, o23x1579,
   o23x1477, o23x1580, o23x1581, o23x1576, o23x1388, o23x1547, o23x1582, o23x1583, o23x1584,
   o23x1585, o23x1562, o23x1586, o23x1587, o23x1588, o23x1552, o23x1481, o23x1589, o23x1590,
   o23x1591, o23x1553] q23x1f1_part_0083 q23x1f1_part_0084 q23x1f1_part_0085 q23x1f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0092 : Tree := (.leaf [o23x1539, o23x1438, o23x1611,
    o23x1478, o23x1482])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0093 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0094 : Tree := (.leaf
    [o23x1539,o23x1575,o23x1438,o23x1562,o23x1478,o23x1481])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0095 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0096 : Tree := (.split [o23x1608, o23x1469, o23x1470,
    o23x1350, o23x1441, o23x1443,
   o23x1609, o23x1610] q23x1f1_part_0092 q23x1f1_part_0093 q23x1f1_part_0094 q23x1f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0097 : Tree := (.leaf [o23x1154,o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0098 : Tree := (.leaf [o23x1486, o23x1438,
   o23x1441, o23x1556])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0099 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0100 : Tree := (.leaf [o23x1486,o23x1407,o23x1441])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0101 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0102 : Tree := (.split [o23x1430, o23x1575, o23x1576,
    o23x1573, o23x1562, o23x1481] q23x1f1_part_0098 q23x1f1_part_0099 q23x1f1_part_0100
    q23x1f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0103 : Tree := (.leaf [o23x1154,o23x1470])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0104 : Tree := (.split [o23x1191, o23x1431, o23x1367,
    o23x1487, o23x1368, o23x1364, o23x1434, o23x1408,
   o23x1435, o23x1595, o23x1572, o23x1474, o23x1564, o23x1447, o23x1475, o23x1596, o23x1542,
   o23x1476, o23x1597, o23x1577, o23x1598, o23x1599, o23x1383, o23x1545, o23x1548, o23x1549,
   o23x1600, o23x1601, o23x1479, o23x1602, o23x1603, o23x1604, o23x1550, o23x1605, o23x1606,
   o23x1563, o23x1607] q23x1f1_part_0096 q23x1f1_part_0097 q23x1f1_part_0102 q23x1f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0105 : Tree := (.split [o23x1432, o23x1433, o23x1436,
    o23x1504, o23x1505, o23x1442, o23x1506, o23x1507,
   o23x1508, o23x1509, o23x1510, o23x1511, o23x1512, o23x1513, o23x1514, o23x1515, o23x1516,
   o23x1517, o23x1518, o23x1519, o23x1520, o23x1521, o23x1522, o23x1523, o23x1524, o23x1525,
   o23x1526, o23x1527, o23x1528, o23x1529, o23x1530, o23x1531, o23x1532, o23x1533, o23x1534,
   o23x1535, o23x1454, o23x1455, o23x1456, o23x1461, o23x1536, o23x1537] q23x1f1_part_0073
    q23x1f1_part_0078 q23x1f1_part_0091 q23x1f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0106 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0108 : Tree := (.leaf [o23x995,o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0109 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0110 : Tree := (.split [o23x993, o23x1497, o23x1103,
    o23x1244, o23x1373, o23x1019] q23x1f1_part_0106 q23x1f1_part_0107 q23x1f1_part_0108
    q23x1f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0111 : Tree := (.leaf [o23x1497, o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0112 : Tree := (.leaf
    [o23x1433,o23x1508,o23x1381,o23x1579,o23x1478,o23x1644])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0113 : Tree := (.leaf [o23x1497,o23x1004,o23x1381,o23x1579])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0114 : Tree := (.leaf
    [o23x1103,o23x1433,o23x1004,o23x1508,o23x1381,o23x1478])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0115 : Tree := (.split [o23x1635, o23x1636, o23x1637,
    o23x1638, o23x1287, o23x1475, o23x1102, o23x1543,
   o23x1516, o23x1639, o23x1640, o23x1641, o23x1642, o23x1553, o23x1301, o23x1643] q23x1f1_part_0111
    q23x1f1_part_0112 q23x1f1_part_0113 q23x1f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0116 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0117 : Tree := (.leaf [o23x1579,o23x1642,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0118 : Tree := (.leaf [o23x1642,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0119 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0120 : Tree := (.split [o23x993, o23x1497, o23x1636,
    o23x1244, o23x1004, o23x1408, o23x1638, o23x1475,
   o23x1516, o23x1645, o23x1641, o23x1301] q23x1f1_part_0116 q23x1f1_part_0117 q23x1f1_part_0118
    q23x1f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0121 : Tree := (.leaf [o23x993, o23x1497, o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0122 : Tree := (.leaf [o23x1635,o23x1380,o23x1543,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0123 : Tree := (.leaf [o23x993,o23x1497,o23x1244,o23x1019])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0124 : Tree := (.leaf
    [o23x1113,o23x1406,o23x1412,o23x1508,o23x1414,o23x1511,o23x1454,o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0125 : Tree := (.split [o23x1103, o23x1433, o23x1004,
    o23x1408, o23x1373, o23x1646, o23x1381, o23x1516,
   o23x1420, o23x1647, o23x1640, o23x1648] q23x1f1_part_0121 q23x1f1_part_0122 q23x1f1_part_0123
    q23x1f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0126 : Tree := (.split [o23x1490, o23x1256,
   o23x1405, o23x1370, o23x1371, o23x1008, o23x1374, o23x1462, o23x1625, o23x1441, o23x1471,
   o23x1626, o23x1627, o23x1628, o23x1629, o23x1451, o23x1630, o23x1453, o23x1551, o23x1397,
   o23x1455, o23x1399, o23x1631, o23x1632, o23x1460, o23x1633, o23x1634, o23x1428, o23x1429]
    q23x1f1_part_0110 q23x1f1_part_0115 q23x1f1_part_0120 q23x1f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0127 : Tree := (.leaf [o23x1656, o23x1405, o23x1370,
    o23x1433,
   o23x1641])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0128 : Tree := (.leaf [o23x1276,o23x1656,o23x1207])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0129 : Tree := (.leaf
    [o23x1656,o23x1405,o23x1370,o23x1096,o23x1657,o23x1641])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0130 : Tree := (.leaf [o23x1370,o23x1433,o23x1512,o23x1525])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0131 : Tree := (.split [o23x1256,
   o23x1625, o23x1441, o23x1445, o23x1629] q23x1f1_part_0127 q23x1f1_part_0128 q23x1f1_part_0129
    q23x1f1_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0132 : Tree := (.leaf [o23x1207])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0133 : Tree := (.leaf [o23x1207])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0134 : Tree := (.leaf [o23x1207])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0136 : Tree := (.split [o23x1276,o23x1656,o23x1658]
    q23x1f1_part_0132 q23x1f1_part_0133 q23x1f1_part_0134 q23x1f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0137 : Tree := (.leaf [o23x1625])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0139 : Tree := (.leaf [o23x1625])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0140 : Tree := (.leaf [o23x1625])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0141 : Tree := (.split [o23x1276,o23x1656,o23x1207]
    q23x1f1_part_0137 q23x1f1_part_0138 q23x1f1_part_0139 q23x1f1_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0142 : Tree := (.leaf [o23x1256, o23x1370])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0143 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0144 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0145 : Tree := (.leaf [o23x1370,o23x1435])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0146 : Tree := (.split [o23x1433, o23x1436, o23x1578,
    o23x1441, o23x1445, o23x1657, o23x1629, o23x1512,
   o23x1581, o23x1525] q23x1f1_part_0142 q23x1f1_part_0143 q23x1f1_part_0144 q23x1f1_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0147 : Tree := (.split [o23x1192, o23x1592, o23x1471,
    o23x1649, o23x1508, o23x1650, o23x1566, o23x1287,
   o23x1593, o23x1651, o23x1475, o23x1569, o23x1543, o23x1579, o23x1652, o23x1628, o23x1511,
   o23x1513, o23x1630, o23x1516, o23x1582, o23x1583, o23x1584, o23x1653, o23x1562, o23x1478,
   o23x1654, o23x1528, o23x1530, o23x1588, o23x1535, o23x1553, o23x1655] q23x1f1_part_0131
    q23x1f1_part_0136 q23x1f1_part_0141 q23x1f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0148 : Tree := (.leaf [o23x1381, o23x1631])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0149 : Tree := (.leaf [o23x1287,o23x1582])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0151 : Tree := (.leaf [o23x1287,o23x1478])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0152 : Tree := (.split [o23x1490, o23x1370, o23x1374,
   o23x1662, o23x1634] q23x1f1_part_0148 q23x1f1_part_0149 q23x1f1_part_0150 q23x1f1_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0153 : Tree := (.leaf [o23x1276,o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0154 : Tree := (.leaf [o23x1370,o23x1374])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0155 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0156 : Tree := (.leaf [o23x1374,o23x1232])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0157 : Tree := (.leaf [o23x1370,o23x1374])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0158 : Tree := (.split
    [o23x1095,o23x1096,o23x1287,o23x1662,o23x1478,o23x1663] q23x1f1_part_0154 q23x1f1_part_0155
    q23x1f1_part_0156 q23x1f1_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0159 : Tree := (.leaf [o23x1490])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0160 : Tree := (.leaf [o23x1662])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0161 : Tree := (.leaf [o23x1662,o23x1664])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0162 : Tree := (.leaf [o23x1513])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0163 : Tree := (.split
    [o23x1370,o23x1374,o23x1287,o23x1651,o23x1582,o23x1631] q23x1f1_part_0159 q23x1f1_part_0160
    q23x1f1_part_0161 q23x1f1_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0164 : Tree := (.split [o23x1497, o23x1635, o23x1636,
    o23x1256, o23x1405, o23x1578, o23x1008, o23x1625,
   o23x1441, o23x1471, o23x1638, o23x1659, o23x1475, o23x1102, o23x1579, o23x1652, o23x1628,
   o23x1511, o23x1629, o23x1516, o23x1453, o23x1645, o23x1660, o23x1641, o23x1642, o23x1553,
   o23x1632, o23x1460, o23x1301, o23x1661, o23x1633] q23x1f1_part_0152 q23x1f1_part_0153
    q23x1f1_part_0158 q23x1f1_part_0163)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0165 : Tree := (.leaf [o23x1431, o23x1490, o23x1004])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0166 : Tree := (.leaf
    [o23x1464,o23x1509,o23x1588,o23x1553,o23x1648])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0167 : Tree := (.leaf [o23x1490,o23x1004,o23x1553,o23x1648])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0168 : Tree := (.leaf
    [o23x1431,o23x1004,o23x1435,o23x1464,o23x1509])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0169 : Tree := (.split [o23x1103, o23x1256, o23x1405,
    o23x1371, o23x1373,
   o23x1436, o23x1646, o23x1412, o23x1444, o23x1380, o23x1381, o23x1628, o23x1629, o23x1478,
   o23x1454, o23x1457, o23x1458, o23x1429] q23x1f1_part_0165 q23x1f1_part_0166 q23x1f1_part_0167
    q23x1f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0170 : Tree := (.leaf [o23x1256, o23x1560, o23x1629])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0171 : Tree := (.leaf [o23x1569,o23x1629])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0172 : Tree := (.leaf [o23x1256,o23x1569,o23x1629])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0173 : Tree := (.leaf [o23x1538,o23x1479,o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0174 : Tree := (.split [o23x1192, o23x1555, o23x1436,
    o23x1464, o23x1541, o23x1566, o23x1579, o23x1584,
   o23x1562, o23x1478, o23x1588, o23x1553] q23x1f1_part_0170 q23x1f1_part_0171 q23x1f1_part_0172
    q23x1f1_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0175 : Tree := (.leaf [o23x1103, o23x1490, o23x1635,
   o23x1380, o23x1381])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0176 : Tree := (.leaf [o23x1192,o23x1464])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0177 : Tree := (.leaf [o23x1103,o23x1490,o23x1635,o23x1636])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0178 : Tree := (.leaf
    [o23x1103,o23x1371,o23x1646,o23x1412,o23x1380,o23x1381,o23x1454,o23x1457])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0179 : Tree := (.split [o23x1256, o23x1405, o23x1625,
    o23x1444, o23x1637, o23x1638, o23x1659, o23x1579,
   o23x1628, o23x1629, o23x1266, o23x1630, o23x1453, o23x1478, o23x1588, o23x1642, o23x1553,
   o23x1655, o23x1648, o23x1399, o23x1632, o23x1428] q23x1f1_part_0175 q23x1f1_part_0176
    q23x1f1_part_0177 q23x1f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0180 : Tree := (.leaf [o23x1103,
   o23x1431, o23x1479])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0181 : Tree := (.leaf
    [o23x1192,o23x1538,o23x1562,o23x1588,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0182 : Tree := (.leaf
    [o23x1628,o23x1629,o23x1562,o23x1588,o23x1565,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0183 : Tree := (.leaf
    [o23x1431,o23x1364,o23x1473,o23x1351,o23x1479,o23x1485])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0184 : Tree := (.split [o23x1371, o23x1435, o23x1373,
    o23x1436, o23x1668, o23x1464, o23x1444, o23x1509,
   o23x1380, o23x1474, o23x1381, o23x1560, o23x1382, o23x1669, o23x1453, o23x1386, o23x1478,
   o23x1483, o23x1553, o23x1454, o23x1457, o23x1458, o23x1632, o23x1670] q23x1f1_part_0180
    q23x1f1_part_0181 q23x1f1_part_0182 q23x1f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0185 : Tree := (.split [o23x1367, o23x1370, o23x1432,
    o23x1433, o23x1441, o23x1471, o23x1442, o23x1665,
   o23x1445, o23x1508, o23x1287, o23x1475, o23x1543, o23x1652, o23x1511, o23x1513, o23x1451,
   o23x1516, o23x1666, o23x1522, o23x1639, o23x1480, o23x1640, o23x1535, o23x1455, o23x1667,
   o23x1460, o23x1461, o23x1634] q23x1f1_part_0169 q23x1f1_part_0174 q23x1f1_part_0179
    q23x1f1_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0186 : Tree := (.split [o23x1430, o23x1486, o23x1368,
    o23x1294, o23x1372, o23x1434, o23x1407, o23x1468,
   o23x1437, o23x1438, o23x1504, o23x1505, o23x1376, o23x1612, o23x1472, o23x1540, o23x1556,
   o23x1378, o23x1613, o23x1465, o23x1558, o23x1446, o23x1559, o23x1447, o23x1476, o23x1614,
   o23x1449, o23x1519, o23x1615, o23x1388, o23x1496, o23x1616, o23x1527, o23x1586, o23x1488,
   o23x1617, o23x1481, o23x1394, o23x1532, o23x1618, o23x1619, o23x1620, o23x1621, o23x1622,
   o23x1623, o23x1484, o23x1402, o23x1459, o23x1296, o23x1624] q23x1f1_part_0126 q23x1f1_part_0147
    q23x1f1_part_0164 q23x1f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0187 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0189 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0190 : Tree := (.leaf [o23x996,o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0191 : Tree := (.split [o23x1503, o23x994, o23x1113,
    o23x1317, o23x1376, o23x1022] q23x1f1_part_0187 q23x1f1_part_0188 q23x1f1_part_0189
    q23x1f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0192 : Tree := (.leaf [o23x1503, o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0193 : Tree := (.leaf
    [o23x1432,o23x1507,o23x1382,o23x1596,o23x1699,o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0194 : Tree := (.leaf
    [o23x1113,o23x999,o23x1432,o23x1507,o23x1382,o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0195 : Tree := (.leaf [o23x1503,o23x999,o23x1382,o23x1596])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0196 : Tree := (.split [o23x1690, o23x1691, o23x1692,
    o23x1474, o23x1351, o23x1693, o23x1542, o23x1112,
   o23x1518, o23x1694, o23x1695, o23x1550, o23x1696, o23x1697, o23x1698, o23x1358] q23x1f1_part_0192
    q23x1f1_part_0193 q23x1f1_part_0194 q23x1f1_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0197 : Tree := (.leaf [o23x1503, o23x994, o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0198 : Tree := (.leaf [o23x1690,o23x1507,o23x1542,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0199 : Tree := (.leaf
    [o23x1103,o23x1405,o23x1411,o23x1413,o23x1507,o23x1510,o23x1257,o23x1455])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0200 : Tree := (.leaf [o23x1503,o23x994,o23x1317,o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0201 : Tree := (.split [o23x1113, o23x999, o23x1432,
    o23x1407, o23x1376, o23x1700, o23x1382, o23x1518,
   o23x1421, o23x1697, o23x1701, o23x1702] q23x1f1_part_0197 q23x1f1_part_0198 q23x1f1_part_0199
    q23x1f1_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0202 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0203 : Tree := (.leaf [o23x1596,o23x1694,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0204 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0205 : Tree := (.leaf [o23x1694,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0206 : Tree := (.split [o23x1503, o23x994, o23x1691, o23x999,
    o23x1317, o23x1407, o23x1474, o23x1693, o23x1518,
   o23x1703, o23x1695, o23x1358] q23x1f1_part_0202 q23x1f1_part_0203 q23x1f1_part_0204
    q23x1f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0207 : Tree := (.split [o23x1492, o23x1370,
   o23x1371, o23x1326, o23x1406, o23x1470, o23x1438, o23x1682, o23x1463, o23x1375, o23x1011,
   o23x1683, o23x1612, o23x1684, o23x1448, o23x1685, o23x1452, o23x1686, o23x1549, o23x1454,
   o23x1398, o23x1687, o23x1456, o23x1457, o23x1688, o23x1689, o23x1402, o23x1426, o23x1427]
    q23x1f1_part_0191 q23x1f1_part_0196 q23x1f1_part_0201 q23x1f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0208 : Tree := (.leaf [o23x1707, o23x1432, o23x1371,
    o23x1406,
   o23x1695])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0209 : Tree := (.leaf [o23x1154,o23x1707,o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0210 : Tree := (.leaf [o23x1432,o23x1371,o23x1515,o23x1531])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0211 : Tree := (.leaf
    [o23x1707,o23x1371,o23x1406,o23x1708,o23x1097,o23x1695])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0212 : Tree := (.split [o23x1326,
   o23x1438, o23x1682, o23x1444, o23x1685] q23x1f1_part_0208 q23x1f1_part_0209 q23x1f1_part_0210
    q23x1f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0213 : Tree := (.leaf [o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0214 : Tree := (.leaf [o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0216 : Tree := (.leaf [o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0217 : Tree := (.split [o23x1154,o23x1707,o23x1649]
    q23x1f1_part_0213 q23x1f1_part_0214 q23x1f1_part_0215 q23x1f1_part_0216)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0218 : Tree := (.leaf [o23x1371, o23x1326])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0219 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0220 : Tree := (.leaf [o23x1371,o23x1434])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0221 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0222 : Tree := (.split [o23x1432, o23x1438, o23x1595,
    o23x1442, o23x1708, o23x1444, o23x1515, o23x1685,
   o23x1598, o23x1531] q23x1f1_part_0218 q23x1f1_part_0219 q23x1f1_part_0220 q23x1f1_part_0221)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0223 : Tree := (.leaf [o23x1682])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0225 : Tree := (.leaf [o23x1682])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0226 : Tree := (.leaf [o23x1682])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0227 : Tree := (.split [o23x1154,o23x1707,o23x1225]
    q23x1f1_part_0223 q23x1f1_part_0224 q23x1f1_part_0225 q23x1f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0228 : Tree := (.split [o23x1191, o23x1608, o23x1436,
    o23x1470, o23x1507, o23x1572, o23x1474, o23x1650,
   o23x1609, o23x1351, o23x1564, o23x1651, o23x1684, o23x1510, o23x1704, o23x1596, o23x1542,
   o23x1514, o23x1518, o23x1686, o23x1599, o23x1549, o23x1522, o23x1603, o23x1550, o23x1526,
   o23x1705, o23x1588, o23x1606, o23x1483, o23x1563, o23x1533, o23x1706] q23x1f1_part_0212
    q23x1f1_part_0217 q23x1f1_part_0222 q23x1f1_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0229 : Tree := (.leaf [o23x1430, o23x1492, o23x999])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0230 : Tree := (.leaf
    [o23x1506,o23x1465,o23x1584,o23x1550,o23x1702])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0231 : Tree := (.leaf
    [o23x1430,o23x999,o23x1434,o23x1506,o23x1465])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0232 : Tree := (.leaf [o23x1492,o23x999,o23x1550,o23x1702])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0233 : Tree := (.split [o23x1113, o23x1370, o23x1326,
    o23x1406, o23x1682,
   o23x1442, o23x1376, o23x1411, o23x1700, o23x1377, o23x1445, o23x1382, o23x1684, o23x1685,
   o23x1483, o23x1455, o23x1459, o23x1460, o23x1426] q23x1f1_part_0229 q23x1f1_part_0230
    q23x1f1_part_0231 q23x1f1_part_0232)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0234 : Tree := (.leaf [o23x1326, o23x1559, o23x1685])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0235 : Tree := (.leaf [o23x1572,o23x1685])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0236 : Tree := (.leaf [o23x1539,o23x1478,o23x1481])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0237 : Tree := (.leaf [o23x1326,o23x1572,o23x1685])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0238 : Tree := (.split [o23x1191, o23x1554, o23x1442,
    o23x1540, o23x1465, o23x1564, o23x1596, o23x1549,
   o23x1603, o23x1550, o23x1483, o23x1563] q23x1f1_part_0234 q23x1f1_part_0235 q23x1f1_part_0236
    q23x1f1_part_0237)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0239 : Tree := (.leaf [o23x1113,
   o23x1430, o23x1481])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0240 : Tree := (.leaf
    [o23x1191,o23x1539,o23x1549,o23x1567,o23x1481])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0241 : Tree := (.leaf
    [o23x1430,o23x1294,o23x1472,o23x1287,o23x1481,o23x1484])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0242 : Tree := (.leaf
    [o23x1684,o23x1685,o23x1549,o23x1567,o23x1563,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0243 : Tree := (.split [o23x1370, o23x1434, o23x1442,
    o23x1376, o23x1665, o23x1377, o23x1506, o23x1445,
   o23x1465, o23x1381, o23x1559, o23x1382, o23x1475, o23x1711, o23x1452, o23x1385, o23x1478,
   o23x1550, o23x1483, o23x1455, o23x1689, o23x1459, o23x1460, o23x1712] q23x1f1_part_0239
    q23x1f1_part_0240 q23x1f1_part_0241 q23x1f1_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0244 : Tree := (.leaf [o23x1113, o23x1492, o23x1690,
   o23x1377, o23x1382])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0245 : Tree := (.leaf [o23x1191,o23x1465])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0246 : Tree := (.leaf
    [o23x1113,o23x1370,o23x1411,o23x1700,o23x1377,o23x1382,o23x1455,o23x1460])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0247 : Tree := (.leaf [o23x1113,o23x1492,o23x1690,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0248 : Tree := (.split [o23x1326, o23x1406, o23x1682,
    o23x1692, o23x1445, o23x1713, o23x1693, o23x1684,
   o23x1596, o23x1335, o23x1685, o23x1452, o23x1686, o23x1584, o23x1694, o23x1603, o23x1550,
   o23x1483, o23x1702, o23x1689, o23x1402, o23x1427] q23x1f1_part_0244 q23x1f1_part_0245
    q23x1f1_part_0246 q23x1f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0249 : Tree := (.split [o23x1368, o23x1432, o23x1433,
    o23x1371, o23x1436, o23x1470, o23x1438, o23x1668,
   o23x1507, o23x1444, o23x1474, o23x1351, o23x1510, o23x1704, o23x1542, o23x1448, o23x1514,
   o23x1518, o23x1709, o23x1526, o23x1530, o23x1482, o23x1696, o23x1697, o23x1710, o23x1454,
   o23x1687, o23x1456, o23x1457] q23x1f1_part_0233 q23x1f1_part_0238 q23x1f1_part_0243
    q23x1f1_part_0248)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0250 : Tree := (.leaf [o23x1382, o23x1688])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0251 : Tree := (.leaf [o23x1351,o23x1599])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0252 : Tree := (.leaf [o23x1351,o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0254 : Tree := (.split [o23x1492, o23x1371, o23x1375,
    o23x1716,
   o23x1687] q23x1f1_part_0250 q23x1f1_part_0251 q23x1f1_part_0252 q23x1f1_part_0253)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0255 : Tree := (.leaf [o23x1154,o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0256 : Tree := (.leaf [o23x1492])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0257 : Tree := (.leaf [o23x1716])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0258 : Tree := (.leaf [o23x1514])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0259 : Tree := (.leaf [o23x1716,o23x1717])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0260 : Tree := (.split
    [o23x1371,o23x1375,o23x1650,o23x1351,o23x1599,o23x1687] q23x1f1_part_0256 q23x1f1_part_0257
    q23x1f1_part_0258 q23x1f1_part_0259)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0261 : Tree := (.leaf [o23x1371,o23x1375])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0262 : Tree := (.leaf [o23x1154])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0263 : Tree := (.leaf [o23x1371,o23x1375])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0264 : Tree := (.leaf [o23x1375,o23x1307])
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0265 : Tree := (.split
    [o23x1094,o23x1097,o23x1351,o23x1716,o23x1718,o23x1483] q23x1f1_part_0261 q23x1f1_part_0262
    q23x1f1_part_0263 q23x1f1_part_0264)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0266 : Tree := (.split [o23x1503, o23x1690, o23x1691,
    o23x1326, o23x1406, o23x1470, o23x1438, o23x1682,
   o23x1011, o23x1595, o23x1474, o23x1713, o23x1693, o23x1684, o23x1510, o23x1704, o23x1596,
   o23x1112, o23x1685, o23x1452, o23x1518, o23x1703, o23x1694, o23x1695, o23x1550, o23x1714,
   o23x1456, o23x1715, o23x1358, o23x1457] q23x1f1_part_0254 q23x1f1_part_0255 q23x1f1_part_0260
    q23x1f1_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0267 : Tree := (.split [o23x1431, o23x1367, o23x1487,
    o23x1369, o23x1364, o23x1408, o23x1469, o23x1435,
   o23x1373, o23x1504, o23x1440, o23x1441, o23x1443, o23x1626, o23x1473, o23x1671, o23x1464,
   o23x1379, o23x1557, o23x1541, o23x1446, o23x1560, o23x1447, o23x1561, o23x1450, o23x1672,
   o23x1477, o23x1673, o23x1517, o23x1502, o23x1383, o23x1674, o23x1489, o23x1524, o23x1390,
   o23x1479, o23x1675, o23x1604, o23x1676, o23x1607, o23x1534, o23x1677, o23x1678, o23x1679,
   o23x1366, o23x1399, o23x1458, o23x1485, o23x1680, o23x1681] q23x1f1_part_0207 q23x1f1_part_0228
    q23x1f1_part_0249 q23x1f1_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x1f1_part_0268 : Tree := (.split [] q23x1f1_part_0056 q23x1f1_part_0105
    q23x1f1_part_0186 q23x1f1_part_0267)

/-- Generated certificate tree. -/
noncomputable def q23x1f1 : Tree := q23x1f1_part_0268
theorem okq23x1f1 : (covered 23 dirs23 (0, 4, 4) (-1, 0, 0) (0, 1, 1) q23x1f1 |||
  (sunMask% [
      "2111z31/8a8z14/540000000500200000101z49/40000008z76/4z13/4z125/401z42/42008040",
      "180000081z34/az34/8000008000400000000408z44/2z10/1z51/1z26/8z33/1z21/400602000",
      "000008040000001808z15/1z14/10101z20/8az31/3a00001401008z79/404z10/8z33/8z116/6",
      "20491024102z13/9z13/100000000080040000000002z65/15000000000a0000204080004z18/4",
      "z36/8008z60/40028z15/2z20/8z105/9004z16/1z128/2z25/2z19/8z39/1z56/8z11/5000000",
      "002z96/e402z12/10048048000000001z21/2801cz22/400c000001c000004z12/2z69/8200100",
      "8004z19/1003c0028z26/7100000008z25/12z54/402z30/2z15/2008201z22/201z21/2z51/4z",
      "35/4z30/84z19/2z20/8z42/2000004z18/1z96/884z18/42000000008000000004z44/1z20/4z",
      "80/8z19/8z16/2z68/202z16/8z68/2z34/8z71/2z231/4z308/2z169/41z160/800008z120/20",
      "07z32/38z26/62z144/4z60/2z76/24z30/a1z14/1000001000008z77/4z68/2000048z26/9z24",
      "/2z12/8z62/4z83/4z21/1z16/8z227/18012z19/100240024z26/1z78/81012z14/2z20/40800",
      "8z23/2001az18/6z77/4z267/100000004z94/8z150/8108z125/2z69/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
