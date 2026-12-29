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


/-- Subdivision tree `q23x1f5` for the tripleq23x1face5 case. -/
noncomputable def q23x1f5 : Tree :=
  (.split [] (.split [o23x1276, o23x1192, o23x1294, o23x1277, o23x1285, o23x1193, o23x1278,
    o23x1209, o23x1184, o23x1080, o23x1181, o23x1052, o23x1904, o23x1286, o23x1287, o23x1734,
    o23x1736, o23x1194, o23x1295, o23x1583, o23x1740, o23x1562, o23x1162, o23x1905, o23x1291,
    o23x1906, o23x1163, o23x1136, o23x1907, o23x1664, o23x1221] (.split [o23x1109, o23x1035,
    o23x1093, o23x1244, o23x960, o23x1095, o23x1078, o23x1248, o23x1121, o23x1264, o23x1160,
    o23x1297, o23x1268, o23x1752, o23x1199, o23x1088] (.leaf [o23x1497, o23x1247, o23x1281])
 (.leaf [o23x955,o23x1247,o23x1281])
 (.leaf [o23x1497,o23x1247,o23x1540])
 (.leaf [o23x1497,o23x1540,o23x1281]))
 (.split [o23x1035, o23x1284, o23x1093, o23x1244, o23x1037, o23x1095, o23x1207, o23x1121,
   o23x1096, o23x1050, o23x1160, o23x1127, o23x1197, o23x1594, o23x1087] (.split [o23x955,
   o23x1281] (.leaf [o23x1247])
 (.leaf [])
 (.leaf [o23x1268])
 (.leaf []))
 (.split [o23x955,o23x1130] (.leaf [])
 (.leaf [o23x956])
 (.leaf [])
 (.leaf [o23x956]))
 (.leaf [o23x1497,o23x1763,o23x1535])
 (.split [o23x1497,o23x1130] (.leaf [o23x1535])
 (.leaf [o23x956])
 (.leaf [o23x1763])
 (.leaf [o23x956])))
 (.split [o23x1497, o23x1109, o23x1256, o23x1244, o23x960, o23x1095, o23x1078, o23x1540,
   o23x1475, o23x1770, o23x1721, o23x1763, o23x1268, o23x1727, o23x1754, o23x1654, o23x1663,
   o23x1765, o23x1314, o23x1766, o23x1535, o23x1553] (.split [o23x1093, o23x1462, o23x1248]
   (.leaf [o23x1035])
 (.leaf [o23x1035])
 (.leaf [o23x1578])
 (.leaf [o23x1578]))
 (.split [o23x1035,o23x1207,o23x1121,o23x970,o23x1143,o23x1203] (.leaf [o23x1093])
 (.leaf [o23x1093])
 (.leaf [o23x1248,o23x1070])
 (.leaf [o23x1037,o23x1070]))
 (.split [o23x1207,o23x1578,o23x1462,o23x1248,o23x1471,o23x1070,o23x1196] (.leaf [o23x995])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o23x1207,o23x1578,o23x1070,o23x1593,o23x1641] (.leaf [o23x1462,o23x1248,o23x1203])
 (.leaf [o23x1037,o23x1121])
 (.leaf [o23x1462,o23x1471,o23x1675])
 (.leaf [o23x1037,o23x1462,o23x1565])))
 (.split [o23x1497, o23x1109, o23x1037, o23x1095, o23x1207, o23x1096, o23x1593, o23x1475,
   o23x1770, o23x1264, o23x1763, o23x1628, o23x1086, o23x1602, o23x1654, o23x1663, o23x1535]
   (.split [o23x1035, o23x1244, o23x960, o23x1078, o23x1121, o23x970, o23x1215, o23x1143] (.leaf
   [o23x1093])
 (.leaf [o23x1093])
 (.leaf [o23x1268])
 (.leaf [o23x1093]))
 (.leaf [o23x1035,o23x1093,o23x1039,o23x1121,o23x1050])
 (.split [o23x1244, o23x960, o23x1569, o23x1754, o23x1766, o23x1565, o23x1908] (.leaf [o23x1035,
   o23x1256, o23x1078, o23x1215, o23x1143])
 (.leaf [o23x1035,o23x1093,o23x1050])
 (.leaf [o23x1256,o23x1432,o23x1727,o23x1765])
 (.leaf [o23x1432,o23x1765]))
 (.split [o23x1155,o23x1093,o23x1908] (.leaf [o23x1039,o23x1050])
 (.leaf [o23x1486])
 (.leaf [o23x1486])
 (.leaf [o23x1486]))))
 (.split [o23x1109, o23x1035, o23x1261, o23x1093, o23x1037, o23x1076, o23x1207, o23x1277,
   o23x1193, o23x1278, o23x1657, o23x1904, o23x1593, o23x1194, o23x1579, o23x1750, o23x1909,
   o23x1598, o23x1910, o23x1131, o23x1347, o23x1587, o23x1824, o23x1911, o23x1912, o23x1204,
   o23x1827, o23x1648, o23x1150, o23x1151, o23x1206] (.leaf [o23x1276, o23x1192, o23x955,
   o23x956])
 (.leaf [o23x1154,o23x1192,o23x1036,o23x955])
 (.split [o23x1276, o23x1192, o23x1497, o23x1095, o23x1494, o23x1285, o23x1096, o23x1708,
   o23x1160, o23x1590, o23x1908] (.leaf [o23x1486])
 (.leaf [o23x1036])
 (.leaf [o23x1486])
 (.leaf [o23x1486]))
 (.leaf [o23x1497,o23x1260,o23x956,o23x1635,o23x1636]))
 (.split [o23x1276, o23x1192, o23x1095, o23x1207, o23x1578, o23x1649, o23x1096, o23x1657,
   o23x1566, o23x1913, o23x1559, o23x1914, o23x1593, o23x1475, o23x1569, o23x1770, o23x1763,
   o23x1579, o23x1297, o23x1915, o23x1602, o23x1916, o23x1790, o23x1178, o23x1551, o23x1785,
   o23x1201, o23x1663, o23x1917, o23x1535, o23x1553] (.split [o23x1497, o23x1109, o23x1256,
   o23x1244, o23x1294, o23x1372, o23x1471, o23x1080, o23x1158, o23x1734, o23x1745, o23x1736,
   o23x1295, o23x1727, o23x1754, o23x1675, o23x1163, o23x1136, o23x1641, o23x1765, o23x1766,
   o23x1283] (.split [o23x1008, o23x1462, o23x1078, o23x1285, o23x1193, o23x1070, o23x1587]
   (.leaf [])
 (.leaf [])
 (.leaf [o23x1259])
 (.leaf []))
 (.split [o23x1462,o23x1285,o23x1193,o23x1209,o23x1268] (.leaf [o23x1078,o23x1070,o23x1314])
 (.leaf [o23x1432,o23x1070,o23x1180])
 (.leaf [o23x1008,o23x1504,o23x1586])
 (.leaf [o23x1432,o23x1504]))
 (.split [o23x1486,o23x1008,o23x1462,o23x1504] (.leaf [o23x1193])
 (.leaf [o23x1193])
 (.leaf [o23x1430])
 (.leaf [o23x1430]))
 (.split [o23x1430,o23x1504,o23x1285,o23x1378,o23x1528,o23x1586] (.leaf [o23x1008,o23x1462])
 (.leaf [o23x1432,o23x1462])
 (.leaf [o23x1486])
 (.leaf [o23x1486])))
 (.split [o23x1497, o23x1109, o23x1432, o23x1294, o23x1285, o23x1209, o23x1080, o23x1287,
   o23x1734, o23x1102, o23x1736, o23x1249, o23x1295, o23x1136, o23x1483, o23x1221, o23x1283]
   (.split [o23x1256, o23x1372, o23x1184, o23x1754, o23x1180, o23x1918, o23x1766] (.leaf
   [o23x1244, o23x1037, o23x1727, o23x1765])
 (.leaf [o23x1037,o23x1727])
 (.leaf [o23x1430,o23x1244,o23x1471,o23x1528,o23x1588])
 (.leaf [o23x1430,o23x1486,o23x1447]))
 (.split [o23x1486,o23x1539,o23x1918] (.leaf [o23x1093])
 (.leaf [o23x1093])
 (.leaf [o23x1440,o23x1447])
 (.leaf [o23x1093]))
 (.split [o23x1430, o23x1256, o23x1372, o23x1504, o23x1471, o23x1378, o23x1528, o23x1588] (.leaf
   [o23x1641])
 (.leaf [o23x1486])
 (.leaf [o23x1486])
 (.leaf [o23x1486]))
 (.leaf [o23x1430,o23x1486,o23x1504,o23x1440,o23x1447]))
 (.split [o23x1497, o23x1430, o23x1486, o23x1256, o23x1294, o23x1372, o23x1008, o23x1504,
   o23x1471, o23x1102, o23x1543, o23x1480, o23x1163, o23x1779, o23x1664, o23x1641] (.leaf
   [o23x1109, o23x1625, o23x1158])
 (.leaf [o23x1109,o23x1158,o23x1652])
 (.leaf [o23x1109,o23x1625,o23x1652])
 (.leaf [o23x1368,o23x1625,o23x1652]))
 (.split [o23x1430, o23x1486, o23x1656, o23x1256, o23x1432, o23x1294, o23x1504, o23x1285,
   o23x1287, o23x1447, o23x1543, o23x1511, o23x1478, o23x1655, o23x1210] (.leaf [o23x1109,
   o23x1736, o23x1136])
 (.split [o23x1109,o23x1532] (.leaf [o23x1736])
 (.leaf [o23x1367])
 (.leaf [o23x1136])
 (.leaf [o23x1367]))
 (.split [o23x1368,o23x1652] (.leaf [o23x1136])
 (.leaf [])
 (.leaf [o23x1625])
 (.leaf []))
 (.split [o23x1368,o23x1532] (.leaf [])
 (.leaf [o23x1367])
 (.leaf [])
 (.leaf [o23x1367]))))
 (.split [o23x1497, o23x1430, o23x1486, o23x1636, o23x1432, o23x1578, o23x1285, o23x1649,
   o23x1472, o23x1209, o23x1286, o23x1913, o23x1914, o23x1194, o23x1579, o23x1512, o23x1513,
   o23x1581, o23x1576, o23x1274, o23x1577, o23x1919, o23x1910, o23x1582, o23x1196, o23x1705,
   o23x1531, o23x1222, o23x1911, o23x1781, o23x1920] (.split [o23x1276, o23x1192, o23x1109,
   o23x1106, o23x1294, o23x1207, o23x1287, o23x1352, o23x1543, o23x1199, o23x1918] (.leaf
   [o23x1093])
 (.leaf [o23x1093])
 (.leaf [o23x1367])
 (.leaf [o23x1431]))
 (.leaf [o23x1109,o23x1260,o23x1261,o23x1367,o23x1635])
 (.leaf [o23x1276,o23x1192,o23x1367,o23x1368])
 (.leaf [o23x1276,o23x1191,o23x1431,o23x1367])))
theorem okq23x1f5 : (covered 23 dirs23 (0, 4, 4) (0, 0, -1) (1, 1, 0) q23x1f5 |||
  (sunMask% [
      "10084z18/21z11/42z18/4z34/2z29/210802000000004z488/408z11/4081z15/204z20/4z27/",
      "8z38/1808408z2144/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
