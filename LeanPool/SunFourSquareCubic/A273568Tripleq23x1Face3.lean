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


/-- Subdivision tree `q23x1f3` for the tripleq23x1face3 case. -/
noncomputable def q23x1f3 : Tree :=
  (.split [] (.split [o23x1154, o23x1191, o23x1364, o23x1211, o23x1350, o23x1044, o23x1806,
    o23x1049, o23x1179, o23x1081, o23x1187, o23x1227, o23x1345, o23x1351, o23x1352, o23x1212,
    o23x1807, o23x1808, o23x1809, o23x1717, o23x1198, o23x1810, o23x1606, o23x1365, o23x1361,
    o23x1811, o23x1164, o23x1563, o23x1141, o23x1166, o23x1812] (.split [o23x1119, o23x1036,
    o23x1092, o23x1115, o23x957, o23x1317, o23x1120, o23x1319, o23x1079, o23x1159, o23x1334,
    o23x1084, o23x1550, o23x1813, o23x1339, o23x1363] (.leaf [o23x1503, o23x1320, o23x1346])
 (.leaf [o23x956,o23x1320,o23x1346])
 (.leaf [o23x1503,o23x1541,o23x1346])
 (.leaf [o23x1503,o23x1320,o23x1541]))
 (.split [o23x1036, o23x1092, o23x1349, o23x1115, o23x1038, o23x1317, o23x1120, o23x1225,
   o23x1051, o23x1097, o23x1126, o23x1159, o23x1086, o23x1610, o23x1220] (.split [o23x956,
   o23x1346] (.leaf [o23x1320])
 (.leaf [])
 (.leaf [])
 (.leaf [o23x1526]))
 (.split [o23x956,o23x1138] (.leaf [])
 (.leaf [o23x955])
 (.leaf [o23x955])
 (.leaf []))
 (.split [o23x1503,o23x1138] (.leaf [o23x1526])
 (.leaf [o23x955])
 (.leaf [o23x955])
 (.leaf [o23x1814]))
 (.leaf [o23x1503,o23x1814,o23x1526]))
 (.split [o23x1503, o23x1119, o23x1115, o23x1038, o23x1225, o23x1097, o23x1474, o23x1609,
   o23x1684, o23x1814, o23x1334, o23x1815, o23x1718, o23x1526, o23x1087, o23x1706, o23x1591]
   (.split [o23x1036, o23x957, o23x1317, o23x1120, o23x1079, o23x967, o23x1134, o23x1200] (.leaf
   [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1339]))
 (.leaf [o23x1036,o23x1092,o23x1120,o23x1046,o23x1051])
 (.split [o23x1092,o23x1156,o23x1816] (.leaf [o23x1046,o23x1051])
 (.leaf [o23x1487])
 (.leaf [o23x1487])
 (.leaf [o23x1487]))
 (.split [o23x957, o23x1317, o23x1572, o23x1816, o23x1567, o23x1817, o23x1818] (.leaf [o23x1036,
   o23x1326, o23x1079, o23x1134, o23x1200])
 (.leaf [o23x1036,o23x1092,o23x1051])
 (.leaf [o23x1433,o23x1819])
 (.leaf [o23x1433,o23x1326,o23x1819,o23x1820])))
 (.split [o23x1503, o23x1119, o23x1115, o23x957, o23x1317, o23x1326, o23x1079, o23x1541,
   o23x1474, o23x1814, o23x1821, o23x1815, o23x1718, o23x1550, o23x1526, o23x1817, o23x1240,
   o23x1819, o23x1339, o23x1706, o23x1818, o23x1820] (.split [o23x1092, o23x1069, o23x1120,
   o23x1319] (.leaf [o23x1036])
 (.leaf [o23x1036])
 (.leaf [o23x1595])
 (.leaf [o23x1595]))
 (.split [o23x1036,o23x1120,o23x1225,o23x967,o23x1216,o23x1134] (.leaf [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1038,o23x1069])
 (.leaf [o23x1069,o23x1319]))
 (.split [o23x1069,o23x1595,o23x1225,o23x1609,o23x1695] (.leaf [o23x1120,o23x1319,o23x1216])
 (.leaf [o23x1038,o23x1120])
 (.leaf [o23x1038,o23x1463,o23x1567])
 (.leaf [o23x1470,o23x1463,o23x1619]))
 (.split [o23x1069,o23x1470,o23x1319,o23x1463,o23x1595,o23x1225,o23x1218] (.leaf [o23x996])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o23x1119, o23x1036, o23x1331, o23x1092, o23x1038, o23x1077, o23x1211, o23x1288,
   o23x1225, o23x1806, o23x1708, o23x1345, o23x1609, o23x1212, o23x1596, o23x1822, o23x1306,
   o23x1823, o23x1581, o23x1600, o23x1137, o23x1282, o23x1702, o23x1824, o23x1222, o23x1825,
   o23x1826, o23x1827, o23x1148, o23x1149, o23x1224] (.leaf [o23x1154, o23x1191, o23x955,
   o23x956])
 (.leaf [o23x1154,o23x1191,o23x1035,o23x955])
 (.leaf [o23x1503,o23x1330,o23x955,o23x1690,o23x1691])
 (.split [o23x1154, o23x1191, o23x1503, o23x1115, o23x1500, o23x1350, o23x1657, o23x1097,
   o23x1159, o23x1816, o23x1828] (.leaf [o23x955])
 (.leaf [o23x1035])
 (.leaf [o23x1487])
 (.leaf [o23x1487])))
 (.split [o23x1503, o23x1431, o23x1487, o23x1691, o23x1433, o23x1658, o23x1350, o23x1595,
   o23x1473, o23x1227, o23x1829, o23x1830, o23x1352, o23x1212, o23x1596, o23x1514, o23x1515,
   o23x1823, o23x1831, o23x1576, o23x1342, o23x1577, o23x1598, o23x1599, o23x1653, o23x1525,
   o23x1218, o23x1826, o23x1204, o23x1832, o23x1680] (.split [o23x1154, o23x1191, o23x1119,
   o23x1115, o23x1500, o23x1225, o23x1286, o23x1351, o23x1542, o23x1833, o23x1834] (.leaf
   [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1430])
 (.leaf [o23x1092]))
 (.leaf [o23x1119,o23x1330,o23x1331,o23x1368,o23x1690])
 (.leaf [o23x1154,o23x1191,o23x1430,o23x1367])
 (.leaf [o23x1154,o23x1191,o23x1367,o23x1368]))
 (.split [o23x1154, o23x1191, o23x1094, o23x1436, o23x1595, o23x1225, o23x1708, o23x1097,
   o23x1572, o23x1474, o23x1609, o23x1829, o23x1560, o23x1830, o23x1564, o23x1596, o23x1814,
   o23x1815, o23x1549, o23x1177, o23x1835, o23x1836, o23x1718, o23x1214, o23x1837, o23x1550,
   o23x1526, o23x1838, o23x1363, o23x1839, o23x1591] (.split [o23x1503, o23x1119, o23x1369,
   o23x1500, o23x1317, o23x1326, o23x1470, o23x1081, o23x1157, o23x1807, o23x1840, o23x1808,
   o23x1695, o23x1348, o23x1817, o23x1819, o23x1365, o23x1141, o23x1166, o23x1619, o23x1818,
   o23x1820] (.split [o23x1069, o23x1211, o23x1350, o23x1079, o23x1463, o23x1011, o23x1600]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o23x1329]))
 (.split [o23x1211,o23x1350,o23x1463,o23x1227,o23x1339] (.leaf [o23x1069,o23x1079,o23x1240])
 (.leaf [o23x1433,o23x1069,o23x1182])
 (.leaf [o23x1433,o23x1505])
 (.leaf [o23x1069,o23x1011,o23x1607]))
 (.split [o23x1431,o23x1350,o23x1505,o23x1379,o23x1607,o23x1533] (.leaf [o23x1463,o23x1011])
 (.leaf [o23x1433,o23x1463])
 (.leaf [o23x1487])
 (.leaf [o23x1487]))
 (.split [o23x1487,o23x1069,o23x1011] (.leaf [o23x1211])
 (.leaf [o23x1211])
 (.leaf [o23x1431])
 (.leaf [o23x1431])))
 (.split [o23x1503, o23x1119, o23x1500, o23x1433, o23x1350, o23x1081, o23x1227, o23x1351,
   o23x1321, o23x1807, o23x1112, o23x1808, o23x1478, o23x1348, o23x1198, o23x1365, o23x1141]
   (.split [o23x1369, o23x1326, o23x1187, o23x1817, o23x1833, o23x1182, o23x1818] (.leaf
   [o23x1038, o23x1317, o23x1819, o23x1820])
 (.leaf [o23x1038,o23x1820])
 (.leaf [o23x1431,o23x1487,o23x1446])
 (.leaf [o23x1431,o23x1317,o23x1470,o23x1584,o23x1533]))
 (.split [o23x1538,o23x1487,o23x1833] (.leaf [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1092])
 (.leaf [o23x1439,o23x1446]))
 (.leaf [o23x1431,o23x1487,o23x1439,o23x1505,o23x1446])
 (.split [o23x1431, o23x1369, o23x1326, o23x1470, o23x1505, o23x1379, o23x1584, o23x1533] (.leaf
   [o23x1695])
 (.leaf [o23x1487])
 (.leaf [o23x1487])
 (.leaf [o23x1487])))
 (.split [o23x1431, o23x1707, o23x1487, o23x1500, o23x1433, o23x1326, o23x1350, o23x1505,
   o23x1446, o23x1351, o23x1510, o23x1542, o23x1228, o23x1603, o23x1483] (.leaf [o23x1119,
   o23x1807, o23x1141])
 (.split [o23x1119,o23x1524] (.leaf [o23x1807])
 (.leaf [o23x1368])
 (.leaf [o23x1368])
 (.leaf [o23x1141]))
 (.split [o23x1367,o23x1524] (.leaf [])
 (.leaf [o23x1368])
 (.leaf [o23x1368])
 (.leaf []))
 (.split [o23x1367,o23x1704] (.leaf [o23x1695])
 (.leaf [])
 (.leaf [])
 (.leaf [o23x1682])))
 (.split [o23x1503, o23x1431, o23x1487, o23x1369, o23x1500, o23x1326, o23x1470, o23x1505,
   o23x1011, o23x1542, o23x1112, o23x1695, o23x1717, o23x1841, o23x1828, o23x1482] (.leaf
   [o23x1119, o23x1682, o23x1157])
 (.leaf [o23x1119,o23x1157,o23x1704])
 (.leaf [o23x1367,o23x1682,o23x1704])
 (.leaf [o23x1119,o23x1682,o23x1704]))))
theorem okq23x1f3 : (covered 23 dirs23 (0, 4, 4) (0, -1, 0) (1, 0, 1) q23x1f3 |||
  (sunMask% [
      "54z21/100000008z13/4z46/40260000013z22/4z70/9z24/14z11/4z18/4z12/40c8z41/19z14",
      "/1z2282/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
