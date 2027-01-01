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
noncomputable def q23x1f3Part0000 : Tree := (.leaf [o23x1503, o23x1320, o23x1346])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0001 : Tree := (.leaf [o23x956,o23x1320,o23x1346])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0002 : Tree := (.leaf [o23x1503,o23x1541,o23x1346])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0003 : Tree := (.leaf [o23x1503,o23x1320,o23x1541])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0004 : Tree := (.split [o23x1119, o23x1036,
    o23x1092, o23x1115, o23x957, o23x1317, o23x1120, o23x1319, o23x1079, o23x1159, o23x1334,
    o23x1084, o23x1550, o23x1813, o23x1339, o23x1363] q23x1f3Part0000 q23x1f3Part0001
    q23x1f3Part0002 q23x1f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0005 : Tree := (.leaf [o23x1320])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0008 : Tree := (.leaf [o23x1526])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0009 : Tree := (.split [o23x956,
   o23x1346] q23x1f3Part0005 q23x1f3Part0006 q23x1f3Part0007 q23x1f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0011 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0012 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0014 : Tree := (.split [o23x956,o23x1138] q23x1f3Part0010
    q23x1f3Part0011 q23x1f3Part0012 q23x1f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0015 : Tree := (.leaf [o23x1526])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0016 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0017 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0018 : Tree := (.leaf [o23x1814])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0019 : Tree := (.split [o23x1503,o23x1138] q23x1f3Part0015
    q23x1f3Part0016 q23x1f3Part0017 q23x1f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0020 : Tree := (.leaf [o23x1503,o23x1814,o23x1526])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0021 : Tree := (.split [o23x1036, o23x1092, o23x1349,
    o23x1115, o23x1038, o23x1317, o23x1120, o23x1225,
   o23x1051, o23x1097, o23x1126, o23x1159, o23x1086, o23x1610, o23x1220] q23x1f3Part0009
    q23x1f3Part0014 q23x1f3Part0019 q23x1f3Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0022 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0023 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0024 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0025 : Tree := (.leaf [o23x1339])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0026 : Tree := (.split [o23x1036, o23x957, o23x1317,
    o23x1120, o23x1079, o23x967, o23x1134, o23x1200] q23x1f3Part0022 q23x1f3Part0023
    q23x1f3Part0024 q23x1f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0027 : Tree := (.leaf
    [o23x1036,o23x1092,o23x1120,o23x1046,o23x1051])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0028 : Tree := (.leaf [o23x1046,o23x1051])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0029 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0030 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0031 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0032 : Tree := (.split [o23x1092,o23x1156,o23x1816]
    q23x1f3Part0028 q23x1f3Part0029 q23x1f3Part0030 q23x1f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0033 : Tree := (.leaf [o23x1036,
   o23x1326, o23x1079, o23x1134, o23x1200])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0034 : Tree := (.leaf [o23x1036,o23x1092,o23x1051])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0035 : Tree := (.leaf [o23x1433,o23x1819])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0036 : Tree := (.leaf [o23x1433,o23x1326,o23x1819,o23x1820])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0037 : Tree := (.split [o23x957, o23x1317, o23x1572,
    o23x1816, o23x1567, o23x1817, o23x1818] q23x1f3Part0033 q23x1f3Part0034 q23x1f3Part0035
    q23x1f3Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0038 : Tree := (.split [o23x1503, o23x1119, o23x1115,
    o23x1038, o23x1225, o23x1097, o23x1474, o23x1609,
   o23x1684, o23x1814, o23x1334, o23x1815, o23x1718, o23x1526, o23x1087, o23x1706, o23x1591]
    q23x1f3Part0026 q23x1f3Part0027 q23x1f3Part0032 q23x1f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0039 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0040 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0041 : Tree := (.leaf [o23x1595])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0042 : Tree := (.leaf [o23x1595])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0043 : Tree := (.split [o23x1092, o23x1069, o23x1120,
   o23x1319] q23x1f3Part0039 q23x1f3Part0040 q23x1f3Part0041 q23x1f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0044 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0045 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0046 : Tree := (.leaf [o23x1038,o23x1069])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0047 : Tree := (.leaf [o23x1069,o23x1319])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0048 : Tree := (.split
    [o23x1036,o23x1120,o23x1225,o23x967,o23x1216,o23x1134] q23x1f3Part0044 q23x1f3Part0045
    q23x1f3Part0046 q23x1f3Part0047)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0049 : Tree := (.leaf [o23x1120,o23x1319,o23x1216])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0050 : Tree := (.leaf [o23x1038,o23x1120])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0051 : Tree := (.leaf [o23x1038,o23x1463,o23x1567])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0052 : Tree := (.leaf [o23x1470,o23x1463,o23x1619])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0053 : Tree := (.split
    [o23x1069,o23x1595,o23x1225,o23x1609,o23x1695] q23x1f3Part0049 q23x1f3Part0050
    q23x1f3Part0051 q23x1f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0054 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0058 : Tree := (.split
    [o23x1069,o23x1470,o23x1319,o23x1463,o23x1595,o23x1225,o23x1218] q23x1f3Part0054
    q23x1f3Part0055 q23x1f3Part0056 q23x1f3Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0059 : Tree := (.split [o23x1503, o23x1119, o23x1115,
    o23x957, o23x1317, o23x1326, o23x1079, o23x1541,
   o23x1474, o23x1814, o23x1821, o23x1815, o23x1718, o23x1550, o23x1526, o23x1817, o23x1240,
   o23x1819, o23x1339, o23x1706, o23x1818, o23x1820] q23x1f3Part0043 q23x1f3Part0048
    q23x1f3Part0053 q23x1f3Part0058)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0060 : Tree := (.split [o23x1154, o23x1191, o23x1364,
    o23x1211, o23x1350, o23x1044, o23x1806,
    o23x1049, o23x1179, o23x1081, o23x1187, o23x1227, o23x1345, o23x1351, o23x1352, o23x1212,
    o23x1807, o23x1808, o23x1809, o23x1717, o23x1198, o23x1810, o23x1606, o23x1365, o23x1361,
    o23x1811, o23x1164, o23x1563, o23x1141, o23x1166, o23x1812] q23x1f3Part0004 q23x1f3Part0021
    q23x1f3Part0038 q23x1f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0061 : Tree := (.leaf [o23x1154, o23x1191, o23x955,
   o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0062 : Tree := (.leaf [o23x1154,o23x1191,o23x1035,o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0063 : Tree := (.leaf
    [o23x1503,o23x1330,o23x955,o23x1690,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0064 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0065 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0066 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0067 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0068 : Tree := (.split [o23x1154, o23x1191, o23x1503,
    o23x1115, o23x1500, o23x1350, o23x1657, o23x1097,
   o23x1159, o23x1816, o23x1828] q23x1f3Part0064 q23x1f3Part0065 q23x1f3Part0066
    q23x1f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0069 : Tree := (.split [o23x1119, o23x1036, o23x1331,
    o23x1092, o23x1038, o23x1077, o23x1211, o23x1288,
   o23x1225, o23x1806, o23x1708, o23x1345, o23x1609, o23x1212, o23x1596, o23x1822, o23x1306,
   o23x1823, o23x1581, o23x1600, o23x1137, o23x1282, o23x1702, o23x1824, o23x1222, o23x1825,
   o23x1826, o23x1827, o23x1148, o23x1149, o23x1224] q23x1f3Part0061 q23x1f3Part0062
    q23x1f3Part0063 q23x1f3Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0070 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0071 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0072 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0073 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0074 : Tree := (.split [o23x1154, o23x1191, o23x1119,
   o23x1115, o23x1500, o23x1225, o23x1286, o23x1351, o23x1542, o23x1833, o23x1834] q23x1f3Part0070
    q23x1f3Part0071 q23x1f3Part0072 q23x1f3Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0075 : Tree := (.leaf
    [o23x1119,o23x1330,o23x1331,o23x1368,o23x1690])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0076 : Tree := (.leaf [o23x1154,o23x1191,o23x1430,o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0077 : Tree := (.leaf [o23x1154,o23x1191,o23x1367,o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0078 : Tree := (.split [o23x1503, o23x1431, o23x1487,
    o23x1691, o23x1433, o23x1658, o23x1350, o23x1595,
   o23x1473, o23x1227, o23x1829, o23x1830, o23x1352, o23x1212, o23x1596, o23x1514, o23x1515,
   o23x1823, o23x1831, o23x1576, o23x1342, o23x1577, o23x1598, o23x1599, o23x1653, o23x1525,
   o23x1218, o23x1826, o23x1204, o23x1832, o23x1680] q23x1f3Part0074 q23x1f3Part0075
    q23x1f3Part0076 q23x1f3Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0082 : Tree := (.leaf [o23x1329])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0083 : Tree := (.split [o23x1069, o23x1211, o23x1350,
    o23x1079, o23x1463, o23x1011, o23x1600] q23x1f3Part0079 q23x1f3Part0080 q23x1f3Part0081
    q23x1f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0084 : Tree := (.leaf [o23x1069,o23x1079,o23x1240])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0085 : Tree := (.leaf [o23x1433,o23x1069,o23x1182])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0086 : Tree := (.leaf [o23x1433,o23x1505])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0087 : Tree := (.leaf [o23x1069,o23x1011,o23x1607])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0088 : Tree := (.split
    [o23x1211,o23x1350,o23x1463,o23x1227,o23x1339] q23x1f3Part0084 q23x1f3Part0085
    q23x1f3Part0086 q23x1f3Part0087)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0089 : Tree := (.leaf [o23x1463,o23x1011])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0090 : Tree := (.leaf [o23x1433,o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0091 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0092 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0093 : Tree := (.split
    [o23x1431,o23x1350,o23x1505,o23x1379,o23x1607,o23x1533] q23x1f3Part0089 q23x1f3Part0090
    q23x1f3Part0091 q23x1f3Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0094 : Tree := (.leaf [o23x1211])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0095 : Tree := (.leaf [o23x1211])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0096 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0097 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0098 : Tree := (.split [o23x1487,o23x1069,o23x1011]
    q23x1f3Part0094 q23x1f3Part0095 q23x1f3Part0096 q23x1f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0099 : Tree := (.split [o23x1503, o23x1119, o23x1369,
   o23x1500, o23x1317, o23x1326, o23x1470, o23x1081, o23x1157, o23x1807, o23x1840, o23x1808,
   o23x1695, o23x1348, o23x1817, o23x1819, o23x1365, o23x1141, o23x1166, o23x1619, o23x1818,
   o23x1820] q23x1f3Part0083 q23x1f3Part0088 q23x1f3Part0093 q23x1f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0100 : Tree := (.leaf [o23x1038, o23x1317, o23x1819,
    o23x1820])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0101 : Tree := (.leaf [o23x1038,o23x1820])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0102 : Tree := (.leaf [o23x1431,o23x1487,o23x1446])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0103 : Tree := (.leaf
    [o23x1431,o23x1317,o23x1470,o23x1584,o23x1533])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0104 : Tree := (.split [o23x1369, o23x1326, o23x1187,
    o23x1817, o23x1833, o23x1182, o23x1818] q23x1f3Part0100 q23x1f3Part0101 q23x1f3Part0102
    q23x1f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0105 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0106 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0107 : Tree := (.leaf [o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0108 : Tree := (.leaf [o23x1439,o23x1446])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0109 : Tree := (.split [o23x1538,o23x1487,o23x1833]
    q23x1f3Part0105 q23x1f3Part0106 q23x1f3Part0107 q23x1f3Part0108)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0110 : Tree := (.leaf
    [o23x1431,o23x1487,o23x1439,o23x1505,o23x1446])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0111 : Tree := (.leaf [o23x1695])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0112 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0113 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0114 : Tree := (.leaf [o23x1487])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0115 : Tree := (.split [o23x1431, o23x1369, o23x1326,
    o23x1470, o23x1505, o23x1379, o23x1584, o23x1533] q23x1f3Part0111 q23x1f3Part0112
    q23x1f3Part0113 q23x1f3Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0116 : Tree := (.split [o23x1503, o23x1119, o23x1500,
    o23x1433, o23x1350, o23x1081, o23x1227, o23x1351,
   o23x1321, o23x1807, o23x1112, o23x1808, o23x1478, o23x1348, o23x1198, o23x1365, o23x1141]
    q23x1f3Part0104 q23x1f3Part0109 q23x1f3Part0110 q23x1f3Part0115)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0117 : Tree := (.leaf [o23x1119,
   o23x1807, o23x1141])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0118 : Tree := (.leaf [o23x1807])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0119 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0120 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0121 : Tree := (.leaf [o23x1141])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0122 : Tree := (.split [o23x1119,o23x1524] q23x1f3Part0118
    q23x1f3Part0119 q23x1f3Part0120 q23x1f3Part0121)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0124 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0125 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0127 : Tree := (.split [o23x1367,o23x1524] q23x1f3Part0123
    q23x1f3Part0124 q23x1f3Part0125 q23x1f3Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0128 : Tree := (.leaf [o23x1695])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0131 : Tree := (.leaf [o23x1682])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0132 : Tree := (.split [o23x1367,o23x1704] q23x1f3Part0128
    q23x1f3Part0129 q23x1f3Part0130 q23x1f3Part0131)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0133 : Tree := (.split [o23x1431, o23x1707, o23x1487,
    o23x1500, o23x1433, o23x1326, o23x1350, o23x1505,
   o23x1446, o23x1351, o23x1510, o23x1542, o23x1228, o23x1603, o23x1483] q23x1f3Part0117
    q23x1f3Part0122 q23x1f3Part0127 q23x1f3Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0134 : Tree := (.leaf [o23x1119, o23x1682, o23x1157])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0135 : Tree := (.leaf [o23x1119,o23x1157,o23x1704])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0136 : Tree := (.leaf [o23x1367,o23x1682,o23x1704])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0137 : Tree := (.leaf [o23x1119,o23x1682,o23x1704])
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0138 : Tree := (.split [o23x1503, o23x1431, o23x1487,
    o23x1369, o23x1500, o23x1326, o23x1470, o23x1505,
   o23x1011, o23x1542, o23x1112, o23x1695, o23x1717, o23x1841, o23x1828, o23x1482] q23x1f3Part0134
    q23x1f3Part0135 q23x1f3Part0136 q23x1f3Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0139 : Tree := (.split [o23x1154, o23x1191, o23x1094,
    o23x1436, o23x1595, o23x1225, o23x1708, o23x1097,
   o23x1572, o23x1474, o23x1609, o23x1829, o23x1560, o23x1830, o23x1564, o23x1596, o23x1814,
   o23x1815, o23x1549, o23x1177, o23x1835, o23x1836, o23x1718, o23x1214, o23x1837, o23x1550,
   o23x1526, o23x1838, o23x1363, o23x1839, o23x1591] q23x1f3Part0099 q23x1f3Part0116
    q23x1f3Part0133 q23x1f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x1f3Part0140 : Tree := (.split [] q23x1f3Part0060 q23x1f3Part0069
    q23x1f3Part0078 q23x1f3Part0139)

/-- Generated certificate tree. -/
noncomputable def q23x1f3 : Tree := q23x1f3Part0140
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
