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
noncomputable def q23x1f5Part0000 : Tree := (.leaf [o23x1497, o23x1247, o23x1281])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0001 : Tree := (.leaf [o23x955,o23x1247,o23x1281])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0002 : Tree := (.leaf [o23x1497,o23x1247,o23x1540])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0003 : Tree := (.leaf [o23x1497,o23x1540,o23x1281])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0004 : Tree := (.split [o23x1109, o23x1035,
    o23x1093, o23x1244, o23x960, o23x1095, o23x1078, o23x1248, o23x1121, o23x1264, o23x1160,
    o23x1297, o23x1268, o23x1752, o23x1199, o23x1088] q23x1f5Part0000 q23x1f5Part0001
    q23x1f5Part0002 q23x1f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0005 : Tree := (.leaf [o23x1247])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0007 : Tree := (.leaf [o23x1268])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0009 : Tree := (.split [o23x955,
   o23x1281] q23x1f5Part0005 q23x1f5Part0006 q23x1f5Part0007 q23x1f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0011 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0013 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0014 : Tree := (.split [o23x955,o23x1130] q23x1f5Part0010
    q23x1f5Part0011 q23x1f5Part0012 q23x1f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0015 : Tree := (.leaf [o23x1497,o23x1763,o23x1535])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0016 : Tree := (.leaf [o23x1535])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0017 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0018 : Tree := (.leaf [o23x1763])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0019 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0020 : Tree := (.split [o23x1497,o23x1130] q23x1f5Part0016
    q23x1f5Part0017 q23x1f5Part0018 q23x1f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0021 : Tree := (.split [o23x1035, o23x1284, o23x1093,
    o23x1244, o23x1037, o23x1095, o23x1207, o23x1121,
   o23x1096, o23x1050, o23x1160, o23x1127, o23x1197, o23x1594, o23x1087] q23x1f5Part0009
    q23x1f5Part0014 q23x1f5Part0015 q23x1f5Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0022 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0023 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0024 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0025 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0026 : Tree := (.split [o23x1093, o23x1462, o23x1248]
    q23x1f5Part0022 q23x1f5Part0023 q23x1f5Part0024 q23x1f5Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0027 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0028 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0029 : Tree := (.leaf [o23x1248,o23x1070])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0030 : Tree := (.leaf [o23x1037,o23x1070])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0031 : Tree := (.split
    [o23x1035,o23x1207,o23x1121,o23x970,o23x1143,o23x1203] q23x1f5Part0027 q23x1f5Part0028
    q23x1f5Part0029 q23x1f5Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0032 : Tree := (.leaf [o23x995])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0036 : Tree := (.split
    [o23x1207,o23x1578,o23x1462,o23x1248,o23x1471,o23x1070,o23x1196] q23x1f5Part0032
    q23x1f5Part0033 q23x1f5Part0034 q23x1f5Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0037 : Tree := (.leaf [o23x1462,o23x1248,o23x1203])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0038 : Tree := (.leaf [o23x1037,o23x1121])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0039 : Tree := (.leaf [o23x1462,o23x1471,o23x1675])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0040 : Tree := (.leaf [o23x1037,o23x1462,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0041 : Tree := (.split
    [o23x1207,o23x1578,o23x1070,o23x1593,o23x1641] q23x1f5Part0037 q23x1f5Part0038
    q23x1f5Part0039 q23x1f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0042 : Tree := (.split [o23x1497, o23x1109, o23x1256,
    o23x1244, o23x960, o23x1095, o23x1078, o23x1540,
   o23x1475, o23x1770, o23x1721, o23x1763, o23x1268, o23x1727, o23x1754, o23x1654, o23x1663,
   o23x1765, o23x1314, o23x1766, o23x1535, o23x1553] q23x1f5Part0026 q23x1f5Part0031
    q23x1f5Part0036 q23x1f5Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0043 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0044 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0045 : Tree := (.leaf [o23x1268])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0046 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0047 : Tree := (.split [o23x1035, o23x1244, o23x960,
    o23x1078, o23x1121, o23x970, o23x1215, o23x1143] q23x1f5Part0043 q23x1f5Part0044
    q23x1f5Part0045 q23x1f5Part0046)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0048 : Tree := (.leaf
    [o23x1035,o23x1093,o23x1039,o23x1121,o23x1050])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0049 : Tree := (.leaf [o23x1035,
   o23x1256, o23x1078, o23x1215, o23x1143])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0050 : Tree := (.leaf [o23x1035,o23x1093,o23x1050])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0051 : Tree := (.leaf [o23x1256,o23x1432,o23x1727,o23x1765])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0052 : Tree := (.leaf [o23x1432,o23x1765])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0053 : Tree := (.split [o23x1244, o23x960, o23x1569,
    o23x1754, o23x1766, o23x1565, o23x1908] q23x1f5Part0049 q23x1f5Part0050 q23x1f5Part0051
    q23x1f5Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0054 : Tree := (.leaf [o23x1039,o23x1050])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0055 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0056 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0057 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0058 : Tree := (.split [o23x1155,o23x1093,o23x1908]
    q23x1f5Part0054 q23x1f5Part0055 q23x1f5Part0056 q23x1f5Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0059 : Tree := (.split [o23x1497, o23x1109, o23x1037,
    o23x1095, o23x1207, o23x1096, o23x1593, o23x1475,
   o23x1770, o23x1264, o23x1763, o23x1628, o23x1086, o23x1602, o23x1654, o23x1663, o23x1535]
    q23x1f5Part0047 q23x1f5Part0048 q23x1f5Part0053 q23x1f5Part0058)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0060 : Tree := (.split [o23x1276, o23x1192, o23x1294,
    o23x1277, o23x1285, o23x1193, o23x1278,
    o23x1209, o23x1184, o23x1080, o23x1181, o23x1052, o23x1904, o23x1286, o23x1287, o23x1734,
    o23x1736, o23x1194, o23x1295, o23x1583, o23x1740, o23x1562, o23x1162, o23x1905, o23x1291,
    o23x1906, o23x1163, o23x1136, o23x1907, o23x1664, o23x1221] q23x1f5Part0004 q23x1f5Part0021
    q23x1f5Part0042 q23x1f5Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0061 : Tree := (.leaf [o23x1276, o23x1192, o23x955,
   o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0062 : Tree := (.leaf [o23x1154,o23x1192,o23x1036,o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0063 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0064 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0065 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0066 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0067 : Tree := (.split [o23x1276, o23x1192, o23x1497,
    o23x1095, o23x1494, o23x1285, o23x1096, o23x1708,
   o23x1160, o23x1590, o23x1908] q23x1f5Part0063 q23x1f5Part0064 q23x1f5Part0065
    q23x1f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0068 : Tree := (.leaf
    [o23x1497,o23x1260,o23x956,o23x1635,o23x1636])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0069 : Tree := (.split [o23x1109, o23x1035, o23x1261,
    o23x1093, o23x1037, o23x1076, o23x1207, o23x1277,
   o23x1193, o23x1278, o23x1657, o23x1904, o23x1593, o23x1194, o23x1579, o23x1750, o23x1909,
   o23x1598, o23x1910, o23x1131, o23x1347, o23x1587, o23x1824, o23x1911, o23x1912, o23x1204,
   o23x1827, o23x1648, o23x1150, o23x1151, o23x1206] q23x1f5Part0061 q23x1f5Part0062
    q23x1f5Part0067 q23x1f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0072 : Tree := (.leaf [o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0074 : Tree := (.split [o23x1008, o23x1462, o23x1078,
    o23x1285, o23x1193, o23x1070, o23x1587] q23x1f5Part0070 q23x1f5Part0071 q23x1f5Part0072
    q23x1f5Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0075 : Tree := (.leaf [o23x1078,o23x1070,o23x1314])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0076 : Tree := (.leaf [o23x1432,o23x1070,o23x1180])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0077 : Tree := (.leaf [o23x1008,o23x1504,o23x1586])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0078 : Tree := (.leaf [o23x1432,o23x1504])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0079 : Tree := (.split
    [o23x1462,o23x1285,o23x1193,o23x1209,o23x1268] q23x1f5Part0075 q23x1f5Part0076
    q23x1f5Part0077 q23x1f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0080 : Tree := (.leaf [o23x1193])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0081 : Tree := (.leaf [o23x1193])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0082 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0083 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0084 : Tree := (.split [o23x1486,o23x1008,o23x1462,o23x1504]
    q23x1f5Part0080 q23x1f5Part0081 q23x1f5Part0082 q23x1f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0085 : Tree := (.leaf [o23x1008,o23x1462])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0086 : Tree := (.leaf [o23x1432,o23x1462])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0087 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0088 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0089 : Tree := (.split
    [o23x1430,o23x1504,o23x1285,o23x1378,o23x1528,o23x1586] q23x1f5Part0085 q23x1f5Part0086
    q23x1f5Part0087 q23x1f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0090 : Tree := (.split [o23x1497, o23x1109, o23x1256,
   o23x1244, o23x1294, o23x1372, o23x1471, o23x1080, o23x1158, o23x1734, o23x1745, o23x1736,
   o23x1295, o23x1727, o23x1754, o23x1675, o23x1163, o23x1136, o23x1641, o23x1765, o23x1766,
   o23x1283] q23x1f5Part0074 q23x1f5Part0079 q23x1f5Part0084 q23x1f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0091 : Tree := (.leaf [o23x1244, o23x1037, o23x1727,
    o23x1765])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0092 : Tree := (.leaf [o23x1037,o23x1727])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0093 : Tree := (.leaf
    [o23x1430,o23x1244,o23x1471,o23x1528,o23x1588])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0094 : Tree := (.leaf [o23x1430,o23x1486,o23x1447])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0095 : Tree := (.split [o23x1256, o23x1372, o23x1184,
    o23x1754, o23x1180, o23x1918, o23x1766] q23x1f5Part0091 q23x1f5Part0092 q23x1f5Part0093
    q23x1f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0096 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0097 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0098 : Tree := (.leaf [o23x1440,o23x1447])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0099 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0100 : Tree := (.split [o23x1486,o23x1539,o23x1918]
    q23x1f5Part0096 q23x1f5Part0097 q23x1f5Part0098 q23x1f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0101 : Tree := (.leaf [o23x1641])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0102 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0103 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0104 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0105 : Tree := (.split [o23x1430, o23x1256, o23x1372,
    o23x1504, o23x1471, o23x1378, o23x1528, o23x1588] q23x1f5Part0101 q23x1f5Part0102
    q23x1f5Part0103 q23x1f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0106 : Tree := (.leaf
    [o23x1430,o23x1486,o23x1504,o23x1440,o23x1447])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0107 : Tree := (.split [o23x1497, o23x1109, o23x1432,
    o23x1294, o23x1285, o23x1209, o23x1080, o23x1287,
   o23x1734, o23x1102, o23x1736, o23x1249, o23x1295, o23x1136, o23x1483, o23x1221, o23x1283]
    q23x1f5Part0095 q23x1f5Part0100 q23x1f5Part0105 q23x1f5Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0108 : Tree := (.leaf [o23x1109, o23x1625, o23x1158])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0109 : Tree := (.leaf [o23x1109,o23x1158,o23x1652])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0110 : Tree := (.leaf [o23x1109,o23x1625,o23x1652])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0111 : Tree := (.leaf [o23x1368,o23x1625,o23x1652])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0112 : Tree := (.split [o23x1497, o23x1430, o23x1486,
    o23x1256, o23x1294, o23x1372, o23x1008, o23x1504,
   o23x1471, o23x1102, o23x1543, o23x1480, o23x1163, o23x1779, o23x1664, o23x1641] q23x1f5Part0108
    q23x1f5Part0109 q23x1f5Part0110 q23x1f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0113 : Tree := (.leaf [o23x1109,
   o23x1736, o23x1136])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0114 : Tree := (.leaf [o23x1736])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0115 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0116 : Tree := (.leaf [o23x1136])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0117 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0118 : Tree := (.split [o23x1109,o23x1532] q23x1f5Part0114
    q23x1f5Part0115 q23x1f5Part0116 q23x1f5Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0119 : Tree := (.leaf [o23x1136])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0121 : Tree := (.leaf [o23x1625])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0123 : Tree := (.split [o23x1368,o23x1652] q23x1f5Part0119
    q23x1f5Part0120 q23x1f5Part0121 q23x1f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0125 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0127 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0128 : Tree := (.split [o23x1368,o23x1532] q23x1f5Part0124
    q23x1f5Part0125 q23x1f5Part0126 q23x1f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0129 : Tree := (.split [o23x1430, o23x1486, o23x1656,
    o23x1256, o23x1432, o23x1294, o23x1504, o23x1285,
   o23x1287, o23x1447, o23x1543, o23x1511, o23x1478, o23x1655, o23x1210] q23x1f5Part0113
    q23x1f5Part0118 q23x1f5Part0123 q23x1f5Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0130 : Tree := (.split [o23x1276, o23x1192, o23x1095,
    o23x1207, o23x1578, o23x1649, o23x1096, o23x1657,
   o23x1566, o23x1913, o23x1559, o23x1914, o23x1593, o23x1475, o23x1569, o23x1770, o23x1763,
   o23x1579, o23x1297, o23x1915, o23x1602, o23x1916, o23x1790, o23x1178, o23x1551, o23x1785,
   o23x1201, o23x1663, o23x1917, o23x1535, o23x1553] q23x1f5Part0090 q23x1f5Part0107
    q23x1f5Part0112 q23x1f5Part0129)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0131 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0132 : Tree := (.leaf [o23x1093])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0133 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0134 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0135 : Tree := (.split [o23x1276, o23x1192, o23x1109,
   o23x1106, o23x1294, o23x1207, o23x1287, o23x1352, o23x1543, o23x1199, o23x1918] q23x1f5Part0131
    q23x1f5Part0132 q23x1f5Part0133 q23x1f5Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0136 : Tree := (.leaf
    [o23x1109,o23x1260,o23x1261,o23x1367,o23x1635])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0137 : Tree := (.leaf [o23x1276,o23x1192,o23x1367,o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0138 : Tree := (.leaf [o23x1276,o23x1191,o23x1431,o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0139 : Tree := (.split [o23x1497, o23x1430, o23x1486,
    o23x1636, o23x1432, o23x1578, o23x1285, o23x1649,
   o23x1472, o23x1209, o23x1286, o23x1913, o23x1914, o23x1194, o23x1579, o23x1512, o23x1513,
   o23x1581, o23x1576, o23x1274, o23x1577, o23x1919, o23x1910, o23x1582, o23x1196, o23x1705,
   o23x1531, o23x1222, o23x1911, o23x1781, o23x1920] q23x1f5Part0135 q23x1f5Part0136
    q23x1f5Part0137 q23x1f5Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x1f5Part0140 : Tree := (.split [] q23x1f5Part0060 q23x1f5Part0069
    q23x1f5Part0130 q23x1f5Part0139)

/-- Generated certificate tree. -/
noncomputable def q23x1f5 : Tree := q23x1f5Part0140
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
