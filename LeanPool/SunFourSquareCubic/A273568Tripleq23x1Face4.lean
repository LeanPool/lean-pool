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


/-- Subdivision tree `q23x1f4` for the tripleq23x1face4 case. -/
noncomputable def q23x1f4_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0004 : Tree := (.split [o23x1103] q23x1f4_part_0000
    q23x1f4_part_0001 q23x1f4_part_0002 q23x1f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0005 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0006 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0008 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0009 : Tree := (.split [o23x998] q23x1f4_part_0005
    q23x1f4_part_0006 q23x1f4_part_0007 q23x1f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0014 : Tree := (.split [o23x1103] q23x1f4_part_0010
    q23x1f4_part_0011 q23x1f4_part_0012 q23x1f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0015 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0016 : Tree := (.leaf [o23x998,o23x1808])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0017 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0018 : Tree := (.leaf [o23x1387,o23x990])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0019 : Tree := (.split [] q23x1f4_part_0015 q23x1f4_part_0016
    q23x1f4_part_0017 q23x1f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0020 : Tree := (.split [o23x993, o23x994, o23x996, o23x999,
    o23x957, o23x1000,
    o23x1732, o23x1733, o23x960, o23x1003, o23x1006, o23x1410, o23x1013, o23x1172, o23x1014,
    o23x970, o23x1022, o23x977, o23x1025, o23x1026, o23x978, o23x984, o23x1067, o23x988]
    q23x1f4_part_0004 q23x1f4_part_0009 q23x1f4_part_0014 q23x1f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0021 : Tree := (.leaf [o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0022 : Tree := (.leaf [o23x1115])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0025 : Tree := (.split [o23x993, o23x1036, o23x996, o23x960,
    o23x1017] q23x1f4_part_0021 q23x1f4_part_0022 q23x1f4_part_0023 q23x1f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0026 : Tree := (.leaf [o23x993,o23x1119,o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0027 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0028 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0029 : Tree := (.leaf [o23x1387])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0030 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0031 : Tree := (.split
    [o23x993,o23x996,o23x1732,o23x960,o23x1410,o23x1022,o23x1293] q23x1f4_part_0027
    q23x1f4_part_0028 q23x1f4_part_0029 q23x1f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0032 : Tree := (.leaf [o23x1119,o23x1036,o23x1733,o23x1375])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0033 : Tree := (.split [o23x994, o23x1328, o23x995, o23x957,
    o23x1000, o23x1719, o23x1002, o23x1006, o23x1320,
   o23x1013, o23x1014, o23x1173, o23x1116, o23x1016, o23x1807, o23x1112, o23x1808, o23x977,
   o23x1025, o23x978, o23x984, o23x1851, o23x985, o23x1067, o23x988, o23x990, o23x1183]
    q23x1f4_part_0025 q23x1f4_part_0026 q23x1f4_part_0031 q23x1f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0034 : Tree := (.leaf [o23x960, o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0035 : Tree := (.leaf [o23x960,o23x1807])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0036 : Tree := (.leaf [o23x960,o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0037 : Tree := (.leaf [o23x1852,o23x1427])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0038 : Tree := (.split [o23x993, o23x994, o23x1103, o23x996,
    o23x1732, o23x1024, o23x1387, o23x1025, o23x1026,
   o23x1426, o23x988] q23x1f4_part_0034 q23x1f4_part_0035 q23x1f4_part_0036 q23x1f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0039 : Tree := (.leaf [o23x960, o23x1808,
   o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0040 : Tree := (.leaf [o23x960,o23x1808,o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0041 : Tree := (.leaf [o23x1405,o23x960,o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0042 : Tree := (.leaf [o23x1840,o23x1808])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0043 : Tree := (.split [o23x993, o23x994, o23x957,
   o23x1410, o23x1013, o23x1022, o23x984, o23x1067, o23x988, o23x1293] q23x1f4_part_0039
    q23x1f4_part_0040 q23x1f4_part_0041 q23x1f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0044 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0045 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0046 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0047 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0048 : Tree := (.split [o23x994, o23x1328, o23x995, o23x957,
    o23x1000, o23x1002, o23x1808, o23x1067, o23x1859] q23x1f4_part_0044 q23x1f4_part_0045
    q23x1f4_part_0046 q23x1f4_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0049 : Tree := (.leaf [o23x993, o23x1103, o23x988])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0050 : Tree := (.leaf [o23x993,o23x1808])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0051 : Tree := (.leaf [o23x993,o23x1103,o23x988])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0052 : Tree := (.leaf [o23x1273,o23x1448,o23x1520,o23x1860])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0053 : Tree := (.split [o23x994, o23x995, o23x1490, o23x1405,
    o23x1000, o23x1317, o23x1443, o23x1252, o23x1022,
   o23x1666, o23x1067, o23x1634, o23x1186] q23x1f4_part_0049 q23x1f4_part_0050 q23x1f4_part_0051
    q23x1f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0054 : Tree := (.leaf [o23x1328, o23x1067])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0055 : Tree := (.leaf [o23x1119,o23x1707])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0056 : Tree := (.leaf
    [o23x1252,o23x1022,o23x1568,o23x1067,o23x1634])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0057 : Tree := (.leaf [o23x1503,o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0058 : Tree := (.split [o23x994, o23x1490, o23x1000,
    o23x1317, o23x1273, o23x1319, o23x1443, o23x1840,
   o23x1808, o23x1520, o23x1666] q23x1f4_part_0054 q23x1f4_part_0055 q23x1f4_part_0056
    q23x1f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0059 : Tree := (.split [o23x996, o23x1732, o23x1719,
    o23x1733, o23x1853, o23x1006, o23x1470, o23x961, o23x1079,
   o23x1375, o23x1332, o23x1380, o23x1116, o23x1499, o23x1807, o23x1669, o23x1387, o23x1854,
   o23x1855, o23x1810, o23x1856, o23x1851, o23x1710, o23x1424, o23x1679, o23x1857, o23x1068,
   o23x1426, o23x1858, o23x1152, o23x1183, o23x1300] q23x1f4_part_0043 q23x1f4_part_0048
    q23x1f4_part_0053 q23x1f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0060 : Tree := (.split [o23x1113, o23x1258, o23x1100,
    o23x1329, o23x1001, o23x1735, o23x1326,
    o23x1246, o23x1007, o23x1682, o23x1041, o23x1409, o23x1762, o23x1010, o23x1842, o23x1011,
    o23x1491, o23x1692, o23x1495, o23x966, o23x1693, o23x1072, o23x1054, o23x1114, o23x1303,
    o23x1821, o23x1416, o23x1018, o23x1843, o23x1023, o23x1844, o23x1304, o23x1845, o23x1846,
    o23x1847, o23x1848, o23x1423, o23x1849, o23x1099, o23x1798, o23x1701, o23x1799, o23x1820,
    o23x1327, o23x991, o23x1850] q23x1f4_part_0020 q23x1f4_part_0033 q23x1f4_part_0038
    q23x1f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0061 : Tree := (.leaf [o23x994, o23x1328,
   o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0062 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0063 : Tree := (.leaf [o23x1081,o23x1338,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0064 : Tree := (.leaf [o23x1258])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0065 : Tree := (.leaf [o23x1081,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0066 : Tree := (.split [o23x1331, o23x1707, o23x1868,
    o23x1048, o23x1173, o23x1050, o23x1267, o23x1810,
   o23x1146] q23x1f4_part_0062 q23x1f4_part_0063 q23x1f4_part_0064 q23x1f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0067 : Tree := (.leaf [o23x994, o23x1733,
   o23x1010, o23x1173])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0068 : Tree := (.leaf
    [o23x1010,o23x1048,o23x1173,o23x1869,o23x1146])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0069 : Tree := (.leaf [o23x994,o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0070 : Tree := (.leaf [o23x1733,o23x1810,o23x1679])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0071 : Tree := (.split [o23x1328, o23x1258, o23x1707,
    o23x1000, o23x1375, o23x988] q23x1f4_part_0067 q23x1f4_part_0068 q23x1f4_part_0069
    q23x1f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0072 : Tree := (.leaf [o23x1258, o23x1331, o23x1048,
    o23x1344])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0073 : Tree := (.leaf
    [o23x1331,o23x1364,o23x1868,o23x1048,o23x1081,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0074 : Tree := (.leaf [o23x1258,o23x1364,o23x1375,o23x1344])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0075 : Tree := (.leaf
    [o23x1331,o23x1364,o23x1868,o23x1081,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0076 : Tree := (.split [o23x1707, o23x1608, o23x1491,
    o23x1173, o23x1870, o23x1810, o23x1606, o23x1710,
   o23x1869, o23x1146] q23x1f4_part_0072 q23x1f4_part_0073 q23x1f4_part_0074 q23x1f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0077 : Tree := (.split [o23x1113, o23x1036, o23x1329,
    o23x1115, o23x957,
   o23x958, o23x1719, o23x1077, o23x1006, o23x961, o23x1041, o23x1079, o23x1288, o23x963,
   o23x1865, o23x1045, o23x1014, o23x1049, o23x1051, o23x1321, o23x1082, o23x1290, o23x1866,
   o23x1195, o23x1089, o23x1327, o23x1867, o23x1064, o23x1315] q23x1f4_part_0061 q23x1f4_part_0066
    q23x1f4_part_0071 q23x1f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0078 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0079 : Tree := (.leaf [o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0080 : Tree := (.leaf [o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0081 : Tree := (.leaf [o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0082 : Tree := (.split [o23x1113, o23x1707, o23x1364,
    o23x1719, o23x1040, o23x1045, o23x1048,
   o23x1212, o23x1338] q23x1f4_part_0078 q23x1f4_part_0079 q23x1f4_part_0080 q23x1f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0083 : Tree := (.leaf [o23x1113, o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0084 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0085 : Tree := (.leaf [o23x1503,o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0086 : Tree := (.leaf [o23x1503,o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0087 : Tree := (.split [o23x1364, o23x961, o23x1045,
    o23x1048, o23x1050, o23x1187, o23x1351, o23x1126,
   o23x1212, o23x1365, o23x1363, o23x1315] q23x1f4_part_0083 q23x1f4_part_0084 q23x1f4_part_0085
    q23x1f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0088 : Tree := (.leaf [o23x1048, o23x1338])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0089 : Tree := (.leaf [o23x1503,o23x1187])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0090 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0091 : Tree := (.leaf [o23x1503,o23x1187])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0092 : Tree := (.split [o23x1113, o23x1707, o23x1364,
    o23x1719, o23x1871, o23x1045, o23x1212, o23x1814,
   o23x1363] q23x1f4_part_0088 q23x1f4_part_0089 q23x1f4_part_0090 q23x1f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0093 : Tree := (.leaf
    [o23x1503,o23x1113,o23x1364,o23x1187,o23x1212,o23x1814,o23x1365])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0094 : Tree := (.split [o23x1036, o23x1330, o23x1331,
    o23x1092, o23x1115, o23x957, o23x1077, o23x1120,
   o23x1211, o23x1041, o23x1079, o23x1288, o23x963, o23x1463, o23x1868, o23x1014, o23x1049,
   o23x1357, o23x1279, o23x1173, o23x1081, o23x1051, o23x1345, o23x967, o23x1346, o23x1082,
   o23x1335, o23x1360, o23x1810, o23x1606, o23x983, o23x1089, o23x1166, o23x1834, o23x1064,
   o23x1400] q23x1f4_part_0082 q23x1f4_part_0087 q23x1f4_part_0092 q23x1f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0095 : Tree := (.leaf [o23x1036,
   o23x1328, o23x1000, o23x1010])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0096 : Tree := (.leaf [o23x1036,o23x1328,o23x1000])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0097 : Tree := (.leaf
    [o23x1328,o23x1490,o23x1077,o23x1409,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0098 : Tree := (.leaf [o23x1503,o23x1077])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0099 : Tree := (.split [o23x1258, o23x1156, o23x957,
    o23x1732,
   o23x1733, o23x1866, o23x1023, o23x1848, o23x1424, o23x990, o23x1183] q23x1f4_part_0095
    q23x1f4_part_0096 q23x1f4_part_0097 q23x1f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0100 : Tree := (.leaf [o23x1036, o23x1258])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0101 : Tree := (.leaf [o23x1036,o23x1331])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0102 : Tree := (.leaf [o23x1258,o23x1733])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0103 : Tree := (.leaf [o23x1258,o23x1331])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0104 : Tree := (.split [o23x1503, o23x1156, o23x1364,
    o23x1557, o23x1814, o23x1876, o23x1023, o23x1817,
   o23x1877, o23x1315, o23x1183] q23x1f4_part_0100 q23x1f4_part_0101 q23x1f4_part_0102
    q23x1f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0105 : Tree := (.leaf [o23x1023,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0107 : Tree := (.leaf [o23x1023,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0109 : Tree := (.split
    [o23x1503,o23x994,o23x1733,o23x1814,o23x1520] q23x1f4_part_0105 q23x1f4_part_0106
    q23x1f4_part_0107 q23x1f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0110 : Tree := (.leaf [o23x1156, o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0111 : Tree := (.leaf [o23x1331,o23x1156])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0112 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0113 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0114 : Tree := (.split [o23x1503, o23x1258, o23x1733,
    o23x1375, o23x1557, o23x1814, o23x1840, o23x1520,
   o23x1817] q23x1f4_part_0110 q23x1f4_part_0111 q23x1f4_part_0112 q23x1f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0115 : Tree := (.split [o23x1113, o23x1707, o23x1329,
    o23x996, o23x1115, o23x958, o23x1719, o23x1608, o23x1006,
   o23x1871, o23x1041, o23x1079, o23x1463, o23x1491, o23x1872, o23x1380, o23x1303, o23x1808,
   o23x1105, o23x1082, o23x1870, o23x1716, o23x1873, o23x1854, o23x1810, o23x1874, o23x1710,
   o23x1869, o23x1867, o23x1875, o23x991] q23x1f4_part_0099 q23x1f4_part_0104 q23x1f4_part_0109
    q23x1f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0116 : Tree := (.leaf [o23x1036, o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0117 : Tree := (.leaf [o23x1036,o23x1187,o23x1365])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0118 : Tree := (.leaf [o23x996,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0119 : Tree := (.leaf [o23x996,o23x1537])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0120 : Tree := (.split [o23x1113, o23x1329, o23x1156,
    o23x1719, o23x1871, o23x1868, o23x1081, o23x1212, o23x983] q23x1f4_part_0116 q23x1f4_part_0117
    q23x1f4_part_0118 q23x1f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0121 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0122 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0123 : Tree := (.leaf [o23x996,o23x1719,o23x1871,o23x1880])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0124 : Tree := (.leaf
    [o23x996,o23x1690,o23x1120,o23x1595,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0125 : Tree := (.split [o23x1113, o23x1878, o23x1868,
    o23x1081, o23x1187, o23x1227, o23x1212, o23x1346,
   o23x1365, o23x1141, o23x986, o23x1879, o23x1537] q23x1f4_part_0121 q23x1f4_part_0122
    q23x1f4_part_0123 q23x1f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0126 : Tree := (.leaf [o23x1854, o23x1874])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0127 : Tree := (.leaf [o23x1081,o23x1365])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0128 : Tree := (.leaf [o23x1690,o23x1365])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0129 : Tree := (.leaf [o23x1690,o23x1081])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0130 : Tree := (.split [o23x1113, o23x1329, o23x996,
    o23x1719, o23x1733, o23x1672, o23x1881, o23x1880,
   o23x1537] q23x1f4_part_0126 q23x1f4_part_0127 q23x1f4_part_0128 q23x1f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0131 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0132 : Tree := (.leaf [o23x1113,o23x1097])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0133 : Tree := (.leaf [o23x1097])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0134 : Tree := (.leaf [o23x1097,o23x986])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0135 : Tree := (.split [o23x1329, o23x996, o23x1690,
    o23x1878, o23x1595, o23x1081, o23x1600, o23x1365,
   o23x1714, o23x1881, o23x1880, o23x1698, o23x1457, o23x1882] q23x1f4_part_0131 q23x1f4_part_0132
    q23x1f4_part_0133 q23x1f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0136 : Tree := (.split [o23x1503, o23x1330, o23x1331,
    o23x1115, o23x957, o23x1369, o23x1364, o23x1608,
   o23x1470, o23x1211, o23x1079, o23x1463, o23x1011, o23x1225, o23x1557, o23x1541, o23x1351,
   o23x1814, o23x1840, o23x1876, o23x1360, o23x1718, o23x1717, o23x1135, o23x1550, o23x1817,
   o23x1819, o23x982, o23x1363, o23x1361, o23x1166, o23x1877, o23x1867, o23x1366] q23x1f4_part_0120
    q23x1f4_part_0125 q23x1f4_part_0130 q23x1f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0137 : Tree := (.split [o23x1119, o23x1002, o23x1317,
    o23x1326, o23x1273, o23x1069, o23x1319, o23x1320,
   o23x1226, o23x1175, o23x1807, o23x1821, o23x1861, o23x1058, o23x1336, o23x1059, o23x1322,
   o23x974, o23x1862, o23x1024, o23x1419, o23x1228, o23x1216, o23x1343, o23x1846, o23x1863,
   o23x1813, o23x1856, o23x1339, o23x1699, o23x1818, o23x1324, o23x1864, o23x1316, o23x1325,
   o23x1362, o23x1152, o23x1300] q23x1f4_part_0077 q23x1f4_part_0094 q23x1f4_part_0115
    q23x1f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0138 : Tree := (.leaf [o23x1372, o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0139 : Tree := (.leaf [o23x1024,o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0140 : Tree := (.leaf [o23x1372,o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0141 : Tree := (.leaf [o23x1372,o23x1814])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0142 : Tree := (.split [o23x993, o23x1113, o23x1103,
    o23x1329, o23x1735, o23x1023, o23x1384,
   o23x1427, o23x1428, o23x991, o23x1429] q23x1f4_part_0138 q23x1f4_part_0139 q23x1f4_part_0140
    q23x1f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0143 : Tree := (.leaf [o23x993, o23x1103, o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0144 : Tree := (.leaf [o23x1646,o23x1843,o23x1067,o23x1152])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0145 : Tree := (.leaf [o23x993,o23x1103,o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0146 : Tree := (.leaf [o23x1103,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0147 : Tree := (.split [o23x1113, o23x1100,
   o23x1259, o23x1405, o23x1000, o23x1326, o23x1041, o23x1448, o23x1252, o23x1571, o23x1327,
   o23x1634, o23x1300] q23x1f4_part_0143 q23x1f4_part_0144 q23x1f4_part_0145 q23x1f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0148 : Tree := (.leaf [o23x1448, o23x1252, o23x1327,
    o23x1634, o23x1183])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0149 : Tree := (.leaf [o23x1503,o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0150 : Tree := (.leaf [o23x998,o23x1448])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0151 : Tree := (.leaf [o23x1503,o23x1349])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0152 : Tree := (.split [o23x1113, o23x1100, o23x1405,
    o23x1326, o23x1041, o23x1011, o23x1646, o23x1821,
   o23x1815, o23x1152, o23x1300] q23x1f4_part_0148 q23x1f4_part_0149 q23x1f4_part_0150
    q23x1f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0153 : Tree := (.leaf [o23x1000, o23x1372, o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0154 : Tree := (.leaf [o23x1821,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0155 : Tree := (.leaf [o23x1372,o23x1815,o23x1404])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0156 : Tree := (.leaf [o23x1372,o23x1815,o23x1388])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0157 : Tree := (.split [o23x1113, o23x1103, o23x1369,
    o23x1407, o23x1007, o23x1448, o23x1384, o23x1662,
   o23x1389, o23x1327] q23x1f4_part_0153 q23x1f4_part_0154 q23x1f4_part_0155 q23x1f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0158 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0159 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0160 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0161 : Tree := (.leaf [o23x1503])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0162 : Tree := (.split [o23x1113, o23x1259, o23x998,
    o23x1405, o23x1369, o23x1406, o23x1815, o23x1448,
   o23x1890] q23x1f4_part_0158 q23x1f4_part_0159 q23x1f4_part_0160 q23x1f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0163 : Tree := (.split [o23x1329, o23x1735, o23x1719,
    o23x1733, o23x1470, o23x961, o23x1079, o23x1375,
   o23x1412, o23x1887, o23x1501, o23x968, o23x1693, o23x1114, o23x1814, o23x1303, o23x1449,
   o23x1888, o23x1353, o23x1021, o23x1308, o23x1023, o23x1852, o23x1520, o23x1666, o23x1568,
   o23x1845, o23x1639, o23x1837, o23x1874, o23x1889, o23x991] q23x1f4_part_0147 q23x1f4_part_0152
    q23x1f4_part_0157 q23x1f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0168 : Tree := (.split [o23x993] q23x1f4_part_0164
    q23x1f4_part_0165 q23x1f4_part_0166 q23x1f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0169 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0170 : Tree := (.leaf [o23x1388,o23x991])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0171 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0172 : Tree := (.leaf [o23x1328,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0173 : Tree := (.split [] q23x1f4_part_0169 q23x1f4_part_0170
    q23x1f4_part_0171 q23x1f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0178 : Tree := (.split [o23x993] q23x1f4_part_0174
    q23x1f4_part_0175 q23x1f4_part_0176 q23x1f4_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0180 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0181 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0182 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0183 : Tree := (.split [o23x1328] q23x1f4_part_0179
    q23x1f4_part_0180 q23x1f4_part_0181 q23x1f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0184 : Tree := (.split [o23x1113, o23x1103, o23x1329,
    o23x1405, o23x1369, o23x1001, o23x1735, o23x1719,
   o23x1004, o23x1372, o23x1407, o23x1555, o23x1408, o23x1007, o23x1412, o23x1378, o23x1448,
   o23x1023, o23x1384, o23x1389, o23x1327, o23x1404, o23x1429] q23x1f4_part_0168 q23x1f4_part_0173
    q23x1f4_part_0178 q23x1f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0185 : Tree := (.leaf [o23x1852])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0186 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0187 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0188 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0189 : Tree := (.split [o23x1103, o23x1329, o23x1735,
    o23x1372, o23x1007, o23x1662, o23x1327] q23x1f4_part_0185 q23x1f4_part_0186 q23x1f4_part_0187
    q23x1f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0190 : Tree := (.leaf [o23x1503,o23x1431,o23x1719,o23x961])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0193 : Tree := (.leaf [o23x1328])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0194 : Tree := (.leaf [o23x1500])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0195 : Tree := (.split
    [o23x1103,o23x1431,o23x1329,o23x1372,o23x1415] q23x1f4_part_0191 q23x1f4_part_0192
    q23x1f4_part_0193 q23x1f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0196 : Tree := (.leaf [o23x1503,o23x1103,o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0197 : Tree := (.split [o23x1113, o23x1259, o23x998,
    o23x1405, o23x1369, o23x1733, o23x1406, o23x1407,
   o23x1408, o23x1682, o23x1412, o23x1501, o23x1413, o23x1561, o23x1814, o23x1334, o23x1815,
   o23x1448, o23x1023, o23x1384, o23x1388, o23x1568, o23x1389, o23x1845, o23x1391, o23x1428,
   o23x1404] q23x1f4_part_0189 q23x1f4_part_0190 q23x1f4_part_0195 q23x1f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0198 : Tree := (.split [o23x994, o23x1490, o23x996, o23x997,
    o23x999, o23x1732, o23x1317, o23x1118, o23x1720,
   o23x1319, o23x1871, o23x1410, o23x1012, o23x1443, o23x1320, o23x1627, o23x1332, o23x1464,
   o23x1444, o23x1381, o23x1107, o23x1101, o23x1333, o23x1499, o23x1840, o23x1669, o23x1416,
   o23x1018, o23x1022, o23x1387, o23x1883, o23x1417, o23x1489, o23x1027, o23x1884, o23x1885,
   o23x1726, o23x1343, o23x1819, o23x1728, o23x1851, o23x1881, o23x1860, o23x1426, o23x1886,
   o23x1670] q23x1f4_part_0142 q23x1f4_part_0163 q23x1f4_part_0184 q23x1f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0199 : Tree := (.leaf [o23x1023, o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0201 : Tree := (.leaf [o23x1023,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0203 : Tree := (.split [o23x1113, o23x1119, o23x1719,
    o23x1807, o23x1568] q23x1f4_part_0199 q23x1f4_part_0200 q23x1f4_part_0201 q23x1f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0204 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0205 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0206 : Tree := (.leaf [o23x1538,o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0207 : Tree := (.leaf [o23x1538,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0208 : Tree := (.split [o23x1119, o23x997, o23x1719, o23x961,
    o23x1175, o23x1807, o23x1821, o23x1818, o23x1152] q23x1f4_part_0204 q23x1f4_part_0205
    q23x1f4_part_0206 q23x1f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0209 : Tree := (.leaf [o23x1100, o23x998, o23x1012, o23x1473,
   o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0210 : Tree := (.leaf [o23x1119,o23x1473])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0211 : Tree := (.leaf [o23x1431,o23x998,o23x1405,o23x1118])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0212 : Tree := (.leaf [o23x1431,o23x998,o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0213 : Tree := (.split [o23x1538, o23x997, o23x1369,
    o23x1735, o23x1719, o23x1673, o23x1021, o23x1022,
   o23x1388, o23x1568, o23x1899, o23x1426] q23x1f4_part_0209 q23x1f4_part_0210 q23x1f4_part_0211
    q23x1f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0214 : Tree := (.leaf [o23x997, o23x1719])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0215 : Tree := (.leaf [o23x997,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0216 : Tree := (.leaf [o23x1431,o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0217 : Tree := (.leaf [o23x1431,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0218 : Tree := (.split [o23x1119, o23x1538, o23x1094,
    o23x1175, o23x1807, o23x1900, o23x1673, o23x1568,
   o23x1818, o23x1882, o23x1426] q23x1f4_part_0214 q23x1f4_part_0215 q23x1f4_part_0216
    q23x1f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0219 : Tree := (.split [o23x994, o23x1329, o23x1349, o23x996,
    o23x1500,
   o23x1370, o23x1733, o23x1069, o23x1470, o23x1842, o23x1443, o23x1226, o23x1412, o23x1894,
   o23x968, o23x1101, o23x1669, o23x1493, o23x1815, o23x1862, o23x1353, o23x1895, o23x1387,
   o23x1896, o23x1837, o23x1854, o23x1874, o23x1485, o23x1897, o23x1362, o23x1898] q23x1f4_part_0203
    q23x1f4_part_0208 q23x1f4_part_0213 q23x1f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0220 : Tree := (.leaf [o23x1330, o23x1718])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0221 : Tree := (.leaf [o23x1330,o23x1474])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0222 : Tree := (.leaf [o23x1854,o23x1874])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0223 : Tree := (.leaf [o23x1474,o23x1718])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0224 : Tree := (.split [o23x994, o23x1331, o23x1329,
    o23x1719, o23x1733, o23x1129, o23x1846, o23x1901, o23x1316] q23x1f4_part_0220 q23x1f4_part_0221
    q23x1f4_part_0222 q23x1f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0225 : Tree := (.leaf [o23x1351])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0226 : Tree := (.leaf [o23x1351,o23x1392])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0227 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0228 : Tree := (.leaf [o23x994,o23x1351])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0229 : Tree := (.split [o23x1330, o23x1331, o23x1329,
    o23x1211, o23x1868, o23x1474, o23x1336, o23x1515,
   o23x1876, o23x1059, o23x1322, o23x1600, o23x1718, o23x1846, o23x1901] q23x1f4_part_0225
    q23x1f4_part_0226 q23x1f4_part_0227 q23x1f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0230 : Tree := (.leaf [o23x1329, o23x1673])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0231 : Tree := (.leaf [o23x1331,o23x1129])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0232 : Tree := (.leaf [o23x1431,o23x1329])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0233 : Tree := (.leaf [o23x1431,o23x1572,o23x1718])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0234 : Tree := (.split [o23x994, o23x1538, o23x996, o23x1733,
    o23x1878, o23x1474, o23x1596, o23x1390] q23x1f4_part_0230 q23x1f4_part_0231 q23x1f4_part_0232
    q23x1f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0235 : Tree := (.leaf [o23x1331, o23x1733, o23x1211,
   o23x1901])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0236 : Tree := (.leaf
    [o23x1330,o23x1331,o23x1211,o23x1505,o23x1808])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0237 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0238 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0239 : Tree := (.split [o23x994, o23x1878, o23x1868,
    o23x1572, o23x1474, o23x1609, o23x1704, o23x1596,
   o23x1902, o23x1129, o23x1718, o23x1526, o23x1392] q23x1f4_part_0235 q23x1f4_part_0236
    q23x1f4_part_0237 q23x1f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0240 : Tree := (.split [o23x1119, o23x1690, o23x1691,
    o23x1094, o23x957, o23x1369, o23x1500, o23x1069,
   o23x1470, o23x1319, o23x1350, o23x1079, o23x1595, o23x1226, o23x1097, o23x1157, o23x1175,
   o23x1807, o23x1821, o23x1307, o23x973, o23x1862, o23x1900, o23x1835, o23x1717, o23x1550,
   o23x1365, o23x1363, o23x1714, o23x1166, o23x1534, o23x1818, o23x1396, o23x1882] q23x1f4_part_0224
    q23x1f4_part_0229 q23x1f4_part_0234 q23x1f4_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0241 : Tree := (.leaf [o23x1113, o23x1329])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0242 : Tree := (.leaf [o23x1719,o23x1308,o23x1837])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0243 : Tree := (.leaf [o23x1113,o23x1719,o23x1118,o23x1561])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0244 : Tree := (.leaf [o23x1118,o23x1561,o23x1517,o23x1895])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0245 : Tree := (.split [o23x1349, o23x997, o23x998, o23x1405,
    o23x961, o23x1384] q23x1f4_part_0241 q23x1f4_part_0242 q23x1f4_part_0243 q23x1f4_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0246 : Tree := (.leaf [o23x997, o23x1094, o23x961, o23x1703])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0247 : Tree := (.leaf
    [o23x1691,o23x1094,o23x1878,o23x1474,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0248 : Tree := (.leaf [o23x997,o23x1691,o23x1435,o23x1703])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0249 : Tree := (.leaf
    [o23x1691,o23x1094,o23x1878,o23x1435,o23x1474,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0250 : Tree := (.split [o23x1349, o23x1226, o23x1101,
    o23x1561, o23x1517, o23x1353, o23x1895, o23x1214,
   o23x1837, o23x1885] q23x1f4_part_0246 q23x1f4_part_0247 q23x1f4_part_0248 q23x1f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0251 : Tree := (.leaf [o23x1113,o23x1367,o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0252 : Tree := (.leaf [o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0253 : Tree := (.leaf [o23x1474,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0254 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0255 : Tree := (.leaf [o23x1474,o23x1694,o23x1550])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0256 : Tree := (.split [o23x1349, o23x1691, o23x1878,
    o23x1435, o23x1447, o23x1561, o23x1517, o23x1837,
   o23x1687] q23x1f4_part_0252 q23x1f4_part_0253 q23x1f4_part_0254 q23x1f4_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0257 : Tree := (.split [o23x994, o23x1431, o23x996, o23x1369,
    o23x1500, o23x1370, o23x1733, o23x1408, o23x1903,
   o23x1373, o23x1658, o23x1470, o23x1438, o23x1375, o23x1443, o23x1473, o23x1412, o23x1446,
   o23x1560, o23x1684, o23x1862, o23x1452, o23x1673, o23x1022, o23x1479, o23x1589, o23x1485,
   o23x1661, o23x1899] q23x1f4_part_0245 q23x1f4_part_0250 q23x1f4_part_0251 q23x1f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0258 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0259 : Tree := (.leaf [o23x1119,o23x1572])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0260 : Tree := (.leaf [o23x1435,o23x1694])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0261 : Tree := (.leaf [o23x1119,o23x1572])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0262 : Tree := (.split [o23x994, o23x1349, o23x1094,
    o23x1733, o23x1438, o23x1842, o23x1596,
   o23x1807, o23x1717] q23x1f4_part_0258 q23x1f4_part_0259 q23x1f4_part_0260 q23x1f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0263 : Tree := (.leaf
    [o23x994,o23x1119,o23x1094,o23x1572,o23x1596,o23x1807,o23x1718])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0264 : Tree := (.leaf [o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0265 : Tree := (.leaf [o23x1717])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0266 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0267 : Tree := (.leaf [o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0268 : Tree := (.split [o23x994, o23x1349, o23x1094,
    o23x1733, o23x1435, o23x1438, o23x1441, o23x1596,
   o23x1694] q23x1f4_part_0264 q23x1f4_part_0265 q23x1f4_part_0266 q23x1f4_part_0267)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0269 : Tree := (.leaf [o23x994, o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0270 : Tree := (.leaf [o23x994,o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0271 : Tree := (.leaf [o23x994,o23x1367])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0272 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0273 : Tree := (.split [o23x1094, o23x1435, o23x1438,
    o23x1375, o23x1097, o23x1572, o23x1447, o23x1510,
   o23x1596, o23x1673, o23x1718, o23x1717] q23x1f4_part_0269 q23x1f4_part_0270 q23x1f4_part_0271
    q23x1f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0274 : Tree := (.split [o23x1431, o23x1487, o23x1690,
    o23x1691, o23x1369, o23x1500, o23x1878, o23x1408,
   o23x1069, o23x1373, o23x1658, o23x1470, o23x1505, o23x1595, o23x1443, o23x1473, o23x1379,
   o23x1446, o23x1474, o23x1829, o23x1560, o23x1713, o23x1651, o23x1561, o23x1704, o23x973,
   o23x1452, o23x1390, o23x1479, o23x1214, o23x1837, o23x1828, o23x1550, o23x1714, o23x1358,
   o23x1485] q23x1f4_part_0262 q23x1f4_part_0263 q23x1f4_part_0268 q23x1f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0275 : Tree := (.split [o23x1503, o23x1317, o23x1326,
    o23x1406, o23x1608, o23x1682, o23x1463, o23x1011,
   o23x1646, o23x1557, o23x1814, o23x1840, o23x1685, o23x1672, o23x1686, o23x1891, o23x1716,
   o23x1520, o23x1666, o23x1340, o23x1639, o23x1695, o23x1892, o23x1841, o23x1817, o23x1033,
   o23x1607, o23x1610, o23x1701, o23x1881, o23x1867, o23x1456, o23x1698, o23x1457, o23x1399,
   o23x1689, o23x1893, o23x1427] q23x1f4_part_0219 q23x1f4_part_0240 q23x1f4_part_0257
    q23x1f4_part_0274)
/-- Generated certificate helper. -/
noncomputable def q23x1f4_part_0276 : Tree := (.split [] q23x1f4_part_0060 q23x1f4_part_0137
    q23x1f4_part_0198 q23x1f4_part_0275)

/-- Generated certificate tree. -/
noncomputable def q23x1f4 : Tree := q23x1f4_part_0276
theorem okq23x1f4 : (covered 23 dirs23 (0, 4, 4) (0, 0, 1) (1, 1, 0) q23x1f4 |||
  (sunMask% [
      "1z324/4z104/408z44/2z42/100az12/28z14/1z46/1z35/5806z19/681a000100d006000004z1",
      "1/21z36/1z78/1z415/4z385/8z165/840000000001z37/24z21/8z204/2z95/80001z10/90020",
      "00000004z41/9000d00000080069000400000001az13/2z17/21z47/10200000003z221/401z43",
      "/2z65/8z127/40100000008z29/d002c00000000041002c000000058z10/8z18/802z45/108z12",
      "/18z19/8z23/80000000100c006z17/2z1060/2z195/21z26/8z347/204z10/1z262/4z210/1z2",
      "06/1z133/4z95/8c2bz22/c03z12/100c016z11/10008020001z131/8z31/108z23/2z16/100az",
      "36/az22/8z211/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
