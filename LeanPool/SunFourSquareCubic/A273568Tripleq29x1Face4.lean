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


/-- Subdivision tree `q29x1f4` for the tripleq29x1face4 case. -/
noncomputable def q29x1f4_part_0000 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0001 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0002 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0004 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0005 : Tree := (.split [o29x1247,o29x1385,o29x1292]
    q29x1f4_part_0001 q29x1f4_part_0002 q29x1f4_part_0003 q29x1f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0006 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0007 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0008 : Tree := (.leaf [o29x1247,o29x1292])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0009 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0010 : Tree := (.leaf [o29x1446])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0011 : Tree := (.split
    [o29x2123,o29x1785,o29x2225,o29x1297,o29x1385,o29x2368,o29x1339] q29x1f4_part_0007
    q29x1f4_part_0008 q29x1f4_part_0009 q29x1f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0012 : Tree := (.split [o29x1242, o29x1243, o29x1245,
    o29x1198, o29x1199, o29x2122, o29x1861, o29x1862, o29x1250,
    o29x1258, o29x2173, o29x1214, o29x2163, o29x1215, o29x1262, o29x2221, o29x1217, o29x1218,
    o29x1536, o29x1219, o29x1265, o29x1271, o29x1274, o29x1275, o29x2180, o29x1280, o29x1293,
    o29x2195, o29x2196] q29x1f4_part_0000 q29x1f4_part_0005 q29x1f4_part_0006 q29x1f4_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0013 : Tree := (.leaf [o29x1242, o29x1302, o29x1245,
   o29x1250])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0014 : Tree := (.leaf [o29x1242,o29x1485,o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0015 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0016 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0017 : Tree := (.leaf [o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0018 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0019 : Tree := (.split [o29x1242, o29x1245, o29x1862,
    o29x1250, o29x1645, o29x1208, o29x1785, o29x1218,
   o29x1271] q29x1f4_part_0015 q29x1f4_part_0016 q29x1f4_part_0017 q29x1f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0020 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0021 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0022 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0023 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0024 : Tree := (.split
    [o29x1485,o29x1302,o29x1716,o29x1210,o29x1714] q29x1f4_part_0020 q29x1f4_part_0021
    q29x1f4_part_0022 q29x1f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0025 : Tree := (.split [o29x1243, o29x1660, o29x1244,
    o29x2123, o29x1198, o29x1199, o29x1643, o29x1254,
   o29x1204, o29x1205, o29x1920, o29x1344, o29x1214, o29x2163, o29x1215, o29x1313, o29x1216,
   o29x1399, o29x1648, o29x1400, o29x1219, o29x1265, o29x1385, o29x1275, o29x1320, o29x1298,
   o29x2369, o29x2368, o29x1681, o29x1655, o29x2370, o29x1639, o29x1339, o29x1446, o29x1375,
   o29x2371, o29x1236, o29x1393, o29x2196, o29x1241] q29x1f4_part_0013 q29x1f4_part_0014
    q29x1f4_part_0019 q29x1f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0026 : Tree := (.leaf [o29x1784, o29x1458, o29x1608,
    o29x2196])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0027 : Tree := (.leaf [o29x1458,o29x1219,o29x1608,o29x2196])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0028 : Tree := (.leaf [o29x1730])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0029 : Tree := (.leaf [o29x1730])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0032 : Tree := (.split [o29x1784,o29x2222,o29x2224]
    q29x1f4_part_0028 q29x1f4_part_0029 q29x1f4_part_0030 q29x1f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0033 : Tree := (.leaf [o29x2196])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0034 : Tree := (.leaf [o29x2372])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0035 : Tree := (.leaf [o29x2372])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0036 : Tree := (.leaf [o29x2372])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0037 : Tree := (.split [o29x1784,o29x1730,o29x2224]
    q29x1f4_part_0033 q29x1f4_part_0034 q29x1f4_part_0035 q29x1f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0038 : Tree := (.split [o29x1242, o29x1243, o29x1295,
    o29x1245, o29x1249, o29x1250, o29x1785, o29x2221,
   o29x1297, o29x1265, o29x2179, o29x2180] q29x1f4_part_0026 q29x1f4_part_0027 q29x1f4_part_0032
    q29x1f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0039 : Tree := (.leaf [o29x1643, o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0040 : Tree := (.leaf [o29x1643])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0041 : Tree := (.leaf [o29x1915,o29x2372])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0042 : Tree := (.leaf [o29x1643,o29x1915])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0043 : Tree := (.split [o29x1242, o29x1243, o29x1199,
    o29x1458, o29x2268, o29x1297, o29x1265, o29x1271,
   o29x1275, o29x2368, o29x2261, o29x1339, o29x1375] q29x1f4_part_0039 q29x1f4_part_0040
    q29x1f4_part_0041 q29x1f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0044 : Tree := (.leaf [o29x1485,
   o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0045 : Tree := (.leaf [o29x1485,o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0046 : Tree := (.leaf [o29x1485,o29x1822])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0047 : Tree := (.leaf [o29x1485,o29x1822])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0048 : Tree := (.split [o29x1243, o29x1660, o29x1244,
    o29x1199, o29x1643, o29x1784, o29x1915, o29x1265,
   o29x2138, o29x2368, o29x1446, o29x1375, o29x2376, o29x1675, o29x2377] q29x1f4_part_0044
    q29x1f4_part_0045 q29x1f4_part_0046 q29x1f4_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0049 : Tree := (.leaf [o29x1242, o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0050 : Tree := (.leaf
    [o29x1242,o29x1643,o29x1458,o29x2368,o29x1375])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0051 : Tree := (.leaf [o29x1242,o29x1295,o29x1778])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0052 : Tree := (.leaf
    [o29x1551,o29x1778,o29x1716,o29x2378,o29x2291,o29x2169,o29x2377])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0053 : Tree := (.split [o29x1243, o29x1244, o29x1822,
    o29x1784, o29x2264, o29x2095, o29x1915, o29x2193,
   o29x1297, o29x1265, o29x1619, o29x2372, o29x2261, o29x2224] q29x1f4_part_0049 q29x1f4_part_0050
    q29x1f4_part_0051 q29x1f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0054 : Tree := (.leaf [o29x1660, o29x1244, o29x1199,
    o29x1297, o29x1265, o29x1375])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0055 : Tree := (.leaf
    [o29x1485,o29x2152,o29x1199,o29x1720,o29x1265,o29x2379])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0056 : Tree := (.leaf
    [o29x1778,o29x1741,o29x1744,o29x1297,o29x1755,o29x1265,o29x2378,o29x1838,o29x2380])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0057 : Tree := (.leaf [o29x1993,o29x1485,o29x1778])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0058 : Tree := (.split [o29x1243, o29x1822, o29x1473,
    o29x1643, o29x1828, o29x1784, o29x2264, o29x2095,
   o29x1915, o29x2114, o29x2291, o29x2368, o29x2228, o29x2272, o29x2350, o29x2376, o29x2169,
   o29x2377] q29x1f4_part_0054 q29x1f4_part_0055 q29x1f4_part_0056 q29x1f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0059 : Tree := (.split [o29x1245, o29x2123, o29x1862,
    o29x1250, o29x1307, o29x1644, o29x1645, o29x1920,
   o29x2173, o29x1344, o29x1785, o29x1829, o29x2318, o29x1359, o29x1864, o29x2163, o29x1313,
   o29x2221, o29x1399, o29x1730, o29x1219, o29x1833, o29x1723, o29x1385, o29x1758, o29x1280,
   o29x2373, o29x1610, o29x1699, o29x2299, o29x1801, o29x1694, o29x2081, o29x2374, o29x2370,
   o29x1335, o29x2375, o29x1233, o29x1777, o29x1810, o29x1657, o29x2371, o29x1814, o29x2196]
    q29x1f4_part_0043 q29x1f4_part_0048 q29x1f4_part_0053 q29x1f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0060 : Tree := (.split [o29x1294, o29x1550, o29x1303,
    o29x1661, o29x1405, o29x1248, o29x2273,
    o29x1251, o29x1257, o29x1259, o29x1343, o29x2192, o29x2174, o29x1626, o29x2175, o29x1913,
    o29x2357, o29x2358, o29x1628, o29x1272, o29x2359, o29x1273, o29x2360, o29x1276, o29x1278,
    o29x1407, o29x2223, o29x1763, o29x2194, o29x2361, o29x2362, o29x2300, o29x2363, o29x1229,
    o29x1700, o29x1603, o29x2364, o29x1637, o29x1686, o29x2365, o29x1525, o29x2061, o29x1616,
    o29x2366, o29x1469, o29x1300, o29x1641, o29x1921, o29x2367, o29x2284, o29x1240]
    q29x1f4_part_0012 q29x1f4_part_0025 q29x1f4_part_0038 q29x1f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0061 : Tree := (.leaf [o29x1243, o29x1660, o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0062 : Tree := (.leaf [o29x1243, o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0063 : Tree := (.leaf [o29x1197,o29x1216])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0064 : Tree := (.leaf [o29x1550,o29x1216,o29x1681])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0066 : Tree := (.split [o29x1663, o29x2152, o29x1350,
    o29x1453, o29x1665, o29x1206, o29x1208, o29x1677,
   o29x1667, o29x1669, o29x1379, o29x2390, o29x1500] q29x1f4_part_0062 q29x1f4_part_0063
    q29x1f4_part_0064 q29x1f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0067 : Tree := (.leaf [o29x1243,
   o29x1206, o29x1208, o29x1210])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0068 : Tree := (.leaf [o29x1206,o29x1208])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0069 : Tree := (.leaf [o29x1243,o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0070 : Tree := (.leaf [o29x2391])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0071 : Tree := (.split [o29x1660, o29x1550, o29x2152,
    o29x1257, o29x1216, o29x1681, o29x1810] q29x1f4_part_0067 q29x1f4_part_0068 q29x1f4_part_0069
    q29x1f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0072 : Tree := (.leaf [o29x1550, o29x1663, o29x1208,
    o29x1216, o29x1681])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0073 : Tree := (.leaf [o29x1663,o29x1665,o29x1208,o29x1379])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0074 : Tree := (.leaf [o29x1550,o29x1407,o29x1681])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0075 : Tree := (.leaf
    [o29x1663,o29x1665,o29x1729,o29x2175,o29x2391,o29x1853,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0076 : Tree := (.split [o29x2152, o29x1453, o29x1206,
    o29x1677, o29x1728, o29x1667, o29x1669, o29x1833,
   o29x1500] q29x1f4_part_0072 q29x1f4_part_0073 q29x1f4_part_0074 q29x1f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0077 : Tree := (.split [o29x1294, o29x1302, o29x1661,
    o29x1342, o29x1642, o29x1476, o29x1199, o29x1664,
   o29x1251, o29x1202, o29x1204, o29x1502, o29x1255, o29x2192, o29x1359, o29x1360, o29x2288,
   o29x1646, o29x1864, o29x1399, o29x1462, o29x1509, o29x1730, o29x1298, o29x2388, o29x1276,
   o29x1632, o29x1420, o29x1724, o29x1432, o29x1725, o29x2389, o29x1437, o29x1440, o29x1655,
   o29x1639, o29x1336, o29x1526, o29x1236] q29x1f4_part_0061 q29x1f4_part_0066 q29x1f4_part_0071
    q29x1f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0078 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0079 : Tree := (.leaf [o29x1197,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0080 : Tree := (.leaf [o29x1661,o29x1251,o29x1729,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0081 : Tree := (.leaf [o29x1729,o29x1678,o29x1727])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0082 : Tree := (.split [o29x1294, o29x2152, o29x1350,
    o29x1208, o29x1359, o29x1379, o29x2286, o29x1336] q29x1f4_part_0078 q29x1f4_part_0079
    q29x1f4_part_0080 q29x1f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0083 : Tree := (.leaf [o29x1294, o29x1197, o29x1352])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0084 : Tree := (.leaf [o29x1993,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0085 : Tree := (.leaf [o29x1993,o29x1294,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0086 : Tree := (.leaf [o29x1993,o29x1294,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0087 : Tree := (.split [o29x1350, o29x1729, o29x1208,
    o29x1687, o29x1359, o29x1261, o29x1693, o29x1678,
   o29x1379, o29x2296, o29x2286, o29x1727] q29x1f4_part_0083 q29x1f4_part_0084 q29x1f4_part_0085
    q29x1f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0088 : Tree := (.leaf [o29x1661,
   o29x1208, o29x1359, o29x1853])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0089 : Tree := (.leaf [o29x1993,o29x1359,o29x2313,o29x2137])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0090 : Tree := (.leaf [o29x1993,o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0091 : Tree := (.leaf [o29x1993,o29x1661,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0092 : Tree := (.split [o29x1294, o29x2152, o29x1251,
    o29x1729, o29x1914, o29x1379, o29x1727] q29x1f4_part_0088 q29x1f4_part_0089 q29x1f4_part_0090
    q29x1f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0093 : Tree := (.leaf
    [o29x1993,o29x1294,o29x1731,o29x2313,o29x2137,o29x1914])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0094 : Tree := (.split [o29x1302, o29x1662, o29x1663,
    o29x1376, o29x1342, o29x1689, o29x1453, o29x1688,
   o29x1642, o29x1476, o29x1199, o29x1665, o29x1501, o29x1409, o29x1666, o29x1354, o29x1206,
   o29x1721, o29x1677, o29x1728, o29x1667, o29x1360, o29x1646, o29x1878, o29x1312, o29x1722,
   o29x1399, o29x1462, o29x1669, o29x1509, o29x1730, o29x2128, o29x1420, o29x1724, o29x1679,
   o29x1432, o29x1725, o29x1500, o29x1673, o29x1437, o29x1438, o29x1440, o29x1726, o29x1526]
    q29x1f4_part_0082 q29x1f4_part_0087 q29x1f4_part_0092 q29x1f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0095 : Tree := (.leaf [o29x1302, o29x1660, o29x1913,
    o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0096 : Tree := (.leaf [o29x1302,o29x1660,o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0097 : Tree := (.leaf
    [o29x1660,o29x1822,o29x1248,o29x1250,o29x1741])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0098 : Tree := (.leaf [o29x1993,o29x1741,o29x1669])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0099 : Tree := (.split [o29x1550, o29x1452,
   o29x1202, o29x1502, o29x1257, o29x2173, o29x1915, o29x1509, o29x1336, o29x2108, o29x1526]
    q29x1f4_part_0095 q29x1f4_part_0096 q29x1f4_part_0097 q29x1f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0100 : Tree := (.leaf [o29x1302, o29x1550])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0101 : Tree := (.leaf [o29x1302,o29x1663])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0102 : Tree := (.leaf [o29x1550])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0103 : Tree := (.leaf [o29x1550,o29x1663,o29x2166,o29x2393])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0104 : Tree := (.split [o29x1993, o29x1452, o29x1199,
    o29x1360, o29x2288, o29x1722, o29x1669, o29x1509,
   o29x2353, o29x1525, o29x1526, o29x1566, o29x1241] q29x1f4_part_0100 q29x1f4_part_0101
    q29x1f4_part_0102 q29x1f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0105 : Tree := (.leaf [o29x1248,o29x1250,o29x1785,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0106 : Tree := (.leaf [o29x1669,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0107 : Tree := (.leaf [o29x1778,o29x1248,o29x1250,o29x1785])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0108 : Tree := (.leaf [o29x1778,o29x1669,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0109 : Tree := (.split [o29x1993,o29x1243,o29x2173,o29x1744]
    q29x1f4_part_0105 q29x1f4_part_0106 q29x1f4_part_0107 q29x1f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0110 : Tree := (.leaf [o29x1452, o29x2173, o29x1525])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0111 : Tree := (.leaf [o29x1663,o29x1452,o29x2393])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0112 : Tree := (.leaf [o29x1243,o29x1778,o29x2173])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0113 : Tree := (.leaf [o29x1243,o29x2110,o29x1778,o29x1765])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0114 : Tree := (.split [o29x1993, o29x1550, o29x1199,
    o29x1501, o29x2111, o29x1744, o29x2166, o29x1360,
   o29x1669, o29x1509, o29x2353, o29x1437, o29x1241] q29x1f4_part_0110 q29x1f4_part_0111
    q29x1f4_part_0112 q29x1f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0115 : Tree := (.split [o29x1294, o29x2152, o29x1661,
    o29x1245, o29x2123, o29x1473, o29x1688, o29x1642,
   o29x1251, o29x1828, o29x1677, o29x1829, o29x2175, o29x1667, o29x1359, o29x1864, o29x2221,
   o29x1790, o29x1219, o29x1833, o29x2158, o29x1276, o29x1280, o29x2368, o29x1679, o29x1766,
   o29x1699, o29x1725, o29x2391, o29x2392, o29x2350, o29x1810] q29x1f4_part_0099 q29x1f4_part_0104
    q29x1f4_part_0109 q29x1f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0116 : Tree := (.leaf [o29x1302, o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0117 : Tree := (.leaf [o29x1302,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0118 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0119 : Tree := (.leaf [o29x1245,o29x2296])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0120 : Tree := (.split [o29x1294, o29x1661, o29x1452,
    o29x1744, o29x1359,
   o29x1399, o29x1394] q29x1f4_part_0116 q29x1f4_part_0117 q29x1f4_part_0118 q29x1f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0121 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0122 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0123 : Tree := (.leaf [o29x1661,o29x1245,o29x1359,o29x1961])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0124 : Tree := (.leaf [o29x1245,o29x2124,o29x2125,o29x1413])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0125 : Tree := (.split [o29x1294, o29x1689, o29x1409,
    o29x1666, o29x2156, o29x1731, o29x1399, o29x2296,
   o29x1500, o29x2317, o29x1526, o29x1566, o29x1394] q29x1f4_part_0121 q29x1f4_part_0122
    q29x1f4_part_0123 q29x1f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0126 : Tree := (.leaf [o29x1689,
   o29x2175])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0127 : Tree := (.leaf [o29x1689,o29x2156,o29x2296])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0128 : Tree := (.leaf [o29x2124,o29x2110,o29x2175])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0129 : Tree := (.leaf [o29x2124,o29x1689,o29x2110,o29x2175])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0130 : Tree := (.split [o29x1294, o29x1661, o29x1245,
    o29x1988, o29x1744, o29x1359, o29x1961] q29x1f4_part_0126 q29x1f4_part_0127 q29x1f4_part_0128
    q29x1f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0131 : Tree := (.leaf [o29x1294, o29x2317])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0132 : Tree := (.leaf [o29x1294,o29x2317])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0133 : Tree := (.leaf [o29x2110,o29x2354,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0134 : Tree := (.leaf [o29x2110,o29x1942,o29x2317])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0135 : Tree := (.split [o29x1661, o29x1245, o29x2124,
    o29x1474, o29x1689, o29x1666, o29x2156, o29x1744,
   o29x1931, o29x1961, o29x1857] q29x1f4_part_0131 q29x1f4_part_0132 q29x1f4_part_0133
    q29x1f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0136 : Tree := (.split [o29x1993, o29x1662, o29x1663,
    o29x2123, o29x1473, o29x1688, o29x1642, o29x1476,
   o29x1199, o29x1978, o29x2171, o29x1501, o29x2310, o29x1729, o29x1828, o29x2166, o29x1667,
   o29x1360, o29x2313, o29x2137, o29x1864, o29x1878, o29x2352, o29x1312, o29x1914, o29x1722,
   o29x1669, o29x1790, o29x1509, o29x2353, o29x2314, o29x2394, o29x1679, o29x1766, o29x1699,
   o29x2320, o29x2305, o29x1431, o29x1725, o29x2391, o29x1437, o29x1438, o29x2392, o29x2312,
   o29x2395, o29x2393, o29x1241] q29x1f4_part_0120 q29x1f4_part_0125 q29x1f4_part_0130
    q29x1f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0137 : Tree := (.split [o29x1485, o29x1659, o29x1406,
    o29x2122, o29x1201, o29x1643, o29x1720, o29x1307,
   o29x1644, o29x1645, o29x1205, o29x1919, o29x1259, o29x1784, o29x1459, o29x1716, o29x2318,
   o29x1211, o29x1879, o29x1708, o29x1647, o29x1345, o29x1397, o29x2197, o29x1398, o29x2113,
   o29x1648, o29x1264, o29x1723, o29x2223, o29x2381, o29x2346, o29x1698, o29x2308, o29x2382,
   o29x2383, o29x2362, o29x2299, o29x2384, o29x1227, o29x2385, o29x1653, o29x1694, o29x1695,
   o29x1230, o29x2386, o29x2370, o29x1903, o29x1686, o29x2387, o29x2371, o29x1814, o29x2196]
    q29x1f4_part_0077 q29x1f4_part_0094 q29x1f4_part_0115 q29x1f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0140 : Tree := (.leaf [o29x2170])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0141 : Tree := (.leaf [o29x2170])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0142 : Tree := (.split [o29x1251, o29x2180, o29x2194]
    q29x1f4_part_0138 q29x1f4_part_0139 q29x1f4_part_0140 q29x1f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0143 : Tree := (.leaf [o29x2180])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0144 : Tree := (.leaf [o29x2291])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0145 : Tree := (.leaf [o29x2291])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0146 : Tree := (.leaf [o29x2291])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0147 : Tree := (.split [o29x1251,o29x2170,o29x2194]
    q29x1f4_part_0143 q29x1f4_part_0144 q29x1f4_part_0145 q29x1f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0148 : Tree := (.leaf [o29x1251,o29x1973,o29x2079,o29x2291])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0149 : Tree := (.leaf [o29x1973,o29x1755,o29x2079,o29x2291])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0150 : Tree := (.split [o29x1242,
   o29x1294, o29x1295, o29x1661, o29x1250, o29x1256, o29x1785, o29x2197, o29x1791, o29x1390,
   o29x2189, o29x2222] q29x1f4_part_0142 q29x1f4_part_0147 q29x1f4_part_0148 q29x1f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0151 : Tree := (.leaf [o29x1242, o29x1295,
   o29x1259])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0152 : Tree := (.leaf
    [o29x1244,o29x1259,o29x2163,o29x1723,o29x2378,o29x2377,o29x2196])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0153 : Tree := (.leaf [o29x1242,o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0154 : Tree := (.leaf
    [o29x1295,o29x1973,o29x2111,o29x1883,o29x2405])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0155 : Tree := (.split [o29x1294, o29x1303, o29x1551,
    o29x1251, o29x2174, o29x1626, o29x1399, o29x2225,
   o29x1791, o29x1390, o29x2379, o29x2194, o29x2087, o29x2371] q29x1f4_part_0151 q29x1f4_part_0152
    q29x1f4_part_0153 q29x1f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0156 : Tree := (.leaf [o29x1201, o29x1205, o29x1259,
    o29x1791, o29x1219, o29x1390, o29x2364,
   o29x1335, o29x2377])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0157 : Tree := (.leaf [o29x1993,o29x1485,o29x1259])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0158 : Tree := (.leaf
    [o29x1551,o29x1247,o29x1735,o29x1791,o29x1390,o29x1883])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0159 : Tree := (.leaf
    [o29x1993,o29x1702,o29x1735,o29x2166,o29x1791,o29x2376])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0160 : Tree := (.split [o29x1294, o29x1303, o29x1688,
    o29x1251, o29x1307, o29x2111, o29x2174, o29x1626,
   o29x1399, o29x2379, o29x1723, o29x2128, o29x2378, o29x2261, o29x2240, o29x1657, o29x2196,
   o29x2405] q29x1f4_part_0156 q29x1f4_part_0157 q29x1f4_part_0158 q29x1f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0161 : Tree := (.leaf [o29x1399, o29x2371])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0162 : Tree := (.leaf [o29x2111,o29x1399])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0163 : Tree := (.leaf [o29x2111,o29x1754])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0164 : Tree := (.leaf [o29x2111])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0165 : Tree := (.split [o29x1294, o29x1295, o29x1735,
    o29x1973, o29x2234, o29x1791, o29x1390, o29x1883,
   o29x1834, o29x2379, o29x1804, o29x1807, o29x2405] q29x1f4_part_0161 q29x1f4_part_0162
    q29x1f4_part_0163 q29x1f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0166 : Tree := (.leaf [o29x1993,
   o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0167 : Tree := (.leaf [o29x1993,o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0168 : Tree := (.leaf [o29x1295,o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0169 : Tree := (.leaf [o29x1993,o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0170 : Tree := (.split [o29x1294, o29x1551, o29x1247,
    o29x1735, o29x1251, o29x2111, o29x1399, o29x1791,
   o29x1883, o29x1933, o29x2379, o29x1723, o29x2128, o29x2378, o29x2405] q29x1f4_part_0166
    q29x1f4_part_0167 q29x1f4_part_0168 q29x1f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0171 : Tree := (.split [o29x1661, o29x1659, o29x1406,
    o29x1861, o29x2273, o29x1250, o29x1644, o29x1645,
   o29x1828, o29x1343, o29x1785, o29x1829, o29x1716, o29x2354, o29x1879, o29x1345, o29x1313,
   o29x2197, o29x1915, o29x2170, o29x1755, o29x2114, o29x1268, o29x1220, o29x1838, o29x2359,
   o29x1759, o29x2372, o29x1280, o29x2291, o29x1610, o29x2148, o29x1286, o29x2361, o29x2403,
   o29x2150, o29x2404, o29x2081, o29x2350, o29x1903, o29x1232, o29x1340, o29x2169, o29x1814]
    q29x1f4_part_0155 q29x1f4_part_0160 q29x1f4_part_0165 q29x1f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0172 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0173 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0174 : Tree := (.leaf [o29x1933])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0175 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0176 : Tree := (.leaf [o29x1660,o29x1792])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0177 : Tree := (.split
    [o29x1659,o29x1250,o29x2193,o29x1390,o29x1834,o29x1903,o29x2405] q29x1f4_part_0173
    q29x1f4_part_0174 q29x1f4_part_0175 q29x1f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0178 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0180 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0181 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0182 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0183 : Tree := (.split [o29x1660,o29x1792,o29x1903]
    q29x1f4_part_0179 q29x1f4_part_0180 q29x1f4_part_0181 q29x1f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0184 : Tree := (.split [o29x1294, o29x1295, o29x1661,
    o29x1734, o29x1735, o29x1779, o29x2273, o29x1658,
   o29x1343, o29x1785, o29x1746, o29x1786, o29x1747, o29x1716, o29x2197, o29x1753, o29x1754,
   o29x1791, o29x1755, o29x2031, o29x1916, o29x2213, o29x2372, o29x2291, o29x1797, o29x1804,
   o29x1806, o29x1807, o29x1814] q29x1f4_part_0172 q29x1f4_part_0177 q29x1f4_part_0178
    q29x1f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0185 : Tree := (.leaf [o29x1390])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0186 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0187 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0188 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0189 : Tree := (.split [o29x1295, o29x1661, o29x1739,
   o29x1250, o29x1644, o29x1343, o29x1785, o29x1754, o29x1804] q29x1f4_part_0185 q29x1f4_part_0186
    q29x1f4_part_0187 q29x1f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0190 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0191 : Tree := (.leaf [o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0192 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0193 : Tree := (.leaf [o29x1295])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0194 : Tree := (.split
    [o29x1993,o29x1820,o29x2163,o29x1751,o29x2160] q29x1f4_part_0190 q29x1f4_part_0191
    q29x1f4_part_0192 q29x1f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0195 : Tree := (.leaf [o29x1295,o29x1820,o29x1661,o29x1785])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0196 : Tree := (.leaf [o29x1993,o29x1295,o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0197 : Tree := (.split [o29x1294, o29x1551, o29x1247,
    o29x1659, o29x1734, o29x1735, o29x1406, o29x1861,
   o29x1780, o29x1740, o29x1741, o29x2111, o29x1746, o29x1829, o29x1747, o29x1716, o29x1752,
   o29x1915, o29x1296, o29x2113, o29x1791, o29x1755, o29x1883, o29x1933, o29x1834, o29x2096,
   o29x1761, o29x2372, o29x2291, o29x1281, o29x1765, o29x2139, o29x2118, o29x2403, o29x1903,
   o29x1853, o29x1807, o29x1918, o29x2406, o29x2405] q29x1f4_part_0189 q29x1f4_part_0194
    q29x1f4_part_0195 q29x1f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0198 : Tree := (.split [o29x1243, o29x1822, o29x1245,
    o29x1246, o29x1778, o29x1248, o29x2172, o29x1862,
   o29x1919, o29x1257, o29x2173, o29x1784, o29x2212, o29x1397, o29x2264, o29x2095, o29x2396,
   o29x2397, o29x1982, o29x2014, o29x1578, o29x1269, o29x2398, o29x2142, o29x2399, o29x1817,
   o29x2098, o29x1407, o29x2400, o29x2223, o29x1763, o29x2380, o29x2099, o29x2401, o29x2149,
   o29x1768, o29x2077, o29x2348, o29x2374, o29x2402, o29x2375, o29x1805, o29x1711, o29x2387,
   o29x2109, o29x1813, o29x1403, o29x1921, o29x2284, o29x2224, o29x1240] q29x1f4_part_0150
    q29x1f4_part_0171 q29x1f4_part_0184 q29x1f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0199 : Tree := (.leaf [o29x1250, o29x1257, o29x1259,
    o29x1785])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0200 : Tree := (.leaf [o29x1259,o29x1669,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0201 : Tree := (.leaf [o29x1250,o29x1257,o29x1785,o29x1669])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0202 : Tree := (.leaf [o29x1669,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0203 : Tree := (.split [o29x1294, o29x1485,
   o29x1201, o29x2273] q29x1f4_part_0199 q29x1f4_part_0200 q29x1f4_part_0201 q29x1f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0204 : Tree := (.leaf [o29x1294, o29x1978, o29x2273])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0205 : Tree := (.leaf [o29x1294,o29x1642,o29x1978,o29x1241])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0206 : Tree := (.leaf [o29x1964,o29x2273,o29x2014])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0207 : Tree := (.leaf [o29x1964,o29x2125,o29x2412])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0208 : Tree := (.split [o29x1485, o29x1246, o29x1735,
    o29x1201, o29x1643, o29x1720, o29x1729, o29x1878,
   o29x1669, o29x1509, o29x2314, o29x1765, o29x1942] q29x1f4_part_0204 q29x1f4_part_0205
    q29x1f4_part_0206 q29x1f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0209 : Tree := (.leaf [o29x1303, o29x1247, o29x1205,
    o29x1257, o29x1785])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0210 : Tree := (.leaf [o29x1485,o29x1205,o29x1509])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0211 : Tree := (.leaf [o29x1820,o29x1247,o29x1397,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0212 : Tree := (.leaf [o29x1820,o29x1247,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0213 : Tree := (.split [o29x1964, o29x1246, o29x1248,
    o29x2273, o29x2004, o29x1742, o29x1399, o29x1669,
   o29x1837, o29x2015, o29x1629] q29x1f4_part_0209 q29x1f4_part_0210 q29x1f4_part_0211
    q29x1f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0214 : Tree := (.leaf [o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0215 : Tree := (.leaf [o29x1246,o29x2125,o29x1720,o29x2412])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0216 : Tree := (.leaf [o29x1820,o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0217 : Tree := (.leaf [o29x1820,o29x2125])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0218 : Tree := (.split [o29x1485, o29x1964, o29x1735,
    o29x2208, o29x1878, o29x1505, o29x1669, o29x1509,
   o29x2314, o29x2014, o29x2015, o29x2048, o29x1765] q29x1f4_part_0214 q29x1f4_part_0215
    q29x1f4_part_0216 q29x1f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0219 : Tree := (.split [o29x1243, o29x1661, o29x1702,
    o29x1245, o29x1659, o29x2110, o29x1473, o29x1688,
   o29x1307, o29x1784, o29x2212, o29x1879, o29x1708, o29x1345, o29x2135, o29x1313, o29x2197,
   o29x1264, o29x1755, o29x1268, o29x2320, o29x2308, o29x2383, o29x2299, o29x1695, o29x1230,
   o29x2150, o29x1710, o29x1340, o29x1813, o29x1814, o29x2405] q29x1f4_part_0203 q29x1f4_part_0208
    q29x1f4_part_0213 q29x1f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0220 : Tree := (.leaf [o29x1662, o29x1642, o29x2212])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0221 : Tree := (.leaf [o29x1662,o29x1474,o29x1642,o29x2212])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0222 : Tree := (.leaf [o29x1474,o29x2212])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0223 : Tree := (.leaf [o29x1474,o29x1707,o29x2306])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0224 : Tree := (.split [o29x1243, o29x1663, o29x1661,
    o29x1476, o29x1201,
   o29x1879, o29x1431] q29x1f4_part_0220 q29x1f4_part_0221 q29x1f4_part_0222 q29x1f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0225 : Tree := (.leaf [o29x1642, o29x2318, o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0226 : Tree := (.leaf [o29x1642,o29x2319,o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0227 : Tree := (.leaf [o29x1243,o29x2319])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0228 : Tree := (.leaf [o29x1243,o29x2319])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0229 : Tree := (.split [o29x1662, o29x1663, o29x1661,
    o29x1474, o29x1689, o29x1201, o29x1707, o29x2126,
   o29x1417, o29x1316, o29x1431] q29x1f4_part_0225 q29x1f4_part_0226 q29x1f4_part_0227
    q29x1f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0230 : Tree := (.leaf [o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0231 : Tree := (.leaf [o29x1663,o29x2306])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0232 : Tree := (.leaf [o29x1820,o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0233 : Tree := (.leaf [o29x1820,o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0234 : Tree := (.split
    [o29x1243,o29x1964,o29x1245,o29x1201,o29x1879,o29x1915,o29x1909] q29x1f4_part_0230
    q29x1f4_part_0231 q29x1f4_part_0232 q29x1f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0235 : Tree := (.leaf [o29x1663, o29x1661, o29x1879,
   o29x1431])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0236 : Tree := (.leaf [o29x1662,o29x1663,o29x1661,o29x1928])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0237 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0238 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0239 : Tree := (.split [o29x1243, o29x1474, o29x1476,
    o29x2171, o29x1707, o29x1924, o29x2126, o29x1915,
   o29x2015, o29x2048, o29x1909, o29x2319, o29x2306] q29x1f4_part_0235 q29x1f4_part_0236
    q29x1f4_part_0237 q29x1f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0240 : Tree := (.split [o29x1485, o29x2124, o29x2125,
    o29x1659, o29x2110, o29x1473, o29x1688, o29x1988,
   o29x1735, o29x1720, o29x1501, o29x1307, o29x1729, o29x2292, o29x1463, o29x1731, o29x1360,
   o29x2313, o29x1832, o29x1878, o29x1708, o29x2352, o29x1345, o29x1680, o29x1398, o29x1505,
   o29x1669, o29x1264, o29x1509, o29x2353, o29x2314, o29x2394, o29x2412, o29x1765, o29x1938,
   o29x2320, o29x2308, o29x1942, o29x2305, o29x2383, o29x1725, o29x1695, o29x1230, o29x2150,
   o29x2312, o29x1961, o29x2395] q29x1f4_part_0224 q29x1f4_part_0229 q29x1f4_part_0234
    q29x1f4_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0241 : Tree := (.leaf [o29x1294, o29x1661])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0242 : Tree := (.leaf [o29x2308])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0243 : Tree := (.leaf [o29x1294,o29x1737,o29x1739,o29x1751])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0244 : Tree := (.leaf [o29x1737,o29x1739])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0245 : Tree := (.split [o29x1702, o29x1246, o29x1247,
    o29x1248,
   o29x1752, o29x1268, o29x2139] q29x1f4_part_0241 q29x1f4_part_0242 q29x1f4_part_0243
    q29x1f4_part_0244)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0246 : Tree := (.leaf [o29x1246, o29x2139, o29x1921])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0247 : Tree := (.leaf
    [o29x2125,o29x1501,o29x2127,o29x2212,o29x1401,o29x1320,o29x2308])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0248 : Tree := (.leaf
    [o29x1246,o29x2125,o29x1739,o29x1752,o29x2139])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0249 : Tree := (.leaf [o29x2125,o29x1739,o29x2127,o29x1900])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0250 : Tree := (.split [o29x1702, o29x1967, o29x1737,
    o29x1708, o29x2135, o29x1481, o29x1509, o29x1268,
   o29x1340] q29x1f4_part_0246 q29x1f4_part_0247 q29x1f4_part_0248 q29x1f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0251 : Tree := (.leaf [o29x1294,o29x1732,o29x1247])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0252 : Tree := (.leaf [o29x1246, o29x1752, o29x2139])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0254 : Tree := (.leaf [o29x1294,o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0255 : Tree := (.leaf [o29x1732,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0256 : Tree := (.split [o29x1702, o29x2125, o29x1867,
    o29x1967, o29x1737, o29x1739, o29x2127, o29x1708,
   o29x2135, o29x1509, o29x2003, o29x2415, o29x1900] q29x1f4_part_0252 q29x1f4_part_0253
    q29x1f4_part_0254 q29x1f4_part_0255)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0257 : Tree := (.split [o29x1243, o29x1820, o29x1245,
    o29x1859, o29x2110, o29x1988, o29x1735, o29x2172,
   o29x1740, o29x1781, o29x2004, o29x1742, o29x1721, o29x1784, o29x2208, o29x1878, o29x1879,
   o29x2112, o29x1345, o29x1976, o29x1915, o29x1669, o29x2170, o29x1837, o29x2015, o29x2096,
   o29x1761, o29x2320, o29x2413, o29x1942, o29x1943, o29x1946, o29x2118, o29x2150, o29x2104,
   o29x2168, o29x1918, o29x1813, o29x2414] q29x1f4_part_0245 q29x1f4_part_0250 q29x1f4_part_0251
    q29x1f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0258 : Tree := (.leaf [o29x1485, o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0259 : Tree := (.leaf [o29x1485,o29x1245,o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0260 : Tree := (.leaf [o29x1245,o29x1739,o29x1879,o29x1320])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0261 : Tree := (.leaf [o29x1485,o29x1879,o29x2352,o29x1680])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0262 : Tree := (.split [o29x1243, o29x1702, o29x1501,
    o29x1784, o29x1398, o29x1401, o29x1900] q29x1f4_part_0258 q29x1f4_part_0259 q29x1f4_part_0260
    q29x1f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0263 : Tree := (.leaf
    [o29x1243,o29x1485,o29x2171,o29x2352,o29x1680,o29x1398])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0264 : Tree := (.leaf [o29x1245, o29x1501, o29x1784,
    o29x1401])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0265 : Tree := (.leaf [o29x1501,o29x1401,o29x2136])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0266 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0267 : Tree := (.leaf [o29x1732,o29x1401])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0268 : Tree := (.split [o29x1243, o29x1702, o29x1867,
    o29x1739, o29x1879, o29x1837, o29x2215, o29x1900] q29x1f4_part_0264 q29x1f4_part_0265
    q29x1f4_part_0266 q29x1f4_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0269 : Tree := (.leaf [o29x1243, o29x1485, o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0270 : Tree := (.leaf [o29x1243,o29x1485,o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0271 : Tree := (.leaf [o29x1243,o29x1732,o29x1869])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0272 : Tree := (.leaf [o29x1485,o29x2171])
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0273 : Tree := (.split [o29x1867, o29x1739, o29x1501,
    o29x1789, o29x1879, o29x2143, o29x1504, o29x1837,
   o29x1401, o29x2215, o29x2136, o29x1900] q29x1f4_part_0269 q29x1f4_part_0270 q29x1f4_part_0271
    q29x1f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0274 : Tree := (.split [o29x1820, o29x1895, o29x2124,
    o29x2125, o29x1474, o29x1859, o29x2110, o29x1473,
   o29x1967, o29x1988, o29x1735, o29x1737, o29x1664, o29x1924, o29x1729, o29x2126, o29x1874,
   o29x2127, o29x1360, o29x1832, o29x1878, o29x1708, o29x2112, o29x2135, o29x1481, o29x1976,
   o29x1915, o29x1505, o29x1669, o29x1509, o29x2170, o29x2015, o29x1888, o29x1938, o29x2320,
   o29x2003, o29x2131, o29x1942, o29x1943, o29x1946, o29x2167, o29x1695, o29x2150, o29x2168]
    q29x1f4_part_0262 q29x1f4_part_0263 q29x1f4_part_0268 q29x1f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0275 : Tree := (.split [o29x1993, o29x2123, o29x1405,
    o29x1778, o29x1251, o29x1974, o29x1741, o29x1644,
   o29x1645, o29x1828, o29x1920, o29x1658, o29x2111, o29x1744, o29x2166, o29x1667, o29x1359,
   o29x1697, o29x1913, o29x1864, o29x2354, o29x1750, o29x2163, o29x1914, o29x2221, o29x1790,
   o29x2113, o29x1648, o29x1385, o29x2142, o29x2360, o29x2372, o29x1280, o29x2291, o29x1679,
   o29x1766, o29x2407, o29x2408, o29x1767, o29x2117, o29x2148, o29x2409, o29x2403, o29x2391,
   o29x2119, o29x2302, o29x2410, o29x2392, o29x2350, o29x2402, o29x2169, o29x2284, o29x2411]
    q29x1f4_part_0219 q29x1f4_part_0240 q29x1f4_part_0257 q29x1f4_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x1f4_part_0276 : Tree := (.split [] q29x1f4_part_0060 q29x1f4_part_0137
    q29x1f4_part_0198 q29x1f4_part_0275)

/-- Generated certificate tree. -/
noncomputable def q29x1f4 : Tree := q29x1f4_part_0276
theorem okq29x1f4 : (covered 29 dirs29 (0, 4, 4) (0, 0, 1) (1, 1, 0) q29x1f4 |||
  (sunMask% [
      "1008018000003z49/cz32/4z24/4z208/4z108/2z157/12z43/4z64/4z137/8801z55/50000842",
      "0020100181001z21/cz24/1z240/6008z14/200890002z41/12z282/11z41/8z462/1001z64/4z",
      "213/8z52/8020002z69/2z60/8001z19/4z52/1080104020041z27/82z40/1z165/az60/4z151/",
      "10009z14/12z41/1z46/2z17/442z29/420000000008z19/48z88/4z378/1021z26/42z20/2z68",
      "/14z39/1z170/221z37/42000000008z45/42042z35/42z18/1z26/12z82/8z33/2009848z14/4",
      "208021z11/810dz28/68600000018z876/1014z315/1z14/8002z771/8004z21/1z54/20840100",
      "08401z34/802z23/4z348/8z15/200000020004z63/1z32/c2z47/4200002012z20/9z153/11z7",
      "3/1z67/1001z26/8z287/9z56/8z265/c0440001300808800008z29/180000002z129/2z250/4z",
      "139/20040008z149/1z112/8z205/1000006080000cz11/18z71/2z112/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
