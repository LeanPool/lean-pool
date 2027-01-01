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


/-- Subdivision tree `q29x1f2` for the tripleq29x1face2 case. -/
noncomputable def q29x1f2_part_0000 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0001 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0002 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0003 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0005 : Tree := (.split [o29x1246,o29x1383,o29x1282]
    q29x1f2_part_0001 q29x1f2_part_0002 q29x1f2_part_0003 q29x1f2_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0006 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0007 : Tree := (.leaf [o29x1246,o29x1282])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0008 : Tree := (.leaf [o29x1445])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0009 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0010 : Tree := (.split
    [o29x2041,o29x1784,o29x2197,o29x1296,o29x1383,o29x2198,o29x1337] q29x1f2_part_0006
    q29x1f2_part_0007 q29x1f2_part_0008 q29x1f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0011 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0012 : Tree := (.split [o29x1242, o29x1243, o29x1244,
    o29x1198, o29x1199, o29x1248, o29x1861, o29x1862, o29x1251,
    o29x1259, o29x2192, o29x1212, o29x1213, o29x2086, o29x1260, o29x1216, o29x1648, o29x1264,
    o29x1217, o29x2193, o29x1219, o29x1266, o29x1268, o29x1270, o29x1277, o29x2194, o29x1287,
    o29x2195, o29x2196] q29x1f2_part_0000 q29x1f2_part_0005 q29x1f2_part_0010 q29x1f2_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0013 : Tree := (.leaf [o29x1243, o29x1301, o29x1244,
   o29x1251])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0014 : Tree := (.leaf [o29x1243,o29x1484,o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0015 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0016 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0017 : Tree := (.leaf [o29x1244])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0018 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0019 : Tree := (.split
    [o29x1484,o29x1301,o29x1617,o29x1211,o29x1620] q29x1f2_part_0015 q29x1f2_part_0016
    q29x1f2_part_0017 q29x1f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0020 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0021 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0022 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0023 : Tree := (.leaf [o29x1296])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0024 : Tree := (.split [o29x1243, o29x1244, o29x1861,
    o29x1251, o29x1532, o29x1209, o29x1784, o29x1216,
   o29x1266] q29x1f2_part_0020 q29x1f2_part_0021 q29x1f2_part_0022 q29x1f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0025 : Tree := (.split [o29x1242, o29x1550, o29x1245,
    o29x2041, o29x1198, o29x1199, o29x1531, o29x1252,
   o29x1202, o29x1203, o29x2028, o29x1343, o29x1212, o29x1213, o29x2086, o29x1311, o29x1264,
   o29x1217, o29x1218, o29x1389, o29x1536, o29x1390, o29x1383, o29x1318, o29x1270, o29x2199,
   o29x2198, o29x1299, o29x2200, o29x1574, o29x1543, o29x1336, o29x1337, o29x1445, o29x1373,
   o29x1403, o29x2195, o29x1238, o29x2201, o29x1239] q29x1f2_part_0013 q29x1f2_part_0014
    q29x1f2_part_0019 q29x1f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0026 : Tree := (.leaf [o29x1531, o29x1216])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0027 : Tree := (.leaf [o29x1531])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0028 : Tree := (.leaf [o29x1531,o29x1907])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0029 : Tree := (.leaf [o29x1216,o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0030 : Tree := (.split [o29x1242, o29x1243, o29x1198,
    o29x1459, o29x2208, o29x1296, o29x1264, o29x1266,
   o29x1270, o29x2198, o29x2117, o29x1337, o29x1373] q29x1f2_part_0026 q29x1f2_part_0027
    q29x1f2_part_0028 q29x1f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0031 : Tree := (.leaf [o29x1484,
   o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0032 : Tree := (.leaf [o29x1484,o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0033 : Tree := (.leaf [o29x1484,o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0034 : Tree := (.leaf [o29x1484,o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0035 : Tree := (.split [o29x1242, o29x1550, o29x1245,
    o29x1198, o29x1531, o29x1785, o29x1264, o29x1907,
   o29x2198, o29x2058, o29x1445, o29x1373, o29x2210, o29x1565, o29x2211] q29x1f2_part_0031
    q29x1f2_part_0032 q29x1f2_part_0033 q29x1f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0036 : Tree := (.leaf [o29x1550, o29x1245, o29x1198,
    o29x1296, o29x1264, o29x1373])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0037 : Tree := (.leaf
    [o29x1484,o29x2070,o29x1198,o29x1597,o29x1264,o29x2218])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0038 : Tree := (.leaf [o29x1994,o29x1484,o29x1779])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0039 : Tree := (.leaf
    [o29x1779,o29x1743,o29x1745,o29x1753,o29x1790,o29x1264,o29x2219,o29x1837,o29x2220])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0040 : Tree := (.split [o29x1242, o29x1821, o29x1470,
    o29x1531, o29x1825, o29x1785, o29x2212, o29x2011,
   o29x1907, o29x2032, o29x2213, o29x2198, o29x2214, o29x1653, o29x2215, o29x2216, o29x2217,
   o29x2211] q29x1f2_part_0036 q29x1f2_part_0037 q29x1f2_part_0038 q29x1f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0041 : Tree := (.leaf [o29x1243, o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0042 : Tree := (.leaf
    [o29x1243,o29x1531,o29x1459,o29x2198,o29x1373])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0043 : Tree := (.leaf
    [o29x1661,o29x1779,o29x1617,o29x2219,o29x2213,o29x2217,o29x2211])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0044 : Tree := (.leaf [o29x1243,o29x1294,o29x1779])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0045 : Tree := (.split [o29x1242, o29x1821, o29x1245,
    o29x1785, o29x2212, o29x2011, o29x2221, o29x1790,
   o29x1264, o29x1907, o29x1719, o29x2209, o29x2117, o29x2222] q29x1f2_part_0041 q29x1f2_part_0042
    q29x1f2_part_0043 q29x1f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0046 : Tree := (.split [o29x1244, o29x2041, o29x1861,
    o29x1251, o29x1532, o29x1310, o29x1533, o29x1911,
   o29x1343, o29x2192, o29x1784, o29x2202, o29x1357, o29x1863, o29x1831, o29x2086, o29x1311,
   o29x1217, o29x2193, o29x1389, o29x1608, o29x1835, o29x2203, o29x1383, o29x1756, o29x1277,
   o29x1585, o29x1796, o29x2155, o29x2204, o29x2200, o29x1590, o29x2205, o29x1706, o29x2206,
   o29x1806, o29x1776, o29x1336, o29x2207, o29x1546, o29x1547, o29x1812, o29x2195, o29x2201]
    q29x1f2_part_0030 q29x1f2_part_0035 q29x1f2_part_0040 q29x1f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0047 : Tree := (.leaf [o29x1785, o29x1459, o29x1730,
    o29x2195])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0048 : Tree := (.leaf [o29x1459,o29x1217,o29x1730,o29x2195])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0049 : Tree := (.leaf [o29x2195])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0050 : Tree := (.leaf [o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0051 : Tree := (.leaf [o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0052 : Tree := (.leaf [o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0053 : Tree := (.split [o29x1785,o29x1608,o29x2222]
    q29x1f2_part_0049 q29x1f2_part_0050 q29x1f2_part_0051 q29x1f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0054 : Tree := (.leaf [o29x1730])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0055 : Tree := (.leaf [o29x1730])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0058 : Tree := (.split [o29x1785,o29x2222,o29x2224]
    q29x1f2_part_0054 q29x1f2_part_0055 q29x1f2_part_0056 q29x1f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0059 : Tree := (.split [o29x1242, o29x1243, o29x1294,
    o29x1244, o29x1248, o29x1251, o29x1784, o29x1296,
   o29x1264, o29x2193, o29x2223, o29x2194] q29x1f2_part_0047 q29x1f2_part_0048 q29x1f2_part_0053
    q29x1f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0060 : Tree := (.split [o29x1295, o29x1660, o29x1304,
    o29x1551, o29x1395, o29x1249, o29x2172,
    o29x1250, o29x1256, o29x1258, o29x2173, o29x1344, o29x2174, o29x1905, o29x2175, o29x1513,
    o29x2176, o29x2177, o29x1514, o29x2178, o29x1267, o29x1539, o29x2033, o29x2179, o29x2180,
    o29x1760, o29x1279, o29x1281, o29x1396, o29x2181, o29x1224, o29x1541, o29x1724, o29x2182,
    o29x2183, o29x1519, o29x2184, o29x2185, o29x1639, o29x2141, o29x1711, o29x2186, o29x1570,
    o29x2187, o29x1468, o29x2188, o29x2189, o29x1237, o29x2190, o29x1528, o29x2191]
    q29x1f2_part_0012 q29x1f2_part_0025 q29x1f2_part_0046 q29x1f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0061 : Tree := (.leaf [o29x1242, o29x1550, o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0062 : Tree := (.leaf [o29x1242, o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0063 : Tree := (.leaf [o29x1196,o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0065 : Tree := (.leaf [o29x1660,o29x1218,o29x1574])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0066 : Tree := (.split [o29x1553, o29x2070, o29x1349,
    o29x1454, o29x1555, o29x1207, o29x1209, o29x1557,
   o29x1567, o29x1559, o29x1380, o29x1498, o29x2236] q29x1f2_part_0062 q29x1f2_part_0063
    q29x1f2_part_0064 q29x1f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0067 : Tree := (.leaf [o29x1660, o29x1553, o29x1209,
    o29x1218, o29x1574])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0068 : Tree := (.leaf [o29x1553,o29x1555,o29x1209,o29x1380])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0069 : Tree := (.leaf
    [o29x1553,o29x1555,o29x1607,o29x2174,o29x2238,o29x1605,o29x1855])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0070 : Tree := (.leaf [o29x1660,o29x2239,o29x1574])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0071 : Tree := (.split [o29x2070, o29x1454, o29x1207,
    o29x1557, o29x1567, o29x1606, o29x1559, o29x2237,
   o29x1498] q29x1f2_part_0067 q29x1f2_part_0068 q29x1f2_part_0069 q29x1f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0072 : Tree := (.leaf [o29x1242,
   o29x1207, o29x1209, o29x1211])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0073 : Tree := (.leaf [o29x1207,o29x1209])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0074 : Tree := (.leaf [o29x2238])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0075 : Tree := (.leaf [o29x1242,o29x1244])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0076 : Tree := (.split [o29x1660, o29x1550, o29x2070,
    o29x1256, o29x1218, o29x1574, o29x1806] q29x1f2_part_0072 q29x1f2_part_0073 q29x1f2_part_0074
    q29x1f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0077 : Tree := (.split [o29x1295, o29x1301, o29x1551,
    o29x1341, o29x1529, o29x1477, o29x1198, o29x1554,
   o29x1250, o29x1202, o29x1253, o29x1488, o29x1204, o29x2173, o29x1357, o29x2234, o29x1358,
   o29x1534, o29x1863, o29x1389, o29x1461, o29x1497, o29x1608, o29x1299, o29x2235, o29x1279,
   o29x1601, o29x1540, o29x1422, o29x1423, o29x1429, o29x1543, o29x1590, o29x1522, o29x1603,
   o29x1335, o29x1640, o29x1336, o29x1239] q29x1f2_part_0061 q29x1f2_part_0066 q29x1f2_part_0071
    q29x1f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0078 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0079 : Tree := (.leaf [o29x1196,o29x1605])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0080 : Tree := (.leaf [o29x1607,o29x1568,o29x1605])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0081 : Tree := (.leaf [o29x1551,o29x1250,o29x1607,o29x1605])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0082 : Tree := (.split [o29x1295, o29x2070, o29x1349,
    o29x1209, o29x1357, o29x1380, o29x2240, o29x1335] q29x1f2_part_0078 q29x1f2_part_0079
    q29x1f2_part_0080 q29x1f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0083 : Tree := (.leaf [o29x1295, o29x1196, o29x1351])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0084 : Tree := (.leaf [o29x1994,o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0085 : Tree := (.leaf [o29x1994,o29x1295,o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0086 : Tree := (.leaf [o29x1994,o29x1295,o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0087 : Tree := (.split [o29x1349, o29x1607, o29x1209,
    o29x1357, o29x1571, o29x1263, o29x1584, o29x1568,
   o29x1380, o29x2241, o29x2240, o29x1605] q29x1f2_part_0083 q29x1f2_part_0084 q29x1f2_part_0085
    q29x1f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0088 : Tree := (.leaf
    [o29x1994,o29x1295,o29x1609,o29x2242,o29x2057,o29x1906])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0089 : Tree := (.leaf [o29x1551,
   o29x1209, o29x1357, o29x1855])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0090 : Tree := (.leaf [o29x1994,o29x1357,o29x2242,o29x2057])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0091 : Tree := (.leaf [o29x1994,o29x1551,o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0092 : Tree := (.leaf [o29x1994,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0093 : Tree := (.split [o29x1295, o29x2070, o29x1250,
    o29x1607, o29x1906, o29x1380, o29x1605] q29x1f2_part_0089 q29x1f2_part_0090 q29x1f2_part_0091
    q29x1f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0094 : Tree := (.split [o29x1301, o29x1552, o29x1553,
    o29x1377, o29x1341, o29x1580, o29x1572, o29x1454,
   o29x1529, o29x1477, o29x1198, o29x1555, o29x1489, o29x1411, o29x1556, o29x1356, o29x1207,
   o29x1598, o29x1557, o29x1358, o29x1534, o29x1567, o29x1606, o29x1880, o29x1314, o29x1389,
   o29x1600, o29x1461, o29x1559, o29x1497, o29x1608, o29x2046, o29x1601, o29x1498, o29x1561,
   o29x1422, o29x1423, o29x1426, o29x1429, o29x1602, o29x1569, o29x1590, o29x1603, o29x1640]
    q29x1f2_part_0082 q29x1f2_part_0087 q29x1f2_part_0088 q29x1f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0095 : Tree := (.leaf [o29x1301, o29x1244])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0096 : Tree := (.leaf [o29x1301,o29x1609])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0097 : Tree := (.leaf [o29x1244,o29x2241])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0098 : Tree := (.leaf [o29x1244])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0099 : Tree := (.split [o29x1295, o29x1451, o29x1551,
    o29x1745, o29x1357,
   o29x1389, o29x1404] q29x1f2_part_0095 q29x1f2_part_0096 q29x1f2_part_0097 q29x1f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0100 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0101 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0102 : Tree := (.leaf [o29x1244,o29x2042,o29x2043,o29x1412])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0103 : Tree := (.leaf [o29x1244,o29x1551,o29x1357,o29x1948])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0104 : Tree := (.split [o29x1295, o29x1580, o29x2082,
    o29x1411, o29x1556, o29x1609, o29x1389, o29x1498,
   o29x2254, o29x2241, o29x1640, o29x1676, o29x1404] q29x1f2_part_0100 q29x1f2_part_0101
    q29x1f2_part_0102 q29x1f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0105 : Tree := (.leaf [o29x1295, o29x2254])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0106 : Tree := (.leaf [o29x1295,o29x2254])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0107 : Tree := (.leaf [o29x1594,o29x2254,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0108 : Tree := (.leaf [o29x1594,o29x2255,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0109 : Tree := (.split [o29x1244, o29x1551, o29x2042,
    o29x1475, o29x1580, o29x2082, o29x1556, o29x1745,
   o29x1930, o29x1948, o29x1858] q29x1f2_part_0105 q29x1f2_part_0106 q29x1f2_part_0107
    q29x1f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0110 : Tree := (.leaf [o29x1580,
   o29x2174])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0111 : Tree := (.leaf [o29x1580,o29x2082,o29x2241])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0112 : Tree := (.leaf [o29x2042,o29x1580,o29x1594,o29x2174])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0113 : Tree := (.leaf [o29x2042,o29x1594,o29x2174])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0114 : Tree := (.split [o29x1295, o29x1244, o29x1551,
    o29x1987, o29x1745, o29x1357, o29x1948] q29x1f2_part_0110 q29x1f2_part_0111 q29x1f2_part_0112
    q29x1f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0115 : Tree := (.split [o29x1994, o29x1552, o29x1553,
    o29x2041, o29x1572, o29x1529, o29x1470, o29x1477,
   o29x1198, o29x1977, o29x2080, o29x1607, o29x1825, o29x1489, o29x2243, o29x2074, o29x1557,
   o29x1358, o29x2242, o29x2057, o29x1863, o29x1880, o29x2244, o29x1314, o29x2245, o29x2246,
   o29x1906, o29x1600, o29x1791, o29x1559, o29x1497, o29x2247, o29x1601, o29x2238, o29x1422,
   o29x1426, o29x2248, o29x2249, o29x1569, o29x1771, o29x1590, o29x2250, o29x2251, o29x1442,
   o29x2252, o29x2253, o29x1238] q29x1f2_part_0099 q29x1f2_part_0104 q29x1f2_part_0109
    q29x1f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0116 : Tree := (.leaf [o29x1301, o29x1550, o29x1905,
    o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0117 : Tree := (.leaf [o29x1301,o29x1550,o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0118 : Tree := (.leaf [o29x1994,o29x1743,o29x1559])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0119 : Tree := (.leaf
    [o29x1550,o29x1821,o29x1249,o29x1251,o29x1743])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0120 : Tree := (.split [o29x1660, o29x1451,
   o29x1488, o29x1204, o29x1256, o29x2192, o29x1907, o29x1497, o29x1639, o29x1776, o29x1640]
    q29x1f2_part_0116 q29x1f2_part_0117 q29x1f2_part_0118 q29x1f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0121 : Tree := (.leaf [o29x1301, o29x1660])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0122 : Tree := (.leaf [o29x1301,o29x1553])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0123 : Tree := (.leaf [o29x1660,o29x1553,o29x2074,o29x2253])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0124 : Tree := (.leaf [o29x1660])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0125 : Tree := (.split [o29x1994, o29x1451, o29x1198,
    o29x2234, o29x1358, o29x2245, o29x1600, o29x1559,
   o29x1497, o29x1639, o29x1640, o29x1676, o29x1238] q29x1f2_part_0121 q29x1f2_part_0122
    q29x1f2_part_0123 q29x1f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0126 : Tree := (.leaf [o29x1451, o29x2192, o29x1639])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0127 : Tree := (.leaf [o29x1553,o29x1451,o29x2253])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0128 : Tree := (.leaf [o29x1242,o29x1594,o29x1779,o29x1762])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0129 : Tree := (.leaf [o29x1242,o29x1779,o29x2192])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0130 : Tree := (.split [o29x1994, o29x1660, o29x1198,
    o29x1489, o29x2029, o29x1745, o29x2074, o29x1358,
   o29x2245, o29x1559, o29x1497, o29x1422, o29x1238] q29x1f2_part_0126 q29x1f2_part_0127
    q29x1f2_part_0128 q29x1f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0131 : Tree := (.leaf [o29x1249,o29x1251,o29x1784,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0132 : Tree := (.leaf [o29x1559,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0133 : Tree := (.leaf [o29x1779,o29x1559,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0134 : Tree := (.leaf [o29x1779,o29x1249,o29x1251,o29x1784])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0135 : Tree := (.split [o29x1242,o29x1994,o29x2192,o29x1745]
    q29x1f2_part_0131 q29x1f2_part_0132 q29x1f2_part_0133 q29x1f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0136 : Tree := (.split [o29x1295, o29x1244, o29x2070,
    o29x1551, o29x2041, o29x1572, o29x1529, o29x1470,
   o29x1250, o29x1825, o29x2174, o29x1357, o29x1557, o29x1863, o29x1567, o29x1831, o29x1217,
   o29x2193, o29x1791, o29x2084, o29x2237, o29x1277, o29x2198, o29x1279, o29x1601, o29x2238,
   o29x2249, o29x2214, o29x1569, o29x1771, o29x1590, o29x1806] q29x1f2_part_0120 q29x1f2_part_0125
    q29x1f2_part_0130 q29x1f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0137 : Tree := (.split [o29x1484, o29x1549, o29x1530,
    o29x2040, o29x1200, o29x1531, o29x1597, o29x1532,
   o29x1203, o29x1310, o29x1533, o29x1911, o29x1258, o29x1785, o29x1458, o29x2202, o29x1210,
   o29x1617, o29x1612, o29x1881, o29x1535, o29x1346, o29x1387, o29x2225, o29x1388, o29x1536,
   o29x2031, o29x1265, o29x1538, o29x2179, o29x2226, o29x1222, o29x2227, o29x2228, o29x1585,
   o29x2229, o29x1586, o29x1225, o29x2230, o29x2200, o29x1544, o29x2231, o29x2232, o29x2233,
   o29x2185, o29x2206, o29x2067, o29x1901, o29x1570, o29x1546, o29x1812, o29x2195, o29x2201]
    q29x1f2_part_0077 q29x1f2_part_0094 q29x1f2_part_0115 q29x1f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0138 : Tree := (.leaf [o29x1251, o29x1256, o29x1258,
    o29x1784])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0139 : Tree := (.leaf [o29x1258,o29x1559,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0140 : Tree := (.leaf [o29x1559,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0141 : Tree := (.leaf [o29x1251,o29x1256,o29x1784,o29x1559])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0142 : Tree := (.split [o29x1484, o29x1295,
   o29x1200, o29x2172] q29x1f2_part_0138 q29x1f2_part_0139 q29x1f2_part_0140 q29x1f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0143 : Tree := (.leaf [o29x1295, o29x1977, o29x2172])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0144 : Tree := (.leaf [o29x1295,o29x1529,o29x1977,o29x1238])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0145 : Tree := (.leaf [o29x1965,o29x2043,o29x2267])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0146 : Tree := (.leaf [o29x1965,o29x2172,o29x2096])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0147 : Tree := (.split [o29x1484, o29x1247, o29x1734,
    o29x1200, o29x1531, o29x1597, o29x1607, o29x1880,
   o29x2246, o29x1559, o29x1497, o29x1762, o29x1957] q29x1f2_part_0143 q29x1f2_part_0144
    q29x1f2_part_0145 q29x1f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0148 : Tree := (.leaf [o29x1247])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0149 : Tree := (.leaf [o29x1247,o29x2043,o29x1597,o29x2267])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0150 : Tree := (.leaf [o29x1819,o29x2043])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0151 : Tree := (.leaf [o29x1819,o29x1247])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0152 : Tree := (.split [o29x1484, o29x1965, o29x1734,
    o29x1880, o29x2268, o29x2246, o29x1492, o29x1559,
   o29x1497, o29x2096, o29x2097, o29x2130, o29x1762] q29x1f2_part_0148 q29x1f2_part_0149
    q29x1f2_part_0150 q29x1f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0153 : Tree := (.leaf [o29x1304, o29x1246, o29x1203,
    o29x1256, o29x1784])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0154 : Tree := (.leaf [o29x1484,o29x1203,o29x1497])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0155 : Tree := (.leaf [o29x1819,o29x1246,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0156 : Tree := (.leaf [o29x1819,o29x1246,o29x1387,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0157 : Tree := (.split [o29x1965, o29x1247, o29x1249,
    o29x2172, o29x1740, o29x1995, o29x1389, o29x1559,
   o29x2096, o29x2097, o29x1221] q29x1f2_part_0153 q29x1f2_part_0154 q29x1f2_part_0155
    q29x1f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0158 : Tree := (.split [o29x1242, o29x1591, o29x1244,
    o29x1551, o29x1549, o29x1572, o29x1594, o29x1470,
   o29x1310, o29x1785, o29x2053, o29x1311, o29x2264, o29x1612, o29x1881, o29x1346, o29x1753,
   o29x2225, o29x1265, o29x1274, o29x1586, o29x1225, o29x2069, o29x2250, o29x2232, o29x2233,
   o29x2206, o29x2265, o29x1614, o29x1812, o29x2266, o29x1815] q29x1f2_part_0142 q29x1f2_part_0147
    q29x1f2_part_0152 q29x1f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0159 : Tree := (.leaf [o29x1552, o29x1529, o29x2264])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0160 : Tree := (.leaf [o29x1552,o29x1475,o29x1529,o29x2264])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0161 : Tree := (.leaf [o29x1475,o29x1611,o29x2270])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0162 : Tree := (.leaf [o29x1475,o29x2264])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0163 : Tree := (.split [o29x1242, o29x1553, o29x1244,
    o29x1477, o29x1200,
   o29x1881, o29x1442] q29x1f2_part_0159 q29x1f2_part_0160 q29x1f2_part_0161 q29x1f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0164 : Tree := (.leaf [o29x1529, o29x2202, o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0165 : Tree := (.leaf [o29x1529,o29x1422,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0166 : Tree := (.leaf [o29x1242,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0167 : Tree := (.leaf [o29x1242,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0168 : Tree := (.split [o29x1552, o29x1553, o29x1244,
    o29x1475, o29x1580, o29x1200, o29x2044, o29x1611,
   o29x1416, o29x1315, o29x1442] q29x1f2_part_0164 q29x1f2_part_0165 q29x1f2_part_0166
    q29x1f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0169 : Tree := (.leaf [o29x1553, o29x1244, o29x1881,
   o29x1442])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0170 : Tree := (.leaf [o29x1552,o29x1553,o29x1551,o29x1929])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0171 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0172 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0173 : Tree := (.split [o29x1242, o29x1475, o29x1477,
    o29x2080, o29x1922, o29x2044, o29x1611, o29x1907,
   o29x2097, o29x2130, o29x1917, o29x2270, o29x2271] q29x1f2_part_0169 q29x1f2_part_0170
    q29x1f2_part_0171 q29x1f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0174 : Tree := (.leaf [o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0175 : Tree := (.leaf [o29x1553,o29x2270])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0176 : Tree := (.leaf [o29x1819,o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0177 : Tree := (.leaf [o29x1819,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0178 : Tree := (.split
    [o29x1242,o29x1244,o29x1965,o29x1200,o29x1881,o29x1907,o29x1917] q29x1f2_part_0174
    q29x1f2_part_0175 q29x1f2_part_0176 q29x1f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0179 : Tree := (.split [o29x1484, o29x2042, o29x2043,
    o29x1549, o29x1572, o29x1594, o29x1470, o29x1987,
   o29x1734, o29x1597, o29x1607, o29x2269, o29x1489, o29x1310, o29x1464, o29x1609, o29x1358,
   o29x2242, o29x1830, o29x1880, o29x1612, o29x2244, o29x1346, o29x1573, o29x2245, o29x2246,
   o29x1388, o29x1492, o29x1559, o29x1497, o29x1265, o29x2247, o29x2267, o29x1762, o29x1601,
   o29x1586, o29x1225, o29x2069, o29x2248, o29x1948, o29x1950, o29x2250, o29x2232, o29x1957,
   o29x2233, o29x2251, o29x2252] q29x1f2_part_0163 q29x1f2_part_0168 q29x1f2_part_0173
    q29x1f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0180 : Tree := (.leaf [o29x1484, o29x1244])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0181 : Tree := (.leaf [o29x1484,o29x1244,o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0182 : Tree := (.leaf [o29x1484,o29x1881,o29x2244,o29x1573])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0183 : Tree := (.leaf [o29x1244,o29x1738,o29x1881,o29x1318])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0184 : Tree := (.split [o29x1242, o29x1591, o29x1489,
    o29x1785, o29x1388, o29x1391, o29x1899] q29x1f2_part_0180 q29x1f2_part_0181 q29x1f2_part_0182
    q29x1f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0185 : Tree := (.leaf
    [o29x1242,o29x1484,o29x2080,o29x2244,o29x1573,o29x1388])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0186 : Tree := (.leaf [o29x1242, o29x1484, o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0187 : Tree := (.leaf [o29x1242,o29x1484,o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0188 : Tree := (.leaf [o29x1484,o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0189 : Tree := (.leaf [o29x1242,o29x1733,o29x1870])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0190 : Tree := (.split [o29x1868, o29x1738, o29x1489,
    o29x1787, o29x2056, o29x1881, o29x1491, o29x1391,
   o29x1838, o29x2272, o29x2054, o29x1899] q29x1f2_part_0186 q29x1f2_part_0187 q29x1f2_part_0188
    q29x1f2_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0191 : Tree := (.leaf [o29x1244, o29x1489, o29x1785,
    o29x1391])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0192 : Tree := (.leaf [o29x1489,o29x1391,o29x2054])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0193 : Tree := (.leaf [o29x1733,o29x1391])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0194 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0195 : Tree := (.split [o29x1242, o29x1591, o29x1868,
    o29x1738, o29x1881, o29x1838, o29x2272, o29x1899] q29x1f2_part_0191 q29x1f2_part_0192
    q29x1f2_part_0193 q29x1f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0196 : Tree := (.split [o29x1819, o29x1894, o29x2042,
    o29x2043, o29x1475, o29x1860, o29x1594, o29x1966,
   o29x1470, o29x1987, o29x1734, o29x1736, o29x1554, o29x1922, o29x1607, o29x2044, o29x1872,
   o29x2045, o29x1358, o29x1830, o29x2053, o29x1480, o29x1880, o29x1612, o29x2030, o29x1975,
   o29x1492, o29x1907, o29x1559, o29x1497, o29x2079, o29x2097, o29x1891, o29x1941, o29x2077,
   o29x1586, o29x1950, o29x1952, o29x2250, o29x2001, o29x2051, o29x1957, o29x1959, o29x2078]
    q29x1f2_part_0184 q29x1f2_part_0185 q29x1f2_part_0190 q29x1f2_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0197 : Tree := (.leaf [o29x1295, o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0198 : Tree := (.leaf [o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0199 : Tree := (.leaf [o29x1736,o29x1738])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0200 : Tree := (.leaf [o29x1295,o29x1736,o29x1738,o29x1750])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0201 : Tree := (.split [o29x1591, o29x1246, o29x1247,
    o29x1249,
   o29x1754, o29x1274, o29x2059] q29x1f2_part_0197 q29x1f2_part_0198 q29x1f2_part_0199
    q29x1f2_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0202 : Tree := (.leaf [o29x1247, o29x2059, o29x2191])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0203 : Tree := (.leaf
    [o29x2043,o29x1489,o29x2045,o29x2264,o29x1318,o29x1391,o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0204 : Tree := (.leaf [o29x2043,o29x1738,o29x2045,o29x1899])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0205 : Tree := (.leaf
    [o29x1247,o29x2043,o29x1738,o29x1754,o29x2059])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0206 : Tree := (.split [o29x1591, o29x1966, o29x1736,
    o29x2053, o29x1480, o29x1612, o29x1497, o29x1274,
   o29x2265] q29x1f2_part_0202 q29x1f2_part_0203 q29x1f2_part_0204 q29x1f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0207 : Tree := (.leaf [o29x1247, o29x1754, o29x2059])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0209 : Tree := (.leaf [o29x1733,o29x1754])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0210 : Tree := (.leaf [o29x1295,o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0211 : Tree := (.split [o29x1591, o29x2043, o29x1868,
    o29x1966, o29x1736, o29x1738, o29x2045, o29x2053,
   o29x1612, o29x1497, o29x2275, o29x2001, o29x1899] q29x1f2_part_0207 q29x1f2_part_0208
    q29x1f2_part_0209 q29x1f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0212 : Tree := (.leaf [o29x1295,o29x1733,o29x1246])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0213 : Tree := (.split [o29x1242, o29x1819, o29x1244,
    o29x1860, o29x1594, o29x1987, o29x1734, o29x2273,
   o29x1740, o29x1742, o29x1995, o29x1783, o29x1598, o29x1785, o29x1880, o29x2268, o29x1881,
   o29x2030, o29x1346, o29x1975, o29x1907, o29x1559, o29x2079, o29x1837, o29x1838, o29x2097,
   o29x1764, o29x2018, o29x1941, o29x2077, o29x1952, o29x2250, o29x2035, o29x1957, o29x1959,
   o29x2037, o29x1910, o29x1815, o29x2274] q29x1f2_part_0201 q29x1f2_part_0206 q29x1f2_part_0211
    q29x1f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0214 : Tree := (.split [o29x1994, o29x2041, o29x1395,
    o29x1779, o29x1250, o29x1973, o29x1532, o29x1825,
   o29x1743, o29x1533, o29x2028, o29x1548, o29x2029, o29x1745, o29x2074, o29x1357, o29x1557,
   o29x1589, o29x1905, o29x1863, o29x2086, o29x2255, o29x1751, o29x1906, o29x2193, o29x1791,
   o29x1536, o29x2031, o29x1383, o29x2055, o29x2033, o29x1277, o29x2213, o29x2209, o29x2238,
   o29x2256, o29x2068, o29x2249, o29x2214, o29x2257, o29x1587, o29x1569, o29x1771, o29x2258,
   o29x2259, o29x2260, o29x1772, o29x2261, o29x2066, o29x2262, o29x2038, o29x2189, o29x2263]
    q29x1f2_part_0158 q29x1f2_part_0179 q29x1f2_part_0196 q29x1f2_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0217 : Tree := (.leaf [o29x2170])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0218 : Tree := (.leaf [o29x2170])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0219 : Tree := (.split [o29x1250, o29x2180, o29x2194]
    q29x1f2_part_0215 q29x1f2_part_0216 q29x1f2_part_0217 q29x1f2_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0220 : Tree := (.leaf [o29x2194])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0221 : Tree := (.leaf [o29x2213])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0222 : Tree := (.leaf [o29x2213])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0223 : Tree := (.leaf [o29x2213])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0224 : Tree := (.split [o29x1250,o29x2079,o29x2180]
    q29x1f2_part_0220 q29x1f2_part_0221 q29x1f2_part_0222 q29x1f2_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0225 : Tree := (.leaf [o29x1974,o29x1753,o29x2170,o29x2213])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0226 : Tree := (.leaf [o29x1250,o29x1974,o29x2170,o29x2213])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0227 : Tree := (.split [o29x1243,
   o29x1294, o29x1295, o29x1551, o29x1251, o29x1257, o29x1784, o29x1790, o29x1400, o29x2225,
   o29x2284, o29x2224] q29x1f2_part_0219 q29x1f2_part_0224 q29x1f2_part_0225 q29x1f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0228 : Tree := (.leaf [o29x1243, o29x1294,
   o29x1258])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0229 : Tree := (.leaf
    [o29x1245,o29x1258,o29x2086,o29x2203,o29x2219,o29x2211,o29x2195])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0230 : Tree := (.leaf
    [o29x1294,o29x1974,o29x2029,o29x1885,o29x2266])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0231 : Tree := (.leaf [o29x1243,o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0232 : Tree := (.split [o29x1295, o29x1661, o29x1304,
    o29x1250, o29x2175, o29x1513, o29x2197, o29x1790,
   o29x1264, o29x1389, o29x2218, o29x2180, o29x2165, o29x2201] q29x1f2_part_0228 q29x1f2_part_0229
    q29x1f2_part_0230 q29x1f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0233 : Tree := (.leaf [o29x1200, o29x1203, o29x1258,
    o29x1790, o29x1264, o29x1217, o29x2183,
   o29x1336, o29x2211])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0234 : Tree := (.leaf [o29x1994,o29x1484,o29x1258])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0235 : Tree := (.leaf
    [o29x1994,o29x1591,o29x1734,o29x2074,o29x1790,o29x2216])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0236 : Tree := (.leaf
    [o29x1661,o29x1246,o29x1734,o29x1790,o29x1400,o29x1885])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0237 : Tree := (.split [o29x1295, o29x1304, o29x1572,
    o29x1250, o29x1310, o29x2029, o29x2175, o29x1513,
   o29x1389, o29x2218, o29x2203, o29x2046, o29x2219, o29x2117, o29x2286, o29x1547, o29x2195,
   o29x2266] q29x1f2_part_0233 q29x1f2_part_0234 q29x1f2_part_0235 q29x1f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0238 : Tree := (.leaf [o29x1994,
   o29x1304])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0239 : Tree := (.leaf [o29x1994,o29x1304])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0240 : Tree := (.leaf [o29x1994,o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0241 : Tree := (.leaf [o29x1294,o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0242 : Tree := (.split [o29x1295, o29x1661, o29x1246,
    o29x1734, o29x1250, o29x2029, o29x1790, o29x1389,
   o29x1885, o29x1934, o29x2287, o29x2203, o29x2046, o29x2219, o29x2266] q29x1f2_part_0238
    q29x1f2_part_0239 q29x1f2_part_0240 q29x1f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0243 : Tree := (.leaf [o29x1752, o29x2201])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0244 : Tree := (.leaf [o29x2029,o29x1389])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0245 : Tree := (.leaf [o29x2029])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0246 : Tree := (.leaf [o29x2029,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0247 : Tree := (.split [o29x1294, o29x1295, o29x1734,
    o29x1974, o29x2288, o29x1790, o29x1400, o29x1885,
   o29x1836, o29x2287, o29x1808, o29x1811, o29x2266] q29x1f2_part_0243 q29x1f2_part_0244
    q29x1f2_part_0245 q29x1f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0248 : Tree := (.split [o29x1551, o29x1549, o29x1395,
    o29x2172, o29x1862, o29x1251, o29x1532, o29x1825,
   o29x1533, o29x1344, o29x1784, o29x1831, o29x1617, o29x1311, o29x2255, o29x1881, o29x1346,
   o29x1753, o29x2225, o29x1907, o29x2079, o29x2032, o29x1837, o29x2178, o29x2033, o29x1221,
   o29x1274, o29x1277, o29x2213, o29x2209, o29x2285, o29x2155, o29x2069, o29x2214, o29x1706,
   o29x1291, o29x2066, o29x2184, o29x2262, o29x1901, o29x1234, o29x1338, o29x2217, o29x1812]
    q29x1f2_part_0232 q29x1f2_part_0237 q29x1f2_part_0242 q29x1f2_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0249 : Tree := (.leaf [o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0250 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0251 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0252 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0253 : Tree := (.split [o29x1294, o29x1551, o29x1738,
   o29x1251, o29x1533, o29x1344, o29x1784, o29x1752, o29x1808] q29x1f2_part_0249 q29x1f2_part_0250
    q29x1f2_part_0251 q29x1f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0254 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0255 : Tree := (.leaf [o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0256 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0257 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0258 : Tree := (.split
    [o29x1994,o29x1819,o29x2086,o29x1750,o29x2089] q29x1f2_part_0254 q29x1f2_part_0255
    q29x1f2_part_0256 q29x1f2_part_0257)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0259 : Tree := (.leaf [o29x1994,o29x1294,o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0260 : Tree := (.leaf [o29x1294,o29x1819,o29x1551,o29x1784])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0261 : Tree := (.split [o29x1295, o29x1661, o29x1246,
    o29x1549, o29x1734, o29x1735, o29x1530, o29x1862,
   o29x1782, o29x1742, o29x1743, o29x2029, o29x1748, o29x1831, o29x1617, o29x1749, o29x1753,
   o29x1790, o29x1754, o29x1907, o29x1297, o29x2031, o29x1885, o29x1934, o29x1836, o29x1837,
   o29x2213, o29x1278, o29x1762, o29x1764, o29x2209, o29x2262, o29x2059, o29x2037, o29x1901,
   o29x1811, o29x1855, o29x2289, o29x2266, o29x1910] q29x1f2_part_0253 q29x1f2_part_0258
    q29x1f2_part_0259 q29x1f2_part_0260)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0262 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0263 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0264 : Tree := (.leaf [o29x1934])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0265 : Tree := (.leaf [o29x1550,o29x1802])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0266 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0267 : Tree := (.split
    [o29x1549,o29x1251,o29x2221,o29x1400,o29x1836,o29x1901,o29x2266] q29x1f2_part_0263
    q29x1f2_part_0264 q29x1f2_part_0265 q29x1f2_part_0266)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0269 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0270 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0271 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0272 : Tree := (.split [o29x1550,o29x1802,o29x1901]
    q29x1f2_part_0268 q29x1f2_part_0269 q29x1f2_part_0270 q29x1f2_part_0271)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0273 : Tree := (.leaf [o29x1243])
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0274 : Tree := (.split [o29x1294, o29x1295, o29x1551,
    o29x1734, o29x1735, o29x1778, o29x2172, o29x1257,
   o29x1344, o29x1784, o29x1748, o29x1788, o29x1617, o29x1749, o29x1752, o29x1753, o29x1790,
   o29x2113, o29x2225, o29x1755, o29x2290, o29x2213, o29x2291, o29x2209, o29x1803, o29x1808,
   o29x1810, o29x1811, o29x1812] q29x1f2_part_0262 q29x1f2_part_0267 q29x1f2_part_0272
    q29x1f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0275 : Tree := (.split [o29x1242, o29x1821, o29x1244,
    o29x1247, o29x1779, o29x1249, o29x1861, o29x2273,
   o29x1911, o29x1256, o29x2192, o29x1785, o29x2212, o29x2011, o29x2264, o29x1387, o29x2276,
   o29x2277, o29x1983, o29x2055, o29x2278, o29x2096, o29x1685, o29x1273, o29x2279, o29x2280,
   o29x2179, o29x1760, o29x2281, o29x2016, o29x2239, o29x2204, o29x2257, o29x2220, o29x2021,
   o29x2282, o29x2283, o29x2036, o29x1773, o29x2168, o29x1809, o29x2207, o29x1545, o29x1546,
   o29x2027, o29x2189, o29x1237, o29x2222, o29x1815, o29x1393, o29x1912] q29x1f2_part_0227
    q29x1f2_part_0248 q29x1f2_part_0261 q29x1f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x1f2_part_0276 : Tree := (.split [] q29x1f2_part_0060 q29x1f2_part_0137
    q29x1f2_part_0214 q29x1f2_part_0275)

/-- Generated certificate tree. -/
noncomputable def q29x1f2 : Tree := q29x1f2_part_0276
theorem okq29x1f2 : (covered 29 dirs29 (0, 4, 4) (0, 1, 0) (1, 0, 1) q29x1f2 |||
  (sunMask% [
      "8201z10/4029z30/1z31/12z233/2004z81/4z517/108z30/2z135/50010044004010000000002",
      "008z51/2z73/800400008z60/10000004001z58/4z103/8z377/8z87/1z106/1z324/2080104z1",
      "8/82z31/104z37/1z187/48z33/2z141/1800800400az22/600408010000az29/1z88/cz10/1z8",
      "2/4z179/28z67/8z287/1042z21/21z14/8z142/10081z34/102z28/1z123/81z92/4z38/8z37/",
      "118z25/180000002z73/14z35/8z27/204z71/2z38/6006z40/6z29/1z41/842z44/21z13/2z15",
      "3/800300804e2z11/400e40018z36/52820408z325/10204z981/1z13/1008z333/9z67/1z120/",
      "1z176/801z14/4z51/1z430/82021002021z24/1280002z26/a000002z115/2000082z14/20004",
      "1z16/41z56/8z139/4z105/1z525/10008001z78/8z109/2z235/804410000441z50/82z16/8z6",
      "1/20000800001z72/20cz24/3z30/200480024z178/4008z34/8z58/21z58/4z242/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
