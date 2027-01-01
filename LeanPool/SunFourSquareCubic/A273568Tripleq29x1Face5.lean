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


/-- Subdivision tree `q29x1f5` for the tripleq29x1face5 case. -/
noncomputable def q29x1f5_part_0000 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0001 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0002 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0003 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0004 : Tree := (.split [o29x1484, o29x1301, o29x1377,
    o29x1549, o29x1572, o29x2062, o29x1356, o29x1511, o29x1412, o29x1567, o29x1512, o29x1606,
    o29x1617, o29x1490, o29x1388, o29x1389, o29x1265, o29x1422, o29x1423, o29x1569, o29x2420]
    q29x1f5_part_0000 q29x1f5_part_0001 q29x1f5_part_0002 q29x1f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0005 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0006 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0007 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0008 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0009 : Tree := (.split [o29x1301, o29x1591, o29x1377,
    o29x1350, o29x1475, o29x1594, o29x1353, o29x1408,
   o29x1253, o29x1995, o29x1356, o29x1412, o29x1627, o29x1389, o29x1422, o29x1425, o29x2421,
   o29x1569, o29x2420] q29x1f5_part_0005 q29x1f5_part_0006 q29x1f5_part_0007 q29x1f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0010 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0011 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0012 : Tree := (.leaf [o29x1305])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0013 : Tree := (.leaf [o29x1305])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0014 : Tree := (.split [o29x1377,
   o29x1533, o29x2202, o29x1490] q29x1f5_part_0010 q29x1f5_part_0011 q29x1f5_part_0012
    q29x1f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0015 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0016 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0019 : Tree := (.split
    [o29x1301,o29x1305,o29x1356,o29x1490,o29x1389,o29x1265,o29x2270] q29x1f5_part_0015
    q29x1f5_part_0016 q29x1f5_part_0017 q29x1f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0020 : Tree := (.leaf [o29x1244,
   o29x1426, o29x1333])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0021 : Tree := (.leaf [o29x1252,o29x1305,o29x1881])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0022 : Tree := (.leaf [o29x2193,o29x1957,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0023 : Tree := (.leaf [o29x2193,o29x1333,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0024 : Tree := (.split [o29x2044, o29x1825, o29x2202,
    o29x2075, o29x2225, o29x1265, o29x2270] q29x1f5_part_0020 q29x1f5_part_0021 q29x1f5_part_0022
    q29x1f5_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0025 : Tree := (.leaf [o29x1305])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0026 : Tree := (.leaf [o29x1305])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0027 : Tree := (.leaf [o29x2202,o29x1957,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0028 : Tree := (.leaf [o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0029 : Tree := (.split [o29x1252, o29x2044, o29x1825,
    o29x1782, o29x2075, o29x1265, o29x2424, o29x1333] q29x1f5_part_0025 q29x1f5_part_0026
    q29x1f5_part_0027 q29x1f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0030 : Tree := (.split [o29x1994, o29x1484, o29x1475,
    o29x1549, o29x1572, o29x1607, o29x2082, o29x2062,
   o29x2243, o29x2242, o29x2246, o29x1906, o29x1388, o29x1497, o29x1422, o29x1586, o29x2422,
   o29x2254, o29x2248, o29x2214, o29x1569, o29x2423, o29x2251, o29x1442] q29x1f5_part_0014
    q29x1f5_part_0019 q29x1f5_part_0024 q29x1f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0031 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0032 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0033 : Tree := (.leaf [o29x2075])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0034 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0035 : Tree := (.split [o29x1301, o29x1353, o29x1356,
    o29x1388, o29x1422, o29x1586, o29x1569] q29x1f5_part_0031 q29x1f5_part_0032 q29x1f5_part_0033
    q29x1f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0036 : Tree := (.leaf [o29x1356,o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0037 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0038 : Tree := (.leaf [o29x1497,o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0039 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0040 : Tree := (.split [o29x1301,o29x1377,o29x1410,o29x2421]
    q29x1f5_part_0036 q29x1f5_part_0037 q29x1f5_part_0038 q29x1f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0041 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0042 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0043 : Tree := (.leaf [o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0044 : Tree := (.leaf [o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0045 : Tree := (.split [o29x1987, o29x1870, o29x1607,
    o29x2044, o29x1782, o29x2243, o29x1497, o29x1422,
   o29x1586, o29x2248, o29x2214, o29x1569, o29x2066] q29x1f5_part_0041 q29x1f5_part_0042
    q29x1f5_part_0043 q29x1f5_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0046 : Tree := (.leaf [o29x1410,o29x1422,o29x1569])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0047 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0048 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0049 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0050 : Tree := (.split [o29x1451,o29x1377,o29x1782]
    q29x1f5_part_0046 q29x1f5_part_0047 q29x1f5_part_0048 q29x1f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0051 : Tree := (.split [o29x1994, o29x1484, o29x1475,
    o29x1860, o29x1572, o29x1594, o29x1966, o29x1351,
   o29x1252, o29x1305, o29x1412, o29x1389, o29x2270, o29x2424, o29x2020, o29x2251, o29x2420]
    q29x1f5_part_0035 q29x1f5_part_0040 q29x1f5_part_0045 q29x1f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0052 : Tree := (.split [o29x1579, o29x1487, o29x1341,
    o29x1580, o29x1454, o29x1529, o29x1470,
    o29x1477, o29x2269, o29x1478, o29x1489, o29x1556, o29x1582, o29x1358, o29x1589, o29x1599,
    o29x1571, o29x2053, o29x1583, o29x1558, o29x2416, o29x2030, o29x1314, o29x1600, o29x1584,
    o29x1559, o29x1601, o29x1585, o29x2017, o29x2182, o29x2000, o29x2256, o29x2417, o29x1544,
    o29x1590, o29x2034, o29x2418, o29x2419, o29x2206] q29x1f5_part_0004 q29x1f5_part_0009
    q29x1f5_part_0030 q29x1f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0053 : Tree := (.leaf [o29x1579, o29x1487, o29x1196,
    o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0054 : Tree := (.leaf [o29x1450,o29x1487,o29x1302,o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0055 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0056 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0057 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0058 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0059 : Tree := (.split [o29x1579, o29x1487, o29x1994,
    o29x1341, o29x1454, o29x1470, o29x1477, o29x1870,
   o29x1252, o29x2269, o29x1309, o29x1625, o29x1589, o29x2434, o29x2020, o29x1443, o29x2420]
    q29x1f5_part_0055 q29x1f5_part_0056 q29x1f5_part_0057 q29x1f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0060 : Tree := (.leaf
    [o29x1994,o29x1552,o29x1197,o29x2042,o29x2043])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0061 : Tree := (.split [o29x1484, o29x1301, o29x1553,
    o29x1377, o29x1350, o29x1475, o29x2080, o29x1555,
   o29x1353, o29x2082, o29x1478, o29x1489, o29x2425, o29x1598, o29x2045, o29x1687, o29x1599,
   o29x2151, o29x2426, o29x2063, o29x2064, o29x1362, o29x1492, o29x2427, o29x2065, o29x2335,
   o29x2428, o29x2270, o29x1671, o29x2429, o29x2430, o29x1592, o29x1433, o29x1984, o29x1495,
   o29x2431, o29x1369, o29x1564, o29x1374, o29x2432, o29x2342, o29x2060, o29x2433] q29x1f5_part_0053
    q29x1f5_part_0054 q29x1f5_part_0059 q29x1f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0062 : Tree := (.leaf [o29x2225, o29x1422, o29x2254])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0063 : Tree := (.leaf [o29x2225,o29x1839,o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0064 : Tree := (.leaf [o29x1551,o29x1839,o29x1950])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0065 : Tree := (.leaf [o29x1826,o29x1782,o29x1357])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0066 : Tree := (.split [o29x1556, o29x1310, o29x1599,
    o29x2255, o29x2193, o29x1791,
   o29x1601] q29x1f5_part_0062 q29x1f5_part_0063 q29x1f5_part_0064 q29x1f5_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0067 : Tree := (.leaf [o29x2255, o29x1422, o29x2254])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0068 : Tree := (.leaf [o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0069 : Tree := (.leaf [o29x1826])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0070 : Tree := (.leaf [o29x1826])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0071 : Tree := (.split [o29x1252, o29x1872, o29x1782,
    o29x1556, o29x1599, o29x1791, o29x1839, o29x2441] q29x1f5_part_0067 q29x1f5_part_0068
    q29x1f5_part_0069 q29x1f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0072 : Tree := (.leaf [o29x1826])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0073 : Tree := (.leaf [o29x1826])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0074 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0075 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0076 : Tree := (.split [o29x1894,o29x1532,o29x2255,o29x1996]
    q29x1f5_part_0072 q29x1f5_part_0073 q29x1f5_part_0074 q29x1f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0079 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0080 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0081 : Tree := (.split
    [o29x1819,o29x1872,o29x1826,o29x1996,o29x1907,o29x1791,o29x2241] q29x1f5_part_0077
    q29x1f5_part_0078 q29x1f5_part_0079 q29x1f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0082 : Tree := (.split [o29x1994, o29x1484, o29x2041,
    o29x1580,
   o29x1470, o29x2269, o29x1581, o29x1489, o29x1611, o29x2244, o29x2245, o29x1906, o29x1388,
   o29x1559, o29x2238, o29x1586, o29x2422, o29x2248, o29x1948, o29x2440, o29x2423, o29x1957,
   o29x2271, o29x2251] q29x1f5_part_0066 q29x1f5_part_0071 q29x1f5_part_0076 q29x1f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0083 : Tree := (.leaf [o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0084 : Tree := (.leaf [o29x1422])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0085 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0086 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0087 : Tree := (.split [o29x1351, o29x1477, o29x1252,
    o29x2269, o29x1489, o29x1556, o29x1559, o29x2238,
   o29x1585, o29x1586, o29x2440, o29x1957, o29x2251] q29x1f5_part_0083 q29x1f5_part_0084
    q29x1f5_part_0085 q29x1f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0088 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0089 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0090 : Tree := (.leaf [o29x1923,o29x1586,o29x1957])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0091 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0092 : Tree := (.split [o29x1894,o29x1965,o29x1252]
    q29x1f5_part_0088 q29x1f5_part_0089 q29x1f5_part_0090 q29x1f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0093 : Tree := (.leaf [o29x1599])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0094 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0095 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0096 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0097 : Tree := (.split
    [o29x1819,o29x1872,o29x1873,o29x1906,o29x2238,o29x1586,o29x1957] q29x1f5_part_0093
    q29x1f5_part_0094 q29x1f5_part_0095 q29x1f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0098 : Tree := (.leaf [o29x1559,o29x1586])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0099 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0100 : Tree := (.leaf [o29x1872,o29x1586])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0101 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0102 : Tree := (.split [o29x1819,o29x1894,o29x1923,o29x2443]
    q29x1f5_part_0098 q29x1f5_part_0099 q29x1f5_part_0100 q29x1f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0103 : Tree := (.split [o29x1994, o29x1484, o29x1341,
    o29x1580, o29x1454, o29x1529, o29x1470, o29x1870,
   o29x1826, o29x1782, o29x1929, o29x1907, o29x2248, o29x2442, o29x2241, o29x2441, o29x1524]
    q29x1f5_part_0087 q29x1f5_part_0092 q29x1f5_part_0097 q29x1f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0104 : Tree := (.leaf [o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0105 : Tree := (.leaf [o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0106 : Tree := (.leaf [o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0107 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0108 : Tree := (.split [o29x1994, o29x1819, o29x1894,
    o29x2041, o29x1470, o29x1872, o29x1581, o29x2010,
   o29x2053, o29x2086, o29x1480, o29x2012, o29x1929, o29x1906, o29x1996, o29x1907, o29x1791,
   o29x1586, o29x2442, o29x1952, o29x1957] q29x1f5_part_0104 q29x1f5_part_0105 q29x1f5_part_0106
    q29x1f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0109 : Tree := (.leaf [o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0110 : Tree := (.leaf [o29x1484])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0111 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0112 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0113 : Tree := (.split [o29x1819, o29x1894, o29x2070,
    o29x1867, o29x1580, o29x1529, o29x1824, o29x1488,
   o29x1872, o29x1873, o29x1783, o29x2093, o29x1929, o29x1907, o29x1941, o29x2443, o29x1586,
   o29x2442, o29x1957] q29x1f5_part_0109 q29x1f5_part_0110 q29x1f5_part_0111 q29x1f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0114 : Tree := (.split [o29x1579, o29x1487, o29x1475,
    o29x1860, o29x1572, o29x1594, o29x1966, o29x1987,
   o29x1607, o29x2044, o29x1478, o29x2243, o29x1534, o29x1830, o29x1567, o29x1595, o29x2063,
   o29x2435, o29x2056, o29x1880, o29x2064, o29x1535, o29x2075, o29x1491, o29x1492, o29x1497,
   o29x2436, o29x2437, o29x1542, o29x2270, o29x2068, o29x2069, o29x2214, o29x2438, o29x2439,
   o29x2231, o29x2282, o29x1494, o29x2066] q29x1f5_part_0082 q29x1f5_part_0103 q29x1f5_part_0108
    q29x1f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0115 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0116 : Tree := (.leaf [o29x1377])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0117 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0118 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0119 : Tree := (.split [o29x1579, o29x1487, o29x1484,
    o29x1860, o29x1572, o29x1966, o29x1351, o29x1987, o29x1824,
   o29x1782, o29x2243, o29x2094, o29x1535, o29x1949, o29x2442, o29x1524, o29x2452] q29x1f5_part_0115
    q29x1f5_part_0116 q29x1f5_part_0117 q29x1f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0120 : Tree := (.leaf
    [o29x1484,o29x1552,o29x1553,o29x1732,o29x2042])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0121 : Tree := (.leaf [o29x1579,o29x1487,o29x1732,o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0122 : Tree := (.leaf [o29x1579,o29x1486,o29x1820,o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0123 : Tree := (.split [o29x1994, o29x1819, o29x1894,
    o29x2043, o29x1867, o29x1580, o29x2444, o29x1554,
   o29x1555, o29x1607, o29x1873, o29x1611, o29x1990, o29x2045, o29x1609, o29x1875, o29x1582,
   o29x1583, o29x2143, o29x2445, o29x1701, o29x2075, o29x1600, o29x1882, o29x2446, o29x2324,
   o29x2047, o29x1998, o29x1891, o29x1618, o29x1577, o29x2447, o29x1944, o29x2071, o29x1467,
   o29x2241, o29x2132, o29x2448, o29x2449, o29x2450, o29x2451, o29x1588, o29x2330] q29x1f5_part_0119
    q29x1f5_part_0120 q29x1f5_part_0121 q29x1f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x1f5_part_0124 : Tree := (.split [] q29x1f5_part_0052 q29x1f5_part_0061
    q29x1f5_part_0114 q29x1f5_part_0123)

/-- Generated certificate tree. -/
noncomputable def q29x1f5 : Tree := q29x1f5_part_0124
theorem okq29x1f5 : (covered 29 dirs29 (0, 4, 4) (0, 0, -1) (1, 1, 0) q29x1f5 |||
  (sunMask% [
      "2z17/1z941/4z62/1z49/1z20/8z3343/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
