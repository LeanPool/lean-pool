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


/-- Subdivision tree `q29x1f3` for the tripleq29x1face3 case. -/
noncomputable def q29x1f3_part_0000 : Tree := (.leaf [o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0001 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0002 : Tree := (.leaf [o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0003 : Tree := (.leaf [o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0004 : Tree := (.split [o29x1485, o29x1302, o29x1376,
    o29x1659, o29x1688, o29x2144, o29x1354, o29x1677, o29x1625, o29x1728, o29x1716, o29x1627,
    o29x1413, o29x2197, o29x1398, o29x1399, o29x1264, o29x1679, o29x2303, o29x1432, o29x1437]
    q29x1f3_part_0000 q29x1f3_part_0001 q29x1f3_part_0002 q29x1f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0005 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0006 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0007 : Tree := (.leaf [o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0008 : Tree := (.leaf [o29x1993])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0009 : Tree := (.split [o29x1302, o29x1376, o29x1702,
    o29x1349, o29x1474, o29x2110, o29x1306, o29x2004,
   o29x1354, o29x1355, o29x1255, o29x1511, o29x1413, o29x1399, o29x1420, o29x2304, o29x1679,
   o29x2303, o29x1437] q29x1f3_part_0005 q29x1f3_part_0006 q29x1f3_part_0007 q29x1f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0010 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0011 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0012 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0013 : Tree := (.leaf [o29x2309])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0014 : Tree := (.split [o29x1302, o29x1354, o29x1355,
    o29x1398, o29x1679, o29x2308, o29x1437] q29x1f3_part_0010 q29x1f3_part_0011 q29x1f3_part_0012
    q29x1f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0015 : Tree := (.leaf [o29x1354,o29x1679])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0016 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0017 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0018 : Tree := (.leaf [o29x1509,o29x1679])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0019 : Tree := (.split [o29x1302,o29x1376,o29x1408,o29x2304]
    q29x1f3_part_0015 q29x1f3_part_0016 q29x1f3_part_0017 q29x1f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0020 : Tree := (.leaf [o29x1408,o29x1679,o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0021 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0022 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0023 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0024 : Tree := (.split [o29x1376,o29x1452,o29x1780]
    q29x1f3_part_0020 q29x1f3_part_0021 q29x1f3_part_0022 q29x1f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0025 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0026 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0027 : Tree := (.leaf [o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0028 : Tree := (.leaf [o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0029 : Tree := (.split [o29x1988, o29x1869, o29x1780,
    o29x2310, o29x1729, o29x2126, o29x1509, o29x1679,
   o29x2308, o29x2148, o29x2311, o29x1437, o29x2312] q29x1f3_part_0025 q29x1f3_part_0026
    q29x1f3_part_0027 q29x1f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0030 : Tree := (.split [o29x1993, o29x1485, o29x1474,
    o29x1859, o29x2110, o29x1688, o29x1967, o29x1352,
   o29x1254, o29x1308, o29x1413, o29x1399, o29x2303, o29x2305, o29x2306, o29x2307, o29x2105]
    q29x1f3_part_0014 q29x1f3_part_0019 q29x1f3_part_0024 q29x1f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0031 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0032 : Tree := (.leaf [o29x1302])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0033 : Tree := (.leaf [o29x1308])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0034 : Tree := (.leaf [o29x1308])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0035 : Tree := (.split [o29x1376,
   o29x1644, o29x2318, o29x2197] q29x1f3_part_0031 q29x1f3_part_0032 q29x1f3_part_0033
    q29x1f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0036 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0037 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0040 : Tree := (.split
    [o29x1302,o29x1354,o29x1308,o29x2197,o29x1399,o29x1264,o29x2306] q29x1f3_part_0036
    q29x1f3_part_0037 q29x1f3_part_0038 q29x1f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0041 : Tree := (.leaf [o29x1308])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0042 : Tree := (.leaf [o29x1308])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0043 : Tree := (.leaf [o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0044 : Tree := (.leaf [o29x2318,o29x1942,o29x2319])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0045 : Tree := (.split [o29x1780, o29x1354, o29x1254,
    o29x2126, o29x2309, o29x1264, o29x1323, o29x2307] q29x1f3_part_0041 q29x1f3_part_0042
    q29x1f3_part_0043 q29x1f3_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0046 : Tree := (.leaf [o29x1245,
   o29x1323, o29x1438])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0047 : Tree := (.leaf [o29x1254,o29x1308,o29x1879])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0048 : Tree := (.leaf [o29x2221,o29x1323,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0049 : Tree := (.leaf [o29x2221,o29x1942,o29x2319])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0050 : Tree := (.split [o29x2126, o29x1828, o29x2318,
    o29x1750, o29x2197, o29x1264, o29x2320] q29x1f3_part_0046 q29x1f3_part_0047 q29x1f3_part_0048
    q29x1f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0051 : Tree := (.split [o29x1993, o29x1485, o29x1474,
    o29x1659, o29x1688, o29x2310, o29x2144, o29x1729,
   o29x2156, o29x2313, o29x1914, o29x1398, o29x1509, o29x2314, o29x1679, o29x2315, o29x2308,
   o29x2305, o29x1431, o29x2311, o29x1437, o29x2316, o29x2317, o29x2312] q29x1f3_part_0035
    q29x1f3_part_0040 q29x1f3_part_0045 q29x1f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0052 : Tree := (.split [o29x1450, o29x1486, o29x1342,
    o29x1689, o29x1453, o29x1473, o29x1642,
    o29x1476, o29x1501, o29x1666, o29x1989, o29x2292, o29x1687, o29x1691, o29x1360, o29x1697,
    o29x2293, o29x2112, o29x1312, o29x2135, o29x1692, o29x1668, o29x2294, o29x1722, o29x1693,
    o29x1669, o29x2115, o29x2295, o29x2296, o29x1698, o29x1699, o29x2297, o29x2298, o29x2299,
    o29x2300, o29x2008, o29x1694, o29x2301, o29x2302] q29x1f3_part_0004 q29x1f3_part_0009
    q29x1f3_part_0030 q29x1f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0053 : Tree := (.leaf [o29x1450, o29x1486, o29x1196,
    o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0054 : Tree := (.leaf [o29x1450,o29x1486,o29x1301,o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0055 : Tree := (.leaf
    [o29x1993,o29x1662,o29x1196,o29x2124,o29x2125])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0056 : Tree := (.leaf [o29x1196])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0057 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0058 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0059 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0060 : Tree := (.split [o29x1450, o29x1486, o29x1993,
    o29x1342, o29x1453, o29x1473, o29x1476, o29x1869,
   o29x1306, o29x1254, o29x2292, o29x1512, o29x1697, o29x1428, o29x2303, o29x2332, o29x2105]
    q29x1f3_part_0056 q29x1f3_part_0057 q29x1f3_part_0058 q29x1f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0061 : Tree := (.split [o29x1485, o29x1302, o29x1663,
    o29x1376, o29x1349, o29x1474, o29x1665, o29x2171,
   o29x1501, o29x1355, o29x2156, o29x1479, o29x1457, o29x1721, o29x2127, o29x2145, o29x1571,
   o29x2321, o29x2293, o29x2072, o29x1361, o29x2146, o29x1505, o29x2322, o29x2323, o29x2324,
   o29x1424, o29x1703, o29x1986, o29x2325, o29x2306, o29x1562, o29x2326, o29x2327, o29x1674,
   o29x1507, o29x2328, o29x1371, o29x1372, o29x2329, o29x2330, o29x2140, o29x2331] q29x1f3_part_0053
    q29x1f3_part_0054 q29x1f3_part_0055 q29x1f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0062 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0063 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0064 : Tree := (.leaf [o29x1819])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0065 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0066 : Tree := (.split [o29x1450, o29x1486, o29x1485,
    o29x1859, o29x1688, o29x1967, o29x1352, o29x1988, o29x1780,
   o29x2310, o29x1827, o29x2010, o29x1647, o29x1635, o29x2343, o29x1958, o29x2344] q29x1f3_part_0062
    q29x1f3_part_0063 q29x1f3_part_0064 q29x1f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0067 : Tree := (.leaf
    [o29x1485,o29x1662,o29x1663,o29x1733,o29x2124])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0068 : Tree := (.leaf [o29x1450,o29x1486,o29x1819,o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0069 : Tree := (.leaf [o29x1450,o29x1486,o29x1732,o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0070 : Tree := (.split [o29x1993, o29x1820, o29x1895,
    o29x2125, o29x1868, o29x1689, o29x1972, o29x1664,
   o29x1665, o29x1871, o29x1707, o29x1989, o29x1729, o29x1731, o29x2127, o29x1691, o29x1876,
   o29x2056, o29x1593, o29x2309, o29x2333, o29x1692, o29x1722, o29x1884, o29x2334, o29x2335,
   o29x2007, o29x1888, o29x1718, o29x2129, o29x1684, o29x2336, o29x2296, o29x2049, o29x2337,
   o29x2338, o29x2339, o29x2153, o29x1953, o29x1472, o29x2340, o29x2341, o29x2342] q29x1f3_part_0066
    q29x1f3_part_0067 q29x1f3_part_0068 q29x1f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0071 : Tree := (.leaf [o29x2197, o29x1437, o29x2317])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0072 : Tree := (.leaf [o29x2197,o29x1849,o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0073 : Tree := (.leaf [o29x1823,o29x1780,o29x1359])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0074 : Tree := (.leaf [o29x1661,o29x1938,o29x1849])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0075 : Tree := (.split [o29x1666, o29x1307, o29x1211,
    o29x2354, o29x2221, o29x1790,
   o29x2296] q29x1f3_part_0071 q29x1f3_part_0072 q29x1f3_part_0073 q29x1f3_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0076 : Tree := (.leaf [o29x2354, o29x1437, o29x2317])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0077 : Tree := (.leaf [o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0078 : Tree := (.leaf [o29x1823])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0079 : Tree := (.leaf [o29x1823])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0080 : Tree := (.split [o29x1780, o29x1666, o29x1307,
    o29x1254, o29x2293, o29x1790, o29x2355, o29x1849] q29x1f3_part_0076 q29x1f3_part_0077
    q29x1f3_part_0078 q29x1f3_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0083 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0084 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0085 : Tree := (.split
    [o29x1820,o29x1823,o29x1874,o29x2221,o29x1915,o29x1790,o29x2296] q29x1f3_part_0081
    q29x1f3_part_0082 q29x1f3_part_0083 q29x1f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0086 : Tree := (.leaf [o29x1823])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0087 : Tree := (.leaf [o29x1823])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0088 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0089 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0090 : Tree := (.split [o29x1895,o29x1645,o29x2354,o29x2221]
    q29x1f3_part_0086 q29x1f3_part_0087 q29x1f3_part_0088 q29x1f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0091 : Tree := (.split [o29x1993, o29x1485, o29x2123,
    o29x1689,
   o29x1473, o29x1501, o29x1707, o29x1690, o29x2292, o29x2352, o29x1914, o29x1398, o29x1669,
   o29x2353, o29x1679, o29x2315, o29x1942, o29x2319, o29x2305, o29x2299, o29x1695, o29x2316,
   o29x2312, o29x1961] q29x1f3_part_0075 q29x1f3_part_0080 q29x1f3_part_0085 q29x1f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0092 : Tree := (.leaf [o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0093 : Tree := (.leaf [o29x1437])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0094 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0095 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0096 : Tree := (.split [o29x1352, o29x1476, o29x1501,
    o29x1666, o29x1254, o29x2292, o29x1669, o29x1679,
   o29x1942, o29x2305, o29x2299, o29x1694, o29x1695] q29x1f3_part_0092 q29x1f3_part_0093
    q29x1f3_part_0094 q29x1f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0097 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0098 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0099 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0100 : Tree := (.leaf [o29x1925,o29x1942,o29x1695])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0101 : Tree := (.split [o29x1964,o29x1895,o29x1254]
    q29x1f3_part_0097 q29x1f3_part_0098 q29x1f3_part_0099 q29x1f3_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0102 : Tree := (.leaf [o29x1669,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0103 : Tree := (.leaf [o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0104 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0105 : Tree := (.leaf [o29x1874,o29x1942])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0106 : Tree := (.split [o29x1820,o29x1895,o29x1925,o29x2356]
    q29x1f3_part_0102 q29x1f3_part_0103 q29x1f3_part_0104 q29x1f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0107 : Tree := (.leaf [o29x2293])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0108 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0109 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0110 : Tree := (.leaf [o29x1895])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0111 : Tree := (.split
    [o29x1820,o29x1871,o29x1874,o29x1914,o29x1679,o29x1942,o29x1695] q29x1f3_part_0107
    q29x1f3_part_0108 q29x1f3_part_0109 q29x1f3_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0112 : Tree := (.split [o29x1993, o29x1485, o29x1342,
    o29x1689, o29x1453, o29x1473, o29x1642, o29x1869,
   o29x1823, o29x1780, o29x1928, o29x1915, o29x2296, o29x2355, o29x1635, o29x2344, o29x2312]
    q29x1f3_part_0096 q29x1f3_part_0101 q29x1f3_part_0106 q29x1f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0113 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0114 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0115 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0116 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0117 : Tree := (.split [o29x1820, o29x2152, o29x1895,
    o29x1868, o29x1689, o29x1642, o29x1871, o29x1923,
   o29x1781, o29x1502, o29x1874, o29x1928, o29x2012, o29x1915, o29x1942, o29x1945, o29x2356,
   o29x1695, o29x2344] q29x1f3_part_0113 q29x1f3_part_0114 q29x1f3_part_0115 q29x1f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0118 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0119 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0120 : Tree := (.leaf [o29x1732])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0121 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0122 : Tree := (.split [o29x1993, o29x1820, o29x1895,
    o29x2123, o29x1473, o29x1874, o29x1690, o29x2093,
   o29x1928, o29x2094, o29x2135, o29x2163, o29x1481, o29x1914, o29x2221, o29x1915, o29x1790,
   o29x1942, o29x1943, o29x1695, o29x2344] q29x1f3_part_0118 q29x1f3_part_0119 q29x1f3_part_0120
    q29x1f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0123 : Tree := (.split [o29x1450, o29x1486, o29x1474,
    o29x1859, o29x2110, o29x1688, o29x1967, o29x1988,
   o29x2310, o29x1989, o29x1729, o29x2126, o29x1677, o29x1704, o29x2145, o29x2345, o29x1646,
   o29x1832, o29x1878, o29x2146, o29x1647, o29x2309, o29x2143, o29x1504, o29x1505, o29x1509,
   o29x2346, o29x2347, o29x2320, o29x2148, o29x1634, o29x2348, o29x1506, o29x2349, o29x2119,
   o29x2150, o29x1654, o29x2350, o29x2351] q29x1f3_part_0091 q29x1f3_part_0112 q29x1f3_part_0117
    q29x1f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x1f3_part_0124 : Tree := (.split [] q29x1f3_part_0052 q29x1f3_part_0061
    q29x1f3_part_0070 q29x1f3_part_0123)

/-- Generated certificate tree. -/
noncomputable def q29x1f3 : Tree := q29x1f3_part_0124
theorem okq29x1f3 : (covered 29 dirs29 (0, 4, 4) (0, -1, 0) (1, 0, 1) q29x1f3 |||
  (sunMask% [
      "8z39/4z278/4z41/4z397/20000004z3350/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
