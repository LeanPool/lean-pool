/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x7f5` for the tripleq29x7face5 case. -/
noncomputable def q29x7f5Part0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0001 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0002 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0004 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0005 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0006 : Tree := (.leaf [o29x7644,o29x1881])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0007 : Tree := (.leaf [o29x7928,o29x8056,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0008 : Tree := (.split [o29x1966, o29x1198, o29x2044,
    o29x1825, o29x7759, o29x1751, o29x7569, o29x1265,
   o29x2249, o29x1948, o29x7583] q29x7f5Part0004 q29x7f5Part0005 q29x7f5Part0006
    q29x7f5Part0007)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0009 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0010 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0011 : Tree := (.leaf [o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0012 : Tree := (.leaf [o29x1351,o29x1263,o29x1327])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0013 : Tree := (.split [o29x1966, o29x1198, o29x8125,
    o29x2044, o29x1825, o29x7928, o29x7759, o29x1356,
   o29x1265, o29x1948, o29x1441] q29x7f5Part0009 q29x7f5Part0010 q29x7f5Part0011
    q29x7f5Part0012)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0014 : Tree := (.split [o29x1994, o29x1475, o29x1549,
    o29x7632, o29x7560, o29x1607, o29x7992, o29x7562,
   o29x7938, o29x7888, o29x7939, o29x1911, o29x1258, o29x7564, o29x7911, o29x1880, o29x1387,
   o29x8043, o29x7924, o29x1388, o29x1536, o29x2248, o29x2214, o29x8039, o29x2232, o29x7920,
   o29x2262, o29x8050, o29x1962, o29x1676, o29x1238, o29x8110, o29x8051, o29x1910] q29x7f5Part0002
    q29x7f5Part0003 q29x7f5Part0008 q29x7f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0015 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0016 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0017 : Tree := (.leaf [o29x1301, o29x7562])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0018 : Tree := (.leaf [o29x1301,o29x7562,o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0019 : Tree := (.leaf
    [o29x7562,o29x7759,o29x7890,o29x7815,o29x1751])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0020 : Tree := (.leaf [o29x7759,o29x7890,o29x1374,o29x8188])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0021 : Tree := (.split [o29x1607, o29x2044, o29x7938,
    o29x7928, o29x7811, o29x1258, o29x7911, o29x1880,
   o29x1948, o29x2214, o29x2438, o29x1226, o29x8039, o29x2232, o29x1971, o29x8058, o29x1238,
   o29x1910] q29x7f5Part0017 q29x7f5Part0018 q29x7f5Part0019 q29x7f5Part0020)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0022 : Tree := (.leaf [o29x1258, o29x1880, o29x7568])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0023 : Tree := (.leaf [o29x7635])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0024 : Tree := (.leaf [o29x1258,o29x1880,o29x8039,o29x1910])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0026 : Tree := (.split [o29x1451, o29x1350, o29x7889,
    o29x7811, o29x7890, o29x1971, o29x1443, o29x2450,
   o29x1374, o29x8024, o29x8188] q29x7f5Part0022 q29x7f5Part0023 q29x7f5Part0024
    q29x7f5Part0025)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0027 : Tree := (.split [o29x1994, o29x1475, o29x1966,
    o29x1351, o29x1305, o29x8125, o29x7888, o29x7939,
   o29x1911, o29x1207, o29x1263, o29x8043, o29x2176, o29x1712, o29x7703, o29x2270, o29x1671,
   o29x1327, o29x7941, o29x2020, o29x2260, o29x8186, o29x7920, o29x1638, o29x8050, o29x1962,
   o29x8110, o29x8051, o29x2060, o29x8187] q29x7f5Part0015 q29x7f5Part0016 q29x7f5Part0021
    q29x7f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0028 : Tree := (.split [o29x1579, o29x7558, o29x7618,
    o29x1341, o29x1529, o29x1470, o29x1477,
    o29x1990, o29x7721, o29x2074, o29x7636, o29x1415, o29x1314, o29x8176, o29x7885, o29x8029,
    o29x1491, o29x1559, o29x8055, o29x8177, o29x8178, o29x2017, o29x8179, o29x2000, o29x1543,
    o29x8180, o29x8181, o29x8182, o29x8183, o29x8184, o29x8185] q29x7f5Part0000 q29x7f5Part0001
    q29x7f5Part0014 q29x7f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0029 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0030 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0031 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0032 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0033 : Tree := (.leaf [o29x7635,o29x1543])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0034 : Tree := (.leaf [o29x1482])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0035 : Tree := (.split [o29x7644, o29x7558, o29x7618,
   o29x1314, o29x7568, o29x1559] q29x7f5Part0031 q29x7f5Part0032 q29x7f5Part0033
    q29x7f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0036 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0037 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0038 : Tree := (.leaf [o29x7618,o29x1314])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0039 : Tree := (.leaf [o29x1869,o29x8204])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0040 : Tree := (.split [o29x7644, o29x1409, o29x7721,
    o29x7564, o29x1209, o29x8203, o29x8163, o29x7568,
   o29x1559, o29x1601, o29x7905, o29x1482, o29x2164, o29x1381] q29x7f5Part0036 q29x7f5Part0037
    q29x7f5Part0038 q29x7f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0041 : Tree := (.leaf [o29x1559, o29x2260])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0042 : Tree := (.leaf [o29x7644])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0043 : Tree := (.leaf [o29x1559,o29x2260])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0045 : Tree := (.split [o29x7558, o29x7618, o29x1782,
    o29x7889, o29x1415, o29x1314, o29x1543, o29x8180,
   o29x8050, o29x8024] q29x7f5Part0041 q29x7f5Part0042 q29x7f5Part0043 q29x7f5Part0044)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0046 : Tree := (.leaf [o29x7644, o29x7618, o29x1314,
   o29x1559])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0047 : Tree := (.leaf
    [o29x7644,o29x7872,o29x8204,o29x1696,o29x8207])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0048 : Tree := (.leaf [o29x7644,o29x7618,o29x1314,o29x8024])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0049 : Tree := (.leaf
    [o29x1197,o29x7806,o29x1689,o29x1782,o29x7811,o29x1361,o29x1314,o29x7926,o29x8024])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0050 : Tree := (.split [o29x1894, o29x1479, o29x8163,
    o29x1415, o29x8205, o29x8055, o29x1482, o29x1544,
   o29x8206, o29x7867, o29x2450, o29x2164, o29x2330] q29x7f5Part0046 q29x7f5Part0047
    q29x7f5Part0048 q29x7f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0051 : Tree := (.split [o29x1579, o29x1994, o29x1341,
    o29x1529, o29x1966, o29x1470, o29x1351, o29x1477,
   o29x8125, o29x7888, o29x7890, o29x7939, o29x1207, o29x7931, o29x2074, o29x1875, o29x2057,
   o29x1412, o29x7831, o29x8079, o29x8100, o29x2333, o29x1975, o29x8127, o29x1944, o29x1327,
   o29x1713, o29x8201, o29x2020, o29x7966, o29x1971, o29x2317, o29x1443, o29x2078, o29x8182,
   o29x8202, o29x2340, o29x1604, o29x8114, o29x8187] q29x7f5Part0035 q29x7f5Part0040
    q29x7f5Part0045 q29x7f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0052 : Tree := (.leaf [o29x7564, o29x7568])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0053 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0054 : Tree := (.leaf [o29x1894,o29x2074])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0055 : Tree := (.leaf [o29x1894,o29x1376])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0056 : Tree := (.split [o29x1579, o29x7644, o29x1409,
   o29x1209, o29x8203, o29x7637, o29x1601, o29x7905] q29x7f5Part0052 q29x7f5Part0053
    q29x7f5Part0054 q29x7f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0057 : Tree := (.leaf [o29x7720,o29x1485,o29x8182])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0058 : Tree := (.leaf [o29x7644, o29x7806, o29x1409,
    o29x2074,
   o29x7637])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0059 : Tree := (.leaf
    [o29x1376,o29x1470,o29x1207,o29x7902,o29x7905,o29x8209,o29x8182])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0060 : Tree := (.leaf [o29x7805,o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0061 : Tree := (.leaf [o29x7805,o29x1733,o29x1731])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0062 : Tree := (.split [o29x1894, o29x1341, o29x1689,
    o29x1209] q29x7f5Part0058 q29x7f5Part0059 q29x7f5Part0060 q29x7f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0063 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0064 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0065 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0066 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0067 : Tree := (.split [o29x1894, o29x1376, o29x7710,
    o29x1689, o29x1453, o29x1731, o29x2127, o29x7902] q29x7f5Part0063 q29x7f5Part0064
    q29x7f5Part0065 q29x7f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0068 : Tree := (.split [o29x1994, o29x1552, o29x1197,
    o29x7886, o29x1966, o29x1351, o29x8099, o29x1408,
   o29x1923, o29x7746, o29x1581, o29x7888, o29x7890, o29x1356, o29x1479, o29x7936, o29x7722,
   o29x1875, o29x2145, o29x7831, o29x8079, o29x7872, o29x8163, o29x8100, o29x2333, o29x2324,
   o29x8103, o29x8127, o29x1944, o29x1482, o29x7655, o29x7687, o29x2020, o29x8204, o29x8206,
   o29x7867, o29x7868, o29x2317, o29x1443, o29x2449, o29x2450, o29x2164, o29x2330, o29x8208,
   o29x1604, o29x1696, o29x8207, o29x8114, o29x8187] q29x7f5Part0056 q29x7f5Part0057
    q29x7f5Part0062 q29x7f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0069 : Tree := (.split [o29x1301, o29x7646, o29x1553,
    o29x1350, o29x1475, o29x8189, o29x2080, o29x1555,
   o29x7671, o29x7830, o29x1510, o29x8190, o29x1687, o29x1599, o29x2151, o29x2426, o29x8191,
   o29x7937, o29x7669, o29x1480, o29x1593, o29x1348, o29x7878, o29x1492, o29x8101, o29x8112,
   o29x8192, o29x8193, o29x7899, o29x8130, o29x7647, o29x8118, o29x8194, o29x1999, o29x8195,
   o29x2270, o29x1671, o29x1334, o29x8186, o29x8196, o29x1984, o29x8197, o29x1495, o29x1369,
   o29x8198, o29x1374, o29x8188, o29x7642, o29x2060, o29x8199, o29x8200] q29x7f5Part0029
    q29x7f5Part0030 q29x7f5Part0051 q29x7f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0070 : Tree := (.leaf [o29x7644, o29x1198, o29x7721,
    o29x1258])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0071 : Tree := (.leaf [o29x1198,o29x7721,o29x1258])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0072 : Tree := (.leaf [o29x1551,o29x1198,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0073 : Tree := (.leaf [o29x7721,o29x1752,o29x1772])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0074 : Tree := (.split [o29x7558, o29x7618, o29x1477,
    o29x7560,
   o29x1203, o29x1533, o29x1314, o29x1387, o29x1536, o29x2249, o29x2257, o29x2232, o29x2189]
    q29x7f5Part0070 q29x7f5Part0071 q29x7f5Part0072 q29x7f5Part0073)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0075 : Tree := (.leaf [o29x1198, o29x7560, o29x7562,
    o29x1258, o29x1387, o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0076 : Tree := (.leaf
    [o29x7560,o29x7562,o29x1258,o29x1510,o29x1387])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0077 : Tree := (.leaf [o29x1533,o29x1510,o29x1752,o29x2193])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0078 : Tree := (.leaf [o29x1533,o29x1510,o29x2193,o29x7895])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0079 : Tree := (.split [o29x7558, o29x7618, o29x1477,
    o29x7721, o29x1314, o29x1536, o29x2249, o29x2257,
   o29x2232, o29x2189] q29x7f5Part0075 q29x7f5Part0076 q29x7f5Part0077 q29x7f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0080 : Tree := (.leaf [o29x1203, o29x1587])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0081 : Tree := (.leaf [o29x8214])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0082 : Tree := (.leaf [o29x1587])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0083 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0084 : Tree := (.split [o29x7558, o29x7618, o29x1477,
    o29x7809, o29x1314, o29x1752, o29x1753, o29x2193,
   o29x2249, o29x2257, o29x2232, o29x1772, o29x1815] q29x7f5Part0080 q29x7f5Part0081
    q29x7f5Part0082 q29x7f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0085 : Tree := (.leaf [o29x7558, o29x7618, o29x1753,
    o29x2249, o29x2232, o29x1815])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0086 : Tree := (.leaf
    [o29x7558,o29x7618,o29x8125,o29x7889,o29x7878,o29x1536])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0087 : Tree := (.leaf [o29x7805,o29x1868,o29x7801,o29x1772])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0088 : Tree := (.leaf
    [o29x7805,o29x1868,o29x7889,o29x1928,o29x7801])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0089 : Tree := (.split [o29x7809, o29x1510, o29x1314,
    o29x1363, o29x1752, o29x2193, o29x1907, o29x2257,
   o29x2189] q29x7f5Part0085 q29x7f5Part0086 q29x7f5Part0087 q29x7f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0090 : Tree := (.split [o29x1994, o29x1470, o29x1581,
   o29x7938, o29x7759, o29x1611, o29x1911, o29x1548, o29x2074, o29x7827, o29x2416, o29x1612,
   o29x1415, o29x7815, o29x1751, o29x2176, o29x7923, o29x1388, o29x2177, o29x1559, o29x8055,
   o29x1948, o29x2440, o29x1569, o29x2423, o29x1292, o29x8058, o29x2262, o29x8182, o29x1495,
   o29x8212, o29x8213, o29x8051, o29x1910] q29x7f5Part0074 q29x7f5Part0079 q29x7f5Part0084
    q29x7f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0091 : Tree := (.leaf [o29x1226, o29x1441, o29x1238,
    o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0092 : Tree := (.leaf
    [o29x1207,o29x1226,o29x8188,o29x1238,o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0093 : Tree := (.leaf
    [o29x7809,o29x7895,o29x1226,o29x8188,o29x1238])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0094 : Tree := (.leaf [o29x7809,o29x7895,o29x8188])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0095 : Tree := (.split [o29x7558, o29x7618, o29x1351,
   o29x1477, o29x7789, o29x7938, o29x7759, o29x7890, o29x1911, o29x7721, o29x1612, o29x1314,
   o29x7815, o29x1751, o29x8055, o29x1910] q29x7f5Part0091 q29x7f5Part0092 q29x7f5Part0093
    q29x7f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0096 : Tree := (.leaf [o29x7558, o29x7618, o29x1305,
    o29x7789, o29x7938,
   o29x1612, o29x1238, o29x8110, o29x1910])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0097 : Tree := (.leaf
    [o29x7558,o29x7618,o29x1451,o29x7806,o29x1350])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0098 : Tree := (.leaf
    [o29x7806,o29x7809,o29x7789,o29x7938,o29x1612,o29x1910])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0099 : Tree := (.leaf
    [o29x7805,o29x1451,o29x7806,o29x7789,o29x8217])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0100 : Tree := (.split [o29x1351, o29x1477, o29x7890,
    o29x1911, o29x7721, o29x1875, o29x7814, o29x1314,
   o29x8055, o29x8127, o29x7895, o29x8180, o29x8216, o29x8058, o29x1638, o29x1443, o29x1495,
   o29x1369, o29x1374, o29x8188] q29x7f5Part0096 q29x7f5Part0097 q29x7f5Part0098
    q29x7f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0101 : Tree := (.leaf [o29x7558, o29x7618, o29x1314,
    o29x2257])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0102 : Tree := (.leaf [o29x7806,o29x7890,o29x1314])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0103 : Tree := (.leaf [o29x7897,o29x7801,o29x2257])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0104 : Tree := (.leaf [o29x7806,o29x7890,o29x7897])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0105 : Tree := (.split [o29x7805, o29x7809, o29x7789,
    o29x7938, o29x7759, o29x2093, o29x7855, o29x1928,
   o29x7856, o29x1612, o29x7815, o29x1569, o29x8180, o29x8058, o29x1495, o29x8188] q29x7f5Part0101
    q29x7f5Part0102 q29x7f5Part0103 q29x7f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0106 : Tree := (.leaf [o29x1314,
   o29x7815, o29x8180])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0107 : Tree := (.leaf [o29x1314])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0108 : Tree := (.leaf [o29x7815,o29x1495])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0109 : Tree := (.leaf [o29x7815])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0110 : Tree := (.split [o29x7805, o29x7806, o29x1351,
    o29x7789, o29x7938, o29x7890, o29x1928, o29x1612,
   o29x7814, o29x1752, o29x1569, o29x8058, o29x1369, o29x8217, o29x8188] q29x7f5Part0106
    q29x7f5Part0107 q29x7f5Part0108 q29x7f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0111 : Tree := (.split [o29x1994, o29x1529, o29x1470,
    o29x8125, o29x1782, o29x7889, o29x7936, o29x1510,
   o29x8190, o29x2074, o29x1348, o29x1415, o29x1363, o29x7878, o29x2176, o29x1907, o29x8019,
   o29x8201, o29x8186, o29x8182, o29x8051, o29x8215] q29x7f5Part0095 q29x7f5Part0100
    q29x7f5Part0105 q29x7f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0112 : Tree := (.leaf [o29x1346, o29x2258,
   o29x2232, o29x7921, o29x8213])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0113 : Tree := (.leaf [o29x1868,o29x1510,o29x8213])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0114 : Tree := (.leaf
    [o29x1868,o29x7852,o29x1846,o29x2258,o29x2051])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0115 : Tree := (.leaf [o29x1868,o29x7852,o29x1928,o29x1846])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0116 : Tree := (.split [o29x1753, o29x1292, o29x1772,
    o29x8051] q29x7f5Part0112 q29x7f5Part0113 q29x7f5Part0114 q29x7f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0117 : Tree := (.leaf [o29x1753,o29x1772])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0118 : Tree := (.leaf [o29x7852,o29x7936,o29x7897])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0119 : Tree := (.leaf [o29x7852,o29x1753])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0120 : Tree := (.leaf [o29x7852,o29x7936,o29x7897])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0121 : Tree := (.split
    [o29x1868,o29x7889,o29x1510,o29x1928,o29x7878,o29x8180] q29x7f5Part0117 q29x7f5Part0118
    q29x7f5Part0119 q29x7f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0123 : Tree := (.leaf [o29x7889])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0125 : Tree := (.leaf [o29x1733])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0126 : Tree := (.split
    [o29x1868,o29x1549,o29x7852,o29x1928,o29x1881,o29x1753,o29x2170,o29x1846] q29x7f5Part0122
    q29x7f5Part0123 q29x7f5Part0124 q29x7f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0128 : Tree := (.leaf [o29x7936])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0130 : Tree := (.leaf [o29x7936])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0131 : Tree := (.split
    [o29x1733,o29x1868,o29x7889,o29x7852,o29x7878,o29x7897] q29x7f5Part0127 q29x7f5Part0128
    q29x7f5Part0129 q29x7f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0132 : Tree := (.split [o29x1994, o29x7805, o29x1470,
    o29x7809, o29x7789, o29x1581, o29x7938, o29x1782,
   o29x7759, o29x1548, o29x2074, o29x7827, o29x1480, o29x7855, o29x1612, o29x7815, o29x2176,
   o29x7923, o29x7801, o29x1948, o29x2257, o29x1569, o29x7942, o29x2001, o29x2262, o29x1495,
   o29x2189] q29x7f5Part0116 q29x7f5Part0121 q29x7f5Part0126 q29x7f5Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0133 : Tree := (.leaf [o29x2257, o29x8180])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0134 : Tree := (.leaf [o29x1733,o29x2257,o29x8188])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0135 : Tree := (.leaf [o29x1733,o29x2257,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0136 : Tree := (.leaf [o29x1733,o29x2257,o29x8188])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0137 : Tree := (.split [o29x1994, o29x1868, o29x1510,
    o29x2074, o29x7897,
   o29x7801, o29x1495] q29x7f5Part0133 q29x7f5Part0134 q29x7f5Part0135 q29x7f5Part0136)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0138 : Tree := (.leaf [o29x1495])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0142 : Tree := (.split [o29x1994, o29x1733, o29x7806,
    o29x7850, o29x1874, o29x7890, o29x7897, o29x8188] q29x7f5Part0138 q29x7f5Part0139
    q29x7f5Part0140 q29x7f5Part0141)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0143 : Tree := (.leaf [o29x1548, o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0144 : Tree := (.leaf [o29x1994,o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0145 : Tree := (.leaf [o29x1799,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0146 : Tree := (.leaf [o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0147 : Tree := (.split [o29x1733, o29x1868, o29x7850,
    o29x7810, o29x1881, o29x7897, o29x8219, o29x7801,
   o29x2257, o29x1495, o29x1901] q29x7f5Part0143 q29x7f5Part0144 q29x7f5Part0145
    q29x7f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0150 : Tree := (.leaf [o29x1869])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0151 : Tree := (.leaf [o29x1869,o29x7825])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0152 : Tree := (.split [o29x1994, o29x1733, o29x7806,
    o29x7850, o29x1874, o29x1881, o29x7897, o29x7801,
   o29x8188] q29x7f5Part0148 q29x7f5Part0149 q29x7f5Part0150 q29x7f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0153 : Tree := (.split [o29x7805, o29x2070, o29x1529,
    o29x7809, o29x8125, o29x7789, o29x7938, o29x1782,
   o29x7889, o29x7759, o29x7936, o29x8190, o29x2093, o29x7855, o29x1928, o29x7856, o29x1612,
   o29x1415, o29x7815, o29x7878, o29x2176, o29x1752, o29x1979, o29x1569, o29x1954, o29x8058,
   o29x1808, o29x7933, o29x8218] q29x7f5Part0137 q29x7f5Part0142 q29x7f5Part0147
    q29x7f5Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0154 : Tree := (.split [o29x1579, o29x7807, o29x7849,
    o29x1475, o29x7843, o29x7886, o29x1966, o29x1607,
   o29x2044, o29x7888, o29x7928, o29x7811, o29x1981, o29x7939, o29x1990, o29x7911, o29x1534,
   o29x1567, o29x1595, o29x7929, o29x2056, o29x1880, o29x1535, o29x8043, o29x7924, o29x1975,
   o29x1492, o29x2436, o29x8194, o29x2437, o29x8195, o29x2270, o29x8056, o29x7941, o29x8075,
   o29x2214, o29x2438, o29x8076, o29x7839, o29x2439, o29x8210, o29x2282, o29x8039, o29x8181,
   o29x1955, o29x7920, o29x8050, o29x1962, o29x8211] q29x7f5Part0090 q29x7f5Part0111
    q29x7f5Part0132 q29x7f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0155 : Tree := (.leaf [o29x7558, o29x7618, o29x1350,
    o29x8110,
   o29x8114])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0156 : Tree := (.leaf [o29x1350,o29x1263,o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0157 : Tree := (.leaf [o29x7805,o29x8058,o29x8217,o29x8121])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0158 : Tree := (.leaf [o29x7805,o29x8217,o29x8121])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0159 : Tree := (.split [o29x1451, o29x1475, o29x1470,
    o29x2074, o29x1314, o29x1543, o29x1334,
   o29x8216, o29x8050, o29x1495, o29x8200] q29x7f5Part0155 q29x7f5Part0156 q29x7f5Part0157
    q29x7f5Part0158)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0160 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0161 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0163 : Tree := (.leaf [o29x2125])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0164 : Tree := (.split [o29x7805, o29x1451, o29x1689,
    o29x2074, o29x1499, o29x8090, o29x1334, o29x8216,
   o29x8121] q29x7f5Part0160 q29x7f5Part0161 q29x7f5Part0162 q29x7f5Part0163)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0165 : Tree := (.leaf [o29x1451, o29x8216, o29x8058])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0166 : Tree := (.leaf [o29x1451,o29x8216,o29x1495])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0167 : Tree := (.leaf [o29x1486,o29x7850])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0168 : Tree := (.leaf [o29x1486,o29x7850])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0169 : Tree := (.split [o29x7805, o29x1733, o29x1475,
    o29x2074, o29x1752, o29x8075, o29x2214, o29x1569,
   o29x8217, o29x8121, o29x1962] q29x7f5Part0165 q29x7f5Part0166 q29x7f5Part0167
    q29x7f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0170 : Tree := (.leaf [o29x1451, o29x1689, o29x1569,
    o29x8216])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0171 : Tree := (.leaf [o29x1486,o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0172 : Tree := (.leaf [o29x1486,o29x1475,o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0173 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0174 : Tree := (.split [o29x7805, o29x1733, o29x7977,
    o29x1731, o29x7763, o29x1499, o29x8075, o29x8121] q29x7f5Part0170 q29x7f5Part0171
    q29x7f5Part0172 q29x7f5Part0173)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0175 : Tree := (.split [o29x1579, o29x7849, o29x7806,
   o29x7843, o29x1529, o29x1966, o29x1351, o29x7888, o29x1782, o29x7889, o29x7811, o29x1981,
   o29x7939, o29x1464, o29x1534, o29x2151, o29x7724, o29x1348, o29x2333, o29x1535, o29x1415,
   o29x1363, o29x7878, o29x1975, o29x2437, o29x8127, o29x2270, o29x1671, o29x2438, o29x8201,
   o29x8225, o29x1955, o29x1443, o29x8182, o29x1369, o29x8024, o29x8051, o29x2060, o29x8226,
   o29x8211] q29x7f5Part0159 q29x7f5Part0164 q29x7f5Part0169 q29x7f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0176 : Tree := (.leaf [o29x1544])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0177 : Tree := (.leaf [o29x1453])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0178 : Tree := (.leaf [o29x7811])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0179 : Tree := (.leaf [o29x8122])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0180 : Tree := (.split [o29x1579, o29x1451, o29x1350,
    o29x1824, o29x1479, o29x7671,
   o29x1482, o29x1971] q29x7f5Part0176 q29x7f5Part0177 q29x7f5Part0178 q29x7f5Part0179)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0181 : Tree := (.leaf [o29x1301, o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0182 : Tree := (.leaf [o29x1485,o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0183 : Tree := (.leaf [o29x1301,o29x7975])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0184 : Tree := (.leaf
    [o29x1485,o29x7893,o29x1529,o29x1824,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0185 : Tree := (.split [o29x1350, o29x1475, o29x1453,
    o29x1869, o29x8099, o29x1408, o29x2144, o29x1479,
   o29x7671, o29x2019, o29x1482, o29x1971, o29x2332] q29x7f5Part0181 q29x7f5Part0182
    q29x7f5Part0183 q29x7f5Part0184)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0186 : Tree := (.leaf [o29x1475,o29x1334])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0187 : Tree := (.leaf [o29x1475,o29x1334])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0188 : Tree := (.leaf [o29x1955])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0190 : Tree := (.split [o29x1579,o29x1486,o29x7841,o29x2104]
    q29x7f5Part0186 q29x7f5Part0187 q29x7f5Part0188 q29x7f5Part0189)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0191 : Tree := (.leaf [o29x1579, o29x1475, o29x1869,
    o29x7781])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0192 : Tree := (.leaf [o29x1485,o29x1350,o29x1453,o29x1737])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0193 : Tree := (.leaf [o29x1579,o29x2104,o29x1955])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0194 : Tree := (.leaf
    [o29x1453,o29x1869,o29x1737,o29x1664,o29x2320,o29x1635,o29x2104,o29x1955])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0195 : Tree := (.split [o29x1486, o29x7893, o29x1529,
    o29x1988, o29x1824, o29x7925, o29x7988, o29x7975,
   o29x2332] q29x7f5Part0191 q29x7f5Part0192 q29x7f5Part0193 q29x7f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0196 : Tree := (.split [o29x7805, o29x1552, o29x1733,
    o29x2125, o29x7806, o29x1689, o29x1966, o29x1351,
   o29x2080, o29x2044, o29x7888, o29x7939, o29x7722, o29x7830, o29x1731, o29x1687, o29x8098,
   o29x7724, o29x2345, o29x7831, o29x8079, o29x1361, o29x2309, o29x1348, o29x7902, o29x1363,
   o29x1622, o29x8112, o29x8103, o29x8130, o29x8104, o29x7879, o29x8113, o29x8127, o29x1499,
   o29x2164, o29x8121] q29x7f5Part0180 q29x7f5Part0185 q29x7f5Part0190 q29x7f5Part0195)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0197 : Tree := (.leaf [o29x1486, o29x1475,
   o29x7789])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0198 : Tree := (.leaf [o29x1475,o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0200 : Tree := (.leaf [o29x1475,o29x7789])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0201 : Tree := (.leaf [o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0202 : Tree := (.split [o29x1486] q29x7f5Part0198
    q29x7f5Part0199 q29x7f5Part0200 q29x7f5Part0201)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0203 : Tree := (.leaf [o29x1486,o29x1475,o29x7789])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0204 : Tree := (.leaf [o29x1486,o29x2214,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0205 : Tree := (.split [o29x1579, o29x7805, o29x1733,
    o29x7849, o29x7806, o29x7843, o29x1529, o29x7757,
   o29x7850, o29x1782, o29x7889, o29x7811, o29x1981, o29x1995, o29x1874, o29x7939, o29x1464,
   o29x1534, o29x7827, o29x7724, o29x7763, o29x2255, o29x1535, o29x1415, o29x7765, o29x7878,
   o29x1752, o29x8075, o29x1569, o29x1955, o29x8121, o29x8024] q29x7f5Part0197 q29x7f5Part0202
    q29x7f5Part0203 q29x7f5Part0204)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0208 : Tree := (.leaf [o29x1415,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0209 : Tree := (.leaf [o29x1693])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0210 : Tree := (.split [] q29x7f5Part0206 q29x7f5Part0207
    q29x7f5Part0208 q29x7f5Part0209)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0212 : Tree := (.leaf [o29x1869,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0213 : Tree := (.leaf [o29x1693])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0214 : Tree := (.leaf [o29x1693])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0215 : Tree := (.split [] q29x7f5Part0211 q29x7f5Part0212
    q29x7f5Part0213 q29x7f5Part0214)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0220 : Tree := (.split [o29x1693,o29x7954] q29x7f5Part0216
    q29x7f5Part0217 q29x7f5Part0218 q29x7f5Part0219)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0225 : Tree := (.split [o29x7815,o29x1693] q29x7f5Part0221
    q29x7f5Part0222 q29x7f5Part0223 q29x7f5Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0226 : Tree := (.split [o29x1579, o29x1486, o29x7805,
    o29x1733, o29x7806, o29x1988, o29x7757, o29x7850,
   o29x1824, o29x7888, o29x1782, o29x2104, o29x1955] q29x7f5Part0210 q29x7f5Part0215
    q29x7f5Part0220 q29x7f5Part0225)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0227 : Tree := (.split [o29x1994, o29x1894, o29x7886,
    o29x7887, o29x1555, o29x8125, o29x1607, o29x1873,
   o29x1611, o29x7890, o29x1990, o29x7936, o29x8190, o29x1875, o29x1582, o29x1583, o29x8100,
   o29x7814, o29x8043, o29x2246, o29x8205, o29x8102, o29x7903, o29x2324, o29x2047, o29x8220,
   o29x1618, o29x2447, o29x1944, o29x8132, o29x7941, o29x7895, o29x8206, o29x7867, o29x8186,
   o29x2326, o29x7821, o29x8196, o29x2449, o29x2450, o29x8221, o29x8202, o29x7926, o29x8222,
   o29x2330, o29x8188, o29x8223, o29x8224, o29x8214] q29x7f5Part0175 q29x7f5Part0196
    q29x7f5Part0205 q29x7f5Part0226)
/-- Generated certificate helper. -/
noncomputable def q29x7f5Part0228 : Tree := (.split [] q29x7f5Part0028 q29x7f5Part0069
    q29x7f5Part0154 q29x7f5Part0227)

/-- Generated certificate tree. -/
noncomputable def q29x7f5 : Tree := q29x7f5Part0228
theorem okq29x7f5 : (covered 29 dirs29 (3, 3, 5) (0, 0, -1) (1, 1, 0) q29x7f5 |||
  (sunMask% [
      "4z841/4z3891/201z23/8z14/1z247/2z44/b2z50/32000902z20/8z16/102z64/800004z567/1",
      "04z83/4z165/19z42/2404z226/41004z29/401z30/2z148/100021000002101z72/101z12/4z1",
      "4/80200c0000000001016z50/2z22/100000000084004914000998z11/c0100104000262z19/49",
      "z37/62000111800000000020800b00000000040058z32/2z40/c002z257/10008z11/701002000",
      "0002z12/208z38/800008z24/2z19/2z10/4z36/4z57/4z587/4z204/4z77/40000800a00028z6",
      "6/1z35/9z33/2z18/420001z51/2z43/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
