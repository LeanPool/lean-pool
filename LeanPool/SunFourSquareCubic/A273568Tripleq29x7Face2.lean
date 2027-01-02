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


/-- Subdivision tree `q29x7f2` for the tripleq29x7face2 case. -/
noncomputable def q29x7f2Part0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0001 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0002 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0004 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0005 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0007 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0008 : Tree := (.leaf
    [o29x1294,o29x7593,o29x1748,o29x2255,o29x2223,o29x7611])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0009 : Tree := (.split [o29x1242, o29x1821, o29x1245,
    o29x1248, o29x7633, o29x2273, o29x7956, o29x2212,
   o29x7967, o29x7984, o29x2237, o29x8015, o29x7797, o29x7674, o29x2362] q29x7f2Part0005
    q29x7f2Part0006 q29x7f2Part0007 q29x7f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0010 : Tree := (.split [o29x1530, o29x7804, o29x1861,
    o29x7634, o29x1251, o29x7625, o29x7789, o29x7938,
   o29x1533, o29x2234, o29x7989, o29x8006, o29x2086, o29x1311, o29x1881, o29x7766, o29x2193,
   o29x8007, o29x7767, o29x8008, o29x8009, o29x1585, o29x7772, o29x8010, o29x1796, o29x8011,
   o29x1620, o29x7640, o29x8012, o29x8013, o29x7968, o29x1292, o29x2051, o29x8014, o29x7713]
    q29x7f2Part0002 q29x7f2Part0003 q29x7f2Part0004 q29x7f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0011 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0012 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0015 : Tree := (.split [o29x7589, o29x1405, o29x2122,
    o29x2273, o29x7562,
   o29x1864, o29x1400, o29x7629, o29x8012] q29x7f2Part0011 q29x7f2Part0012 q29x7f2Part0013
    q29x7f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0016 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0017 : Tree := (.leaf [o29x1271,o29x1292])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0018 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0021 : Tree := (.split [o29x2273,o29x7789,o29x1881,o29x8012]
    q29x7f2Part0017 q29x7f2Part0018 q29x7f2Part0019 q29x7f2Part0020)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0022 : Tree := (.leaf [o29x7803,o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0023 : Tree := (.leaf [o29x7629,o29x8012])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0024 : Tree := (.leaf [o29x7803,o29x8016])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0025 : Tree := (.leaf [o29x7803,o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0026 : Tree := (.split [o29x1405,o29x2273,o29x7789,o29x7796]
    q29x7f2Part0022 q29x7f2Part0023 q29x7f2Part0024 q29x7f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0027 : Tree := (.split [o29x1294, o29x1821, o29x1245,
    o29x7591, o29x1248, o29x1861, o29x1251, o29x7593,
   o29x7661, o29x7600, o29x1748, o29x1913, o29x2197, o29x7603, o29x7665, o29x2290, o29x7767,
   o29x2223, o29x7611, o29x2362] q29x7f2Part0015 q29x7f2Part0016 q29x7f2Part0021
    q29x7f2Part0026)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0028 : Tree := (.split [o29x7788, o29x1660, o29x1303,
    o29x1551, o29x7824, o29x7595, o29x7992,
    o29x7758, o29x7596, o29x7753, o29x2174, o29x7601, o29x1513, o29x7917, o29x1214, o29x7567,
    o29x1387, o29x1456, o29x2176, o29x7716, o29x7993, o29x1514, o29x7994, o29x1269, o29x1516,
    o29x2033, o29x7604, o29x7995, o29x2180, o29x7606, o29x7620, o29x1396, o29x7608, o29x7996,
    o29x7997, o29x7998, o29x7999, o29x8000, o29x8001, o29x7940, o29x1519, o29x8002, o29x7613,
    o29x7778, o29x8003, o29x2036, o29x7582, o29x2184, o29x8004, o29x8005] q29x7f2Part0000
    q29x7f2Part0001 q29x7f2Part0010 q29x7f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0029 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0030 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0031 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0032 : Tree := (.leaf [o29x7644,o29x7916])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0033 : Tree := (.leaf [o29x7645, o29x1861, o29x1251,
    o29x1214, o29x1387, o29x1456, o29x1516, o29x7774,
   o29x7577, o29x7863, o29x8013])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0034 : Tree := (.split [o29x7788, o29x1200, o29x1203,
    o29x1480,
   o29x7984, o29x7793, o29x7924, o29x1619, o29x8034, o29x7968] q29x7f2Part0030 q29x7f2Part0031
    q29x7f2Part0032 q29x7f2Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0035 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0036 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0037 : Tree := (.leaf [o29x7848,o29x1477,o29x7916,o29x8038])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0038 : Tree := (.leaf
    [o29x1477,o29x7916,o29x7664,o29x1492,o29x1619])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0039 : Tree := (.split [o29x7644, o29x7632, o29x1200,
    o29x1607, o29x1203, o29x1464, o29x7911, o29x1458,
   o29x8006, o29x1480, o29x7567, o29x7569, o29x7650, o29x8035, o29x1547, o29x1496, o29x8036,
   o29x8037] q29x7f2Part0035 q29x7f2Part0036 q29x7f2Part0037 q29x7f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0040 : Tree := (.leaf [o29x1203, o29x1464, o29x2192,
    o29x1458, o29x8006, o29x7664, o29x7968,
   o29x2216, o29x8036, o29x8040])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0041 : Tree := (.leaf
    [o29x7644,o29x7632,o29x1477,o29x1203,o29x1464,o29x1458,o29x1496,o29x8036])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0042 : Tree := (.leaf
    [o29x7805,o29x7588,o29x1475,o29x2044,o29x1203,o29x7924,o29x2014])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0043 : Tree := (.leaf
    [o29x7805,o29x7588,o29x1203,o29x2192,o29x8006,o29x7918,o29x2014,o29x1887])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0044 : Tree := (.split [o29x7848, o29x7916, o29x1922,
    o29x1607, o29x1742, o29x1981, o29x7911, o29x1480,
   o29x7813, o29x7815, o29x2246, o29x1492, o29x8035, o29x1948, o29x7863, o29x7777, o29x8039,
   o29x7786] q29x7f2Part0040 q29x7f2Part0041 q29x7f2Part0042 q29x7f2Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0045 : Tree := (.leaf [o29x7645, o29x8042, o29x1214,
    o29x1387, o29x2014,
   o29x7613, o29x8013, o29x1773, o29x2168])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0046 : Tree := (.leaf
    [o29x1200,o29x1203,o29x1981,o29x1480,o29x1619,o29x8039])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0047 : Tree := (.leaf
    [o29x7805,o29x1981,o29x1480,o29x7918,o29x2005,o29x7773,o29x2168])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0048 : Tree := (.leaf [o29x7645, o29x7756, o29x1981,
    o29x1214, o29x1387, o29x7918, o29x2005, o29x1764,
   o29x2117, o29x7773, o29x8013, o29x1773, o29x2168])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0049 : Tree := (.split [o29x7788, o29x7916, o29x1922,
    o29x7984, o29x7793, o29x1887, o29x8041, o29x7863,
   o29x7777, o29x7968, o29x2283] q29x7f2Part0045 q29x7f2Part0046 q29x7f2Part0047
    q29x7f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0050 : Tree := (.split [o29x1242, o29x1551, o29x7843,
    o29x1549, o29x1470, o29x1530,
   o29x7804, o29x7634, o29x8027, o29x7595, o29x7938, o29x7844, o29x1911, o29x1785, o29x1311,
   o29x1612, o29x1881, o29x1346, o29x8028, o29x1753, o29x8029, o29x1907, o29x1297, o29x1265,
   o29x7930, o29x1845, o29x2248, o29x7621, o29x8003, o29x8030, o29x2232, o29x1338, o29x8031,
   o29x1614, o29x1812, o29x8032, o29x8033] q29x7f2Part0034 q29x7f2Part0039 q29x7f2Part0044
    q29x7f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0051 : Tree := (.leaf [o29x1552, o29x1258, o29x7569,
   o29x8036, o29x8033])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0052 : Tree := (.leaf [o29x7618,o29x1258,o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0053 : Tree := (.leaf [o29x1475,o29x2044,o29x2054])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0054 : Tree := (.leaf [o29x1475,o29x7569,o29x8036,o29x8033])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0055 : Tree := (.split [o29x7644, o29x1242, o29x1553,
    o29x7843, o29x7632, o29x1477, o29x1530,
   o29x7804, o29x7651, o29x2080, o29x7560, o29x1203, o29x1458, o29x1311, o29x1881, o29x1753,
   o29x1297, o29x8038, o29x8054, o29x1547, o29x1496] q29x7f2Part0051 q29x7f2Part0052
    q29x7f2Part0053 q29x7f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0056 : Tree := (.leaf [o29x1258, o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0057 : Tree := (.leaf [o29x1258,o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0060 : Tree := (.split [o29x7644, o29x7558, o29x7618,
    o29x1552, o29x7560, o29x2044, o29x1203, o29x1881,
   o29x1314] q29x7f2Part0056 q29x7f2Part0057 q29x7f2Part0058 q29x7f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0061 : Tree := (.leaf [o29x7644, o29x7560, o29x1203,
   o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0062 : Tree := (.leaf
    [o29x7644,o29x7618,o29x7560,o29x1203,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0063 : Tree := (.leaf [o29x1752,o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0064 : Tree := (.leaf [o29x7644,o29x1752,o29x1297])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0065 : Tree := (.split [o29x7558, o29x7848, o29x7559,
    o29x7849, o29x1475, o29x1477, o29x1530, o29x7651,
   o29x2080, o29x2044, o29x7928, o29x1990, o29x7815, o29x1753, o29x1907, o29x8055, o29x7932,
   o29x2270, o29x8056, o29x1713, o29x2001, o29x1815] q29x7f2Part0061 q29x7f2Part0062
    q29x7f2Part0063 q29x7f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0066 : Tree := (.leaf [o29x7644, o29x7632, o29x7809,
    o29x7651, o29x1203,
   o29x1458, o29x1496, o29x1614, o29x8033])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0067 : Tree := (.leaf [o29x7644, o29x7632, o29x7809,
    o29x7651, o29x2080, o29x1203, o29x1458, o29x1547,
   o29x2054, o29x1496])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0068 : Tree := (.leaf [o29x1477, o29x7809, o29x7651,
    o29x2080, o29x7928, o29x1990, o29x7932, o29x2270,
   o29x7895, o29x1547, o29x2054, o29x1496])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0069 : Tree := (.leaf
    [o29x1551,o29x7588,o29x1203,o29x2270,o29x7777,o29x2271,o29x8033])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0070 : Tree := (.split [o29x1242, o29x7848, o29x1475,
    o29x7843, o29x1966, o29x1530, o29x7804, o29x2044,
   o29x1581, o29x1881, o29x7815, o29x1753, o29x1907, o29x1297, o29x1769, o29x8003, o29x8057,
   o29x8058, o29x8031, o29x1815] q29x7f2Part0066 q29x7f2Part0067 q29x7f2Part0068
    q29x7f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0071 : Tree := (.split [o29x1549, o29x1470, o29x7916,
    o29x7634, o29x8027, o29x1607, o29x7595, o29x7938,
   o29x7888, o29x7759, o29x1981, o29x1464, o29x7911, o29x1785, o29x1715, o29x2242, o29x1480,
   o29x1612, o29x1346, o29x8043, o29x8028, o29x7894, o29x8044, o29x7924, o29x1388, o29x1492,
   o29x1559, o29x1265, o29x8045, o29x7913, o29x7930, o29x7650, o29x8046, o29x7862, o29x1601,
   o29x8047, o29x8035, o29x1845, o29x2248, o29x1948, o29x7863, o29x8048, o29x7621, o29x8039,
   o29x2232, o29x8049, o29x8050, o29x7869, o29x1495, o29x1338, o29x8051, o29x1910, o29x8052,
   o29x8053] q29x7f2Part0055 q29x7f2Part0060 q29x7f2Part0065 q29x7f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0072 : Tree := (.leaf [o29x7634, o29x2270, o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0073 : Tree := (.leaf
    [o29x7849,o29x7651,o29x2080,o29x1581,o29x7928,o29x2056,o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0074 : Tree := (.leaf
    [o29x7849,o29x7928,o29x2056,o29x1955,o29x8062])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0075 : Tree := (.leaf [o29x2056,o29x7918,o29x1887,o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0076 : Tree := (.split [o29x1242, o29x7588, o29x1785,
    o29x2014, o29x1838, o29x1769,
   o29x8061, o29x8031] q29x7f2Part0072 q29x7f2Part0073 q29x7f2Part0074 q29x7f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0077 : Tree := (.leaf [o29x1785, o29x1769, o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0078 : Tree := (.leaf [o29x1785,o29x7855,o29x1415,o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0079 : Tree := (.leaf
    [o29x1868,o29x7811,o29x7852,o29x7855,o29x1415])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0080 : Tree := (.leaf [o29x1868,o29x7852,o29x7855,o29x1769])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0081 : Tree := (.split [o29x1242, o29x7849, o29x7651,
    o29x2080, o29x1581, o29x7928, o29x1990, o29x2056,
   o29x7932, o29x1955, o29x8051] q29x7f2Part0077 q29x7f2Part0078 q29x7f2Part0079
    q29x7f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0082 : Tree := (.leaf [o29x1242, o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0083 : Tree := (.leaf [o29x1242,o29x7651,o29x2080,o29x1581])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0084 : Tree := (.leaf [o29x2080])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0085 : Tree := (.leaf [o29x1242,o29x1733,o29x7918])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0086 : Tree := (.split [o29x7849, o29x1868, o29x7928,
    o29x7811, o29x7852, o29x2056, o29x7855, o29x2170,
   o29x2014, o29x1769, o29x1846, o29x2439, o29x1955, o29x8062] q29x7f2Part0082 q29x7f2Part0083
    q29x7f2Part0084 q29x7f2Part0085)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0087 : Tree := (.leaf [o29x1887, o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0088 : Tree := (.leaf [o29x7849,o29x7928,o29x1955,o29x8062])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0089 : Tree := (.leaf [o29x1733,o29x7849])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0090 : Tree := (.leaf [o29x1733,o29x1887,o29x7773,o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0091 : Tree := (.split [o29x1242, o29x7588, o29x1868,
    o29x7852, o29x2056, o29x7793, o29x7918, o29x2014] q29x7f2Part0087 q29x7f2Part0088
    q29x7f2Part0089 q29x7f2Part0090)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0092 : Tree := (.split [o29x7805, o29x1894, o29x1475,
    o29x7843, o29x1549, o29x1966, o29x1470, o29x7809,
   o29x1530, o29x7916, o29x1922, o29x1607, o29x2044, o29x7595, o29x7938, o29x7888, o29x7759,
   o29x1981, o29x7911, o29x1480, o29x1612, o29x7815, o29x7924, o29x1753, o29x7837, o29x1560,
   o29x7832, o29x7930, o29x7940, o29x7801, o29x2248, o29x1948, o29x7863, o29x7942, o29x7839,
   o29x8003, o29x8039, o29x2036, o29x2001, o29x2051, o29x2271, o29x8058, o29x8059, o29x1495,
   o29x8060, o29x7921] q29x7f2Part0076 q29x7f2Part0081 q29x7f2Part0086 q29x7f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0093 : Tree := (.leaf [o29x7645, o29x1735,
   o29x1782, o29x8006, o29x1387, o29x7968])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0094 : Tree := (.leaf [o29x1735,o29x7634,o29x8006,o29x7968])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0095 : Tree := (.leaf [o29x7590,o29x1735,o29x1782])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0096 : Tree := (.leaf
    [o29x7645,o29x7590,o29x1735,o29x1782,o29x8006,o29x1387])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0097 : Tree := (.split [o29x1246, o29x7756, o29x7984,
    o29x7930, o29x1773, o29x2168] q29x7f2Part0093 q29x7f2Part0094 q29x7f2Part0095
    q29x7f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0098 : Tree := (.leaf [o29x7634,
   o29x1607, o29x2192, o29x8006])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0099 : Tree := (.leaf [o29x1475,o29x7634,o29x1607,o29x2232])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0100 : Tree := (.leaf [o29x1475,o29x1607])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0101 : Tree := (.leaf [o29x7756,o29x1735,o29x2271])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0102 : Tree := (.split [o29x7938, o29x1480, o29x1612,
    o29x7924, o29x7930, o29x8035, o29x8039] q29x7f2Part0098 q29x7f2Part0099 q29x7f2Part0100
    q29x7f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0103 : Tree := (.leaf [o29x7756, o29x1480, o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0104 : Tree := (.leaf [o29x1475,o29x1607,o29x2044,o29x1480])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0105 : Tree := (.leaf
    [o29x1733,o29x1475,o29x7756,o29x1607,o29x2044,o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0106 : Tree := (.leaf [o29x1733,o29x7756,o29x7817,o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0107 : Tree := (.split [o29x1868, o29x1735, o29x1782,
    o29x7811, o29x1612, o29x7924, o29x7930, o29x2275,
   o29x2271] q29x7f2Part0103 q29x7f2Part0104 q29x7f2Part0105 q29x7f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0108 : Tree := (.leaf [o29x7645,o29x7764])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0109 : Tree := (.leaf [o29x1868,o29x7930])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0110 : Tree := (.leaf [o29x1868,o29x7645])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0111 : Tree := (.leaf [o29x1868,o29x7645,o29x7764])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0112 : Tree := (.split
    [o29x1733,o29x1246,o29x7590,o29x7756,o29x1735] q29x7f2Part0108 q29x7f2Part0109
    q29x7f2Part0110 q29x7f2Part0111)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0113 : Tree := (.split [o29x1242, o29x7805, o29x7588,
    o29x7843, o29x1549, o29x1530, o29x7916, o29x1922,
   o29x1742, o29x1981, o29x1598, o29x1785, o29x7813, o29x7793, o29x1346, o29x7815, o29x7918,
   o29x2005, o29x1753, o29x2170, o29x2014, o29x1887, o29x1838, o29x1769, o29x1845, o29x7773,
   o29x8063, o29x7801, o29x7941, o29x7863, o29x8003, o29x2036, o29x7781, o29x7786] q29x7f2Part0097
    q29x7f2Part0102 q29x7f2Part0107 q29x7f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0114 : Tree := (.split [o29x1994, o29x7630, o29x7841,
    o29x7810, o29x1825, o29x2243, o29x1533, o29x1548,
   o29x2029, o29x2074, o29x7826, o29x7827, o29x7927, o29x7917, o29x2086, o29x2255, o29x8017,
   o29x1751, o29x7923, o29x2193, o29x1536, o29x8018, o29x7898, o29x2055, o29x7771, o29x2033,
   o29x7919, o29x2209, o29x2256, o29x7679, o29x7922, o29x2249, o29x2214, o29x2257, o29x8019,
   o29x8020, o29x1587, o29x1569, o29x2258, o29x8021, o29x8022, o29x7780, o29x1772, o29x7907,
   o29x7920, o29x7908, o29x2262, o29x7783, o29x8023, o29x1392, o29x2217, o29x8024, o29x8025,
   o29x2189, o29x8026] q29x7f2Part0050 q29x7f2Part0071 q29x7f2Part0092 q29x7f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0115 : Tree := (.leaf [o29x1405])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0116 : Tree := (.leaf [o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0117 : Tree := (.leaf [o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0118 : Tree := (.leaf [o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0119 : Tree := (.split [o29x7803, o29x1245, o29x1778,
    o29x8016] q29x7f2Part0115 q29x7f2Part0116 q29x7f2Part0117 q29x7f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0120 : Tree := (.leaf [o29x7803,o29x8016])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0121 : Tree := (.leaf [o29x2255])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0122 : Tree := (.leaf [o29x1549,o29x2255,o29x1751,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0123 : Tree := (.leaf [o29x7803,o29x7643])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0124 : Tree := (.split
    [o29x1245,o29x1778,o29x7601,o29x1346,o29x2113] q29x7f2Part0120 q29x7f2Part0121
    q29x7f2Part0122 q29x7f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0125 : Tree := (.leaf [o29x7803, o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0126 : Tree := (.leaf [o29x1245,o29x1549,o29x7601])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0127 : Tree := (.leaf [o29x1549,o29x7918])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0128 : Tree := (.leaf [o29x1245,o29x1549,o29x7918])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0129 : Tree := (.split [o29x7643, o29x1778, o29x2255,
    o29x1881, o29x1346, o29x1751, o29x2113, o29x7943] q29x7f2Part0125 q29x7f2Part0126
    q29x7f2Part0127 q29x7f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0130 : Tree := (.leaf
    [o29x7803,o29x1245,o29x7643,o29x1778,o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0131 : Tree := (.split [o29x1294, o29x1303,
   o29x1551, o29x7645, o29x7591, o29x1251, o29x7824, o29x7956, o29x7992, o29x7753, o29x7790,
   o29x7661, o29x1788, o29x7967, o29x7794, o29x2176, o29x7795, o29x7665, o29x1790, o29x1400,
   o29x1265, o29x2290, o29x7767, o29x8015, o29x7796, o29x7604, o29x8069, o29x2223, o29x2362,
   o29x1603] q29x7f2Part0119 q29x7f2Part0124 q29x7f2Part0129 q29x7f2Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0132 : Tree := (.leaf [o29x1294, o29x1245,
   o29x7593, o29x7967, o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0133 : Tree := (.leaf
    [o29x1245,o29x7625,o29x7967,o29x8008,o29x8071])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0134 : Tree := (.leaf
    [o29x1294,o29x1974,o29x8015,o29x2046,o29x8071])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0135 : Tree := (.leaf
    [o29x1294,o29x1245,o29x1778,o29x1974,o29x7967,o29x2113])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0136 : Tree := (.split [o29x1303, o29x7843, o29x7633,
   o29x7634, o29x7956, o29x1788, o29x7601, o29x7794, o29x1790, o29x1400, o29x1516, o29x1270,
   o29x2180, o29x7674, o29x8041, o29x2362, o29x8070, o29x8004] q29x7f2Part0132 q29x7f2Part0133
    q29x7f2Part0134 q29x7f2Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0137 : Tree := (.leaf [o29x1200, o29x7633, o29x1203,
    o29x7674, o29x7613, o29x2362])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0138 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0139 : Tree := (.leaf
    [o29x1994,o29x7810,o29x1203,o29x7794,o29x8020])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0140 : Tree := (.leaf
    [o29x7810,o29x1788,o29x7794,o29x2180,o29x7674,o29x8020,o29x8073])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0141 : Tree := (.split [o29x1303, o29x7843, o29x7634,
    o29x7601, o29x2086, o29x7628, o29x1536, o29x2046,
   o29x1516, o29x8008, o29x8071, o29x8009, o29x2117, o29x8041, o29x8072, o29x8012, o29x8004]
    q29x7f2Part0137 q29x7f2Part0138 q29x7f2Part0139 q29x7f2Part0140)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0142 : Tree := (.leaf [o29x1994, o29x7634, o29x1974,
    o29x7661, o29x7795, o29x1516, o29x8008, o29x7943,
   o29x8074, o29x8041, o29x7774, o29x7577])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0143 : Tree := (.leaf
    [o29x1994,o29x7630,o29x7634,o29x1922,o29x1516,o29x8041,o29x7774,o29x7577])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0144 : Tree := (.leaf
    [o29x1994,o29x7630,o29x1735,o29x7634,o29x1922,o29x1782,o29x7918,o29x1536])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0145 : Tree := (.leaf
    [o29x1994,o29x1294,o29x7590,o29x1735,o29x1782,o29x7661,o29x7918,o29x7577])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0146 : Tree := (.split [o29x7843, o29x7810, o29x7938,
    o29x2243, o29x1751, o29x7794, o29x1790, o29x2046,
   o29x8071, o29x2117, o29x7773, o29x8072, o29x8020, o29x7613, o29x8073, o29x7954, o29x7955]
    q29x7f2Part0142 q29x7f2Part0143 q29x7f2Part0144 q29x7f2Part0145)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0147 : Tree := (.leaf [o29x1303, o29x7643, o29x1778,
    o29x7633,
   o29x7601, o29x7796])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0148 : Tree := (.leaf [o29x1303,o29x1778,o29x7601])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0149 : Tree := (.leaf [o29x1778,o29x1782,o29x7918,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0150 : Tree := (.leaf
    [o29x7643,o29x1778,o29x7633,o29x7918,o29x2197,o29x7796])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0151 : Tree := (.split [o29x1294, o29x7843, o29x1974,
    o29x7956, o29x7760, o29x7661, o29x1788, o29x1751,
   o29x7766, o29x7794, o29x7795, o29x1790, o29x2113, o29x1400, o29x1836, o29x1759, o29x7943,
   o29x7577, o29x8020, o29x7613, o29x8073] q29x7f2Part0147 q29x7f2Part0148 q29x7f2Part0149
    q29x7f2Part0150)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0152 : Tree := (.split [o29x1551, o29x1549, o29x7645,
    o29x1530, o29x1251, o29x7595, o29x7992, o29x7758,
   o29x7753, o29x1533, o29x8006, o29x7813, o29x1311, o29x2255, o29x8017, o29x1214, o29x1881,
   o29x7567, o29x1346, o29x8028, o29x1907, o29x1265, o29x7767, o29x2155, o29x7922, o29x2214,
   o29x8019, o29x8003, o29x8022, o29x8030, o29x2262] q29x7f2Part0136 q29x7f2Part0141
    q29x7f2Part0146 q29x7f2Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0153 : Tree := (.leaf [o29x1400, o29x1265, o29x7796])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0154 : Tree := (.leaf [o29x1265,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0155 : Tree := (.leaf [o29x7768,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0156 : Tree := (.leaf [o29x7754,o29x1400,o29x7796])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0157 : Tree := (.split [o29x1294,
   o29x1551, o29x1778, o29x1922, o29x7992, o29x7661, o29x1533, o29x1214, o29x1752, o29x7795,
   o29x2113, o29x7767, o29x7943, o29x7922] q29x7f2Part0153 q29x7f2Part0154 q29x7f2Part0155
    q29x7f2Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0158 : Tree := (.leaf [o29x1294, o29x1551,
   o29x7992, o29x2113, o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0159 : Tree := (.leaf [o29x7805,o29x7630,o29x1981,o29x1214])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0160 : Tree := (.leaf [o29x1294,o29x7805,o29x7630])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0161 : Tree := (.leaf [o29x1294,o29x7805,o29x7630])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0162 : Tree := (.split [o29x1994, o29x1922, o29x7810,
    o29x1533, o29x8006, o29x2086, o29x8017, o29x2193,
   o29x8071, o29x7922, o29x7863, o29x8077, o29x7954, o29x8078] q29x7f2Part0158 q29x7f2Part0159
    q29x7f2Part0160 q29x7f2Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0165 : Tree := (.leaf [o29x1868])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0167 : Tree := (.split
    [o29x1994,o29x1294,o29x7805,o29x7754,o29x1922] q29x7f2Part0163 q29x7f2Part0164
    q29x7f2Part0165 q29x7f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0168 : Tree := (.leaf [o29x7661, o29x1533])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0169 : Tree := (.leaf [o29x7805,o29x1533])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0170 : Tree := (.leaf [o29x7805,o29x1533])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0171 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0172 : Tree := (.split [o29x1294, o29x7754, o29x1551,
    o29x1778, o29x1739, o29x1922, o29x1789, o29x1752,
   o29x7795, o29x2113, o29x1802] q29x7f2Part0168 q29x7f2Part0169 q29x7f2Part0170
    q29x7f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0173 : Tree := (.split [o29x7843, o29x1549, o29x7645,
    o29x7590, o29x7756, o29x1735, o29x1530, o29x7758,
   o29x7753, o29x1782, o29x1742, o29x7759, o29x7760, o29x7790, o29x1749, o29x7813, o29x2255,
   o29x1881, o29x1346, o29x7918, o29x1751, o29x7794, o29x1790, o29x2170, o29x1907, o29x1297,
   o29x1759, o29x1764, o29x2209, o29x1769, o29x7773, o29x7775, o29x2160, o29x8075, o29x8020,
   o29x7613, o29x8076, o29x8073, o29x8003, o29x8030, o29x2262, o29x2059] q29x7f2Part0157
    q29x7f2Part0162 q29x7f2Part0167 q29x7f2Part0172)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0174 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0175 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0177 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0178 : Tree := (.split [o29x7803, o29x7591, o29x7852,
    o29x1214, o29x1400, o29x1818, o29x7577] q29x7f2Part0174 q29x7f2Part0175 q29x7f2Part0176
    q29x7f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0179 : Tree := (.leaf [o29x7591, o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0180 : Tree := (.leaf [o29x7591,o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0181 : Tree := (.leaf [o29x7754,o29x1764])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0182 : Tree := (.leaf [o29x7754,o29x7591,o29x1818])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0183 : Tree := (.split [o29x7843, o29x1549, o29x7992,
    o29x8017, o29x1214, o29x2197, o29x1400, o29x7577] q29x7f2Part0179 q29x7f2Part0180
    q29x7f2Part0181 q29x7f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0184 : Tree := (.leaf [o29x7852,o29x1818])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0185 : Tree := (.leaf [o29x1789])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0186 : Tree := (.leaf [o29x1789])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0187 : Tree := (.leaf [o29x7757,o29x1818])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0188 : Tree := (.split
    [o29x7754,o29x7843,o29x1922,o29x1781,o29x1782,o29x1400] q29x7f2Part0184 q29x7f2Part0185
    q29x7f2Part0186 q29x7f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0189 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0193 : Tree := (.split
    [o29x7754,o29x7803,o29x7852,o29x1400,o29x1818,o29x1764] q29x7f2Part0189 q29x7f2Part0190
    q29x7f2Part0191 q29x7f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0194 : Tree := (.split [o29x1294, o29x1551, o29x7643,
    o29x7645, o29x7590, o29x7756, o29x1735, o29x1778,
   o29x7824, o29x7758, o29x7753, o29x7760, o29x7790, o29x7661, o29x2255, o29x1881, o29x1346,
   o29x7918, o29x1751, o29x7766, o29x7794, o29x7795, o29x1790, o29x2113, o29x1907, o29x2290,
   o29x7767, o29x7796, o29x1759, o29x7874, o29x7943, o29x2223, o29x2209, o29x1765, o29x7800]
    q29x7f2Part0178 q29x7f2Part0183 q29x7f2Part0188 q29x7f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0195 : Tree := (.split [o29x7788, o29x1242, o29x1821,
    o29x7804, o29x7653, o29x1861, o29x2273, o29x7789,
   o29x2212, o29x7917, o29x7984, o29x7793, o29x1387, o29x7664, o29x7897, o29x7797, o29x7769,
   o29x1983, o29x2055, o29x8064, o29x2280, o29x7959, o29x2281, o29x2016, o29x1396, o29x7940,
   o29x2249, o29x2257, o29x8065, o29x2220, o29x8013, o29x7968, o29x2282, o29x2283, o29x2036,
   o29x1773, o29x2168, o29x8066, o29x8058, o29x8067, o29x8068] q29x7f2Part0131 q29x7f2Part0152
    q29x7f2Part0173 q29x7f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x7f2Part0196 : Tree := (.split [] q29x7f2Part0028 q29x7f2Part0029
    q29x7f2Part0114 q29x7f2Part0195)

/-- Generated certificate tree. -/
noncomputable def q29x7f2 : Tree := q29x7f2Part0196
theorem okq29x7f2 : (covered 29 dirs29 (3, 3, 5) (0, 1, 0) (1, 0, 1) q29x7f2 |||
  (sunMask% [
      "1020254000000800102020254z30/12az21/2a000281z33/1z103/24z11/90034z11/20068z12/",
      "2z31/8z147/4028z44/14z19/20001092026z21/20008z24/202z13/1z221/8z386/10208z53/8",
      "2z15/40001080805z15/60402az25/805008004z26/54z16/100104210e8z20/108002z30/18z1",
      "9/1z12/2800000064z132/1014bz48/1a58000000021200000000a5a5802c00c8z28/2200bz37/",
      "200bz13/2cz17/19z169/8z27/9z18/2z471/b19z36/319000008c8064000000000901z684/90b",
      "1z48/8588000000036200000000589880442z143/4z1395/505010a00404280000000a0204z26/",
      "4042800000294z21/94000002z15/80c0000020000008802z32/1z22/8z57/2z77/30100822030",
      "10400c04z40/4040002z26/8z1212/1414048800000020202c4000000074122z26/68205410041",
      "62000008z15/220110800000000020080020000000004011z50/88z68/8z64/4z12/8060080000",
      "000003004z44/8000002z39/408098z21/2026z59/200001z14/9002z43/1z1051/10703420000",
      "000381a1z26/3034281a101a1z19/a1210008z144/8z98/1z12/8z189/400004z24/1z70/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
