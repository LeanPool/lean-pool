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


/-- Subdivision tree `q29x7f0` for the tripleq29x7face0 case. -/
noncomputable def q29x7f0_part_0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0001 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0002 : Tree := (.leaf
    [o29x1341,o29x7623,o29x7624,o29x7625,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0004 : Tree := (.leaf
    [o29x1341,o29x7623,o29x1861,o29x7624,o29x1864,o29x1385,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0005 : Tree := (.split [o29x7618, o29x1301, o29x1303,
    o29x2123, o29x7619, o29x1346, o29x2281, o29x7620,
   o29x1543, o29x7621, o29x7622] q29x7f0_part_0001 q29x7f0_part_0002 q29x7f0_part_0003
    q29x7f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0007 : Tree := (.leaf [o29x7630, o29x7624, o29x1385,
    o29x7620, o29x7631])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0008 : Tree := (.leaf [o29x1301,o29x7624,o29x1385,o29x7620])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0009 : Tree := (.leaf
    [o29x1301,o29x7620,o29x1543,o29x7621,o29x7631])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0010 : Tree := (.leaf
    [o29x7624,o29x2273,o29x1306,o29x1920,o29x1385])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0011 : Tree := (.split [o29x1294, o29x1303, o29x7627,
    o29x2123, o29x7623, o29x1405, o29x1861, o29x1864,
   o29x7628, o29x7629] q29x7f0_part_0007 q29x7f0_part_0008 q29x7f0_part_0009 q29x7f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0012 : Tree := (.split [o29x1245,
    o29x1246, o29x7588, o29x7589, o29x7590, o29x7591, o29x7592, o29x1248, o29x1251, o29x7593,
    o29x7594, o29x1253, o29x7595, o29x7596, o29x1254, o29x7597, o29x7598, o29x1256, o29x1258,
    o29x2192, o29x7599, o29x7600, o29x7601, o29x2208, o29x7602, o29x1263, o29x7603, o29x1536,
    o29x1265, o29x1268, o29x1269, o29x1271, o29x7604, o29x7605, o29x7606, o29x1280, o29x1281,
    o29x7607, o29x7608, o29x7609, o29x1283, o29x1286, o29x7610, o29x7611, o29x7612, o29x1287,
    o29x7613, o29x7614, o29x1620, o29x2311, o29x2362, o29x7615, o29x1700, o29x1435, o29x1336,
    o29x1339, o29x1496, o29x7616] q29x7f0_part_0000 q29x7f0_part_0005 q29x7f0_part_0006
    q29x7f0_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0013 : Tree := (.leaf [o29x7644, o29x2123, o29x7645,
    o29x7593, o29x7604, o29x2191])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0014 : Tree := (.leaf [o29x7644,o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0015 : Tree := (.leaf
    [o29x7644,o29x1350,o29x2123,o29x7625,o29x7593,o29x7604,o29x7647,o29x2191])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0016 : Tree := (.leaf
    [o29x1350,o29x2123,o29x7590,o29x7623,o29x7593,o29x7648,o29x1385,o29x7604,o29x7649])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0017 : Tree := (.split [o29x1341, o29x7589, o29x7643,
    o29x7591, o29x7619,
   o29x7624, o29x7595, o29x7597, o29x7601, o29x1346, o29x1536, o29x1283, o29x7610, o29x7621,
   o29x2362, o29x7616] q29x7f0_part_0013 q29x7f0_part_0014 q29x7f0_part_0015 q29x7f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0018 : Tree := (.leaf [o29x7591])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0019 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0020 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0021 : Tree := (.leaf [o29x7591,o29x7651])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0022 : Tree := (.split [o29x7644, o29x7646, o29x1341,
    o29x7619, o29x1359, o29x1363, o29x7650, o29x1424,
   o29x1431, o29x1374] q29x7f0_part_0018 q29x7f0_part_0019 q29x7f0_part_0020 q29x7f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0023 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0024 : Tree := (.leaf [o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0025 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0026 : Tree := (.leaf [o29x7610,o29x1374])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0027 : Tree := (.split [o29x7644, o29x7646, o29x1341,
    o29x7619, o29x7595, o29x1343, o29x7652, o29x1363,
   o29x7647, o29x7650, o29x7621] q29x7f0_part_0023 q29x7f0_part_0024 q29x7f0_part_0025
    q29x7f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0028 : Tree := (.leaf [o29x1346, o29x1283,
   o29x1286, o29x7610, o29x7616])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0029 : Tree := (.leaf
    [o29x7646,o29x7619,o29x1355,o29x1363,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0030 : Tree := (.leaf [o29x7644,o29x7646,o29x7619,o29x7610])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0031 : Tree := (.leaf [o29x1283,o29x7660,o29x7616,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0032 : Tree := (.split [o29x1350, o29x7589, o29x7643,
    o29x2123, o29x1453, o29x7591, o29x7623, o29x7653,
   o29x7624, o29x7597, o29x7648, o29x1536, o29x1385, o29x7609, o29x1424, o29x7654, o29x7655,
   o29x1431, o29x2362, o29x7656, o29x1366, o29x7657, o29x7658] q29x7f0_part_0028 q29x7f0_part_0029
    q29x7f0_part_0030 q29x7f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0033 : Tree := (.split [o29x7618, o29x1301, o29x7632,
    o29x7592, o29x7633, o29x7634, o29x7594, o29x1306,
   o29x1307, o29x1254, o29x2425, o29x7635, o29x7599, o29x7636, o29x7637, o29x7602, o29x1314,
   o29x1263, o29x1388, o29x7638, o29x1608, o29x1271, o29x1319, o29x1320, o29x1280, o29x7639,
   o29x2297, o29x1327, o29x1620, o29x7615, o29x7626, o29x7640, o29x1334, o29x7641, o29x1336,
   o29x7622, o29x1339, o29x7642] q29x7f0_part_0017 q29x7f0_part_0022 q29x7f0_part_0027
    q29x7f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0034 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0035 : Tree := (.leaf [o29x7627, o29x7648, o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0036 : Tree := (.leaf [o29x1301,o29x7648,o29x1334,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0037 : Tree := (.leaf
    [o29x1301,o29x7668,o29x7606,o29x7608,o29x1334])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0038 : Tree := (.leaf [o29x7627,o29x1645,o29x7648,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0039 : Tree := (.split [o29x1303,
   o29x7588, o29x7645, o29x7590, o29x1405, o29x7592, o29x2273, o29x1251, o29x7595, o29x7598,
   o29x1920, o29x1256, o29x2192, o29x1864, o29x1265, o29x7629, o29x1271, o29x1763, o29x7616]
    q29x7f0_part_0035 q29x7f0_part_0036 q29x7f0_part_0037 q29x7f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0040 : Tree := (.leaf [o29x1303, o29x2273, o29x1471,
    o29x1645,
   o29x1256, o29x2192, o29x1864, o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0041 : Tree := (.leaf
    [o29x7670,o29x1471,o29x1645,o29x7671,o29x1864,o29x1424,o29x1654,o29x7658])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0042 : Tree := (.leaf [o29x7598,o29x1256,o29x2425,o29x1265])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0043 : Tree := (.leaf
    [o29x1485,o29x7670,o29x2192,o29x1864,o29x7672])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0044 : Tree := (.split [o29x1301, o29x1350, o29x7645,
    o29x1453, o29x1643, o29x7669, o29x7648, o29x1319,
   o29x1431, o29x1334, o29x7660, o29x7616] q29x7f0_part_0040 q29x7f0_part_0041 q29x7f0_part_0042
    q29x7f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0045 : Tree := (.leaf [o29x1303, o29x1861,
   o29x1920, o29x1864, o29x7629, o29x7606])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0046 : Tree := (.leaf [o29x1350,o29x2425,o29x7648,o29x7621])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0047 : Tree := (.leaf
    [o29x1341,o29x7619,o29x1643,o29x7606,o29x7621])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0048 : Tree := (.leaf [o29x1303,o29x1350,o29x7648,o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0049 : Tree := (.split [o29x1301, o29x7645, o29x7590,
    o29x7595, o29x7598, o29x1256, o29x2192, o29x7669,
   o29x1346, o29x1265, o29x1271, o29x1281, o29x1334, o29x7616] q29x7f0_part_0045 q29x7f0_part_0046
    q29x7f0_part_0047 q29x7f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0050 : Tree := (.leaf [o29x7588, o29x7627, o29x2197])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0051 : Tree := (.leaf [o29x1485,o29x1301,o29x7672])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0052 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0053 : Tree := (.leaf [o29x7588,o29x7627,o29x2197,o29x7674])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0054 : Tree := (.split [o29x1303, o29x1350, o29x7645,
    o29x1453, o29x7673, o29x1405, o29x2273, o29x1251,
   o29x1471, o29x1645, o29x1256, o29x2192, o29x7648, o29x1864, o29x7667, o29x1265, o29x1635,
   o29x2382, o29x1431, o29x1334, o29x7616, o29x1300] q29x7f0_part_0050 q29x7f0_part_0051
    q29x7f0_part_0052 q29x7f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0055 : Tree := (.split [o29x7618, o29x1245, o29x7589,
    o29x7643, o29x2123, o29x7591, o29x7623, o29x1248,
   o29x7624, o29x7593, o29x7594, o29x1306, o29x1307, o29x1254, o29x7597, o29x7661, o29x7662,
   o29x7663, o29x7599, o29x7601, o29x7637, o29x7602, o29x1263, o29x7664, o29x1399, o29x7665,
   o29x7628, o29x1536, o29x1385, o29x7604, o29x1401, o29x1320, o29x1298, o29x2223, o29x7609,
   o29x1283, o29x1286, o29x7611, o29x7666, o29x1620, o29x2362, o29x7615, o29x7626, o29x1700,
   o29x1435, o29x7641, o29x7649, o29x1336, o29x1403, o29x1641, o29x1404] q29x7f0_part_0039
    q29x7f0_part_0044 q29x7f0_part_0049 q29x7f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0056 : Tree := (.split [o29x7558, o29x7559, o29x1198,
    o29x1200, o29x7560, o29x7561, o29x7562,
    o29x1204, o29x7563, o29x7564, o29x1209, o29x7565, o29x1211, o29x7566, o29x1214, o29x1215,
    o29x7567, o29x7568, o29x1218, o29x1219, o29x7569, o29x7570, o29x7571, o29x7572, o29x7573,
    o29x2229, o29x7574, o29x7575, o29x7576, o29x7577, o29x7578, o29x1226, o29x7579, o29x1227,
    o29x7580, o29x1603, o29x7581, o29x7582, o29x7583, o29x7584, o29x1234, o29x1235, o29x7585,
    o29x7586, o29x7587, o29x1469, o29x1236, o29x1237, o29x2195, o29x1238] q29x7f0_part_0012
    q29x7f0_part_0033 q29x7f0_part_0034 q29x7f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0057 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0058 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0059 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0060 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0061 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0062 : Tree := (.split [o29x7644, o29x7558, o29x1301,
    o29x1341, o29x7632, o29x7592, o29x7634, o29x1253,
   o29x7563, o29x1209, o29x1510, o29x1458, o29x1512, o29x7565, o29x1513, o29x1348, o29x1314,
   o29x1363, o29x1456, o29x1490, o29x1388, o29x7675, o29x1219, o29x7676, o29x1514, o29x7677,
   o29x1516, o29x7647, o29x7650, o29x7639, o29x7678, o29x7574, o29x7679, o29x1519, o29x7575,
   o29x2297, o29x1338, o29x1373, o29x1339, o29x7642] q29x7f0_part_0058 q29x7f0_part_0059
    q29x7f0_part_0060 q29x7f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0063 : Tree := (.leaf [o29x7558,
   o29x1664, o29x1251, o29x2192, o29x2061])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0064 : Tree := (.leaf [o29x1664,o29x1306,o29x7670])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0065 : Tree := (.leaf [o29x7558,o29x7670,o29x2192])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0066 : Tree := (.leaf [o29x1664,o29x7670,o29x7714])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0067 : Tree := (.split [o29x1294, o29x1485, o29x7709,
    o29x7710, o29x7653, o29x1864, o29x7664,
   o29x7667, o29x7711, o29x7674, o29x7712, o29x2389, o29x2184, o29x7713] q29x7f0_part_0063
    q29x7f0_part_0064 q29x7f0_part_0065 q29x7f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0068 : Tree := (.leaf [o29x1485, o29x7653, o29x1306])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0069 : Tree := (.leaf
    [o29x1689,o29x1306,o29x1687,o29x1722,o29x1678,o29x1723])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0070 : Tree := (.leaf [o29x7653,o29x1306,o29x1283])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0071 : Tree := (.leaf
    [o29x1485,o29x1689,o29x7653,o29x7718,o29x1722])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0072 : Tree := (.split [o29x7618, o29x7710, o29x1664,
    o29x7670, o29x7671, o29x7715, o29x1667, o29x1668,
   o29x7667, o29x7716, o29x1319, o29x1684, o29x1419, o29x7656, o29x1673, o29x7717, o29x1696,
   o29x7659] q29x7f0_part_0068 q29x7f0_part_0069 q29x7f0_part_0070 q29x7f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0073 : Tree := (.leaf [o29x7558, o29x1485, o29x7645,
    o29x7634,
   o29x1864, o29x7664, o29x7667, o29x2389, o29x7719])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0074 : Tree := (.leaf [o29x7558, o29x7710, o29x7634,
    o29x7671, o29x7667, o29x1319, o29x1684, o29x1419,
   o29x2389, o29x1696, o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0075 : Tree := (.leaf
    [o29x7558,o29x7634,o29x7671,o29x1864,o29x7664,o29x1319,o29x1419,o29x7608,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0076 : Tree := (.leaf
    [o29x1485,o29x7710,o29x1664,o29x7671,o29x1864,o29x7664,o29x7667,o29x2389,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0077 : Tree := (.split [o29x7618, o29x7709, o29x7653,
    o29x7593, o29x1306, o29x7670, o29x7669, o29x7674,
   o29x1672, o29x1673, o29x7713, o29x7717] q29x7f0_part_0073 q29x7f0_part_0074 q29x7f0_part_0075
    q29x7f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0078 : Tree := (.leaf [o29x7709,
   o29x1688, o29x7714, o29x2184])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0079 : Tree := (.leaf [o29x7671,o29x1722,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0080 : Tree := (.leaf
    [o29x7709,o29x7670,o29x7671,o29x7664,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0081 : Tree := (.leaf
    [o29x7709,o29x1688,o29x7664,o29x7714,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0082 : Tree := (.split [o29x1294, o29x1485, o29x7710,
    o29x7645, o29x7653, o29x1664, o29x1667, o29x7718,
   o29x1864, o29x7667, o29x1723, o29x1684, o29x1419, o29x7713, o29x1686] q29x7f0_part_0078
    q29x7f0_part_0079 q29x7f0_part_0080 q29x7f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0083 : Tree := (.split [o29x7700, o29x7643,
   o29x2123, o29x7591, o29x7673, o29x7623, o29x1198, o29x1643, o29x7594, o29x7561, o29x1254,
   o29x1471, o29x7661, o29x1645, o29x7701, o29x7702, o29x2318, o29x7565, o29x1211, o29x7648,
   o29x7637, o29x1214, o29x1215, o29x7567, o29x7602, o29x1263, o29x2197, o29x7665, o29x7628,
   o29x1509, o29x7703, o29x7704, o29x1385, o29x7571, o29x7572, o29x1298, o29x2223, o29x1322,
   o29x7655, o29x7705, o29x7611, o29x7666, o29x1620, o29x2362, o29x7615, o29x1330, o29x7706,
   o29x7581, o29x1654, o29x2387, o29x7707, o29x1336, o29x7708, o29x2134, o29x1469, o29x2195,
   o29x7672] q29x7f0_part_0067 q29x7f0_part_0072 q29x7f0_part_0077 q29x7f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0084 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0085 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0086 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0087 : Tree := (.leaf [o29x7646, o29x7738, o29x1664,
    o29x7661])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0088 : Tree := (.leaf [o29x1351])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0089 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0090 : Tree := (.leaf [o29x7738,o29x1664,o29x7661])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0091 : Tree := (.split [o29x1486, o29x1702, o29x2110,
    o29x7591, o29x1720, o29x1645, o29x1667, o29x7737] q29x7f0_part_0087 q29x7f0_part_0088
    q29x7f0_part_0089 q29x7f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0092 : Tree := (.split [o29x7720, o29x1254, o29x1355,
    o29x7597, o29x1471, o29x2292, o29x7721, o29x7671,
   o29x7722, o29x7723, o29x7724, o29x1412, o29x2318, o29x7725, o29x1680, o29x2135, o29x1215,
   o29x7726, o29x1263, o29x2396, o29x1693, o29x7727, o29x7703, o29x7667, o29x7728, o29x7729,
   o29x1723, o29x2378, o29x1380, o29x7730, o29x1319, o29x1684, o29x7731, o29x1419, o29x7639,
   o29x7732, o29x7733, o29x7656, o29x1522, o29x1436, o29x7717, o29x7734, o29x7735, o29x2134,
   o29x1696, o29x1469, o29x7736, o29x7659] q29x7f0_part_0084 q29x7f0_part_0085 q29x7f0_part_0086
    q29x7f0_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0093 : Tree := (.leaf [o29x1301, o29x7632, o29x7653,
    o29x1603])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0094 : Tree := (.leaf
    [o29x7646,o29x7632,o29x1666,o29x2197,o29x1509,o29x1684,o29x7732,o29x1696,o29x7642])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0095 : Tree := (.leaf
    [o29x1301,o29x7646,o29x7632,o29x7653,o29x7642])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0096 : Tree := (.leaf
    [o29x7653,o29x2197,o29x1509,o29x7667,o29x1684,o29x7713,o29x7708,o29x1696])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0097 : Tree := (.split [o29x7558,
   o29x7643, o29x2123, o29x7673, o29x7623, o29x7634, o29x7661, o29x1645, o29x7565, o29x1211,
   o29x7648, o29x1385, o29x7572, o29x7608, o29x7705, o29x7611, o29x2362, o29x1654] q29x7f0_part_0093
    q29x7f0_part_0094 q29x7f0_part_0095 q29x7f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0098 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0099 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0100 : Tree := (.leaf [o29x7623,
   o29x1664, o29x7634, o29x1667, o29x7565, o29x1211, o29x1668, o29x7572, o29x1322, o29x7708])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0101 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0102 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0103 : Tree := (.leaf [o29x7646, o29x1689, o29x7623,
    o29x1664, o29x7721, o29x1687, o29x1668, o29x1722,
   o29x1723, o29x1322])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0104 : Tree := (.split [o29x7710, o29x7643, o29x2123,
    o29x7673, o29x1666, o29x7743, o29x1471, o29x7661,
   o29x1645, o29x7702, o29x7648, o29x7726, o29x2197, o29x7727, o29x7667, o29x1385, o29x1684,
   o29x7732, o29x7705, o29x7611, o29x1654, o29x7734, o29x7744, o29x1696] q29x7f0_part_0100
    q29x7f0_part_0101 q29x7f0_part_0102 q29x7f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0105 : Tree := (.split [o29x7618, o29x7700, o29x7591,
    o29x1198, o29x7594, o29x1306, o29x7561, o29x1203,
   o29x7670, o29x7671, o29x1207, o29x7715, o29x1412, o29x2318, o29x7637, o29x1214, o29x1215,
   o29x1262, o29x1314, o29x1263, o29x7665, o29x7628, o29x7703, o29x7571, o29x1319, o29x1298,
   o29x7739, o29x1419, o29x7740, o29x1280, o29x7712, o29x7741, o29x1422, o29x1672, o29x7666,
   o29x1620, o29x7615, o29x7656, o29x7742, o29x1366, o29x1700, o29x7581, o29x7582, o29x1441,
   o29x7717, o29x2240, o29x7707, o29x1336, o29x1469, o29x2195, o29x7659] q29x7f0_part_0097
    q29x7f0_part_0098 q29x7f0_part_0099 q29x7f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0106 : Tree := (.leaf [o29x1294, o29x7653, o29x7565,
    o29x7714,
   o29x1686])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0107 : Tree := (.leaf [o29x7737,o29x7750,o29x7656,o29x2119])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0108 : Tree := (.leaf [o29x7653])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0109 : Tree := (.leaf
    [o29x7653,o29x1728,o29x7737,o29x7751,o29x7714])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0110 : Tree := (.split [o29x1688, o29x7623, o29x1198,
    o29x7593,
   o29x7671, o29x7716, o29x1673, o29x7708] q29x7f0_part_0106 q29x7f0_part_0107 q29x7f0_part_0108
    q29x7f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0112 : Tree := (.leaf [o29x2110])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0113 : Tree := (.leaf [o29x2110])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0114 : Tree := (.leaf [o29x2110,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0115 : Tree := (.split
    [o29x1486,o29x1678,o29x7737,o29x7656,o29x1673] q29x7f0_part_0111 q29x7f0_part_0112
    q29x7f0_part_0113 q29x7f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0117 : Tree := (.leaf
    [o29x1479,o29x7721,o29x7724,o29x7737,o29x7732,o29x7734])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0118 : Tree := (.leaf [o29x7618,o29x7715,o29x7717,o29x7734])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0119 : Tree := (.leaf [o29x7737,o29x7732])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0120 : Tree := (.split [o29x1198, o29x7671, o29x1697,
    o29x2112, o29x7716, o29x1678, o29x7750, o29x7656,
   o29x1436, o29x1673, o29x2119, o29x7707, o29x7708] q29x7f0_part_0116 q29x7f0_part_0117
    q29x7f0_part_0118 q29x7f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0121 : Tree := (.leaf [o29x7753, o29x7714])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0122 : Tree := (.leaf [o29x1486,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0123 : Tree := (.leaf [o29x1479])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0124 : Tree := (.leaf [o29x1479,o29x2127,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0125 : Tree := (.split [o29x1688, o29x7623, o29x7593,
    o29x7671, o29x1728, o29x7716, o29x1678, o29x7737,
   o29x7750, o29x7656, o29x1673, o29x2119, o29x7708] q29x7f0_part_0121 q29x7f0_part_0122
    q29x7f0_part_0123 q29x7f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0126 : Tree := (.split [o29x1485, o29x7700, o29x7710,
    o29x7643, o29x2123, o29x1689, o29x7591, o29x7673,
   o29x1664, o29x1643, o29x7745, o29x1720, o29x7594, o29x1666, o29x7746, o29x7597, o29x1471,
   o29x7661, o29x1645, o29x7747, o29x7701, o29x1687, o29x7702, o29x1412, o29x2318, o29x1667,
   o29x7718, o29x1211, o29x7648, o29x2197, o29x1722, o29x7628, o29x7703, o29x7667, o29x7728,
   o29x1723, o29x1298, o29x1684, o29x1419, o29x7611, o29x7615, o29x1330, o29x7706, o29x1336,
   o29x7748, o29x2134, o29x7749, o29x7659] q29x7f0_part_0110 q29x7f0_part_0115 q29x7f0_part_0120
    q29x7f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0127 : Tree := (.split [o29x7680, o29x1376, o29x1197,
    o29x1350, o29x7589, o29x1453, o29x7624, o29x7681,
   o29x1409, o29x1307, o29x1204, o29x7662, o29x7635, o29x7663, o29x1360, o29x1399, o29x1462,
   o29x1490, o29x7675, o29x7569, o29x1608, o29x1272, o29x1630, o29x1401, o29x7682, o29x1465,
   o29x7683, o29x7684, o29x1633, o29x1634, o29x1327, o29x7654, o29x1635, o29x7685, o29x7686,
   o29x7687, o29x1431, o29x7688, o29x7689, o29x1500, o29x7640, o29x7657, o29x1331, o29x1334,
   o29x1440, o29x7690, o29x1638, o29x2344, o29x7584, o29x7660, o29x7641, o29x7691, o29x1639,
   o29x1640, o29x7692, o29x7693, o29x7694, o29x7695, o29x7696, o29x7697, o29x7698, o29x7586,
   o29x7658, o29x1604, o29x1236, o29x1641, o29x7699, o29x1404] q29x7f0_part_0083 q29x7f0_part_0092
    q29x7f0_part_0105 q29x7f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x7f0_part_0128 : Tree := (.split [] q29x7f0_part_0056 q29x7f0_part_0057
    q29x7f0_part_0062 q29x7f0_part_0127)

/-- Generated certificate tree. -/
noncomputable def q29x7f0 : Tree := q29x7f0_part_0128
theorem okq29x7f0 : (covered 29 dirs29 (3, 3, 5) (1, 0, 0) (0, 1, 1) q29x7f0 |||
  (sunMask% [
      "102z26/8z117/8z29/1z266/20008z15/8z89/3z74/1z32/8702z54/8z17/302102z389/1z71/1",
      "0005z32/2000az18/28z35/1z12/18z34/4z20/6z18/8004z704/5z74/2z27/200200000204z51",
      "/1z39/801808000000006c05z36/40008080001010014z372/4z88/2002z64/2z23/1z40/41100",
      "000000089z10/8z83/10204000408z190/4z125/8002a000054z53/a0004z41/2152z36/152z15",
      "/9000120004z127/88z89/1z38/8022000004z72/2801d02z10/4z10/27408z36/4000000000c0",
      "2502204z458/100140020128z55/25z24/80004z37/114z59/4z690/1008z16/4z216/1808z35/",
      "404004z460/201z36/2004z526/10000a80000000005z55/804z228/1z214/180701z26/403808",
      "006z37/3001z465/804z72/20500000az11/1z730/8008z12/2z38/800008z60/1z56/6z96/800",
      "000000104c01000000002z37/1000004z143/8z106/1001z57/2z147/8820120000000001001z2",
      "0/402z25/104e000000001z15/40001z16/801z18/2z72/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
