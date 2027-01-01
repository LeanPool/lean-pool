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


/-- Subdivision tree `q29x7f4` for the tripleq29x7face4 case. -/
noncomputable def q29x7f4_part_0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0001 : Tree := (.leaf [o29x7620])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0002 : Tree := (.leaf [o29x7624])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0003 : Tree := (.leaf [o29x2197,o29x7620])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0004 : Tree := (.leaf [o29x7624,o29x2197])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0005 : Tree := (.split [o29x2123, o29x7847, o29x7598,
    o29x1400, o29x7667, o29x7569, o29x7571, o29x7582] q29x7f4_part_0001 q29x7f4_part_0002
    q29x7f4_part_0003 q29x7f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0007 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0008 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0009 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0010 : Tree := (.split [o29x7788, o29x7992, o29x7758,
    o29x2197, o29x1400, o29x7620, o29x8010, o29x1796,
   o29x7582] q29x7f4_part_0006 q29x7f4_part_0007 q29x7f4_part_0008 q29x7f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0011 : Tree := (.leaf [o29x7992,
   o29x7598, o29x7569, o29x7571])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0012 : Tree := (.leaf [o29x7803,o29x7598,o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0013 : Tree := (.leaf [o29x7803,o29x7992,o29x7758,o29x7797])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0014 : Tree := (.leaf [o29x7803,o29x7797,o29x8152])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0015 : Tree := (.split [o29x2123, o29x7847, o29x2197,
    o29x7795, o29x1400, o29x7667, o29x7620] q29x7f4_part_0011 q29x7f4_part_0012 q29x7f4_part_0013
    q29x7f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0016 : Tree := (.split [o29x1242, o29x1245, o29x7623,
    o29x1198, o29x2122, o29x1861, o29x7595, o29x7597,
    o29x7661, o29x8150, o29x7563, o29x7701, o29x2318, o29x1211, o29x7601, o29x1864, o29x1214,
    o29x1215, o29x7567, o29x7602, o29x7568, o29x1218, o29x1536, o29x1265, o29x1271, o29x2281,
    o29x1280, o29x7608, o29x7999, o29x7613, o29x1620, o29x1336, o29x8151, o29x7631]
    q29x7f4_part_0000 q29x7f4_part_0005 q29x7f4_part_0010 q29x7f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0017 : Tree := (.leaf [o29x1306, o29x7648, o29x7608])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0018 : Tree := (.leaf [o29x1306,o29x1645,o29x7648])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0019 : Tree := (.leaf [o29x7803,o29x7795])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0020 : Tree := (.leaf
    [o29x7803,o29x1306,o29x7648,o29x2197,o29x7795])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0021 : Tree := (.split [o29x7558, o29x1245, o29x7624,
    o29x7560, o29x7598, o29x7601,
   o29x7675, o29x7569, o29x1271, o29x7613, o29x7626] q29x7f4_part_0017 q29x7f4_part_0018
    q29x7f4_part_0019 q29x7f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0022 : Tree := (.leaf [o29x1245, o29x1306,
   o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0023 : Tree := (.leaf [o29x1245,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0024 : Tree := (.leaf [o29x1245,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0025 : Tree := (.leaf [o29x7910,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0026 : Tree := (.split [o29x1242, o29x1485, o29x7624,
    o29x7560, o29x1471, o29x1645, o29x7648, o29x2197,
   o29x7795, o29x7675, o29x7569, o29x1633, o29x1431, o29x7657] q29x7f4_part_0022 q29x7f4_part_0023
    q29x7f4_part_0024 q29x7f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0027 : Tree := (.leaf [o29x7624, o29x7595, o29x2193,
    o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0028 : Tree := (.leaf [o29x7624,o29x7595,o29x7648,o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0029 : Tree := (.leaf [o29x7595,o29x2193,o29x8152])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0030 : Tree := (.leaf [o29x7624,o29x7595,o29x7718])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0031 : Tree := (.split [o29x1242, o29x7803, o29x1245,
    o29x2197, o29x7795, o29x1218, o29x7959, o29x7613] q29x7f4_part_0027 q29x7f4_part_0028
    q29x7f4_part_0029 q29x7f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0032 : Tree := (.leaf [o29x1242, o29x1245, o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0033 : Tree := (.leaf
    [o29x1242,o29x1688,o29x1471,o29x7569,o29x1633,o29x1635,o29x2391])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0034 : Tree := (.leaf [o29x1242,o29x1245,o29x7959,o29x2391])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0035 : Tree := (.leaf [o29x1245,o29x1688,o29x1471,o29x2305])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0036 : Tree := (.split [o29x1485, o29x7624, o29x1645,
    o29x2292, o29x1785, o29x7702, o29x7718, o29x7648,
   o29x2197, o29x7795, o29x7675, o29x7626] q29x7f4_part_0032 q29x7f4_part_0033 q29x7f4_part_0034
    q29x7f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0037 : Tree := (.split [o29x7643, o29x2123, o29x7645,
    o29x7623, o29x1198, o29x1643, o29x7681, o29x1307,
   o29x1254, o29x7847, o29x7597, o29x7661, o29x1920, o29x7662, o29x7701, o29x2318, o29x7565,
   o29x1211, o29x1864, o29x7637, o29x1214, o29x1215, o29x7567, o29x7602, o29x1399, o29x1400,
   o29x7667, o29x1265, o29x1608, o29x1385, o29x7571, o29x1298, o29x7712, o29x1223, o29x1322,
   o29x1620, o29x7991, o29x2184, o29x7713, o29x7717, o29x7584, o29x2370, o29x1639, o29x7707,
   o29x1336, o29x8151] q29x7f4_part_0021 q29x7f4_part_0026 q29x7f4_part_0031 q29x7f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0038 : Tree := (.leaf [o29x7788, o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0039 : Tree := (.leaf [o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0041 : Tree := (.leaf [o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0042 : Tree := (.leaf [o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0043 : Tree := (.split [o29x7755,o29x1458,o29x1864,o29x1215]
    q29x7f4_part_0039 q29x7f4_part_0040 q29x7f4_part_0041 q29x7f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0044 : Tree := (.leaf [o29x7788,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0045 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0046 : Tree := (.leaf [o29x7755])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0047 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0048 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0049 : Tree := (.split [o29x1551,o29x1864,o29x1456,o29x7694]
    q29x7f4_part_0045 q29x7f4_part_0046 q29x7f4_part_0047 q29x7f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0050 : Tree := (.split [o29x1242, o29x1821, o29x7803,
    o29x1245, o29x7738, o29x1861, o29x7745, o29x7847,
   o29x7661, o29x8150, o29x1748, o29x1214, o29x1262, o29x2197, o29x7766, o29x2396, o29x1399,
   o29x7795, o29x1400, o29x2397, o29x1265, o29x7676, o29x7796, o29x7797, o29x1759, o29x7620,
   o29x7608, o29x7613, o29x8151, o29x7785] q29x7f4_part_0038 q29x7f4_part_0043 q29x7f4_part_0044
    q29x7f4_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0051 : Tree := (.leaf [o29x7595, o29x7568, o29x2193,
    o29x1218])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0052 : Tree := (.leaf [o29x7624,o29x1254,o29x7675,o29x7999])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0053 : Tree := (.leaf [o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0054 : Tree := (.leaf [o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0055 : Tree := (.split [o29x1242, o29x7597, o29x7667,
    o29x7959, o29x7613, o29x1620, o29x8151, o29x8154] q29x7f4_part_0051 q29x7f4_part_0052
    q29x7f4_part_0053 q29x7f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0056 : Tree := (.leaf [o29x1242, o29x7624, o29x1254,
    o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0057 : Tree := (.leaf
    [o29x1688,o29x7624,o29x1254,o29x7761,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0058 : Tree := (.leaf [o29x1688,o29x7761,o29x1969,o29x7794])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0059 : Tree := (.leaf
    [o29x1688,o29x7624,o29x7761,o29x7794,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0060 : Tree := (.split [o29x1643, o29x7597, o29x2292,
    o29x7702, o29x7648, o29x7667, o29x7675, o29x7959,
   o29x7712, o29x1639, o29x1336, o29x8154] q29x7f4_part_0056 q29x7f4_part_0057 q29x7f4_part_0058
    q29x7f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0061 : Tree := (.leaf [o29x1551, o29x1861])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0062 : Tree := (.leaf [o29x7788,o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0063 : Tree := (.leaf [o29x7788,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0064 : Tree := (.leaf [o29x7788,o29x1551])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0065 : Tree := (.split [o29x1821, o29x7844, o29x7761,
    o29x7794, o29x2193, o29x1540, o29x2228, o29x7613,
   o29x8151] q29x7f4_part_0061 q29x7f4_part_0062 q29x7f4_part_0063 q29x7f4_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0066 : Tree := (.leaf [o29x7597, o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0067 : Tree := (.leaf [o29x7597,o29x7730,o29x7959])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0068 : Tree := (.leaf [o29x7766,o29x1540,o29x7802])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0069 : Tree := (.leaf [o29x7893,o29x7730])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0070 : Tree := (.split [o29x7788, o29x1821, o29x1688,
    o29x7756, o29x7761, o29x7794, o29x7667, o29x2228] q29x7f4_part_0066 q29x7f4_part_0067
    q29x7f4_part_0068 q29x7f4_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0071 : Tree := (.split [o29x7803, o29x1245, o29x2123,
    o29x7645, o29x7755, o29x7623, o29x7738, o29x1307,
   o29x7847, o29x7661, o29x1920, o29x1785, o29x7791, o29x1829, o29x2318, o29x7718, o29x1864,
   o29x8153, o29x7602, o29x2197, o29x1399, o29x7795, o29x1400, o29x7716, o29x7676, o29x7797,
   o29x1385, o29x8083, o29x2373, o29x1322, o29x1610, o29x7991, o29x2374, o29x7694, o29x7735]
    q29x7f4_part_0055 q29x7f4_part_0060 q29x7f4_part_0065 q29x7f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0072 : Tree := (.split [o29x1294, o29x7709, o29x1303,
    o29x7588, o29x7627, o29x7589, o29x7590,
    o29x7591, o29x1405, o29x1248, o29x2273, o29x1251, o29x7593, o29x7835, o29x7596, o29x2192,
    o29x2174, o29x7600, o29x1913, o29x7967, o29x7603, o29x7664, o29x7665, o29x8137, o29x7629,
    o29x8144, o29x7604, o29x1272, o29x2223, o29x1763, o29x7609, o29x7961, o29x8145, o29x8146,
    o29x7611, o29x1287, o29x7686, o29x8034, o29x8147, o29x2362, o29x2300, o29x8021, o29x7615,
    o29x2363, o29x1229, o29x1700, o29x1603, o29x8148, o29x1686, o29x8149, o29x2061, o29x7708]
    q29x7f4_part_0016 q29x7f4_part_0037 q29x7f4_part_0050 q29x7f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0073 : Tree := (.leaf [o29x7588, o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0074 : Tree := (.leaf [o29x7714])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0075 : Tree := (.leaf [o29x7588,o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0076 : Tree := (.leaf [o29x7714,o29x2061])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0077 : Tree := (.split [o29x7700, o29x7710, o29x1197,
    o29x1453,
   o29x7565, o29x7569, o29x7712, o29x1603, o29x7719, o29x2195] q29x7f4_part_0073 q29x7f4_part_0074
    q29x7f4_part_0075 q29x7f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0078 : Tree := (.leaf [o29x1197, o29x2195])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0079 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0082 : Tree := (.split [o29x7700, o29x7710, o29x1453,
    o29x7565, o29x7569, o29x1684, o29x8088, o29x7714,
   o29x1472, o29x7707] q29x7f4_part_0078 q29x7f4_part_0079 q29x7f4_part_0080 q29x7f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0083 : Tree := (.leaf [o29x7588, o29x8159, o29x7707])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0084 : Tree := (.leaf [o29x7700,o29x7714,o29x1472])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0085 : Tree := (.leaf [o29x7588,o29x1254,o29x7714,o29x7707])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0086 : Tree := (.leaf [o29x7714])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0087 : Tree := (.split [o29x7710, o29x7627, o29x1688,
    o29x2174, o29x7565, o29x7712, o29x1633, o29x1603,
   o29x2061] q29x7f4_part_0083 q29x7f4_part_0084 q29x7f4_part_0085 q29x7f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0088 : Tree := (.leaf [o29x7565, o29x7707, o29x8160])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0089 : Tree := (.leaf
    [o29x7746,o29x7565,o29x7737,o29x1684,o29x8160])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0090 : Tree := (.leaf [o29x7627,o29x7565,o29x7737])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0091 : Tree := (.leaf
    [o29x7746,o29x7565,o29x7752,o29x7737,o29x1684,o29x2391])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0092 : Tree := (.split [o29x7700, o29x7710, o29x1453,
    o29x7755, o29x8137, o29x8088, o29x7714, o29x1472] q29x7f4_part_0088 q29x7f4_part_0089
    q29x7f4_part_0090 q29x7f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0093 : Tree := (.split [o29x1294, o29x7709,
   o29x7910, o29x7589, o29x2123, o29x7645, o29x7591, o29x7653, o29x7624, o29x1664, o29x1251,
   o29x7681, o29x7956, o29x7561, o29x7753, o29x1502, o29x1471, o29x7661, o29x7747, o29x7662,
   o29x2192, o29x7702, o29x7648, o29x1864, o29x7664, o29x1399, o29x7665, o29x1400, o29x1509,
   o29x1490, o29x7675, o29x1608, o29x1298, o29x1223, o29x7683, o29x1322, o29x8145, o29x7611,
   o29x1635, o29x1431, o29x1432, o29x7615, o29x2389, o29x7626, o29x1440, o29x2184, o29x7713,
   o29x1639, o29x1336, o29x7708, o29x1641] q29x7f4_part_0077 q29x7f4_part_0082 q29x7f4_part_0087
    q29x7f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0094 : Tree := (.leaf [o29x1197, o29x7565, o29x7569,
   o29x7713, o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0095 : Tree := (.leaf [o29x1197,o29x7569,o29x7751,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0096 : Tree := (.leaf
    [o29x1251,o29x7565,o29x7569,o29x7751,o29x2184,o29x7713,o29x7707])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0097 : Tree := (.leaf [o29x7569,o29x7751,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0098 : Tree := (.split [o29x1294,
   o29x7653, o29x7753, o29x7615, o29x1639, o29x7708] q29x7f4_part_0094 q29x7f4_part_0095
    q29x7f4_part_0096 q29x7f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0099 : Tree := (.leaf [o29x1294, o29x1197, o29x7671,
    o29x7569])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0100 : Tree := (.leaf [o29x1479,o29x7671,o29x8163])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0101 : Tree := (.leaf [o29x1294,o29x1479])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0102 : Tree := (.leaf [o29x1294,o29x1479])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0103 : Tree := (.split [o29x7753, o29x7662, o29x1678,
    o29x7751, o29x1331, o29x2119, o29x1639, o29x7708,
   o29x7659] q29x7f4_part_0099 q29x7f4_part_0100 q29x7f4_part_0101 q29x7f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0104 : Tree := (.leaf [o29x7653,
   o29x7615, o29x2184, o29x7713])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0105 : Tree := (.leaf [o29x1678,o29x7713])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0106 : Tree := (.leaf [o29x8137,o29x2391,o29x2184,o29x7713])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0107 : Tree := (.leaf
    [o29x7720,o29x8137,o29x1678,o29x2391,o29x2184])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0108 : Tree := (.split [o29x1294, o29x7755, o29x1251,
    o29x7753, o29x7752, o29x1639, o29x7708] q29x7f4_part_0104 q29x7f4_part_0105 q29x7f4_part_0106
    q29x7f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0109 : Tree := (.leaf [o29x7753,o29x1639,o29x7708])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0110 : Tree := (.leaf [o29x7720,o29x1639])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0111 : Tree := (.leaf
    [o29x7720,o29x7755,o29x1251,o29x2391,o29x7708])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0112 : Tree := (.leaf [o29x7720,o29x1251,o29x2156,o29x2391])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0113 : Tree := (.split
    [o29x1294,o29x1479,o29x1678,o29x7751,o29x7659] q29x7f4_part_0109 q29x7f4_part_0110
    q29x7f4_part_0111 q29x7f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0114 : Tree := (.split [o29x7680, o29x7700, o29x1376,
    o29x7710, o29x7910, o29x7589, o29x2123, o29x1689,
   o29x1453, o29x7591, o29x1688, o29x7624, o29x7681, o29x1501, o29x1666, o29x7561, o29x7746,
   o29x1471, o29x7661, o29x7747, o29x7900, o29x1728, o29x7702, o29x7834, o29x1667, o29x7648,
   o29x1722, o29x1399, o29x1400, o29x1509, o29x7675, o29x7704, o29x1298, o29x7737, o29x1684,
   o29x1419, o29x7683, o29x7611, o29x1432, o29x8088, o29x7626, o29x7714, o29x1673, o29x1438,
   o29x1330, o29x1440, o29x1472, o29x8161, o29x8162, o29x2134, o29x1641] q29x7f4_part_0098
    q29x7f4_part_0103 q29x7f4_part_0108 q29x7f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0115 : Tree := (.leaf [o29x7710, o29x7588, o29x7797,
    o29x1639])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0116 : Tree := (.leaf
    [o29x7710,o29x7910,o29x7683,o29x1633,o29x1635,o29x1639])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0117 : Tree := (.leaf [o29x7588,o29x7794,o29x7797,o29x1639])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0118 : Tree := (.leaf [o29x7710,o29x7752,o29x7794,o29x7683])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0119 : Tree := (.split [o29x7627, o29x7590, o29x7591,
    o29x7653, o29x7624, o29x2273, o29x7753,
   o29x7648, o29x7664, o29x1763, o29x7712, o29x8145, o29x1431, o29x7579, o29x8021, o29x7615,
   o29x2375, o29x1336, o29x2061] q29x7f4_part_0115 q29x7f4_part_0116 q29x7f4_part_0117
    q29x7f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0120 : Tree := (.leaf [o29x7627, o29x7653, o29x7753,
    o29x1763, o29x1633, o29x7615, o29x1639, o29x1336, o29x2061])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0121 : Tree := (.leaf
    [o29x7700,o29x7653,o29x7746,o29x7753,o29x1744,o29x7900,o29x7834,o29x1639,o29x1641])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0122 : Tree := (.leaf
    [o29x7627,o29x7893,o29x7756,o29x7653,o29x7753,o29x7873,o29x1763,o29x2375,o29x7978])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0123 : Tree := (.leaf
    [o29x7720,o29x7893,o29x7756,o29x1744,o29x7978])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0124 : Tree := (.split [o29x7710, o29x7910, o29x7591,
    o29x7624, o29x1501, o29x1471, o29x7661, o29x7752,
   o29x7648, o29x7664, o29x7675, o29x2353, o29x7737, o29x7683, o29x7626, o29x7735] q29x7f4_part_0120
    q29x7f4_part_0121 q29x7f4_part_0122 q29x7f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0125 : Tree := (.leaf [o29x7648, o29x1969, o29x7615,
   o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0126 : Tree := (.leaf [o29x7720,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0127 : Tree := (.leaf [o29x1821])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0128 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0129 : Tree := (.split [o29x7788, o29x7893, o29x7590,
    o29x7756, o29x7653, o29x2273, o29x7752, o29x7794,
   o29x1763, o29x7997, o29x8145, o29x7818, o29x8021] q29x7f4_part_0125 q29x7f4_part_0126
    q29x7f4_part_0127 q29x7f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0130 : Tree := (.leaf [o29x7624,o29x1763])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0131 : Tree := (.leaf [o29x7624])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0132 : Tree := (.leaf [o29x1763])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0133 : Tree := (.leaf [o29x2110,o29x7626])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0134 : Tree := (.split [o29x7720,o29x7788,o29x2353]
    q29x7f4_part_0130 q29x7f4_part_0131 q29x7f4_part_0132 q29x7f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0135 : Tree := (.split [o29x1294, o29x7709, o29x1245,
    o29x2123, o29x7645, o29x1688, o29x7755, o29x1405,
   o29x7633, o29x8042, o29x7681, o29x1920, o29x7791, o29x7989, o29x7761, o29x1829, o29x7702,
   o29x1667, o29x1359, o29x1864, o29x1399, o29x1400, o29x8137, o29x7730, o29x7838, o29x1322,
   o29x7611, o29x2305, o29x8088, o29x7909, o29x2391, o29x7714, o29x7580, o29x8136, o29x8164,
   o29x7708] q29x7f4_part_0119 q29x7f4_part_0124 q29x7f4_part_0129 q29x7f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0136 : Tree := (.leaf [o29x1245,
   o29x7661, o29x8161, o29x7708, o29x1641])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0137 : Tree := (.leaf
    [o29x7756,o29x7661,o29x1479,o29x1678,o29x1684,o29x1641])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0138 : Tree := (.leaf [o29x7709,o29x1245,o29x7756,o29x7661])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0139 : Tree := (.leaf
    [o29x1245,o29x2125,o29x7756,o29x1479,o29x1678])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0140 : Tree := (.split [o29x1294, o29x7645, o29x1453,
    o29x7591, o29x1744, o29x7762, o29x1399,
   o29x1400, o29x7675, o29x7626, o29x7580, o29x2184, o29x8005, o29x7978] q29x7f4_part_0136
    q29x7f4_part_0137 q29x7f4_part_0138 q29x7f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0141 : Tree := (.leaf [o29x7580, o29x8005, o29x1641])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0142 : Tree := (.leaf [o29x7808,o29x1641,o29x7659])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0143 : Tree := (.leaf
    [o29x1245,o29x2125,o29x7808,o29x7580,o29x7980])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0144 : Tree := (.leaf
    [o29x1245,o29x2124,o29x2125,o29x7808,o29x2345,o29x7580])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0145 : Tree := (.split [o29x1294, o29x1689, o29x1453,
    o29x7591, o29x1988, o29x2156, o29x1479, o29x7762,
   o29x7873, o29x1399, o29x7675, o29x1678, o29x1684, o29x7626, o29x8091, o29x7978] q29x7f4_part_0141
    q29x7f4_part_0142 q29x7f4_part_0143 q29x7f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0146 : Tree := (.leaf [o29x7709])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0147 : Tree := (.leaf [o29x2156,o29x1678,o29x7980])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0148 : Tree := (.leaf [o29x7709,o29x2124,o29x2110])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0149 : Tree := (.leaf [o29x2124,o29x2110,o29x2345,o29x1678])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0150 : Tree := (.split [o29x1294, o29x1245, o29x2125,
    o29x7645, o29x7756, o29x1479, o29x8098, o29x7989,
   o29x7762, o29x7626, o29x7580] q29x7f4_part_0146 q29x7f4_part_0147 q29x7f4_part_0148
    q29x7f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0151 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0152 : Tree := (.leaf [o29x1294])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0153 : Tree := (.leaf [o29x8167])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0154 : Tree := (.leaf [o29x8167])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0155 : Tree := (.split [o29x1245, o29x2124, o29x2125,
    o29x1689, o29x7756, o29x1735, o29x2156, o29x1744,
   o29x8098, o29x7762, o29x7808, o29x2345, o29x1678, o29x7580, o29x8135, o29x8166] q29x7f4_part_0151
    q29x7f4_part_0152 q29x7f4_part_0153 q29x7f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0156 : Tree := (.split [o29x7720, o29x7680, o29x7893,
    o29x7910, o29x7589, o29x1688, o29x7755, o29x1978,
   o29x7624, o29x1251, o29x7681, o29x1471, o29x7747, o29x1728, o29x7702, o29x1667, o29x7752,
   o29x7648, o29x1864, o29x2091, o29x2352, o29x8163, o29x1722, o29x1509, o29x8137, o29x2353,
   o29x1833, o29x1298, o29x7737, o29x8115, o29x7990, o29x8088, o29x2391, o29x8165, o29x8162,
   o29x7736] q29x7f4_part_0140 q29x7f4_part_0145 q29x7f4_part_0150 q29x7f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0157 : Tree := (.split [o29x1485, o29x7643, o29x7673,
    o29x7623, o29x8155, o29x2122, o29x1643, o29x1720,
   o29x7593, o29x7835, o29x1307, o29x7597, o29x1645, o29x2292, o29x7563, o29x7701, o29x1716,
   o29x2318, o29x7718, o29x1211, o29x8092, o29x2197, o29x7795, o29x7667, o29x7638, o29x8140,
   o29x8156, o29x7716, o29x1916, o29x1723, o29x7629, o29x8157, o29x8158, o29x1818, o29x2223,
   o29x8089, o29x7705, o29x8146, o29x2382, o29x2362, o29x7991, o29x1227, o29x1695, o29x8070,
   o29x2386, o29x8097, o29x1686, o29x2387, o29x2371, o29x2367] q29x7f4_part_0093 q29x7f4_part_0114
    q29x7f4_part_0135 q29x7f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0158 : Tree := (.leaf [o29x7992])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0159 : Tree := (.leaf [o29x7745])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0160 : Tree := (.leaf [o29x7992])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0161 : Tree := (.leaf [o29x7745])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0162 : Tree := (.split [o29x1405, o29x7824] q29x7f4_part_0158
    q29x7f4_part_0159 q29x7f4_part_0160 q29x7f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0163 : Tree := (.leaf [o29x7589,o29x1405,o29x7745])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0164 : Tree := (.leaf [o29x1405])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0165 : Tree := (.leaf [o29x1405])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0166 : Tree := (.leaf [o29x1818])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0167 : Tree := (.leaf [o29x1405])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0168 : Tree := (.split [o29x7824,o29x2113] q29x7f4_part_0164
    q29x7f4_part_0165 q29x7f4_part_0166 q29x7f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0169 : Tree := (.leaf [o29x7824])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0170 : Tree := (.leaf [o29x1276])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0171 : Tree := (.leaf [o29x7874])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0172 : Tree := (.leaf [o29x7874])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0173 : Tree := (.split [o29x1405,o29x2113] q29x7f4_part_0169
    q29x7f4_part_0170 q29x7f4_part_0171 q29x7f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0174 : Tree := (.split [o29x1294, o29x1303, o29x1551,
    o29x2273,
   o29x2197, o29x7766, o29x7665, o29x7897, o29x1400, o29x7668, o29x7716, o29x7943, o29x2362]
    q29x7f4_part_0162 q29x7f4_part_0163 q29x7f4_part_0168 q29x7f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0175 : Tree := (.leaf [o29x7578])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0176 : Tree := (.leaf [o29x1741])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0177 : Tree := (.leaf [o29x1741])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0178 : Tree := (.leaf [o29x1741])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0179 : Tree := (.split [o29x1294, o29x1303, o29x1551,
   o29x7766, o29x1276] q29x7f4_part_0175 q29x7f4_part_0176 q29x7f4_part_0177 q29x7f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0180 : Tree := (.leaf [o29x7766, o29x7667, o29x1540,
    o29x2228, o29x2362, o29x7802])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0181 : Tree := (.leaf [o29x7893,o29x2292,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0182 : Tree := (.leaf [o29x1551,o29x7766])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0183 : Tree := (.leaf
    [o29x7893,o29x1859,o29x7757,o29x7766,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0184 : Tree := (.split [o29x1294, o29x1303, o29x1688,
    o29x7623, o29x1741, o29x7629, o29x8171, o29x8021] q29x7f4_part_0180 q29x7f4_part_0181
    q29x7f4_part_0182 q29x7f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0185 : Tree := (.leaf [o29x8171])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0186 : Tree := (.leaf [o29x8171])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0187 : Tree := (.leaf [o29x7874])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0188 : Tree := (.leaf [o29x7874])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0189 : Tree := (.split
    [o29x1294,o29x1303,o29x1551,o29x1741,o29x7766] q29x7f4_part_0185 q29x7f4_part_0186
    q29x7f4_part_0187 q29x7f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0190 : Tree := (.leaf [o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0191 : Tree := (.leaf [o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0192 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0193 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0194 : Tree := (.split [o29x1294, o29x1551, o29x1688,
    o29x1741, o29x7652, o29x7766, o29x8156, o29x8171] q29x7f4_part_0190 q29x7f4_part_0191
    q29x7f4_part_0192 q29x7f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0195 : Tree := (.split [o29x1405, o29x1861, o29x2273,
    o29x7681, o29x1829, o29x1716, o29x7927, o29x1359,
   o29x7764, o29x7726, o29x2197, o29x7727, o29x1400, o29x7668, o29x7716, o29x7770, o29x1268,
   o29x1385, o29x1759, o29x7798, o29x7961, o29x2148, o29x8170, o29x2160, o29x7612, o29x7580,
   o29x1673, o29x8167, o29x7968, o29x2150, o29x8030] q29x7f4_part_0179 q29x7f4_part_0184
    q29x7f4_part_0189 q29x7f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0196 : Tree := (.leaf [o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0197 : Tree := (.leaf [o29x1303])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0198 : Tree := (.leaf [o29x7754])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0199 : Tree := (.leaf [o29x7754])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0200 : Tree := (.split [o29x1262, o29x7918, o29x7716,
    o29x8065] q29x7f4_part_0196 q29x7f4_part_0197 q29x7f4_part_0198 q29x7f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0201 : Tree := (.leaf [o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0202 : Tree := (.leaf [o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0205 : Tree := (.split [o29x7754] q29x7f4_part_0201
    q29x7f4_part_0202 q29x7f4_part_0203 q29x7f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0206 : Tree := (.leaf [o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0208 : Tree := (.leaf [o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0210 : Tree := (.split [o29x7754] q29x7f4_part_0206
    q29x7f4_part_0207 q29x7f4_part_0208 q29x7f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0212 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0213 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0214 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0215 : Tree := (.split [o29x7754] q29x7f4_part_0211
    q29x7f4_part_0212 q29x7f4_part_0213 q29x7f4_part_0214)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0216 : Tree := (.split [o29x1294, o29x1551, o29x2273,
    o29x1741, o29x7753, o29x7793, o29x1387, o29x2197,
   o29x7766, o29x2113, o29x1400, o29x7668, o29x1759, o29x7874, o29x7943, o29x1818, o29x2016,
   o29x1765, o29x7612, o29x1797] q29x7f4_part_0200 q29x7f4_part_0205 q29x7f4_part_0210
    q29x7f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0217 : Tree := (.leaf [o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0218 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0219 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0220 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0221 : Tree := (.split [o29x2197, o29x1400] q29x7f4_part_0217
    q29x7f4_part_0218 q29x7f4_part_0219 q29x7f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0222 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0223 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0224 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0225 : Tree := (.split [o29x1294, o29x7754, o29x1551,
    o29x7757, o29x7758, o29x1741, o29x7766, o29x2113,
   o29x7668, o29x7874, o29x7943, o29x1818, o29x7612] q29x7f4_part_0221 q29x7f4_part_0222
    q29x7f4_part_0223 q29x7f4_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0226 : Tree := (.split [o29x7788, o29x7709, o29x1821,
    o29x7803, o29x1245, o29x7643, o29x7645, o29x7590,
   o29x7591, o29x7756, o29x1778, o29x1248, o29x7594, o29x7847, o29x7836, o29x1913, o29x1969,
   o29x2212, o29x7970, o29x8153, o29x2095, o29x7794, o29x2396, o29x7795, o29x2397, o29x8138,
   o29x7796, o29x7797, o29x2014, o29x1269, o29x7751, o29x8069, o29x2223, o29x1763, o29x8168,
   o29x2099, o29x7773, o29x7800, o29x7774, o29x8063, o29x7610, o29x8034, o29x1700, o29x8169,
   o29x8070, o29x7719, o29x2374, o29x8068] q29x7f4_part_0174 q29x7f4_part_0195 q29x7f4_part_0216
    q29x7f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0227 : Tree := (.leaf [o29x2223,
   o29x8021])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0228 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0229 : Tree := (.leaf [o29x1859,o29x1735,o29x1742,o29x2223])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0230 : Tree := (.leaf [o29x1964])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0231 : Tree := (.split [o29x1294, o29x1485, o29x1248,
   o29x2292, o29x1399, o29x1400, o29x7667, o29x7629, o29x7730, o29x7689] q29x7f4_part_0227
    q29x7f4_part_0228 q29x7f4_part_0229 q29x7f4_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0234 : Tree := (.leaf [o29x2048])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0235 : Tree := (.leaf [o29x2048])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0236 : Tree := (.split
    [o29x7720,o29x7680,o29x7667,o29x7629,o29x7730,o29x7689] q29x7f4_part_0232 q29x7f4_part_0233
    q29x7f4_part_0234 q29x7f4_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0237 : Tree := (.leaf [o29x1303, o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0238 : Tree := (.leaf [o29x1485,o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0239 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0240 : Tree := (.leaf [o29x1820,o29x1630])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0241 : Tree := (.split [o29x1964, o29x1859, o29x7590,
    o29x7591, o29x7757, o29x1735, o29x2273, o29x7594,
   o29x1742, o29x7747, o29x1399, o29x1400, o29x2015, o29x1629, o29x8116, o29x7610, o29x7775]
    q29x7f4_part_0237 q29x7f4_part_0238 q29x7f4_part_0239 q29x7f4_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0242 : Tree := (.leaf [o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0243 : Tree := (.leaf [o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0244 : Tree := (.leaf [o29x1820,o29x7590,o29x1781])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0245 : Tree := (.leaf [o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0246 : Tree := (.split [o29x1485, o29x1964, o29x7757,
    o29x7850, o29x1972, o29x1501, o29x7747, o29x8098,
   o29x7668, o29x2015, o29x1629, o29x8116, o29x2048, o29x8089, o29x7942, o29x7689, o29x7660]
    q29x7f4_part_0242 q29x7f4_part_0243 q29x7f4_part_0244 q29x7f4_part_0245)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0247 : Tree := (.split [o29x7788, o29x7709, o29x1821,
    o29x7803, o29x1245, o29x7643, o29x7645, o29x2110,
   o29x1688, o29x7623, o29x1307, o29x7752, o29x7718, o29x7987, o29x7813, o29x2135, o29x7983,
   o29x8153, o29x7652, o29x2197, o29x7638, o29x8140, o29x8174, o29x7995, o29x8175, o29x2299,
   o29x7991, o29x7580, o29x1695, o29x8070, o29x7649] q29x7f4_part_0231 q29x7f4_part_0236
    q29x7f4_part_0241 q29x7f4_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0248 : Tree := (.leaf [o29x7788,
   o29x7709])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0249 : Tree := (.leaf [o29x1972,o29x7597,o29x2318,o29x1678])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0250 : Tree := (.leaf [o29x7788,o29x7709,o29x1972])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0251 : Tree := (.leaf [o29x1972,o29x1678])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0252 : Tree := (.split [o29x1245, o29x2345, o29x7716,
    o29x7580] q29x7f4_part_0248 q29x7f4_part_0249 q29x7f4_part_0250 q29x7f4_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0253 : Tree := (.leaf [o29x7597, o29x2318,
   o29x8166])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0254 : Tree := (.leaf [o29x7597,o29x7808,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0255 : Tree := (.leaf [o29x1874,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0256 : Tree := (.leaf [o29x1874,o29x7988,o29x8166])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0257 : Tree := (.split [o29x1245, o29x1972, o29x2345,
    o29x1927, o29x7716, o29x1678] q29x7f4_part_0253 q29x7f4_part_0254 q29x7f4_part_0255
    q29x7f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0258 : Tree := (.leaf [o29x7788,o29x7709])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0259 : Tree := (.leaf [o29x1874,o29x1678,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0260 : Tree := (.leaf [o29x7788,o29x7709])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0261 : Tree := (.leaf [o29x1820,o29x1874,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0262 : Tree := (.split
    [o29x1245,o29x1972,o29x2345,o29x2048,o29x7942,o29x7649] q29x7f4_part_0258 q29x7f4_part_0259
    q29x7f4_part_0260 q29x7f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0263 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0264 : Tree := (.leaf [o29x7974,o29x7648,o29x7904,o29x8166])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0265 : Tree := (.leaf [o29x1245,o29x7942])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0266 : Tree := (.leaf [o29x1820,o29x7974,o29x7816,o29x7942])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0267 : Tree := (.split [o29x7910, o29x1643, o29x1874,
    o29x1927, o29x1678, o29x1897, o29x2048, o29x7988] q29x7f4_part_0263 q29x7f4_part_0264
    q29x7f4_part_0265 q29x7f4_part_0266)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0268 : Tree := (.split [o29x7720, o29x1485, o29x7680,
    o29x2124, o29x2125, o29x7643, o29x2110, o29x1688,
   o29x7673, o29x7623, o29x1735, o29x1720, o29x7847, o29x2292, o29x8098, o29x2145, o29x7762,
   o29x7752, o29x7718, o29x2091, o29x2352, o29x1509, o29x7728, o29x7638, o29x8140, o29x1933,
   o29x1723, o29x8116, o29x7991, o29x7689, o29x1695, o29x8070, o29x7690, o29x7660, o29x8091,
   o29x2387, o29x2393] q29x7f4_part_0252 q29x7f4_part_0257 q29x7f4_part_0262 q29x7f4_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0269 : Tree := (.leaf [o29x1294, o29x7652, o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0270 : Tree := (.leaf
    [o29x7594,o29x1307,o29x7652,o29x2197,o29x1400,o29x1630])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0271 : Tree := (.leaf [o29x1294,o29x7754])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0272 : Tree := (.leaf [o29x1737,o29x1874,o29x7793])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0273 : Tree := (.split [o29x7803, o29x7645, o29x7591,
    o29x1248, o29x1269, o29x7610, o29x7840,
   o29x1799, o29x7580] q29x7f4_part_0269 q29x7f4_part_0270 q29x7f4_part_0271 q29x7f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0275 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0277 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0278 : Tree := (.split [o29x1702, o29x7645, o29x1737,
    o29x1874, o29x7718, o29x7793, o29x1509, o29x1888,
   o29x7995, o29x7840, o29x7962] q29x7f4_part_0274 q29x7f4_part_0275 q29x7f4_part_0276
    q29x7f4_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0279 : Tree := (.leaf [o29x1294,o29x7754,o29x7803])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0280 : Tree := (.leaf [o29x7645, o29x7718, o29x7995])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0281 : Tree := (.leaf [o29x7645,o29x7816,o29x7711,o29x7995])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0282 : Tree := (.leaf [o29x1294,o29x7754])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0283 : Tree := (.leaf [o29x1748,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0284 : Tree := (.split [o29x1702, o29x7806, o29x1737,
    o29x2092, o29x1874, o29x7793, o29x7765, o29x1888,
   o29x7840, o29x7962] q29x7f4_part_0280 q29x7f4_part_0281 q29x7f4_part_0282 q29x7f4_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0285 : Tree := (.split [o29x7788, o29x1820, o29x7709,
    o29x1821, o29x1245, o29x1859, o29x7643, o29x2110,
   o29x7757, o29x7850, o29x1781, o29x7847, o29x1742, o29x7747, o29x1788, o29x7752, o29x1832,
   o29x2112, o29x7813, o29x2015, o29x1838, o29x7943, o29x7674, o29x2320, o29x2116, o29x1769,
   o29x1942, o29x7773, o29x7985, o29x7775, o29x7820, o29x7968, o29x8070, o29x7866, o29x2150,
   o29x2104] q29x7f4_part_0273 q29x7f4_part_0278 q29x7f4_part_0279 q29x7f4_part_0284)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0286 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0287 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0288 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0289 : Tree := (.leaf [o29x1927,o29x1693])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0290 : Tree := (.split [o29x7720, o29x7788, o29x7680,
    o29x1702, o29x1742, o29x7711, o29x7988, o29x7991] q29x7f4_part_0286 q29x7f4_part_0287
    q29x7f4_part_0288 q29x7f4_part_0289)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0291 : Tree := (.leaf [o29x7910])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0292 : Tree := (.leaf [o29x7910,o29x7974])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0294 : Tree := (.leaf [o29x7910,o29x7974])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0295 : Tree := (.split [o29x7720, o29x1485, o29x7680,
    o29x7673, o29x1927, o29x1693, o29x1678, o29x1897,
   o29x7988, o29x7689] q29x7f4_part_0291 q29x7f4_part_0292 q29x7f4_part_0293 q29x7f4_part_0294)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0296 : Tree := (.leaf [o29x7709, o29x1245, o29x7711])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0297 : Tree := (.leaf [o29x7680,o29x1897,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0298 : Tree := (.leaf [o29x7709,o29x2092])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0299 : Tree := (.leaf [o29x7680,o29x7806,o29x2092,o29x1897])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0300 : Tree := (.split [o29x7720, o29x7788, o29x1702,
    o29x7643, o29x1739, o29x1742, o29x1788, o29x7816,
   o29x1726, o29x2215] q29x7f4_part_0296 q29x7f4_part_0297 q29x7f4_part_0298 q29x7f4_part_0299)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0301 : Tree := (.leaf [o29x1485])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0302 : Tree := (.leaf [o29x1485,o29x7910])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0303 : Tree := (.leaf [o29x1869])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0304 : Tree := (.leaf [o29x1485,o29x1869])
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0305 : Tree := (.split [o29x7720, o29x7680, o29x7809,
    o29x1739, o29x1742, o29x7793, o29x1693, o29x1883,
   o29x1678, o29x1897, o29x7971, o29x7904, o29x7988, o29x7991, o29x7966] q29x7f4_part_0301
    q29x7f4_part_0302 q29x7f4_part_0303 q29x7f4_part_0304)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0306 : Tree := (.split [o29x1820, o29x2124, o29x2125,
    o29x1859, o29x2110, o29x7623, o29x7757, o29x7850,
   o29x1737, o29x1664, o29x7851, o29x7847, o29x1874, o29x7747, o29x7853, o29x2145, o29x7762,
   o29x2345, o29x7752, o29x2093, o29x7987, o29x2146, o29x2112, o29x7813, o29x2094, o29x2135,
   o29x7983, o29x7967, o29x2005, o29x1509, o29x2378, o29x7860, o29x2015, o29x1629, o29x1888,
   o29x1651, o29x1630, o29x1942, o29x7982, o29x8087, o29x2118, o29x7840, o29x7882, o29x7942,
   o29x7962, o29x7963, o29x8148, o29x2104, o29x7955, o29x8128, o29x7744, o29x7823] q29x7f4_part_0290
    q29x7f4_part_0295 q29x7f4_part_0300 q29x7f4_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0307 : Tree := (.split [o29x7893, o29x2123, o29x7755,
    o29x7756, o29x1778, o29x7681, o29x1974, o29x1741,
   o29x1920, o29x1744, o29x7989, o29x7761, o29x1716, o29x1667, o29x1359, o29x7600, o29x1697,
   o29x1913, o29x1864, o29x7957, o29x8134, o29x7984, o29x7726, o29x7794, o29x7603, o29x2113,
   o29x7857, o29x8137, o29x8007, o29x8156, o29x2114, o29x8172, o29x2379, o29x1385, o29x7605,
   o29x1298, o29x7883, o29x1280, o29x2291, o29x8173, o29x7961, o29x8145, o29x7818, o29x2117,
   o29x2148, o29x8016, o29x7906, o29x8088, o29x7909, o29x2391, o29x8167, o29x8169, o29x2119,
   o29x7986, o29x8139, o29x8097, o29x2370, o29x8136, o29x7697, o29x2121, o29x7978, o29x2411]
    q29x7f4_part_0247 q29x7f4_part_0268 q29x7f4_part_0285 q29x7f4_part_0306)
/-- Generated certificate helper. -/
noncomputable def q29x7f4_part_0308 : Tree := (.split [] q29x7f4_part_0072 q29x7f4_part_0157
    q29x7f4_part_0226 q29x7f4_part_0307)

/-- Generated certificate tree. -/
noncomputable def q29x7f4 : Tree := q29x7f4_part_0308
theorem okq29x7f4 : (covered 29 dirs29 (3, 3, 5) (0, 0, 1) (1, 1, 0) q29x7f4 |||
  (sunMask% [
      "1803z22/200c000018z42/1z58/58z48/202002z391/4z41/82z147/4004z11/2z49/800002z24",
      "/90040200008z20/8z434/8z86/12z222/8004z22/2z23/2z68/106c8c00000002004z27/81808",
      "000101001z548/1z36/2z23/11z67/e02z22/180004101008z321/80014z57/4z40/8011600000",
      "000081z43/b00000000c008z254/8012008024400011z40/800000002z44/8224400000001022z",
      "26/44z11/1000000004z590/94z10/88z39/400800005z10/140000844000004000000200004z1",
      "1/21z66/4z20/8z307/1400208z14/3023040000000811820003z34/2z11/20001z256/1z84/14",
      "02408z14/281706000000040b02000000001c18z28/606000060c20c008z10/4z571/8z91/1800",
      "012z30/9000024z56/4z251/10000a00001400005z55/8z368/20000400201z41/8z785/100402",
      "1z24/84z83/20108z22/42z40/8z77/8z69/100002z18/4z67/8z16/201004z15/20884z40/1z1",
      "1/4z12/1z254/80004z10/2z92/10408840000002004z27/84z588/a0081z14/40102000000000",
      "81z41/8z17/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
