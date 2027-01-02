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


/-- Subdivision tree `q29x7f3` for the tripleq29x7face3 case. -/
noncomputable def q29x7f3Part0000 : Tree := (.leaf [o29x7656])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0001 : Tree := (.leaf [o29x1197,o29x2110,o29x7656])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0002 : Tree := (.leaf [o29x2156,o29x7656])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0003 : Tree := (.leaf [o29x2156])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0004 : Tree := (.split [o29x7661, o29x1400, o29x7716]
    q29x7f3Part0000 q29x7f3Part0001 q29x7f3Part0002 q29x7f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0005 : Tree := (.leaf [o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0006 : Tree := (.leaf [o29x1380,o29x1673])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0007 : Tree := (.leaf [o29x1380,o29x2452])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0008 : Tree := (.leaf [o29x1859,o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0009 : Tree := (.split
    [o29x1197,o29x2110,o29x7661,o29x7656,o29x8091] q29x7f3Part0005 q29x7f3Part0006
    q29x7f3Part0007 q29x7f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0011 : Tree := (.leaf [o29x1380])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0012 : Tree := (.leaf [o29x1877])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0014 : Tree := (.split
    [o29x1859,o29x2110,o29x2092,o29x1866,o29x7860] q29x7f3Part0010 q29x7f3Part0011
    q29x7f3Part0012 q29x7f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0015 : Tree := (.leaf [o29x7661])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0016 : Tree := (.leaf [o29x7661,o29x7860,o29x2452])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0017 : Tree := (.leaf [o29x1859,o29x7860])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0018 : Tree := (.leaf [o29x7860,o29x2452])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0019 : Tree := (.split [o29x2156,o29x7716,o29x8091]
    q29x7f3Part0015 q29x7f3Part0016 q29x7f3Part0017 q29x7f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0020 : Tree := (.split [o29x1485,
    o29x7680, o29x1376, o29x7910, o29x7589, o29x7880, o29x7591, o29x1688, o29x7673, o29x7738,
    o29x7745, o29x7681, o29x1720, o29x1254, o29x1645, o29x7747, o29x1728, o29x7752, o29x2197,
    o29x1399, o29x7727, o29x7667, o29x7675, o29x1298, o29x8069, o29x8089, o29x7683, o29x1432,
    o29x8090] q29x7f3Part0004 q29x7f3Part0009 q29x7f3Part0014 q29x7f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0021 : Tree := (.leaf [o29x1688,
   o29x7738, o29x7717])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0022 : Tree := (.leaf [o29x7717])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0023 : Tree := (.leaf [o29x1688,o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0024 : Tree := (.leaf [o29x1688,o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0025 : Tree := (.split [o29x7680, o29x1197, o29x7591,
    o29x1720, o29x7752] q29x7f3Part0021 q29x7f3Part0022 q29x7f3Part0023 q29x7f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0026 : Tree := (.leaf [o29x7680, o29x7591, o29x1351,
    o29x7747,
   o29x7717])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0027 : Tree := (.leaf [o29x7680,o29x1351,o29x7717])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0028 : Tree := (.leaf [o29x7752,o29x8093])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0029 : Tree := (.leaf [o29x7680,o29x7591,o29x7747,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0030 : Tree := (.split [o29x1197, o29x1356, o29x8092,
    o29x1331] q29x7f3Part0026 q29x7f3Part0027 q29x7f3Part0028 q29x7f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0031 : Tree := (.leaf [o29x7680, o29x1688,
   o29x7747])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0032 : Tree := (.leaf [o29x7889])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0033 : Tree := (.leaf [o29x1859,o29x1688,o29x1720])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0034 : Tree := (.leaf [o29x1859,o29x1688,o29x1720,o29x1298])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0035 : Tree := (.split [o29x1197, o29x2092, o29x7752,
    o29x7957, o29x8092, o29x8093] q29x7f3Part0031 q29x7f3Part0032 q29x7f3Part0033
    q29x7f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0036 : Tree := (.leaf [o29x7591])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0037 : Tree := (.leaf [o29x7591])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0038 : Tree := (.leaf [o29x7591])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0039 : Tree := (.leaf [o29x7591])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0040 : Tree := (.split [o29x7680, o29x1859, o29x1688,
    o29x7673, o29x7738, o29x7745, o29x1720, o29x7752,
   o29x8094] q29x7f3Part0036 q29x7f3Part0037 q29x7f3Part0038 q29x7f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0041 : Tree := (.split [o29x7720, o29x1702, o29x7910,
    o29x7589, o29x2110, o29x1254, o29x1355, o29x1645,
   o29x1412, o29x1361, o29x2396, o29x7727, o29x1218, o29x2397, o29x1380, o29x1434, o29x7656,
   o29x8091] q29x7f3Part0025 q29x7f3Part0030 q29x7f3Part0035 q29x7f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0042 : Tree := (.leaf [o29x7591, o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0043 : Tree := (.leaf [o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0044 : Tree := (.leaf [o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0045 : Tree := (.leaf [o29x7591,o29x1988,o29x7738])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0046 : Tree := (.split [o29x7680, o29x1355, o29x1645,
    o29x1412, o29x1218,
   o29x1298] q29x7f3Part0042 q29x7f3Part0043 q29x7f3Part0044 q29x7f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0047 : Tree := (.leaf [o29x7680,
   o29x1298])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0048 : Tree := (.leaf [o29x1197,o29x1645,o29x2427,o29x2332])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0049 : Tree := (.leaf [o29x7680,o29x2427,o29x2332])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0050 : Tree := (.leaf [o29x7680,o29x7816,o29x1298])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0051 : Tree := (.split [o29x1355, o29x1412, o29x1211,
    o29x7957, o29x1361, o29x1218, o29x1888] q29x7f3Part0047 q29x7f3Part0048 q29x7f3Part0049
    q29x7f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0052 : Tree := (.leaf [o29x7847, o29x1211,
   o29x8090])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0053 : Tree := (.leaf [o29x8090,o29x2332])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0055 : Tree := (.leaf [o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0056 : Tree := (.split [o29x7680, o29x1988, o29x1355,
    o29x7816, o29x7988, o29x2023] q29x7f3Part0052 q29x7f3Part0053 q29x7f3Part0054
    q29x7f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0057 : Tree := (.leaf [o29x1355])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0058 : Tree := (.leaf [o29x1355,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0059 : Tree := (.leaf
    [o29x1355,o29x7847,o29x7816,o29x7882,o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0060 : Tree := (.leaf [o29x7847,o29x7816,o29x7882,o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0061 : Tree := (.split
    [o29x7680,o29x1988,o29x1211,o29x7667,o29x1298] q29x7f3Part0057 q29x7f3Part0058
    q29x7f3Part0059 q29x7f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0062 : Tree := (.split [o29x7720, o29x1485, o29x7893,
    o29x7910, o29x1859, o29x7589, o29x2110, o29x1688,
   o29x7673, o29x7623, o29x2092, o29x1720, o29x7845, o29x1866, o29x7752, o29x1877, o29x8095,
   o29x7860, o29x8096, o29x2307] q29x7f3Part0046 q29x7f3Part0051 q29x7f3Part0056
    q29x7f3Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0063 : Tree := (.leaf [o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0064 : Tree := (.leaf [o29x1859,o29x7716])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0065 : Tree := (.leaf [o29x1859])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0066 : Tree := (.leaf [o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0067 : Tree := (.split [o29x7643, o29x7591, o29x1988,
    o29x2197, o29x7704] q29x7f3Part0063 q29x7f3Part0064 q29x7f3Part0065 q29x7f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0068 : Tree := (.leaf [o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0070 : Tree := (.leaf [o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0071 : Tree := (.leaf [o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0072 : Tree := (.split
    [o29x1859,o29x7591,o29x7738,o29x1866,o29x1877,o29x2197,o29x8090] q29x7f3Part0068
    q29x7f3Part0069 q29x7f3Part0070 q29x7f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0073 : Tree := (.leaf [o29x7573,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0074 : Tree := (.leaf [o29x7573,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0075 : Tree := (.leaf [o29x7573,o29x7882,o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0076 : Tree := (.leaf [o29x7573,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0077 : Tree := (.split [o29x1859,o29x1988,o29x2307]
    q29x7f3Part0073 q29x7f3Part0074 q29x7f3Part0075 q29x7f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0078 : Tree := (.leaf [o29x1245,o29x8098])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0079 : Tree := (.leaf [o29x1859,o29x7643])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0080 : Tree := (.leaf [o29x1859,o29x1931])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0081 : Tree := (.leaf [o29x7643,o29x1972])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0082 : Tree := (.split
    [o29x1988,o29x1864,o29x2197,o29x7573,o29x7882] q29x7f3Part0078 q29x7f3Part0079
    q29x7f3Part0080 q29x7f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0083 : Tree := (.split [o29x7720, o29x1485, o29x7680,
    o29x7893, o29x7910, o29x7589, o29x7880, o29x1688,
   o29x7673, o29x7623, o29x1720, o29x2156, o29x7752, o29x1211, o29x7667, o29x7860, o29x1298,
   o29x8097, o29x2452, o29x8091] q29x7f3Part0067 q29x7f3Part0072 q29x7f3Part0077
    q29x7f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0084 : Tree := (.split [o29x1486, o29x7700, o29x7710,
    o29x1689, o29x1453, o29x7624, o29x1643,
    o29x1501, o29x1666, o29x7746, o29x7743, o29x7597, o29x1471, o29x2292, o29x1479, o29x1687,
    o29x7702, o29x7834, o29x7599, o29x1360, o29x1697, o29x7725, o29x7648, o29x7987, o29x8079,
    o29x2112, o29x2135, o29x1668, o29x7726, o29x1722, o29x1462, o29x1693, o29x7729, o29x2114,
    o29x1678, o29x1723, o29x2378, o29x8080, o29x8081, o29x8082, o29x7737, o29x7904, o29x7750,
    o29x2138, o29x7731, o29x1419, o29x8083, o29x8084, o29x8085, o29x8086, o29x2297, o29x8087,
    o29x7654, o29x7991, o29x2300, o29x8088, o29x2389, o29x1436, o29x2301] q29x7f3Part0020
    q29x7f3Part0041 q29x7f3Part0062 q29x7f3Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0085 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0086 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0087 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0088 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0089 : Tree := (.split [o29x1486, o29x1197, o29x1254,
    o29x7597,
   o29x1471, o29x1356, o29x2292, o29x1512, o29x1697, o29x7987, o29x8079, o29x2112, o29x1680,
   o29x1462, o29x1218, o29x7729, o29x1380, o29x7904, o29x7731, o29x7656, o29x1436, o29x1695,
   o29x2119, o29x1441] q29x7f3Part0085 q29x7f3Part0086 q29x7f3Part0087 q29x7f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0090 : Tree := (.leaf [o29x1579,o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0091 : Tree := (.leaf [o29x1579, o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0092 : Tree := (.leaf [o29x1579,o29x7888])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0093 : Tree := (.leaf [o29x1301,o29x7805,o29x7646,o29x1868])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0094 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0095 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0096 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0097 : Tree := (.leaf [o29x1471])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0098 : Tree := (.split
    [o29x1486,o29x7646,o29x7893,o29x1664,o29x8115] q29x7f3Part0094 q29x7f3Part0095
    q29x7f3Part0096 q29x7f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0099 : Tree := (.split [o29x1553, o29x1197, o29x2124,
    o29x2125, o29x1475, o29x7886, o29x7673, o29x1869,
   o29x2080, o29x7722, o29x7830, o29x1875, o29x8098, o29x1512, o29x7752, o29x1877, o29x7831,
   o29x8079, o29x2416, o29x2333, o29x8112, o29x2427, o29x2065, o29x1684, o29x8113, o29x7946,
   o29x7953, o29x7896, o29x7829, o29x7962, o29x2271, o29x1958, o29x2332, o29x8059, o29x2164,
   o29x7642, o29x7659, o29x8114] q29x7f3Part0091 q29x7f3Part0092 q29x7f3Part0093
    q29x7f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0100 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0101 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0102 : Tree := (.leaf
    [o29x1688,o29x7669,o29x2056,o29x2333,o29x8117,o29x7896])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0103 : Tree := (.leaf [o29x1688,o29x2056,o29x2138])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0104 : Tree := (.split [o29x1197, o29x7589, o29x1720,
    o29x7597, o29x8079,
   o29x1218, o29x7750, o29x1419, o29x1441] q29x7f3Part0100 q29x7f3Part0101 q29x7f3Part0102
    q29x7f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0105 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0106 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0107 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0108 : Tree := (.leaf [o29x1720,o29x7825,o29x2333])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0109 : Tree := (.split [o29x1301, o29x1197, o29x7597,
    o29x7669, o29x2056, o29x8079, o29x8117, o29x7896] q29x7f3Part0105 q29x7f3Part0106
    q29x7f3Part0107 q29x7f3Part0108)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0110 : Tree := (.leaf [o29x1197, o29x7750, o29x1441])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0111 : Tree := (.leaf [o29x1301,o29x1553])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0112 : Tree := (.leaf [o29x1820,o29x1197,o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0113 : Tree := (.leaf [o29x1820,o29x1988,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0114 : Tree := (.split [o29x7910, o29x1475, o29x1664,
    o29x1720, o29x7825, o29x2056, o29x8079, o29x2333,
   o29x1419, o29x8117, o29x8090, o29x7896, o29x1850] q29x7f3Part0110 q29x7f3Part0111
    q29x7f3Part0112 q29x7f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0115 : Tree := (.leaf [o29x7680, o29x1988, o29x8096,
    o29x2138,
   o29x8090, o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0116 : Tree := (.leaf [o29x8117,o29x8090])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0117 : Tree := (.leaf
    [o29x7680,o29x1988,o29x8117,o29x7988,o29x8090,o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0118 : Tree := (.leaf
    [o29x7680,o29x1988,o29x8096,o29x2138,o29x7988,o29x2023])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0119 : Tree := (.split [o29x7910, o29x1688, o29x1720,
    o29x7597, o29x7825, o29x2056, o29x8079, o29x2333,
   o29x7750, o29x1419, o29x7896, o29x1850] q29x7f3Part0115 q29x7f3Part0116 q29x7f3Part0117
    q29x7f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0120 : Tree := (.split [o29x1486, o29x7673, o29x1869,
    o29x7969, o29x7889, o29x1471, o29x2292, o29x1512,
   o29x1697, o29x7752, o29x1877, o29x7987, o29x7957, o29x2112, o29x1593, o29x1462, o29x7860,
   o29x2427, o29x1888, o29x7904, o29x7731, o29x8116, o29x7991, o29x7935, o29x7976, o29x1436,
   o29x2119, o29x1958, o29x2332] q29x7f3Part0104 q29x7f3Part0109 q29x7f3Part0114
    q29x7f3Part0119)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0121 : Tree := (.split [o29x7720, o29x1485, o29x7624,
    o29x8099, o29x1355, o29x2156, o29x1479, o29x7936,
   o29x2127, o29x2145, o29x7702, o29x7724, o29x7854, o29x7648, o29x1361, o29x2146, o29x8100,
   o29x8092, o29x2353, o29x8101, o29x8102, o29x2324, o29x7971, o29x8103, o29x8104, o29x7737,
   o29x7973, o29x7990, o29x8105, o29x7706, o29x2326, o29x2327, o29x2449, o29x7641, o29x8093,
   o29x8091, o29x1674, o29x8106, o29x2328, o29x8107, o29x8108, o29x7586, o29x2329, o29x7749,
   o29x2331, o29x8109, o29x8110, o29x8111] q29x7f3Part0089 q29x7f3Part0090 q29x7f3Part0099
    q29x7f3Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0122 : Tree := (.leaf [o29x7597, o29x8096])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0123 : Tree := (.leaf [o29x7597])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0124 : Tree := (.leaf [o29x7880,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0125 : Tree := (.leaf [o29x7880,o29x7750,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0126 : Tree := (.split [o29x7720, o29x7680, o29x7624,
    o29x1479, o29x1678, o29x7860, o29x2138] q29x7f3Part0122 q29x7f3Part0123 q29x7f3Part0124
    q29x7f3Part0125)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0127 : Tree := (.leaf [o29x7680, o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0128 : Tree := (.leaf [o29x7646,o29x1733,o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0129 : Tree := (.leaf [o29x7646,o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0130 : Tree := (.leaf [o29x7680,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0131 : Tree := (.split [o29x7720, o29x7880, o29x7886,
    o29x8099, o29x2324, o29x7860, o29x2119, o29x7706,
   o29x2332] q29x7f3Part0127 q29x7f3Part0128 q29x7f3Part0129 q29x7f3Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0132 : Tree := (.leaf [o29x7720, o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0133 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0134 : Tree := (.leaf [o29x1781,o29x2246])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0135 : Tree := (.leaf [o29x7720,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0136 : Tree := (.split [o29x1733, o29x7880, o29x7886,
    o29x7809, o29x7850, o29x1922, o29x1990, o29x1693,
   o29x1678, o29x1897, o29x7683, o29x8123, o29x8124, o29x2332] q29x7f3Part0132 q29x7f3Part0133
    q29x7f3Part0134 q29x7f3Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0140 : Tree := (.leaf [o29x1778])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0141 : Tree := (.split [o29x7720, o29x7680, o29x7880,
    o29x7809, o29x7850, o29x1739, o29x1678, o29x7860,
   o29x7882] q29x7f3Part0137 q29x7f3Part0138 q29x7f3Part0139 q29x7f3Part0140)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0142 : Tree := (.split [o29x1486,
   o29x1485, o29x7910, o29x1453, o29x2110, o29x1688, o29x7673, o29x1988, o29x1869, o29x1737,
   o29x1720, o29x7845, o29x7808, o29x2426, o29x7718, o29x7957, o29x1361, o29x1928, o29x8092,
   o29x1462, o29x2013, o29x7883, o29x8113, o29x1635, o29x7988, o29x8105, o29x1958, o29x1726,
   o29x2344] q29x7f3Part0126 q29x7f3Part0131 q29x7f3Part0136 q29x7f3Part0141)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0143 : Tree := (.leaf [o29x7720, o29x1486, o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0144 : Tree := (.leaf [o29x7720,o29x1197,o29x1966])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0145 : Tree := (.leaf [o29x1486,o29x1894,o29x7925])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0146 : Tree := (.leaf [o29x7720,o29x1486,o29x7925])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0147 : Tree := (.split [o29x7646, o29x1376, o29x7910,
    o29x1475, o29x1351, o29x8099, o29x8115, o29x8129, o29x7988] q29x7f3Part0143 q29x7f3Part0144
    q29x7f3Part0145 q29x7f3Part0146)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0148 : Tree := (.leaf [o29x1197])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0149 : Tree := (.leaf [o29x1301])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0150 : Tree := (.leaf [o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0151 : Tree := (.leaf [o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0152 : Tree := (.split
    [o29x7646,o29x1894,o29x1376,o29x1350,o29x1475,o29x1966,o29x1611] q29x7f3Part0148
    q29x7f3Part0149 q29x7f3Part0150 q29x7f3Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0153 : Tree := (.leaf [o29x7910, o29x8115])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0154 : Tree := (.leaf [o29x7910,o29x1781])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0155 : Tree := (.leaf [o29x1781,o29x2320])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0156 : Tree := (.leaf [o29x7910,o29x1781])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0157 : Tree := (.split [o29x1486, o29x1994, o29x1894,
    o29x1611, o29x1582, o29x7925, o29x8130, o29x7988] q29x7f3Part0153 q29x7f3Part0154
    q29x7f3Part0155 q29x7f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0158 : Tree := (.leaf [o29x7646,
   o29x1376, o29x8099])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0159 : Tree := (.leaf [o29x7646,o29x1894,o29x1582])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0160 : Tree := (.leaf [o29x7646,o29x1894,o29x1582])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0161 : Tree := (.leaf [o29x7809,o29x1781,o29x1693])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0162 : Tree := (.split [o29x1486, o29x7910, o29x7880,
    o29x1688, o29x1351, o29x1988, o29x7763, o29x8092,
   o29x2246, o29x7925, o29x8115, o29x7883, o29x7819, o29x7988, o29x1726] q29x7f3Part0158
    q29x7f3Part0159 q29x7f3Part0160 q29x7f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0163 : Tree := (.split [o29x1485, o29x1733, o29x2124,
    o29x1453, o29x7886, o29x1869, o29x7887, o29x1408,
   o29x8125, o29x2144, o29x7928, o29x1874, o29x1990, o29x7830, o29x7724, o29x7957, o29x1361,
   o29x8100, o29x8101, o29x7903, o29x2324, o29x2013, o29x8113, o29x8126, o29x8127, o29x1635,
   o29x8124, o29x7895, o29x8105, o29x1958, o29x2332, o29x1902, o29x2164, o29x8128] q29x7f3Part0147
    q29x7f3Part0152 q29x7f3Part0157 q29x7f3Part0162)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0166 : Tree := (.leaf [o29x8131])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0168 : Tree := (.split [o29x1702, o29x7880, o29x1453,
    o29x7809, o29x7883, o29x2332] q29x7f3Part0164 q29x7f3Part0165 q29x7f3Part0166
    q29x7f3Part0167)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0169 : Tree := (.leaf [o29x1453,o29x1611])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0170 : Tree := (.leaf [o29x1453,o29x1529])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0171 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0172 : Tree := (.leaf [o29x1453])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0173 : Tree := (.split [o29x1994,o29x1702,o29x2332]
    q29x7f3Part0169 q29x7f3Part0170 q29x7f3Part0171 q29x7f3Part0172)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0174 : Tree := (.leaf [o29x1702,o29x2332])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0175 : Tree := (.leaf [o29x1579,o29x1702])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0176 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0177 : Tree := (.leaf [o29x1579,o29x1702])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0178 : Tree := (.split [o29x1994,o29x7815,o29x7895]
    q29x7f3Part0174 q29x7f3Part0175 q29x7f3Part0176 q29x7f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0179 : Tree := (.leaf [o29x1453,o29x7760])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0180 : Tree := (.leaf [o29x7760,o29x8131])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0181 : Tree := (.leaf [o29x7760,o29x8131])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0182 : Tree := (.leaf [o29x7760,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0183 : Tree := (.split
    [o29x1702,o29x7880,o29x7809,o29x1678,o29x7860,o29x7883] q29x7f3Part0179 q29x7f3Part0180
    q29x7f3Part0181 q29x7f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0184 : Tree := (.split [o29x1486, o29x7754, o29x1894,
    o29x1733, o29x7886, o29x1688, o29x1988, o29x7757,
   o29x7850, o29x1737, o29x7887, o29x1922, o29x1824, o29x8125, o29x2044, o29x1781, o29x7928,
   o29x1874, o29x1990, o29x1875, o29x1582, o29x7724, o29x1361, o29x8100, o29x1928, o29x2246,
   o29x1693, o29x7857, o29x1622, o29x1897, o29x2320, o29x2438, o29x1950, o29x8105, o29x2104,
   o29x1955] q29x7f3Part0168 q29x7f3Part0173 q29x7f3Part0178 q29x7f3Part0183)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0185 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0186 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0187 : Tree := (.leaf [o29x7885])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0188 : Tree := (.leaf [o29x7720])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0189 : Tree := (.split [o29x1702, o29x7673, o29x1720,
    o29x1462,
   o29x2323, o29x2346, o29x7683, o29x1635, o29x8105] q29x7f3Part0185 q29x7f3Part0186
    q29x7f3Part0187 q29x7f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0190 : Tree := (.leaf [o29x2246])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0191 : Tree := (.leaf [o29x2242])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0192 : Tree := (.leaf [o29x2242])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0193 : Tree := (.leaf [o29x2242])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0194 : Tree := (.split [o29x1702, o29x1453, o29x7673,
    o29x1990, o29x2426, o29x8100, o29x7885, o29x1635,
   o29x8105] q29x7f3Part0190 q29x7f3Part0191 q29x7f3Part0192 q29x7f3Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0195 : Tree := (.leaf [o29x7846])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0197 : Tree := (.leaf [o29x2220])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0198 : Tree := (.leaf [o29x2005,o29x2220])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0199 : Tree := (.split [o29x1702, o29x7887, o29x7760,
    o29x1990, o29x1875, o29x2242, o29x8100, o29x7885,
   o29x7891, o29x1635, o29x8105, o29x7781] q29x7f3Part0195 q29x7f3Part0196 q29x7f3Part0197
    q29x7f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0200 : Tree := (.leaf [o29x1702, o29x7673, o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0201 : Tree := (.leaf [o29x1702,o29x7673,o29x2242,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0202 : Tree := (.leaf [o29x1702,o29x2242,o29x1635])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0204 : Tree := (.split [o29x1720, o29x7760, o29x2005,
    o29x2323, o29x2100, o29x8133, o29x7909, o29x7781] q29x7f3Part0200 q29x7f3Part0201
    q29x7f3Part0202 q29x7f3Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0205 : Tree := (.split [o29x1486, o29x7754, o29x1733,
    o29x7910, o29x7880, o29x1688, o29x1988, o29x1869,
   o29x7809, o29x7850, o29x1737, o29x1739, o29x1922, o29x2044, o29x1781, o29x7808, o29x7901,
   o29x1789, o29x7957, o29x7872, o29x1928, o29x1668, o29x1693, o29x7857, o29x1883, o29x1678,
   o29x2379, o29x1897, o29x7883, o29x1634, o29x8132, o29x8124, o29x7988, o29x7882, o29x2391,
   o29x7966, o29x2104, o29x1955, o29x8061] q29x7f3Part0189 q29x7f3Part0194 q29x7f3Part0199
    q29x7f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0206 : Tree := (.split [o29x1820, o29x7700, o29x2125,
    o29x7893, o29x1868, o29x1689, o29x1972, o29x1664,
   o29x2092, o29x7889, o29x7825, o29x7890, o29x7936, o29x7722, o29x1731, o29x2127, o29x8098,
   o29x1728, o29x2151, o29x1866, o29x7752, o29x2056, o29x7855, o29x1593, o29x2309, o29x2333,
   o29x7947, o29x7902, o29x7948, o29x1722, o29x1884, o29x7971, o29x7816, o29x2007, o29x8082,
   o29x1684, o29x8118, o29x8119, o29x2337, o29x8120, o29x7975, o29x8090, o29x7896, o29x7829,
   o29x1850, o29x1472, o29x7933, o29x7980, o29x8121, o29x8122, o29x1696] q29x7f3Part0142
    q29x7f3Part0163 q29x7f3Part0184 q29x7f3Part0205)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0207 : Tree := (.leaf [o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0208 : Tree := (.leaf [o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0209 : Tree := (.leaf [o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0210 : Tree := (.leaf [o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0211 : Tree := (.split [o29x7648,
   o29x1864, o29x7667, o29x1931, o29x7573] q29x7f3Part0207 q29x7f3Part0208 q29x7f3Part0209
    q29x7f3Part0210)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0212 : Tree := (.leaf [o29x1864,o29x7667,o29x1931,o29x7573])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0213 : Tree := (.leaf [o29x7667,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0214 : Tree := (.leaf [o29x1931,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0215 : Tree := (.leaf [o29x1864,o29x1931,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0216 : Tree := (.split [o29x1874] q29x7f3Part0212
    q29x7f3Part0213 q29x7f3Part0214 q29x7f3Part0215)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0217 : Tree := (.leaf [o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0219 : Tree := (.leaf [o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0220 : Tree := (.leaf [o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0221 : Tree := (.split [o29x1820,o29x1869,o29x7816]
    q29x7f3Part0217 q29x7f3Part0218 q29x7f3Part0219 q29x7f3Part0220)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0222 : Tree := (.leaf [o29x8140,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0223 : Tree := (.leaf [o29x7816,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0224 : Tree := (.leaf [o29x1820,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0225 : Tree := (.leaf [o29x1820,o29x7816])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0226 : Tree := (.split [o29x1874,o29x1864,o29x1931]
    q29x7f3Part0222 q29x7f3Part0223 q29x7f3Part0224 q29x7f3Part0225)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0227 : Tree := (.split [o29x7720,
   o29x1485, o29x7680, o29x7893, o29x7589, o29x1689, o29x7673, o29x7623, o29x1778, o29x1643,
   o29x2292, o29x7762, o29x7718, o29x1462, o29x8137, o29x2353, o29x8138, o29x2379, o29x1298,
   o29x7750, o29x2048, o29x7882, o29x7990, o29x2300, o29x7689, o29x8139] q29x7f3Part0211
    q29x7f3Part0216 q29x7f3Part0221 q29x7f3Part0226)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0228 : Tree := (.leaf [o29x7597])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0229 : Tree := (.leaf [o29x1355,o29x7597])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0230 : Tree := (.leaf [o29x1820,o29x8141,o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0231 : Tree := (.leaf [o29x1820,o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0232 : Tree := (.split [o29x1778, o29x7624, o29x2292,
   o29x8138, o29x2379, o29x1298, o29x8139] q29x7f3Part0228 q29x7f3Part0229 q29x7f3Part0230
    q29x7f3Part0231)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0233 : Tree := (.leaf [o29x7597, o29x7702,
   o29x8138])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0234 : Tree := (.leaf [o29x1820,o29x7597])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0235 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0236 : Tree := (.leaf [o29x1820])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0237 : Tree := (.split [o29x1868, o29x7624, o29x7847,
    o29x2292, o29x8105, o29x1850] q29x7f3Part0233 q29x7f3Part0234 q29x7f3Part0235
    q29x7f3Part0236)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0238 : Tree := (.leaf [o29x8142,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0239 : Tree := (.leaf [o29x1739,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0240 : Tree := (.leaf [o29x1739,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0241 : Tree := (.leaf [o29x1739,o29x2005])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0242 : Tree := (.split [o29x1820,o29x1868,o29x7809,o29x1850]
    q29x7f3Part0238 q29x7f3Part0239 q29x7f3Part0240 q29x7f3Part0241)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0243 : Tree := (.leaf [o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0244 : Tree := (.leaf [o29x1868,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0245 : Tree := (.leaf [o29x1868,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0246 : Tree := (.leaf [o29x1868,o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0247 : Tree := (.split
    [o29x1820,o29x1874,o29x7762,o29x2005,o29x8139] q29x7f3Part0243 q29x7f3Part0244
    q29x7f3Part0245 q29x7f3Part0246)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0248 : Tree := (.split [o29x7720, o29x1485, o29x7680,
    o29x7893, o29x1689, o29x1453, o29x7673, o29x7623,
   o29x1869, o29x1737, o29x1643, o29x2426, o29x7718, o29x1789, o29x1462, o29x7816, o29x8082,
   o29x7750, o29x1419, o29x7882, o29x2344, o29x2023] q29x7f3Part0232 q29x7f3Part0237
    q29x7f3Part0242 q29x7f3Part0247)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0249 : Tree := (.leaf [o29x7720, o29x7680, o29x7673,
   o29x7750])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0250 : Tree := (.leaf [o29x7750])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0254 : Tree := (.split [o29x7720,o29x7680,o29x7673]
    q29x7f3Part0250 q29x7f3Part0251 q29x7f3Part0252 q29x7f3Part0253)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0255 : Tree := (.leaf [o29x7720,
   o29x7673])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0256 : Tree := (.leaf [o29x7720,o29x7673])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0257 : Tree := (.leaf [o29x1753])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0258 : Tree := (.leaf [o29x7725,o29x2409])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0259 : Tree := (.split [o29x7680, o29x7700, o29x2044,
    o29x7872, o29x2323, o29x8124, o29x1955] q29x7f3Part0255 q29x7f3Part0256 q29x7f3Part0257
    q29x7f3Part0258)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0260 : Tree := (.leaf [o29x7720,o29x7680,o29x7673,o29x7755])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0261 : Tree := (.split [o29x1820, o29x7754, o29x7893,
    o29x1868, o29x7880, o29x1689, o29x7623, o29x1869,
   o29x7809, o29x1778, o29x1737, o29x1739, o29x1781, o29x7847, o29x7825, o29x1502, o29x1874,
   o29x2151, o29x7901, o29x1789, o29x7764, o29x7957, o29x7970, o29x7902, o29x2005, o29x1462,
   o29x7857, o29x1883, o29x2379, o29x7816, o29x1942, o29x8087, o29x7840, o29x7882, o29x8133,
   o29x7975, o29x2391, o29x7966, o29x2104, o29x2344] q29x7f3Part0249 q29x7f3Part0254
    q29x7f3Part0259 q29x7f3Part0260)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0262 : Tree := (.leaf [o29x1716, o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0263 : Tree := (.leaf [o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0264 : Tree := (.leaf [o29x7689])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0265 : Tree := (.leaf [o29x1868])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0266 : Tree := (.leaf [o29x1742])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0267 : Tree := (.split [o29x1869,o29x7975] q29x7f3Part0263
    q29x7f3Part0264 q29x7f3Part0265 q29x7f3Part0266)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0268 : Tree := (.leaf [o29x7806,o29x1742])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0269 : Tree := (.leaf [o29x1742,o29x1716])
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0270 : Tree := (.split [o29x7720, o29x1820, o29x7680,
    o29x7754, o29x7893, o29x7673, o29x7755, o29x7623,
   o29x7809, o29x1778, o29x1737, o29x1874, o29x7762, o29x1789, o29x2005, o29x1462, o29x7816,
   o29x7973, o29x7882, o29x7990, o29x8143, o29x8139] q29x7f3Part0262 q29x7f3Part0267
    q29x7f3Part0268 q29x7f3Part0269)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0271 : Tree := (.split [o29x1486, o29x7910, o29x1859,
    o29x2110, o29x1688, o29x1988, o29x7850, o29x1720,
   o29x7743, o29x7876, o29x7845, o29x2145, o29x7808, o29x2345, o29x7974, o29x1927, o29x1832,
   o29x2146, o29x1680, o29x8134, o29x1693, o29x1509, o29x7728, o29x8095, o29x1678, o29x1897,
   o29x7860, o29x2007, o29x1888, o29x7904, o29x7883, o29x2346, o29x7683, o29x7982, o29x1634,
   o29x8120, o29x8132, o29x7654, o29x1506, o29x2118, o29x7988, o29x7909, o29x2389, o29x7896,
   o29x7714, o29x8135, o29x2119, o29x2150, o29x1654, o29x8091, o29x8136] q29x7f3Part0227
    q29x7f3Part0248 q29x7f3Part0261 q29x7f3Part0270)
/-- Generated certificate helper. -/
noncomputable def q29x7f3Part0272 : Tree := (.split [] q29x7f3Part0084 q29x7f3Part0121
    q29x7f3Part0206 q29x7f3Part0271)

/-- Generated certificate tree. -/
noncomputable def q29x7f3 : Tree := q29x7f3Part0272
theorem okq29x7f3 : (covered 29 dirs29 (3, 3, 5) (0, -1, 0) (1, 0, 1) q29x7f3 |||
  (sunMask% [
      "20008z39/4z1252/1004024z13/300001000008200002z40/8z255/1z24/4z15/124z12/8z47/4",
      "004z14/41001000008z18/4004z24/8z57/42102z22/10a1z18/81z13/20004z157/6000002000",
      "0000010000084z32/41001z19/4z17/211054898000000000400000000284z16/80000240c0000",
      "060000029800200401z127/11z44/5z33/20004z42/8448z43/2a4z12/48009002z266/8111000",
      "00000888z26/880000000002z1949/8z59/108z45/1z931/1z14/42z30/2z3498/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
