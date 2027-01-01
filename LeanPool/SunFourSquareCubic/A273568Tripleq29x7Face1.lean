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


/-- Subdivision tree `q29x7f1` for the tripleq29x7face1 case. -/
noncomputable def q29x7f1_part_0000 : Tree := (.leaf [o29x7804, o29x2197, o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0001 : Tree := (.leaf [o29x1820,o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0002 : Tree := (.leaf [o29x7804,o29x2197,o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0003 : Tree := (.leaf [o29x1820,o29x1864])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0004 : Tree := (.split [o29x1242, o29x1821, o29x7803,
    o29x7661, o29x7665, o29x1400, o29x2290, o29x1818] q29x7f1_part_0000 q29x7f1_part_0001
    q29x7f1_part_0002 q29x7f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0005 : Tree := (.leaf [o29x1242, o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0006 : Tree := (.leaf [o29x7807])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0007 : Tree := (.leaf [o29x1242])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0008 : Tree := (.leaf [o29x7807,o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0009 : Tree := (.split [o29x7805, o29x1821, o29x7806,
    o29x1549, o29x1922, o29x1824, o29x1864, o29x2356] q29x7f1_part_0005 q29x7f1_part_0006
    q29x7f1_part_0007 q29x7f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0010 : Tree := (.leaf [o29x7661, o29x2255,
   o29x1400, o29x2280, o29x1818, o29x2209])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0011 : Tree := (.leaf [o29x7805,o29x7806,o29x2356])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0012 : Tree := (.leaf
    [o29x7805,o29x1530,o29x7661,o29x2255,o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0013 : Tree := (.leaf [o29x7805,o29x7806,o29x7661,o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0014 : Tree := (.split [o29x1242, o29x1821, o29x1549,
    o29x7804, o29x1922, o29x1907] q29x7f1_part_0010 q29x7f1_part_0011 q29x7f1_part_0012
    q29x7f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0015 : Tree := (.leaf [o29x7661,o29x2197])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0016 : Tree := (.leaf [o29x7806,o29x7808,o29x2356])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0017 : Tree := (.leaf [o29x7806,o29x2258])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0018 : Tree := (.leaf [o29x7806,o29x7808])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0019 : Tree := (.split
    [o29x1820,o29x1821,o29x7803,o29x1864,o29x1400] q29x7f1_part_0015 q29x7f1_part_0016
    q29x7f1_part_0017 q29x7f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0020 : Tree := (.split [o29x7788, o29x1294, o29x7709,
    o29x1551, o29x7643,
    o29x7645, o29x7590, o29x1778, o29x1248, o29x1861, o29x1781, o29x7789, o29x7753, o29x1782,
    o29x7790, o29x7791, o29x7792, o29x7793, o29x7794, o29x7664, o29x7795, o29x7668, o29x7796,
    o29x7797, o29x2006, o29x2223, o29x7798, o29x1793, o29x7799, o29x1796, o29x7800, o29x7801,
    o29x2249, o29x2160, o29x7802, o29x1802, o29x2036] q29x7f1_part_0004 q29x7f1_part_0009
    q29x7f1_part_0014 q29x7f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0021 : Tree := (.leaf [o29x1248, o29x7797, o29x2249])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0022 : Tree := (.leaf [o29x2049])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0023 : Tree := (.leaf [o29x1248,o29x7797,o29x2249])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0024 : Tree := (.leaf [o29x1248,o29x2049])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0025 : Tree := (.split [o29x7788, o29x1294, o29x7709,
    o29x1859, o29x7645, o29x1861, o29x7824,
   o29x1880] q29x7f1_part_0021 q29x7f1_part_0022 q29x7f1_part_0023 q29x7f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0026 : Tree := (.leaf [o29x1294, o29x7747, o29x2036,
    o29x2104])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0027 : Tree := (.leaf
    [o29x7824,o29x7830,o29x7831,o29x2255,o29x1897,o29x7832,o29x7833,o29x1955])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0028 : Tree := (.leaf [o29x1294,o29x2255,o29x2036])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0029 : Tree := (.leaf
    [o29x1294,o29x7747,o29x7834,o29x2255,o29x2104])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0030 : Tree := (.split [o29x1859, o29x1966, o29x1869,
    o29x1781, o29x1873, o29x7825, o29x1874, o29x7826,
   o29x7827, o29x7828, o29x1880, o29x1881, o29x1884, o29x2014, o29x1887, o29x1888, o29x2049,
   o29x1944, o29x7801, o29x7829, o29x1971] q29x7f1_part_0026 q29x7f1_part_0027 q29x7f1_part_0028
    q29x7f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0031 : Tree := (.leaf [o29x1861,
   o29x1256])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0032 : Tree := (.leaf [o29x1873,o29x2255,o29x7829])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0033 : Tree := (.leaf [o29x7838,o29x7839,o29x7829])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0034 : Tree := (.leaf [o29x1859,o29x1861,o29x7829])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0035 : Tree := (.split [o29x1294, o29x1549, o29x1966,
    o29x7835, o29x2029, o29x7826, o29x7836, o29x7828,
   o29x1880, o29x1881, o29x7794, o29x7837, o29x2049, o29x1971, o29x1901] q29x7f1_part_0031
    q29x7f1_part_0032 q29x7f1_part_0033 q29x7f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0036 : Tree := (.leaf [o29x7788, o29x7709])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0037 : Tree := (.leaf
    [o29x1873,o29x7834,o29x1880,o29x1884,o29x7840,o29x1675])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0038 : Tree := (.leaf [o29x1873,o29x1880,o29x1884,o29x7829])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0039 : Tree := (.leaf [o29x7788,o29x7709,o29x7840])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0040 : Tree := (.split [o29x1294, o29x1859, o29x1861,
    o29x2092, o29x7824, o29x7835, o29x7825, o29x1874,
   o29x7747, o29x7836, o29x1916, o29x2049, o29x1971, o29x2104] q29x7f1_part_0036 q29x7f1_part_0037
    q29x7f1_part_0038 q29x7f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0041 : Tree := (.split [o29x7805, o29x7807, o29x7588,
    o29x7806, o29x7809, o29x1972, o29x1824, o29x7810,
   o29x1825, o29x1782, o29x7811, o29x7790, o29x7808, o29x7792, o29x7812, o29x1788, o29x1832,
   o29x7813, o29x7814, o29x7793, o29x7815, o29x1914, o29x2005, o29x2170, o29x1833, o29x1836,
   o29x7816, o29x7817, o29x7818, o29x1843, o29x1845, o29x1942, o29x2160, o29x7819, o29x1846,
   o29x1847, o29x7820, o29x1802, o29x1850, o29x7821, o29x1806, o29x7822, o29x1809, o29x1857,
   o29x7823] q29x7f1_part_0025 q29x7f1_part_0030 q29x7f1_part_0035 q29x7f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0043 : Tree := (.leaf [o29x7809,o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0044 : Tree := (.leaf [o29x7809])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0045 : Tree := (.leaf [o29x7809,o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0046 : Tree := (.split [o29x7788, o29x1242, o29x1821,
   o29x7843, o29x2255, o29x1802] q29x7f1_part_0042 q29x7f1_part_0043 q29x7f1_part_0044
    q29x7f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0047 : Tree := (.leaf [o29x7788])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0048 : Tree := (.leaf [o29x1981])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0049 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0051 : Tree := (.split [o29x1242, o29x7843, o29x7809,
    o29x2029, o29x7814, o29x7815, o29x1843, o29x2356,
   o29x1802, o29x1850] q29x7f1_part_0047 q29x7f1_part_0048 q29x7f1_part_0049 q29x7f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0052 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0053 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0054 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0055 : Tree := (.leaf [o29x7788,o29x1802])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0056 : Tree := (.split [o29x1242, o29x1821, o29x7843,
    o29x7809, o29x1981, o29x7844, o29x2255, o29x7815,
   o29x1850, o29x1545] q29x7f1_part_0052 q29x7f1_part_0053 q29x7f1_part_0054 q29x7f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0061 : Tree := (.split
    [o29x7788,o29x7709,o29x7809,o29x1248,o29x7664,o29x2356,o29x1802,o29x1850] q29x7f1_part_0057
    q29x7f1_part_0058 q29x7f1_part_0059 q29x7f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0062 : Tree := (.split [o29x1294, o29x7805, o29x7807,
    o29x7588, o29x7806, o29x1549, o29x7645, o29x7590,
   o29x1778, o29x1922, o29x7841, o29x7810, o29x1825, o29x1782, o29x7790, o29x1256, o29x7842,
   o29x7792, o29x7836, o29x1880, o29x1881, o29x7793, o29x2005, o29x7794, o29x2170, o29x7837,
   o29x1836, o29x7797, o29x7838, o29x7801, o29x2249, o29x2160, o29x7819, o29x1847, o29x2036,
   o29x1956, o29x7821, o29x1901, o29x1809, o29x7823] q29x7f1_part_0046 q29x7f1_part_0051
    q29x7f1_part_0056 q29x7f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0063 : Tree := (.leaf [o29x7803, o29x1248, o29x1782,
   o29x7790, o29x1400, o29x7798])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0064 : Tree := (.leaf [o29x7803,o29x1248])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0065 : Tree := (.leaf [o29x7807,o29x2092])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0066 : Tree := (.leaf [o29x7807,o29x1248])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0067 : Tree := (.leaf [o29x7803,o29x1248])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0068 : Tree := (.split
    [o29x1824,o29x1782,o29x7847,o29x7790,o29x1874,o29x2160] q29x7f1_part_0064 q29x7f1_part_0065
    q29x7f1_part_0066 q29x7f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0069 : Tree := (.leaf [o29x7803,o29x1400])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0070 : Tree := (.leaf [o29x7803,o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0071 : Tree := (.leaf [o29x7803,o29x1850])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0072 : Tree := (.leaf [o29x7803])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0073 : Tree := (.split
    [o29x1248,o29x7824,o29x1782,o29x7790,o29x2160] q29x7f1_part_0069 q29x7f1_part_0070
    q29x7f1_part_0071 q29x7f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0074 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0075 : Tree := (.leaf [o29x2092,o29x1824,o29x7790])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0076 : Tree := (.leaf [o29x1824,o29x7790,o29x1874])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0077 : Tree := (.leaf [o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0078 : Tree := (.split [o29x7803,o29x1248,o29x2005,o29x7797]
    q29x7f1_part_0074 q29x7f1_part_0075 q29x7f1_part_0076 q29x7f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0079 : Tree := (.split [o29x7788, o29x1294, o29x1820,
    o29x7709, o29x1821, o29x7806, o29x1859, o29x7645,
   o29x7590, o29x1778, o29x1861, o29x7791, o29x7845, o29x7808, o29x7836, o29x1864, o29x7793,
   o29x1914, o29x7795, o29x7796, o29x7801, o29x7846] q29x7f1_part_0063 q29x7f1_part_0068
    q29x7f1_part_0073 q29x7f1_part_0078)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0080 : Tree := (.split [o29x7754, o29x1733, o29x7755,
    o29x7756, o29x7757, o29x1735, o29x1737,
    o29x1739, o29x7758, o29x1741, o29x1742, o29x7759, o29x7760, o29x1744, o29x7761, o29x7762,
    o29x7763, o29x1748, o29x1749, o29x7764, o29x7765, o29x7766, o29x1752, o29x1753, o29x7767,
    o29x7768, o29x7769, o29x7770, o29x7771, o29x2291, o29x1763, o29x1764, o29x7772, o29x2437,
    o29x1769, o29x7773, o29x7774, o29x7775, o29x1770, o29x7776, o29x7777, o29x7778, o29x7779,
    o29x1771, o29x7780, o29x1772, o29x2168, o29x7781, o29x7782, o29x7783, o29x7784, o29x1777,
    o29x7785, o29x7786, o29x7787] q29x7f1_part_0020 q29x7f1_part_0041 q29x7f1_part_0062
    q29x7f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0081 : Tree := (.leaf [o29x7758,
   o29x7759, o29x1770])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0082 : Tree := (.leaf [o29x2044,o29x7878,o29x7879])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0083 : Tree := (.leaf [o29x2044,o29x7759,o29x7879,o29x1770])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0084 : Tree := (.leaf [o29x2044])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0085 : Tree := (.split [o29x7755, o29x7876, o29x7761,
    o29x2151, o29x7877,
   o29x1836, o29x1983, o29x7772, o29x1979, o29x7775, o29x2160, o29x7829] q29x7f1_part_0081
    q29x7f1_part_0082 q29x7f1_part_0083 q29x7f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0086 : Tree := (.leaf [o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0087 : Tree := (.leaf [o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0088 : Tree := (.leaf [o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0089 : Tree := (.leaf [o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0090 : Tree := (.split [o29x7880, o29x1988, o29x1607,
    o29x2044, o29x1981, o29x1728, o29x2151, o29x7878,
   o29x1722, o29x7881, o29x7882] q29x7f1_part_0086 q29x7f1_part_0087 q29x7f1_part_0088
    q29x7f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0091 : Tree := (.leaf [o29x1475, o29x7755, o29x7832])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0092 : Tree := (.leaf [o29x2151,o29x7832])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0093 : Tree := (.leaf [o29x1475,o29x7755,o29x7832])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0094 : Tree := (.leaf [o29x7755,o29x2151,o29x7881])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0095 : Tree := (.split [o29x1988, o29x1607, o29x2044,
    o29x1981, o29x7878, o29x1836, o29x1983, o29x7879,
   o29x1979, o29x1569, o29x7884] q29x7f1_part_0091 q29x7f1_part_0092 q29x7f1_part_0093
    q29x7f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0096 : Tree := (.leaf [o29x1979, o29x7775])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0097 : Tree := (.leaf [o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0098 : Tree := (.leaf [o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0099 : Tree := (.leaf [o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0100 : Tree := (.split [o29x7880, o29x7755, o29x1988,
    o29x1978, o29x2044, o29x1981, o29x1728, o29x2151,
   o29x7878, o29x1722, o29x7885, o29x7881, o29x1836] q29x7f1_part_0096 q29x7f1_part_0097
    q29x7f1_part_0098 q29x7f1_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0101 : Tree := (.split [o29x1486, o29x7754, o29x7807,
    o29x1964,
   o29x1733, o29x7806, o29x1966, o29x7809, o29x7810, o29x1741, o29x1782, o29x7811, o29x7871,
   o29x2057, o29x1832, o29x1877, o29x2091, o29x7764, o29x7872, o29x2255, o29x1914, o29x2005,
   o29x7873, o29x1752, o29x1753, o29x7874, o29x2320, o29x1846, o29x1847, o29x7820, o29x2220,
   o29x2283, o29x7875, o29x7821] q29x7f1_part_0085 q29x7f1_part_0090 q29x7f1_part_0095
    q29x7f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0102 : Tree := (.leaf [o29x2283])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0105 : Tree := (.leaf [o29x2283])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0106 : Tree := (.split [o29x1994, o29x7893, o29x7894,
    o29x1752, o29x7883] q29x7f1_part_0102 q29x7f1_part_0103 q29x7f1_part_0104 q29x7f1_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0111 : Tree := (.split [o29x1579,o29x1994,o29x7895]
    q29x7f1_part_0107 q29x7f1_part_0108 q29x7f1_part_0109 q29x7f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0116 : Tree := (.split [o29x1579,o29x1994,o29x1752]
    q29x7f1_part_0112 q29x7f1_part_0113 q29x7f1_part_0114 q29x7f1_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0117 : Tree := (.leaf [o29x1752,
   o29x2283])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0118 : Tree := (.leaf [o29x1579,o29x7895])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0119 : Tree := (.leaf [o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0120 : Tree := (.leaf [o29x1702,o29x7882])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0121 : Tree := (.split [o29x7700, o29x7893, o29x7880,
    o29x1678, o29x7883, o29x2220, o29x7896] q29x7f1_part_0117 q29x7f1_part_0118 q29x7f1_part_0119
    q29x7f1_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0122 : Tree := (.split [o29x1486, o29x7805, o29x7754,
    o29x1894, o29x1733, o29x7806, o29x1689, o29x7886,
   o29x1988, o29x7887, o29x2044, o29x7810, o29x7888, o29x1782, o29x7889, o29x1981, o29x7890,
   o29x1990, o29x1728, o29x2242, o29x2091, o29x7872, o29x2333, o29x7873, o29x1722, o29x2246,
   o29x1622, o29x7891, o29x2007, o29x7874, o29x2296, o29x1991, o29x2320, o29x7892] q29x7f1_part_0106
    q29x7f1_part_0111 q29x7f1_part_0116 q29x7f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0123 : Tree := (.leaf [o29x7759, o29x1914, o29x7839])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0124 : Tree := (.leaf [o29x1579,o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0125 : Tree := (.leaf [o29x1579,o29x7759,o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0126 : Tree := (.leaf [o29x2151,o29x1914])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0127 : Tree := (.split [o29x7754, o29x1475, o29x1966,
    o29x7809, o29x1832, o29x2005, o29x7832, o29x7874,
   o29x1979] q29x7f1_part_0123 q29x7f1_part_0124 q29x7f1_part_0125 q29x7f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0128 : Tree := (.leaf [o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0129 : Tree := (.leaf [o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0130 : Tree := (.leaf [o29x1475])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0132 : Tree := (.split [o29x1579,o29x1994] q29x7f1_part_0128
    q29x7f1_part_0129 q29x7f1_part_0130 q29x7f1_part_0131)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0133 : Tree := (.leaf [o29x2070])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0134 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0135 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0136 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0137 : Tree := (.split [o29x1579,o29x1475,o29x7890,o29x2214]
    q29x7f1_part_0133 q29x7f1_part_0134 q29x7f1_part_0135 q29x7f1_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0138 : Tree := (.leaf [o29x7880, o29x1966, o29x7809,
    o29x1728, o29x1722, o29x7881,
   o29x1979])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0139 : Tree := (.leaf [o29x1994])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0140 : Tree := (.leaf [o29x1579,o29x2214])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0141 : Tree := (.leaf
    [o29x7893,o29x7880,o29x7809,o29x1728,o29x1722,o29x7891,o29x1991])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0142 : Tree := (.split [o29x7754, o29x2151, o29x1832,
    o29x7764, o29x1914, o29x2005, o29x7874, o29x7883,
   o29x7892, o29x2283] q29x7f1_part_0138 q29x7f1_part_0139 q29x7f1_part_0140 q29x7f1_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0143 : Tree := (.split [o29x1486, o29x7805, o29x7807,
    o29x1733, o29x7806, o29x1988, o29x7757, o29x1607,
   o29x2044, o29x7810, o29x1782, o29x7889, o29x7811, o29x1981, o29x1995, o29x1990, o29x2057,
   o29x2091, o29x7872, o29x2255, o29x7878, o29x7873, o29x7894, o29x1752, o29x7885, o29x2246,
   o29x7897, o29x7898, o29x7899, o29x7879, o29x2320, o29x7801, o29x1569, o29x7884, o29x2220]
    q29x7f1_part_0127 q29x7f1_part_0132 q29x7f1_part_0137 q29x7f1_part_0142)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0144 : Tree := (.leaf [o29x7807, o29x7755,
   o29x7878])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0145 : Tree := (.leaf [o29x1990,o29x2057,o29x7891])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0146 : Tree := (.leaf [o29x7807,o29x7878])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0147 : Tree := (.leaf [o29x2110,o29x7896])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0148 : Tree := (.split [o29x1741, o29x2242, o29x1752,
    o29x1836, o29x7820, o29x7909] q29x7f1_part_0144 q29x7f1_part_0145 q29x7f1_part_0146
    q29x7f1_part_0147)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0149 : Tree := (.leaf [o29x2057,o29x1752])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0150 : Tree := (.leaf [o29x2057])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0151 : Tree := (.leaf [o29x1894])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0153 : Tree := (.split [o29x7700,o29x1689,o29x7891]
    q29x7f1_part_0149 q29x7f1_part_0150 q29x7f1_part_0151 q29x7f1_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0155 : Tree := (.leaf [o29x7752,o29x1991])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0158 : Tree := (.split
    [o29x7807,o29x1689,o29x1741,o29x1990,o29x1752] q29x7f1_part_0154 q29x7f1_part_0155
    q29x7f1_part_0156 q29x7f1_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0159 : Tree := (.leaf [o29x7910])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0160 : Tree := (.leaf [o29x7700,o29x7910,o29x7891])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0161 : Tree := (.leaf [o29x7700,o29x1752,o29x7891])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0162 : Tree := (.leaf [o29x7700,o29x7910,o29x2323])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0163 : Tree := (.split
    [o29x1689,o29x2110,o29x2242,o29x1836,o29x2100,o29x7909,o29x7896] q29x7f1_part_0159
    q29x7f1_part_0160 q29x7f1_part_0161 q29x7f1_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0164 : Tree := (.split [o29x1486, o29x7805, o29x7754,
    o29x1733, o29x7806, o29x1859, o29x7880, o29x1688,
   o29x1988, o29x7809, o29x1737, o29x1978, o29x2044, o29x7871, o29x7890, o29x7900, o29x1728,
   o29x7808, o29x2151, o29x7901, o29x7764, o29x7872, o29x7902, o29x1914, o29x2005, o29x1722,
   o29x7885, o29x1753, o29x2379, o29x7903, o29x7881, o29x2006, o29x7904, o29x7883, o29x2320,
   o29x7905, o29x1847, o29x7882, o29x7906, o29x2220, o29x2283, o29x7907, o29x7908] q29x7f1_part_0148
    q29x7f1_part_0153 q29x7f1_part_0158 q29x7f1_part_0163)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0165 : Tree := (.split [o29x7848, o29x7849, o29x1869,
    o29x7850, o29x1739, o29x7851, o29x1922, o29x1824,
   o29x1923, o29x1781, o29x1873, o29x7825, o29x7760, o29x1874, o29x7852, o29x7830, o29x7853,
   o29x1875, o29x7827, o29x7763, o29x7812, o29x7854, o29x1927, o29x1749, o29x1789, o29x7831,
   o29x7855, o29x1928, o29x7856, o29x7765, o29x7857, o29x1931, o29x7858, o29x7859, o29x1933,
   o29x1897, o29x1884, o29x7860, o29x1935, o29x1889, o29x7861, o29x7862, o29x1939, o29x1942,
   o29x1944, o29x1948, o29x7840, o29x7863, o29x2438, o29x1950, o29x7864, o29x7865, o29x1952,
   o29x7866, o29x7867, o29x7868, o29x2104, o29x1955, o29x1956, o29x1958, o29x7781, o29x1959,
   o29x7869, o29x1900, o29x1962, o29x7870] q29x7f1_part_0101 q29x7f1_part_0122 q29x7f1_part_0143
    q29x7f1_part_0164)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0166 : Tree := (.leaf [o29x1294, o29x7645])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0167 : Tree := (.leaf [o29x7754,o29x1741,o29x7922])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0168 : Tree := (.leaf [o29x1246,o29x1612])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0169 : Tree := (.leaf [o29x1294,o29x7645])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0170 : Tree := (.split [o29x1242, o29x1994,
   o29x7630, o29x7588, o29x7590, o29x7755, o29x1911, o29x7764, o29x1887, o29x2055, o29x1759]
    q29x7f1_part_0166 q29x7f1_part_0167 q29x7f1_part_0168 q29x7f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0171 : Tree := (.leaf [o29x1994, o29x7630, o29x7588,
   o29x7927, o29x7764, o29x1887, o29x2375, o29x1857])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0172 : Tree := (.leaf [o29x7630, o29x7849, o29x7588,
    o29x1475, o29x7888, o29x7928, o29x7844, o29x7927,
   o29x1832, o29x7929, o29x1887])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0173 : Tree := (.leaf
    [o29x1994,o29x7630,o29x7588,o29x1475,o29x1607,o29x7927,o29x1887,o29x2375])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0174 : Tree := (.leaf [o29x7754, o29x7630, o29x7588,
    o29x7755, o29x1788, o29x1832, o29x7764, o29x7814,
   o29x7768, o29x1887, o29x1793, o29x2375])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0175 : Tree := (.split [o29x7757, o29x2044, o29x1741,
    o29x1598, o29x7812, o29x1595, o29x7831, o29x7855,
   o29x1612, o29x1752, o29x7923, o29x7924, o29x7925, o29x2065, o29x2046, o29x2049, o29x1942,
   o29x2051, o29x7783, o29x7822, o29x7926, o29x1962] q29x7f1_part_0171 q29x7f1_part_0172
    q29x7f1_part_0173 q29x7f1_part_0174)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0177 : Tree := (.leaf [o29x1475,o29x1607,o29x2044,o29x7855])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0178 : Tree := (.leaf [o29x1475,o29x1607,o29x2044,o29x7930])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0180 : Tree := (.split [o29x1242, o29x1994, o29x7630,
    o29x7588, o29x1612, o29x1346, o29x7924, o29x1887,
   o29x2055, o29x1392] q29x7f1_part_0176 q29x7f1_part_0177 q29x7f1_part_0178 q29x7f1_part_0179)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0181 : Tree := (.leaf [o29x1242, o29x1994, o29x1294,
    o29x7645])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0182 : Tree := (.leaf [o29x1595, o29x7831, o29x7855,
    o29x1752, o29x7924, o29x2049, o29x1942, o29x7922,
   o29x1944, o29x7926])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0183 : Tree := (.leaf
    [o29x1242,o29x1994,o29x7630,o29x7831,o29x7924,o29x7922,o29x1944])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0184 : Tree := (.leaf
    [o29x1294,o29x7645,o29x7808,o29x2049,o29x1802,o29x2061])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0185 : Tree := (.split [o29x7754, o29x7588, o29x7755,
    o29x1739, o29x1741, o29x7761, o29x7836, o29x7812,
   o29x1788, o29x1832, o29x7764, o29x7814, o29x7768, o29x1887, o29x1793, o29x2375, o29x7783]
    q29x7f1_part_0181 q29x7f1_part_0182 q29x7f1_part_0183 q29x7f1_part_0184)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0186 : Tree := (.split [o29x7843, o29x1549, o29x7756,
    o29x1735, o29x7916, o29x7758, o29x1782, o29x7811,
   o29x7760, o29x1981, o29x2029, o29x1829, o29x7901, o29x1748, o29x1749, o29x1789, o29x7917,
   o29x2255, o29x7793, o29x7918, o29x7766, o29x7794, o29x1836, o29x7769, o29x7770, o29x7771,
   o29x2033, o29x1838, o29x7919, o29x7772, o29x2256, o29x1845, o29x7773, o29x7775, o29x2160,
   o29x7819, o29x7863, o29x1569, o29x1800, o29x7839, o29x2034, o29x2036, o29x7920, o29x2262,
   o29x7784, o29x7921, o29x1901, o29x1545, o29x1812, o29x2189] q29x7f1_part_0170 q29x7f1_part_0175
    q29x7f1_part_0180 q29x7f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0187 : Tree := (.leaf [o29x7630, o29x2070, o29x1832,
   o29x7793, o29x7766, o29x1800, o29x2262, o29x7921, o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0188 : Tree := (.leaf
    [o29x1579,o29x2070,o29x1869,o29x7889,o29x7936,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0189 : Tree := (.leaf
    [o29x7630,o29x2070,o29x7886,o29x7889,o29x7766,o29x1800,o29x7783,o29x7921,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0190 : Tree := (.leaf
    [o29x1869,o29x7758,o29x1748,o29x1788,o29x7937,o29x1832,o29x7793,o29x7766,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0191 : Tree := (.split [o29x1549,
   o29x1529, o29x1741, o29x7812, o29x1595, o29x7929, o29x1535, o29x7924, o29x1836, o29x1838,
   o29x2257, o29x7935, o29x2036, o29x1901, o29x1855] q29x7f1_part_0187 q29x7f1_part_0188
    q29x7f1_part_0189 q29x7f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0192 : Tree := (.leaf [o29x1901, o29x1855])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0194 : Tree := (.leaf [o29x1901,o29x1855])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0195 : Tree := (.leaf [o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0196 : Tree := (.split [o29x1579, o29x2070, o29x1869,
    o29x7889, o29x7825, o29x1874, o29x7936, o29x7830,
   o29x1595] q29x7f1_part_0192 q29x7f1_part_0193 q29x7f1_part_0194 q29x7f1_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0197 : Tree := (.leaf [o29x1549, o29x7936, o29x1800,
    o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0198 : Tree := (.leaf [o29x1869,o29x1874,o29x7936])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0199 : Tree := (.leaf [o29x7936,o29x1495,o29x2189])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0200 : Tree := (.leaf [o29x1869,o29x1874,o29x7936])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0201 : Tree := (.split [o29x1579, o29x2070, o29x7889,
    o29x1595, o29x1535, o29x2176, o29x7924, o29x2257,
   o29x1799, o29x1901, o29x1855] q29x7f1_part_0197 q29x7f1_part_0198 q29x7f1_part_0199
    q29x7f1_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0202 : Tree := (.leaf [o29x7754, o29x1549, o29x2091,
    o29x7873, o29x1836, o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0203 : Tree := (.leaf [o29x1579,o29x1988])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0204 : Tree := (.leaf [o29x1579,o29x1549,o29x1595,o29x1901])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0205 : Tree := (.leaf
    [o29x7754,o29x1549,o29x1988,o29x2091,o29x7873,o29x1836])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0206 : Tree := (.split [o29x1529, o29x1869, o29x1741,
    o29x7889, o29x7825, o29x1874, o29x1990, o29x7936,
   o29x7812, o29x7854, o29x7937, o29x1832, o29x7872, o29x1535, o29x7924, o29x1935, o29x1838,
   o29x1855] q29x7f1_part_0202 q29x7f1_part_0203 q29x7f1_part_0204 q29x7f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0207 : Tree := (.split [o29x7849, o29x1475, o29x7843,
    o29x7757, o29x7850, o29x7916, o29x1607, o29x2044,
   o29x1781, o29x1782, o29x1873, o29x7811, o29x7760, o29x1981, o29x2243, o29x7931, o29x1875,
   o29x1567, o29x1749, o29x7831, o29x7917, o29x7855, o29x1928, o29x2255, o29x7878, o29x1752,
   o29x7885, o29x1933, o29x1897, o29x1884, o29x2065, o29x1983, o29x7899, o29x7932, o29x1889,
   o29x7919, o29x7879, o29x2049, o29x2270, o29x7922, o29x2248, o29x7840, o29x1569, o29x7839,
   o29x7868, o29x2104, o29x1955, o29x7920, o29x7933, o29x1962, o29x7934] q29x7f1_part_0191
    q29x7f1_part_0196 q29x7f1_part_0201 q29x7f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0208 : Tree := (.leaf [o29x1242, o29x7588, o29x7756,
    o29x1887, o29x2055])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0209 : Tree := (.leaf [o29x7849,o29x7928])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0210 : Tree := (.leaf
    [o29x7849,o29x7928,o29x1480,o29x2375,o29x7784])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0211 : Tree := (.leaf
    [o29x7588,o29x7928,o29x1887,o29x2375,o29x7784])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0212 : Tree := (.split [o29x1735,
   o29x7811, o29x7855, o29x7793, o29x7918, o29x7930, o29x7773, o29x2051, o29x7921] q29x7f1_part_0208
    q29x7f1_part_0209 q29x7f1_part_0210 q29x7f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0213 : Tree := (.leaf [o29x7766])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0214 : Tree := (.leaf [o29x7868])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0216 : Tree := (.leaf [o29x7766,o29x7868])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0217 : Tree := (.split
    [o29x1579,o29x7849,o29x1873,o29x7811,o29x7921] q29x7f1_part_0213 q29x7f1_part_0214
    q29x7f1_part_0215 q29x7f1_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0218 : Tree := (.leaf [o29x7793,
   o29x7918, o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0219 : Tree := (.leaf [o29x1579])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0220 : Tree := (.leaf [o29x1769])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0221 : Tree := (.leaf [o29x7757,o29x7878,o29x1769])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0222 : Tree := (.split [o29x7849, o29x7928, o29x7811,
    o29x1480, o29x7930, o29x2051, o29x7921] q29x7f1_part_0218 q29x7f1_part_0219 q29x7f1_part_0220
    q29x7f1_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0223 : Tree := (.leaf [o29x7784])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0224 : Tree := (.leaf [o29x7899])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0225 : Tree := (.leaf [o29x7930,o29x7899])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0226 : Tree := (.leaf [o29x1741,o29x7784])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0227 : Tree := (.split [o29x7849, o29x7757, o29x7850,
    o29x7928, o29x7811, o29x7793, o29x7766, o29x1942,
   o29x2051, o29x1902] q29x7f1_part_0223 q29x7f1_part_0224 q29x7f1_part_0225 q29x7f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0228 : Tree := (.split [o29x1994, o29x7630, o29x1475,
    o29x7843, o29x1549, o29x7916, o29x1607, o29x2044,
   o29x7938, o29x7888, o29x1981, o29x7939, o29x7852, o29x2029, o29x1598, o29x2074, o29x7831,
   o29x7917, o29x1928, o29x2255, o29x1612, o29x7923, o29x7924, o29x7925, o29x1560, o29x7903,
   o29x7919, o29x2256, o29x7940, o29x7941, o29x2257, o29x7863, o29x1569, o29x1800, o29x7942,
   o29x7839, o29x2036, o29x2271, o29x7920, o29x2262, o29x7926, o29x2189] q29x7f1_part_0212
    q29x7f1_part_0217 q29x7f1_part_0222 q29x7f1_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0229 : Tree := (.leaf [o29x1972,
   o29x7836, o29x1914, o29x1793, o29x1770, o29x1802, o29x7920, o29x7783])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0230 : Tree := (.leaf
    [o29x1869,o29x1972,o29x2044,o29x7830,o29x1875,o29x1914,o29x7924,o29x7925,o29x7920])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0231 : Tree := (.leaf [o29x7924,o29x7925,o29x7922,o29x7920])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0232 : Tree := (.leaf
    [o29x1869,o29x1972,o29x1873,o29x1914,o29x1770,o29x1802,o29x7783,o29x7785])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0233 : Tree := (.split [o29x7588, o29x7843, o29x1549,
    o29x7755,
   o29x7916, o29x7758, o29x2029, o29x7761, o29x7808, o29x7794, o29x7767, o29x7768, o29x7769,
   o29x1887, o29x7771, o29x7772, o29x7820, o29x7839, o29x2034, o29x1901] q29x7f1_part_0229
    q29x7f1_part_0230 q29x7f1_part_0231 q29x7f1_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0234 : Tree := (.leaf [o29x7767, o29x2065, o29x7769,
    o29x7920])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0235 : Tree := (.leaf [o29x7936,o29x7945,o29x7884,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0236 : Tree := (.leaf [o29x7924,o29x7945,o29x7920])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0237 : Tree := (.leaf [o29x7945,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0238 : Tree := (.split [o29x7849, o29x1549, o29x7755,
    o29x1869, o29x1607, o29x2044, o29x1873, o29x1874,
   o29x7830, o29x1875, o29x7808, o29x2091, o29x7878, o29x1914, o29x7766, o29x7873, o29x7898,
   o29x1897, o29x7768, o29x7879, o29x7922, o29x7840, o29x7820, o29x7839, o29x7867] q29x7f1_part_0234
    q29x7f1_part_0235 q29x7f1_part_0236 q29x7f1_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0239 : Tree := (.leaf [o29x7588, o29x7755, o29x1595,
   o29x7768, o29x7769, o29x1887, o29x7921])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0240 : Tree := (.leaf [o29x7849, o29x1869, o29x1607,
    o29x1875, o29x1595, o29x7929, o29x7794, o29x7923,
   o29x7768, o29x7879, o29x2270])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0241 : Tree := (.leaf
    [o29x7849,o29x1607,o29x1595,o29x7929,o29x7794,o29x7923,o29x7879,o29x7921])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0242 : Tree := (.leaf [o29x7849, o29x7755, o29x1869,
    o29x1972, o29x1875, o29x1914, o29x7873, o29x7768,
   o29x7769, o29x1887, o29x7879])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0243 : Tree := (.split [o29x7843, o29x1549, o29x7916,
    o29x2044, o29x7758, o29x1873, o29x7931, o29x7830,
   o29x7917, o29x7766, o29x7924, o29x7925, o29x2065, o29x7772, o29x7922, o29x7941, o29x1800,
   o29x7839, o29x2034, o29x7920, o29x1901, o29x2189] q29x7f1_part_0239 q29x7f1_part_0240
    q29x7f1_part_0241 q29x7f1_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0244 : Tree := (.leaf [o29x7588,
   o29x1549, o29x7916, o29x1781, o29x7845, o29x2086, o29x1887, o29x7785])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0245 : Tree := (.leaf
    [o29x7849,o29x1549,o29x2044,o29x7873,o29x7945,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0246 : Tree := (.leaf
    [o29x7849,o29x1549,o29x7916,o29x2044,o29x7873,o29x2065,o29x7839,o29x7782])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0247 : Tree := (.leaf
    [o29x1781,o29x2091,o29x7873,o29x1887,o29x2320,o29x7945,o29x1956])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0248 : Tree := (.split [o29x7755, o29x1869, o29x1972,
    o29x7758, o29x1873, o29x7825, o29x1874, o29x7830,
   o29x1875, o29x7761, o29x7808, o29x1914, o29x7766, o29x7898, o29x7925, o29x7768, o29x7769,
   o29x7772, o29x7840, o29x1770, o29x7820, o29x7946, o29x1802, o29x7867] q29x7f1_part_0244
    q29x7f1_part_0245 q29x7f1_part_0246 q29x7f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0249 : Tree := (.split [o29x7754, o29x7756, o29x7757,
    o29x7850, o29x1737, o29x1741, o29x1782, o29x7811,
   o29x7760, o29x1829, o29x7812, o29x1748, o29x1788, o29x1749, o29x1832, o29x7831, o29x7764,
   o29x7855, o29x1928, o29x2255, o29x7814, o29x7793, o29x7894, o29x1752, o29x1884, o29x1836,
   o29x7816, o29x7770, o29x7833, o29x7943, o29x2049, o29x1942, o29x7773, o29x1944, o29x7775,
   o29x2160, o29x7819, o29x1847, o29x1569, o29x7935, o29x7829, o29x2036, o29x1971, o29x7944,
   o29x1902, o29x7822, o29x1857, o29x1962] q29x7f1_part_0233 q29x7f1_part_0238 q29x7f1_part_0243
    q29x7f1_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0250 : Tree := (.split [o29x7805, o29x7807, o29x1733,
    o29x1868, o29x1966, o29x7809, o29x1922, o29x7810,
   o29x1825, o29x1742, o29x7759, o29x7911, o29x7826, o29x7842, o29x7827, o29x7792, o29x7828,
   o29x1880, o29x1881, o29x7815, o29x2005, o29x7897, o29x2170, o29x7837, o29x7912, o29x2013,
   o29x7832, o29x2014, o29x7913, o29x2015, o29x7817, o29x7914, o29x2017, o29x1843, o29x1979,
   o29x2019, o29x7801, o29x7915, o29x1948, o29x1846, o29x7864, o29x1850, o29x2001, o29x2022,
   o29x7821, o29x7781, o29x1806, o29x2024, o29x2025, o29x1605, o29x7786, o29x7823, o29x2414]
    q29x7f1_part_0186 q29x7f1_part_0207 q29x7f1_part_0228 q29x7f1_part_0249)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0251 : Tree := (.leaf [o29x7803, o29x1245])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0252 : Tree := (.leaf [o29x7902,o29x7907,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0253 : Tree := (.leaf [o29x7907,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0254 : Tree := (.leaf [o29x1245,o29x2135,o29x7961,o29x7907])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0255 : Tree := (.split [o29x7788,
   o29x1294, o29x7709, o29x7893, o29x1824, o29x7836, o29x7752, o29x7766, o29x7773] q29x7f1_part_0251
    q29x7f1_part_0252 q29x7f1_part_0253 q29x7f1_part_0254)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0256 : Tree := (.leaf [o29x7788, o29x1294, o29x7709,
    o29x7766, o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0257 : Tree := (.leaf
    [o29x7745,o29x1873,o29x1897,o29x7964,o29x7965,o29x1482,o29x7966,o29x1971])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0258 : Tree := (.leaf
    [o29x1294,o29x7709,o29x7758,o29x1873,o29x1971])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0259 : Tree := (.leaf
    [o29x7788,o29x7745,o29x7967,o29x1897,o29x2320,o29x7773,o29x1482,o29x7966])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0260 : Tree := (.split [o29x2124, o29x2125, o29x7893,
    o29x1869, o29x7809, o29x1824, o29x2145, o29x7764,
   o29x2146, o29x7902, o29x2379, o29x7860, o29x7816, o29x1847, o29x7962, o29x7963, o29x7907,
   o29x7908, o29x1726, o29x1675] q29x7f1_part_0256 q29x7f1_part_0257 q29x7f1_part_0258
    q29x7f1_part_0259)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0261 : Tree := (.leaf [o29x7893, o29x7773, o29x2160])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0262 : Tree := (.leaf [o29x1873,o29x7900,o29x2160,o29x1971])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0263 : Tree := (.leaf [o29x7807,o29x2160,o29x1971])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0264 : Tree := (.leaf [o29x7893,o29x7773])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0265 : Tree := (.split [o29x7788, o29x1294, o29x7709,
    o29x1824, o29x7836, o29x7902, o29x7766, o29x7860,
   o29x7907, o29x7908] q29x7f1_part_0261 q29x7f1_part_0262 q29x7f1_part_0263 q29x7f1_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0266 : Tree := (.leaf [o29x1294,
   o29x7766])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0267 : Tree := (.leaf [o29x2146,o29x1269,o29x1847,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0268 : Tree := (.leaf [o29x1294,o29x1824,o29x7766,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0269 : Tree := (.leaf [o29x1748,o29x1269])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0270 : Tree := (.split [o29x7788, o29x7709, o29x7893,
    o29x7643, o29x7809, o29x7836, o29x7752, o29x2309,
   o29x2135, o29x7816, o29x7961, o29x7773, o29x7968, o29x7962, o29x7907] q29x7f1_part_0266
    q29x7f1_part_0267 q29x7f1_part_0268 q29x7f1_part_0269)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0271 : Tree := (.split [o29x7754,
   o29x1821, o29x7880, o29x2110, o29x7755, o29x7756, o29x7757, o29x1735, o29x1778, o29x1737,
   o29x7738, o29x7956, o29x7847, o29x1742, o29x7747, o29x1920, o29x1744, o29x7808, o29x7763,
   o29x7834, o29x1788, o29x1697, o29x1913, o29x7957, o29x2112, o29x7813, o29x7765, o29x1752,
   o29x7603, o29x2113, o29x7857, o29x7958, o29x2114, o29x2287, o29x7959, o29x7883, o29x2373,
   o29x2116, o29x1769, o29x7801, o29x7775, o29x2118, o29x7882, o29x7942, o29x7866, o29x2150,
   o29x7780, o29x1773, o29x7921, o29x2120, o29x7785, o29x7960, o29x7823] q29x7f1_part_0255
    q29x7f1_part_0260 q29x7f1_part_0265 q29x7f1_part_0270)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0272 : Tree := (.leaf [o29x7745, o29x7967, o29x2113,
    o29x7964])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0273 : Tree := (.leaf [o29x7745,o29x7854,o29x7964])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0274 : Tree := (.leaf [o29x7745,o29x7854,o29x7964])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0275 : Tree := (.leaf
    [o29x7680,o29x7745,o29x7854,o29x2113,o29x7683])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0276 : Tree := (.split [o29x7755,
   o29x1824, o29x1742, o29x7760, o29x7747, o29x1788, o29x7813, o29x1752, o29x2114, o29x2287,
   o29x2346, o29x2373, o29x1769, o29x1944, o29x2118, o29x2150, o29x7907, o29x7908] q29x7f1_part_0272
    q29x7f1_part_0273 q29x7f1_part_0274 q29x7f1_part_0275)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0277 : Tree := (.leaf [o29x7755, o29x7745, o29x7747,
   o29x7813, o29x7964, o29x2346, o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0278 : Tree := (.leaf
    [o29x7700,o29x1720,o29x2044,o29x7827,o29x2323,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0279 : Tree := (.leaf
    [o29x7755,o29x2044,o29x7827,o29x7831,o29x2346,o29x2220,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0280 : Tree := (.leaf
    [o29x7755,o29x7745,o29x1720,o29x1502,o29x7683])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0281 : Tree := (.split [o29x7910, o29x1689, o29x1824,
    o29x7760, o29x7890, o29x7974, o29x1749, o29x1944,
   o29x2118, o29x7975, o29x7896, o29x7714, o29x2119] q29x7f1_part_0277 q29x7f1_part_0278
    q29x7f1_part_0279 q29x7f1_part_0280)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0282 : Tree := (.leaf [o29x7747,
   o29x7813, o29x7775, o29x2118, o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0283 : Tree := (.leaf
    [o29x2044,o29x7890,o29x7831,o29x7896,o29x2119])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0284 : Tree := (.leaf
    [o29x2044,o29x2242,o29x2057,o29x7831,o29x7813])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0285 : Tree := (.leaf
    [o29x7747,o29x7813,o29x2346,o29x2118,o29x2150])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0286 : Tree := (.split [o29x7755, o29x1824, o29x7760,
    o29x7854, o29x7974, o29x1749, o29x1752, o29x7964,
   o29x1944, o29x7975, o29x7976, o29x2220, o29x7907, o29x2327, o29x7908] q29x7f1_part_0282
    q29x7f1_part_0283 q29x7f1_part_0284 q29x7f1_part_0285)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0287 : Tree := (.leaf [o29x7967, o29x2287, o29x1769,
    o29x1944])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0288 : Tree := (.leaf
    [o29x7680,o29x1689,o29x7623,o29x1502,o29x1749])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0289 : Tree := (.leaf
    [o29x7680,o29x1689,o29x7890,o29x1749,o29x1944,o29x7907,o29x7908])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0290 : Tree := (.leaf [o29x7720,o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0291 : Tree := (.split [o29x7755, o29x7745, o29x1742,
    o29x7747, o29x7854, o29x7974, o29x7813, o29x1668,
   o29x2114, o29x1678, o29x2346, o29x7683, o29x2118, o29x7942, o29x7975, o29x7896, o29x2150]
    q29x7f1_part_0287 q29x7f1_part_0288 q29x7f1_part_0289 q29x7f1_part_0290)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0292 : Tree := (.split [o29x1486, o29x7754, o29x7880,
    o29x2110, o29x1688, o29x1869, o29x7809, o29x7850,
   o29x7969, o29x1778, o29x1737, o29x2144, o29x1873, o29x7847, o29x7825, o29x7900, o29x2145,
   o29x7808, o29x7834, o29x1927, o29x1789, o29x7764, o29x7957, o29x2146, o29x7970, o29x7902,
   o29x1693, o29x7857, o29x2379, o29x1897, o29x1884, o29x7860, o29x7971, o29x7816, o29x7972,
   o29x7973, o29x7904, o29x7883, o29x2320, o29x7965, o29x7905, o29x7863, o29x1950, o29x1847,
   o29x7882, o29x7909, o29x2391, o29x1952, o29x7963, o29x7966, o29x1955] q29x7f1_part_0276
    q29x7f1_part_0281 q29x7f1_part_0286 q29x7f1_part_0291)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0293 : Tree := (.leaf [o29x7709, o29x1821, o29x7759,
    o29x1913, o29x7603, o29x7883, o29x1771,
   o29x7821, o29x7787, o29x1812])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0294 : Tree := (.leaf
    [o29x7810,o29x1927,o29x1897,o29x7973,o29x7821,o29x1726])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0295 : Tree := (.leaf
    [o29x7590,o29x7810,o29x7759,o29x7790,o29x7773,o29x1771,o29x7821,o29x7787])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0296 : Tree := (.leaf
    [o29x1821,o29x7759,o29x1697,o29x1913,o29x7603,o29x1897,o29x7883,o29x1771])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0297 : Tree := (.split [o29x1294, o29x7807, o29x7880,
    o29x1861,
   o29x7835, o29x7758, o29x1782, o29x7847, o29x1742, o29x7811, o29x2156, o29x7747, o29x7792,
   o29x1748, o29x1749, o29x7766, o29x2113, o29x2157, o29x1983, o29x2160, o29x7777, o29x1675,
   o29x7823] q29x7f1_part_0293 q29x7f1_part_0294 q29x7f1_part_0295 q29x7f1_part_0296)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0298 : Tree := (.leaf [o29x7811, o29x7747])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0299 : Tree := (.leaf [o29x1688,o29x1722,o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0300 : Tree := (.leaf [o29x1688,o29x1966])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0301 : Tree := (.leaf [o29x2110,o29x1688,o29x7747,o29x7883])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0302 : Tree := (.split [o29x1486, o29x7807, o29x7880,
    o29x1922, o29x7810, o29x1782, o29x2156, o29x7792,
   o29x7854, o29x7857, o29x2379, o29x1897, o29x2157, o29x7972, o29x7979, o29x2320, o29x2160]
    q29x7f1_part_0298 q29x7f1_part_0299 q29x7f1_part_0300 q29x7f1_part_0301)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0303 : Tree := (.leaf [o29x1294, o29x7835, o29x7758,
    o29x7759, o29x2156,
   o29x7747, o29x1880, o29x7773, o29x1806, o29x1675])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0304 : Tree := (.leaf [o29x1486,o29x7758,o29x2156])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0305 : Tree := (.leaf [o29x7758, o29x7759, o29x7830,
    o29x1927, o29x7872, o29x7855, o29x1880, o29x7898,
   o29x2014, o29x7913, o29x2320, o29x7773, o29x7801, o29x7829, o29x1806])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0306 : Tree := (.leaf [o29x7880, o29x7835, o29x7758,
    o29x2156, o29x7747, o29x7830, o29x1927, o29x7957,
   o29x1693, o29x7973, o29x2320, o29x7965, o29x1955, o29x2164, o29x1675])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0307 : Tree := (.split [o29x7807, o29x1966, o29x1923,
    o29x7810, o29x1782, o29x7876, o29x7811, o29x1875,
   o29x7842, o29x7845, o29x7761, o29x7827, o29x7792, o29x1748, o29x1749, o29x7831, o29x2255,
   o29x7766, o29x7857, o29x1897, o29x7768, o29x1983, o29x7817, o29x2160, o29x1770, o29x2168,
   o29x1958, o29x7821, o29x7823] q29x7f1_part_0303 q29x7f1_part_0304 q29x7f1_part_0305
    q29x7f1_part_0306)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0308 : Tree := (.leaf [o29x1294, o29x7807, o29x1821,
    o29x2124, o29x1920, o29x7603, o29x2160])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0309 : Tree := (.leaf
    [o29x1486,o29x7810,o29x1749,o29x7972,o29x2320,o29x1950,o29x7981])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0310 : Tree := (.leaf [o29x1294, o29x7807, o29x7810,
    o29x7758, o29x1782, o29x7811, o29x7830, o29x7766,
   o29x7603, o29x1983, o29x2160, o29x7981, o29x2165, o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0311 : Tree := (.leaf
    [o29x1294,o29x1821,o29x2124,o29x2125,o29x1920,o29x1875,o29x1482])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0312 : Tree := (.split [o29x7880, o29x2110, o29x1778,
    o29x7847, o29x1742, o29x7747, o29x2145, o29x1927,
   o29x1697, o29x7957, o29x2112, o29x1693, o29x2113, o29x7857, o29x2379, o29x1897, o29x7979,
   o29x7959, o29x7973, o29x7965, o29x2116, o29x2118, o29x7966, o29x7980, o29x2328, o29x7960,
   o29x1675] q29x7f1_part_0308 q29x7f1_part_0309 q29x7f1_part_0310 q29x7f1_part_0311)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0313 : Tree := (.split [o29x7754, o29x1733, o29x7755,
    o29x1869, o29x7757, o29x7809, o29x1737, o29x1824,
   o29x1741, o29x1873, o29x7825, o29x7760, o29x7977, o29x1744, o29x7900, o29x7808, o29x7834,
   o29x7812, o29x1788, o29x7764, o29x7813, o29x7877, o29x7902, o29x7814, o29x1752, o29x7964,
   o29x1884, o29x7860, o29x7816, o29x2287, o29x7769, o29x2088, o29x2437, o29x1769, o29x2337,
   o29x1944, o29x7775, o29x1948, o29x2382, o29x1847, o29x7882, o29x2220, o29x7780, o29x1971,
   o29x7907, o29x7908, o29x1857, o29x7978] q29x7f1_part_0297 q29x7f1_part_0302 q29x7f1_part_0307
    q29x7f1_part_0312)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0314 : Tree := (.leaf [o29x7720, o29x7788, o29x7709,
    o29x7987])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0315 : Tree := (.leaf
    [o29x7720,o29x7680,o29x7754,o29x1678,o29x1950])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0316 : Tree := (.leaf
    [o29x7720,o29x7788,o29x7988,o29x1847,o29x7968])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0317 : Tree := (.leaf [o29x7720,o29x7788,o29x7680,o29x7989])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0318 : Tree := (.split [o29x1821, o29x7738, o29x7956,
   o29x1716, o29x7808, o29x7752, o29x7983, o29x7984, o29x7726, o29x7603, o29x2378, o29x1629,
   o29x7959, o29x7961, o29x7985, o29x7780, o29x7986, o29x2120, o29x7697, o29x7823] q29x7f1_part_0314
    q29x7f1_part_0315 q29x7f1_part_0316 q29x7f1_part_0317)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0319 : Tree := (.leaf
    [o29x7720,o29x1486,o29x7680,o29x7754,o29x1873,o29x1678,o29x1950])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0320 : Tree := (.leaf [o29x1821, o29x7956, o29x1716,
    o29x7726, o29x2378, o29x7961,
   o29x7697, o29x7823])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0321 : Tree := (.leaf
    [o29x1486,o29x7680,o29x1688,o29x1678,o29x7683,o29x1944])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0322 : Tree := (.leaf
    [o29x1824,o29x2117,o29x1944,o29x1971,o29x2164])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0323 : Tree := (.leaf [o29x7720,o29x7680])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0324 : Tree := (.split [o29x7754, o29x1869, o29x7738,
    o29x1873, o29x7808, o29x1788, o29x7603, o29x2287,
   o29x7959, o29x2346, o29x7965, o29x1769, o29x7988, o29x1847, o29x7780, o29x7966, o29x7907,
   o29x7908, o29x2120] q29x7f1_part_0320 q29x7f1_part_0321 q29x7f1_part_0322 q29x7f1_part_0323)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0325 : Tree := (.leaf [o29x7986])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0326 : Tree := (.leaf [o29x1486])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0327 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0328 : Tree := (.leaf [o29x7991,o29x7986])
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0329 : Tree := (.split [o29x7720, o29x7680, o29x7754,
    o29x1716, o29x7752, o29x1678, o29x7988, o29x7990] q29x7f1_part_0325 q29x7f1_part_0326
    q29x7f1_part_0327 q29x7f1_part_0328)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0330 : Tree := (.split [o29x2124, o29x2125, o29x7893,
    o29x2123, o29x2110, o29x7755, o29x7756, o29x7757,
   o29x7809, o29x7850, o29x1778, o29x1737, o29x1664, o29x7745, o29x7847, o29x1742, o29x7747,
   o29x1920, o29x1744, o29x2145, o29x2345, o29x1697, o29x1913, o29x7764, o29x7957, o29x2146,
   o29x2112, o29x7813, o29x2309, o29x2135, o29x7967, o29x2113, o29x2114, o29x2379, o29x1897,
   o29x7860, o29x7971, o29x7816, o29x1651, o29x7973, o29x7883, o29x2373, o29x7818, o29x2320,
   o29x7982, o29x1482, o29x7775, o29x2118, o29x7882, o29x7942, o29x2391, o29x7962, o29x7963,
   o29x2150, o29x1773, o29x1726, o29x7960, o29x1675] q29x7f1_part_0318 q29x7f1_part_0319
    q29x7f1_part_0324 q29x7f1_part_0329)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0331 : Tree := (.split [o29x1820, o29x7806, o29x1859,
    o29x1739, o29x2092, o29x1974, o29x1781, o29x1874,
   o29x7871, o29x7852, o29x7853, o29x7762, o29x1866, o29x7901, o29x1832, o29x1877, o29x1969,
   o29x7947, o29x7793, o29x7948, o29x1914, o29x2005, o29x1753, o29x7949, o29x1833, o29x1883,
   o29x1836, o29x1888, o29x7950, o29x7951, o29x7861, o29x7874, o29x7952, o29x2099, o29x2436,
   o29x1844, o29x2100, o29x1942, o29x7840, o29x7820, o29x7953, o29x7892, o29x7865, o29x2283,
   o29x2104, o29x1956, o29x7954, o29x7955, o29x2107, o29x7822, o29x2109] q29x7f1_part_0271
    q29x7f1_part_0292 q29x7f1_part_0313 q29x7f1_part_0330)
/-- Generated certificate helper. -/
noncomputable def q29x7f1_part_0332 : Tree := (.split [] q29x7f1_part_0080 q29x7f1_part_0165
    q29x7f1_part_0250 q29x7f1_part_0331)

/-- Generated certificate tree. -/
noncomputable def q29x7f1 : Tree := q29x7f1_part_0332
theorem okq29x7f1 : (covered 29 dirs29 (3, 3, 5) (-1, 0, 0) (0, 1, 1) q29x7f1 |||
  (sunMask% [
      "208z159/44z166/9006z30/200cz11/81z28/2z133/4z56/186z11/2z13/1z79/10140028z20/8",
      "z48/44z31/68z12/a001400000001z149/814522000204z29/452a0000091z10/40002a000281z",
      "67/c01021080108z15/40000000002z442/1089z50/1008z16/64z24/8z22/8z54/2z112/201z2",
      "0/10000000001000048z24/12z38/4z30/4z128/100020000008z69/8z89/8z34/4014az42/1z1",
      "4/9z10/102z20/280040002z292/4z181/3z63/2z225/84b488z11/8z15/1242z23/1211z10/42",
      "00000280008z37/48a040b20810000000410448000002882040000064132000012081114080000",
      "0000a6400000000081000c800002z37/b19z36/319000008c8064000000000901z43/8202z23/3",
      "0100d0006z10/1400208z312/1080000080002z82/195080000020000az11/40001z160/10dz45",
      "/2cz12/5018004z33/1202z28/191102444022200000000011z11/4z157/40cz48/3z15/2z264/",
      "1z46/2z37/8z52/1z52/404z34/2z57/8z19/603z16/2180080400046z17/182z17/8z144/8z14",
      "9/82z124/4z319/2z22/8z166/10000000028000040000000024z10/4z370/1004z34/2z82/160",
      "5000000001c0a00a008008140101401z33/2z252/22z11/1z16/4z71/11002004c00c800000006",
      "004z13/80190001z17/4z20/2404z33/1z25/1z199/17412z12/52200130000000078201410041",
      "201080090000000020000002z59/7000000000600008z173/10020101z21/84z275/12912z71/8",
      "0000000902000224000000800002z18/82z53/6z19/1z16/100024z17/212z19/1010800084z21",
      "/2z10/4000008z86/5z14/4z240/402a4z31/9z21/4z20/20000024000008z76/1001z14/2z501",
      "/1z28/402z257/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
