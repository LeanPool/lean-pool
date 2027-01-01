/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x9f3` for the tripleq19x9face3 case. -/
noncomputable def q19x9f3Part0000 : Tree := (.leaf [o19x2344, o19x6086, o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0001 : Tree := (.leaf [o19x1903,o19x6086,o19x1863])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0002 : Tree := (.leaf [o19x2344,o19x6353])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0003 : Tree := (.leaf [o19x2344,o19x6354])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0004 : Tree := (.split [o19x6054, o19x6047, o19x1669,
    o19x6024, o19x1733, o19x6182, o19x6026, o19x6083,
    o19x6204, o19x6351, o19x1836, o19x6069, o19x6352] q19x9f3Part0000 q19x9f3Part0001
    q19x9f3Part0002 q19x9f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0005 : Tree := (.leaf [o19x6086, o19x6047, o19x1955,
    o19x6024, o19x6182, o19x6136, o19x6204])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0006 : Tree := (.leaf
    [o19x6086,o19x6047,o19x1955,o19x6136,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0007 : Tree := (.leaf [o19x6047,o19x6136,o19x6204,o19x6093])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0008 : Tree := (.leaf
    [o19x6047,o19x6024,o19x6182,o19x6136,o19x2434,o19x6204,o19x6352])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0009 : Tree := (.split [o19x1903, o19x6353, o19x6054,
    o19x1669, o19x1733, o19x1863, o19x6026, o19x6351,
   o19x6069] q19x9f3Part0005 q19x9f3Part0006 q19x9f3Part0007 q19x9f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0010 : Tree := (.leaf [o19x2344, o19x1669, o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0011 : Tree := (.leaf [o19x1928,o19x1669,o19x6026,o19x6136])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0012 : Tree := (.leaf [o19x2344,o19x1928,o19x6136,o19x2469])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0013 : Tree := (.leaf [o19x2344,o19x1928,o19x1669,o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0014 : Tree := (.split [o19x1903, o19x6353, o19x6246,
    o19x2434, o19x6204, o19x2485, o19x6069, o19x6354,
   o19x6355] q19x9f3Part0010 q19x9f3Part0011 q19x9f3Part0012 q19x9f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0015 : Tree := (.leaf [o19x6351, o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0016 : Tree := (.leaf [o19x6351,o19x1836,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0018 : Tree := (.leaf [o19x2520])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0019 : Tree := (.split [o19x2344, o19x6353, o19x6246,
    o19x6047, o19x1669, o19x6083, o19x6204, o19x2485] q19x9f3Part0015 q19x9f3Part0016
    q19x9f3Part0017 q19x9f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0020 : Tree := (.split [o19x6050,
    o19x2030, o19x2369, o19x6045, o19x6057, o19x1706, o19x6298, o19x6119, o19x6191, o19x6200,
    o19x6131, o19x1827, o19x6152, o19x2033, o19x2034, o19x1829, o19x2019, o19x2432, o19x1831,
    o19x2025, o19x2460, o19x1884, o19x6032, o19x1681, o19x6347, o19x6348, o19x6120, o19x1882,
    o19x1689, o19x6190, o19x6082, o19x6197, o19x6198, o19x6349, o19x2436, o19x6350, o19x6097]
    q19x9f3Part0004 q19x9f3Part0009 q19x9f3Part0014 q19x9f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0021 : Tree := (.leaf [o19x6045, o19x6086, o19x6353,
    o19x1669, o19x1828, o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0022 : Tree := (.leaf [o19x1847,o19x6139,o19x1828,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0023 : Tree := (.leaf
    [o19x2240,o19x6353,o19x6246,o19x6139,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0024 : Tree := (.leaf
    [o19x6045,o19x6353,o19x6246,o19x1828,o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0025 : Tree := (.split [o19x2030, o19x2369, o19x6057,
    o19x1706, o19x2031,
   o19x6119, o19x6200, o19x1955, o19x1733, o19x2034, o19x1829, o19x1999, o19x6093, o19x1689,
   o19x1821, o19x2533] q19x9f3Part0021 q19x9f3Part0022 q19x9f3Part0023 q19x9f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0026 : Tree := (.leaf [o19x6086, o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0027 : Tree := (.leaf [o19x6086,o19x1714])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0028 : Tree := (.leaf [o19x6246])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0029 : Tree := (.leaf [o19x6246,o19x6032])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0030 : Tree := (.split [o19x1847, o19x1656, o19x1706,
    o19x6054, o19x1790, o19x6139, o19x6152, o19x1733,
   o19x1828, o19x6111, o19x1799, o19x6090, o19x6093, o19x2014] q19x9f3Part0026 q19x9f3Part0027
    q19x9f3Part0028 q19x9f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0031 : Tree := (.leaf [o19x1656, o19x6298,
   o19x6054, o19x1790, o19x6152, o19x1733, o19x6359, o19x6111, o19x6032, o19x2014, o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0032 : Tree := (.leaf
    [o19x1847,o19x1656,o19x6054,o19x1790,o19x6152,o19x1733,o19x1828,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0033 : Tree := (.leaf
    [o19x1847,o19x1656,o19x6152,o19x6111,o19x2434,o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0034 : Tree := (.leaf [o19x1706, o19x6298, o19x6119,
    o19x6152, o19x6359, o19x2164, o19x2434, o19x6296,
   o19x6032, o19x6349, o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0035 : Tree := (.split [o19x2240, o19x6353, o19x6246,
    o19x6200, o19x6139, o19x6357, o19x6358, o19x2469,
   o19x6090, o19x1854, o19x1999, o19x2235, o19x6093, o19x6355] q19x9f3Part0031 q19x9f3Part0032
    q19x9f3Part0033 q19x9f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0036 : Tree := (.leaf [o19x2030, o19x6045, o19x1733,
    o19x6026, o19x1829,
   o19x2434, o19x1999, o19x6204, o19x6197, o19x6354, o19x2533])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0037 : Tree := (.leaf [o19x2030,o19x2240,o19x1733,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0038 : Tree := (.leaf [o19x2240,o19x1999,o19x6348])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0039 : Tree := (.leaf
    [o19x2030,o19x2434,o19x6204,o19x6348,o19x6197,o19x6354])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0040 : Tree := (.split [o19x6247, o19x1706, o19x6298,
    o19x6119, o19x6353, o19x6246, o19x6200, o19x6152,
   o19x6359, o19x2034, o19x6358, o19x2469, o19x6032, o19x6093, o19x1689, o19x2014, o19x6202,
   o19x6349, o19x6355, o19x2436] q19x9f3Part0036 q19x9f3Part0037 q19x9f3Part0038
    q19x9f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0041 : Tree := (.split [o19x6050, o19x1928, o19x1903,
    o19x6127, o19x1659, o19x6131, o19x6140, o19x1827,
   o19x1863, o19x6061, o19x1794, o19x2019, o19x1831, o19x6136, o19x2460, o19x6089, o19x2475,
   o19x1681, o19x6356, o19x6120, o19x2485, o19x6069, o19x1882, o19x1880, o19x1746, o19x1817,
   o19x6190, o19x6097, o19x1823] q19x9f3Part0025 q19x9f3Part0030 q19x9f3Part0035
    q19x9f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0042 : Tree := (.leaf [o19x2030, o19x6057, o19x1681,
    o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0043 : Tree := (.leaf [o19x2240,o19x1681])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0044 : Tree := (.leaf [o19x2240,o19x6366,o19x6300])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0045 : Tree := (.leaf [o19x6235,o19x2240,o19x6300,o19x2353])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0046 : Tree := (.split [o19x2344, o19x6050, o19x6247,
    o19x1706, o19x6298, o19x6119,
   o19x1794, o19x2019, o19x6365, o19x6032, o19x6347, o19x6204, o19x6348, o19x6190, o19x6354,
   o19x6097] q19x9f3Part0042 q19x9f3Part0043 q19x9f3Part0044 q19x9f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0047 : Tree := (.leaf [o19x1706,
   o19x6298, o19x2164, o19x6090, o19x6032, o19x6069, o19x6190, o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0048 : Tree := (.leaf
    [o19x1656,o19x6139,o19x6111,o19x6090,o19x1854,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0049 : Tree := (.leaf [o19x2267,o19x1656,o19x1854,o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0050 : Tree := (.leaf [o19x2344,o19x6298,o19x2164])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0051 : Tree := (.split [o19x6050, o19x2240, o19x6366,
    o19x6300, o19x6359, o19x1831, o19x6136, o19x6089,
   o19x6365, o19x6347, o19x6356, o19x2235, o19x2190, o19x1855, o19x6180] q19x9f3Part0047
    q19x9f3Part0048 q19x9f3Part0049 q19x9f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0052 : Tree := (.leaf [o19x6235, o19x1729, o19x6298,
    o19x6024, o19x2164,
   o19x1831])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0053 : Tree := (.leaf [o19x6050,o19x1855])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0054 : Tree := (.leaf
    [o19x6235,o19x6112,o19x2041,o19x2206,o19x2164,o19x6257,o19x6368,o19x6369,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0055 : Tree := (.leaf
    [o19x6235,o19x6298,o19x6024,o19x2206,o19x2164,o19x6257,o19x1816,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0056 : Tree := (.split [o19x2344, o19x1847, o19x2252,
    o19x6366, o19x6106, o19x6300, o19x2160, o19x2141,
   o19x6367, o19x2197, o19x6180] q19x9f3Part0052 q19x9f3Part0053 q19x9f3Part0054
    q19x9f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0057 : Tree := (.leaf [o19x1729, o19x1706, o19x6119,
    o19x2206,
   o19x6347, o19x6370, o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0058 : Tree := (.leaf [o19x1729,o19x1706,o19x6119,o19x6347])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0059 : Tree := (.leaf
    [o19x1847,o19x1729,o19x2252,o19x2206,o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0060 : Tree := (.leaf
    [o19x1847,o19x2252,o19x2206,o19x2053,o19x6370,o19x2324,o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0061 : Tree := (.split [o19x6235, o19x6206, o19x2240,
    o19x6247, o19x6298, o19x6366, o19x6300, o19x2103,
   o19x1831, o19x6032, o19x6348, o19x2190] q19x9f3Part0057 q19x9f3Part0058 q19x9f3Part0059
    q19x9f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0062 : Tree := (.split [o19x1928, o19x1903, o19x6127,
    o19x6353, o19x6246, o19x6200, o19x6131, o19x6360,
   o19x6118, o19x6061, o19x2034, o19x1889, o19x2432, o19x2469, o19x2460, o19x2434, o19x2444,
   o19x6296, o19x6083, o19x2474, o19x6361, o19x2475, o19x2472, o19x1742, o19x2435, o19x6092,
   o19x6120, o19x2485, o19x1882, o19x2501, o19x6362, o19x6355, o19x2436, o19x6363, o19x6364,
   o19x6304, o19x6305] q19x9f3Part0046 q19x9f3Part0051 q19x9f3Part0056 q19x9f3Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0063 : Tree := (.leaf [o19x1701, o19x1710, o19x1669,
    o19x6373])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0064 : Tree := (.leaf [o19x6050,o19x1928,o19x1669,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0065 : Tree := (.leaf [o19x1928,o19x1710,o19x6373])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0066 : Tree := (.leaf
    [o19x1710,o19x2103,o19x1669,o19x6374,o19x2335])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0067 : Tree := (.split [o19x6235, o19x6085, o19x6045,
   o19x6057, o19x6372, o19x1935, o19x6370, o19x6120, o19x6190, o19x6082, o19x2520, o19x6197]
    q19x9f3Part0063 q19x9f3Part0064 q19x9f3Part0065 q19x9f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0068 : Tree := (.leaf [o19x6050, o19x6152, o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0069 : Tree := (.leaf [o19x6050,o19x1903,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0070 : Tree := (.leaf
    [o19x6235,o19x6296,o19x1895,o19x2353,o19x6370,o19x2190,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0071 : Tree := (.leaf
    [o19x6235,o19x6296,o19x2353,o19x6370,o19x6373,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0072 : Tree := (.split [o19x1928, o19x1729, o19x6045,
    o19x6057, o19x6372, o19x6028, o19x2469, o19x6092,
   o19x6120, o19x6190, o19x6197] q19x9f3Part0068 q19x9f3Part0069 q19x9f3Part0070
    q19x9f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0073 : Tree := (.leaf [o19x6057,
   o19x1710, o19x6372, o19x6092, o19x6190, o19x6197, o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0074 : Tree := (.leaf [o19x6057,o19x6372,o19x6092])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0075 : Tree := (.leaf [o19x2163,o19x6092])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0076 : Tree := (.leaf
    [o19x6045,o19x6057,o19x1710,o19x2163,o19x6372,o19x2058,o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0077 : Tree := (.split [o19x6235, o19x1928, o19x2103,
    o19x2375, o19x2206, o19x2469, o19x6296, o19x2475,
   o19x6374, o19x2353, o19x6370, o19x6120, o19x2324, o19x2335, o19x6369] q19x9f3Part0073
    q19x9f3Part0074 q19x9f3Part0075 q19x9f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0078 : Tree := (.leaf [o19x2088, o19x1669, o19x2183])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0079 : Tree := (.leaf [o19x2469,o19x6296,o19x6120])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0080 : Tree := (.leaf [o19x2163,o19x2183,o19x6296,o19x2190])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0081 : Tree := (.leaf [o19x6242,o19x2163,o19x6296])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0082 : Tree := (.split [o19x6235, o19x1928, o19x6045,
    o19x6057, o19x1710, o19x2103, o19x2206, o19x6372,
   o19x2058, o19x6374, o19x2353, o19x6370, o19x2324, o19x2520, o19x6197, o19x2335, o19x6319]
    q19x9f3Part0078 q19x9f3Part0079 q19x9f3Part0080 q19x9f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0083 : Tree := (.split [o19x2344, o19x2030, o19x2369,
    o19x1706, o19x6298, o19x6127, o19x6119, o19x6191,
   o19x6353, o19x2160, o19x6246, o19x6200, o19x6131, o19x6024, o19x2034, o19x1794, o19x1829,
   o19x1889, o19x2164, o19x6358, o19x2432, o19x1831, o19x2460, o19x6083, o19x2474, o19x2150,
   o19x6032, o19x6347, o19x6371, o19x6204, o19x6348, o19x1742, o19x2435, o19x2517, o19x2485,
   o19x6354, o19x6097, o19x6364, o19x6304, o19x6305] q19x9f3Part0067 q19x9f3Part0072
    q19x9f3Part0077 q19x9f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0084 : Tree := (.split [o19x6084, o19x6049, o19x1878,
    o19x1731, o19x1883, o19x2424, o19x6068,
    o19x6129, o19x6087, o19x6130, o19x1887, o19x1861, o19x1868, o19x1873, o19x2425, o19x6122,
    o19x2023, o19x1890, o19x1796, o19x1925, o19x1915, o19x6135, o19x2443, o19x6341, o19x6342,
    o19x2214, o19x6091, o19x6196, o19x6343, o19x1812, o19x2430, o19x6115, o19x6137, o19x2020,
    o19x2431, o19x6125, o19x6110, o19x6344, o19x6345, o19x6138, o19x6346] q19x9f3Part0020
    q19x9f3Part0041 q19x9f3Part0062 q19x9f3Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0085 : Tree := (.leaf [o19x6086, o19x6054, o19x6140,
    o19x1714,
   o19x2014])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0086 : Tree := (.leaf
    [o19x6086,o19x6054,o19x1826,o19x1714,o19x6096])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0087 : Tree := (.leaf [o19x6112,o19x6246,o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0088 : Tree := (.leaf [o19x6054,o19x6246,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0089 : Tree := (.split [o19x1883, o19x1790, o19x6152,
   o19x1828, o19x1925, o19x1831, o19x2534] q19x9f3Part0085 q19x9f3Part0086 q19x9f3Part0087
    q19x9f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0090 : Tree := (.leaf [o19x6086, o19x1883, o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0091 : Tree := (.leaf
    [o19x2477,o19x6086,o19x6128,o19x1883,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0092 : Tree := (.leaf
    [o19x6128,o19x6366,o19x6101,o19x1925,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0093 : Tree := (.leaf
    [o19x6128,o19x1883,o19x6246,o19x1925,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0094 : Tree := (.split [o19x6112, o19x1790, o19x1826,
    o19x1714, o19x1667, o19x1828, o19x1831, o19x2534,
   o19x6096] q19x9f3Part0090 q19x9f3Part0091 q19x9f3Part0092 q19x9f3Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0095 : Tree := (.leaf [o19x1883, o19x6246])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0096 : Tree := (.leaf [o19x2411,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0097 : Tree := (.leaf
    [o19x6246,o19x6382,o19x6276,o19x2411,o19x1905,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0098 : Tree := (.leaf [o19x1883,o19x6246,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0099 : Tree := (.split [o19x6112, o19x6128, o19x6366,
    o19x1790, o19x1826, o19x1828, o19x1925, o19x2479,
   o19x2534, o19x6355, o19x6380] q19x9f3Part0095 q19x9f3Part0096 q19x9f3Part0097
    q19x9f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0100 : Tree := (.leaf [o19x1790, o19x6140, o19x6152,
   o19x1828, o19x2534])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0101 : Tree := (.leaf
    [o19x6112,o19x6366,o19x1790,o19x1826,o19x6152,o19x1828,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0102 : Tree := (.leaf
    [o19x6112,o19x6128,o19x6366,o19x1790,o19x1826,o19x1828,o19x6383,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0103 : Tree := (.leaf
    [o19x6112,o19x6366,o19x6200,o19x6140,o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0104 : Tree := (.split [o19x1883, o19x6246, o19x1925,
    o19x1831, o19x6355] q19x9f3Part0100 q19x9f3Part0101 q19x9f3Part0102 q19x9f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0105 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6049, o19x1656, o19x1929, o19x6130,
   o19x1887, o19x6131, o19x6139, o19x1861, o19x6379, o19x1733, o19x6111, o19x1796, o19x1799,
   o19x6135, o19x6089, o19x1804, o19x6090, o19x1854, o19x6120, o19x6115, o19x6069, o19x6093,
   o19x1882, o19x1880, o19x1817, o19x6110, o19x6138] q19x9f3Part0089 q19x9f3Part0094
    q19x9f3Part0099 q19x9f3Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0106 : Tree := (.leaf [o19x6020, o19x6098, o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0107 : Tree := (.leaf [o19x6020,o19x6098,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0108 : Tree := (.leaf
    [o19x6098,o19x1918,o19x6276,o19x1905,o19x6095])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0109 : Tree := (.leaf [o19x1929,o19x1905,o19x6381,o19x2561])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0110 : Tree := (.split [o19x2477, o19x6049, o19x6130,
    o19x1790, o19x1714, o19x1828,
   o19x1799, o19x6069, o19x1880, o19x1817] q19x9f3Part0106 q19x9f3Part0107 q19x9f3Part0108
    q19x9f3Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0113 : Tree := (.leaf [o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0115 : Tree := (.split
    [o19x1907,o19x6049,o19x6098,o19x6366,o19x1799,o19x1905] q19x9f3Part0111 q19x9f3Part0112
    q19x9f3Part0113 q19x9f3Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0117 : Tree := (.leaf [o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0118 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0119 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0120 : Tree := (.split [o19x1907, o19x6366, o19x6382,
    o19x2204, o19x1918, o19x6113, o19x6276, o19x1905,
   o19x2456, o19x1909] q19x9f3Part0116 q19x9f3Part0117 q19x9f3Part0118 q19x9f3Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0121 : Tree := (.leaf [o19x2477, o19x6101, o19x1828,
   o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0122 : Tree := (.leaf [o19x1907,o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0123 : Tree := (.leaf [o19x1907,o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0124 : Tree := (.leaf [o19x6382,o19x2204,o19x6101,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0125 : Tree := (.split [o19x6049, o19x6366, o19x1929,
    o19x6130, o19x6276, o19x1799, o19x1905, o19x6135,
   o19x6381, o19x1882, o19x1817, o19x6355, o19x2561] q19x9f3Part0121 q19x9f3Part0122
    q19x9f3Part0123 q19x9f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0126 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6112, o19x6053, o19x1656, o19x6128, o19x1659,
   o19x6021, o19x1826, o19x1861, o19x1888, o19x6108, o19x6111, o19x1796, o19x1797, o19x6089,
   o19x1804, o19x2273, o19x6147, o19x6090, o19x2479, o19x1854, o19x6115, o19x6093, o19x1899,
   o19x6380, o19x2525] q19x9f3Part0110 q19x9f3Part0115 q19x9f3Part0120 q19x9f3Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0127 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0128 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0129 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0130 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0131 : Tree := (.split [o19x6084, o19x1918] q19x9f3Part0127
    q19x9f3Part0128 q19x9f3Part0129 q19x9f3Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0136 : Tree := (.split [o19x6084,o19x1918,o19x2456]
    q19x9f3Part0132 q19x9f3Part0133 q19x9f3Part0134 q19x9f3Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0137 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0138 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0141 : Tree := (.split [o19x2258,o19x1918] q19x9f3Part0137
    q19x9f3Part0138 q19x9f3Part0139 q19x9f3Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0142 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0143 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0144 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0145 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0146 : Tree := (.split [o19x1918] q19x9f3Part0142
    q19x9f3Part0143 q19x9f3Part0144 q19x9f3Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0147 : Tree := (.split [o19x1907, o19x1847, o19x6050,
    o19x2267, o19x6112, o19x6053, o19x6128, o19x1824,
   o19x6366, o19x6300, o19x2204, o19x2227, o19x1888, o19x6276, o19x6111, o19x1797, o19x1832,
   o19x2273, o19x6381, o19x1854, o19x6384, o19x1909] q19x9f3Part0131 q19x9f3Part0136
    q19x9f3Part0141 q19x9f3Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0148 : Tree := (.leaf [o19x1831, o19x6090, o19x6069,
   o19x6388])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0149 : Tree := (.leaf [o19x6128,o19x6090,o19x6069,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0150 : Tree := (.leaf
    [o19x2267,o19x6128,o19x6382,o19x6367,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0151 : Tree := (.leaf [o19x2267,o19x6128,o19x6367,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0152 : Tree := (.split [o19x1847, o19x6050, o19x2252,
    o19x1656, o19x1883,
   o19x6130, o19x6111, o19x6089, o19x2434, o19x6093] q19x9f3Part0148 q19x9f3Part0149
    q19x9f3Part0150 q19x9f3Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0153 : Tree := (.leaf [o19x1883, o19x6276, o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0154 : Tree := (.leaf
    [o19x2204,o19x6276,o19x2411,o19x1797,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0155 : Tree := (.leaf
    [o19x2204,o19x6276,o19x2411,o19x1797,o19x6090,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0156 : Tree := (.leaf [o19x1883,o19x2204,o19x6276,o19x6389])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0157 : Tree := (.split [o19x1847, o19x6050, o19x2267,
    o19x1656, o19x6128, o19x6382, o19x6111, o19x6089,
   o19x2479, o19x6381, o19x6093, o19x2534, o19x1817] q19x9f3Part0153 q19x9f3Part0154
    q19x9f3Part0155 q19x9f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0158 : Tree := (.leaf [o19x1656, o19x1883])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0159 : Tree := (.leaf [o19x1907])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0160 : Tree := (.leaf [o19x1907])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0161 : Tree := (.leaf [o19x6390,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0162 : Tree := (.split [o19x1847, o19x6050, o19x2267,
    o19x2252, o19x6128, o19x6382, o19x2204, o19x2227,
   o19x6276, o19x6367, o19x6111, o19x1797, o19x6383, o19x1909] q19x9f3Part0158 q19x9f3Part0159
    q19x9f3Part0160 q19x9f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0163 : Tree := (.leaf [o19x6050, o19x1656, o19x6111,
    o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0164 : Tree := (.leaf
    [o19x6050,o19x1656,o19x6382,o19x2204,o19x6276,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0165 : Tree := (.leaf
    [o19x6085,o19x6382,o19x2204,o19x6113,o19x6276,o19x6111,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0166 : Tree := (.leaf
    [o19x6235,o19x6206,o19x6382,o19x2204,o19x2206,o19x6364])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0167 : Tree := (.split [o19x1847, o19x2267, o19x2252,
    o19x6128, o19x1883, o19x6087, o19x2160, o19x6130,
   o19x6200, o19x6367, o19x2117, o19x6392, o19x6135, o19x6257, o19x2474, o19x1742, o19x6362,
   o19x6110, o19x6383, o19x6305] q19x9f3Part0163 q19x9f3Part0164 q19x9f3Part0165
    q19x9f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0168 : Tree := (.split [o19x6084, o19x6049, o19x6112,
    o19x1824, o19x6366, o19x1929, o19x6300, o19x6353,
   o19x6246, o19x1887, o19x6131, o19x6379, o19x6385, o19x1889, o19x6170, o19x1796, o19x6296,
   o19x2500, o19x2515, o19x6342, o19x2497, o19x6361, o19x2472, o19x2435, o19x6092, o19x6115,
   o19x1882, o19x6386, o19x2193, o19x2462, o19x2197, o19x6387, o19x6355, o19x6345, o19x6138,
   o19x6363, o19x6304, o19x2561] q19x9f3Part0152 q19x9f3Part0157 q19x9f3Part0162
    q19x9f3Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0169 : Tree := (.split [o19x1928, o19x1903, o19x2240,
    o19x6127, o19x1878, o19x2203, o19x2424, o19x6106,
   o19x6129, o19x6070, o19x1868, o19x1863, o19x6122, o19x6061, o19x1915, o19x6136, o19x6375,
   o19x2443, o19x2444, o19x6365, o19x1757, o19x2475, o19x1906, o19x2447, o19x6356, o19x2235,
   o19x2485, o19x6203, o19x6376, o19x6181, o19x1897, o19x6377, o19x2536, o19x2449, o19x6378,
   o19x6180] q19x9f3Part0105 q19x9f3Part0126 q19x9f3Part0147 q19x9f3Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0170 : Tree := (.leaf [o19x6200, o19x6135, o19x2053,
    o19x6364])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0171 : Tree := (.leaf [o19x6085])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0172 : Tree := (.leaf [o19x6242,o19x2477])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0173 : Tree := (.leaf
    [o19x6200,o19x6238,o19x2165,o19x6135,o19x2053,o19x6364,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0174 : Tree := (.split [o19x6235, o19x6206, o19x1878,
    o19x6130, o19x1887, o19x2041, o19x2182, o19x2435, o19x6343,
   o19x6305] q19x9f3Part0170 q19x9f3Part0171 q19x9f3Part0172 q19x9f3Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0175 : Tree := (.leaf [o19x6242, o19x6235, o19x6049,
    o19x1886, o19x2182])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0176 : Tree := (.leaf [o19x1907,o19x1886,o19x2258,o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0177 : Tree := (.leaf
    [o19x1907,o19x1886,o19x6238,o19x1888,o19x2153])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0178 : Tree := (.leaf [o19x6235,o19x1907,o19x6238,o19x2055])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0179 : Tree := (.split [o19x1903, o19x6085, o19x1878,
    o19x1887, o19x6175, o19x1826, o19x6276, o19x2228,
   o19x1868, o19x2179, o19x1797, o19x2317, o19x6365, o19x1906, o19x1909, o19x6180] q19x9f3Part0175
    q19x9f3Part0176 q19x9f3Part0177 q19x9f3Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0180 : Tree := (.leaf [o19x6235, o19x6085, o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0181 : Tree := (.leaf [o19x6085,o19x1878,o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0182 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0183 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0184 : Tree := (.split [o19x6242, o19x1907, o19x6274,
    o19x6238, o19x1826, o19x2141, o19x6276, o19x2228,
   o19x6290, o19x2153, o19x2055, o19x1906, o19x6362] q19x9f3Part0180 q19x9f3Part0181
    q19x9f3Part0182 q19x9f3Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0185 : Tree := (.leaf [o19x6343])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0187 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0188 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0189 : Tree := (.split
    [o19x6242,o19x6235,o19x6206,o19x2477,o19x6305] q19x9f3Part0185 q19x9f3Part0186
    q19x9f3Part0187 q19x9f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0190 : Tree := (.split [o19x1928, o19x2252, o19x6128,
   o19x6366, o19x2424, o19x6106, o19x1929, o19x6300, o19x6087, o19x2160, o19x6382, o19x1889,
   o19x1796, o19x6400, o19x2474, o19x6342, o19x2497, o19x6390, o19x6091, o19x2430, o19x2485,
   o19x2462, o19x6383, o19x6355, o19x6345, o19x1820, o19x6363, o19x6286, o19x6304] q19x9f3Part0174
    q19x9f3Part0179 q19x9f3Part0184 q19x9f3Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0191 : Tree := (.leaf [o19x1929, o19x2317, o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0192 : Tree := (.leaf [o19x1929,o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0193 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0194 : Tree := (.leaf [o19x1929,o19x2317])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0195 : Tree := (.split [o19x1886, o19x6085, o19x1918,
    o19x1868,
   o19x6194, o19x1797, o19x6342] q19x9f3Part0191 q19x9f3Part0192 q19x9f3Part0193
    q19x9f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0196 : Tree := (.leaf [o19x6050,
   o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0197 : Tree := (.leaf [o19x6050,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0198 : Tree := (.leaf [o19x6168,o19x6050,o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0199 : Tree := (.leaf [o19x6274,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0200 : Tree := (.split [o19x1886, o19x6085, o19x1918,
    o19x1868, o19x6194, o19x1797, o19x6166] q19x9f3Part0196 q19x9f3Part0197 q19x9f3Part0198
    q19x9f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0201 : Tree := (.leaf [o19x6085,
   o19x1868])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0202 : Tree := (.leaf [o19x6085,o19x1868])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0203 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0204 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0205 : Tree := (.split [o19x6168, o19x2252, o19x6285,
    o19x6274, o19x1918, o19x6342, o19x6166] q19x9f3Part0201 q19x9f3Part0202 q19x9f3Part0203
    q19x9f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0206 : Tree := (.leaf [o19x1886, o19x1929, o19x1868,
   o19x2153, o19x6345])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0207 : Tree := (.leaf [o19x1886,o19x1918,o19x1868,o19x6403])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0208 : Tree := (.leaf [o19x6168,o19x1918])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0209 : Tree := (.leaf
    [o19x6285,o19x1929,o19x2153,o19x6400,o19x6403,o19x6345])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0210 : Tree := (.split [o19x6242, o19x2252, o19x6274,
    o19x6342, o19x2452] q19x9f3Part0206 q19x9f3Part0207 q19x9f3Part0208 q19x9f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0211 : Tree := (.split [o19x1907, o19x1928, o19x1903,
    o19x6128, o19x1824, o19x6366, o19x2424, o19x6106,
   o19x6300, o19x6382, o19x2258, o19x1826, o19x1888, o19x6276, o19x2228, o19x6122, o19x1889,
   o19x2474, o19x2497, o19x6365, o19x2479, o19x6401, o19x6377, o19x6355, o19x1909, o19x6380,
   o19x1901, o19x6402, o19x6363, o19x6286] q19x9f3Part0195 q19x9f3Part0200 q19x9f3Part0205
    q19x9f3Part0210)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0212 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0213 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0214 : Tree := (.split [o19x1847, o19x2267, o19x6112,
    o19x6353, o19x6129, o19x6246, o19x2204, o19x6113,
   o19x6367, o19x6108, o19x1863, o19x2117, o19x6392, o19x6393, o19x1915, o19x1832, o19x6281,
   o19x6394, o19x6375, o19x2469, o19x2470, o19x2434, o19x6257, o19x2471, o19x6368, o19x2273,
   o19x6121, o19x6395, o19x6396, o19x2472, o19x6384, o19x6397, o19x6092, o19x6398, o19x2193,
   o19x2251, o19x6399, o19x2197, o19x6391, o19x1908] q19x9f3Part0190 q19x9f3Part0211
    q19x9f3Part0212 q19x9f3Part0213)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0215 : Tree := (.leaf [o19x6242, o19x1706, o19x6296,
    o19x6197, o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0216 : Tree := (.leaf [o19x1706,o19x6296,o19x6197,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0217 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0218 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0219 : Tree := (.split [o19x1928, o19x6045, o19x6057,
    o19x6248, o19x2088, o19x6119,
   o19x6191, o19x1710, o19x6246, o19x1887, o19x6131, o19x6372, o19x1831, o19x2443, o19x2460,
   o19x6091, o19x6032] q19x9f3Part0215 q19x9f3Part0216 q19x9f3Part0217 q19x9f3Part0218)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0220 : Tree := (.leaf [o19x6119, o19x6372])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0221 : Tree := (.leaf [o19x2252,o19x6368])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0222 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0223 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0224 : Tree := (.split [o19x1847, o19x1928, o19x6191,
    o19x1887, o19x1889, o19x1890, o19x1831, o19x2053,
   o19x2469, o19x2460, o19x6091, o19x2475, o19x6032] q19x9f3Part0220 q19x9f3Part0221
    q19x9f3Part0222 q19x9f3Part0223)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0225 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0226 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0227 : Tree := (.split [o19x6247, o19x1731, o19x6195,
    o19x6353,
   o19x6130, o19x6200, o19x2041, o19x2375, o19x1829, o19x2023, o19x2163, o19x1796, o19x2183,
   o19x6358, o19x2432, o19x2165, o19x6135, o19x2374, o19x2058, o19x6341, o19x1756, o19x6409,
   o19x6204, o19x6410, o19x6196, o19x6370, o19x2435, o19x6343, o19x2517, o19x6137, o19x2004,
   o19x2324, o19x6364] q19x9f3Part0219 q19x9f3Part0224 q19x9f3Part0225 q19x9f3Part0226)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0228 : Tree := (.leaf [o19x1831, o19x6370])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0230 : Tree := (.leaf [o19x2512,o19x6257])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0231 : Tree := (.leaf [o19x2375,o19x6370])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0232 : Tree := (.split [o19x6247, o19x1731, o19x1887,
    o19x6200, o19x2183, o19x6135, o19x2460, o19x6341, o19x6032,
   o19x2324] q19x9f3Part0228 q19x9f3Part0229 q19x9f3Part0230 q19x9f3Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0233 : Tree := (.leaf [o19x6341, o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0234 : Tree := (.leaf [o19x6112,o19x2204,o19x6392])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0235 : Tree := (.leaf
    [o19x6112,o19x6253,o19x2204,o19x6392,o19x2165,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0236 : Tree := (.leaf
    [o19x2204,o19x2183,o19x2165,o19x6341,o19x2324,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0237 : Tree := (.split [o19x1731, o19x6366, o19x6106,
    o19x1887, o19x6200, o19x6135, o19x2443, o19x6257,
   o19x6120, o19x1908] q19x9f3Part0233 q19x9f3Part0234 q19x9f3Part0235 q19x9f3Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0238 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0239 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0240 : Tree := (.split [o19x1847, o19x1928, o19x2252,
    o19x6195, o19x6300, o19x6130, o19x2041, o19x6108,
   o19x1889, o19x1890, o19x1796, o19x1925, o19x2053, o19x2469, o19x1756, o19x6368, o19x6361,
   o19x6091, o19x2475, o19x2472, o19x2435, o19x6343, o19x6137, o19x2542, o19x6364] q19x9f3Part0232
    q19x9f3Part0237 q19x9f3Part0238 q19x9f3Part0239)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0241 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0242 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0243 : Tree := (.split [o19x6235, o19x6206, o19x6127,
    o19x1883, o19x6068, o19x6087, o19x2160, o19x2103,
   o19x2206, o19x2182, o19x2033, o19x2034, o19x2164, o19x2483, o19x6083, o19x2474, o19x6342,
   o19x6404, o19x6374, o19x2353, o19x6348, o19x6397, o19x2343, o19x6398, o19x6405, o19x2190,
   o19x2485, o19x6406, o19x6193, o19x2020, o19x2431, o19x2506, o19x6407, o19x6391, o19x2335,
   o19x6369, o19x6304, o19x6408, o19x6305] q19x9f3Part0227 q19x9f3Part0240 q19x9f3Part0241
    q19x9f3Part0242)
/-- Generated certificate helper. -/
noncomputable def q19x9f3Part0244 : Tree := (.split [] q19x9f3Part0084 q19x9f3Part0169
    q19x9f3Part0214 q19x9f3Part0243)

/-- Generated certificate tree. -/
noncomputable def q19x9f3 : Tree := q19x9f3Part0244
theorem okq19x9f3 : (covered 19 dirs19 (4, 1, 2) (0, -1, 0) (1, 0, 1) q19x9f3 |||
  (sunMask% [
      "30000000088001z236/20002z22/8z16/4z45/az31/8z51/2z26/1z90/2z21/2z44/2z367/1z41",
      "/2z26/1z25/1007z13/704z21/82000004z72/408z16/1z20/1z72/80004z22/42z90/2z10/1z1",
      "42/4z35/2a0218820d810b060808000204z36/54z10/11000000014008000000078011c008c000",
      "c010000002z24/18e4447200722z11/c88900440000040000004412z13/1048z10/12z10/1z55/",
      "220010820b8142000000401205z18/8012z18/12z21/2z52/1z45/218z37/18001z148/2004z21",
      "/8z105/10000000006z42/4z44/8z248/4z51/24e1c9c380000003870000061e1c380000c00002",
      "z251/80800000012100000001e40439120a0e0800000000418100000c08z13/818200008z138/4",
      "z73/202z13/20408z338/402z22/1z10/800006522001438z20/20800003000000000100000810",
      "8204208z22/8200000000020000000001446z21/31181222000000c01010ez28/e00000000061z",
      "62/888000000024040002220000008800000200004z98/1002z24/8z13/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
