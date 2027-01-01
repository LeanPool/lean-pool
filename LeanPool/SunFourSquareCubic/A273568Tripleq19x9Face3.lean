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
noncomputable def q19x9f3_part_0000 : Tree := (.leaf [o19x2344, o19x6086, o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0001 : Tree := (.leaf [o19x1903,o19x6086,o19x1863])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0002 : Tree := (.leaf [o19x2344,o19x6353])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0003 : Tree := (.leaf [o19x2344,o19x6354])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0004 : Tree := (.split [o19x6054, o19x6047, o19x1669,
    o19x6024, o19x1733, o19x6182, o19x6026, o19x6083,
    o19x6204, o19x6351, o19x1836, o19x6069, o19x6352] q19x9f3_part_0000 q19x9f3_part_0001
    q19x9f3_part_0002 q19x9f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0005 : Tree := (.leaf [o19x6086, o19x6047, o19x1955,
    o19x6024, o19x6182, o19x6136, o19x6204])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0006 : Tree := (.leaf
    [o19x6086,o19x6047,o19x1955,o19x6136,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0007 : Tree := (.leaf [o19x6047,o19x6136,o19x6204,o19x6093])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0008 : Tree := (.leaf
    [o19x6047,o19x6024,o19x6182,o19x6136,o19x2434,o19x6204,o19x6352])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0009 : Tree := (.split [o19x1903, o19x6353, o19x6054,
    o19x1669, o19x1733, o19x1863, o19x6026, o19x6351,
   o19x6069] q19x9f3_part_0005 q19x9f3_part_0006 q19x9f3_part_0007 q19x9f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0010 : Tree := (.leaf [o19x2344, o19x1669, o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0011 : Tree := (.leaf [o19x1928,o19x1669,o19x6026,o19x6136])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0012 : Tree := (.leaf [o19x2344,o19x1928,o19x6136,o19x2469])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0013 : Tree := (.leaf [o19x2344,o19x1928,o19x1669,o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0014 : Tree := (.split [o19x1903, o19x6353, o19x6246,
    o19x2434, o19x6204, o19x2485, o19x6069, o19x6354,
   o19x6355] q19x9f3_part_0010 q19x9f3_part_0011 q19x9f3_part_0012 q19x9f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0015 : Tree := (.leaf [o19x6351, o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0016 : Tree := (.leaf [o19x6351,o19x1836,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0018 : Tree := (.leaf [o19x2520])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0019 : Tree := (.split [o19x2344, o19x6353, o19x6246,
    o19x6047, o19x1669, o19x6083, o19x6204, o19x2485] q19x9f3_part_0015 q19x9f3_part_0016
    q19x9f3_part_0017 q19x9f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0020 : Tree := (.split [o19x6050,
    o19x2030, o19x2369, o19x6045, o19x6057, o19x1706, o19x6298, o19x6119, o19x6191, o19x6200,
    o19x6131, o19x1827, o19x6152, o19x2033, o19x2034, o19x1829, o19x2019, o19x2432, o19x1831,
    o19x2025, o19x2460, o19x1884, o19x6032, o19x1681, o19x6347, o19x6348, o19x6120, o19x1882,
    o19x1689, o19x6190, o19x6082, o19x6197, o19x6198, o19x6349, o19x2436, o19x6350, o19x6097]
    q19x9f3_part_0004 q19x9f3_part_0009 q19x9f3_part_0014 q19x9f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0021 : Tree := (.leaf [o19x6045, o19x6086, o19x6353,
    o19x1669, o19x1828, o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0022 : Tree := (.leaf [o19x1847,o19x6139,o19x1828,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0023 : Tree := (.leaf
    [o19x2240,o19x6353,o19x6246,o19x6139,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0024 : Tree := (.leaf
    [o19x6045,o19x6353,o19x6246,o19x1828,o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0025 : Tree := (.split [o19x2030, o19x2369, o19x6057,
    o19x1706, o19x2031,
   o19x6119, o19x6200, o19x1955, o19x1733, o19x2034, o19x1829, o19x1999, o19x6093, o19x1689,
   o19x1821, o19x2533] q19x9f3_part_0021 q19x9f3_part_0022 q19x9f3_part_0023 q19x9f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0026 : Tree := (.leaf [o19x6086, o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0027 : Tree := (.leaf [o19x6086,o19x1714])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0028 : Tree := (.leaf [o19x6246])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0029 : Tree := (.leaf [o19x6246,o19x6032])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0030 : Tree := (.split [o19x1847, o19x1656, o19x1706,
    o19x6054, o19x1790, o19x6139, o19x6152, o19x1733,
   o19x1828, o19x6111, o19x1799, o19x6090, o19x6093, o19x2014] q19x9f3_part_0026 q19x9f3_part_0027
    q19x9f3_part_0028 q19x9f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0031 : Tree := (.leaf [o19x1656, o19x6298,
   o19x6054, o19x1790, o19x6152, o19x1733, o19x6359, o19x6111, o19x6032, o19x2014, o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0032 : Tree := (.leaf
    [o19x1847,o19x1656,o19x6054,o19x1790,o19x6152,o19x1733,o19x1828,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0033 : Tree := (.leaf
    [o19x1847,o19x1656,o19x6152,o19x6111,o19x2434,o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0034 : Tree := (.leaf [o19x1706, o19x6298, o19x6119,
    o19x6152, o19x6359, o19x2164, o19x2434, o19x6296,
   o19x6032, o19x6349, o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0035 : Tree := (.split [o19x2240, o19x6353, o19x6246,
    o19x6200, o19x6139, o19x6357, o19x6358, o19x2469,
   o19x6090, o19x1854, o19x1999, o19x2235, o19x6093, o19x6355] q19x9f3_part_0031 q19x9f3_part_0032
    q19x9f3_part_0033 q19x9f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0036 : Tree := (.leaf [o19x2030, o19x6045, o19x1733,
    o19x6026, o19x1829,
   o19x2434, o19x1999, o19x6204, o19x6197, o19x6354, o19x2533])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0037 : Tree := (.leaf [o19x2030,o19x2240,o19x1733,o19x1999])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0038 : Tree := (.leaf [o19x2240,o19x1999,o19x6348])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0039 : Tree := (.leaf
    [o19x2030,o19x2434,o19x6204,o19x6348,o19x6197,o19x6354])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0040 : Tree := (.split [o19x6247, o19x1706, o19x6298,
    o19x6119, o19x6353, o19x6246, o19x6200, o19x6152,
   o19x6359, o19x2034, o19x6358, o19x2469, o19x6032, o19x6093, o19x1689, o19x2014, o19x6202,
   o19x6349, o19x6355, o19x2436] q19x9f3_part_0036 q19x9f3_part_0037 q19x9f3_part_0038
    q19x9f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0041 : Tree := (.split [o19x6050, o19x1928, o19x1903,
    o19x6127, o19x1659, o19x6131, o19x6140, o19x1827,
   o19x1863, o19x6061, o19x1794, o19x2019, o19x1831, o19x6136, o19x2460, o19x6089, o19x2475,
   o19x1681, o19x6356, o19x6120, o19x2485, o19x6069, o19x1882, o19x1880, o19x1746, o19x1817,
   o19x6190, o19x6097, o19x1823] q19x9f3_part_0025 q19x9f3_part_0030 q19x9f3_part_0035
    q19x9f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0042 : Tree := (.leaf [o19x2030, o19x6057, o19x1681,
    o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0043 : Tree := (.leaf [o19x2240,o19x1681])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0044 : Tree := (.leaf [o19x2240,o19x6366,o19x6300])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0045 : Tree := (.leaf [o19x6235,o19x2240,o19x6300,o19x2353])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0046 : Tree := (.split [o19x2344, o19x6050, o19x6247,
    o19x1706, o19x6298, o19x6119,
   o19x1794, o19x2019, o19x6365, o19x6032, o19x6347, o19x6204, o19x6348, o19x6190, o19x6354,
   o19x6097] q19x9f3_part_0042 q19x9f3_part_0043 q19x9f3_part_0044 q19x9f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0047 : Tree := (.leaf [o19x1706,
   o19x6298, o19x2164, o19x6090, o19x6032, o19x6069, o19x6190, o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0048 : Tree := (.leaf
    [o19x1656,o19x6139,o19x6111,o19x6090,o19x1854,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0049 : Tree := (.leaf [o19x2267,o19x1656,o19x1854,o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0050 : Tree := (.leaf [o19x2344,o19x6298,o19x2164])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0051 : Tree := (.split [o19x6050, o19x2240, o19x6366,
    o19x6300, o19x6359, o19x1831, o19x6136, o19x6089,
   o19x6365, o19x6347, o19x6356, o19x2235, o19x2190, o19x1855, o19x6180] q19x9f3_part_0047
    q19x9f3_part_0048 q19x9f3_part_0049 q19x9f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0052 : Tree := (.leaf [o19x6235, o19x1729, o19x6298,
    o19x6024, o19x2164,
   o19x1831])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0053 : Tree := (.leaf [o19x6050,o19x1855])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0054 : Tree := (.leaf
    [o19x6235,o19x6112,o19x2041,o19x2206,o19x2164,o19x6257,o19x6368,o19x6369,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0055 : Tree := (.leaf
    [o19x6235,o19x6298,o19x6024,o19x2206,o19x2164,o19x6257,o19x1816,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0056 : Tree := (.split [o19x2344, o19x1847, o19x2252,
    o19x6366, o19x6106, o19x6300, o19x2160, o19x2141,
   o19x6367, o19x2197, o19x6180] q19x9f3_part_0052 q19x9f3_part_0053 q19x9f3_part_0054
    q19x9f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0057 : Tree := (.leaf [o19x1729, o19x1706, o19x6119,
    o19x2206,
   o19x6347, o19x6370, o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0058 : Tree := (.leaf [o19x1729,o19x1706,o19x6119,o19x6347])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0059 : Tree := (.leaf
    [o19x1847,o19x1729,o19x2252,o19x2206,o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0060 : Tree := (.leaf
    [o19x1847,o19x2252,o19x2206,o19x2053,o19x6370,o19x2324,o19x6369])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0061 : Tree := (.split [o19x6235, o19x6206, o19x2240,
    o19x6247, o19x6298, o19x6366, o19x6300, o19x2103,
   o19x1831, o19x6032, o19x6348, o19x2190] q19x9f3_part_0057 q19x9f3_part_0058 q19x9f3_part_0059
    q19x9f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0062 : Tree := (.split [o19x1928, o19x1903, o19x6127,
    o19x6353, o19x6246, o19x6200, o19x6131, o19x6360,
   o19x6118, o19x6061, o19x2034, o19x1889, o19x2432, o19x2469, o19x2460, o19x2434, o19x2444,
   o19x6296, o19x6083, o19x2474, o19x6361, o19x2475, o19x2472, o19x1742, o19x2435, o19x6092,
   o19x6120, o19x2485, o19x1882, o19x2501, o19x6362, o19x6355, o19x2436, o19x6363, o19x6364,
   o19x6304, o19x6305] q19x9f3_part_0046 q19x9f3_part_0051 q19x9f3_part_0056 q19x9f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0063 : Tree := (.leaf [o19x1701, o19x1710, o19x1669,
    o19x6373])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0064 : Tree := (.leaf [o19x6050,o19x1928,o19x1669,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0065 : Tree := (.leaf [o19x1928,o19x1710,o19x6373])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0066 : Tree := (.leaf
    [o19x1710,o19x2103,o19x1669,o19x6374,o19x2335])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0067 : Tree := (.split [o19x6235, o19x6085, o19x6045,
   o19x6057, o19x6372, o19x1935, o19x6370, o19x6120, o19x6190, o19x6082, o19x2520, o19x6197]
    q19x9f3_part_0063 q19x9f3_part_0064 q19x9f3_part_0065 q19x9f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0068 : Tree := (.leaf [o19x6050, o19x6152, o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0069 : Tree := (.leaf [o19x6050,o19x1903,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0070 : Tree := (.leaf
    [o19x6235,o19x6296,o19x1895,o19x2353,o19x6370,o19x2190,o19x6349])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0071 : Tree := (.leaf
    [o19x6235,o19x6296,o19x2353,o19x6370,o19x6373,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0072 : Tree := (.split [o19x1928, o19x1729, o19x6045,
    o19x6057, o19x6372, o19x6028, o19x2469, o19x6092,
   o19x6120, o19x6190, o19x6197] q19x9f3_part_0068 q19x9f3_part_0069 q19x9f3_part_0070
    q19x9f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0073 : Tree := (.leaf [o19x6057,
   o19x1710, o19x6372, o19x6092, o19x6190, o19x6197, o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0074 : Tree := (.leaf [o19x6057,o19x6372,o19x6092])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0075 : Tree := (.leaf [o19x2163,o19x6092])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0076 : Tree := (.leaf
    [o19x6045,o19x6057,o19x1710,o19x2163,o19x6372,o19x2058,o19x6197])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0077 : Tree := (.split [o19x6235, o19x1928, o19x2103,
    o19x2375, o19x2206, o19x2469, o19x6296, o19x2475,
   o19x6374, o19x2353, o19x6370, o19x6120, o19x2324, o19x2335, o19x6369] q19x9f3_part_0073
    q19x9f3_part_0074 q19x9f3_part_0075 q19x9f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0078 : Tree := (.leaf [o19x2088, o19x1669, o19x2183])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0079 : Tree := (.leaf [o19x2469,o19x6296,o19x6120])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0080 : Tree := (.leaf [o19x2163,o19x2183,o19x6296,o19x2190])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0081 : Tree := (.leaf [o19x6242,o19x2163,o19x6296])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0082 : Tree := (.split [o19x6235, o19x1928, o19x6045,
    o19x6057, o19x1710, o19x2103, o19x2206, o19x6372,
   o19x2058, o19x6374, o19x2353, o19x6370, o19x2324, o19x2520, o19x6197, o19x2335, o19x6319]
    q19x9f3_part_0078 q19x9f3_part_0079 q19x9f3_part_0080 q19x9f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0083 : Tree := (.split [o19x2344, o19x2030, o19x2369,
    o19x1706, o19x6298, o19x6127, o19x6119, o19x6191,
   o19x6353, o19x2160, o19x6246, o19x6200, o19x6131, o19x6024, o19x2034, o19x1794, o19x1829,
   o19x1889, o19x2164, o19x6358, o19x2432, o19x1831, o19x2460, o19x6083, o19x2474, o19x2150,
   o19x6032, o19x6347, o19x6371, o19x6204, o19x6348, o19x1742, o19x2435, o19x2517, o19x2485,
   o19x6354, o19x6097, o19x6364, o19x6304, o19x6305] q19x9f3_part_0067 q19x9f3_part_0072
    q19x9f3_part_0077 q19x9f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0084 : Tree := (.split [o19x6084, o19x6049, o19x1878,
    o19x1731, o19x1883, o19x2424, o19x6068,
    o19x6129, o19x6087, o19x6130, o19x1887, o19x1861, o19x1868, o19x1873, o19x2425, o19x6122,
    o19x2023, o19x1890, o19x1796, o19x1925, o19x1915, o19x6135, o19x2443, o19x6341, o19x6342,
    o19x2214, o19x6091, o19x6196, o19x6343, o19x1812, o19x2430, o19x6115, o19x6137, o19x2020,
    o19x2431, o19x6125, o19x6110, o19x6344, o19x6345, o19x6138, o19x6346] q19x9f3_part_0020
    q19x9f3_part_0041 q19x9f3_part_0062 q19x9f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0085 : Tree := (.leaf [o19x6086, o19x6054, o19x6140,
    o19x1714,
   o19x2014])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0086 : Tree := (.leaf
    [o19x6086,o19x6054,o19x1826,o19x1714,o19x6096])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0087 : Tree := (.leaf [o19x6112,o19x6246,o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0088 : Tree := (.leaf [o19x6054,o19x6246,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0089 : Tree := (.split [o19x1883, o19x1790, o19x6152,
   o19x1828, o19x1925, o19x1831, o19x2534] q19x9f3_part_0085 q19x9f3_part_0086 q19x9f3_part_0087
    q19x9f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0090 : Tree := (.leaf [o19x6086, o19x1883, o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0091 : Tree := (.leaf
    [o19x2477,o19x6086,o19x6128,o19x1883,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0092 : Tree := (.leaf
    [o19x6128,o19x6366,o19x6101,o19x1925,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0093 : Tree := (.leaf
    [o19x6128,o19x1883,o19x6246,o19x1925,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0094 : Tree := (.split [o19x6112, o19x1790, o19x1826,
    o19x1714, o19x1667, o19x1828, o19x1831, o19x2534,
   o19x6096] q19x9f3_part_0090 q19x9f3_part_0091 q19x9f3_part_0092 q19x9f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0095 : Tree := (.leaf [o19x1883, o19x6246])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0096 : Tree := (.leaf [o19x2411,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0097 : Tree := (.leaf
    [o19x6246,o19x6382,o19x6276,o19x2411,o19x1905,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0098 : Tree := (.leaf [o19x1883,o19x6246,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0099 : Tree := (.split [o19x6112, o19x6128, o19x6366,
    o19x1790, o19x1826, o19x1828, o19x1925, o19x2479,
   o19x2534, o19x6355, o19x6380] q19x9f3_part_0095 q19x9f3_part_0096 q19x9f3_part_0097
    q19x9f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0100 : Tree := (.leaf [o19x1790, o19x6140, o19x6152,
   o19x1828, o19x2534])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0101 : Tree := (.leaf
    [o19x6112,o19x6366,o19x1790,o19x1826,o19x6152,o19x1828,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0102 : Tree := (.leaf
    [o19x6112,o19x6128,o19x6366,o19x1790,o19x1826,o19x1828,o19x6383,o19x6380])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0103 : Tree := (.leaf
    [o19x6112,o19x6366,o19x6200,o19x6140,o19x2436])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0104 : Tree := (.split [o19x1883, o19x6246, o19x1925,
    o19x1831, o19x6355] q19x9f3_part_0100 q19x9f3_part_0101 q19x9f3_part_0102 q19x9f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0105 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6049, o19x1656, o19x1929, o19x6130,
   o19x1887, o19x6131, o19x6139, o19x1861, o19x6379, o19x1733, o19x6111, o19x1796, o19x1799,
   o19x6135, o19x6089, o19x1804, o19x6090, o19x1854, o19x6120, o19x6115, o19x6069, o19x6093,
   o19x1882, o19x1880, o19x1817, o19x6110, o19x6138] q19x9f3_part_0089 q19x9f3_part_0094
    q19x9f3_part_0099 q19x9f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0106 : Tree := (.leaf [o19x6020, o19x6098, o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0107 : Tree := (.leaf [o19x6020,o19x6098,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0108 : Tree := (.leaf
    [o19x6098,o19x1918,o19x6276,o19x1905,o19x6095])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0109 : Tree := (.leaf [o19x1929,o19x1905,o19x6381,o19x2561])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0110 : Tree := (.split [o19x2477, o19x6049, o19x6130,
    o19x1790, o19x1714, o19x1828,
   o19x1799, o19x6069, o19x1880, o19x1817] q19x9f3_part_0106 q19x9f3_part_0107 q19x9f3_part_0108
    q19x9f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0113 : Tree := (.leaf [o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0115 : Tree := (.split
    [o19x1907,o19x6049,o19x6098,o19x6366,o19x1799,o19x1905] q19x9f3_part_0111 q19x9f3_part_0112
    q19x9f3_part_0113 q19x9f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0117 : Tree := (.leaf [o19x2261])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0118 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0119 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0120 : Tree := (.split [o19x1907, o19x6366, o19x6382,
    o19x2204, o19x1918, o19x6113, o19x6276, o19x1905,
   o19x2456, o19x1909] q19x9f3_part_0116 q19x9f3_part_0117 q19x9f3_part_0118 q19x9f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0121 : Tree := (.leaf [o19x2477, o19x6101, o19x1828,
   o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0122 : Tree := (.leaf [o19x1907,o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0123 : Tree := (.leaf [o19x1907,o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0124 : Tree := (.leaf [o19x6382,o19x2204,o19x6101,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0125 : Tree := (.split [o19x6049, o19x6366, o19x1929,
    o19x6130, o19x6276, o19x1799, o19x1905, o19x6135,
   o19x6381, o19x1882, o19x1817, o19x6355, o19x2561] q19x9f3_part_0121 q19x9f3_part_0122
    q19x9f3_part_0123 q19x9f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0126 : Tree := (.split [o19x1847, o19x6050, o19x6084,
    o19x6112, o19x6053, o19x1656, o19x6128, o19x1659,
   o19x6021, o19x1826, o19x1861, o19x1888, o19x6108, o19x6111, o19x1796, o19x1797, o19x6089,
   o19x1804, o19x2273, o19x6147, o19x6090, o19x2479, o19x1854, o19x6115, o19x6093, o19x1899,
   o19x6380, o19x2525] q19x9f3_part_0110 q19x9f3_part_0115 q19x9f3_part_0120 q19x9f3_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0127 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0128 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0129 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0130 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0131 : Tree := (.split [o19x6084, o19x1918] q19x9f3_part_0127
    q19x9f3_part_0128 q19x9f3_part_0129 q19x9f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0136 : Tree := (.split [o19x6084,o19x1918,o19x2456]
    q19x9f3_part_0132 q19x9f3_part_0133 q19x9f3_part_0134 q19x9f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0137 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0138 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0141 : Tree := (.split [o19x2258,o19x1918] q19x9f3_part_0137
    q19x9f3_part_0138 q19x9f3_part_0139 q19x9f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0142 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0143 : Tree := (.leaf [o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0144 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0145 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0146 : Tree := (.split [o19x1918] q19x9f3_part_0142
    q19x9f3_part_0143 q19x9f3_part_0144 q19x9f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0147 : Tree := (.split [o19x1907, o19x1847, o19x6050,
    o19x2267, o19x6112, o19x6053, o19x6128, o19x1824,
   o19x6366, o19x6300, o19x2204, o19x2227, o19x1888, o19x6276, o19x6111, o19x1797, o19x1832,
   o19x2273, o19x6381, o19x1854, o19x6384, o19x1909] q19x9f3_part_0131 q19x9f3_part_0136
    q19x9f3_part_0141 q19x9f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0148 : Tree := (.leaf [o19x1831, o19x6090, o19x6069,
   o19x6388])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0149 : Tree := (.leaf [o19x6128,o19x6090,o19x6069,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0150 : Tree := (.leaf
    [o19x2267,o19x6128,o19x6382,o19x6367,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0151 : Tree := (.leaf [o19x2267,o19x6128,o19x6367,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0152 : Tree := (.split [o19x1847, o19x6050, o19x2252,
    o19x1656, o19x1883,
   o19x6130, o19x6111, o19x6089, o19x2434, o19x6093] q19x9f3_part_0148 q19x9f3_part_0149
    q19x9f3_part_0150 q19x9f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0153 : Tree := (.leaf [o19x1883, o19x6276, o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0154 : Tree := (.leaf
    [o19x2204,o19x6276,o19x2411,o19x1797,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0155 : Tree := (.leaf
    [o19x2204,o19x6276,o19x2411,o19x1797,o19x6090,o19x1909])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0156 : Tree := (.leaf [o19x1883,o19x2204,o19x6276,o19x6389])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0157 : Tree := (.split [o19x1847, o19x6050, o19x2267,
    o19x1656, o19x6128, o19x6382, o19x6111, o19x6089,
   o19x2479, o19x6381, o19x6093, o19x2534, o19x1817] q19x9f3_part_0153 q19x9f3_part_0154
    q19x9f3_part_0155 q19x9f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0158 : Tree := (.leaf [o19x1656, o19x1883])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0159 : Tree := (.leaf [o19x1907])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0160 : Tree := (.leaf [o19x1907])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0161 : Tree := (.leaf [o19x6390,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0162 : Tree := (.split [o19x1847, o19x6050, o19x2267,
    o19x2252, o19x6128, o19x6382, o19x2204, o19x2227,
   o19x6276, o19x6367, o19x6111, o19x1797, o19x6383, o19x1909] q19x9f3_part_0158 q19x9f3_part_0159
    q19x9f3_part_0160 q19x9f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0163 : Tree := (.leaf [o19x6050, o19x1656, o19x6111,
    o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0164 : Tree := (.leaf
    [o19x6050,o19x1656,o19x6382,o19x2204,o19x6276,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0165 : Tree := (.leaf
    [o19x6085,o19x6382,o19x2204,o19x6113,o19x6276,o19x6111,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0166 : Tree := (.leaf
    [o19x6235,o19x6206,o19x6382,o19x2204,o19x2206,o19x6364])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0167 : Tree := (.split [o19x1847, o19x2267, o19x2252,
    o19x6128, o19x1883, o19x6087, o19x2160, o19x6130,
   o19x6200, o19x6367, o19x2117, o19x6392, o19x6135, o19x6257, o19x2474, o19x1742, o19x6362,
   o19x6110, o19x6383, o19x6305] q19x9f3_part_0163 q19x9f3_part_0164 q19x9f3_part_0165
    q19x9f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0168 : Tree := (.split [o19x6084, o19x6049, o19x6112,
    o19x1824, o19x6366, o19x1929, o19x6300, o19x6353,
   o19x6246, o19x1887, o19x6131, o19x6379, o19x6385, o19x1889, o19x6170, o19x1796, o19x6296,
   o19x2500, o19x2515, o19x6342, o19x2497, o19x6361, o19x2472, o19x2435, o19x6092, o19x6115,
   o19x1882, o19x6386, o19x2193, o19x2462, o19x2197, o19x6387, o19x6355, o19x6345, o19x6138,
   o19x6363, o19x6304, o19x2561] q19x9f3_part_0152 q19x9f3_part_0157 q19x9f3_part_0162
    q19x9f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0169 : Tree := (.split [o19x1928, o19x1903, o19x2240,
    o19x6127, o19x1878, o19x2203, o19x2424, o19x6106,
   o19x6129, o19x6070, o19x1868, o19x1863, o19x6122, o19x6061, o19x1915, o19x6136, o19x6375,
   o19x2443, o19x2444, o19x6365, o19x1757, o19x2475, o19x1906, o19x2447, o19x6356, o19x2235,
   o19x2485, o19x6203, o19x6376, o19x6181, o19x1897, o19x6377, o19x2536, o19x2449, o19x6378,
   o19x6180] q19x9f3_part_0105 q19x9f3_part_0126 q19x9f3_part_0147 q19x9f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0170 : Tree := (.leaf [o19x6200, o19x6135, o19x2053,
    o19x6364])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0171 : Tree := (.leaf [o19x6085])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0172 : Tree := (.leaf [o19x6242,o19x2477])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0173 : Tree := (.leaf
    [o19x6200,o19x6238,o19x2165,o19x6135,o19x2053,o19x6364,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0174 : Tree := (.split [o19x6235, o19x6206, o19x1878,
    o19x6130, o19x1887, o19x2041, o19x2182, o19x2435, o19x6343,
   o19x6305] q19x9f3_part_0170 q19x9f3_part_0171 q19x9f3_part_0172 q19x9f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0175 : Tree := (.leaf [o19x6242, o19x6235, o19x6049,
    o19x1886, o19x2182])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0176 : Tree := (.leaf [o19x1907,o19x1886,o19x2258,o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0177 : Tree := (.leaf
    [o19x1907,o19x1886,o19x6238,o19x1888,o19x2153])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0178 : Tree := (.leaf [o19x6235,o19x1907,o19x6238,o19x2055])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0179 : Tree := (.split [o19x1903, o19x6085, o19x1878,
    o19x1887, o19x6175, o19x1826, o19x6276, o19x2228,
   o19x1868, o19x2179, o19x1797, o19x2317, o19x6365, o19x1906, o19x1909, o19x6180] q19x9f3_part_0175
    q19x9f3_part_0176 q19x9f3_part_0177 q19x9f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0180 : Tree := (.leaf [o19x6235, o19x6085, o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0181 : Tree := (.leaf [o19x6085,o19x1878,o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0182 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0183 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0184 : Tree := (.split [o19x6242, o19x1907, o19x6274,
    o19x6238, o19x1826, o19x2141, o19x6276, o19x2228,
   o19x6290, o19x2153, o19x2055, o19x1906, o19x6362] q19x9f3_part_0180 q19x9f3_part_0181
    q19x9f3_part_0182 q19x9f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0185 : Tree := (.leaf [o19x6343])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0187 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0188 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0189 : Tree := (.split
    [o19x6242,o19x6235,o19x6206,o19x2477,o19x6305] q19x9f3_part_0185 q19x9f3_part_0186
    q19x9f3_part_0187 q19x9f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0190 : Tree := (.split [o19x1928, o19x2252, o19x6128,
   o19x6366, o19x2424, o19x6106, o19x1929, o19x6300, o19x6087, o19x2160, o19x6382, o19x1889,
   o19x1796, o19x6400, o19x2474, o19x6342, o19x2497, o19x6390, o19x6091, o19x2430, o19x2485,
   o19x2462, o19x6383, o19x6355, o19x6345, o19x1820, o19x6363, o19x6286, o19x6304] q19x9f3_part_0174
    q19x9f3_part_0179 q19x9f3_part_0184 q19x9f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0191 : Tree := (.leaf [o19x1929, o19x2317, o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0192 : Tree := (.leaf [o19x1929,o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0193 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0194 : Tree := (.leaf [o19x1929,o19x2317])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0195 : Tree := (.split [o19x1886, o19x6085, o19x1918,
    o19x1868,
   o19x6194, o19x1797, o19x6342] q19x9f3_part_0191 q19x9f3_part_0192 q19x9f3_part_0193
    q19x9f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0196 : Tree := (.leaf [o19x6050,
   o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0197 : Tree := (.leaf [o19x6050,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0198 : Tree := (.leaf [o19x6168,o19x6050,o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0199 : Tree := (.leaf [o19x6274,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0200 : Tree := (.split [o19x1886, o19x6085, o19x1918,
    o19x1868, o19x6194, o19x1797, o19x6166] q19x9f3_part_0196 q19x9f3_part_0197 q19x9f3_part_0198
    q19x9f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0201 : Tree := (.leaf [o19x6085,
   o19x1868])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0202 : Tree := (.leaf [o19x6085,o19x1868])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0203 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0204 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0205 : Tree := (.split [o19x6168, o19x2252, o19x6285,
    o19x6274, o19x1918, o19x6342, o19x6166] q19x9f3_part_0201 q19x9f3_part_0202 q19x9f3_part_0203
    q19x9f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0206 : Tree := (.leaf [o19x1886, o19x1929, o19x1868,
   o19x2153, o19x6345])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0207 : Tree := (.leaf [o19x1886,o19x1918,o19x1868,o19x6403])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0208 : Tree := (.leaf [o19x6168,o19x1918])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0209 : Tree := (.leaf
    [o19x6285,o19x1929,o19x2153,o19x6400,o19x6403,o19x6345])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0210 : Tree := (.split [o19x6242, o19x2252, o19x6274,
    o19x6342, o19x2452] q19x9f3_part_0206 q19x9f3_part_0207 q19x9f3_part_0208 q19x9f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0211 : Tree := (.split [o19x1907, o19x1928, o19x1903,
    o19x6128, o19x1824, o19x6366, o19x2424, o19x6106,
   o19x6300, o19x6382, o19x2258, o19x1826, o19x1888, o19x6276, o19x2228, o19x6122, o19x1889,
   o19x2474, o19x2497, o19x6365, o19x2479, o19x6401, o19x6377, o19x6355, o19x1909, o19x6380,
   o19x1901, o19x6402, o19x6363, o19x6286] q19x9f3_part_0195 q19x9f3_part_0200 q19x9f3_part_0205
    q19x9f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0212 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0213 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0214 : Tree := (.split [o19x1847, o19x2267, o19x6112,
    o19x6353, o19x6129, o19x6246, o19x2204, o19x6113,
   o19x6367, o19x6108, o19x1863, o19x2117, o19x6392, o19x6393, o19x1915, o19x1832, o19x6281,
   o19x6394, o19x6375, o19x2469, o19x2470, o19x2434, o19x6257, o19x2471, o19x6368, o19x2273,
   o19x6121, o19x6395, o19x6396, o19x2472, o19x6384, o19x6397, o19x6092, o19x6398, o19x2193,
   o19x2251, o19x6399, o19x2197, o19x6391, o19x1908] q19x9f3_part_0190 q19x9f3_part_0211
    q19x9f3_part_0212 q19x9f3_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0215 : Tree := (.leaf [o19x6242, o19x1706, o19x6296,
    o19x6197, o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0216 : Tree := (.leaf [o19x1706,o19x6296,o19x6197,o19x6319])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0217 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0218 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0219 : Tree := (.split [o19x1928, o19x6045, o19x6057,
    o19x6248, o19x2088, o19x6119,
   o19x6191, o19x1710, o19x6246, o19x1887, o19x6131, o19x6372, o19x1831, o19x2443, o19x2460,
   o19x6091, o19x6032] q19x9f3_part_0215 q19x9f3_part_0216 q19x9f3_part_0217 q19x9f3_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0220 : Tree := (.leaf [o19x6119, o19x6372])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0221 : Tree := (.leaf [o19x2252,o19x6368])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0222 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0223 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0224 : Tree := (.split [o19x1847, o19x1928, o19x6191,
    o19x1887, o19x1889, o19x1890, o19x1831, o19x2053,
   o19x2469, o19x2460, o19x6091, o19x2475, o19x6032] q19x9f3_part_0220 q19x9f3_part_0221
    q19x9f3_part_0222 q19x9f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0225 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0226 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0227 : Tree := (.split [o19x6247, o19x1731, o19x6195,
    o19x6353,
   o19x6130, o19x6200, o19x2041, o19x2375, o19x1829, o19x2023, o19x2163, o19x1796, o19x2183,
   o19x6358, o19x2432, o19x2165, o19x6135, o19x2374, o19x2058, o19x6341, o19x1756, o19x6409,
   o19x6204, o19x6410, o19x6196, o19x6370, o19x2435, o19x6343, o19x2517, o19x6137, o19x2004,
   o19x2324, o19x6364] q19x9f3_part_0219 q19x9f3_part_0224 q19x9f3_part_0225 q19x9f3_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0228 : Tree := (.leaf [o19x1831, o19x6370])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0230 : Tree := (.leaf [o19x2512,o19x6257])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0231 : Tree := (.leaf [o19x2375,o19x6370])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0232 : Tree := (.split [o19x6247, o19x1731, o19x1887,
    o19x6200, o19x2183, o19x6135, o19x2460, o19x6341, o19x6032,
   o19x2324] q19x9f3_part_0228 q19x9f3_part_0229 q19x9f3_part_0230 q19x9f3_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0233 : Tree := (.leaf [o19x6341, o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0234 : Tree := (.leaf [o19x6112,o19x2204,o19x6392])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0235 : Tree := (.leaf
    [o19x6112,o19x6253,o19x2204,o19x6392,o19x2165,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0236 : Tree := (.leaf
    [o19x2204,o19x2183,o19x2165,o19x6341,o19x2324,o19x2081])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0237 : Tree := (.split [o19x1731, o19x6366, o19x6106,
    o19x1887, o19x6200, o19x6135, o19x2443, o19x6257,
   o19x6120, o19x1908] q19x9f3_part_0233 q19x9f3_part_0234 q19x9f3_part_0235 q19x9f3_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0238 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0239 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0240 : Tree := (.split [o19x1847, o19x1928, o19x2252,
    o19x6195, o19x6300, o19x6130, o19x2041, o19x6108,
   o19x1889, o19x1890, o19x1796, o19x1925, o19x2053, o19x2469, o19x1756, o19x6368, o19x6361,
   o19x6091, o19x2475, o19x2472, o19x2435, o19x6343, o19x6137, o19x2542, o19x6364] q19x9f3_part_0232
    q19x9f3_part_0237 q19x9f3_part_0238 q19x9f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0241 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0242 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0243 : Tree := (.split [o19x6235, o19x6206, o19x6127,
    o19x1883, o19x6068, o19x6087, o19x2160, o19x2103,
   o19x2206, o19x2182, o19x2033, o19x2034, o19x2164, o19x2483, o19x6083, o19x2474, o19x6342,
   o19x6404, o19x6374, o19x2353, o19x6348, o19x6397, o19x2343, o19x6398, o19x6405, o19x2190,
   o19x2485, o19x6406, o19x6193, o19x2020, o19x2431, o19x2506, o19x6407, o19x6391, o19x2335,
   o19x6369, o19x6304, o19x6408, o19x6305] q19x9f3_part_0227 q19x9f3_part_0240 q19x9f3_part_0241
    q19x9f3_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x9f3_part_0244 : Tree := (.split [] q19x9f3_part_0084 q19x9f3_part_0169
    q19x9f3_part_0214 q19x9f3_part_0243)

/-- Generated certificate tree. -/
noncomputable def q19x9f3 : Tree := q19x9f3_part_0244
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
