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


/-- Subdivision tree `q19x9f0` for the tripleq19x9face0 case. -/
noncomputable def q19x9f0_part_0000 : Tree := (.leaf [o19x1724, o19x2091])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0001 : Tree := (.leaf [o19x1724,o19x2091])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0002 : Tree := (.leaf [o19x1724,o19x2091])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0003 : Tree := (.leaf [o19x2162])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0004 : Tree := (.leaf [o19x2162])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0005 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0006 : Tree := (.leaf [o19x2162])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0007 : Tree := (.split [o19x6049] q19x9f0_part_0003
    q19x9f0_part_0004 q19x9f0_part_0005 q19x9f0_part_0006)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0008 : Tree := (.split [o19x6044, o19x1700,
    o19x1701, o19x1728, o19x1703, o19x6045, o19x1704, o19x6046, o19x1710, o19x6047, o19x1713,
    o19x2357, o19x1722, o19x6048, o19x1783, o19x2360] q19x9f0_part_0000 q19x9f0_part_0001
    q19x9f0_part_0002 q19x9f0_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0013 : Tree := (.split [o19x6044,
   o19x1703, o19x1713, o19x6048] q19x9f0_part_0009 q19x9f0_part_0010 q19x9f0_part_0011
    q19x9f0_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0014 : Tree := (.leaf [o19x2015,
   o19x6048, o19x1882])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0015 : Tree := (.leaf [o19x6061,o19x1726,o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0016 : Tree := (.leaf [o19x1726,o19x6048,o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0017 : Tree := (.leaf [o19x6061,o19x2015,o19x1882,o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0018 : Tree := (.split [o19x1703, o19x6057, o19x6058,
    o19x1712, o19x6059, o19x1757, o19x6060] q19x9f0_part_0014 q19x9f0_part_0015 q19x9f0_part_0016
    q19x9f0_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0019 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0020 : Tree := (.leaf [o19x6064,o19x1712,o19x1757])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0021 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0022 : Tree := (.leaf [o19x1712,o19x2015])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0023 : Tree := (.split [o19x1703, o19x6063, o19x6058,
    o19x1713, o19x1718, o19x1752, o19x1726, o19x6048,
   o19x1783] q19x9f0_part_0019 q19x9f0_part_0020 q19x9f0_part_0021 q19x9f0_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0024 : Tree := (.leaf [o19x6058, o19x6067, o19x6068,
   o19x2093])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0025 : Tree := (.leaf [o19x6058,o19x6068,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0026 : Tree := (.leaf [o19x1703,o19x6058])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0027 : Tree := (.leaf [o19x6068,o19x6070])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0028 : Tree := (.split [o19x6057, o19x1707, o19x1712,
    o19x6059, o19x6065, o19x6061, o19x2015, o19x2444,
   o19x1757, o19x1882, o19x1783, o19x6062, o19x6066] q19x9f0_part_0024 q19x9f0_part_0025
    q19x9f0_part_0026 q19x9f0_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0029 : Tree := (.split [o19x1700, o19x6050, o19x6051,
    o19x6049, o19x1728, o19x6052, o19x6053, o19x6054,
   o19x1714, o19x6055, o19x1828, o19x1734, o19x6056, o19x1797, o19x1941] q19x9f0_part_0013
    q19x9f0_part_0018 q19x9f0_part_0023 q19x9f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0030 : Tree := (.leaf [o19x1724,
   o19x1701, o19x2091])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0031 : Tree := (.leaf [o19x2091,o19x2170])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0032 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0033 : Tree := (.leaf [o19x2091,o19x2170])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0034 : Tree := (.leaf [o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0035 : Tree := (.split [o19x1951] q19x9f0_part_0031
    q19x9f0_part_0032 q19x9f0_part_0033 q19x9f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0036 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0037 : Tree := (.leaf [o19x1951])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0038 : Tree := (.leaf [o19x1966])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0039 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0040 : Tree := (.split [o19x2091,o19x2170] q19x9f0_part_0036
    q19x9f0_part_0037 q19x9f0_part_0038 q19x9f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0041 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0043 : Tree := (.leaf [o19x2170])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0045 : Tree := (.split [o19x6050,o19x2091] q19x9f0_part_0041
    q19x9f0_part_0042 q19x9f0_part_0043 q19x9f0_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0046 : Tree := (.split [o19x6044, o19x1700, o19x1728,
    o19x1703, o19x6046, o19x6071, o19x1710, o19x1713,
   o19x6072, o19x1752, o19x6073, o19x6074, o19x1989, o19x2357, o19x2362, o19x6075, o19x6076,
   o19x1781, o19x6048, o19x1783, o19x6077, o19x6078, o19x6066, o19x1941] q19x9f0_part_0030
    q19x9f0_part_0035 q19x9f0_part_0040 q19x9f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0049 : Tree := (.leaf [o19x1703])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0050 : Tree := (.leaf [o19x2425,o19x6082])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0051 : Tree := (.split [o19x6044, o19x6068,
   o19x6081] q19x9f0_part_0047 q19x9f0_part_0048 q19x9f0_part_0049 q19x9f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0052 : Tree := (.leaf [o19x6044,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0053 : Tree := (.leaf [o19x6070,o19x2425,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0054 : Tree := (.leaf [o19x6067,o19x1828,o19x6081])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0055 : Tree := (.leaf [o19x6070,o19x2425,o19x1828,o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0056 : Tree := (.split [o19x6068,o19x2033,o19x2009,o19x1882]
    q19x9f0_part_0052 q19x9f0_part_0053 q19x9f0_part_0054 q19x9f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0057 : Tree := (.leaf [o19x1703,o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0058 : Tree := (.leaf [o19x1703,o19x6068])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0059 : Tree := (.leaf [o19x1703,o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0060 : Tree := (.leaf [o19x6068])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0061 : Tree := (.split [o19x6044,o19x6081] q19x9f0_part_0057
    q19x9f0_part_0058 q19x9f0_part_0059 q19x9f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0062 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0063 : Tree := (.leaf [o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0064 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0065 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0066 : Tree := (.split
    [o19x1706,o19x6068,o19x6070,o19x2425,o19x2009,o19x6081] q19x9f0_part_0062 q19x9f0_part_0063
    q19x9f0_part_0064 q19x9f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0067 : Tree := (.split [o19x1700, o19x6050, o19x6051,
    o19x6049, o19x1728, o19x6045, o19x6057, o19x1704,
   o19x1707, o19x1731, o19x1710, o19x6079, o19x6047, o19x2093, o19x6059, o19x2355, o19x1829,
   o19x6056, o19x2015, o19x6080, o19x1783, o19x2388, o19x6066] q19x9f0_part_0051 q19x9f0_part_0056
    q19x9f0_part_0061 q19x9f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0068 : Tree := (.split [o19x6020, o19x1656, o19x1657,
    o19x1658, o19x1659, o19x1660, o19x6021,
    o19x6022, o19x1667, o19x6023, o19x1668, o19x1669, o19x6024, o19x6025, o19x6026, o19x1672,
    o19x6027, o19x6028, o19x1799, o19x6029, o19x6030, o19x1675, o19x1677, o19x1678, o19x1680,
    o19x6031, o19x6032, o19x1681, o19x1682, o19x1683, o19x6033, o19x6034, o19x6035, o19x6036,
    o19x1686, o19x6037, o19x1835, o19x1687, o19x6038, o19x1688, o19x1689, o19x1815, o19x6039,
    o19x6040, o19x1697, o19x6041, o19x6042, o19x1699, o19x6043] q19x9f0_part_0008 q19x9f0_part_0029
    q19x9f0_part_0046 q19x9f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0069 : Tree := (.leaf [o19x1703, o19x6059, o19x2025,
    o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0070 : Tree := (.leaf
    [o19x1847,o19x6106,o19x6107,o19x6059,o19x6108,o19x1968,o19x2025,o19x1854,o19x6109])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0071 : Tree := (.leaf
    [o19x1847,o19x1703,o19x1968,o19x1752,o19x1854,o19x6109,o19x6110])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0072 : Tree := (.leaf
    [o19x1847,o19x6057,o19x6059,o19x2025,o19x1854,o19x6110])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0073 : Tree := (.split [o19x6105, o19x6023, o19x6024,
    o19x6055, o19x6025,
   o19x6026, o19x1677, o19x6062] q19x9f0_part_0069 q19x9f0_part_0070 q19x9f0_part_0071
    q19x9f0_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0074 : Tree := (.leaf [o19x6024, o19x6055, o19x6025,
    o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0075 : Tree := (.leaf [o19x2477,o19x6112,o19x6113,o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0076 : Tree := (.leaf
    [o19x2477,o19x6113,o19x6055,o19x6026,o19x6114])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0077 : Tree := (.leaf
    [o19x6113,o19x1873,o19x6055,o19x1867,o19x6115])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0078 : Tree := (.split [o19x1847, o19x6106, o19x1861,
    o19x6107, o19x6023, o19x6108, o19x1968, o19x6111,
   o19x1863, o19x1854, o19x6062] q19x9f0_part_0074 q19x9f0_part_0075 q19x9f0_part_0076
    q19x9f0_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0079 : Tree := (.leaf [o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0080 : Tree := (.leaf [o19x6118])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0081 : Tree := (.leaf [o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0082 : Tree := (.leaf [o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0083 : Tree := (.split [o19x1847, o19x1703, o19x6105,
    o19x6107, o19x6023, o19x6055, o19x1968, o19x1752,
   o19x6026, o19x6116, o19x1854, o19x6109, o19x6114, o19x6117] q19x9f0_part_0079 q19x9f0_part_0080
    q19x9f0_part_0081 q19x9f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0084 : Tree := (.leaf [o19x6057, o19x6070, o19x6059,
    o19x6024, o19x1863, o19x6025,
   o19x2025, o19x1884, o19x6120])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0085 : Tree := (.leaf
    [o19x6070,o19x1873,o19x1968,o19x1863,o19x6121,o19x1881,o19x6120,o19x6115,o19x1880])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0086 : Tree := (.leaf [o19x6024,o19x1968,o19x1863,o19x6025])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0087 : Tree := (.leaf [o19x6057, o19x1883, o19x6070,
    o19x1873, o19x1863, o19x2025, o19x1884, o19x1881,
   o19x2499, o19x6120])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0088 : Tree := (.split [o19x1847, o19x6119, o19x1861,
    o19x6055, o19x6111, o19x1851, o19x1867, o19x1854,
   o19x6062, o19x6110] q19x9f0_part_0084 q19x9f0_part_0085 q19x9f0_part_0086 q19x9f0_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0089 : Tree := (.split [o19x1701, o19x6049,
   o19x6020, o19x6098, o19x6052, o19x6099, o19x1824, o19x6100, o19x6054, o19x1826, o19x1827,
   o19x6101, o19x1828, o19x1829, o19x1734, o19x1831, o19x2522, o19x1835, o19x1836, o19x1941,
   o19x6102, o19x6103, o19x6104] q19x9f0_part_0073 q19x9f0_part_0078 q19x9f0_part_0083
    q19x9f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0090 : Tree := (.leaf [o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0091 : Tree := (.leaf [o19x1907,o19x6127,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0092 : Tree := (.leaf [o19x1907,o19x6127,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0093 : Tree := (.leaf [o19x6127,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0094 : Tree := (.split [o19x6049, o19x1903, o19x6126,
    o19x6071, o19x6054, o19x1867, o19x1941, o19x6103] q19x9f0_part_0090 q19x9f0_part_0091
    q19x9f0_part_0092 q19x9f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0095 : Tree := (.leaf [o19x1867, o19x1941,
   o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0096 : Tree := (.leaf [o19x6129,o19x1867])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0097 : Tree := (.leaf [o19x6026,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0098 : Tree := (.leaf [o19x6129,o19x1867])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0099 : Tree := (.split [o19x1907, o19x6049, o19x1903,
    o19x6128, o19x6127, o19x1905] q19x9f0_part_0095 q19x9f0_part_0096 q19x9f0_part_0097
    q19x9f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0100 : Tree := (.leaf [o19x6049, o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0101 : Tree := (.leaf [o19x6128,o19x1906])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0103 : Tree := (.leaf [o19x6049,o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0104 : Tree := (.split [o19x1907, o19x1903, o19x6127,
    o19x6126, o19x6071, o19x6026, o19x1905, o19x1908] q19x9f0_part_0100 q19x9f0_part_0101
    q19x9f0_part_0102 q19x9f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0105 : Tree := (.leaf [o19x6054, o19x1905, o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0106 : Tree := (.leaf [o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0107 : Tree := (.leaf [o19x1905,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0108 : Tree := (.leaf [o19x1880])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0109 : Tree := (.split [o19x6049, o19x1903, o19x6127,
    o19x6126, o19x6129, o19x6130, o19x6131, o19x1867] q19x9f0_part_0105 q19x9f0_part_0106
    q19x9f0_part_0107 q19x9f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0110 : Tree := (.split [o19x1847, o19x6050, o19x2477,
    o19x6020, o19x6112, o19x6098, o19x1878, o19x6106,
   o19x1826, o19x1861, o19x6113, o19x1888, o19x1868, o19x1828, o19x6111, o19x1863, o19x6122,
   o19x1854, o19x6031, o19x6123, o19x1833, o19x6124, o19x6038, o19x6125, o19x2525] q19x9f0_part_0094
    q19x9f0_part_0099 q19x9f0_part_0104 q19x9f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0111 : Tree := (.leaf [o19x6049, o19x1827, o19x6113])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0112 : Tree := (.leaf
    [o19x1903,o19x6112,o19x6126,o19x6113,o19x6118,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0113 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0114 : Tree := (.leaf [o19x6049,o19x1827,o19x6113,o19x6118])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0115 : Tree := (.split [o19x1907, o19x6052, o19x6054,
    o19x6132, o19x1752, o19x1905, o19x1831,
   o19x2362, o19x6048, o19x6114, o19x1941] q19x9f0_part_0111 q19x9f0_part_0112 q19x9f0_part_0113
    q19x9f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0116 : Tree := (.leaf [o19x6052, o19x6054, o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0117 : Tree := (.leaf [o19x6127,o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0118 : Tree := (.leaf [o19x1878,o19x6054,o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0119 : Tree := (.leaf [o19x1878,o19x6054,o19x1941])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0120 : Tree := (.split [o19x1907, o19x1903, o19x6112,
    o19x6126, o19x6113, o19x6118, o19x1905, o19x6124,
   o19x1908] q19x9f0_part_0116 q19x9f0_part_0117 q19x9f0_part_0118 q19x9f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0121 : Tree := (.leaf [o19x6118, o19x6114])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0122 : Tree := (.leaf [o19x6118])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0123 : Tree := (.leaf [o19x6118,o19x6114])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0124 : Tree := (.leaf [o19x6126,o19x6118])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0125 : Tree := (.split [o19x1907, o19x1903, o19x6052,
    o19x6054, o19x6113, o19x6133, o19x1905, o19x2362,
   o19x6060, o19x1908, o19x6134] q19x9f0_part_0121 q19x9f0_part_0122 q19x9f0_part_0123
    q19x9f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0126 : Tree := (.leaf [o19x1703, o19x1752])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0127 : Tree := (.leaf [o19x1907,o19x1903,o19x6126,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0128 : Tree := (.leaf [o19x1907,o19x1903,o19x6126,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0129 : Tree := (.leaf [o19x6126,o19x1861])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0130 : Tree := (.split [o19x2477, o19x6049, o19x6112,
    o19x6052, o19x6054, o19x6113, o19x6118, o19x1905,
   o19x1831, o19x1836, o19x1941] q19x9f0_part_0126 q19x9f0_part_0127 q19x9f0_part_0128
    q19x9f0_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0131 : Tree := (.split [o19x1847, o19x6050, o19x6020,
    o19x6098, o19x6099, o19x1824, o19x6106, o19x6100,
   o19x6071, o19x1826, o19x6107, o19x6023, o19x6101, o19x6108, o19x1916, o19x1968, o19x6111,
   o19x6026, o19x1851, o19x1854, o19x2009, o19x6075, o19x1833, o19x6037, o19x6038, o19x6117,
   o19x2525] q19x9f0_part_0115 q19x9f0_part_0120 q19x9f0_part_0125 q19x9f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0132 : Tree := (.leaf [o19x6098, o19x6101, o19x6055])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0133 : Tree := (.leaf [o19x6098,o19x6139,o19x6101,o19x2443])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0134 : Tree := (.leaf
    [o19x6098,o19x6101,o19x6055,o19x1968,o19x1976])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0135 : Tree := (.leaf [o19x6055,o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0136 : Tree := (.split [o19x6020, o19x6099, o19x1883,
    o19x6131, o19x6121, o19x6120, o19x2014, o19x6103] q19x9f0_part_0132 q19x9f0_part_0133
    q19x9f0_part_0134 q19x9f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0137 : Tree := (.leaf [o19x2477, o19x6020, o19x6098,
    o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0138 : Tree := (.leaf [o19x2477,o19x6020,o19x6098,o19x2343])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0139 : Tree := (.leaf
    [o19x2477,o19x6020,o19x6098,o19x6113,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0140 : Tree := (.leaf [o19x1928,o19x1883,o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0141 : Tree := (.split [o19x6112, o19x6127, o19x6131,
    o19x1826, o19x6070, o19x6101, o19x2443, o19x1880] q19x9f0_part_0137 q19x9f0_part_0138
    q19x9f0_part_0139 q19x9f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0142 : Tree := (.leaf [o19x2477,
   o19x6113, o19x6121, o19x1880, o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0143 : Tree := (.leaf [o19x2477,o19x6127,o19x6131,o19x6113])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0144 : Tree := (.leaf [o19x2477,o19x6113,o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0145 : Tree := (.leaf [o19x2477,o19x1883,o19x6131,o19x6121])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0146 : Tree := (.split [o19x6020, o19x6112, o19x6098,
    o19x6101, o19x1976, o19x2443, o19x6103] q19x9f0_part_0142 q19x9f0_part_0143 q19x9f0_part_0144
    q19x9f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0147 : Tree := (.leaf [o19x1929, o19x6140, o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0148 : Tree := (.leaf [o19x1928,o19x6127,o19x1826])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0149 : Tree := (.leaf [o19x6020,o19x6101,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0150 : Tree := (.leaf [o19x1928,o19x6127,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0151 : Tree := (.split [o19x1883, o19x6131, o19x6139,
    o19x6070, o19x1925, o19x2443, o19x6121, o19x6120,
   o19x1880, o19x2014] q19x9f0_part_0147 q19x9f0_part_0148 q19x9f0_part_0149 q19x9f0_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0152 : Tree := (.split [o19x1847, o19x6050, o19x6049,
    o19x1903, o19x6106, o19x6054, o19x6130, o19x1827,
   o19x1861, o19x1828, o19x6111, o19x1863, o19x1831, o19x6135, o19x6136, o19x1867, o19x1881,
   o19x1854, o19x6115, o19x6137, o19x1941, o19x6110, o19x2536, o19x6138, o19x2525] q19x9f0_part_0136
    q19x9f0_part_0141 q19x9f0_part_0146 q19x9f0_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0153 : Tree := (.split [o19x6084, o19x1728, o19x6085,
    o19x6086, o19x6053, o19x1656, o19x1659, o19x6087,
   o19x1790, o19x1714, o19x1667, o19x1794, o19x2401, o19x6056, o19x1795, o19x1796, o19x1797,
   o19x1799, o19x6029, o19x2024, o19x6088, o19x6089, o19x1806, o19x6090, o19x6091, o19x1681,
   o19x1809, o19x6092, o19x1810, o19x1813, o19x6069, o19x6093, o19x1815, o19x1816, o19x6094,
   o19x6095, o19x6096, o19x1820, o19x1821, o19x6097, o19x1823] q19x9f0_part_0089 q19x9f0_part_0110
    q19x9f0_part_0131 q19x9f0_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0154 : Tree := (.leaf [o19x6073, o19x6029])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0156 : Tree := (.leaf [o19x2154])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0157 : Tree := (.leaf [o19x6073,o19x6029])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0158 : Tree := (.split [o19x6044, o19x2547, o19x6161,
   o19x2091, o19x6111, o19x6077] q19x9f0_part_0154 q19x9f0_part_0155 q19x9f0_part_0156
    q19x9f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0159 : Tree := (.leaf [o19x6044, o19x2547, o19x6161,
    o19x6077])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0160 : Tree := (.leaf
    [o19x2547,o19x1824,o19x1826,o19x6029,o19x6164])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0161 : Tree := (.leaf [o19x6044,o19x2547,o19x6029,o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0162 : Tree := (.leaf
    [o19x6161,o19x1658,o19x1826,o19x6029,o19x2357,o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0163 : Tree := (.split [o19x6086, o19x1656, o19x2296,
    o19x6107, o19x6101, o19x1968, o19x6111, o19x2288,
   o19x1961, o19x6162, o19x6163] q19x9f0_part_0159 q19x9f0_part_0160 q19x9f0_part_0161
    q19x9f0_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0164 : Tree := (.leaf [o19x2091,o19x6077,o19x2154])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0165 : Tree := (.leaf [o19x2172])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0166 : Tree := (.leaf [o19x2091,o19x6077,o19x2154])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0167 : Tree := (.leaf [o19x2091,o19x6077])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0168 : Tree := (.split
    [o19x6044,o19x2547,o19x6161,o19x2296,o19x6111] q19x9f0_part_0164 q19x9f0_part_0165
    q19x9f0_part_0166 q19x9f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0169 : Tree := (.leaf [o19x2091, o19x6073,
   o19x2170])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0170 : Tree := (.leaf [o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0171 : Tree := (.leaf [o19x2547,o19x6111])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0172 : Tree := (.leaf [o19x6049,o19x6073])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0173 : Tree := (.split [o19x6044, o19x6161, o19x2296,
    o19x6029, o19x2357, o19x1683] q19x9f0_part_0169 q19x9f0_part_0170 q19x9f0_part_0171
    q19x9f0_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0174 : Tree := (.split [o19x6020, o19x6063, o19x6151,
    o19x6053, o19x6099, o19x1660, o19x1713,
   o19x1948, o19x1827, o19x6152, o19x1668, o19x1949, o19x6055, o19x6153, o19x6025, o19x1734,
   o19x6056, o19x1795, o19x1989, o19x1799, o19x2509, o19x6154, o19x1675, o19x1677, o19x6155,
   o19x1951, o19x6076, o19x6156, o19x6034, o19x6157, o19x1997, o19x6158, o19x6078, o19x1987,
   o19x6040, o19x6159, o19x6041, o19x6160, o19x6134] q19x9f0_part_0158 q19x9f0_part_0163
    q19x9f0_part_0168 q19x9f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0175 : Tree := (.leaf [o19x6119,
   o19x1713, o19x6154, o19x1675, o19x6155, o19x6163, o19x1997])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0176 : Tree := (.leaf [o19x1724,o19x1889,o19x6166,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0177 : Tree := (.leaf
    [o19x1724,o19x1713,o19x6155,o19x6166,o19x6163])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0178 : Tree := (.leaf [o19x6084,o19x6166,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0179 : Tree := (.split [o19x6063, o19x6151, o19x1827,
    o19x1668, o19x6055,
   o19x6056, o19x1989, o19x1969, o19x6078, o19x1987, o19x6160, o19x6134] q19x9f0_part_0175
    q19x9f0_part_0176 q19x9f0_part_0177 q19x9f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0180 : Tree := (.leaf [o19x6078, o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0181 : Tree := (.leaf [o19x1847,o19x6050,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0182 : Tree := (.leaf [o19x2240,o19x6078,o19x1908])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0183 : Tree := (.leaf [o19x1847,o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0184 : Tree := (.split [o19x1724, o19x1907, o19x6056,
    o19x1889, o19x1796, o19x1905, o19x1969, o19x1987,
   o19x6097, o19x6134] q19x9f0_part_0180 q19x9f0_part_0181 q19x9f0_part_0182 q19x9f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0185 : Tree := (.leaf [o19x6155, o19x6163, o19x6167])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0186 : Tree := (.leaf [o19x1889,o19x6097,o19x6167])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0187 : Tree := (.leaf [o19x6168,o19x1889,o19x1905,o19x6155])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0188 : Tree := (.leaf [o19x1889,o19x1905])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0189 : Tree := (.split [o19x1724, o19x1907, o19x6063,
    o19x6056, o19x6166, o19x6158, o19x6078, o19x1987,
   o19x6160, o19x6134] q19x9f0_part_0185 q19x9f0_part_0186 q19x9f0_part_0187 q19x9f0_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0190 : Tree := (.leaf [o19x1969, o19x1987,
   o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0191 : Tree := (.leaf
    [o19x1724,o19x1907,o19x1847,o19x6085,o19x1851])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0192 : Tree := (.leaf
    [o19x1724,o19x1907,o19x1969,o19x1987,o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0193 : Tree := (.leaf [o19x1847,o19x6085,o19x1851])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0194 : Tree := (.split [o19x6084, o19x6105, o19x1827,
    o19x1668, o19x6055, o19x6056, o19x1889, o19x1796,
   o19x1831, o19x6166, o19x6078, o19x6169, o19x6097, o19x1823] q19x9f0_part_0190 q19x9f0_part_0191
    q19x9f0_part_0192 q19x9f0_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0195 : Tree := (.split [o19x6020, o19x6086, o19x6053,
    o19x1656, o19x6099, o19x1824, o19x6106, o19x6100,
   o19x6079, o19x1790, o19x1826, o19x2296, o19x1714, o19x6107, o19x1667, o19x6165, o19x6101,
   o19x1916, o19x6132, o19x1968, o19x6111, o19x2288, o19x1734, o19x2401, o19x1795, o19x1797,
   o19x1799, o19x6029, o19x1854, o19x1833, o19x6156, o19x1977, o19x6034, o19x6114, o19x1816,
   o19x6094, o19x6117, o19x6041] q19x9f0_part_0179 q19x9f0_part_0184 q19x9f0_part_0189
    q19x9f0_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0196 : Tree := (.leaf [o19x6168, o19x6161, o19x6056,
    o19x2154])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0197 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0198 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0199 : Tree := (.leaf [o19x6168,o19x6056])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0200 : Tree := (.split [o19x1723, o19x6053, o19x1713,
    o19x1948, o19x6153,
   o19x6157, o19x2172, o19x6174] q19x9f0_part_0196 q19x9f0_part_0197 q19x9f0_part_0198
    q19x9f0_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0201 : Tree := (.leaf [o19x6053, o19x1713, o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0202 : Tree := (.leaf
    [o19x6053,o19x1713,o19x6056,o19x1816,o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0203 : Tree := (.leaf [o19x1713,o19x1816,o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0204 : Tree := (.leaf
    [o19x6053,o19x1713,o19x6056,o19x1816,o19x6176])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0205 : Tree := (.split [o19x6168, o19x6020, o19x1824,
    o19x6106, o19x6175, o19x1826, o19x6029, o19x6166,
   o19x6167] q19x9f0_part_0201 q19x9f0_part_0202 q19x9f0_part_0203 q19x9f0_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0206 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0207 : Tree := (.leaf [o19x6175])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0209 : Tree := (.leaf [o19x6175])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0210 : Tree := (.split [o19x6168, o19x6020, o19x1824,
    o19x6106, o19x1713, o19x1826, o19x6029, o19x6166,
   o19x6176, o19x2172, o19x2423, o19x6177] q19x9f0_part_0206 q19x9f0_part_0207 q19x9f0_part_0208
    q19x9f0_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0211 : Tree := (.leaf [o19x1660, o19x1948])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0212 : Tree := (.leaf [o19x1656,o19x6166,o19x6167])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0213 : Tree := (.leaf [o19x6168,o19x6166,o19x6167])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0214 : Tree := (.leaf [o19x1656,o19x6119])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0215 : Tree := (.split [o19x6020, o19x6086, o19x6053,
    o19x1824, o19x6106, o19x1713, o19x1826, o19x6056,
   o19x6029, o19x1999, o19x6157] q19x9f0_part_0211 q19x9f0_part_0212 q19x9f0_part_0213
    q19x9f0_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0216 : Tree := (.split [o19x1724, o19x6063, o19x6151,
    o19x6099, o19x6100, o19x2296, o19x6101, o19x1949,
   o19x6055, o19x1968, o19x6111, o19x2288, o19x1734, o19x2401, o19x1795, o19x6170, o19x1989,
   o19x1976, o19x1961, o19x6155, o19x1995, o19x6164, o19x6163, o19x6156, o19x6034, o19x1997,
   o19x6171, o19x6158, o19x6078, o19x6172, o19x1987, o19x1691, o19x6117, o19x6159, o19x6041,
   o19x6173, o19x6160, o19x6134] q19x9f0_part_0200 q19x9f0_part_0205 q19x9f0_part_0210
    q19x9f0_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0217 : Tree := (.leaf [o19x6161, o19x6073, o19x2357,
    o19x1783, o19x6077,
   o19x6160, o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0218 : Tree := (.leaf
    [o19x1824,o19x1826,o19x2296,o19x1968,o19x6169,o19x6160,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0219 : Tree := (.leaf
    [o19x2296,o19x1968,o19x2288,o19x6155,o19x1987,o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0220 : Tree := (.leaf
    [o19x1729,o19x1718,o19x1829,o19x6066,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0221 : Tree := (.split [o19x6049, o19x6063, o19x1658,
    o19x6064, o19x1713, o19x1948, o19x1714,
   o19x1989, o19x6029, o19x1831, o19x1675, o19x1757, o19x6178, o19x6156, o19x6179, o19x1997,
   o19x1689, o19x6158, o19x6041] q19x9f0_part_0217 q19x9f0_part_0218 q19x9f0_part_0219
    q19x9f0_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0222 : Tree := (.leaf [o19x6085, o19x6064, o19x2296,
    o19x1980, o19x1675, o19x2530, o19x1969])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0223 : Tree := (.leaf [o19x1701,o19x6084,o19x1916,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0224 : Tree := (.leaf
    [o19x6084,o19x2296,o19x1916,o19x6111,o19x2288,o19x1889,o19x1969,o19x6160])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0225 : Tree := (.leaf [o19x1701,o19x6084,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0226 : Tree := (.split [o19x6049, o19x1824, o19x6106,
    o19x1826, o19x1714, o19x6107, o19x6165, o19x6132,
   o19x1968, o19x1829, o19x2401, o19x1795, o19x1989, o19x1796, o19x6029, o19x1831, o19x1854,
   o19x6156, o19x6109, o19x1816, o19x6117, o19x6096, o19x1821, o19x6097, o19x1823] q19x9f0_part_0222
    q19x9f0_part_0223 q19x9f0_part_0224 q19x9f0_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0227 : Tree := (.leaf [o19x6049,
   o19x1658, o19x1713, o19x1948, o19x6111, o19x1831, o19x6155, o19x6179, o19x1997, o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0228 : Tree := (.leaf
    [o19x6106,o19x6111,o19x1854,o19x1816,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0229 : Tree := (.leaf
    [o19x6106,o19x1713,o19x6111,o19x6154,o19x6155,o19x1854,o19x6163,o19x1997])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0230 : Tree := (.leaf
    [o19x6049,o19x1713,o19x1831,o19x1689,o19x6169,o19x1823])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0231 : Tree := (.split [o19x6063, o19x1824, o19x6064,
    o19x1826, o19x2296, o19x1714, o19x6107, o19x6165,
   o19x6132, o19x1968, o19x2288, o19x1795, o19x1989, o19x6029, o19x1675, o19x1961, o19x6156,
   o19x6109, o19x6158, o19x1987, o19x6117, o19x6041, o19x6160, o19x6134] q19x9f0_part_0227
    q19x9f0_part_0228 q19x9f0_part_0229 q19x9f0_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0232 : Tree := (.leaf [o19x6050, o19x1658, o19x1713,
    o19x6179, o19x6158, o19x6117])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0233 : Tree := (.leaf
    [o19x1701,o19x6084,o19x1968,o19x2401,o19x6090,o19x6109,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0234 : Tree := (.leaf
    [o19x6064,o19x1968,o19x1989,o19x2530,o19x6156,o19x6158,o19x1816,o19x6117])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0235 : Tree := (.leaf
    [o19x6050,o19x6059,o19x2401,o19x6179,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0236 : Tree := (.split [o19x6049, o19x6085, o19x1824,
    o19x1826, o19x1714, o19x1829, o19x1796, o19x6029,
   o19x1831, o19x1675, o19x6089, o19x1757, o19x1689, o19x6096, o19x1821, o19x1823] q19x9f0_part_0232
    q19x9f0_part_0233 q19x9f0_part_0234 q19x9f0_part_0235)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0237 : Tree := (.split [o19x6020, o19x6086, o19x6053,
    o19x1656, o19x6099, o19x6100, o19x6119, o19x1790,
   o19x6105, o19x1827, o19x1667, o19x1668, o19x1669, o19x6101, o19x6055, o19x6025, o19x1734,
   o19x6056, o19x1797, o19x1799, o19x1677, o19x6162, o19x1963, o19x1810, o19x6094, o19x6078,
   o19x6040] q19x9f0_part_0221 q19x9f0_part_0226 q19x9f0_part_0231 q19x9f0_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0238 : Tree := (.split [o19x1728, o19x1703, o19x6098,
    o19x6052, o19x6054, o19x6141, o19x1932, o19x6023,
   o19x1828, o19x1752, o19x6026, o19x1777, o19x6074, o19x6028, o19x1935, o19x6142, o19x1802,
   o19x6143, o19x6116, o19x6144, o19x6145, o19x2541, o19x6146, o19x1680, o19x6147, o19x6148,
   o19x6031, o19x1726, o19x6149, o19x2362, o19x6075, o19x1809, o19x1781, o19x1835, o19x6048,
   o19x6060, o19x1815, o19x1940, o19x1941, o19x1943, o19x2456, o19x6095, o19x6104, o19x1944,
   o19x6150] q19x9f0_part_0174 q19x9f0_part_0195 q19x9f0_part_0216 q19x9f0_part_0237)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0239 : Tree := (.leaf [o19x6079, o19x6131,
   o19x2331, o19x6193])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0240 : Tree := (.leaf [o19x1657,o19x6131,o19x6069,o19x6193])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0241 : Tree := (.leaf [o19x6079,o19x2331])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0242 : Tree := (.leaf [o19x6131,o19x6193])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0243 : Tree := (.split [o19x6051, o19x1883,
   o19x6191, o19x6192, o19x6083, o19x6080, o19x2505, o19x6066] q19x9f0_part_0239 q19x9f0_part_0240
    q19x9f0_part_0241 q19x9f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0244 : Tree := (.leaf [o19x6051])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0245 : Tree := (.leaf [o19x6084,o19x6051,o19x6087,o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0246 : Tree := (.leaf [o19x6051])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0247 : Tree := (.leaf [o19x6051,o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0248 : Tree := (.split [o19x1883, o19x6191, o19x6131,
    o19x1828, o19x6194, o19x1797, o19x2460, o19x6083,
   o19x1836, o19x6120, o19x6069] q19x9f0_part_0244 q19x9f0_part_0245 q19x9f0_part_0246
    q19x9f0_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0249 : Tree := (.leaf [o19x1883, o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0250 : Tree := (.leaf [o19x1883,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0251 : Tree := (.leaf [o19x1883,o19x6069,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0252 : Tree := (.leaf [o19x1883,o19x6131,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0253 : Tree := (.split [o19x6051, o19x1657, o19x6023,
    o19x1828, o19x1797, o19x6192, o19x6083, o19x6036,
   o19x1835, o19x1836, o19x6066] q19x9f0_part_0249 q19x9f0_part_0250 q19x9f0_part_0251
    q19x9f0_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0254 : Tree := (.leaf [o19x6195, o19x6193])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0255 : Tree := (.leaf [o19x6195,o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0257 : Tree := (.leaf [o19x6195,o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0258 : Tree := (.split [o19x6051, o19x1883, o19x6191,
    o19x6131, o19x2460, o19x6083, o19x6080, o19x1836,
   o19x6069, o19x6082] q19x9f0_part_0254 q19x9f0_part_0255 q19x9f0_part_0256 q19x9f0_part_0257)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0259 : Tree := (.split [o19x1700, o19x6045,
   o19x6057, o19x1704, o19x1656, o19x1706, o19x1707, o19x1658, o19x6068, o19x6047, o19x6070,
   o19x6059, o19x2425, o19x1669, o19x6024, o19x2355, o19x6182, o19x6025, o19x6026, o19x1734,
   o19x1925, o19x6029, o19x2015, o19x6183, o19x6184, o19x6185, o19x6186, o19x6187, o19x6188,
   o19x1687, o19x1689, o19x1783, o19x6189, o19x2020, o19x6190] q19x9f0_part_0243 q19x9f0_part_0248
    q19x9f0_part_0253 q19x9f0_part_0258)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0260 : Tree := (.leaf [o19x1704, o19x1656, o19x2031,
    o19x1712, o19x6024, o19x1863, o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0261 : Tree := (.leaf [o19x1847,o19x1656,o19x1863,o19x6136])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0262 : Tree := (.leaf [o19x1847,o19x1656,o19x1712,o19x1863])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0263 : Tree := (.leaf
    [o19x2031,o19x6191,o19x1712,o19x1863,o19x2034])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0264 : Tree := (.split [o19x2030, o19x2369, o19x6045,
    o19x6057, o19x1669,
   o19x6055, o19x2023, o19x2025, o19x2460, o19x6184, o19x6187, o19x6157, o19x1689, o19x6197,
   o19x6198] q19x9f0_part_0260 q19x9f0_part_0261 q19x9f0_part_0262 q19x9f0_part_0263)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0265 : Tree := (.leaf [o19x1669, o19x6026, o19x6029,
    o19x2025, o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0266 : Tree := (.leaf [o19x1928,o19x6127,o19x6139])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0267 : Tree := (.leaf [o19x6029,o19x6096,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0268 : Tree := (.leaf [o19x1928,o19x6127,o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0269 : Tree := (.split [o19x1847, o19x1656, o19x2425,
    o19x6111, o19x1863, o19x1799, o19x6136, o19x2443,
   o19x6090, o19x1854, o19x2525] q19x9f0_part_0265 q19x9f0_part_0266 q19x9f0_part_0267
    q19x9f0_part_0268)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0270 : Tree := (.leaf [o19x2030, o19x6020, o19x6199])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0271 : Tree := (.leaf [o19x1854,o19x2525])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0272 : Tree := (.leaf [o19x6020,o19x6052,o19x1854])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0273 : Tree := (.leaf [o19x2030,o19x1689])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0274 : Tree := (.split [o19x1847, o19x6057, o19x1656,
    o19x1669, o19x6055, o19x6111, o19x1863, o19x6026,
   o19x6029, o19x6136, o19x2025, o19x6090, o19x6096] q19x9f0_part_0270 q19x9f0_part_0271
    q19x9f0_part_0272 q19x9f0_part_0273)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0275 : Tree := (.leaf [o19x6045,
   o19x2031, o19x6191, o19x1712, o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0276 : Tree := (.leaf [o19x1847,o19x1656,o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0277 : Tree := (.leaf [o19x1847,o19x6045,o19x1656])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0278 : Tree := (.leaf
    [o19x6045,o19x2031,o19x6191,o19x6200,o19x2533])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0279 : Tree := (.split [o19x2030, o19x2369, o19x6057,
    o19x2424, o19x1669, o19x1863, o19x2034, o19x2023,
   o19x6136, o19x2025, o19x2443, o19x2460, o19x6157, o19x1689, o19x6197] q19x9f0_part_0275
    q19x9f0_part_0276 q19x9f0_part_0277 q19x9f0_part_0278)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0280 : Tree := (.split [o19x6084, o19x1903, o19x1706,
    o19x1883, o19x6068, o19x6129, o19x6087, o19x6130,
   o19x6175, o19x6131, o19x1790, o19x6140, o19x1714, o19x1873, o19x1828, o19x6122, o19x1734,
   o19x2019, o19x1796, o19x1925, o19x1915, o19x1831, o19x6135, o19x2024, o19x1867, o19x6121,
   o19x1881, o19x1999, o19x6196, o19x6120, o19x6115, o19x6069, o19x6093, o19x1880, o19x2020,
   o19x1817, o19x6190, o19x6110] q19x9f0_part_0264 q19x9f0_part_0269 q19x9f0_part_0274
    q19x9f0_part_0279)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0281 : Tree := (.leaf [o19x6045, o19x1706, o19x2425,
    o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0282 : Tree := (.leaf [o19x6045,o19x1706,o19x2425,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0283 : Tree := (.leaf [o19x6058,o19x2425,o19x6065])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0284 : Tree := (.leaf [o19x6045,o19x1706,o19x2425,o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0285 : Tree := (.split [o19x1700, o19x6051, o19x1657,
    o19x6068, o19x1712, o19x6105,
   o19x6070, o19x6023, o19x1668, o19x2015, o19x6035, o19x1835, o19x6120, o19x1688, o19x6189]
    q19x9f0_part_0281 q19x9f0_part_0282 q19x9f0_part_0283 q19x9f0_part_0284)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0286 : Tree := (.leaf [o19x6099,
   o19x1883, o19x6199, o19x1712, o19x2425, o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0287 : Tree := (.leaf
    [o19x6099,o19x1883,o19x1863,o19x1925,o19x1854])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0288 : Tree := (.leaf [o19x6098,o19x6099,o19x1851])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0289 : Tree := (.leaf
    [o19x1903,o19x1883,o19x6199,o19x2425,o19x1863,o19x1925])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0290 : Tree := (.split [o19x1847, o19x6084, o19x6053,
    o19x6087, o19x1796, o19x6090, o19x1835, o19x2499,
   o19x6120, o19x1813, o19x6093, o19x6190, o19x6201, o19x6110, o19x6096] q19x9f0_part_0286
    q19x9f0_part_0287 q19x9f0_part_0288 q19x9f0_part_0289)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0291 : Tree := (.leaf [o19x1700, o19x6051, o19x1712,
    o19x2015, o19x6190])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0292 : Tree := (.leaf
    [o19x1847,o19x6084,o19x6098,o19x6090,o19x6120,o19x1813,o19x6110,o19x6096])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0293 : Tree := (.leaf
    [o19x6098,o19x2401,o19x6090,o19x1813,o19x6096,o19x6104])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0294 : Tree := (.leaf [o19x6084, o19x6068, o19x6087,
    o19x1712, o19x2425, o19x2401, o19x2016, o19x6189,
   o19x6190, o19x6096])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0295 : Tree := (.split [o19x6053, o19x6099, o19x6058,
    o19x1824, o19x6199, o19x1790, o19x6105, o19x1747,
   o19x6023, o19x1668, o19x1796, o19x6143, o19x6035, o19x1835, o19x6093, o19x1814, o19x1815]
    q19x9f0_part_0291 q19x9f0_part_0292 q19x9f0_part_0293 q19x9f0_part_0294)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0296 : Tree := (.leaf [o19x1700, o19x6051, o19x1707,
    o19x6083, o19x1835, o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0297 : Tree := (.leaf [o19x1847,o19x6084,o19x1903,o19x2030])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0298 : Tree := (.leaf
    [o19x1847,o19x6084,o19x6053,o19x1657,o19x2016,o19x1835,o19x6110])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0299 : Tree := (.leaf
    [o19x1847,o19x6084,o19x1903,o19x2030,o19x2369])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0300 : Tree := (.split [o19x6045, o19x1706, o19x1883,
    o19x6068, o19x6087, o19x1712, o19x6131, o19x6070,
   o19x2425, o19x2019, o19x1796, o19x1925, o19x2015, o19x6184, o19x6120, o19x6190, o19x6202,
   o19x6043] q19x9f0_part_0296 q19x9f0_part_0297 q19x9f0_part_0298 q19x9f0_part_0299)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0301 : Tree := (.split [o19x1728, o19x6020, o19x6057,
    o19x6052, o19x1656, o19x6175, o19x1714, o19x6059,
   o19x1669, o19x6024, o19x6055, o19x1828, o19x6025, o19x6026, o19x1734, o19x6056, o19x1797,
   o19x6029, o19x1831, o19x1675, o19x2024, o19x2025, o19x1884, o19x1836, o19x6069, o19x1689,
   o19x6095, o19x2455] q19x9f0_part_0285 q19x9f0_part_0290 q19x9f0_part_0295 q19x9f0_part_0300)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0302 : Tree := (.leaf [o19x1656, o19x1734, o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0303 : Tree := (.leaf
    [o19x6084,o19x6087,o19x6200,o19x1734,o19x6204,o19x2520])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0304 : Tree := (.leaf [o19x1656,o19x1734,o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0305 : Tree := (.leaf [o19x6084,o19x1656,o19x6087,o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0306 : Tree := (.split [o19x1700, o19x1707, o19x6195,
    o19x6083, o19x6147, o19x6196, o19x6187, o19x6080] q19x9f0_part_0302 q19x9f0_part_0303
    q19x9f0_part_0304 q19x9f0_part_0305)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0307 : Tree := (.leaf [o19x1704, o19x6024, o19x6182,
    o19x1734, o19x6183, o19x6083, o19x6204,
   o19x6187])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0308 : Tree := (.leaf [o19x1734,o19x6183,o19x6136])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0309 : Tree := (.leaf [o19x1734,o19x6183,o19x6136,o19x6187])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0310 : Tree := (.leaf [o19x6024,o19x6182,o19x6136,o19x6204])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0311 : Tree := (.split [o19x6084, o19x1903, o19x6087,
    o19x6175, o19x6200, o19x1863, o19x1999, o19x6196,
   o19x1817] q19x9f0_part_0307 q19x9f0_part_0308 q19x9f0_part_0309 q19x9f0_part_0310)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0312 : Tree := (.leaf [o19x1700, o19x1656, o19x1707])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0313 : Tree := (.leaf [o19x1863])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0314 : Tree := (.leaf [o19x1656,o19x6024])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0315 : Tree := (.leaf [o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0316 : Tree := (.split [o19x6084, o19x1704, o19x6087,
    o19x6175, o19x6182, o19x1734, o19x1797, o19x6183,
   o19x6083, o19x6147, o19x1999, o19x6196, o19x6187] q19x9f0_part_0312 q19x9f0_part_0313
    q19x9f0_part_0314 q19x9f0_part_0315)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0317 : Tree := (.leaf [o19x1700, o19x1707, o19x2520])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0318 : Tree := (.leaf [o19x6175,o19x2207,o19x1863])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0319 : Tree := (.leaf [o19x1704,o19x6175,o19x1863,o19x6187])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0320 : Tree := (.leaf
    [o19x1704,o19x2207,o19x1863,o19x6205,o19x2520])
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0321 : Tree := (.split [o19x6084, o19x6087, o19x6200,
    o19x6024, o19x6182, o19x1797, o19x6083, o19x6204,
   o19x6196, o19x1817] q19x9f0_part_0317 q19x9f0_part_0318 q19x9f0_part_0319 q19x9f0_part_0320)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0322 : Tree := (.split [o19x2030, o19x2369, o19x6045,
    o19x6057, o19x1706, o19x2031, o19x1883, o19x6068,
   o19x6191, o19x6130, o19x6047, o19x6131, o19x6070, o19x1873, o19x2425, o19x1669, o19x6026,
   o19x6122, o19x2034, o19x2019, o19x2023, o19x1796, o19x1925, o19x1915, o19x1831, o19x2025,
   o19x2443, o19x2483, o19x2460, o19x1884, o19x6184, o19x6157, o19x1687, o19x1836, o19x6120,
   o19x6069, o19x6203, o19x1689, o19x1880, o19x2020, o19x6190, o19x6197, o19x6198] q19x9f0_part_0306
    q19x9f0_part_0311 q19x9f0_part_0316 q19x9f0_part_0321)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0323 : Tree := (.split [o19x6050, o19x6049, o19x6086,
    o19x1878, o19x1731, o19x1659, o19x6119, o19x6054,
   o19x1955, o19x1827, o19x6152, o19x1932, o19x1733, o19x6061, o19x1794, o19x1829, o19x2007,
   o19x1757, o19x1681, o19x2009, o19x6033, o19x6124, o19x6137, o19x1882, o19x6062, o19x6181,
   o19x1941, o19x2014, o19x6138, o19x1821, o19x6097, o19x1823] q19x9f0_part_0259 q19x9f0_part_0280
    q19x9f0_part_0301 q19x9f0_part_0322)
/-- Generated certificate helper. -/
noncomputable def q19x9f0_part_0324 : Tree := (.split [] q19x9f0_part_0068 q19x9f0_part_0153
    q19x9f0_part_0238 q19x9f0_part_0323)

/-- Generated certificate tree. -/
noncomputable def q19x9f0 : Tree := q19x9f0_part_0324
theorem okq19x9f0 : (covered 19 dirs19 (4, 1, 2) (1, 0, 0) (0, 1, 1) q19x9f0 |||
  (sunMask% [
      "80000008z86/1z102/c0881004z168/504z11/610001080400000001z110/1604z11/800004080",
      "4z156/15z11/1004z11/1z20/4z41/400104000000020000004z51/8z54/4z31/4000002z10/1z",
      "10/1z19/401400000az16/221z83/7000000002200c1c680202z23/410a14z42/28z12/2z10/10",
      "80402z12/18c291a070000000c8z81/10c0600000088z34/2z86/4001z142/4z28/2000d200e40",
      "080040008z38/4z88/502z11/40800004z12/460a0000000001670000800000009800242070000",
      "1z30/80500000az13/80000000013c043e2400000004013893024002z71/163az10/18e8004143",
      "a000004a9z34/8z40/1z88/4z106/fz11/3b4z153/41z22/28020000001z77/4z33/481z11/204",
      "0010201z102/2dz66/882800000010500000000140000008z170/40600003z10/1z67/888z17/4",
      "400001z58/45c105c1z11/7040018241z84/1z33/12z140/8z82/4z19/4z148/8z18/40402z22/",
      "1z150/1z12/4142000001184000000000c20000000001081540000204z27/8040010080001z19/",
      "38084z13/202c0900018z23/201z20/5z19/182z20/10e03z40/10000004000000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
