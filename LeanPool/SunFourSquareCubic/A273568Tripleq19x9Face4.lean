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


/-- Subdivision tree `q19x9f4` for the tripleq19x9face4 case. -/
noncomputable def q19x9f4_part_0000 : Tree := (.leaf [o19x1700, o19x1728, o19x1703,
    o19x6063, o19x6086, o19x6047, o19x1713, o19x2162, o19x1667, o19x1668, o19x6037, o19x1835,
    o19x6048, o19x1783, o19x6309])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0002 : Tree := (.leaf [o19x6082])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0003 : Tree := (.leaf [o19x6082])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0004 : Tree := (.leaf [o19x6082])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0005 : Tree := (.split [o19x2340,
   o19x1686, o19x1835] q19x9f4_part_0001 q19x9f4_part_0002 q19x9f4_part_0003 q19x9f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0006 : Tree := (.leaf [o19x6049,o19x6191,o19x1686,o19x6082])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0007 : Tree := (.leaf [o19x2340,o19x2088])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0008 : Tree := (.leaf [o19x2340,o19x2088])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0009 : Tree := (.split [o19x1700, o19x1728, o19x6086,
    o19x1659, o19x6068, o19x6047, o19x1667, o19x1873,
   o19x2425, o19x2375, o19x6024, o19x1925, o19x6149, o19x6123, o19x6037] q19x9f4_part_0005
    q19x9f4_part_0006 q19x9f4_part_0007 q19x9f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0010 : Tree := (.leaf [o19x1700, o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0011 : Tree := (.leaf [o19x1700,o19x2375,o19x6024,o19x6038])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0012 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0013 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0015 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0016 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0017 : Tree := (.split [o19x2085,o19x6191,o19x2375]
    q19x9f4_part_0013 q19x9f4_part_0014 q19x9f4_part_0015 q19x9f4_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0018 : Tree := (.split [o19x2344, o19x1728, o19x2030,
    o19x6063, o19x2087, o19x1705, o19x2088, o19x6228,
   o19x6047, o19x1713, o19x2091, o19x2156, o19x1667, o19x2023, o19x6316, o19x6412, o19x6169]
    q19x9f4_part_0010 q19x9f4_part_0011 q19x9f4_part_0012 q19x9f4_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0019 : Tree := (.leaf [o19x6037])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0020 : Tree := (.leaf [o19x6037])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0021 : Tree := (.leaf [o19x6037])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0023 : Tree := (.split [o19x1728, o19x6086] q19x9f4_part_0019
    q19x9f4_part_0020 q19x9f4_part_0021 q19x9f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0024 : Tree := (.leaf [o19x6037])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0025 : Tree := (.leaf [o19x6037])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0028 : Tree := (.split [o19x1728,o19x6086] q19x9f4_part_0024
    q19x9f4_part_0025 q19x9f4_part_0026 q19x9f4_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0033 : Tree := (.split [o19x2085,o19x1705] q19x9f4_part_0029
    q19x9f4_part_0030 q19x9f4_part_0031 q19x9f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0034 : Tree := (.leaf [o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0035 : Tree := (.leaf [o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0036 : Tree := (.leaf [o19x1705])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0037 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0038 : Tree := (.split [o19x2085,o19x6131] q19x9f4_part_0034
    q19x9f4_part_0035 q19x9f4_part_0036 q19x9f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0039 : Tree := (.split [o19x1700, o19x2344, o19x2087,
    o19x2088, o19x6299, o19x1660, o19x6191, o19x6047,
   o19x1873, o19x2375, o19x1925, o19x6413, o19x6414, o19x6193, o19x6415, o19x6082] q19x9f4_part_0023
    q19x9f4_part_0028 q19x9f4_part_0033 q19x9f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0040 : Tree := (.split [o19x6044, o19x1701, o19x2369,
    o19x6045, o19x1704, o19x6046, o19x1710,
    o19x2090, o19x2093, o19x2355, o19x2487, o19x6182, o19x6359, o19x2019, o19x1719, o19x2331,
    o19x6358, o19x2357, o19x6030, o19x1683, o19x1749, o19x2398, o19x6033, o19x6081, o19x6339,
    o19x2360, o19x6411, o19x6202, o19x6324, o19x6315] q19x9f4_part_0000 q19x9f4_part_0009
    q19x9f4_part_0018 q19x9f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0041 : Tree := (.leaf [o19x6049, o19x1728, o19x1657,
    o19x6079, o19x1734,
   o19x2331])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0042 : Tree := (.leaf
    [o19x6049,o19x1883,o19x6195,o19x1734,o19x6192,o19x6183])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0043 : Tree := (.leaf [o19x6044,o19x6049,o19x1728])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0044 : Tree := (.leaf [o19x1883,o19x6195])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0045 : Tree := (.split [o19x1659, o19x6054, o19x1868,
    o19x1733, o19x6025,
   o19x1719, o19x2009, o19x1783] q19x9f4_part_0041 q19x9f4_part_0042 q19x9f4_part_0043
    q19x9f4_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0046 : Tree := (.leaf [o19x6049,
   o19x2034, o19x1734, o19x2009, o19x6069, o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0047 : Tree := (.leaf
    [o19x2034,o19x2009,o19x6120,o19x6069,o19x1783])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0048 : Tree := (.leaf [o19x2344,o19x2034,o19x2009])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0049 : Tree := (.leaf
    [o19x2344,o19x2034,o19x6204,o19x6120,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0050 : Tree := (.split [o19x1883, o19x6195, o19x1659,
    o19x6054, o19x6122, o19x6196, o19x1687] q19x9f4_part_0046 q19x9f4_part_0047 q19x9f4_part_0048
    q19x9f4_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0051 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0052 : Tree := (.leaf [o19x1868,o19x1733,o19x2515])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0053 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0054 : Tree := (.leaf [o19x1868,o19x2515,o19x6204])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0055 : Tree := (.split
    [o19x2344,o19x2088,o19x1719,o19x2357,o19x6037] q19x9f4_part_0051 q19x9f4_part_0052
    q19x9f4_part_0053 q19x9f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0056 : Tree := (.leaf [o19x6054,
   o19x1733])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0057 : Tree := (.leaf [o19x1731,o19x6054,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0058 : Tree := (.leaf [o19x6054,o19x2441])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0059 : Tree := (.leaf [o19x1731,o19x6179,o19x2441])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0060 : Tree := (.split [o19x2344, o19x2088, o19x1868,
    o19x2034, o19x6194, o19x2515, o19x6204] q19x9f4_part_0056 q19x9f4_part_0057 q19x9f4_part_0058
    q19x9f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0061 : Tree := (.split [o19x6050, o19x6051,
   o19x6057, o19x1704, o19x6086, o19x1656, o19x1827, o19x6152, o19x2425, o19x2355, o19x2487,
   o19x2023, o19x2500, o19x6422, o19x1681, o19x1963, o19x1751, o19x1749, o19x6347, o19x6080,
   o19x6423, o19x1882, o19x2020] q19x9f4_part_0045 q19x9f4_part_0050 q19x9f4_part_0055
    q19x9f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0062 : Tree := (.leaf [o19x1656, o19x2487,
   o19x2009, o19x1687])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0063 : Tree := (.leaf
    [o19x2344,o19x6084,o19x6087,o19x1687,o19x1836])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0064 : Tree := (.leaf [o19x2344,o19x1656,o19x2487])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0065 : Tree := (.leaf [o19x2344,o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0066 : Tree := (.split [o19x6051, o19x1704, o19x6086,
    o19x6054, o19x1932,
   o19x1733, o19x6026, o19x6080, o19x6423, o19x6120, o19x6069] q19x9f4_part_0062 q19x9f4_part_0063
    q19x9f4_part_0064 q19x9f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0067 : Tree := (.leaf [o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0068 : Tree := (.leaf [o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0069 : Tree := (.leaf [o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0070 : Tree := (.leaf [o19x6348,o19x1812])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0071 : Tree := (.split [o19x2344, o19x6084, o19x6087,
    o19x6054, o19x1733, o19x6147, o19x1757, o19x6080,
   o19x1836, o19x6120, o19x6069] q19x9f4_part_0067 q19x9f4_part_0068 q19x9f4_part_0069
    q19x9f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0072 : Tree := (.leaf [o19x6086,
   o19x6054, o19x1932, o19x6423, o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0073 : Tree := (.leaf [o19x6084,o19x6423,o19x2441,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0074 : Tree := (.leaf [o19x6086,o19x6423,o19x2441,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0075 : Tree := (.leaf [o19x6084,o19x2441])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0076 : Tree := (.split [o19x2344, o19x6051, o19x2088,
    o19x2487, o19x6422, o19x6080, o19x6120] q19x9f4_part_0072 q19x9f4_part_0073 q19x9f4_part_0074
    q19x9f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0077 : Tree := (.leaf [o19x2088, o19x6422, o19x6080,
   o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0078 : Tree := (.leaf
    [o19x1757,o19x6422,o19x6348,o19x1812,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0079 : Tree := (.leaf [o19x2088,o19x6422])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0080 : Tree := (.leaf [o19x2088,o19x6091,o19x1812,o19x2485])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0081 : Tree := (.split [o19x2344, o19x6084, o19x6087,
    o19x2432, o19x6120] q19x9f4_part_0077 q19x9f4_part_0078 q19x9f4_part_0079 q19x9f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0082 : Tree := (.split [o19x6050, o19x6057, o19x1878,
    o19x1731, o19x1883, o19x6195, o19x1827, o19x6152,
   o19x2425, o19x6153, o19x6122, o19x2034, o19x2023, o19x6194, o19x1925, o19x2443, o19x2460,
   o19x6409, o19x1681, o19x1963, o19x6347, o19x6204, o19x6196, o19x6424, o19x6351, o19x6425,
   o19x1882, o19x6181, o19x2020] q19x9f4_part_0066 q19x9f4_part_0071 q19x9f4_part_0076
    q19x9f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0083 : Tree := (.leaf [o19x6037, o19x6427])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0084 : Tree := (.leaf [o19x1827,o19x6427])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0085 : Tree := (.leaf [o19x6414])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0086 : Tree := (.leaf [o19x1827,o19x6427])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0087 : Tree := (.split [o19x6044,
   o19x1701, o19x1704, o19x6046] q19x9f4_part_0083 q19x9f4_part_0084 q19x9f4_part_0085
    q19x9f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0088 : Tree := (.leaf [o19x6051, o19x6086, o19x1656,
    o19x2093])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0089 : Tree := (.leaf [o19x6051,o19x1731,o19x1681,o19x6423])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0090 : Tree := (.leaf [o19x6046])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0091 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0092 : Tree := (.split [o19x1701, o19x2252, o19x1704,
    o19x1827, o19x1868, o19x2425, o19x2034, o19x6194,
   o19x2058, o19x2500, o19x6427] q19x9f4_part_0088 q19x9f4_part_0089 q19x9f4_part_0090
    q19x9f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0093 : Tree := (.leaf [o19x2085,o19x6414])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0094 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0095 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0096 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0097 : Tree := (.split [o19x6044,o19x1729,o19x6046]
    q19x9f4_part_0093 q19x9f4_part_0094 q19x9f4_part_0095 q19x9f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0098 : Tree := (.leaf [o19x1701,
   o19x1868, o19x6428])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0099 : Tree := (.leaf [o19x1701,o19x1868,o19x6381])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0100 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0101 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0102 : Tree := (.split [o19x6242, o19x6299, o19x2425,
    o19x2183, o19x6409, o19x1742, o19x1782] q19x9f4_part_0098 q19x9f4_part_0099 q19x9f4_part_0100
    q19x9f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0103 : Tree := (.split [o19x2344, o19x6057, o19x2088,
    o19x1710, o19x2487, o19x2023, o19x1925, o19x2515,
   o19x6390, o19x6426, o19x6204, o19x6196, o19x6370, o19x6222, o19x6179, o19x6424, o19x6351,
   o19x6425, o19x2441, o19x6193, o19x2020, o19x2502, o19x2324, o19x2360] q19x9f4_part_0087
    q19x9f4_part_0092 q19x9f4_part_0097 q19x9f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0104 : Tree := (.leaf [o19x6051, o19x1681, o19x6080])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0105 : Tree := (.leaf [o19x1681,o19x6120])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0106 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0107 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0108 : Tree := (.split [o19x1701, o19x1878, o19x6228,
    o19x2487, o19x1925, o19x6381, o19x6179, o19x6351, o19x6427,
   o19x2020] q19x9f4_part_0104 q19x9f4_part_0105 q19x9f4_part_0106 q19x9f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0109 : Tree := (.leaf [o19x6242, o19x1701, o19x6351])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0110 : Tree := (.leaf [o19x1701,o19x1812])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0111 : Tree := (.leaf [o19x6242,o19x6374])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0112 : Tree := (.leaf [o19x6242,o19x6374,o19x1812])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0113 : Tree := (.split [o19x6084, o19x6207, o19x1878,
    o19x6087, o19x1935, o19x1925, o19x6342, o19x6120,
   o19x2485, o19x2020] q19x9f4_part_0109 q19x9f4_part_0110 q19x9f4_part_0111 q19x9f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0114 : Tree := (.leaf [o19x6374,o19x6351])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0115 : Tree := (.leaf [o19x1878,o19x6374])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0116 : Tree := (.leaf [o19x2163,o19x6428,o19x6374,o19x2307])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0117 : Tree := (.leaf
    [o19x6235,o19x2163,o19x6088,o19x6374,o19x1782])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0118 : Tree := (.split [o19x6242,o19x2183,o19x1925,o19x6381]
    q19x9f4_part_0114 q19x9f4_part_0115 q19x9f4_part_0116 q19x9f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0120 : Tree := (.leaf [o19x1812])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0121 : Tree := (.leaf [o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0122 : Tree := (.leaf [o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0123 : Tree := (.split
    [o19x6242,o19x6235,o19x2183,o19x1925,o19x6088,o19x6342,o19x6374] q19x9f4_part_0119
    q19x9f4_part_0120 q19x9f4_part_0121 q19x9f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0124 : Tree := (.split [o19x2344, o19x6057, o19x2088,
    o19x1731, o19x1710, o19x6130, o19x6200, o19x1868,
   o19x2425, o19x2034, o19x2023, o19x6194, o19x2443, o19x2460, o19x2058, o19x2515, o19x6390,
   o19x6409, o19x2150, o19x6204, o19x6196, o19x6370, o19x1742, o19x6424, o19x2441] q19x9f4_part_0108
    q19x9f4_part_0113 q19x9f4_part_0118 q19x9f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0125 : Tree := (.split [o19x1700, o19x6045, o19x1706,
    o19x2031, o19x1707, o19x1658, o19x6119, o19x1929,
   o19x6191, o19x1887, o19x6047, o19x6131, o19x6070, o19x1873, o19x1669, o19x2375, o19x6182,
   o19x6205, o19x2033, o19x1829, o19x6372, o19x6030, o19x6416, o19x6417, o19x6083, o19x6418,
   o19x2497, o19x6032, o19x6419, o19x6186, o19x6178, o19x2517, o19x6188, o19x6420, o19x1689,
   o19x1880, o19x6415, o19x6421, o19x6190, o19x6082, o19x2520] q19x9f4_part_0061 q19x9f4_part_0082
    q19x9f4_part_0103 q19x9f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0126 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0127 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0128 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0129 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0130 : Tree := (.split [o19x2083, o19x6063, o19x6311]
    q19x9f4_part_0126 q19x9f4_part_0127 q19x9f4_part_0128 q19x9f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0131 : Tree := (.leaf [o19x1700,o19x1729])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0132 : Tree := (.leaf [o19x6063,o19x6057,o19x2403])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0133 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0134 : Tree := (.split [o19x2084, o19x2030, o19x2369,
    o19x6045, o19x6265,
   o19x2039, o19x1660, o19x6227, o19x1966, o19x1713, o19x2091, o19x6022, o19x1949, o19x6278,
   o19x1672, o19x2509, o19x6413, o19x6263, o19x6319] q19x9f4_part_0130 q19x9f4_part_0131
    q19x9f4_part_0132 q19x9f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0135 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0136 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0137 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0138 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0139 : Tree := (.split [o19x1966, o19x1949, o19x2129]
    q19x9f4_part_0135 q19x9f4_part_0136 q19x9f4_part_0137 q19x9f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0140 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0141 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0142 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0143 : Tree := (.split [o19x1700, o19x6045, o19x6057,
    o19x2088, o19x6227, o19x6432, o19x2307, o19x6412,
   o19x6424, o19x2441, o19x2502] q19x9f4_part_0139 q19x9f4_part_0140 q19x9f4_part_0141
    q19x9f4_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0144 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0145 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0146 : Tree := (.split [o19x6044, o19x2344, o19x2085,
    o19x2087, o19x6248, o19x6299, o19x6046, o19x6191,
   o19x1710, o19x6228, o19x2090, o19x1712, o19x2093, o19x6429, o19x2148, o19x2331, o19x2095,
   o19x2357, o19x6316, o19x6428, o19x2098, o19x1782, o19x6081, o19x2157, o19x6066, o19x6430,
   o19x6202, o19x6431, o19x6312] q19x9f4_part_0134 q19x9f4_part_0143 q19x9f4_part_0144
    q19x9f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0147 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x9f4_part_0148 : Tree := (.split [] q19x9f4_part_0040 q19x9f4_part_0125
    q19x9f4_part_0146 q19x9f4_part_0147)

/-- Generated certificate tree. -/
noncomputable def q19x9f4 : Tree := q19x9f4_part_0148
theorem okq19x9f4 : (covered 19 dirs19 (4, 1, 2) (0, 0, 1) (1, 1, 0) q19x9f4 |||
  (sunMask% [
      "9z19/8z76/8z16/2850801z184/a00008z62/az31/8z186/480002z41/1002z44/4z23/1084z10",
      "/21z15/1002z43/44z15/1z181/88000000104z11/1z110/41z1001/20021z10/6000000000cz1",
      "2/8001z68/4z21/1z57/2004z21/8z27/8z77/1008z55/2z24/80000002z1719/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
