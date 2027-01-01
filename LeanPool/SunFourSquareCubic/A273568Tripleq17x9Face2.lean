/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x9f2` for the tripleq17x9face2 case. -/
noncomputable def q17x9f2_part_0000 : Tree := (.leaf [o17x1567, o17x1568, o17x1602,
    o17x5725, o17x1779, o17x1732, o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0001 : Tree := (.leaf [o17x1567, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0002 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0004 : Tree := (.leaf [o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0005 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0006 : Tree := (.split [o17x1567] q17x9f2_part_0002
    q17x9f2_part_0003 q17x9f2_part_0004 q17x9f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0007 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0008 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0009 : Tree := (.split [o17x1602, o17x5511, o17x5512,
    o17x1538, o17x5513, o17x5556, o17x5515, o17x2068,
   o17x1542, o17x2151, o17x5803, o17x1617, o17x5638, o17x5639, o17x1931, o17x5804] q17x9f2_part_0001
    q17x9f2_part_0006 q17x9f2_part_0007 q17x9f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0010 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0012 : Tree := (.leaf [o17x1934,o17x5511])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0013 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0014 : Tree := (.split [o17x1568, o17x1602, o17x5512,
    o17x1538, o17x5725, o17x5515] q17x9f2_part_0010 q17x9f2_part_0011 q17x9f2_part_0012
    q17x9f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0015 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0016 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0017 : Tree := (.leaf [o17x1934,o17x5810])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0018 : Tree := (.leaf [o17x1934,o17x5725,o17x5810,o17x5722])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0019 : Tree := (.split [o17x1602, o17x1538, o17x1539,
    o17x5682, o17x1841, o17x1591, o17x1803, o17x5638,
   o17x5809] q17x9f2_part_0015 q17x9f2_part_0016 q17x9f2_part_0017 q17x9f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0021 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0022 : Tree := (.leaf [o17x5729,o17x2187])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0023 : Tree := (.leaf [o17x2159,o17x5729])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0024 : Tree := (.split [o17x1934, o17x5724, o17x1937,
    o17x1591, o17x1575, o17x5735, o17x1803, o17x2163,
   o17x5810, o17x5733, o17x1974, o17x1730] q17x9f2_part_0020 q17x9f2_part_0021 q17x9f2_part_0022
    q17x9f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0025 : Tree := (.leaf [o17x1568, o17x1602, o17x2160])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0026 : Tree := (.leaf [o17x1602,o17x5810])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0027 : Tree := (.leaf [o17x1918,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0028 : Tree := (.leaf [o17x1918,o17x1602])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0029 : Tree := (.split [o17x1934, o17x5724, o17x5725,
    o17x5621, o17x1575, o17x2163, o17x2159, o17x5733,
   o17x5638, o17x5722] q17x9f2_part_0025 q17x9f2_part_0026 q17x9f2_part_0027 q17x9f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0030 : Tree := (.split [o17x5656, o17x2068, o17x1542,
    o17x5664, o17x5676, o17x1691, o17x5805, o17x2151,
   o17x2152, o17x5806, o17x5807, o17x1617, o17x5734, o17x5808, o17x2155, o17x1931, o17x2156,
   o17x5669] q17x9f2_part_0014 q17x9f2_part_0019 q17x9f2_part_0024 q17x9f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0031 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0032 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0033 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0034 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0036 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0037 : Tree := (.split [o17x1934,o17x1931] q17x9f2_part_0033
    q17x9f2_part_0034 q17x9f2_part_0035 q17x9f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0038 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0039 : Tree := (.split [o17x1602, o17x2160, o17x5656,
    o17x5534, o17x5811, o17x5725, o17x5515, o17x2163,
   o17x2151, o17x5734, o17x5733, o17x5638, o17x5812, o17x5813] q17x9f2_part_0031 q17x9f2_part_0032
    q17x9f2_part_0037 q17x9f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0040 : Tree := (.split [o17x5531, o17x1590, o17x5745,
    o17x5641, o17x5634, o17x5533, o17x5555,
    o17x5535, o17x5553, o17x5537, o17x5678, o17x1812, o17x5557, o17x5798, o17x1690, o17x5548,
    o17x1805, o17x5637, o17x1643, o17x1705, o17x1644, o17x2136, o17x5667, o17x5799, o17x2140,
    o17x1809, o17x5800, o17x2142, o17x5801, o17x2145, o17x1873, o17x2146, o17x2147, o17x5633,
    o17x5802] q17x9f2_part_0000 q17x9f2_part_0009 q17x9f2_part_0030 q17x9f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0041 : Tree := (.leaf [o17x5533, o17x5516])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0044 : Tree := (.leaf [o17x5533,o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0045 : Tree := (.split [o17x1590, o17x1602, o17x5511,
    o17x5512, o17x5517,
   o17x1701, o17x5518, o17x5638] q17x9f2_part_0041 q17x9f2_part_0042 q17x9f2_part_0043
    q17x9f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0046 : Tree := (.leaf [o17x5560])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0047 : Tree := (.leaf [o17x5587,o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0048 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0049 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0050 : Tree := (.split [o17x1602, o17x5599, o17x5818,
    o17x5682, o17x5517, o17x1701, o17x5638, o17x5666,
   o17x5650] q17x9f2_part_0046 q17x9f2_part_0047 q17x9f2_part_0048 q17x9f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0051 : Tree := (.leaf [o17x1602, o17x5517, o17x5638])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0052 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0053 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0054 : Tree := (.leaf [o17x1602,o17x1837,o17x5638])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0055 : Tree := (.split [o17x1590, o17x5599, o17x5818,
    o17x5682, o17x5668, o17x1778, o17x5648, o17x5666,
   o17x5669] q17x9f2_part_0051 q17x9f2_part_0052 q17x9f2_part_0053 q17x9f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0056 : Tree := (.leaf [o17x5533, o17x5517, o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0057 : Tree := (.leaf [o17x5533,o17x5517,o17x5666])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0058 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0059 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0060 : Tree := (.split [o17x1590, o17x1602, o17x5818,
    o17x5682, o17x1679, o17x5638, o17x2155, o17x5669] q17x9f2_part_0056 q17x9f2_part_0057
    q17x9f2_part_0058 q17x9f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0061 : Tree := (.split [o17x2327, o17x1570, o17x5641,
    o17x5634, o17x1539, o17x5535, o17x5553, o17x5537, o17x5515,
   o17x5538, o17x2171, o17x1812, o17x1591, o17x2151, o17x1643, o17x1644, o17x5816, o17x5817,
   o17x1617, o17x2138, o17x1734, o17x1619, o17x1560, o17x1931, o17x1706, o17x1850, o17x5583,
   o17x1683, o17x1873, o17x5633] q17x9f2_part_0045 q17x9f2_part_0050 q17x9f2_part_0055
    q17x9f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0066 : Tree := (.split [o17x5662, o17x5634,
   o17x5627] q17x9f2_part_0062 q17x9f2_part_0063 q17x9f2_part_0064 q17x9f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0068 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0069 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0070 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0071 : Tree := (.split [o17x5662,o17x5599,o17x5627]
    q17x9f2_part_0067 q17x9f2_part_0068 q17x9f2_part_0069 q17x9f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0072 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0073 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0074 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0076 : Tree := (.split [o17x5662,o17x5608,o17x5669]
    q17x9f2_part_0072 q17x9f2_part_0073 q17x9f2_part_0074 q17x9f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0077 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0078 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0081 : Tree := (.split [o17x5662,o17x5634,o17x5820,o17x5669]
    q17x9f2_part_0077 q17x9f2_part_0078 q17x9f2_part_0079 q17x9f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0082 : Tree := (.split [o17x1590, o17x1570, o17x5656,
    o17x5534, o17x1539, o17x5535, o17x5537, o17x1701,
   o17x1591, o17x5668, o17x5621, o17x1802, o17x1778, o17x5819, o17x1643, o17x1644, o17x1979,
   o17x5648, o17x5666, o17x1706, o17x5640, o17x2316, o17x1731] q17x9f2_part_0066 q17x9f2_part_0071
    q17x9f2_part_0076 q17x9f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0083 : Tree := (.leaf [o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0084 : Tree := (.leaf [o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0085 : Tree := (.leaf [o17x1701,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0086 : Tree := (.leaf [o17x5641,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0087 : Tree := (.split [o17x5537, o17x1931,
   o17x1706, o17x5820, o17x2316] q17x9f2_part_0083 q17x9f2_part_0084 q17x9f2_part_0085
    q17x9f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0088 : Tree := (.leaf [o17x5820])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0089 : Tree := (.leaf [o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0090 : Tree := (.leaf [o17x5784,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0091 : Tree := (.leaf [o17x5784,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0092 : Tree := (.split [o17x5645,o17x1701,o17x5660,o17x5608]
    q17x9f2_part_0088 q17x9f2_part_0089 q17x9f2_part_0090 q17x9f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0093 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0094 : Tree := (.leaf [o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0097 : Tree := (.split
    [o17x5784,o17x2244,o17x2179,o17x5660,o17x5608,o17x2089,o17x5821] q17x9f2_part_0093
    q17x9f2_part_0094 q17x9f2_part_0095 q17x9f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0098 : Tree := (.leaf [o17x5641,o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0099 : Tree := (.leaf [o17x5537,o17x2316])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0100 : Tree := (.leaf [o17x2089,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0101 : Tree := (.leaf [o17x5641,o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0102 : Tree := (.split
    [o17x5768,o17x2179,o17x5660,o17x5799,o17x1931] q17x9f2_part_0098 q17x9f2_part_0099
    q17x9f2_part_0100 q17x9f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0103 : Tree := (.split [o17x5662, o17x1590, o17x5745,
    o17x5656, o17x1539, o17x5553, o17x5668, o17x5621,
   o17x1778, o17x5762, o17x5669, o17x1683, o17x2183, o17x1731] q17x9f2_part_0087 q17x9f2_part_0092
    q17x9f2_part_0097 q17x9f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0104 : Tree := (.leaf [o17x1602, o17x2180, o17x5648,
   o17x1734])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0105 : Tree := (.leaf
    [o17x1837,o17x5648,o17x1734,o17x1706,o17x1850])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0106 : Tree := (.leaf [o17x5810,o17x2180,o17x5648])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0107 : Tree := (.leaf [o17x5810,o17x2180])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0108 : Tree := (.split [o17x5533, o17x5656, o17x1539,
   o17x5535, o17x1937, o17x5682, o17x5537, o17x1591, o17x5676, o17x5548, o17x2151, o17x1643,
   o17x5807, o17x5583, o17x1683, o17x1983, o17x5633] q17x9f2_part_0104 q17x9f2_part_0105
    q17x9f2_part_0106 q17x9f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0109 : Tree := (.leaf [o17x5682, o17x1734, o17x1706,
    o17x1850, o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0110 : Tree := (.leaf [o17x5662,o17x1706,o17x2316,o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0111 : Tree := (.leaf [o17x5662,o17x1706,o17x2316,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0112 : Tree := (.leaf [o17x5662,o17x5682,o17x2183,o17x5633])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0113 : Tree := (.split [o17x1539, o17x5535, o17x1937,
    o17x5537, o17x1837, o17x1591, o17x1778, o17x2151,
   o17x1643, o17x5816, o17x5817, o17x5648, o17x5666, o17x5650, o17x5583, o17x1683] q17x9f2_part_0109
    q17x9f2_part_0110 q17x9f2_part_0111 q17x9f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0114 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0115 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0117 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0118 : Tree := (.split [o17x5662, o17x5656, o17x1703,
    o17x2179, o17x1778, o17x1683, o17x2183, o17x1731] q17x9f2_part_0114 q17x9f2_part_0115
    q17x9f2_part_0116 q17x9f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0119 : Tree := (.leaf [o17x1934, o17x5535, o17x5583])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0120 : Tree := (.leaf [o17x5535,o17x5648,o17x5583,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0121 : Tree := (.leaf [o17x5662,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0122 : Tree := (.leaf
    [o17x1934,o17x5535,o17x5716,o17x5733,o17x5722])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0123 : Tree := (.split [o17x5533, o17x5656, o17x1937,
    o17x5537, o17x1837, o17x1591, o17x5735, o17x5805,
   o17x2151, o17x5810, o17x1643, o17x5807, o17x2180, o17x1683, o17x5730, o17x5823, o17x5633,
   o17x5824] q17x9f2_part_0119 q17x9f2_part_0120 q17x9f2_part_0121 q17x9f2_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0124 : Tree := (.split [o17x1590, o17x5745, o17x5641,
    o17x5634, o17x5818, o17x5553, o17x2171, o17x1812,
   o17x5668, o17x1690, o17x1691, o17x1644, o17x1979, o17x5630, o17x2083, o17x1617, o17x2138,
   o17x2155, o17x5527, o17x1931, o17x5822, o17x5669] q17x9f2_part_0108 q17x9f2_part_0113
    q17x9f2_part_0118 q17x9f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0125 : Tree := (.split [o17x1589, o17x1538, o17x5555,
    o17x1841, o17x2068, o17x1542, o17x5642, o17x5657,
   o17x1574, o17x5636, o17x1600, o17x5664, o17x1796, o17x1803, o17x1836, o17x5661, o17x1805,
   o17x5637, o17x5629, o17x2158, o17x1806, o17x5814, o17x5667, o17x1730, o17x2167, o17x5815,
   o17x1852, o17x2142, o17x1810, o17x2169, o17x1815, o17x5809, o17x5778, o17x2170] q17x9f2_part_0061
    q17x9f2_part_0082 q17x9f2_part_0103 q17x9f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0126 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0127 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0128 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0129 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0130 : Tree := (.split [o17x1934, o17x1574, o17x1691,
    o17x5733, o17x5730, o17x5823, o17x2187] q17x9f2_part_0126 q17x9f2_part_0127 q17x9f2_part_0128
    q17x9f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0131 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0132 : Tree := (.leaf [o17x1683,o17x5828])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0133 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0134 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0135 : Tree := (.split [o17x5662,o17x1691,o17x1805]
    q17x9f2_part_0131 q17x9f2_part_0132 q17x9f2_part_0133 q17x9f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0136 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0137 : Tree := (.leaf [o17x5784,o17x1703])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0138 : Tree := (.leaf [o17x2082,o17x5829])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0139 : Tree := (.leaf [o17x2082,o17x5829])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0140 : Tree := (.split [o17x1918,o17x5764,o17x5759,o17x1574]
    q17x9f2_part_0136 q17x9f2_part_0137 q17x9f2_part_0138 q17x9f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0141 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0142 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0143 : Tree := (.leaf [o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0144 : Tree := (.leaf [o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0145 : Tree := (.split
    [o17x1918,o17x5759,o17x5733,o17x5830,o17x5730] q17x9f2_part_0141 q17x9f2_part_0142
    q17x9f2_part_0143 q17x9f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0146 : Tree := (.split [o17x1590, o17x5641, o17x1542,
    o17x1842, o17x1812, o17x5735, o17x1796,
   o17x1803, o17x1836, o17x5709, o17x1979, o17x5807, o17x1617, o17x1635, o17x5667, o17x5827,
   o17x1585, o17x5632, o17x2185, o17x1931, o17x5822, o17x5669, o17x5809, o17x5778] q17x9f2_part_0130
    q17x9f2_part_0135 q17x9f2_part_0140 q17x9f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0147 : Tree := (.leaf [o17x5641, o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0148 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0150 : Tree := (.leaf [o17x5641,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0151 : Tree := (.split [o17x5784, o17x1703, o17x5632,
   o17x1683] q17x9f2_part_0147 q17x9f2_part_0148 q17x9f2_part_0149 q17x9f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0152 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0153 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0154 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0156 : Tree := (.split [o17x5784,o17x5832,o17x1683]
    q17x9f2_part_0152 q17x9f2_part_0153 q17x9f2_part_0154 q17x9f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0157 : Tree := (.leaf [o17x5632,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0158 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0159 : Tree := (.leaf [o17x1918,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0160 : Tree := (.leaf [o17x1918,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0161 : Tree := (.split [o17x5784,o17x5832,o17x5757]
    q17x9f2_part_0157 q17x9f2_part_0158 q17x9f2_part_0159 q17x9f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0162 : Tree := (.leaf [o17x5641,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0163 : Tree := (.leaf [o17x5832,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0164 : Tree := (.leaf [o17x5757])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0165 : Tree := (.leaf [o17x5757,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0166 : Tree := (.split [o17x1918,o17x5784,o17x5632,o17x5737]
    q17x9f2_part_0162 q17x9f2_part_0163 q17x9f2_part_0164 q17x9f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0167 : Tree := (.split [o17x5662, o17x1590, o17x1574,
    o17x5768, o17x1803, o17x5660, o17x5709, o17x1585,
   o17x5669, o17x5655, o17x5809, o17x5831, o17x5723] q17x9f2_part_0151 q17x9f2_part_0156
    q17x9f2_part_0161 q17x9f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0168 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0169 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0170 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0172 : Tree := (.split [o17x1590] q17x9f2_part_0168
    q17x9f2_part_0169 q17x9f2_part_0170 q17x9f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0173 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0174 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0175 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0177 : Tree := (.split [o17x1590,o17x1806] q17x9f2_part_0173
    q17x9f2_part_0174 q17x9f2_part_0175 q17x9f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0178 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0179 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0180 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0182 : Tree := (.split [o17x1590] q17x9f2_part_0178
    q17x9f2_part_0179 q17x9f2_part_0180 q17x9f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0183 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0184 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0185 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0187 : Tree := (.split [] q17x9f2_part_0183 q17x9f2_part_0184
    q17x9f2_part_0185 q17x9f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0188 : Tree := (.split [o17x1918, o17x5758, o17x5764,
    o17x5746, o17x5759, o17x5780, o17x1842, o17x1812,
   o17x5768, o17x5750, o17x1803, o17x2082, o17x5728, o17x1808, o17x5632, o17x5757, o17x1931,
   o17x5669, o17x5737, o17x5829] q17x9f2_part_0172 q17x9f2_part_0177 q17x9f2_part_0182
    q17x9f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0189 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0190 : Tree := (.leaf [o17x5730])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0191 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0192 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0193 : Tree := (.split [o17x1590, o17x5764, o17x1796]
    q17x9f2_part_0189 q17x9f2_part_0190 q17x9f2_part_0191 q17x9f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0198 : Tree := (.split [o17x5758,o17x5764,o17x5829]
    q17x9f2_part_0194 q17x9f2_part_0195 q17x9f2_part_0196 q17x9f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0203 : Tree := (.split [o17x5758,o17x5764,o17x5741]
    q17x9f2_part_0199 q17x9f2_part_0200 q17x9f2_part_0201 q17x9f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0208 : Tree := (.split [o17x5758,o17x5764,o17x5719]
    q17x9f2_part_0204 q17x9f2_part_0205 q17x9f2_part_0206 q17x9f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0209 : Tree := (.split [o17x1918, o17x5746, o17x5641,
    o17x5759, o17x5780, o17x1812, o17x2001, o17x5750,
   o17x5735, o17x1898, o17x2163, o17x2082, o17x5728, o17x1979, o17x5807, o17x5733, o17x5830,
   o17x5632, o17x2185, o17x1931, o17x5742, o17x5828] q17x9f2_part_0193 q17x9f2_part_0198
    q17x9f2_part_0203 q17x9f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0210 : Tree := (.split [o17x1589, o17x5745, o17x5634,
    o17x5656, o17x1922, o17x1937, o17x5825, o17x5553,
   o17x1841, o17x2068, o17x1966, o17x1837, o17x5545, o17x5538, o17x2171, o17x5668, o17x5621,
   o17x2179, o17x1778, o17x5810, o17x5716, o17x5630, o17x2180, o17x2138, o17x1730, o17x2331,
   o17x5783, o17x5639, o17x5763, o17x2087, o17x5826, o17x2265, o17x5729, o17x5721, o17x2183,
   o17x1731] q17x9f2_part_0146 q17x9f2_part_0167 q17x9f2_part_0188 q17x9f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0211 : Tree := (.leaf [o17x1920, o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0212 : Tree := (.leaf [o17x5531,o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0213 : Tree := (.leaf [o17x5531,o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0214 : Tree := (.leaf [o17x1589,o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0215 : Tree := (.leaf [o17x5531,o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0216 : Tree := (.split [o17x1575,o17x5638,o17x5839]
    q17x9f2_part_0212 q17x9f2_part_0213 q17x9f2_part_0214 q17x9f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0217 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0219 : Tree := (.leaf [o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0220 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0221 : Tree := (.split [o17x1984,o17x2082] q17x9f2_part_0217
    q17x9f2_part_0218 q17x9f2_part_0219 q17x9f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0222 : Tree := (.leaf [o17x1920,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0223 : Tree := (.split [o17x1590, o17x2098, o17x1919,
    o17x5745, o17x5535, o17x5515, o17x5835, o17x2171,
   o17x1895, o17x5798, o17x1600, o17x1896, o17x5548, o17x5836, o17x5837, o17x1830, o17x5699,
   o17x2153, o17x1644, o17x5815, o17x5812, o17x5838] q17x9f2_part_0211 q17x9f2_part_0216
    q17x9f2_part_0221 q17x9f2_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0224 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0225 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0226 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0227 : Tree := (.leaf [o17x1919,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0228 : Tree := (.split [o17x5535, o17x1574, o17x1691,
    o17x1643] q17x9f2_part_0224 q17x9f2_part_0225 q17x9f2_part_0226 q17x9f2_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0229 : Tree := (.leaf [o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0230 : Tree := (.leaf [o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0231 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0232 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0233 : Tree := (.split [o17x1937,o17x1574,o17x1691,o17x1805]
    q17x9f2_part_0229 q17x9f2_part_0230 q17x9f2_part_0231 q17x9f2_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0238 : Tree := (.split [o17x1919,o17x1937,o17x2082,o17x5830]
    q17x9f2_part_0234 q17x9f2_part_0235 q17x9f2_part_0236 q17x9f2_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0239 : Tree := (.leaf
    [o17x1919,o17x1937,o17x1895,o17x1984,o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0240 : Tree := (.split [o17x1589, o17x1590, o17x5745,
    o17x5634, o17x5553, o17x1841, o17x5515, o17x1542,
   o17x1812, o17x2135, o17x5768, o17x5621, o17x1600, o17x5548, o17x5810, o17x5632, o17x5822,
   o17x5669, o17x2147] q17x9f2_part_0228 q17x9f2_part_0233 q17x9f2_part_0238 q17x9f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0241 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0242 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0243 : Tree := (.leaf [o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0244 : Tree := (.leaf [o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0245 : Tree := (.split [o17x2327, o17x5745, o17x5515,
    o17x1984, o17x5839] q17x9f2_part_0241 q17x9f2_part_0242 q17x9f2_part_0243 q17x9f2_part_0244)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0246 : Tree := (.leaf [o17x5839])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0250 : Tree := (.split [o17x2327,o17x5745,o17x5746]
    q17x9f2_part_0246 q17x9f2_part_0247 q17x9f2_part_0248 q17x9f2_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0251 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0252 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0253 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0254 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0255 : Tree := (.split [o17x5745,o17x5746,o17x5545]
    q17x9f2_part_0251 q17x9f2_part_0252 q17x9f2_part_0253 q17x9f2_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0256 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0257 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0259 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0260 : Tree := (.split
    [o17x2327,o17x5704,o17x5515,o17x2281,o17x5744] q17x9f2_part_0256 q17x9f2_part_0257
    q17x9f2_part_0258 q17x9f2_part_0259)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0261 : Tree := (.split [o17x1589, o17x1919, o17x1922,
    o17x1937, o17x5553, o17x1841, o17x1889, o17x1837,
   o17x5642, o17x2171, o17x1895, o17x5768, o17x2071, o17x1896, o17x1898, o17x2104, o17x5837,
   o17x2082, o17x1905, o17x5728, o17x5629, o17x2153, o17x5817, o17x1980, o17x5761, o17x5632,
   o17x1949, o17x5719, o17x5838] q17x9f2_part_0245 q17x9f2_part_0250 q17x9f2_part_0255
    q17x9f2_part_0260)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0262 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0263 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0264 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0265 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0266 : Tree := (.split [o17x2327] q17x9f2_part_0262
    q17x9f2_part_0263 q17x9f2_part_0264 q17x9f2_part_0265)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0267 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0268 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0269 : Tree := (.leaf [o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0270 : Tree := (.leaf [o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0271 : Tree := (.split [o17x2327] q17x9f2_part_0267
    q17x9f2_part_0268 q17x9f2_part_0269 q17x9f2_part_0270)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0272 : Tree := (.leaf [o17x2327,o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0273 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0274 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1883, o17x1922, o17x5515, o17x1933, o17x1892,
   o17x5835, o17x2171, o17x1895, o17x5798, o17x1600, o17x2071, o17x1896, o17x1984, o17x2104,
   o17x5837, o17x5727, o17x2082, o17x1905, o17x1987, o17x5728, o17x1980, o17x5761, o17x2202,
   o17x2281, o17x5815, o17x1949, o17x5719, o17x5838, o17x5744] q17x9f2_part_0266 q17x9f2_part_0271
    q17x9f2_part_0272 q17x9f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0275 : Tree := (.split [o17x1918, o17x5833, o17x5641,
    o17x5724, o17x5656, o17x5725, o17x5657, o17x5664,
   o17x5735, o17x1796, o17x2179, o17x1900, o17x2163, o17x1578, o17x2284, o17x5788, o17x1851,
   o17x2095, o17x2152, o17x1979, o17x1617, o17x5734, o17x5733, o17x2200, o17x2185, o17x2087,
   o17x1931, o17x1961, o17x2093, o17x5742, o17x5729, o17x5730, o17x5823, o17x5834, o17x5813]
    q17x9f2_part_0223 q17x9f2_part_0240 q17x9f2_part_0261 q17x9f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x9f2_part_0276 : Tree := (.split [] q17x9f2_part_0040 q17x9f2_part_0125
    q17x9f2_part_0210 q17x9f2_part_0275)

/-- Generated certificate tree. -/
noncomputable def q17x9f2 : Tree := q17x9f2_part_0276
theorem okq17x9f2 : (covered 17 dirs17 (4, 1, 2) (0, 1, 0) (1, 0, 1) q17x9f2 |||
  (sunMask% [
      "2z340/2z86/2z52/1z235/41000000004z61/1z20/4z16/2z140/6z20/2z22/13z41/600000003",
      "008z111/2z164/8z84/8z55/4z18/3z18/2z15/44004400000000100000000880014002z44/3z2",
      "2/4z13/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
