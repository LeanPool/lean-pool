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
noncomputable def q17x9f2Part0000 : Tree := (.leaf [o17x1567, o17x1568, o17x1602,
    o17x5725, o17x1779, o17x1732, o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0001 : Tree := (.leaf [o17x1567, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0002 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0004 : Tree := (.leaf [o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0005 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0006 : Tree := (.split [o17x1567] q17x9f2Part0002
    q17x9f2Part0003 q17x9f2Part0004 q17x9f2Part0005)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0007 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0008 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0009 : Tree := (.split [o17x1602, o17x5511, o17x5512,
    o17x1538, o17x5513, o17x5556, o17x5515, o17x2068,
   o17x1542, o17x2151, o17x5803, o17x1617, o17x5638, o17x5639, o17x1931, o17x5804] q17x9f2Part0001
    q17x9f2Part0006 q17x9f2Part0007 q17x9f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0010 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0012 : Tree := (.leaf [o17x1934,o17x5511])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0013 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0014 : Tree := (.split [o17x1568, o17x1602, o17x5512,
    o17x1538, o17x5725, o17x5515] q17x9f2Part0010 q17x9f2Part0011 q17x9f2Part0012
    q17x9f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0015 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0016 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0017 : Tree := (.leaf [o17x1934,o17x5810])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0018 : Tree := (.leaf [o17x1934,o17x5725,o17x5810,o17x5722])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0019 : Tree := (.split [o17x1602, o17x1538, o17x1539,
    o17x5682, o17x1841, o17x1591, o17x1803, o17x5638,
   o17x5809] q17x9f2Part0015 q17x9f2Part0016 q17x9f2Part0017 q17x9f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0021 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0022 : Tree := (.leaf [o17x5729,o17x2187])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0023 : Tree := (.leaf [o17x2159,o17x5729])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0024 : Tree := (.split [o17x1934, o17x5724, o17x1937,
    o17x1591, o17x1575, o17x5735, o17x1803, o17x2163,
   o17x5810, o17x5733, o17x1974, o17x1730] q17x9f2Part0020 q17x9f2Part0021 q17x9f2Part0022
    q17x9f2Part0023)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0025 : Tree := (.leaf [o17x1568, o17x1602, o17x2160])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0026 : Tree := (.leaf [o17x1602,o17x5810])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0027 : Tree := (.leaf [o17x1918,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0028 : Tree := (.leaf [o17x1918,o17x1602])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0029 : Tree := (.split [o17x1934, o17x5724, o17x5725,
    o17x5621, o17x1575, o17x2163, o17x2159, o17x5733,
   o17x5638, o17x5722] q17x9f2Part0025 q17x9f2Part0026 q17x9f2Part0027 q17x9f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0030 : Tree := (.split [o17x5656, o17x2068, o17x1542,
    o17x5664, o17x5676, o17x1691, o17x5805, o17x2151,
   o17x2152, o17x5806, o17x5807, o17x1617, o17x5734, o17x5808, o17x2155, o17x1931, o17x2156,
   o17x5669] q17x9f2Part0014 q17x9f2Part0019 q17x9f2Part0024 q17x9f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0031 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0032 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0033 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0034 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0036 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0037 : Tree := (.split [o17x1934,o17x1931] q17x9f2Part0033
    q17x9f2Part0034 q17x9f2Part0035 q17x9f2Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0038 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0039 : Tree := (.split [o17x1602, o17x2160, o17x5656,
    o17x5534, o17x5811, o17x5725, o17x5515, o17x2163,
   o17x2151, o17x5734, o17x5733, o17x5638, o17x5812, o17x5813] q17x9f2Part0031 q17x9f2Part0032
    q17x9f2Part0037 q17x9f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0040 : Tree := (.split [o17x5531, o17x1590, o17x5745,
    o17x5641, o17x5634, o17x5533, o17x5555,
    o17x5535, o17x5553, o17x5537, o17x5678, o17x1812, o17x5557, o17x5798, o17x1690, o17x5548,
    o17x1805, o17x5637, o17x1643, o17x1705, o17x1644, o17x2136, o17x5667, o17x5799, o17x2140,
    o17x1809, o17x5800, o17x2142, o17x5801, o17x2145, o17x1873, o17x2146, o17x2147, o17x5633,
    o17x5802] q17x9f2Part0000 q17x9f2Part0009 q17x9f2Part0030 q17x9f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0041 : Tree := (.leaf [o17x5533, o17x5516])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0044 : Tree := (.leaf [o17x5533,o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0045 : Tree := (.split [o17x1590, o17x1602, o17x5511,
    o17x5512, o17x5517,
   o17x1701, o17x5518, o17x5638] q17x9f2Part0041 q17x9f2Part0042 q17x9f2Part0043
    q17x9f2Part0044)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0046 : Tree := (.leaf [o17x5560])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0047 : Tree := (.leaf [o17x5587,o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0048 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0049 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0050 : Tree := (.split [o17x1602, o17x5599, o17x5818,
    o17x5682, o17x5517, o17x1701, o17x5638, o17x5666,
   o17x5650] q17x9f2Part0046 q17x9f2Part0047 q17x9f2Part0048 q17x9f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0051 : Tree := (.leaf [o17x1602, o17x5517, o17x5638])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0052 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0053 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0054 : Tree := (.leaf [o17x1602,o17x1837,o17x5638])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0055 : Tree := (.split [o17x1590, o17x5599, o17x5818,
    o17x5682, o17x5668, o17x1778, o17x5648, o17x5666,
   o17x5669] q17x9f2Part0051 q17x9f2Part0052 q17x9f2Part0053 q17x9f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0056 : Tree := (.leaf [o17x5533, o17x5517, o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0057 : Tree := (.leaf [o17x5533,o17x5517,o17x5666])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0058 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0059 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0060 : Tree := (.split [o17x1590, o17x1602, o17x5818,
    o17x5682, o17x1679, o17x5638, o17x2155, o17x5669] q17x9f2Part0056 q17x9f2Part0057
    q17x9f2Part0058 q17x9f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0061 : Tree := (.split [o17x2327, o17x1570, o17x5641,
    o17x5634, o17x1539, o17x5535, o17x5553, o17x5537, o17x5515,
   o17x5538, o17x2171, o17x1812, o17x1591, o17x2151, o17x1643, o17x1644, o17x5816, o17x5817,
   o17x1617, o17x2138, o17x1734, o17x1619, o17x1560, o17x1931, o17x1706, o17x1850, o17x5583,
   o17x1683, o17x1873, o17x5633] q17x9f2Part0045 q17x9f2Part0050 q17x9f2Part0055
    q17x9f2Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0066 : Tree := (.split [o17x5662, o17x5634,
   o17x5627] q17x9f2Part0062 q17x9f2Part0063 q17x9f2Part0064 q17x9f2Part0065)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0068 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0069 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0070 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0071 : Tree := (.split [o17x5662,o17x5599,o17x5627]
    q17x9f2Part0067 q17x9f2Part0068 q17x9f2Part0069 q17x9f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0072 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0073 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0074 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0076 : Tree := (.split [o17x5662,o17x5608,o17x5669]
    q17x9f2Part0072 q17x9f2Part0073 q17x9f2Part0074 q17x9f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0077 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0078 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0081 : Tree := (.split [o17x5662,o17x5634,o17x5820,o17x5669]
    q17x9f2Part0077 q17x9f2Part0078 q17x9f2Part0079 q17x9f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0082 : Tree := (.split [o17x1590, o17x1570, o17x5656,
    o17x5534, o17x1539, o17x5535, o17x5537, o17x1701,
   o17x1591, o17x5668, o17x5621, o17x1802, o17x1778, o17x5819, o17x1643, o17x1644, o17x1979,
   o17x5648, o17x5666, o17x1706, o17x5640, o17x2316, o17x1731] q17x9f2Part0066 q17x9f2Part0071
    q17x9f2Part0076 q17x9f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0083 : Tree := (.leaf [o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0084 : Tree := (.leaf [o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0085 : Tree := (.leaf [o17x1701,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0086 : Tree := (.leaf [o17x5641,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0087 : Tree := (.split [o17x5537, o17x1931,
   o17x1706, o17x5820, o17x2316] q17x9f2Part0083 q17x9f2Part0084 q17x9f2Part0085
    q17x9f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0088 : Tree := (.leaf [o17x5820])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0089 : Tree := (.leaf [o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0090 : Tree := (.leaf [o17x5784,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0091 : Tree := (.leaf [o17x5784,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0092 : Tree := (.split [o17x5645,o17x1701,o17x5660,o17x5608]
    q17x9f2Part0088 q17x9f2Part0089 q17x9f2Part0090 q17x9f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0093 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0094 : Tree := (.leaf [o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0097 : Tree := (.split
    [o17x5784,o17x2244,o17x2179,o17x5660,o17x5608,o17x2089,o17x5821] q17x9f2Part0093
    q17x9f2Part0094 q17x9f2Part0095 q17x9f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0098 : Tree := (.leaf [o17x5641,o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0099 : Tree := (.leaf [o17x5537,o17x2316])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0100 : Tree := (.leaf [o17x2089,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0101 : Tree := (.leaf [o17x5641,o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0102 : Tree := (.split
    [o17x5768,o17x2179,o17x5660,o17x5799,o17x1931] q17x9f2Part0098 q17x9f2Part0099
    q17x9f2Part0100 q17x9f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0103 : Tree := (.split [o17x5662, o17x1590, o17x5745,
    o17x5656, o17x1539, o17x5553, o17x5668, o17x5621,
   o17x1778, o17x5762, o17x5669, o17x1683, o17x2183, o17x1731] q17x9f2Part0087 q17x9f2Part0092
    q17x9f2Part0097 q17x9f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0104 : Tree := (.leaf [o17x1602, o17x2180, o17x5648,
   o17x1734])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0105 : Tree := (.leaf
    [o17x1837,o17x5648,o17x1734,o17x1706,o17x1850])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0106 : Tree := (.leaf [o17x5810,o17x2180,o17x5648])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0107 : Tree := (.leaf [o17x5810,o17x2180])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0108 : Tree := (.split [o17x5533, o17x5656, o17x1539,
   o17x5535, o17x1937, o17x5682, o17x5537, o17x1591, o17x5676, o17x5548, o17x2151, o17x1643,
   o17x5807, o17x5583, o17x1683, o17x1983, o17x5633] q17x9f2Part0104 q17x9f2Part0105
    q17x9f2Part0106 q17x9f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0109 : Tree := (.leaf [o17x5682, o17x1734, o17x1706,
    o17x1850, o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0110 : Tree := (.leaf [o17x5662,o17x1706,o17x2316,o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0111 : Tree := (.leaf [o17x5662,o17x1706,o17x2316,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0112 : Tree := (.leaf [o17x5662,o17x5682,o17x2183,o17x5633])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0113 : Tree := (.split [o17x1539, o17x5535, o17x1937,
    o17x5537, o17x1837, o17x1591, o17x1778, o17x2151,
   o17x1643, o17x5816, o17x5817, o17x5648, o17x5666, o17x5650, o17x5583, o17x1683] q17x9f2Part0109
    q17x9f2Part0110 q17x9f2Part0111 q17x9f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0114 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0115 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0117 : Tree := (.leaf [o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0118 : Tree := (.split [o17x5662, o17x5656, o17x1703,
    o17x2179, o17x1778, o17x1683, o17x2183, o17x1731] q17x9f2Part0114 q17x9f2Part0115
    q17x9f2Part0116 q17x9f2Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0119 : Tree := (.leaf [o17x1934, o17x5535, o17x5583])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0120 : Tree := (.leaf [o17x5535,o17x5648,o17x5583,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0121 : Tree := (.leaf [o17x5662,o17x2183])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0122 : Tree := (.leaf
    [o17x1934,o17x5535,o17x5716,o17x5733,o17x5722])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0123 : Tree := (.split [o17x5533, o17x5656, o17x1937,
    o17x5537, o17x1837, o17x1591, o17x5735, o17x5805,
   o17x2151, o17x5810, o17x1643, o17x5807, o17x2180, o17x1683, o17x5730, o17x5823, o17x5633,
   o17x5824] q17x9f2Part0119 q17x9f2Part0120 q17x9f2Part0121 q17x9f2Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0124 : Tree := (.split [o17x1590, o17x5745, o17x5641,
    o17x5634, o17x5818, o17x5553, o17x2171, o17x1812,
   o17x5668, o17x1690, o17x1691, o17x1644, o17x1979, o17x5630, o17x2083, o17x1617, o17x2138,
   o17x2155, o17x5527, o17x1931, o17x5822, o17x5669] q17x9f2Part0108 q17x9f2Part0113
    q17x9f2Part0118 q17x9f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0125 : Tree := (.split [o17x1589, o17x1538, o17x5555,
    o17x1841, o17x2068, o17x1542, o17x5642, o17x5657,
   o17x1574, o17x5636, o17x1600, o17x5664, o17x1796, o17x1803, o17x1836, o17x5661, o17x1805,
   o17x5637, o17x5629, o17x2158, o17x1806, o17x5814, o17x5667, o17x1730, o17x2167, o17x5815,
   o17x1852, o17x2142, o17x1810, o17x2169, o17x1815, o17x5809, o17x5778, o17x2170] q17x9f2Part0061
    q17x9f2Part0082 q17x9f2Part0103 q17x9f2Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0126 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0127 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0128 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0129 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0130 : Tree := (.split [o17x1934, o17x1574, o17x1691,
    o17x5733, o17x5730, o17x5823, o17x2187] q17x9f2Part0126 q17x9f2Part0127 q17x9f2Part0128
    q17x9f2Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0131 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0132 : Tree := (.leaf [o17x1683,o17x5828])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0133 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0134 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0135 : Tree := (.split [o17x5662,o17x1691,o17x1805]
    q17x9f2Part0131 q17x9f2Part0132 q17x9f2Part0133 q17x9f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0136 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0137 : Tree := (.leaf [o17x5784,o17x1703])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0138 : Tree := (.leaf [o17x2082,o17x5829])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0139 : Tree := (.leaf [o17x2082,o17x5829])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0140 : Tree := (.split [o17x1918,o17x5764,o17x5759,o17x1574]
    q17x9f2Part0136 q17x9f2Part0137 q17x9f2Part0138 q17x9f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0141 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0142 : Tree := (.leaf [o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0143 : Tree := (.leaf [o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0144 : Tree := (.leaf [o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0145 : Tree := (.split
    [o17x1918,o17x5759,o17x5733,o17x5830,o17x5730] q17x9f2Part0141 q17x9f2Part0142
    q17x9f2Part0143 q17x9f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0146 : Tree := (.split [o17x1590, o17x5641, o17x1542,
    o17x1842, o17x1812, o17x5735, o17x1796,
   o17x1803, o17x1836, o17x5709, o17x1979, o17x5807, o17x1617, o17x1635, o17x5667, o17x5827,
   o17x1585, o17x5632, o17x2185, o17x1931, o17x5822, o17x5669, o17x5809, o17x5778] q17x9f2Part0130
    q17x9f2Part0135 q17x9f2Part0140 q17x9f2Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0147 : Tree := (.leaf [o17x5641, o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0148 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0150 : Tree := (.leaf [o17x5641,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0151 : Tree := (.split [o17x5784, o17x1703, o17x5632,
   o17x1683] q17x9f2Part0147 q17x9f2Part0148 q17x9f2Part0149 q17x9f2Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0152 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0153 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0154 : Tree := (.leaf [o17x2244,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0156 : Tree := (.split [o17x5784,o17x5832,o17x1683]
    q17x9f2Part0152 q17x9f2Part0153 q17x9f2Part0154 q17x9f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0157 : Tree := (.leaf [o17x5632,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0158 : Tree := (.leaf [o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0159 : Tree := (.leaf [o17x1918,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0160 : Tree := (.leaf [o17x1918,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0161 : Tree := (.split [o17x5784,o17x5832,o17x5757]
    q17x9f2Part0157 q17x9f2Part0158 q17x9f2Part0159 q17x9f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0162 : Tree := (.leaf [o17x5641,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0163 : Tree := (.leaf [o17x5832,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0164 : Tree := (.leaf [o17x5757])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0165 : Tree := (.leaf [o17x5757,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0166 : Tree := (.split [o17x1918,o17x5784,o17x5632,o17x5737]
    q17x9f2Part0162 q17x9f2Part0163 q17x9f2Part0164 q17x9f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0167 : Tree := (.split [o17x5662, o17x1590, o17x1574,
    o17x5768, o17x1803, o17x5660, o17x5709, o17x1585,
   o17x5669, o17x5655, o17x5809, o17x5831, o17x5723] q17x9f2Part0151 q17x9f2Part0156
    q17x9f2Part0161 q17x9f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0168 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0169 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0170 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0172 : Tree := (.split [o17x1590] q17x9f2Part0168
    q17x9f2Part0169 q17x9f2Part0170 q17x9f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0173 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0174 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0175 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0177 : Tree := (.split [o17x1590,o17x1806] q17x9f2Part0173
    q17x9f2Part0174 q17x9f2Part0175 q17x9f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0178 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0179 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0180 : Tree := (.leaf [o17x1806])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0182 : Tree := (.split [o17x1590] q17x9f2Part0178
    q17x9f2Part0179 q17x9f2Part0180 q17x9f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0183 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0184 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0185 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0187 : Tree := (.split [] q17x9f2Part0183 q17x9f2Part0184
    q17x9f2Part0185 q17x9f2Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0188 : Tree := (.split [o17x1918, o17x5758, o17x5764,
    o17x5746, o17x5759, o17x5780, o17x1842, o17x1812,
   o17x5768, o17x5750, o17x1803, o17x2082, o17x5728, o17x1808, o17x5632, o17x5757, o17x1931,
   o17x5669, o17x5737, o17x5829] q17x9f2Part0172 q17x9f2Part0177 q17x9f2Part0182
    q17x9f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0189 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0190 : Tree := (.leaf [o17x5730])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0191 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0192 : Tree := (.leaf [o17x5719])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0193 : Tree := (.split [o17x1590, o17x5764, o17x1796]
    q17x9f2Part0189 q17x9f2Part0190 q17x9f2Part0191 q17x9f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0198 : Tree := (.split [o17x5758,o17x5764,o17x5829]
    q17x9f2Part0194 q17x9f2Part0195 q17x9f2Part0196 q17x9f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0203 : Tree := (.split [o17x5758,o17x5764,o17x5741]
    q17x9f2Part0199 q17x9f2Part0200 q17x9f2Part0201 q17x9f2Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0208 : Tree := (.split [o17x5758,o17x5764,o17x5719]
    q17x9f2Part0204 q17x9f2Part0205 q17x9f2Part0206 q17x9f2Part0207)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0209 : Tree := (.split [o17x1918, o17x5746, o17x5641,
    o17x5759, o17x5780, o17x1812, o17x2001, o17x5750,
   o17x5735, o17x1898, o17x2163, o17x2082, o17x5728, o17x1979, o17x5807, o17x5733, o17x5830,
   o17x5632, o17x2185, o17x1931, o17x5742, o17x5828] q17x9f2Part0193 q17x9f2Part0198
    q17x9f2Part0203 q17x9f2Part0208)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0210 : Tree := (.split [o17x1589, o17x5745, o17x5634,
    o17x5656, o17x1922, o17x1937, o17x5825, o17x5553,
   o17x1841, o17x2068, o17x1966, o17x1837, o17x5545, o17x5538, o17x2171, o17x5668, o17x5621,
   o17x2179, o17x1778, o17x5810, o17x5716, o17x5630, o17x2180, o17x2138, o17x1730, o17x2331,
   o17x5783, o17x5639, o17x5763, o17x2087, o17x5826, o17x2265, o17x5729, o17x5721, o17x2183,
   o17x1731] q17x9f2Part0146 q17x9f2Part0167 q17x9f2Part0188 q17x9f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0211 : Tree := (.leaf [o17x1920, o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0212 : Tree := (.leaf [o17x5531,o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0213 : Tree := (.leaf [o17x5531,o17x1691])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0214 : Tree := (.leaf [o17x1589,o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0215 : Tree := (.leaf [o17x5531,o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0216 : Tree := (.split [o17x1575,o17x5638,o17x5839]
    q17x9f2Part0212 q17x9f2Part0213 q17x9f2Part0214 q17x9f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0217 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0219 : Tree := (.leaf [o17x1841])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0220 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0221 : Tree := (.split [o17x1984,o17x2082] q17x9f2Part0217
    q17x9f2Part0218 q17x9f2Part0219 q17x9f2Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0222 : Tree := (.leaf [o17x1920,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0223 : Tree := (.split [o17x1590, o17x2098, o17x1919,
    o17x5745, o17x5535, o17x5515, o17x5835, o17x2171,
   o17x1895, o17x5798, o17x1600, o17x1896, o17x5548, o17x5836, o17x5837, o17x1830, o17x5699,
   o17x2153, o17x1644, o17x5815, o17x5812, o17x5838] q17x9f2Part0211 q17x9f2Part0216
    q17x9f2Part0221 q17x9f2Part0222)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0224 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0225 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0226 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0227 : Tree := (.leaf [o17x1919,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0228 : Tree := (.split [o17x5535, o17x1574, o17x1691,
    o17x1643] q17x9f2Part0224 q17x9f2Part0225 q17x9f2Part0226 q17x9f2Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0229 : Tree := (.leaf [o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0230 : Tree := (.leaf [o17x1922])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0231 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0232 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0233 : Tree := (.split [o17x1937,o17x1574,o17x1691,o17x1805]
    q17x9f2Part0229 q17x9f2Part0230 q17x9f2Part0231 q17x9f2Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0238 : Tree := (.split [o17x1919,o17x1937,o17x2082,o17x5830]
    q17x9f2Part0234 q17x9f2Part0235 q17x9f2Part0236 q17x9f2Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0239 : Tree := (.leaf
    [o17x1919,o17x1937,o17x1895,o17x1984,o17x2082])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0240 : Tree := (.split [o17x1589, o17x1590, o17x5745,
    o17x5634, o17x5553, o17x1841, o17x5515, o17x1542,
   o17x1812, o17x2135, o17x5768, o17x5621, o17x1600, o17x5548, o17x5810, o17x5632, o17x5822,
   o17x5669, o17x2147] q17x9f2Part0228 q17x9f2Part0233 q17x9f2Part0238 q17x9f2Part0239)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0241 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0242 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0243 : Tree := (.leaf [o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0244 : Tree := (.leaf [o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0245 : Tree := (.split [o17x2327, o17x5745, o17x5515,
    o17x1984, o17x5839] q17x9f2Part0241 q17x9f2Part0242 q17x9f2Part0243 q17x9f2Part0244)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0246 : Tree := (.leaf [o17x5839])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0250 : Tree := (.split [o17x2327,o17x5745,o17x5746]
    q17x9f2Part0246 q17x9f2Part0247 q17x9f2Part0248 q17x9f2Part0249)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0251 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0252 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0253 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0254 : Tree := (.leaf [o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0255 : Tree := (.split [o17x5745,o17x5746,o17x5545]
    q17x9f2Part0251 q17x9f2Part0252 q17x9f2Part0253 q17x9f2Part0254)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0256 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0257 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0259 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0260 : Tree := (.split
    [o17x2327,o17x5704,o17x5515,o17x2281,o17x5744] q17x9f2Part0256 q17x9f2Part0257
    q17x9f2Part0258 q17x9f2Part0259)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0261 : Tree := (.split [o17x1589, o17x1919, o17x1922,
    o17x1937, o17x5553, o17x1841, o17x1889, o17x1837,
   o17x5642, o17x2171, o17x1895, o17x5768, o17x2071, o17x1896, o17x1898, o17x2104, o17x5837,
   o17x2082, o17x1905, o17x5728, o17x5629, o17x2153, o17x5817, o17x1980, o17x5761, o17x5632,
   o17x1949, o17x5719, o17x5838] q17x9f2Part0245 q17x9f2Part0250 q17x9f2Part0255
    q17x9f2Part0260)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0262 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0263 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0264 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0265 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0266 : Tree := (.split [o17x2327] q17x9f2Part0262
    q17x9f2Part0263 q17x9f2Part0264 q17x9f2Part0265)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0267 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0268 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0269 : Tree := (.leaf [o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0270 : Tree := (.leaf [o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0271 : Tree := (.split [o17x2327] q17x9f2Part0267
    q17x9f2Part0268 q17x9f2Part0269 q17x9f2Part0270)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0272 : Tree := (.leaf [o17x2327,o17x5704])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0273 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0274 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1883, o17x1922, o17x5515, o17x1933, o17x1892,
   o17x5835, o17x2171, o17x1895, o17x5798, o17x1600, o17x2071, o17x1896, o17x1984, o17x2104,
   o17x5837, o17x5727, o17x2082, o17x1905, o17x1987, o17x5728, o17x1980, o17x5761, o17x2202,
   o17x2281, o17x5815, o17x1949, o17x5719, o17x5838, o17x5744] q17x9f2Part0266 q17x9f2Part0271
    q17x9f2Part0272 q17x9f2Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0275 : Tree := (.split [o17x1918, o17x5833, o17x5641,
    o17x5724, o17x5656, o17x5725, o17x5657, o17x5664,
   o17x5735, o17x1796, o17x2179, o17x1900, o17x2163, o17x1578, o17x2284, o17x5788, o17x1851,
   o17x2095, o17x2152, o17x1979, o17x1617, o17x5734, o17x5733, o17x2200, o17x2185, o17x2087,
   o17x1931, o17x1961, o17x2093, o17x5742, o17x5729, o17x5730, o17x5823, o17x5834, o17x5813]
    q17x9f2Part0223 q17x9f2Part0240 q17x9f2Part0261 q17x9f2Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x9f2Part0276 : Tree := (.split [] q17x9f2Part0040 q17x9f2Part0125
    q17x9f2Part0210 q17x9f2Part0275)

/-- Generated certificate tree. -/
noncomputable def q17x9f2 : Tree := q17x9f2Part0276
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
