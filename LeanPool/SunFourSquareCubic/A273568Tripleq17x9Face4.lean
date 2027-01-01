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


/-- Subdivision tree `q17x9f4` for the tripleq17x9face4 case. -/
noncomputable def q17x9f4_part_0000 : Tree := (.leaf [o17x1567, o17x1602, o17x1570,
    o17x5534, o17x5555, o17x5535, o17x1572, o17x5553,
    o17x5537, o17x5515, o17x5911, o17x2151, o17x1644])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0001 : Tree := (.leaf [o17x2117, o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0002 : Tree := (.leaf [o17x5541,o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0003 : Tree := (.leaf [o17x2117,o17x5535])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0004 : Tree := (.leaf [o17x2117,o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0005 : Tree := (.split [o17x1567, o17x1602, o17x5534,
    o17x5513, o17x5514, o17x5555, o17x1607, o17x1572,
   o17x2267, o17x5515, o17x1544, o17x1795, o17x5622, o17x1557, o17x5697, o17x5804] q17x9f4_part_0001
    q17x9f4_part_0002 q17x9f4_part_0003 q17x9f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0006 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0007 : Tree := (.leaf [o17x5535,o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0008 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0009 : Tree := (.leaf [o17x5724,o17x5535])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0010 : Tree := (.split [o17x2074, o17x1602, o17x1875,
    o17x5534, o17x5553, o17x5537, o17x1546, o17x1575,
   o17x1987, o17x2235, o17x1705, o17x2281, o17x1588, o17x5826, o17x5804] q17x9f4_part_0006
    q17x9f4_part_0007 q17x9f4_part_0008 q17x9f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0011 : Tree := (.leaf [o17x1602, o17x5513, o17x1607,
    o17x1795, o17x2151,
   o17x1987, o17x5804])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0012 : Tree := (.leaf [o17x1622,o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0013 : Tree := (.leaf [o17x1622,o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0014 : Tree := (.leaf [o17x1795,o17x1987])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0015 : Tree := (.leaf [o17x1923,o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0016 : Tree := (.split
    [o17x1602,o17x5513,o17x1607,o17x5701,o17x5804] q17x9f4_part_0012 q17x9f4_part_0013
    q17x9f4_part_0014 q17x9f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0017 : Tree := (.leaf
    [o17x1920,o17x5724,o17x5537,o17x2021,o17x1987,o17x1705,o17x5804])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0018 : Tree := (.leaf [o17x5804])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0020 : Tree := (.leaf [o17x5804])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0021 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0022 : Tree := (.split
    [o17x1920,o17x5724,o17x5513,o17x1607,o17x2021,o17x1987] q17x9f4_part_0018 q17x9f4_part_0019
    q17x9f4_part_0020 q17x9f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0023 : Tree := (.split [o17x1567, o17x2074, o17x5534,
    o17x5681, o17x2267, o17x1994, o17x2236, o17x1546,
   o17x1856, o17x5677, o17x1656] q17x9f4_part_0011 q17x9f4_part_0016 q17x9f4_part_0017
    q17x9f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0024 : Tree := (.split [o17x5531, o17x1568, o17x2160,
    o17x5512, o17x5533, o17x5725, o17x5536,
    o17x5605, o17x1548, o17x2034, o17x5557, o17x5586, o17x5587, o17x2159, o17x1692, o17x1732,
    o17x1582, o17x5903, o17x1944, o17x5904, o17x5905, o17x1560, o17x5906, o17x1867, o17x5907,
    o17x1857, o17x1868, o17x5908, o17x2277, o17x5909, o17x5910, o17x1564, o17x1814, o17x1850]
    q17x9f4_part_0000 q17x9f4_part_0005 q17x9f4_part_0010 q17x9f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0025 : Tree := (.leaf [o17x5541,
   o17x1602])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0026 : Tree := (.leaf [o17x5541,o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0027 : Tree := (.leaf [o17x5531,o17x5541])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0028 : Tree := (.leaf
    [o17x1794,o17x1933,o17x1862,o17x5699,o17x5684])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0029 : Tree := (.split [o17x5532, o17x5555,
   o17x5565, o17x5537, o17x5628, o17x1795, o17x1779, o17x1592, o17x5521] q17x9f4_part_0025
    q17x9f4_part_0026 q17x9f4_part_0027 q17x9f4_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0030 : Tree := (.leaf [o17x5541, o17x5521])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0031 : Tree := (.leaf [o17x5541,o17x5601,o17x5521])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0032 : Tree := (.leaf [o17x2074,o17x5521])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0033 : Tree := (.leaf [o17x2074,o17x5601])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0034 : Tree := (.split [o17x5532, o17x1794, o17x5555,
    o17x5565, o17x5537, o17x1795, o17x1862, o17x2290,
   o17x1592, o17x5684, o17x1561, o17x1865] q17x9f4_part_0030 q17x9f4_part_0031 q17x9f4_part_0032
    q17x9f4_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0035 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0036 : Tree := (.leaf [o17x5628,o17x5521])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0037 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0038 : Tree := (.leaf [o17x5701,o17x5684,o17x2283])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0039 : Tree := (.split
    [o17x2074,o17x5555,o17x5537,o17x1795,o17x1862,o17x1779,o17x5699] q17x9f4_part_0035
    q17x9f4_part_0036 q17x9f4_part_0037 q17x9f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0040 : Tree := (.leaf [o17x1794, o17x5555])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0041 : Tree := (.leaf [o17x1794,o17x5555])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0042 : Tree := (.leaf [o17x1884,o17x1795])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0044 : Tree := (.split [o17x2074, o17x5565, o17x5628,
    o17x1862, o17x5701, o17x2290, o17x5684, o17x1944] q17x9f4_part_0040 q17x9f4_part_0041
    q17x9f4_part_0042 q17x9f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0045 : Tree := (.split [o17x5539, o17x5540, o17x5534,
   o17x1540, o17x5514, o17x5536, o17x5682, o17x1658, o17x1622, o17x5678, o17x1547, o17x1548,
   o17x1630, o17x5561, o17x1984, o17x5560, o17x5622, o17x1612, o17x1582, o17x5679, o17x5683,
   o17x5649, o17x5547, o17x1560, o17x5578, o17x5579, o17x1857] q17x9f4_part_0029 q17x9f4_part_0034
    q17x9f4_part_0039 q17x9f4_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0046 : Tree := (.leaf [o17x5541, o17x5555, o17x5682,
    o17x5537, o17x1544, o17x5544])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0047 : Tree := (.leaf [o17x2074,o17x5566,o17x5568,o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0048 : Tree := (.leaf [o17x2074,o17x5555,o17x5682,o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0049 : Tree := (.leaf [o17x2074,o17x5566,o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0050 : Tree := (.split [o17x5540, o17x1794,
   o17x5556, o17x5516, o17x1548, o17x5696, o17x1592, o17x5683, o17x5594, o17x1861] q17x9f4_part_0046
    q17x9f4_part_0047 q17x9f4_part_0048 q17x9f4_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0051 : Tree := (.leaf [o17x1794, o17x1548])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0052 : Tree := (.leaf [o17x5568,o17x1693])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0053 : Tree := (.leaf [o17x5568])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0054 : Tree := (.leaf [o17x5568])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0055 : Tree := (.split [o17x2074, o17x5566, o17x1717,
    o17x5516, o17x5701, o17x5840, o17x1592, o17x5796,
   o17x5590, o17x2120, o17x5687] q17x9f4_part_0051 q17x9f4_part_0052 q17x9f4_part_0053
    q17x9f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0056 : Tree := (.leaf [o17x1794, o17x1540, o17x1582])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0057 : Tree := (.leaf [o17x5566,o17x5840])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0058 : Tree := (.leaf [o17x5606,o17x5840,o17x5594])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0059 : Tree := (.leaf [o17x5566,o17x5840,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0060 : Tree := (.split [o17x2074, o17x5540, o17x5556,
    o17x5701, o17x5796, o17x5593, o17x5683, o17x2120,
   o17x1861] q17x9f4_part_0056 q17x9f4_part_0057 q17x9f4_part_0058 q17x9f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0061 : Tree := (.leaf [o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0062 : Tree := (.leaf [o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0063 : Tree := (.leaf [o17x1717,o17x5593])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0064 : Tree := (.leaf [o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0065 : Tree := (.split [o17x2074, o17x5566, o17x1786,
    o17x5701, o17x5840, o17x5713, o17x5796, o17x5687] q17x9f4_part_0061 q17x9f4_part_0062
    q17x9f4_part_0063 q17x9f4_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0066 : Tree := (.split [o17x5539, o17x5514, o17x5601,
    o17x5565, o17x5628, o17x1658, o17x5542, o17x5678,
   o17x5700, o17x1547, o17x1862, o17x5557, o17x2290, o17x1630, o17x5561, o17x1984, o17x5676,
   o17x5560, o17x5622, o17x5589, o17x1612, o17x1787, o17x5558, o17x5684, o17x5547, o17x5578,
   o17x5579, o17x1561, o17x1865, o17x1857, o17x5847, o17x2297] q17x9f4_part_0050 q17x9f4_part_0055
    q17x9f4_part_0060 q17x9f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0067 : Tree := (.leaf [o17x1602, o17x1795, o17x5578])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0068 : Tree := (.leaf [o17x5555,o17x1923,o17x5622,o17x5578])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0069 : Tree := (.leaf [o17x1602,o17x1923])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0070 : Tree := (.leaf [o17x5811,o17x5524,o17x5578])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0071 : Tree := (.split [o17x5531,
   o17x1568, o17x5532, o17x5534, o17x1622, o17x5872] q17x9f4_part_0067 q17x9f4_part_0068
    q17x9f4_part_0069 q17x9f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0072 : Tree := (.leaf [o17x5540,
   o17x5534, o17x1622, o17x5649])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0073 : Tree := (.leaf [o17x5540,o17x1622,o17x5693,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0074 : Tree := (.leaf [o17x1540,o17x1622,o17x5693,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0075 : Tree := (.leaf [o17x5738,o17x5542,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0076 : Tree := (.split [o17x1568, o17x5811, o17x5792,
    o17x5556, o17x1923, o17x1547, o17x1548, o17x1630,
   o17x5560, o17x1732, o17x5622, o17x5872, o17x5578, o17x5885, o17x5847] q17x9f4_part_0072
    q17x9f4_part_0073 q17x9f4_part_0074 q17x9f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0077 : Tree := (.leaf [o17x1920])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0078 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0079 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0080 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0081 : Tree := (.split
    [o17x5531,o17x1603,o17x5811,o17x5792,o17x5872,o17x5807] q17x9f4_part_0077 q17x9f4_part_0078
    q17x9f4_part_0079 q17x9f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0082 : Tree := (.leaf [o17x1568, o17x5524])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0083 : Tree := (.leaf [o17x1568,o17x2030])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0084 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0085 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0086 : Tree := (.split [o17x5738, o17x5791, o17x5811,
    o17x5792, o17x2128, o17x5873, o17x5872, o17x5876] q17x9f4_part_0082 q17x9f4_part_0083
    q17x9f4_part_0084 q17x9f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0087 : Tree := (.split [o17x2074, o17x5512, o17x1884,
    o17x5536, o17x1658, o17x1933, o17x5700, o17x1862,
   o17x2034, o17x5701, o17x2290, o17x5561, o17x1984, o17x5837, o17x1582, o17x5679, o17x5593,
   o17x5912, o17x5867, o17x1944, o17x1974, o17x5913, o17x1560, o17x1857] q17x9f4_part_0071
    q17x9f4_part_0076 q17x9f4_part_0081 q17x9f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0088 : Tree := (.leaf [o17x5540, o17x1884, o17x5565,
   o17x1548, o17x5676, o17x5840])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0089 : Tree := (.leaf [o17x5565,o17x5676,o17x5840,o17x1561])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0090 : Tree := (.leaf [o17x5738,o17x1884,o17x5811])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0091 : Tree := (.leaf [o17x5738,o17x1884,o17x5840])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0092 : Tree := (.split [o17x1568, o17x2034,
   o17x1630, o17x5561, o17x1984, o17x5622, o17x5593] q17x9f4_part_0088 q17x9f4_part_0089
    q17x9f4_part_0090 q17x9f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0093 : Tree := (.leaf [o17x5738, o17x1568, o17x5593])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0094 : Tree := (.leaf [o17x1568,o17x1717,o17x1561])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0095 : Tree := (.leaf [o17x5738,o17x5593,o17x5873])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0096 : Tree := (.leaf [o17x5738,o17x5593,o17x5873])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0097 : Tree := (.split [o17x5566, o17x5565, o17x1630,
    o17x1984, o17x5837, o17x5622, o17x5840, o17x5842,
   o17x5686, o17x5846] q17x9f4_part_0093 q17x9f4_part_0094 q17x9f4_part_0095 q17x9f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0098 : Tree := (.leaf [o17x5837])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0099 : Tree := (.leaf [o17x5837])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0100 : Tree := (.leaf [o17x5791,o17x5837])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0101 : Tree := (.leaf [o17x5791,o17x2105])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0102 : Tree := (.split [o17x5738, o17x5512, o17x1884,
    o17x5811, o17x2034, o17x1630, o17x1984, o17x5593,
   o17x5873, o17x5686] q17x9f4_part_0098 q17x9f4_part_0099 q17x9f4_part_0100 q17x9f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0103 : Tree := (.leaf [o17x1630, o17x1984, o17x5837,
   o17x5593])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0104 : Tree := (.leaf [o17x1630,o17x5837,o17x5593])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0105 : Tree := (.leaf
    [o17x5791,o17x1630,o17x1984,o17x2105,o17x5593])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0106 : Tree := (.leaf [o17x1884,o17x2105])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0107 : Tree := (.split [o17x5738, o17x5732, o17x5853,
    o17x5873, o17x5686] q17x9f4_part_0103 q17x9f4_part_0104 q17x9f4_part_0105 q17x9f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0108 : Tree := (.split [o17x2074, o17x5792, o17x5601,
    o17x1923, o17x1658, o17x1933, o17x5542, o17x5606,
   o17x5678, o17x5700, o17x1547, o17x1862, o17x5701, o17x2290, o17x5836, o17x2133, o17x5560,
   o17x5693, o17x5713, o17x5796, o17x5856, o17x5683, o17x5872, o17x2112, o17x5867, o17x5868,
   o17x5547, o17x5913, o17x1877, o17x5885, o17x5847, o17x5687] q17x9f4_part_0092 q17x9f4_part_0097
    q17x9f4_part_0102 q17x9f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0109 : Tree := (.split [o17x1567, o17x5513, o17x1638,
    o17x5681, o17x1607, o17x1572, o17x5695, o17x1737,
   o17x1629, o17x5692, o17x1575, o17x2159, o17x1738, o17x1726, o17x5543, o17x2109, o17x1763,
   o17x5520, o17x2235, o17x5845, o17x5865, o17x2131, o17x1788, o17x1656, o17x5848, o17x1826,
   o17x1867, o17x5812, o17x5528, o17x5559, o17x1868] q17x9f4_part_0045 q17x9f4_part_0066
    q17x9f4_part_0087 q17x9f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0110 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0111 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0112 : Tree := (.leaf [o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0113 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0114 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0115 : Tree := (.split [o17x5536,o17x5537,o17x5538]
    q17x9f4_part_0111 q17x9f4_part_0112 q17x9f4_part_0113 q17x9f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0116 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0117 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0118 : Tree := (.split [o17x1919, o17x1875,
   o17x2160, o17x5512, o17x5515, o17x1896, o17x2163, o17x2082, o17x2159, o17x1732, o17x2235,
   o17x5734, o17x5867, o17x1956, o17x5761, o17x1949, o17x5804, o17x5729] q17x9f4_part_0110
    q17x9f4_part_0115 q17x9f4_part_0116 q17x9f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0119 : Tree := (.leaf [o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0120 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0121 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0122 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0123 : Tree := (.split [o17x5537, o17x5515,
   o17x5605, o17x2159, o17x1643, o17x1705, o17x5804] q17x9f4_part_0119 q17x9f4_part_0120
    q17x9f4_part_0121 q17x9f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0124 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0125 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0126 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0127 : Tree := (.split [o17x1567, o17x5512, o17x5536,
    o17x1658, o17x2021, o17x2082, o17x2235, o17x1582,
   o17x1856, o17x5867, o17x5917, o17x1977, o17x1857, o17x2297] q17x9f4_part_0123 q17x9f4_part_0124
    q17x9f4_part_0125 q17x9f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0128 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0129 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0130 : Tree := (.split [o17x5531, o17x2074, o17x1920,
    o17x5724, o17x5533, o17x2079, o17x5875, o17x1994,
   o17x2020, o17x2236, o17x5835, o17x1984, o17x5548, o17x5836, o17x5727, o17x2108, o17x1987,
   o17x1989, o17x5807, o17x5914, o17x5733, o17x5865, o17x2202, o17x2296, o17x1861, o17x2292,
   o17x5719, o17x5915, o17x2203, o17x5730, o17x2147, o17x5916] q17x9f4_part_0118 q17x9f4_part_0127
    q17x9f4_part_0128 q17x9f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0131 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f4_part_0132 : Tree := (.split [] q17x9f4_part_0024 q17x9f4_part_0109
    q17x9f4_part_0130 q17x9f4_part_0131)

/-- Generated certificate tree. -/
noncomputable def q17x9f4 : Tree := q17x9f4_part_0132
theorem okq17x9f4 : (covered 17 dirs17 (4, 1, 2) (0, 0, 1) (1, 1, 0) q17x9f4 |||
  (sunMask% [
      "4z63/4z139/8z12/44z13/16000100004z28/8z35/3z11/8z37/8z88/1z16/4z22/cz21/184z11",
      "/1010000000012z10/1z103/14z104/20490248z14/9001z10/4000048z21/8z91/9z21/1z126/",
      "8z864/4z90/8z22/8z1381/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
