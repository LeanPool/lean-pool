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


/-- Subdivision tree `q17x9f5` for the tripleq17x9face5 case. -/
noncomputable def q17x9f5_part_0000 : Tree := (.leaf [o17x5565, o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0001 : Tree := (.leaf [o17x5565,o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0002 : Tree := (.leaf [o17x1714])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0003 : Tree := (.leaf [o17x5565])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0004 : Tree := (.split [o17x1538, o17x5550,
    o17x2330] q17x9f5_part_0000 q17x9f5_part_0001 q17x9f5_part_0002 q17x9f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0005 : Tree := (.leaf [o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0006 : Tree := (.leaf [o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0008 : Tree := (.leaf [o17x1549])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0009 : Tree := (.split [o17x1794,o17x5565,o17x5546]
    q17x9f5_part_0005 q17x9f5_part_0006 q17x9f5_part_0007 q17x9f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0010 : Tree := (.leaf [o17x5550])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0011 : Tree := (.leaf [o17x5784,o17x5550])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0012 : Tree := (.leaf [o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0013 : Tree := (.leaf [o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0014 : Tree := (.split [o17x1538,o17x1714] q17x9f5_part_0010
    q17x9f5_part_0011 q17x9f5_part_0012 q17x9f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0015 : Tree := (.leaf [o17x5550])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0016 : Tree := (.leaf [o17x5546])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0019 : Tree := (.split [o17x5784,o17x1714] q17x9f5_part_0015
    q17x9f5_part_0016 q17x9f5_part_0017 q17x9f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0020 : Tree := (.split [o17x5662, o17x1570, o17x5511,
    o17x5645,
    o17x1539, o17x5585, o17x5825, o17x5617, o17x5627, o17x1702, o17x1837, o17x1574, o17x5613,
    o17x1743, o17x2135, o17x5668, o17x5621, o17x5664, o17x1802, o17x1796, o17x1803, o17x5661,
    o17x1779, o17x1704, o17x1851, o17x5632, o17x2311, o17x5922] q17x9f5_part_0004 q17x9f5_part_0009
    q17x9f5_part_0014 q17x9f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0021 : Tree := (.leaf [o17x1794])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0022 : Tree := (.leaf [o17x1794,o17x1624])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0023 : Tree := (.leaf [o17x1794])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0024 : Tree := (.leaf [o17x5770,o17x1624])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0025 : Tree := (.split [o17x5662, o17x5825, o17x1837,
    o17x1574, o17x1549, o17x2311] q17x9f5_part_0021 q17x9f5_part_0022 q17x9f5_part_0023
    q17x9f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0026 : Tree := (.leaf [o17x5539,o17x1602,o17x2048,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0028 : Tree := (.leaf [o17x1549,o17x1624])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0031 : Tree := (.split
    [o17x5662,o17x5784,o17x5825,o17x1837,o17x1574] q17x9f5_part_0027 q17x9f5_part_0028
    q17x9f5_part_0029 q17x9f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0032 : Tree := (.leaf [o17x5662,o17x5539,o17x2048,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0033 : Tree := (.split [o17x1754, o17x5568, o17x5645,
    o17x5599, o17x1539, o17x1718, o17x5565, o17x5617,
   o17x5627, o17x1702, o17x5613, o17x1743, o17x2135, o17x5621, o17x5659, o17x1802, o17x1672,
   o17x1779, o17x1704, o17x5549, o17x5666, o17x1734, o17x5610, o17x5763, o17x5604, o17x5922,
   o17x5923] q17x9f5_part_0025 q17x9f5_part_0026 q17x9f5_part_0031 q17x9f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0034 : Tree := (.leaf [o17x5924])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0036 : Tree := (.leaf [o17x2098,o17x2099,o17x5924])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0037 : Tree := (.leaf [o17x2099,o17x5924])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0038 : Tree := (.split [o17x1538, o17x5670, o17x2068,
    o17x1665, o17x5613, o17x1714] q17x9f5_part_0034 q17x9f5_part_0035 q17x9f5_part_0036
    q17x9f5_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0040 : Tree := (.leaf [o17x5773])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0041 : Tree := (.leaf [o17x2099])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0042 : Tree := (.leaf [o17x5773,o17x5925])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0043 : Tree := (.split
    [o17x1754,o17x1718,o17x5617,o17x1665,o17x1743,o17x1714] q17x9f5_part_0039 q17x9f5_part_0040
    q17x9f5_part_0041 q17x9f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0044 : Tree := (.leaf [o17x2179, o17x1714])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0045 : Tree := (.leaf [o17x1665,o17x1714])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0046 : Tree := (.leaf [o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0047 : Tree := (.leaf [o17x1665,o17x1714])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0048 : Tree := (.split [o17x2098, o17x2099, o17x1538,
    o17x5634, o17x2068, o17x1803, o17x1554, o17x5924] q17x9f5_part_0044 q17x9f5_part_0045
    q17x9f5_part_0046 q17x9f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0049 : Tree := (.leaf [o17x5924])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0051 : Tree := (.leaf [o17x5748])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0052 : Tree := (.leaf [o17x5748])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0053 : Tree := (.split [o17x1754, o17x2099, o17x1718,
    o17x5617, o17x1665, o17x1743, o17x1714, o17x5925] q17x9f5_part_0049 q17x9f5_part_0050
    q17x9f5_part_0051 q17x9f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0054 : Tree := (.split [o17x5662, o17x5745, o17x5784,
    o17x1539, o17x5825, o17x1837, o17x1842, o17x1574,
   o17x2135, o17x5668, o17x5621, o17x1600, o17x5664, o17x1802, o17x5661, o17x1851, o17x2103,
   o17x2089, o17x5763, o17x1961, o17x1929, o17x5922, o17x5778, o17x5923, o17x2183] q17x9f5_part_0038
    q17x9f5_part_0043 q17x9f5_part_0048 q17x9f5_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0055 : Tree := (.leaf [o17x5568])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0056 : Tree := (.leaf [o17x5568])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0058 : Tree := (.leaf [o17x5568])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0059 : Tree := (.split [o17x1539, o17x1574,
   o17x5613, o17x5661, o17x5773] q17x9f5_part_0055 q17x9f5_part_0056 q17x9f5_part_0057
    q17x9f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0060 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0061 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0062 : Tree := (.leaf [o17x2048])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0063 : Tree := (.leaf [o17x2048])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0064 : Tree := (.split
    [o17x5568,o17x1539,o17x5612,o17x1702,o17x5613,o17x5621,o17x1765] q17x9f5_part_0060
    q17x9f5_part_0061 q17x9f5_part_0062 q17x9f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0069 : Tree := (.split
    [o17x1539,o17x5748,o17x1574,o17x5661,o17x5773,o17x5925,o17x5927] q17x9f5_part_0065
    q17x9f5_part_0066 q17x9f5_part_0067 q17x9f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0070 : Tree := (.leaf [o17x1539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0071 : Tree := (.leaf [o17x1539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0072 : Tree := (.leaf [o17x1539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0073 : Tree := (.leaf [o17x5572])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0074 : Tree := (.split
    [o17x5568,o17x5612,o17x1702,o17x5773,o17x2088,o17x1929] q17x9f5_part_0070 q17x9f5_part_0071
    q17x9f5_part_0072 q17x9f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0075 : Tree := (.split [o17x5662, o17x1754, o17x5645,
    o17x5784, o17x5585, o17x5825, o17x1718, o17x5617,
   o17x1665, o17x1837, o17x1743, o17x2135, o17x5668, o17x1802, o17x1714, o17x2263, o17x2307,
   o17x5763, o17x5582, o17x5926, o17x5922, o17x5584, o17x5923] q17x9f5_part_0059 q17x9f5_part_0064
    q17x9f5_part_0069 q17x9f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0076 : Tree := (.split [o17x1590, o17x5918, o17x5656,
    o17x5919, o17x1662, o17x5635, o17x5920,
    o17x2050, o17x1701, o17x2244, o17x1836, o17x1778, o17x5819, o17x5660, o17x5608, o17x5647,
    o17x5814, o17x5658, o17x1827, o17x5891, o17x2304, o17x5921, o17x1810, o17x1785, o17x5669,
    o17x5655, o17x2305, o17x5821, o17x1731] q17x9f5_part_0020 q17x9f5_part_0033 q17x9f5_part_0054
    q17x9f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0077 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0078 : Tree := (.leaf [o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0079 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0081 : Tree := (.split [o17x1590, o17x1539, o17x5621,
    o17x5560] q17x9f5_part_0077 q17x9f5_part_0078 q17x9f5_part_0079 q17x9f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0082 : Tree := (.leaf [o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0083 : Tree := (.leaf [o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0085 : Tree := (.leaf [o17x1721])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0086 : Tree := (.split
    [o17x1710,o17x5518,o17x5560,o17x1645,o17x1730,o17x5579] q17x9f5_part_0082 q17x9f5_part_0083
    q17x9f5_part_0084 q17x9f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0087 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0088 : Tree := (.leaf [o17x5560])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0089 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0090 : Tree := (.leaf [o17x5662,o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0091 : Tree := (.split [o17x1590,o17x1539,o17x5666,o17x5579]
    q17x9f5_part_0087 q17x9f5_part_0088 q17x9f5_part_0089 q17x9f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0092 : Tree := (.leaf [o17x5560])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0093 : Tree := (.leaf [o17x5518,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0096 : Tree := (.split [o17x2019,o17x1539,o17x1721,o17x2216]
    q17x9f5_part_0092 q17x9f5_part_0093 q17x9f5_part_0094 q17x9f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0097 : Tree := (.split [o17x5539, o17x5566, o17x2048,
    o17x5645, o17x1662,
   o17x5565, o17x5617, o17x1626, o17x1549, o17x5660, o17x5549, o17x2318, o17x1734, o17x5603,
   o17x5582, o17x5584] q17x9f5_part_0081 q17x9f5_part_0086 q17x9f5_part_0091 q17x9f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0098 : Tree := (.leaf [o17x5556])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0099 : Tree := (.leaf [o17x5616])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0101 : Tree := (.leaf [o17x5616])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0102 : Tree := (.split [o17x1538, o17x5601, o17x5617,
    o17x5518, o17x1593] q17x9f5_part_0098 q17x9f5_part_0099 q17x9f5_part_0100 q17x9f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0104 : Tree := (.leaf [o17x5541])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0106 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0107 : Tree := (.split
    [o17x5601,o17x5518,o17x1726,o17x5697,o17x5544,o17x5929,o17x2059] q17x9f5_part_0103
    q17x9f5_part_0104 q17x9f5_part_0105 q17x9f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0108 : Tree := (.leaf [o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0109 : Tree := (.leaf [o17x5518,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0110 : Tree := (.leaf [o17x5518,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0111 : Tree := (.leaf [o17x5518,o17x2321,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0112 : Tree := (.split [o17x5660,o17x5622,o17x5930,o17x5929]
    q17x9f5_part_0108 q17x9f5_part_0109 q17x9f5_part_0110 q17x9f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0114 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0115 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0116 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0117 : Tree := (.split
    [o17x5601,o17x5518,o17x5883,o17x2058,o17x5544,o17x5929,o17x2059] q17x9f5_part_0113
    q17x9f5_part_0114 q17x9f5_part_0115 q17x9f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0118 : Tree := (.split [o17x1710, o17x5539, o17x5566,
    o17x5645, o17x2019, o17x5514, o17x5565, o17x1626,
   o17x5549, o17x2212, o17x1721, o17x2318, o17x5603, o17x2216, o17x5582, o17x2228, o17x5584]
    q17x9f5_part_0102 q17x9f5_part_0107 q17x9f5_part_0112 q17x9f5_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0119 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0120 : Tree := (.leaf [o17x2322])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0121 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0122 : Tree := (.leaf [o17x2322])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0123 : Tree := (.split [o17x5662,
   o17x5539, o17x5566, o17x2048, o17x1662, o17x1837, o17x5660] q17x9f5_part_0119 q17x9f5_part_0120
    q17x9f5_part_0121 q17x9f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0124 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0126 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0127 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0128 : Tree := (.split [o17x1710, o17x5539, o17x5566,
    o17x1626, o17x5660, o17x5549, o17x2212, o17x1721,
   o17x2318, o17x2322] q17x9f5_part_0124 q17x9f5_part_0125 q17x9f5_part_0126 q17x9f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0129 : Tree := (.leaf [o17x5656, o17x1662, o17x2135,
    o17x1802, o17x5584])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0130 : Tree := (.leaf [o17x2048,o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0131 : Tree := (.leaf
    [o17x5656,o17x1662,o17x2135,o17x1802,o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0132 : Tree := (.leaf [o17x1786,o17x5650])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0133 : Tree := (.split [o17x5662, o17x2063, o17x5746,
    o17x5635, o17x1837, o17x2237, o17x2257, o17x5889,
   o17x5923] q17x9f5_part_0129 q17x9f5_part_0130 q17x9f5_part_0131 q17x9f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0134 : Tree := (.leaf [o17x1710, o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0135 : Tree := (.leaf [o17x1710,o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0136 : Tree := (.leaf [o17x5539,o17x1786,o17x1837,o17x5923])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0137 : Tree := (.leaf [o17x1710,o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0138 : Tree := (.split [o17x5662, o17x5566, o17x2063,
    o17x2237, o17x5549, o17x2257, o17x5647, o17x5650,
   o17x5894] q17x9f5_part_0134 q17x9f5_part_0135 q17x9f5_part_0136 q17x9f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0139 : Tree := (.split [o17x5645, o17x5825, o17x5617,
    o17x5832, o17x5770, o17x5646, o17x5668, o17x1836,
   o17x1778, o17x1714, o17x2056, o17x5930, o17x5582, o17x2228, o17x2183] q17x9f5_part_0123
    q17x9f5_part_0128 q17x9f5_part_0133 q17x9f5_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0140 : Tree := (.leaf [o17x1626, o17x2056])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0141 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0142 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0143 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0144 : Tree := (.split [o17x5566, o17x2216] q17x9f5_part_0140
    q17x9f5_part_0141 q17x9f5_part_0142 q17x9f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0145 : Tree := (.leaf [o17x5566,o17x1792,o17x2216])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0146 : Tree := (.leaf [o17x5566])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0147 : Tree := (.leaf [o17x5566])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0148 : Tree := (.leaf [o17x5749])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0149 : Tree := (.leaf [o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0150 : Tree := (.split [o17x1792,o17x5668,o17x2053,o17x2216]
    q17x9f5_part_0146 q17x9f5_part_0147 q17x9f5_part_0148 q17x9f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0151 : Tree := (.leaf
    [o17x1792,o17x1762,o17x2049,o17x2053,o17x2216])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0152 : Tree := (.split [o17x1710, o17x5539, o17x2063,
    o17x5645, o17x5853, o17x5769, o17x2269, o17x5646,
   o17x1714, o17x5883, o17x5549, o17x2212, o17x1721, o17x2058, o17x2318, o17x2059, o17x5582,
   o17x2228] q17x9f5_part_0144 q17x9f5_part_0145 q17x9f5_part_0150 q17x9f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0153 : Tree := (.split [o17x1754, o17x5758, o17x5764,
    o17x1774, o17x5568, o17x5599, o17x5920, o17x5652,
   o17x1723, o17x1717, o17x1718, o17x5779, o17x5612, o17x5627, o17x1709, o17x1702, o17x1755,
   o17x1689, o17x1743, o17x5851, o17x1764, o17x5659, o17x1673, o17x1704, o17x1614, o17x1765,
   o17x1616, o17x5572, o17x1558, o17x2023, o17x5614, o17x5610, o17x2330, o17x1747, o17x5604,
   o17x5615, o17x5620, o17x5928] q17x9f5_part_0097 q17x9f5_part_0118 q17x9f5_part_0139
    q17x9f5_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0154 : Tree := (.leaf [o17x1662, o17x2179, o17x1554])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0155 : Tree := (.leaf [o17x1662,o17x1714,o17x5925])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0156 : Tree := (.leaf [o17x2179,o17x1554])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0157 : Tree := (.leaf [o17x2056,o17x5925])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0158 : Tree := (.split [o17x1966, o17x1703, o17x2135,
    o17x5819, o17x2087, o17x1683,
   o17x5821] q17x9f5_part_0154 q17x9f5_part_0155 q17x9f5_part_0156 q17x9f5_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0159 : Tree := (.leaf [o17x5511, o17x1662,
   o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0160 : Tree := (.leaf [o17x5511,o17x1662,o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0161 : Tree := (.leaf [o17x1539,o17x1683])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0162 : Tree := (.leaf [o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0163 : Tree := (.split [o17x1665, o17x2135, o17x5819,
    o17x1714, o17x2056, o17x5925] q17x9f5_part_0159 q17x9f5_part_0160 q17x9f5_part_0161
    q17x9f5_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0164 : Tree := (.leaf [o17x2135,
   o17x2179, o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0165 : Tree := (.leaf [o17x2135,o17x2056,o17x5925,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0166 : Tree := (.leaf [o17x1918,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0167 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0168 : Tree := (.split [o17x1966, o17x5750, o17x5709,
    o17x2087, o17x2156, o17x1683, o17x5721] q17x9f5_part_0164 q17x9f5_part_0165 q17x9f5_part_0166
    q17x9f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0169 : Tree := (.leaf [o17x1966,o17x5819,o17x5721])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0170 : Tree := (.leaf [o17x2063,o17x1665,o17x1714])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0171 : Tree := (.leaf [o17x1918,o17x2156])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0172 : Tree := (.leaf [o17x1918,o17x2063,o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0173 : Tree := (.split [o17x1934,o17x2135,o17x5709,o17x2056]
    q17x9f5_part_0169 q17x9f5_part_0170 q17x9f5_part_0171 q17x9f5_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0174 : Tree := (.split [o17x5662, o17x1590, o17x2098,
    o17x2099, o17x5745, o17x5634,
   o17x5656, o17x5747, o17x5635, o17x5920, o17x5825, o17x5832, o17x1837, o17x1842, o17x2244,
   o17x5668, o17x1898, o17x1778, o17x5660, o17x5608, o17x5935, o17x2148, o17x1809, o17x5936,
   o17x5669, o17x1731] q17x9f5_part_0158 q17x9f5_part_0163 q17x9f5_part_0168 q17x9f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0175 : Tree := (.leaf [o17x1851])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0176 : Tree := (.leaf [o17x1851])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0177 : Tree := (.leaf [o17x2099])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0179 : Tree := (.split [o17x1590, o17x2260,
   o17x5634, o17x1686, o17x5656, o17x1662, o17x1701] q17x9f5_part_0175 q17x9f5_part_0176
    q17x9f5_part_0177 q17x9f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0180 : Tree := (.leaf [o17x5634])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0181 : Tree := (.leaf [o17x1802,o17x5572])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0182 : Tree := (.leaf [o17x5634])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0183 : Tree := (.leaf [o17x5769])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0184 : Tree := (.split
    [o17x1590,o17x1754,o17x5568,o17x5645,o17x5656,o17x1662,o17x5612] q17x9f5_part_0180
    q17x9f5_part_0181 q17x9f5_part_0182 q17x9f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0185 : Tree := (.leaf [o17x2260, o17x2099])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0186 : Tree := (.leaf [o17x2260,o17x1767,o17x5751])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0187 : Tree := (.leaf [o17x1918,o17x2098,o17x2099])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0188 : Tree := (.leaf [o17x2260,o17x1767,o17x5751])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0189 : Tree := (.split [o17x1590, o17x1934, o17x5759,
    o17x5634, o17x5656, o17x1702, o17x2135, o17x5774] q17x9f5_part_0185 q17x9f5_part_0186
    q17x9f5_part_0187 q17x9f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0190 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0191 : Tree := (.leaf [o17x1774,o17x5746])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0192 : Tree := (.leaf [o17x5746,o17x2330])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0193 : Tree := (.leaf [o17x2330,o17x1965])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0194 : Tree := (.split [o17x2260, o17x1934, o17x5759,
    o17x1767, o17x5612, o17x5769, o17x2038, o17x2222,
   o17x5774, o17x5663] q17x9f5_part_0190 q17x9f5_part_0191 q17x9f5_part_0192 q17x9f5_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0195 : Tree := (.split [o17x5662, o17x5745, o17x2063,
    o17x5918, o17x5599, o17x1818, o17x5635, o17x5920,
   o17x5825, o17x5832, o17x1665, o17x1837, o17x5780, o17x2242, o17x1755, o17x5646, o17x1743,
   o17x1898, o17x5726, o17x5660, o17x1714, o17x2257, o17x5647, o17x2056, o17x2167, o17x5891,
   o17x5925, o17x5644, o17x5937, o17x5582, o17x5669, o17x2178] q17x9f5_part_0179 q17x9f5_part_0184
    q17x9f5_part_0189 q17x9f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0196 : Tree := (.leaf [o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0198 : Tree := (.leaf [o17x2179,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0200 : Tree := (.split [o17x5662,
   o17x1590, o17x2156] q17x9f5_part_0196 q17x9f5_part_0197 q17x9f5_part_0198 q17x9f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0205 : Tree := (.split [o17x5662,o17x2063,o17x5832]
    q17x9f5_part_0201 q17x9f5_part_0202 q17x9f5_part_0203 q17x9f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0206 : Tree := (.leaf [o17x5662,o17x1590,o17x2179,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0207 : Tree := (.leaf [o17x1590,o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0208 : Tree := (.leaf [o17x1590,o17x2179,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0209 : Tree := (.leaf [o17x2063])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0210 : Tree := (.split [o17x1837,o17x2163,o17x2061,o17x5754]
    q17x9f5_part_0206 q17x9f5_part_0207 q17x9f5_part_0208 q17x9f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0211 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0212 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0213 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0214 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0215 : Tree := (.split
    [o17x2327,o17x2063,o17x2050,o17x5754,o17x5582] q17x9f5_part_0211 q17x9f5_part_0212
    q17x9f5_part_0213 q17x9f5_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0216 : Tree := (.split [o17x1918, o17x2098, o17x2099,
    o17x5745, o17x5746, o17x5759, o17x5634, o17x5656,
   o17x5635, o17x2049, o17x1922, o17x1966, o17x5642, o17x5780, o17x5545, o17x1898, o17x1778,
   o17x5751, o17x5728, o17x1806, o17x2058, o17x5783, o17x2148, o17x5757, o17x1948, o17x1809,
   o17x2087, o17x1931, o17x1760, o17x5742, o17x5936, o17x5669, o17x1815] q17x9f5_part_0200
    q17x9f5_part_0205 q17x9f5_part_0210 q17x9f5_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0217 : Tree := (.leaf [o17x2098, o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0218 : Tree := (.leaf [o17x2260])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0219 : Tree := (.leaf [o17x2098,o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0220 : Tree := (.leaf [o17x2260])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0221 : Tree := (.split [o17x5745, o17x5746, o17x5599,
    o17x5642, o17x5780, o17x5646, o17x5750, o17x5939,
   o17x5783, o17x5742, o17x5669] q17x9f5_part_0217 q17x9f5_part_0218 q17x9f5_part_0219
    q17x9f5_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0222 : Tree := (.leaf [o17x1665, o17x5780, o17x2337,
    o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0223 : Tree := (.leaf [o17x1665,o17x5780,o17x2337,o17x1965])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0224 : Tree := (.leaf [o17x5746,o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0225 : Tree := (.leaf [o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0226 : Tree := (.split [o17x2260, o17x5745, o17x1767,
    o17x5599, o17x5612, o17x1896, o17x5939, o17x5644] q17x9f5_part_0222 q17x9f5_part_0223
    q17x9f5_part_0224 q17x9f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0227 : Tree := (.leaf [o17x5783, o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0228 : Tree := (.leaf [o17x2260,o17x5783])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0229 : Tree := (.leaf [o17x1882,o17x5783])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0230 : Tree := (.leaf [o17x1754,o17x1959])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0231 : Tree := (.split [o17x2098, o17x2099, o17x5745,
    o17x5746, o17x5642, o17x5780, o17x5750, o17x1956,
   o17x5742] q17x9f5_part_0227 q17x9f5_part_0228 q17x9f5_part_0229 q17x9f5_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0232 : Tree := (.leaf [o17x5746,o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0233 : Tree := (.leaf [o17x1882,o17x2007])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0234 : Tree := (.leaf [o17x5746,o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0235 : Tree := (.leaf [o17x5746,o17x1882,o17x2007])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0236 : Tree := (.split
    [o17x1754,o17x1767,o17x2019,o17x5612,o17x2051,o17x5750] q17x9f5_part_0232 q17x9f5_part_0233
    q17x9f5_part_0234 q17x9f5_part_0235)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0237 : Tree := (.split [o17x5662, o17x1918, o17x2063,
    o17x5759, o17x5918, o17x1818, o17x5635, o17x5832,
   o17x1966, o17x5769, o17x1702, o17x2038, o17x5938, o17x5636, o17x1900, o17x5740, o17x1758,
   o17x5637, o17x5751, o17x2052, o17x2257, o17x5774, o17x1911, o17x5776, o17x5582, o17x1815]
    q17x9f5_part_0221 q17x9f5_part_0226 q17x9f5_part_0231 q17x9f5_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0238 : Tree := (.split [o17x5758, o17x5764, o17x5784,
    o17x5748, o17x1718, o17x5617, o17x5781, o17x5771,
   o17x1803, o17x5931, o17x5710, o17x5782, o17x5932, o17x2263, o17x5773, o17x2325, o17x5665,
   o17x5933, o17x5666, o17x5775, o17x5934, o17x2088, o17x5658, o17x2089, o17x5763, o17x5650,
   o17x2326, o17x2093, o17x1929, o17x5655, o17x5737, o17x5828, o17x5778, o17x5923, o17x2183,
   o17x5831, o17x2170] q17x9f5_part_0174 q17x9f5_part_0195 q17x9f5_part_0216 q17x9f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0239 : Tree := (.leaf [o17x1590, o17x1662,
   o17x5652, o17x1778, o17x1929, o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0240 : Tree := (.leaf [o17x5746,o17x5652,o17x1778,o17x1616])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0241 : Tree := (.leaf
    [o17x5746,o17x5769,o17x5774,o17x1929,o17x5655,o17x5941])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0242 : Tree := (.leaf [o17x5737,o17x1965])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0243 : Tree := (.split [o17x1774, o17x5635, o17x1786,
    o17x1837, o17x5660, o17x1784, o17x2307,
   o17x5763, o17x2326, o17x5644, o17x1682, o17x5669, o17x5923] q17x9f5_part_0239 q17x9f5_part_0240
    q17x9f5_part_0241 q17x9f5_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0244 : Tree := (.leaf [o17x5853, o17x5635, o17x5652,
    o17x1837, o17x5763,
   o17x5604, o17x5923])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0245 : Tree := (.leaf [o17x1710,o17x5853,o17x5652,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0246 : Tree := (.leaf [o17x5853,o17x5635,o17x1837,o17x5923])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0247 : Tree := (.leaf [o17x1710,o17x5853,o17x2114])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0248 : Tree := (.split [o17x1754, o17x1774, o17x1786,
    o17x5769, o17x1689, o17x5659, o17x2105, o17x2065,
   o17x5942, o17x1784, o17x2059] q17x9f5_part_0244 q17x9f5_part_0245 q17x9f5_part_0246
    q17x9f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0249 : Tree := (.leaf [o17x1774, o17x5763, o17x1682,
   o17x5669, o17x5655])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0250 : Tree := (.leaf [o17x1774,o17x5763,o17x1682,o17x2228])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0251 : Tree := (.leaf [o17x1918,o17x5759,o17x5943,o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0252 : Tree := (.leaf [o17x1918,o17x5759,o17x5718])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0253 : Tree := (.split [o17x1754, o17x5635, o17x1786,
    o17x1966, o17x5769, o17x5751, o17x5774, o17x5644,
   o17x5737, o17x1965, o17x5923, o17x5941, o17x2170] q17x9f5_part_0249 q17x9f5_part_0250
    q17x9f5_part_0251 q17x9f5_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0254 : Tree := (.leaf [o17x5635, o17x2170])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0255 : Tree := (.leaf [o17x5881,o17x2114,o17x2307,o17x2170])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0256 : Tree := (.leaf [o17x1962,o17x2005,o17x5718,o17x2170])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0257 : Tree := (.leaf
    [o17x1962,o17x2005,o17x5718,o17x5897,o17x2170])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0258 : Tree := (.split [o17x1754, o17x1774, o17x5853,
    o17x1786, o17x5769, o17x2105, o17x5751, o17x2065,
   o17x2252, o17x1784, o17x2059, o17x2228, o17x5923] q17x9f5_part_0254 q17x9f5_part_0255
    q17x9f5_part_0256 q17x9f5_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0259 : Tree := (.split [o17x5599, o17x5920, o17x5825,
    o17x1718, o17x5617, o17x1665,
   o17x5646, o17x1764, o17x2257, o17x5671, o17x5572, o17x5869, o17x2337, o17x5582, o17x5828,
   o17x2183] q17x9f5_part_0243 q17x9f5_part_0248 q17x9f5_part_0253 q17x9f5_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0260 : Tree := (.leaf [o17x5539,
   o17x5652])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0261 : Tree := (.leaf [o17x5539,o17x5652])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0262 : Tree := (.leaf [o17x1762,o17x5897])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0263 : Tree := (.leaf [o17x1762,o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0264 : Tree := (.split [o17x5883] q17x9f5_part_0260
    q17x9f5_part_0261 q17x9f5_part_0262 q17x9f5_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0265 : Tree := (.leaf [o17x5539,o17x1627,o17x5883])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0266 : Tree := (.leaf [o17x5883])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0267 : Tree := (.leaf [o17x1962])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0268 : Tree := (.leaf [o17x1962])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0269 : Tree := (.leaf [o17x1962])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0270 : Tree := (.split [o17x1762,o17x5897] q17x9f5_part_0266
    q17x9f5_part_0267 q17x9f5_part_0268 q17x9f5_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0271 : Tree := (.leaf [o17x1762,o17x5883,o17x5897])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0272 : Tree := (.split [o17x1754, o17x1710, o17x1774,
    o17x5853, o17x5920, o17x1786, o17x5881, o17x5627,
   o17x5769, o17x2114, o17x5646, o17x1689, o17x1764, o17x2105, o17x5751, o17x2065, o17x5842,
   o17x5574, o17x5604, o17x2059, o17x5582, o17x2228] q17x9f5_part_0264 q17x9f5_part_0265
    q17x9f5_part_0270 q17x9f5_part_0271)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0273 : Tree := (.leaf [o17x5635, o17x5920, o17x1665,
    o17x1896, o17x5763, o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0274 : Tree := (.leaf
    [o17x5635,o17x5920,o17x1665,o17x2093,o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0275 : Tree := (.leaf
    [o17x2019,o17x5635,o17x1896,o17x2007,o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0276 : Tree := (.leaf
    [o17x2019,o17x1764,o17x1896,o17x2007,o17x2093])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0277 : Tree := (.split [o17x1918, o17x5646, o17x5737,
    o17x1965] q17x9f5_part_0273 q17x9f5_part_0274 q17x9f5_part_0275 q17x9f5_part_0276)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0278 : Tree := (.leaf [o17x1918, o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0279 : Tree := (.leaf [o17x5881,o17x1665,o17x5574])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0280 : Tree := (.leaf [o17x1918,o17x5881,o17x1896,o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0281 : Tree := (.leaf [o17x1918,o17x5881,o17x2307])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0282 : Tree := (.split [o17x2114, o17x1939, o17x2269,
    o17x5646, o17x1764, o17x5572, o17x1959, o17x5897,
   o17x2059] q17x9f5_part_0278 q17x9f5_part_0279 q17x9f5_part_0280 q17x9f5_part_0281)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0283 : Tree := (.leaf [o17x1882,
   o17x5635])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0284 : Tree := (.leaf [o17x1882])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0285 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0286 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0287 : Tree := (.split [o17x1918, o17x2019, o17x1896,
    o17x2007, o17x2093, o17x5737, o17x1815] q17x9f5_part_0283 q17x9f5_part_0284 q17x9f5_part_0285
    q17x9f5_part_0286)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0288 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0289 : Tree := (.split [o17x1754, o17x5759, o17x5599,
    o17x1786, o17x5825, o17x5617, o17x1966, o17x5769,
   o17x2320, o17x1962, o17x5751, o17x5660, o17x2005, o17x2065, o17x5774, o17x5718, o17x2337,
   o17x5582, o17x5828, o17x2183, o17x2170] q17x9f5_part_0277 q17x9f5_part_0282 q17x9f5_part_0287
    q17x9f5_part_0288)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0290 : Tree := (.leaf [o17x5825, o17x1665, o17x5574])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0291 : Tree := (.leaf [o17x1710,o17x1774])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0292 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0293 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0294 : Tree := (.split [o17x5887, o17x5671] q17x9f5_part_0290
    q17x9f5_part_0291 q17x9f5_part_0292 q17x9f5_part_0293)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0295 : Tree := (.leaf
    [o17x1710,o17x5887,o17x5883,o17x5574,o17x2228])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0296 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0297 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0298 : Tree := (.split [o17x1754, o17x5759, o17x5599,
    o17x2019, o17x5853, o17x1762, o17x1786, o17x5881,
   o17x5769, o17x1939, o17x5854, o17x1962, o17x2105, o17x5751, o17x2005, o17x5842, o17x5572,
   o17x5896, o17x2056, o17x2307, o17x5718, o17x5897, o17x2059, o17x5620, o17x5828] q17x9f5_part_0294
    q17x9f5_part_0295 q17x9f5_part_0296 q17x9f5_part_0297)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0299 : Tree := (.split [o17x5662, o17x2260, o17x2063,
    o17x5918, o17x1767, o17x1686, o17x5784, o17x2050,
   o17x5612, o17x2051, o17x1702, o17x5749, o17x2038, o17x1954, o17x5726, o17x2222, o17x2237,
   o17x5588, o17x1720, o17x2263, o17x1765, o17x2334, o17x2330, o17x1747, o17x5650, o17x5937,
   o17x5766, o17x5940] q17x9f5_part_0259 q17x9f5_part_0272 q17x9f5_part_0289 q17x9f5_part_0298)
/-- Generated certificate helper. -/
noncomputable def q17x9f5_part_0300 : Tree := (.split [] q17x9f5_part_0076 q17x9f5_part_0153
    q17x9f5_part_0238 q17x9f5_part_0299)

/-- Generated certificate tree. -/
noncomputable def q17x9f5 : Tree := q17x9f5_part_0300
theorem okq17x9f5 : (covered 17 dirs17 (4, 1, 2) (0, 0, -1) (1, 1, 0) q17x9f5 |||
  (sunMask% [
      "8z415/18z28/1z191/101080108z22/90000001z235/88z36/4z37/2z36/41004z18/8z15/3a02",
      "z13/1010040002z12/401z18/2z49/420202z17/1z14/2121002z15/108000001z152/1z57/2z1",
      "1/1z14/420202200404z11/1z112/4z10/2z15/41z20/1z38/8z455/1z287/1080000041z11/8z",
      "28/1z235/24000002z191/101880108z21/881z12/8z228/8z37/4z62/4z12/144z17/88000408",
      "z26/8z10/4z27/10040000002000000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
