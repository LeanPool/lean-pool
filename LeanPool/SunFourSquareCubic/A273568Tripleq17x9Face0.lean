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


/-- Subdivision tree `q17x9f0` for the tripleq17x9face0 case. -/
noncomputable def q17x9f0_part_0000 : Tree := (.leaf [o17x5531, o17x1567, o17x1568,
    o17x1602, o17x1570,
    o17x5532, o17x5533, o17x5534, o17x5535, o17x1572, o17x5536, o17x5537, o17x5538])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0001 : Tree := (.leaf [o17x5531, o17x1570, o17x5538])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0002 : Tree := (.leaf [o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0003 : Tree := (.leaf [o17x5549])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0004 : Tree := (.leaf [o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0005 : Tree := (.leaf [o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0006 : Tree := (.split
    [o17x1570,o17x1627,o17x5545,o17x5546,o17x5547] q17x9f0_part_0002 q17x9f0_part_0003
    q17x9f0_part_0004 q17x9f0_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0007 : Tree := (.leaf [o17x5531,o17x5538])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0009 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0010 : Tree := (.leaf [o17x5551])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0011 : Tree := (.split
    [o17x1570,o17x1627,o17x5537,o17x5545,o17x5548,o17x5550] q17x9f0_part_0007 q17x9f0_part_0008
    q17x9f0_part_0009 q17x9f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0012 : Tree := (.leaf [o17x5553, o17x1575, o17x5554,
   o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0013 : Tree := (.leaf [o17x5546,o17x1634,o17x1676])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0014 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0015 : Tree := (.leaf [o17x2267,o17x1575,o17x5554])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0016 : Tree := (.split [o17x1627, o17x5548, o17x5547,
    o17x5552, o17x1857] q17x9f0_part_0012 q17x9f0_part_0013 q17x9f0_part_0014 q17x9f0_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0017 : Tree := (.split [o17x1567, o17x5539, o17x5540,
    o17x5541, o17x1602, o17x5532, o17x5534, o17x1604,
   o17x1607, o17x1572, o17x5536, o17x5542, o17x1689, o17x1796, o17x1579, o17x1612, o17x5543,
   o17x5544] q17x9f0_part_0001 q17x9f0_part_0006 q17x9f0_part_0011 q17x9f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0018 : Tree := (.leaf [o17x1590, o17x1568, o17x5532])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0019 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0020 : Tree := (.leaf [o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0021 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0022 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0023 : Tree := (.split [o17x5532,o17x1572] q17x9f0_part_0019
    q17x9f0_part_0020 q17x9f0_part_0021 q17x9f0_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0024 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0025 : Tree := (.leaf [o17x2327])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0026 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0027 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0028 : Tree := (.split [o17x5533,o17x1658,o17x5560]
    q17x9f0_part_0024 q17x9f0_part_0025 q17x9f0_part_0026 q17x9f0_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0029 : Tree := (.leaf [o17x5539,o17x5532,o17x1572])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0030 : Tree := (.split [o17x5531, o17x1567, o17x1602,
    o17x1570, o17x5555, o17x5535, o17x5556, o17x5553,
   o17x5537, o17x5538, o17x5557, o17x5558, o17x1644, o17x1645, o17x1679, o17x5544, o17x5559]
    q17x9f0_part_0018 q17x9f0_part_0023 q17x9f0_part_0028 q17x9f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0031 : Tree := (.leaf [o17x5531, o17x5553])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0032 : Tree := (.leaf [o17x5531,o17x5553])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0033 : Tree := (.leaf [o17x1689,o17x2159,o17x5564])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0034 : Tree := (.leaf [o17x5553,o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0035 : Tree := (.leaf [o17x5553])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0036 : Tree := (.split [o17x2267,o17x5563,o17x5548,o17x5544]
    q17x9f0_part_0032 q17x9f0_part_0033 q17x9f0_part_0034 q17x9f0_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0037 : Tree := (.leaf [o17x5531,o17x5553])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0038 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0039 : Tree := (.leaf [o17x5548,o17x5544])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0040 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0041 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0042 : Tree := (.split [o17x5553,o17x5565,o17x2267]
    q17x9f0_part_0038 q17x9f0_part_0039 q17x9f0_part_0040 q17x9f0_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0043 : Tree := (.split [o17x1567, o17x5539, o17x5540,
    o17x5541, o17x1602, o17x5532, o17x5534, o17x1607,
   o17x1572, o17x5536, o17x5537, o17x1622, o17x1575, o17x5561, o17x5554, o17x5562, o17x1579,
   o17x5543, o17x5551, o17x1857] q17x9f0_part_0031 q17x9f0_part_0036 q17x9f0_part_0037
    q17x9f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0044 : Tree := (.split [o17x5511, o17x5512, o17x1538,
    o17x5513, o17x1540, o17x5514, o17x5515,
    o17x5516, o17x5517, o17x1542, o17x5518, o17x1544, o17x1546, o17x1547, o17x1548, o17x1692,
    o17x1554, o17x5519, o17x5520, o17x1693, o17x5521, o17x1556, o17x1557, o17x1558, o17x5522,
    o17x5523, o17x1734, o17x5524, o17x5525, o17x1560, o17x5526, o17x5527, o17x5528, o17x1706,
    o17x5529, o17x1873, o17x5530] q17x9f0_part_0000 q17x9f0_part_0017 q17x9f0_part_0030
    q17x9f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0045 : Tree := (.leaf [o17x1570, o17x1796, o17x5528])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0046 : Tree := (.leaf [o17x1710,o17x1711,o17x5600])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0047 : Tree := (.leaf [o17x1710,o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0048 : Tree := (.leaf [o17x1710,o17x5601,o17x1874])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0049 : Tree := (.split [o17x5512, o17x5599, o17x1638,
   o17x1703, o17x1544, o17x1547, o17x5563, o17x1704, o17x1732, o17x2151, o17x1830, o17x1705,
   o17x5525, o17x1706] q17x9f0_part_0045 q17x9f0_part_0046 q17x9f0_part_0047 q17x9f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0050 : Tree := (.leaf [o17x5525])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0051 : Tree := (.leaf [o17x2260,o17x1723,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0052 : Tree := (.leaf [o17x2260,o17x1723,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0053 : Tree := (.leaf [o17x5605])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0054 : Tree := (.split [o17x1710, o17x1711, o17x5599,
    o17x5602, o17x5601, o17x1718, o17x5516, o17x2233,
   o17x1743, o17x1721, o17x2158, o17x5600, o17x5603] q17x9f0_part_0050 q17x9f0_part_0051
    q17x9f0_part_0052 q17x9f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0055 : Tree := (.leaf [o17x5513,
   o17x1544, o17x1547, o17x5607, o17x1706])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0056 : Tree := (.leaf [o17x5602,o17x2158,o17x2261,o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0057 : Tree := (.leaf [o17x5513,o17x1547,o17x2158,o17x1706])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0058 : Tree := (.leaf
    [o17x5602,o17x5601,o17x1544,o17x1547,o17x1705])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0059 : Tree := (.split [o17x1710, o17x1570, o17x5599,
    o17x1703, o17x5606, o17x1704, o17x5525] q17x9f0_part_0055 q17x9f0_part_0056 q17x9f0_part_0057
    q17x9f0_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0060 : Tree := (.leaf [o17x5512, o17x5609, o17x1547,
    o17x1732, o17x1874])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0061 : Tree := (.leaf [o17x2233,o17x1874,o17x1726])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0062 : Tree := (.leaf [o17x1705,o17x5600,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0063 : Tree := (.leaf [o17x1737,o17x1732,o17x1874,o17x5611])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0064 : Tree := (.split [o17x1710, o17x1711, o17x5602,
    o17x5601, o17x5605, o17x1743, o17x5608, o17x2151,
   o17x1721, o17x5525, o17x1706] q17x9f0_part_0060 q17x9f0_part_0061 q17x9f0_part_0062
    q17x9f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0065 : Tree := (.split [o17x1568, o17x5541, o17x5511,
    o17x1538, o17x1686,
   o17x5532, o17x5534, o17x5585, o17x1627, o17x1629, o17x1689, o17x5586, o17x5587, o17x1691,
   o17x1692, o17x5588, o17x5589, o17x5590, o17x5558, o17x5591, o17x5592, o17x5593, o17x5594,
   o17x5544, o17x5595, o17x5596, o17x5597, o17x5598] q17x9f0_part_0049 q17x9f0_part_0054
    q17x9f0_part_0059 q17x9f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0066 : Tree := (.leaf [o17x5541, o17x5532, o17x5602,
    o17x5556,
   o17x2158, o17x5616])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0067 : Tree := (.leaf
    [o17x1754,o17x5541,o17x1774,o17x5602,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0068 : Tree := (.leaf [o17x5541,o17x5602])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0069 : Tree := (.leaf [o17x5602,o17x5616])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0070 : Tree := (.leaf [o17x5617])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0071 : Tree := (.leaf [o17x5541,o17x5602,o17x5616])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0072 : Tree := (.split [o17x1754,o17x1774,o17x5556]
    q17x9f0_part_0068 q17x9f0_part_0069 q17x9f0_part_0070 q17x9f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0073 : Tree := (.leaf
    [o17x5541,o17x5532,o17x5602,o17x5556,o17x5618,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0074 : Tree := (.split [o17x1710, o17x5539, o17x2260,
    o17x5511, o17x1538, o17x1711, o17x1686, o17x5599,
   o17x1723, o17x1717, o17x5601, o17x1718, o17x5565, o17x5516, o17x5612, o17x5518, o17x1702,
   o17x5606, o17x5613, o17x1743, o17x1714, o17x1704, o17x1721, o17x5614, o17x5594, o17x5600,
   o17x5603, o17x1593, o17x5604, o17x5615] q17x9f0_part_0066 q17x9f0_part_0067 q17x9f0_part_0072
    q17x9f0_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0075 : Tree := (.leaf [o17x5541, o17x1692])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0076 : Tree := (.leaf [o17x1723,o17x5612,o17x5620])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0077 : Tree := (.leaf [o17x1590,o17x1723,o17x2233])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0078 : Tree := (.leaf [o17x5541,o17x2233])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0079 : Tree := (.split [o17x1754, o17x1538,
   o17x5534, o17x1703, o17x5606, o17x5558, o17x1731] q17x9f0_part_0075 q17x9f0_part_0076
    q17x9f0_part_0077 q17x9f0_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0080 : Tree := (.leaf [o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0081 : Tree := (.leaf [o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0082 : Tree := (.leaf [o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0084 : Tree := (.split [o17x1754, o17x1538, o17x1723,
    o17x5617, o17x5612, o17x5606, o17x5614, o17x5620] q17x9f0_part_0080 q17x9f0_part_0081
    q17x9f0_part_0082 q17x9f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0085 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0086 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0087 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0089 : Tree := (.split [o17x1754, o17x1774, o17x5534,
    o17x1539, o17x1723, o17x5612, o17x5621, o17x2318,
   o17x5614, o17x5620] q17x9f0_part_0085 q17x9f0_part_0086 q17x9f0_part_0087 q17x9f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0090 : Tree := (.leaf [o17x5601])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0091 : Tree := (.leaf [o17x5601])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0092 : Tree := (.leaf [o17x5620])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0093 : Tree := (.leaf [o17x5601])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0094 : Tree := (.split [o17x2260, o17x5541, o17x1538,
    o17x5534, o17x1723, o17x2233, o17x5606, o17x5592] q17x9f0_part_0090 q17x9f0_part_0091
    q17x9f0_part_0092 q17x9f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0095 : Tree := (.split [o17x1710, o17x5539, o17x5511,
    o17x1711, o17x1686, o17x5599, o17x1717, o17x5556,
   o17x1718, o17x5565, o17x1702, o17x5619, o17x1795, o17x1591, o17x5613, o17x1690, o17x5588,
   o17x5560, o17x1704, o17x1772, o17x1773, o17x1695, o17x2158, o17x5594, o17x5600, o17x5603,
   o17x1826, o17x5610, o17x1593, o17x5604, o17x5615, o17x5598] q17x9f0_part_0079 q17x9f0_part_0084
    q17x9f0_part_0089 q17x9f0_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0096 : Tree := (.leaf [o17x5534, o17x1737, o17x1706])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0097 : Tree := (.leaf [o17x5556,o17x1718,o17x1737,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0098 : Tree := (.leaf [o17x5534,o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0099 : Tree := (.leaf [o17x1718,o17x1737,o17x1787,o17x5623])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0100 : Tree := (.split [o17x5511, o17x5585, o17x2133,
    o17x1874] q17x9f0_part_0096 q17x9f0_part_0097 q17x9f0_part_0098 q17x9f0_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0101 : Tree := (.leaf [o17x2260, o17x5511, o17x5556])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0102 : Tree := (.leaf
    [o17x2260,o17x5511,o17x1723,o17x5556,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0103 : Tree := (.leaf
    [o17x2260,o17x5511,o17x1723,o17x5556,o17x5600])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0104 : Tree := (.leaf [o17x1792,o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0105 : Tree := (.split [o17x2019, o17x1718, o17x2133,
    o17x1704, o17x1874, o17x5610, o17x5604, o17x5624,
   o17x1870] q17x9f0_part_0101 q17x9f0_part_0102 q17x9f0_part_0103 q17x9f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0106 : Tree := (.leaf [o17x2260,o17x5600])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0107 : Tree := (.leaf
    [o17x2260,o17x1723,o17x2133,o17x5600,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0108 : Tree := (.leaf
    [o17x2260,o17x1723,o17x2158,o17x5600,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0109 : Tree := (.leaf [o17x2260,o17x1786,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0110 : Tree := (.split
    [o17x5511,o17x5599,o17x5556,o17x1718,o17x5610] q17x9f0_part_0106 q17x9f0_part_0107
    q17x9f0_part_0108 q17x9f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0111 : Tree := (.leaf [o17x1787, o17x5558])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0112 : Tree := (.leaf [o17x1792,o17x1787])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0113 : Tree := (.leaf [o17x5511,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0114 : Tree := (.leaf [o17x1792,o17x1862,o17x1787,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0115 : Tree := (.split [o17x2019, o17x1718, o17x1737,
    o17x2133, o17x1874, o17x5623, o17x5625, o17x1870] q17x9f0_part_0111 q17x9f0_part_0112
    q17x9f0_part_0113 q17x9f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0116 : Tree := (.split [o17x1710, o17x5539, o17x5541,
    o17x1774, o17x1538, o17x1711, o17x1686, o17x5532,
   o17x5602, o17x5601, o17x5565, o17x2233, o17x5606, o17x5605, o17x1546, o17x5613, o17x1743,
   o17x5563, o17x5586, o17x1692, o17x1714, o17x5608, o17x5622, o17x1726, o17x5590, o17x1721,
   o17x5544, o17x1785, o17x5598] q17x9f0_part_0100 q17x9f0_part_0105 q17x9f0_part_0110
    q17x9f0_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0117 : Tree := (.split [o17x5566, o17x1602, o17x5567,
    o17x5568, o17x1662, o17x1604, o17x1665, o17x5542,
   o17x1626, o17x5569, o17x1549, o17x1630, o17x1672, o17x1673, o17x5570, o17x5549, o17x5571,
   o17x5572, o17x5573, o17x5574, o17x5575, o17x1675, o17x1676, o17x1558, o17x1645, o17x1678,
   o17x2157, o17x5576, o17x5552, o17x5577, o17x5578, o17x5579, o17x5580, o17x5581, o17x1682,
   o17x5582, o17x5583, o17x5584] q17x9f0_part_0065 q17x9f0_part_0074 q17x9f0_part_0095
    q17x9f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0118 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0119 : Tree := (.leaf [o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0120 : Tree := (.leaf [o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0121 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0122 : Tree := (.split [o17x5531, o17x2327, o17x5641,
    o17x5553, o17x5518, o17x5642, o17x2151,
   o17x5643, o17x2138] q17x9f0_part_0118 q17x9f0_part_0119 q17x9f0_part_0120 q17x9f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0123 : Tree := (.leaf [o17x5531, o17x2327, o17x5642,
    o17x5622, o17x5649])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0124 : Tree := (.leaf
    [o17x2327,o17x1711,o17x5642,o17x1778,o17x5588,o17x1827])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0125 : Tree := (.leaf
    [o17x5531,o17x2327,o17x5642,o17x1836,o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0126 : Tree := (.leaf
    [o17x5642,o17x1626,o17x5548,o17x5622,o17x5521,o17x5649])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0127 : Tree := (.split [o17x5645, o17x1627, o17x1841,
    o17x5646, o17x5647, o17x5648, o17x1588, o17x5644,
   o17x5598] q17x9f0_part_0123 q17x9f0_part_0124 q17x9f0_part_0125 q17x9f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0128 : Tree := (.leaf [o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0129 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0130 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0131 : Tree := (.leaf [o17x5645])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0132 : Tree := (.split [o17x5531, o17x2327, o17x5641,
    o17x5553, o17x1841, o17x5642, o17x2151, o17x5650] q17x9f0_part_0128 q17x9f0_part_0129
    q17x9f0_part_0130 q17x9f0_part_0131)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0133 : Tree := (.leaf [o17x5518, o17x1544,
   o17x5538, o17x5643])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0134 : Tree := (.leaf [o17x5645,o17x5648,o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0135 : Tree := (.leaf [o17x2327,o17x1841,o17x5518,o17x5643])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0136 : Tree := (.leaf
    [o17x5532,o17x1572,o17x1544,o17x5538,o17x5643,o17x5651])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0137 : Tree := (.split [o17x5531, o17x5641, o17x5622,
    o17x5649, o17x5525, o17x5528] q17x9f0_part_0133 q17x9f0_part_0134 q17x9f0_part_0135
    q17x9f0_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0138 : Tree := (.split [o17x5511, o17x5512, o17x1538,
    o17x5634, o17x5513, o17x5635, o17x5555, o17x5537, o17x5516,
   o17x1542, o17x5545, o17x5619, o17x5557, o17x2135, o17x5621, o17x5636, o17x1805, o17x5637,
   o17x5560, o17x1612, o17x1614, o17x1851, o17x5550, o17x1643, o17x1558, o17x1645, o17x1617,
   o17x1679, o17x5638, o17x1560, o17x5639, o17x1809, o17x1706, o17x5640, o17x1810, o17x5596,
   o17x1873] q17x9f0_part_0122 q17x9f0_part_0127 q17x9f0_part_0132 q17x9f0_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0139 : Tree := (.leaf [o17x1538, o17x5646, o17x1805,
    o17x1808])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0140 : Tree := (.leaf
    [o17x1590,o17x5659,o17x1805,o17x5660,o17x2157,o17x1747])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0141 : Tree := (.leaf
    [o17x1590,o17x5659,o17x1836,o17x1805,o17x5660,o17x1808,o17x1747])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0142 : Tree := (.leaf [o17x5566,o17x1538,o17x2157,o17x1747])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0143 : Tree := (.split [o17x5656, o17x5635,
   o17x5657, o17x5542, o17x5587, o17x1851, o17x1831, o17x1645, o17x1679, o17x5525, o17x5658,
   o17x5640, o17x5596] q17x9f0_part_0139 q17x9f0_part_0140 q17x9f0_part_0141 q17x9f0_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0144 : Tree := (.leaf [o17x1831, o17x1645, o17x5596])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0145 : Tree := (.leaf [o17x5539,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0146 : Tree := (.leaf [o17x2048,o17x1837,o17x1743,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0147 : Tree := (.leaf [o17x5539,o17x2233])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0148 : Tree := (.split [o17x1590, o17x1754, o17x5568,
    o17x5656, o17x1718, o17x5659, o17x5660, o17x5572,
   o17x2157, o17x5658, o17x1624, o17x1747] q17x9f0_part_0144 q17x9f0_part_0145 q17x9f0_part_0146
    q17x9f0_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0149 : Tree := (.leaf [o17x1837, o17x5661, o17x1808])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0150 : Tree := (.leaf [o17x5568,o17x1837,o17x1743,o17x1624])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0151 : Tree := (.leaf [o17x5662,o17x1837,o17x1574,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0152 : Tree := (.leaf [o17x5568,o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0153 : Tree := (.split [o17x1590, o17x1754, o17x5656,
    o17x5659, o17x1836, o17x1805, o17x5660, o17x1831,
   o17x1645, o17x5658, o17x1747] q17x9f0_part_0149 q17x9f0_part_0150 q17x9f0_part_0151
    q17x9f0_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0154 : Tree := (.leaf [o17x1538, o17x5656, o17x5657,
   o17x1630, o17x1851])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0155 : Tree := (.leaf
    [o17x1590,o17x1754,o17x1710,o17x5567,o17x1718,o17x1678])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0156 : Tree := (.leaf
    [o17x1590,o17x1754,o17x5656,o17x5659,o17x5660,o17x5658,o17x1624])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0157 : Tree := (.leaf [o17x1710,o17x5567,o17x1692,o17x5663])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0158 : Tree := (.split [o17x5566, o17x5568, o17x5542,
    o17x1547, o17x5587, o17x1831, o17x5572, o17x1645,
   o17x2157, o17x5576, o17x1747, o17x5604, o17x5596] q17x9f0_part_0154 q17x9f0_part_0155
    q17x9f0_part_0156 q17x9f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0159 : Tree := (.split [o17x5511, o17x1711, o17x5645,
    o17x1539, o17x1662, o17x5652, o17x5555, o17x5565,
   o17x5545, o17x5619, o17x1626, o17x1842, o17x5653, o17x5569, o17x5621, o17x1802, o17x5546,
   o17x1778, o17x5588, o17x5560, o17x5654, o17x5647, o17x5575, o17x1676, o17x5638, o17x5648,
   o17x1826, o17x5610, o17x1827, o17x1706, o17x5655, o17x5598] q17x9f0_part_0143 q17x9f0_part_0148
    q17x9f0_part_0153 q17x9f0_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0160 : Tree := (.leaf [o17x5662, o17x5641, o17x5516])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0161 : Tree := (.leaf [o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0162 : Tree := (.leaf [o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0163 : Tree := (.leaf [o17x5662,o17x5516])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0164 : Tree := (.split [o17x1589, o17x1538, o17x5634,
    o17x1542, o17x5560, o17x1643, o17x1617, o17x5638,
   o17x5667] q17x9f0_part_0160 q17x9f0_part_0161 q17x9f0_part_0162 q17x9f0_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0165 : Tree := (.leaf [o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0166 : Tree := (.leaf [o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0167 : Tree := (.leaf [o17x5668])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0168 : Tree := (.leaf [o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0169 : Tree := (.split
    [o17x5662,o17x5511,o17x5565,o17x1837,o17x5659,o17x5560,o17x1826] q17x9f0_part_0165
    q17x9f0_part_0166 q17x9f0_part_0167 q17x9f0_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0170 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0171 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0172 : Tree := (.leaf [o17x5670,o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0173 : Tree := (.leaf [o17x5669])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0174 : Tree := (.split
    [o17x5662,o17x5511,o17x1538,o17x5565,o17x1837,o17x5668] q17x9f0_part_0170 q17x9f0_part_0171
    q17x9f0_part_0172 q17x9f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0175 : Tree := (.leaf [o17x5512,
   o17x5634, o17x5671, o17x1643, o17x1617])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0176 : Tree := (.leaf [o17x5569,o17x5660,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0177 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0178 : Tree := (.leaf [o17x5634,o17x1643,o17x1617,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0179 : Tree := (.split [o17x5511, o17x1538, o17x1711,
    o17x5565, o17x5587, o17x5560, o17x5638] q17x9f0_part_0175 q17x9f0_part_0176 q17x9f0_part_0177
    q17x9f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0180 : Tree := (.split [o17x1590, o17x5645, o17x5656,
    o17x1539, o17x1662, o17x5635, o17x5555, o17x1841,
   o17x1842, o17x2135, o17x5621, o17x5664, o17x1802, o17x1836, o17x5661, o17x1778, o17x1805,
   o17x1830, o17x1634, o17x1851, o17x5550, o17x5647, o17x1806, o17x5665, o17x1679, o17x5648,
   o17x5666, o17x1808, o17x5658, o17x1827, o17x1706, o17x1810, o17x5596, o17x5655, o17x5598]
    q17x9f0_part_0164 q17x9f0_part_0169 q17x9f0_part_0174 q17x9f0_part_0179)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0181 : Tree := (.leaf [o17x5641, o17x5635,
   o17x1607, o17x2135, o17x5548, o17x5543, o17x5559])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0182 : Tree := (.leaf
    [o17x5645,o17x2135,o17x5588,o17x5647,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0183 : Tree := (.leaf
    [o17x5645,o17x5635,o17x5557,o17x2135,o17x5548,o17x1851,o17x5647,o17x5648,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0184 : Tree := (.leaf [o17x1603,o17x1607,o17x1574,o17x5543])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0185 : Tree := (.split [o17x5541,
   o17x5512, o17x5634, o17x5532, o17x5535, o17x1572, o17x5537, o17x1542, o17x1544, o17x5622,
   o17x1643, o17x1617, o17x1560, o17x1808, o17x5528, o17x5640] q17x9f0_part_0181 q17x9f0_part_0182
    q17x9f0_part_0183 q17x9f0_part_0184)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0186 : Tree := (.leaf [o17x5567, o17x5512, o17x1572,
   o17x1802, o17x1617, o17x5524, o17x5640])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0187 : Tree := (.leaf [o17x1568,o17x5566,o17x1802,o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0188 : Tree := (.leaf
    [o17x5566,o17x5656,o17x5657,o17x1802,o17x5674,o17x1747,o17x5640,o17x1752])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0189 : Tree := (.leaf [o17x1568,o17x5566,o17x5512,o17x1544])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0190 : Tree := (.split [o17x5541, o17x1711, o17x5645,
    o17x5565, o17x1630, o17x1692, o17x5588, o17x5647,
   o17x1676, o17x5648, o17x5610, o17x1827, o17x1852] q17x9f0_part_0186 q17x9f0_part_0187
    q17x9f0_part_0188 q17x9f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0191 : Tree := (.leaf [o17x1841, o17x5557, o17x1805,
    o17x1851, o17x1643, o17x5524])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0192 : Tree := (.leaf [o17x1711,o17x5656,o17x1851])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0193 : Tree := (.leaf
    [o17x1711,o17x5656,o17x5557,o17x1778,o17x1805,o17x1851,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0194 : Tree := (.leaf [o17x1711,o17x5524,o17x1808,o17x5528])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0195 : Tree := (.split [o17x5512, o17x5634, o17x5645,
    o17x5635, o17x5535, o17x2135, o17x5569, o17x5636,
   o17x5588, o17x5647, o17x1617, o17x5675, o17x5648, o17x1560, o17x5610, o17x1827, o17x5640]
    q17x9f0_part_0191 q17x9f0_part_0192 q17x9f0_part_0193 q17x9f0_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0196 : Tree := (.leaf [o17x5539, o17x1540,
   o17x5622, o17x5543, o17x5547, o17x1560, o17x5529])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0197 : Tree := (.leaf
    [o17x1568,o17x5566,o17x1711,o17x5563,o17x5588,o17x5607])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0198 : Tree := (.leaf
    [o17x1802,o17x5588,o17x5622,o17x1560,o17x5610,o17x1827])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0199 : Tree := (.leaf
    [o17x5539,o17x5563,o17x1673,o17x5588,o17x5622,o17x5547,o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0200 : Tree := (.split [o17x5541, o17x5567, o17x5512,
    o17x1686, o17x5532, o17x5514, o17x1572, o17x1544,
   o17x1692, o17x5647, o17x1676, o17x1617, o17x5524, o17x5528] q17x9f0_part_0196 q17x9f0_part_0197
    q17x9f0_part_0198 q17x9f0_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0201 : Tree := (.split [o17x5511, o17x1538, o17x5513,
    o17x1627, o17x5516, o17x5545, o17x5619, o17x5542,
   o17x1626, o17x1546, o17x1547, o17x5653, o17x5546, o17x5560, o17x5654, o17x1830, o17x1614,
   o17x5672, o17x1831, o17x5521, o17x1558, o17x5522, o17x1645, o17x1679, o17x5638, o17x5525,
   o17x5673, o17x1706, o17x5651, o17x5596, o17x5655, o17x1873, o17x5598] q17x9f0_part_0185
    q17x9f0_part_0190 q17x9f0_part_0195 q17x9f0_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0202 : Tree := (.split [o17x1602, o17x1570, o17x5599,
    o17x5534, o17x1794, o17x1604, o17x5627, o17x5517,
   o17x1701, o17x1703, o17x5628, o17x1795, o17x1591, o17x5613, o17x1690, o17x1549, o17x1796,
   o17x1691, o17x1779, o17x1704, o17x5549, o17x1616, o17x5558, o17x5629, o17x5630, o17x5631,
   o17x5523, o17x5594, o17x1619, o17x5632, o17x5579, o17x5544, o17x5597, o17x5633] q17x9f0_part_0138
    q17x9f0_part_0159 q17x9f0_part_0180 q17x9f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0204 : Tree := (.leaf [o17x5652,o17x1689])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0205 : Tree := (.leaf [o17x5544])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0206 : Tree := (.leaf [o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0207 : Tree := (.split [o17x5540,
   o17x1538, o17x5681, o17x5682, o17x5537, o17x1575, o17x5562, o17x5683] q17x9f0_part_0203
    q17x9f0_part_0204 q17x9f0_part_0205 q17x9f0_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0208 : Tree := (.leaf [o17x5540, o17x1575, o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0209 : Tree := (.leaf [o17x5566])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0210 : Tree := (.leaf [o17x5540,o17x5568,o17x5526])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0211 : Tree := (.leaf [o17x5540,o17x2290,o17x1575,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0212 : Tree := (.split [o17x5652, o17x5681, o17x5601,
    o17x1689, o17x2159, o17x1863, o17x5684, o17x5667] q17x9f0_part_0208 q17x9f0_part_0209
    q17x9f0_part_0210 q17x9f0_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0213 : Tree := (.leaf [o17x5681, o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0214 : Tree := (.leaf [o17x5685])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0215 : Tree := (.leaf [o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0216 : Tree := (.leaf [o17x5681])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0217 : Tree := (.split [o17x5540, o17x1538, o17x5652,
    o17x1689, o17x1575, o17x2159, o17x5562, o17x1863,
   o17x5526] q17x9f0_part_0213 q17x9f0_part_0214 q17x9f0_part_0215 q17x9f0_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0218 : Tree := (.leaf [o17x5537,
   o17x1795, o17x5683, o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0219 : Tree := (.leaf
    [o17x5568,o17x5652,o17x5601,o17x1689,o17x2290])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0220 : Tree := (.leaf [o17x1538,o17x5652,o17x1689,o17x5683])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0221 : Tree := (.leaf [o17x5652,o17x5601,o17x2290,o17x5683])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0222 : Tree := (.split [o17x5540, o17x5681, o17x5682,
    o17x1862, o17x1575, o17x1656, o17x5544] q17x9f0_part_0218 q17x9f0_part_0219 q17x9f0_part_0220
    q17x9f0_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0223 : Tree := (.split [o17x1567, o17x5532, o17x5534,
    o17x5513, o17x1540, o17x5555, o17x5536, o17x5565, o17x2267,
   o17x1737, o17x1544, o17x5678, o17x1547, o17x1548, o17x1779, o17x1732, o17x1592, o17x1726,
   o17x5520, o17x5679, o17x5521, o17x5680, o17x1788, o17x5527, o17x5528] q17x9f0_part_0207
    q17x9f0_part_0212 q17x9f0_part_0217 q17x9f0_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0224 : Tree := (.leaf [o17x1548, o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0225 : Tree := (.leaf [o17x1710,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0226 : Tree := (.leaf [o17x1710,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0227 : Tree := (.leaf [o17x1786,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0228 : Tree := (.split [o17x2160, o17x5513,
   o17x5536, o17x1862, o17x1738, o17x1863, o17x5543, o17x5520, o17x5690, o17x5623, o17x5611,
   o17x1587, o17x5528, o17x5691] q17x9f0_part_0224 q17x9f0_part_0225 q17x9f0_part_0226
    q17x9f0_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0229 : Tree := (.leaf [o17x5536, o17x1738, o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0230 : Tree := (.leaf [o17x1792,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0231 : Tree := (.leaf [o17x2019,o17x5536])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0232 : Tree := (.leaf [o17x1792,o17x5536,o17x1738])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0233 : Tree := (.split [o17x1710, o17x1711, o17x1686,
    o17x1786, o17x2233, o17x1547, o17x1862, o17x1743,
   o17x2133, o17x1714, o17x5608, o17x5623] q17x9f0_part_0229 q17x9f0_part_0230 q17x9f0_part_0231
    q17x9f0_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0234 : Tree := (.leaf [o17x5511,
   o17x5585, o17x5609, o17x1547, o17x5611])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0235 : Tree := (.leaf
    [o17x1711,o17x2233,o17x2133,o17x1720,o17x5623])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0236 : Tree := (.leaf [o17x5511,o17x1711,o17x5585,o17x1786])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0237 : Tree := (.leaf
    [o17x1786,o17x2233,o17x1547,o17x5608,o17x5623,o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0238 : Tree := (.split [o17x1710, o17x1686, o17x5536,
    o17x1743, o17x1714, o17x1732, o17x1738] q17x9f0_part_0234 q17x9f0_part_0235 q17x9f0_part_0236
    q17x9f0_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0239 : Tree := (.leaf [o17x5681])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0240 : Tree := (.leaf [o17x1710,o17x2233,o17x5693])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0241 : Tree := (.leaf [o17x1710,o17x2233])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0242 : Tree := (.leaf [o17x5681,o17x2233,o17x5693])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0243 : Tree := (.split [o17x2160, o17x5513, o17x5536,
    o17x1786, o17x1862, o17x1743, o17x5692, o17x1714,
   o17x1738, o17x5520, o17x5690, o17x5623, o17x5528, o17x5597] q17x9f0_part_0239 q17x9f0_part_0240
    q17x9f0_part_0241 q17x9f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0244 : Tree := (.split [o17x5566, o17x1774, o17x1538,
    o17x5568, o17x5532, o17x1604, o17x5652, o17x1717,
   o17x5601, o17x5565, o17x1737, o17x1665, o17x5606, o17x1546, o17x5613, o17x5569, o17x5659,
   o17x1673, o17x1874, o17x1726, o17x1787, o17x5684, o17x5686, o17x1867, o17x5544, o17x5687,
   o17x1564, o17x5688, o17x5689, o17x5596, o17x5583, o17x1870] q17x9f0_part_0228 q17x9f0_part_0233
    q17x9f0_part_0238 q17x9f0_part_0243)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0245 : Tree := (.leaf [o17x2267, o17x1575, o17x5548,
    o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0246 : Tree := (.leaf [o17x5568,o17x5652,o17x5601,o17x1676])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0247 : Tree := (.leaf [o17x1627,o17x1676,o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0248 : Tree := (.leaf [o17x2267,o17x5679,o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0249 : Tree := (.split [o17x1567, o17x5540, o17x5512,
    o17x1540, o17x1544, o17x5673,
   o17x5527] q17x9f0_part_0245 q17x9f0_part_0246 q17x9f0_part_0247 q17x9f0_part_0248)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0250 : Tree := (.leaf [o17x5512, o17x1587])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0251 : Tree := (.leaf [o17x5608])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0252 : Tree := (.leaf [o17x5512])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0253 : Tree := (.leaf [o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0254 : Tree := (.split [o17x1710, o17x5566, o17x5568,
    o17x5601, o17x1737, o17x5606, o17x1743, o17x5569,
   o17x1673, o17x1714, o17x1726, o17x1676, o17x5611, o17x5688] q17x9f0_part_0250 q17x9f0_part_0251
    q17x9f0_part_0252 q17x9f0_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0255 : Tree := (.leaf [o17x1567, o17x5540,
   o17x1540, o17x5546, o17x1560])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0256 : Tree := (.leaf
    [o17x1710,o17x5566,o17x5568,o17x1686,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0257 : Tree := (.leaf
    [o17x5568,o17x1686,o17x5599,o17x1796,o17x5588])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0258 : Tree := (.leaf
    [o17x5566,o17x5568,o17x1737,o17x1743,o17x5520,o17x1587])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0259 : Tree := (.split [o17x5512, o17x1539, o17x5585,
    o17x1627, o17x1544, o17x5569, o17x1673, o17x1830,
   o17x5543, o17x5591, o17x1676, o17x5523, o17x5527, o17x5597] q17x9f0_part_0255 q17x9f0_part_0256
    q17x9f0_part_0257 q17x9f0_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0260 : Tree := (.leaf [o17x1567, o17x5540, o17x1540])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0261 : Tree := (.leaf [o17x1710,o17x5566,o17x1875])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0262 : Tree := (.leaf [o17x1710,o17x5566,o17x5555])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0263 : Tree := (.leaf [o17x1710,o17x5566,o17x1875])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0264 : Tree := (.split [o17x5568, o17x5513, o17x5652,
    o17x5601, o17x5565, o17x1737, o17x1544, o17x5678,
   o17x5569, o17x1673, o17x1726, o17x5543, o17x5520, o17x5591, o17x1676, o17x5594, o17x1867,
   o17x5527, o17x5688, o17x5691] q17x9f0_part_0260 q17x9f0_part_0261 q17x9f0_part_0262
    q17x9f0_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0265 : Tree := (.split [o17x1602, o17x5511, o17x1538,
    o17x5532, o17x5534, o17x1604, o17x5609, o17x5536,
   o17x1665, o17x5694, o17x1546, o17x1547, o17x1548, o17x1689, o17x1732, o17x5564, o17x1874,
   o17x1612, o17x1863, o17x5521, o17x5552, o17x5525, o17x5526, o17x5544, o17x5528, o17x5596,
   o17x5583, o17x1873] q17x9f0_part_0249 q17x9f0_part_0254 q17x9f0_part_0259 q17x9f0_part_0264)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0266 : Tree := (.leaf [o17x5540, o17x1689, o17x5683,
    o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0267 : Tree := (.leaf [o17x5566])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0268 : Tree := (.leaf [o17x5540,o17x1538,o17x1689,o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0269 : Tree := (.leaf [o17x5566,o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0270 : Tree := (.split [o17x1567, o17x5568, o17x5534,
    o17x1540, o17x5555, o17x1544, o17x1548,
   o17x2290, o17x1575, o17x1656] q17x9f0_part_0266 q17x9f0_part_0267 q17x9f0_part_0268
    q17x9f0_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0271 : Tree := (.leaf [o17x5699])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0272 : Tree := (.leaf [o17x1743,o17x5693,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0273 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0274 : Tree := (.leaf [o17x5693,o17x5699])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0275 : Tree := (.split [o17x5566, o17x5568, o17x2221,
    o17x1717, o17x1786, o17x5613, o17x5569, o17x1673,
   o17x1564, o17x5689] q17x9f0_part_0271 q17x9f0_part_0272 q17x9f0_part_0273 q17x9f0_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0276 : Tree := (.leaf [o17x1567, o17x1540, o17x1689,
    o17x2159, o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0277 : Tree := (.leaf [o17x1665,o17x5613])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0278 : Tree := (.leaf [o17x1665,o17x1689,o17x1863,o17x5527])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0279 : Tree := (.leaf [o17x5613])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0280 : Tree := (.split [o17x5566, o17x1538, o17x5568,
    o17x5534, o17x1548, o17x5569, o17x1673, o17x1564] q17x9f0_part_0276 q17x9f0_part_0277
    q17x9f0_part_0278 q17x9f0_part_0279)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0281 : Tree := (.leaf [o17x1567, o17x5700, o17x5701,
    o17x1575])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0282 : Tree := (.leaf [o17x1786,o17x5700,o17x5693,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0283 : Tree := (.leaf [o17x5700,o17x1548,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0284 : Tree := (.leaf
    [o17x1786,o17x5700,o17x5701,o17x5693,o17x5702])
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0285 : Tree := (.split [o17x5566, o17x5568, o17x1717,
    o17x5613, o17x5569, o17x2290, o17x1673, o17x2120,
   o17x5687] q17x9f0_part_0281 q17x9f0_part_0282 q17x9f0_part_0283 q17x9f0_part_0284)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0286 : Tree := (.split [o17x1875, o17x2160, o17x5513,
    o17x5652, o17x5681, o17x5601, o17x5536, o17x5565,
   o17x5695, o17x1737, o17x5517, o17x5619, o17x5678, o17x1547, o17x1862, o17x5692, o17x5659,
   o17x1738, o17x5696, o17x1592, o17x1726, o17x1612, o17x1787, o17x5543, o17x5520, o17x5684,
   o17x5686, o17x1788, o17x5594, o17x5697, o17x1867, o17x5544, o17x5528, o17x5698, o17x5688,
   o17x5596] q17x9f0_part_0270 q17x9f0_part_0275 q17x9f0_part_0280 q17x9f0_part_0285)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0287 : Tree := (.split [o17x5539, o17x5541, o17x1638,
    o17x1794, o17x5514, o17x1607, o17x5516, o17x5518,
   o17x5628, o17x1622, o17x1629, o17x5605, o17x5563, o17x5586, o17x1630, o17x5587, o17x5676,
   o17x1692, o17x5560, o17x2151, o17x5590, o17x1693, o17x5558, o17x1721, o17x1856, o17x1675,
   o17x5677, o17x5547, o17x1561, o17x1857, o17x5651, o17x5625, o17x5595, o17x5598] q17x9f0_part_0223
    q17x9f0_part_0244 q17x9f0_part_0265 q17x9f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q17x9f0_part_0288 : Tree := (.split [] q17x9f0_part_0044 q17x9f0_part_0117
    q17x9f0_part_0202 q17x9f0_part_0287)

/-- Generated certificate tree. -/
noncomputable def q17x9f0 : Tree := q17x9f0_part_0288
theorem okq17x9f0 : (covered 17 dirs17 (4, 1, 2) (1, 0, 0) (0, 1, 1) q17x9f0 |||
  (sunMask% [
      "4010008z113/1z24/800000020012z73/104z18/40004000400040000000001z19/2c002810200",
      "02083z16/18z43/8z37/440004008z106/80008000800000001z60/4z20/800000020000000002",
      "0010001z13/4z16/b200a2000000100480000000001z16/1z10/4z10/8z22/2249134800000000",
      "8200029201z12/1b04d8048040000201000000008z42/102000000108z23/7z13/9d0080080000",
      "0020000000112z15/1z26/80000000001z22/1810400000004002001z15/200000000800000020",
      "004z26/44010001240b20000200102000002z44/4z19/1z17/2z37/4001z11/8z37/4z42/4z12/",
      "4z23/130000000c00002z82/41z17/4100000100000020000008z24/8z49/12z24/2z61/281z11",
      "/1z133/2z36/810000000102z73/2z60/1008e408a0080065z16/1400034z38/4040044z12/100",
      "00000002z13/21z74/6z38/42040000000080001z11/8000200108z137/2040008z18/83z16/3c",
      "z155/168z38/48800000110000000002z154/2z10/1z47/2z17/8z54/20008z10/4z63/cz29/24",
      "z23/8z89/1c00d022000002z21/8000000000101z15/404000000001z28/200000200000800000",
      "054z25/14002z58/80000040000000001200008"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
