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


/-- Subdivision tree `q17x9f3` for the tripleq17x9face3 case. -/
noncomputable def q17x9f3_part_0000 : Tree := (.leaf [o17x2074, o17x1794,
    o17x1693])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0001 : Tree := (.leaf [o17x1794,o17x5613,o17x1693])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0002 : Tree := (.leaf [o17x2074,o17x1693])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0003 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0004 : Tree := (.split [o17x5568, o17x5652, o17x5792,
    o17x5700, o17x5701, o17x2290,
    o17x1984, o17x5676, o17x1592, o17x5543, o17x5590, o17x5702] q17x9f3_part_0000 q17x9f3_part_0001
    q17x9f3_part_0002 q17x9f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0005 : Tree := (.leaf [o17x1794, o17x1546, o17x1592,
    o17x5699])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0006 : Tree := (.leaf
    [o17x1794,o17x2114,o17x1546,o17x1743,o17x1564,o17x5689,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0007 : Tree := (.leaf
    [o17x2114,o17x1546,o17x5701,o17x1743,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0008 : Tree := (.leaf
    [o17x2114,o17x5700,o17x5701,o17x5699,o17x5543,o17x5702])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0009 : Tree := (.split [o17x5568, o17x5652, o17x2221,
    o17x2233, o17x5613, o17x5587, o17x5676, o17x1673,
   o17x5590, o17x1693] q17x9f3_part_0005 q17x9f3_part_0006 q17x9f3_part_0007 q17x9f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0010 : Tree := (.leaf [o17x2074, o17x2290, o17x5587,
    o17x5543])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0011 : Tree := (.leaf
    [o17x1792,o17x5613,o17x1743,o17x5587,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0012 : Tree := (.leaf [o17x2074,o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0013 : Tree := (.leaf
    [o17x2074,o17x1792,o17x2290,o17x5587,o17x5543])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0014 : Tree := (.split [o17x5568, o17x5652, o17x2221,
    o17x5792, o17x2233, o17x2114, o17x5700, o17x5701,
   o17x5676, o17x5590, o17x5702] q17x9f3_part_0010 q17x9f3_part_0011 q17x9f3_part_0012
    q17x9f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0015 : Tree := (.leaf [o17x5568, o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0016 : Tree := (.leaf [o17x5568,o17x2221,o17x5590])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0017 : Tree := (.leaf [o17x5568,o17x2221,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0018 : Tree := (.leaf [o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0019 : Tree := (.split [o17x2074, o17x5792, o17x5700,
    o17x5701, o17x2290, o17x5587, o17x5676, o17x5543] q17x9f3_part_0015 q17x9f3_part_0016
    q17x9f3_part_0017 q17x9f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0020 : Tree := (.split [o17x5539, o17x1875, o17x2160,
    o17x5513,
    o17x5681, o17x5514, o17x1717, o17x1572, o17x5601, o17x5565, o17x1737, o17x5516, o17x5517,
    o17x5518, o17x5619, o17x1629, o17x1547, o17x5563, o17x5569, o17x5692, o17x5659, o17x1630,
    o17x5560, o17x1738, o17x5622, o17x5696, o17x1726, o17x1612, o17x5796, o17x5520, o17x5558,
    o17x5684, o17x1556, o17x2112, o17x5848, o17x1826, o17x1867, o17x5528, o17x1561, o17x1857,
    o17x5698, o17x5596] q17x9f3_part_0004 q17x9f3_part_0009 q17x9f3_part_0014 q17x9f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0021 : Tree := (.leaf [o17x1538, o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0022 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0023 : Tree := (.leaf [o17x2048,o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0024 : Tree := (.leaf [o17x1665,o17x5698])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0025 : Tree := (.split [o17x1875,
   o17x2160, o17x5513, o17x1546, o17x5692, o17x5587, o17x5676, o17x1738, o17x5520, o17x5528,
   o17x5689] q17x9f3_part_0021 q17x9f3_part_0022 q17x9f3_part_0023 q17x9f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0026 : Tree := (.leaf [o17x5586,o17x1738])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0027 : Tree := (.leaf [o17x5586])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0029 : Tree := (.leaf [o17x5692,o17x2229])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0030 : Tree := (.split
    [o17x1710,o17x1686,o17x1546,o17x1720,o17x5689] q17x9f3_part_0026 q17x9f3_part_0027
    q17x9f3_part_0028 q17x9f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0031 : Tree := (.leaf [o17x5851, o17x5692, o17x2229])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0032 : Tree := (.leaf [o17x1710,o17x1686,o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0033 : Tree := (.leaf
    [o17x1710,o17x5645,o17x1999,o17x5692,o17x5852,o17x2229])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0034 : Tree := (.leaf
    [o17x5513,o17x1999,o17x5851,o17x5692,o17x5852,o17x2229])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0035 : Tree := (.split [o17x2048, o17x1711, o17x2019,
    o17x1546, o17x1720, o17x2115, o17x5850, o17x2112,
   o17x5689] q17x9f3_part_0031 q17x9f3_part_0032 q17x9f3_part_0033 q17x9f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0036 : Tree := (.leaf [o17x1875, o17x1546, o17x5587,
    o17x5676, o17x5702, o17x5528, o17x5698])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0037 : Tree := (.leaf
    [o17x2048,o17x1711,o17x2019,o17x1546,o17x5689])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0038 : Tree := (.leaf
    [o17x2048,o17x1711,o17x2019,o17x1546,o17x5702])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0039 : Tree := (.leaf
    [o17x1875,o17x5676,o17x5702,o17x5528,o17x5698])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0040 : Tree := (.split [o17x5743, o17x5513, o17x5692,
    o17x1738, o17x5796, o17x5520, o17x1775, o17x2112] q17x9f3_part_0036 q17x9f3_part_0037
    q17x9f3_part_0038 q17x9f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0041 : Tree := (.split [o17x5539, o17x1792, o17x1774,
    o17x5568, o17x5532, o17x1762, o17x5652, o17x2221,
   o17x5514, o17x1717, o17x5601, o17x5565, o17x1737, o17x5516, o17x2233, o17x1709, o17x2114,
   o17x1547, o17x5613, o17x1743, o17x5563, o17x5659, o17x2133, o17x1673, o17x1692, o17x5622,
   o17x1874, o17x1726, o17x5590, o17x1721, o17x1856, o17x5684, o17x1556, o17x5697, o17x5544,
   o17x1561, o17x5581, o17x5849, o17x5596, o17x5597, o17x2228, o17x5584] q17x9f3_part_0025
    q17x9f3_part_0030 q17x9f3_part_0035 q17x9f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0042 : Tree := (.leaf [o17x5513, o17x5590, o17x5528])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0043 : Tree := (.leaf
    [o17x2048,o17x2019,o17x2236,o17x5590,o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0044 : Tree := (.leaf
    [o17x2048,o17x2019,o17x2236,o17x5590,o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0045 : Tree := (.leaf [o17x2048,o17x2236,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0046 : Tree := (.split [o17x2074, o17x5539, o17x5743,
    o17x1762,
   o17x5514, o17x5565, o17x5516, o17x5796, o17x5520, o17x5684, o17x1561, o17x5860, o17x5698,
   o17x5596] q17x9f3_part_0042 q17x9f3_part_0043 q17x9f3_part_0044 q17x9f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0047 : Tree := (.leaf [o17x1692, o17x1720, o17x5689])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0048 : Tree := (.leaf [o17x5645,o17x1692,o17x5689])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0049 : Tree := (.leaf [o17x2063,o17x5645,o17x1720])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0050 : Tree := (.leaf [o17x2074])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0051 : Tree := (.split [o17x5539, o17x2048, o17x1711,
    o17x2019, o17x1762, o17x5652, o17x5514, o17x5861,
   o17x5565, o17x5613, o17x1743, o17x1714, o17x5590, o17x5852, o17x5697, o17x1561, o17x5584]
    q17x9f3_part_0047 q17x9f3_part_0048 q17x9f3_part_0049 q17x9f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0052 : Tree := (.leaf [o17x5732,
   o17x1603, o17x2236, o17x1738, o17x2109, o17x5584])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0053 : Tree := (.leaf [o17x5539,o17x5645,o17x1720,o17x5863])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0054 : Tree := (.leaf
    [o17x5732,o17x2236,o17x1720,o17x1738,o17x2109,o17x5863,o17x1913,o17x5864,o17x2266])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0055 : Tree := (.leaf
    [o17x5732,o17x2236,o17x1738,o17x2109,o17x5863,o17x1913])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0056 : Tree := (.split [o17x2074, o17x1710, o17x1711,
    o17x2019, o17x1762, o17x1627, o17x5681, o17x5861,
   o17x2268, o17x2237, o17x5862, o17x5577, o17x5852, o17x2254, o17x2317] q17x9f3_part_0052
    q17x9f3_part_0053 q17x9f3_part_0054 q17x9f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0057 : Tree := (.leaf [o17x1603, o17x5565, o17x5865])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0058 : Tree := (.leaf [o17x1603,o17x5565])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0059 : Tree := (.leaf [o17x1710,o17x1603])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0060 : Tree := (.leaf [o17x1710,o17x5863])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0061 : Tree := (.split [o17x5732, o17x5703, o17x2048,
    o17x5743, o17x2019, o17x2075, o17x1737, o17x2268,
   o17x2236, o17x1738, o17x5713, o17x5796, o17x2109, o17x5520, o17x5684, o17x1561] q17x9f3_part_0057
    q17x9f3_part_0058 q17x9f3_part_0059 q17x9f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0062 : Tree := (.split [o17x1792, o17x1774, o17x5568,
    o17x5532, o17x5853, o17x1999, o17x1876, o17x2221,
   o17x1717, o17x1572, o17x2233, o17x1709, o17x2114, o17x2038, o17x5854, o17x5855, o17x1547,
   o17x5701, o17x5563, o17x5569, o17x5692, o17x2320, o17x5659, o17x2222, o17x2133, o17x5622,
   o17x1726, o17x5856, o17x1695, o17x5679, o17x5857, o17x2112, o17x5858, o17x5702, o17x5859,
   o17x1750, o17x1752, o17x2228, o17x2229] q17x9f3_part_0046 q17x9f3_part_0051 q17x9f3_part_0056
    q17x9f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0063 : Tree := (.leaf [o17x1568,
   o17x1575, o17x5587, o17x5676])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0064 : Tree := (.leaf
    [o17x5539,o17x1792,o17x5568,o17x5517,o17x5676])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0065 : Tree := (.leaf [o17x1792,o17x5853])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0066 : Tree := (.leaf [o17x5853,o17x1575,o17x2159,o17x5873])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0067 : Tree := (.split [o17x5567, o17x5513, o17x1717,
    o17x5565, o17x5700, o17x1630, o17x5696, o17x5713,
   o17x5543, o17x5871, o17x5872, o17x1561, o17x1878, o17x5559, o17x5698] q17x9f3_part_0063
    q17x9f3_part_0064 q17x9f3_part_0065 q17x9f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0068 : Tree := (.leaf [o17x5539,
   o17x5532, o17x5516, o17x2114, o17x5700])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0069 : Tree := (.leaf
    [o17x5539,o17x5532,o17x5516,o17x2114,o17x5700])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0070 : Tree := (.leaf
    [o17x5532,o17x1999,o17x5652,o17x2114,o17x2236,o17x5874])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0071 : Tree := (.leaf [o17x5875,o17x2236,o17x5874,o17x1878])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0072 : Tree := (.split [o17x1792, o17x1603, o17x5568,
    o17x5513, o17x5853, o17x2221, o17x1717, o17x5565,
   o17x1709, o17x5696, o17x5713, o17x5871, o17x5872, o17x1561, o17x5698] q17x9f3_part_0068
    q17x9f3_part_0069 q17x9f3_part_0070 q17x9f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0073 : Tree := (.leaf [o17x5513, o17x2221, o17x5565,
    o17x5875, o17x5696,
   o17x5873, o17x1561, o17x5559, o17x2277])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0074 : Tree := (.leaf [o17x5568, o17x5532, o17x2221,
    o17x5565, o17x1709, o17x2268, o17x2114, o17x2237,
   o17x5873, o17x1561, o17x5698])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0075 : Tree := (.leaf
    [o17x2075,o17x2221,o17x2268,o17x5696,o17x5873,o17x1561,o17x1913,o17x2277])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0076 : Tree := (.leaf
    [o17x2075,o17x2268,o17x5873,o17x1913,o17x5559,o17x1868,o17x2277])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0077 : Tree := (.split [o17x5732, o17x1792, o17x5853,
    o17x1999, o17x1717, o17x2236, o17x2222, o17x5713,
   o17x5874, o17x5876, o17x1752] q17x9f3_part_0073 q17x9f3_part_0074 q17x9f3_part_0075
    q17x9f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0078 : Tree := (.leaf [o17x5513, o17x1717, o17x5565,
    o17x5877,
   o17x5678, o17x2159, o17x5543, o17x5872, o17x5878, o17x5879])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0079 : Tree := (.leaf
    [o17x5513,o17x1717,o17x5565,o17x5543,o17x5872,o17x5876,o17x1752])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0080 : Tree := (.leaf
    [o17x2268,o17x2222,o17x5876,o17x1913,o17x1914,o17x5879])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0081 : Tree := (.leaf [o17x5738, o17x5513, o17x5880,
    o17x5877, o17x2268, o17x2034, o17x5543, o17x5872,
   o17x5876, o17x5736, o17x5878, o17x5879])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0082 : Tree := (.split [o17x5732, o17x1792, o17x5853,
    o17x2030, o17x5875, o17x2236, o17x1575, o17x5713,
   o17x5873, o17x5559, o17x1868, o17x2277] q17x9f3_part_0078 q17x9f3_part_0079 q17x9f3_part_0080
    q17x9f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0083 : Tree := (.split [o17x2074, o17x1875, o17x2160,
    o17x1876, o17x5681, o17x5792, o17x1572, o17x5601,
   o17x1737, o17x2233, o17x1629, o17x5854, o17x5855, o17x1547, o17x5701, o17x2290, o17x5560,
   o17x1738, o17x5796, o17x2109, o17x5856, o17x5520, o17x2235, o17x1556, o17x5866, o17x2112,
   o17x5867, o17x5868, o17x5865, o17x5797, o17x5869, o17x5812, o17x5528, o17x5859, o17x5870]
    q17x9f3_part_0067 q17x9f3_part_0072 q17x9f3_part_0077 q17x9f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0084 : Tree := (.split [o17x5566, o17x5541, o17x1786,
    o17x5695, o17x5542, o17x5606, o17x1862,
    o17x1579, o17x5840, o17x5693, o17x2209, o17x1787, o17x5841, o17x1763, o17x5842, o17x2211,
    o17x2212, o17x5690, o17x5623, o17x5843, o17x5686, o17x5844, o17x5845, o17x2120, o17x1788,
    o17x5547, o17x1656, o17x1877, o17x5673, o17x1865, o17x5846, o17x5847, o17x5687, o17x2216,
    o17x2059, o17x5626, o17x5688, o17x1870] q17x9f3_part_0020 q17x9f3_part_0041 q17x9f3_part_0062
    q17x9f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0085 : Tree := (.leaf [o17x1547, o17x1862,
   o17x5626, o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0086 : Tree := (.leaf [o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0087 : Tree := (.leaf [o17x1862,o17x1775,o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0088 : Tree := (.leaf [o17x1862,o17x1775,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0089 : Tree := (.split [o17x1686, o17x1737, o17x1546,
    o17x1874, o17x1787, o17x1856] q17x9f3_part_0085 q17x9f3_part_0086 q17x9f3_part_0087
    q17x9f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0090 : Tree := (.leaf [o17x1874])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0091 : Tree := (.leaf
    [o17x2260,o17x5599,o17x1702,o17x5610,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0092 : Tree := (.leaf [o17x5610,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0093 : Tree := (.leaf [o17x1874])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0094 : Tree := (.split [o17x1686, o17x1723, o17x1626,
    o17x1546, o17x1704, o17x5604, o17x5624, o17x5582] q17x9f3_part_0090 q17x9f3_part_0091
    q17x9f3_part_0092 q17x9f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0095 : Tree := (.leaf [o17x1874])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0096 : Tree := (.leaf [o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0097 : Tree := (.leaf [o17x5852,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0098 : Tree := (.leaf [o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0099 : Tree := (.split [o17x5645, o17x1723, o17x1755,
    o17x1704, o17x1695, o17x5604, o17x5644, o17x5582] q17x9f3_part_0095 q17x9f3_part_0096
    q17x9f3_part_0097 q17x9f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0100 : Tree := (.leaf [o17x1686, o17x1547, o17x1787,
   o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0101 : Tree := (.leaf [o17x5645,o17x1546,o17x1787])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0102 : Tree := (.leaf [o17x5645,o17x1547,o17x2115,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0103 : Tree := (.leaf [o17x5645,o17x1547,o17x2115,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0104 : Tree := (.split [o17x1737, o17x5854, o17x1862,
    o17x1874, o17x5852] q17x9f3_part_0100 q17x9f3_part_0101 q17x9f3_part_0102 q17x9f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0105 : Tree := (.split [o17x1710, o17x5539, o17x5566,
    o17x5541, o17x5568, o17x5532,
   o17x5602, o17x5514, o17x1718, o17x1665, o17x2242, o17x1629, o17x5613, o17x5563, o17x5851,
   o17x5622, o17x5840, o17x5549, o17x5572, o17x5697, o17x5544, o17x1785, o17x2228] q17x9f3_part_0089
    q17x9f3_part_0094 q17x9f3_part_0099 q17x9f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0106 : Tree := (.leaf [o17x2260, o17x5541, o17x5697])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0107 : Tree := (.leaf [o17x1754,o17x5697])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0108 : Tree := (.leaf [o17x1754,o17x5853])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0109 : Tree := (.leaf [o17x2260])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0110 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0111 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0113 : Tree := (.split [o17x5541,o17x5853,o17x5563]
    q17x9f3_part_0109 q17x9f3_part_0110 q17x9f3_part_0111 q17x9f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0114 : Tree := (.split [o17x1710, o17x5539, o17x5566,
    o17x5568, o17x5645, o17x5532, o17x5599, o17x5602,
   o17x1723, o17x5514, o17x5601, o17x1718, o17x5627, o17x1702, o17x5613, o17x1704, o17x5622,
   o17x1726, o17x5549, o17x1695, o17x1756, o17x5863, o17x5610, o17x5544, o17x5604, o17x1761,
   o17x5644, o17x1750, o17x5582, o17x2228] q17x9f3_part_0106 q17x9f3_part_0107 q17x9f3_part_0108
    q17x9f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0115 : Tree := (.leaf [o17x5566, o17x1750])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0116 : Tree := (.leaf [o17x5599])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0117 : Tree := (.leaf [o17x5599])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0118 : Tree := (.leaf [o17x5585,o17x1750])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0119 : Tree := (.split [o17x1754, o17x1710, o17x5539,
    o17x2063, o17x5645, o17x5853, o17x1723, o17x2049,
   o17x5627, o17x5769, o17x5694, o17x1939, o17x1755, o17x5646, o17x5613, o17x1764, o17x5883,
   o17x5549, o17x1695, o17x1785] q17x9f3_part_0115 q17x9f3_part_0116 q17x9f3_part_0117
    q17x9f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0120 : Tree := (.leaf [o17x1874, o17x5572])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0121 : Tree := (.leaf [o17x5572])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0122 : Tree := (.leaf [o17x2063])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0123 : Tree := (.leaf [o17x2063,o17x1876])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0124 : Tree := (.split [o17x1710, o17x5539, o17x5532,
    o17x1547, o17x1862, o17x2115, o17x5549,
   o17x5690, o17x5626, o17x1785] q17x9f3_part_0120 q17x9f3_part_0121 q17x9f3_part_0122
    q17x9f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0125 : Tree := (.leaf [o17x1629, o17x5572, o17x5644])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0126 : Tree := (.leaf
    [o17x5769,o17x1629,o17x1761,o17x5644,o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0127 : Tree := (.leaf [o17x5769,o17x5794,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0128 : Tree := (.leaf [o17x5769,o17x5794])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0129 : Tree := (.split [o17x1710, o17x5539, o17x2063,
    o17x5532, o17x1723, o17x5627, o17x5549, o17x1785] q17x9f3_part_0125 q17x9f3_part_0126
    q17x9f3_part_0127 q17x9f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0130 : Tree := (.leaf [o17x5715])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0131 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0132 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0133 : Tree := (.leaf [o17x5715,o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0134 : Tree := (.split [o17x1710, o17x5539, o17x2063,
    o17x1662, o17x5887, o17x2050, o17x5627, o17x5769,
   o17x5855, o17x5794, o17x5549, o17x1785] q17x9f3_part_0130 q17x9f3_part_0131 q17x9f3_part_0132
    q17x9f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0135 : Tree := (.leaf [o17x5539, o17x2050,
   o17x1787, o17x2229])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0136 : Tree := (.leaf [o17x5539,o17x2050,o17x5769,o17x1785])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0137 : Tree := (.leaf
    [o17x5567,o17x2050,o17x5769,o17x5888,o17x1785])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0138 : Tree := (.leaf [o17x5732,o17x2050,o17x5769,o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0139 : Tree := (.split [o17x1710, o17x2063, o17x5880,
    o17x1662, o17x1876, o17x2049, o17x5855, o17x5794,
   o17x5701, o17x2115, o17x5690, o17x5715, o17x5863, o17x2254] q17x9f3_part_0135 q17x9f3_part_0136
    q17x9f3_part_0137 q17x9f3_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0140 : Tree := (.split [o17x5566, o17x5541, o17x5645,
    o17x5602, o17x5853, o17x1999, o17x2221, o17x1786,
   o17x2038, o17x1755, o17x5613, o17x5563, o17x2222, o17x1758, o17x2245, o17x5622, o17x1726,
   o17x1763, o17x5842, o17x5884, o17x1695, o17x5623, o17x5862, o17x5521, o17x5845, o17x5858,
   o17x5852, o17x5885, o17x5846, o17x5859, o17x5604, o17x5864, o17x5886, o17x1750, o17x1752,
   o17x2228] q17x9f3_part_0124 q17x9f3_part_0129 q17x9f3_part_0134 q17x9f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0141 : Tree := (.split [o17x1792, o17x1774, o17x2048,
    o17x1711, o17x2019, o17x1762, o17x1627, o17x5881,
   o17x2233, o17x1622, o17x1743, o17x5653, o17x5659, o17x5546, o17x2237, o17x2133, o17x1714,
   o17x1720, o17x5841, o17x5590, o17x5850, o17x2212, o17x1721, o17x5679, o17x1676, o17x2318,
   o17x2240, o17x5868, o17x5577, o17x5603, o17x5673, o17x5882, o17x1748, o17x2216, o17x2059,
   o17x5584, o17x1870] q17x9f3_part_0105 q17x9f3_part_0114 q17x9f3_part_0119 q17x9f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0143 : Tree := (.leaf [o17x5567])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0144 : Tree := (.leaf [o17x5895])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0146 : Tree := (.split [o17x5732, o17x5703, o17x5645,
    o17x1627,
   o17x5701, o17x1720, o17x5623, o17x1676, o17x5845, o17x5859, o17x1913, o17x2317] q17x9f3_part_0142
    q17x9f3_part_0143 q17x9f3_part_0144 q17x9f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0147 : Tree := (.leaf [o17x5738,
   o17x5541, o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0148 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0149 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0150 : Tree := (.leaf [o17x1754])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0151 : Tree := (.split [o17x1774, o17x5567, o17x5645,
    o17x1627, o17x2051, o17x1622, o17x5646, o17x1689,
   o17x1743, o17x5563, o17x5653, o17x5588, o17x2263, o17x1676, o17x2216] q17x9f3_part_0147
    q17x9f3_part_0148 q17x9f3_part_0149 q17x9f3_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0152 : Tree := (.leaf [o17x5567])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0153 : Tree := (.leaf [o17x5567])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0154 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0155 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0156 : Tree := (.split [o17x5738, o17x1754, o17x5645,
    o17x1627, o17x5770, o17x2051, o17x2004, o17x5588,
   o17x5896, o17x2077, o17x2248, o17x2058] q17x9f3_part_0152 q17x9f3_part_0153 q17x9f3_part_0154
    q17x9f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0157 : Tree := (.leaf [o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0158 : Tree := (.leaf [o17x5645])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0159 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0160 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0161 : Tree := (.split
    [o17x5738,o17x5732,o17x5703,o17x2260,o17x1883,o17x5770,o17x5895] q17x9f3_part_0157
    q17x9f3_part_0158 q17x9f3_part_0159 q17x9f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0162 : Tree := (.split [o17x1792, o17x1711,
   o17x2019, o17x5602, o17x5880, o17x5853, o17x1999, o17x5861, o17x5881, o17x2050, o17x2233,
   o17x5769, o17x2222, o17x1738, o17x5589, o17x1763, o17x5679, o17x5690, o17x5715, o17x5858,
   o17x5864, o17x5691, o17x5790, o17x1752] q17x9f3_part_0146 q17x9f3_part_0151 q17x9f3_part_0156
    q17x9f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0163 : Tree := (.leaf [o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0164 : Tree := (.leaf [o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0165 : Tree := (.leaf [o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0166 : Tree := (.leaf [o17x1738])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0167 : Tree := (.split [o17x5567, o17x5880, o17x5585,
    o17x2216] q17x9f3_part_0163 q17x9f3_part_0164 q17x9f3_part_0165 q17x9f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0168 : Tree := (.leaf
    [o17x5567,o17x5599,o17x5627,o17x1702,o17x5897])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0169 : Tree := (.leaf [o17x5662,o17x5880,o17x1702,o17x5897])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0170 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0171 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0172 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0174 : Tree := (.split
    [o17x5738,o17x5880,o17x5585,o17x5896,o17x5897] q17x9f3_part_0170 q17x9f3_part_0171
    q17x9f3_part_0172 q17x9f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0175 : Tree := (.split [o17x1754, o17x1792, o17x1774,
    o17x1711, o17x5645, o17x2019, o17x5853, o17x1627,
   o17x2050, o17x5769, o17x2051, o17x5646, o17x2222, o17x5741, o17x2237, o17x5751, o17x5588,
   o17x1720, o17x5883, o17x2263, o17x5841, o17x2077, o17x1721, o17x2248, o17x2058, o17x2228]
    q17x9f3_part_0167 q17x9f3_part_0168 q17x9f3_part_0169 q17x9f3_part_0174)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0176 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0177 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0178 : Tree := (.split [o17x1710, o17x2063, o17x2033,
    o17x1762, o17x5887, o17x2221, o17x2049, o17x1786,
   o17x1939, o17x2038, o17x1755, o17x5855, o17x5794, o17x1764, o17x1758, o17x2105, o17x2245,
   o17x5840, o17x2252, o17x2253, o17x5889, o17x5842, o17x1695, o17x1906, o17x5862, o17x5863,
   o17x5890, o17x5852, o17x5776, o17x5891, o17x5892, o17x1748, o17x5604, o17x1950, o17x5616,
   o17x5886, o17x5893, o17x2254, o17x5894, o17x1870, o17x1951] q17x9f3_part_0162 q17x9f3_part_0175
    q17x9f3_part_0176 q17x9f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0179 : Tree := (.leaf [o17x5738, o17x5875, o17x5543,
    o17x5842, o17x5878])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0180 : Tree := (.leaf [o17x1999,o17x5752,o17x5842,o17x5846])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0181 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0182 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0183 : Tree := (.split [o17x1792, o17x1882, o17x5880,
    o17x1786, o17x1737, o17x1938,
   o17x1862, o17x2034, o17x1575, o17x2105, o17x5856, o17x5686, o17x5868, o17x5528, o17x5736,
   o17x1914] q17x9f3_part_0179 q17x9f3_part_0180 q17x9f3_part_0181 q17x9f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0184 : Tree := (.leaf [o17x5865])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0186 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0187 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0188 : Tree := (.split [o17x1710, o17x1792, o17x1999,
    o17x1862, o17x5727, o17x5856, o17x5842, o17x5868] q17x9f3_part_0184 q17x9f3_part_0185
    q17x9f3_part_0186 q17x9f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0189 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0190 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0191 : Tree := (.split [o17x5743, o17x5792, o17x1572,
   o17x2236, o17x2290, o17x5740, o17x5713, o17x1763, o17x5520, o17x5690, o17x5873, o17x2112,
   o17x5845, o17x5899, o17x1877, o17x5885, o17x2321, o17x2276, o17x5687, o17x2277, o17x2266,
   o17x5900, o17x5879] q17x9f3_part_0183 q17x9f3_part_0188 q17x9f3_part_0189 q17x9f3_part_0190)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0192 : Tree := (.leaf [o17x1709, o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0193 : Tree := (.leaf [o17x1711,o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0194 : Tree := (.leaf [o17x1711,o17x5901])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0195 : Tree := (.leaf [o17x5901])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0196 : Tree := (.split [o17x5743, o17x5792, o17x1572,
    o17x5856, o17x5520, o17x5845,
   o17x5899, o17x5687, o17x5900] q17x9f3_part_0192 q17x9f3_part_0193 q17x9f3_part_0194
    q17x9f3_part_0195)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0197 : Tree := (.leaf [o17x1627, o17x1572, o17x5900])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0198 : Tree := (.leaf [o17x1627,o17x1572,o17x5663,o17x5864])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0199 : Tree := (.leaf [o17x1627,o17x5794,o17x5864])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0200 : Tree := (.leaf [o17x5902,o17x5900])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0201 : Tree := (.split [o17x1711, o17x1762, o17x2049,
    o17x5901, o17x5607, o17x5845, o17x5577, o17x5899,
   o17x5687, o17x1870] q17x9f3_part_0197 q17x9f3_part_0198 q17x9f3_part_0199 q17x9f3_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0202 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0203 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0204 : Tree := (.split [o17x1710, o17x1792, o17x1767,
    o17x2019, o17x5880, o17x1999, o17x2221, o17x2236,
   o17x2222, o17x1763, o17x5842, o17x5690, o17x5863, o17x5852, o17x2321, o17x2276, o17x2266,
   o17x1965, o17x2254] q17x9f3_part_0196 q17x9f3_part_0201 q17x9f3_part_0202 q17x9f3_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0205 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0206 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0207 : Tree := (.split [o17x5732, o17x5703, o17x5602,
    o17x5853, o17x2075, o17x5887, o17x5681, o17x5861,
   o17x5601, o17x2267, o17x2233, o17x2268, o17x5855, o17x5701, o17x2133, o17x1738, o17x2270,
   o17x5796, o17x2040, o17x5874, o17x2109, o17x5896, o17x5715, o17x5876, o17x5797, o17x5898,
   o17x5618, o17x5869, o17x5859, o17x1913, o17x5847] q17x9f3_part_0191 q17x9f3_part_0204
    q17x9f3_part_0205 q17x9f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x9f3_part_0208 : Tree := (.split [] q17x9f3_part_0084 q17x9f3_part_0141
    q17x9f3_part_0178 q17x9f3_part_0207)

/-- Generated certificate tree. -/
noncomputable def q17x9f3 : Tree := q17x9f3_part_0208
theorem okq17x9f3 : (covered 17 dirs17 (4, 1, 2) (0, -1, 0) (1, 0, 1) q17x9f3 |||
  (sunMask% [
      "4c13000100002z28/88z34/3z11/8z137/88000440002z18/4z23/4z23/2z236/80000263008z1",
      "2/9200000901100006z30/4z30/408z12/1z25/1008000000008200002z95/1110110000000004",
      "z15/1880020002800001z26/1008004z17/2z213/41z11/4e2z21/532f74cd2ea68025aa000000",
      "45100000288000000000220001z27/448000001z19/8208000000041z12/2z95/2a20a30001180",
      "00c00001z61/4z255/411z11/44z10/2z40/8z162/2200000000448000000012000008z50/8z28",
      "/108z27/9z218/14c930001900024z27/8100058000001z91/18z21/2z42/12224444800000008",
      "9000000002400001z272/c4z28/261z18/288880111000220000008z14/89984cc000000003300",
      "0090c02z27/1080001c00dz111/8z11/19990001332332000004c8c800122z68/a000000010"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
