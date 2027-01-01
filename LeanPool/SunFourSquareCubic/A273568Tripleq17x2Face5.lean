/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x2f5` for the tripleq17x2face5 case. -/
noncomputable def q17x2f5_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0004 : Tree := (.split [o17x1538, o17x1711, o17x1605,
    o17x1551, o17x2100, o17x1679] q17x2f5_part_0000 q17x2f5_part_0001 q17x2f5_part_0002
    q17x2f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0005 : Tree := (.leaf [o17x1602,o17x1679])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0006 : Tree := (.leaf [o17x1602,o17x1679])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0007 : Tree := (.leaf [o17x1551])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0009 : Tree := (.split [o17x1829,o17x1711,o17x1605,o17x1689]
    q17x2f5_part_0005 q17x2f5_part_0006 q17x2f5_part_0007 q17x2f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0010 : Tree := (.leaf [o17x1711,o17x1646,o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0011 : Tree := (.leaf [o17x1711,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0012 : Tree := (.leaf [o17x2045,o17x2035,o17x2138,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0013 : Tree := (.leaf [o17x2045,o17x2035,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0014 : Tree := (.split [o17x1538,o17x1551,o17x2100]
    q17x2f5_part_0010 q17x2f5_part_0011 q17x2f5_part_0012 q17x2f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0015 : Tree := (.leaf [o17x1538,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0016 : Tree := (.leaf [o17x1794,o17x1689])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0017 : Tree := (.leaf [o17x1538,o17x1718,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0018 : Tree := (.leaf [o17x1718,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0019 : Tree := (.split [o17x1711,o17x1605] q17x2f5_part_0015
    q17x2f5_part_0016 q17x2f5_part_0017 q17x2f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0020 : Tree := (.split [o17x1824, o17x1846, o17x1960,
    o17x1648, o17x1539, o17x1604, o17x1665, o17x1837, o17x1600, o17x1639, o17x1796, o17x1803,
    o17x1672, o17x1779, o17x2166, o17x1845, o17x1645, o17x1825, o17x2140, o17x2306, o17x1565]
    q17x2f5_part_0004 q17x2f5_part_0009 q17x2f5_part_0014 q17x2f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0021 : Tree := (.leaf [o17x1602, o17x1829, o17x1845])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0022 : Tree := (.leaf [o17x1602,o17x1594,o17x1794,o17x1764])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0023 : Tree := (.leaf [o17x1960,o17x1845,o17x2140,o17x1565])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0024 : Tree := (.leaf
    [o17x1594,o17x1764,o17x1771,o17x2307,o17x2144])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0025 : Tree := (.split [o17x1824, o17x1604, o17x1608,
    o17x1837, o17x1803,
   o17x1645, o17x1828] q17x2f5_part_0021 q17x2f5_part_0022 q17x2f5_part_0023 q17x2f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0026 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0027 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0028 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0029 : Tree := (.leaf [o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0030 : Tree := (.split
    [o17x1739,o17x1594,o17x1717,o17x1764,o17x1670] q17x2f5_part_0026 q17x2f5_part_0027
    q17x2f5_part_0028 q17x2f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0031 : Tree := (.leaf [o17x1803,
   o17x2140])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0033 : Tree := (.leaf [o17x2140])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0035 : Tree := (.split [o17x1960, o17x1594, o17x1764,
    o17x2307, o17x1828, o17x1565, o17x2144] q17x2f5_part_0031 q17x2f5_part_0032 q17x2f5_part_0033
    q17x2f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0036 : Tree := (.leaf
    [o17x1739,o17x1594,o17x1717,o17x1764,o17x1765,o17x2308])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0037 : Tree := (.split [o17x1711, o17x1686, o17x1648,
    o17x1539, o17x1605, o17x1606, o17x1665, o17x1689,
   o17x1743, o17x1802, o17x1672, o17x1779, o17x1746, o17x1704, o17x1770, o17x1734, o17x2069,
   o17x1747, o17x2306, o17x1685] q17x2f5_part_0025 q17x2f5_part_0030 q17x2f5_part_0035
    q17x2f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0040 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0041 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0042 : Tree := (.split [o17x1821, o17x1538, o17x2035]
    q17x2f5_part_0038 q17x2f5_part_0039 q17x2f5_part_0040 q17x2f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0043 : Tree := (.leaf [o17x1538,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0044 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0045 : Tree := (.leaf [o17x1740,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0046 : Tree := (.leaf [o17x1740,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0047 : Tree := (.split [o17x1960,o17x1665] q17x2f5_part_0043
    q17x2f5_part_0044 q17x2f5_part_0045 q17x2f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0048 : Tree := (.leaf [o17x1740,o17x1821,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0049 : Tree := (.leaf [o17x1740,o17x1821,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0050 : Tree := (.split [o17x2045, o17x1824, o17x1846,
    o17x1648, o17x1539, o17x1936, o17x1922, o17x1837,
   o17x2197, o17x2166, o17x2309, o17x2310, o17x1645, o17x2100, o17x2088, o17x2311, o17x1961,
   o17x2016, o17x2306, o17x1565, o17x2144] q17x2f5_part_0042 q17x2f5_part_0047 q17x2f5_part_0048
    q17x2f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0051 : Tree := (.leaf [o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0052 : Tree := (.leaf [o17x1594,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0053 : Tree := (.leaf [o17x2045,o17x2035,o17x2100,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0054 : Tree := (.leaf [o17x2045,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0055 : Tree := (.split [o17x2197, o17x1779, o17x1704,
    o17x1734, o17x2306,
   o17x2144] q17x2f5_part_0051 q17x2f5_part_0052 q17x2f5_part_0053 q17x2f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0056 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0057 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0058 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0059 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0060 : Tree := (.split
    [o17x1594,o17x1717,o17x1689,o17x1779,o17x2308,o17x2306,o17x2144] q17x2f5_part_0056
    q17x2f5_part_0057 q17x2f5_part_0058 q17x2f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0061 : Tree := (.leaf
    [o17x2045,o17x2313,o17x2035,o17x2197,o17x2100,o17x2088,o17x2144])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0063 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0064 : Tree := (.leaf [o17x2063,o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0065 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0066 : Tree := (.split
    [o17x2045,o17x1767,o17x1717,o17x2197,o17x2088,o17x2144] q17x2f5_part_0062 q17x2f5_part_0063
    q17x2f5_part_0064 q17x2f5_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0067 : Tree := (.split [o17x1740, o17x1824, o17x1711,
    o17x1846, o17x1686, o17x1648, o17x2162, o17x2094,
   o17x1605, o17x1718, o17x1665, o17x1837, o17x1764, o17x1770, o17x2246, o17x2312, o17x2307,
   o17x2069, o17x1971, o17x2311] q17x2f5_part_0055 q17x2f5_part_0060 q17x2f5_part_0061
    q17x2f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0068 : Tree := (.split [o17x1590, o17x1833, o17x1636,
    o17x1776, o17x1662, o17x1700, o17x1633,
    o17x1841, o17x2050, o17x1820, o17x1701, o17x1801, o17x1610, o17x1632, o17x2244, o17x1777,
    o17x1838, o17x1836, o17x1641, o17x1778, o17x1671, o17x2301, o17x1832, o17x1766, o17x2175,
    o17x2302, o17x2303, o17x1621, o17x1827, o17x1647, o17x1706, o17x1839, o17x2304, o17x1680,
    o17x1969, o17x1699, o17x1810, o17x1785, o17x2305] q17x2f5_part_0020 q17x2f5_part_0037
    q17x2f5_part_0050 q17x2f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0069 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0070 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0071 : Tree := (.leaf [o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0072 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0073 : Tree := (.split [o17x1590,
   o17x1539, o17x1801, o17x1777, o17x1779] q17x2f5_part_0069 q17x2f5_part_0070 q17x2f5_part_0071
    q17x2f5_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0074 : Tree := (.leaf [o17x1661,
   o17x1539, o17x1664, o17x1777])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0075 : Tree := (.leaf [o17x1661,o17x1538,o17x1760])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0076 : Tree := (.leaf
    [o17x1539,o17x1777,o17x2319,o17x2212,o17x1826])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0077 : Tree := (.leaf [o17x2019,o17x2207,o17x2212,o17x1760])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0078 : Tree := (.split [o17x1740, o17x1604, o17x1757,
    o17x1608, o17x1713, o17x1773, o17x1751] q17x2f5_part_0074 q17x2f5_part_0075 q17x2f5_part_0076
    q17x2f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0079 : Tree := (.leaf
    [o17x1590,o17x1539,o17x1801,o17x1777,o17x1773,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0081 : Tree := (.leaf [o17x1713,o17x2207])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0083 : Tree := (.leaf [o17x2207])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0084 : Tree := (.split
    [o17x2019,o17x1539,o17x1777,o17x2319,o17x1773,o17x2212,o17x1721] q17x2f5_part_0080
    q17x2f5_part_0081 q17x2f5_part_0082 q17x2f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0085 : Tree := (.split [o17x1727, o17x1686, o17x1648,
    o17x1594,
   o17x1605, o17x1665, o17x1701, o17x1712, o17x1610, o17x1632, o17x1670, o17x1778, o17x1671,
   o17x1672, o17x1746, o17x2052, o17x1766, o17x2318, o17x1734, o17x1685] q17x2f5_part_0073
    q17x2f5_part_0078 q17x2f5_part_0079 q17x2f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0086 : Tree := (.leaf [o17x1661, o17x1753])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0087 : Tree := (.leaf [o17x1661,o17x1753])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0089 : Tree := (.leaf [o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0090 : Tree := (.split [o17x1538, o17x1727, o17x1665,
    o17x1610] q17x2f5_part_0086 q17x2f5_part_0087 q17x2f5_part_0088 q17x2f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0095 : Tree := (.split
    [o17x1829,o17x1727,o17x1665,o17x1622,o17x2059,o17x1753] q17x2f5_part_0091 q17x2f5_part_0092
    q17x2f5_part_0093 q17x2f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0096 : Tree := (.leaf [o17x1664,o17x1610])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0097 : Tree := (.leaf [o17x1829,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0098 : Tree := (.leaf [o17x1776,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0099 : Tree := (.leaf [o17x1829,o17x1776,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0100 : Tree := (.split [o17x1727,o17x1665] q17x2f5_part_0096
    q17x2f5_part_0097 q17x2f5_part_0098 q17x2f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0101 : Tree := (.leaf [o17x1727,o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0102 : Tree := (.leaf [o17x1727,o17x2219,o17x1870])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0103 : Tree := (.leaf [o17x2063,o17x2038,o17x2076])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0104 : Tree := (.leaf [o17x2063,o17x2038,o17x2076,o17x2219])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0105 : Tree := (.split [o17x1829,o17x1622,o17x2059]
    q17x2f5_part_0101 q17x2f5_part_0102 q17x2f5_part_0103 q17x2f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0106 : Tree := (.split [o17x1740, o17x1767, o17x1686,
    o17x2019, o17x1594, o17x1605, o17x1757, o17x1608,
   o17x1713, o17x1666, o17x1626, o17x1744, o17x1670, o17x2237, o17x1746, o17x2207, o17x2212,
   o17x2318, o17x1760, o17x1751, o17x1752] q17x2f5_part_0090 q17x2f5_part_0095 q17x2f5_part_0100
    q17x2f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0107 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0108 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0109 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0110 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0111 : Tree := (.split [o17x1539, o17x1801, o17x1610,
    o17x1670, o17x2212,
   o17x2318, o17x1839] q17x2f5_part_0107 q17x2f5_part_0108 q17x2f5_part_0109 q17x2f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0112 : Tree := (.leaf [o17x1539,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0113 : Tree := (.leaf [o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0114 : Tree := (.leaf [o17x2063,o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0115 : Tree := (.leaf [o17x2063,o17x2038,o17x2053,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0116 : Tree := (.split
    [o17x2269,o17x1670,o17x1671,o17x2125,o17x2318,o17x1685] q17x2f5_part_0112 q17x2f5_part_0113
    q17x2f5_part_0114 q17x2f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0117 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0119 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0120 : Tree := (.leaf [o17x2045,o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0121 : Tree := (.split
    [o17x2063,o17x1846,o17x1801,o17x2269,o17x2053,o17x2125] q17x2f5_part_0117 q17x2f5_part_0118
    q17x2f5_part_0119 q17x2f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0122 : Tree := (.leaf
    [o17x2063,o17x2038,o17x2269,o17x2320,o17x2053,o17x2125,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0123 : Tree := (.split [o17x1740, o17x1824, o17x1727,
    o17x1767, o17x1686, o17x1648, o17x1776, o17x1605,
   o17x1757, o17x2050, o17x2233, o17x1665, o17x1777, o17x1778, o17x2319, o17x2052, o17x2312,
   o17x2056, o17x2311, o17x2174] q17x2f5_part_0111 q17x2f5_part_0116 q17x2f5_part_0121
    q17x2f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0124 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0125 : Tree := (.leaf [o17x1829,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0126 : Tree := (.leaf [o17x1824,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0127 : Tree := (.leaf [o17x1824,o17x1976])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0128 : Tree := (.split [o17x2019, o17x1605] q17x2f5_part_0124
    q17x2f5_part_0125 q17x2f5_part_0126 q17x2f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0131 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0132 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0133 : Tree := (.split [o17x1792,o17x1829,o17x2038]
    q17x2f5_part_0129 q17x2f5_part_0130 q17x2f5_part_0131 q17x2f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0134 : Tree := (.leaf [o17x1792,o17x1824,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0135 : Tree := (.leaf [o17x1792,o17x1824,o17x1976])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0136 : Tree := (.split [o17x1740, o17x2063, o17x1767,
    o17x1686, o17x1594, o17x1757, o17x1972, o17x2051,
   o17x2269, o17x2237, o17x2076, o17x2124, o17x2312, o17x2125, o17x1721, o17x2058, o17x2318,
   o17x2321, o17x2059, o17x2322, o17x1751] q17x2f5_part_0128 q17x2f5_part_0133 q17x2f5_part_0134
    q17x2f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0137 : Tree := (.split [o17x1754, o17x1739, o17x1774,
    o17x1741, o17x2094, o17x1723, o17x1606, o17x1717,
   o17x1718, o17x1649, o17x1709, o17x1702, o17x1755, o17x1689, o17x1743, o17x1764, o17x2173,
   o17x2314, o17x1745, o17x1673, o17x1704, o17x1770, o17x1728, o17x1614, o17x1765, o17x2308,
   o17x1615, o17x1616, o17x1784, o17x2315, o17x1558, o17x2023, o17x1807, o17x1733, o17x1747,
   o17x1761, o17x2247, o17x2316, o17x2317] q17x2f5_part_0085 q17x2f5_part_0106 q17x2f5_part_0123
    q17x2f5_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0138 : Tree := (.leaf [o17x1740, o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0139 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0140 : Tree := (.leaf [o17x1727,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0141 : Tree := (.leaf [o17x1740,o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0142 : Tree := (.leaf [o17x1918,o17x1727,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0143 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0144 : Tree := (.split [o17x2193,o17x2069] q17x2f5_part_0140
    q17x2f5_part_0141 q17x2f5_part_0142 q17x2f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0145 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0146 : Tree := (.split [o17x1590, o17x1833, o17x1636,
    o17x2099, o17x1821, o17x1921,
   o17x1922, o17x2068, o17x2050, o17x1801, o17x1837, o17x1610, o17x1632, o17x2244, o17x2313,
   o17x1942, o17x1838, o17x1641, o17x1671, o17x2301, o17x1907, o17x2100, o17x2148, o17x2304,
   o17x1969] q17x2f5_part_0138 q17x2f5_part_0139 q17x2f5_part_0144 q17x2f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0147 : Tree := (.leaf [o17x1590, o17x1833, o17x1636,
    o17x1821, o17x1686, o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0148 : Tree := (.leaf
    [o17x1590,o17x1754,o17x1636,o17x1686,o17x2196,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0149 : Tree := (.leaf
    [o17x1590,o17x1833,o17x1636,o17x1934,o17x1821,o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0150 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0151 : Tree := (.leaf [o17x1636,o17x1774])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0152 : Tree := (.leaf [o17x1801,o17x2197,o17x2330])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0153 : Tree := (.leaf [o17x2078,o17x1782,o17x2330])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0154 : Tree := (.split [o17x1833, o17x1934, o17x1821,
    o17x1686, o17x1823, o17x2000, o17x2268, o17x2329,
   o17x1809] q17x2f5_part_0150 q17x2f5_part_0151 q17x2f5_part_0152 q17x2f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0155 : Tree := (.split [o17x2327, o17x1740, o17x2063,
    o17x1776, o17x2033, o17x1818, o17x1723, o17x1605,
   o17x1922, o17x2050, o17x1665, o17x1820, o17x2064, o17x1837, o17x2242, o17x1755, o17x1632,
   o17x2313, o17x1838, o17x1898, o17x1804, o17x1641, o17x1714, o17x2052, o17x2308, o17x2056,
   o17x2023, o17x2328, o17x2167, o17x2069, o17x1971, o17x2311, o17x2304, o17x2036, o17x1969,
   o17x2067] q17x2f5_part_0147 q17x2f5_part_0148 q17x2f5_part_0149 q17x2f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0156 : Tree := (.leaf [o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0158 : Tree := (.leaf [o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0159 : Tree := (.leaf [o17x2067])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0160 : Tree := (.split [o17x1590] q17x2f5_part_0156
    q17x2f5_part_0157 q17x2f5_part_0158 q17x2f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0161 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0162 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0163 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0164 : Tree := (.leaf [o17x1801,o17x2084])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0165 : Tree := (.split
    [o17x2327,o17x2063,o17x1818,o17x2050,o17x2167,o17x2067] q17x2f5_part_0161 q17x2f5_part_0162
    q17x2f5_part_0163 q17x2f5_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0169 : Tree := (.leaf [o17x2063])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0170 : Tree := (.split [o17x1625,o17x2067] q17x2f5_part_0166
    q17x2f5_part_0167 q17x2f5_part_0168 q17x2f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0171 : Tree := (.leaf [o17x1818,o17x2167])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0172 : Tree := (.leaf [o17x1818,o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0173 : Tree := (.leaf [o17x1896,o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0174 : Tree := (.leaf [o17x1818,o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0175 : Tree := (.split
    [o17x2091,o17x2063,o17x2050,o17x2084,o17x2097,o17x2067] q17x2f5_part_0171 q17x2f5_part_0172
    q17x2f5_part_0173 q17x2f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0176 : Tree := (.split [o17x1833, o17x1918, o17x2099,
    o17x1821, o17x1960, o17x1823, o17x1922, o17x2196,
   o17x1817, o17x2068, o17x2003, o17x1942, o17x1898, o17x1641, o17x1728, o17x2319, o17x2058,
   o17x2193, o17x2100, o17x2331, o17x2181, o17x2148, o17x1948, o17x1809, o17x2069, o17x1931,
   o17x1760, o17x2332, o17x2036, o17x2168, o17x1969, o17x1840, o17x1815] q17x2f5_part_0160
    q17x2f5_part_0165 q17x2f5_part_0170 q17x2f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0178 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0179 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0180 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0181 : Tree := (.split [o17x2327, o17x1801,
   o17x1942, o17x1838, o17x2197, o17x1969] q17x2f5_part_0177 q17x2f5_part_0178 q17x2f5_part_0179
    q17x2f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0182 : Tree := (.leaf [o17x1665,o17x2197])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0183 : Tree := (.leaf [o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0184 : Tree := (.leaf [o17x1960,o17x1912])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0185 : Tree := (.leaf [o17x1960,o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0186 : Tree := (.split [o17x2327,o17x2268,o17x1896,o17x1838]
    q17x2f5_part_0182 q17x2f5_part_0183 q17x2f5_part_0184 q17x2f5_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0188 : Tree := (.leaf [o17x2037])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0189 : Tree := (.leaf [o17x2097])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0190 : Tree := (.leaf [o17x2037,o17x2097])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0191 : Tree := (.split
    [o17x2327,o17x1960,o17x1942,o17x1896,o17x1840] q17x2f5_part_0187 q17x2f5_part_0188
    q17x2f5_part_0189 q17x2f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0192 : Tree := (.leaf
    [o17x1767,o17x1686,o17x1960,o17x2019,o17x2037,o17x1896,o17x1791,o17x1912])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0193 : Tree := (.split [o17x1833, o17x1918, o17x1740,
    o17x2063, o17x1821, o17x1776, o17x1823, o17x2033,
   o17x1818, o17x1723, o17x2000, o17x2196, o17x2078, o17x2068, o17x2050, o17x2003, o17x2313,
   o17x1898, o17x2081, o17x2308, o17x2061, o17x2083, o17x2328, o17x1809, o17x2069, o17x2087,
   o17x1971, o17x2311, o17x2332, o17x2168, o17x2067, o17x1815] q17x2f5_part_0181 q17x2f5_part_0186
    q17x2f5_part_0191 q17x2f5_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0194 : Tree := (.split [o17x2045, o17x2188, o17x1824,
    o17x1846, o17x1648, o17x2094, o17x1633, o17x1936,
   o17x1718, o17x1967, o17x2035, o17x1803, o17x1819, o17x1745, o17x2150, o17x2166, o17x2323,
   o17x2324, o17x1765, o17x1766, o17x2312, o17x2325, o17x2248, o17x2192, o17x2180, o17x2088,
   o17x2102, o17x2089, o17x1839, o17x2326, o17x2093, o17x1957, o17x2189, o17x2016, o17x2177,
   o17x1929, o17x2090] q17x2f5_part_0146 q17x2f5_part_0155 q17x2f5_part_0176 q17x2f5_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0195 : Tree := (.leaf [o17x1754, o17x1739, o17x1774,
    o17x1648, o17x1717,
   o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0196 : Tree := (.leaf
    [o17x1754,o17x1739,o17x1792,o17x1774,o17x1648,o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0197 : Tree := (.leaf [o17x1636, o17x2327])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0198 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0199 : Tree := (.leaf [o17x2323,o17x2328])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0200 : Tree := (.leaf [o17x1717,o17x2269,o17x2323])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0201 : Tree := (.split [o17x1754, o17x2122, o17x1792,
    o17x1648, o17x2196, o17x1786, o17x1966, o17x1782,
   o17x2338] q17x2f5_part_0197 q17x2f5_part_0198 q17x2f5_part_0199 q17x2f5_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0202 : Tree := (.leaf
    [o17x1754,o17x1739,o17x2122,o17x1792,o17x1774,o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0203 : Tree := (.split [o17x2045, o17x2336, o17x1824,
    o17x2094, o17x1723, o17x1605,
   o17x2049, o17x1757, o17x1718, o17x1953, o17x1719, o17x1665, o17x1820, o17x1972, o17x1940,
   o17x1755, o17x1743, o17x2320, o17x1838, o17x2172, o17x1804, o17x1673, o17x1714, o17x2052,
   o17x2238, o17x2308, o17x2312, o17x2056, o17x2061, o17x2023, o17x2024, o17x2069, o17x1971,
   o17x2304, o17x2337, o17x1969] q17x2f5_part_0195 q17x2f5_part_0196 q17x2f5_part_0201
    q17x2f5_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0204 : Tree := (.leaf [o17x1824, o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0205 : Tree := (.leaf [o17x1824,o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0206 : Tree := (.leaf [o17x1824,o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0207 : Tree := (.leaf [o17x1824,o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0208 : Tree := (.leaf [o17x1711,o17x2251])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0209 : Tree := (.leaf [o17x1824,o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0210 : Tree := (.leaf [o17x1968,o17x1711,o17x2251])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0211 : Tree := (.split [o17x2052,o17x2265] q17x2f5_part_0207
    q17x2f5_part_0208 q17x2f5_part_0209 q17x2f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0212 : Tree := (.split [o17x1754, o17x1739, o17x1792,
    o17x1774, o17x2047, o17x2037, o17x2094, o17x1717,
   o17x1757, o17x1972, o17x2114, o17x1939, o17x2269, o17x1755, o17x1689, o17x1743, o17x2173,
   o17x2314, o17x1673, o17x1704, o17x1782, o17x2308, o17x2023, o17x2106, o17x2059] q17x2f5_part_0204
    q17x2f5_part_0205 q17x2f5_part_0206 q17x2f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0213 : Tree := (.leaf [o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0214 : Tree := (.leaf [o17x1605,o17x2269])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0215 : Tree := (.leaf [o17x1960,o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0216 : Tree := (.leaf [o17x2019,o17x2007])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0217 : Tree := (.split [o17x2336, o17x2196,
   o17x1932, o17x1755] q17x2f5_part_0213 q17x2f5_part_0214 q17x2f5_part_0215 q17x2f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0218 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0220 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0221 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0222 : Tree := (.split
    [o17x2336,o17x1717,o17x1939,o17x2269,o17x1755,o17x2023] q17x2f5_part_0218 q17x2f5_part_0219
    q17x2f5_part_0220 q17x2f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0223 : Tree := (.leaf
    [o17x1846,o17x1960,o17x2019,o17x1648,o17x2068,o17x1932,o17x2007,o17x1815])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0224 : Tree := (.leaf [o17x2068])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0226 : Tree := (.leaf [o17x2068,o17x2040])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0227 : Tree := (.leaf [o17x2040])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0228 : Tree := (.split
    [o17x2336,o17x2019,o17x1939,o17x1932,o17x1775] q17x2f5_part_0224 q17x2f5_part_0225
    q17x2f5_part_0226 q17x2f5_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0229 : Tree := (.split [o17x1754, o17x1968, o17x2045,
    o17x1792, o17x1824, o17x1999, o17x2037, o17x2094,
   o17x1786, o17x1718, o17x1953, o17x1719, o17x1966, o17x1820, o17x2268, o17x1940, o17x2320,
   o17x1962, o17x2005, o17x1782, o17x2052, o17x2055, o17x2312, o17x2056, o17x1791, o17x2061,
   o17x2339, o17x2240, o17x2304, o17x2337, o17x2017, o17x2067] q17x2f5_part_0217 q17x2f5_part_0222
    q17x2f5_part_0223 q17x2f5_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0230 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0231 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0232 : Tree := (.leaf [o17x1717,o17x2010])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0233 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0234 : Tree := (.split [o17x2045,
   o17x2336, o17x2094, o17x1719, o17x2238, o17x2061] q17x2f5_part_0230 q17x2f5_part_0231
    q17x2f5_part_0232 q17x2f5_part_0233)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0236 : Tree := (.leaf [o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0237 : Tree := (.leaf [o17x2061])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0238 : Tree := (.leaf [o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0239 : Tree := (.split [o17x1739] q17x2f5_part_0235
    q17x2f5_part_0236 q17x2f5_part_0237 q17x2f5_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0240 : Tree := (.leaf [o17x1719,o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0241 : Tree := (.leaf [o17x1719,o17x2238])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0242 : Tree := (.leaf [o17x1719,o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0243 : Tree := (.leaf [o17x1932,o17x2057])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0244 : Tree := (.split
    [o17x2045,o17x2048,o17x2094,o17x2010,o17x2040,o17x2061] q17x2f5_part_0240 q17x2f5_part_0241
    q17x2f5_part_0242 q17x2f5_part_0243)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0247 : Tree := (.leaf [o17x2045])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0249 : Tree := (.split [o17x1710,o17x2061] q17x2f5_part_0245
    q17x2f5_part_0246 q17x2f5_part_0247 q17x2f5_part_0248)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0250 : Tree := (.split [o17x1754, o17x1968, o17x1792,
    o17x2047, o17x2019, o17x2037, o17x1762, o17x1786,
   o17x1972, o17x2268, o17x1939, o17x1940, o17x1962, o17x1673, o17x1782, o17x2052, o17x2252,
   o17x2220, o17x2116, o17x2340, o17x2011, o17x1845, o17x1775, o17x1791, o17x2023, o17x2024,
   o17x2339, o17x2240, o17x2307, o17x1827, o17x2265, o17x2059, o17x2016] q17x2f5_part_0234
    q17x2f5_part_0239 q17x2f5_part_0244 q17x2f5_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0251 : Tree := (.split [o17x2260, o17x1740, o17x2063,
    o17x1767, o17x1686, o17x1776, o17x2050, o17x2051,
   o17x1702, o17x2038, o17x1713, o17x1954, o17x1836, o17x2222, o17x2237, o17x1720, o17x2039,
   o17x2053, o17x2263, o17x1765, o17x2077, o17x2125, o17x2261, o17x2248, o17x2058, o17x2333,
   o17x2013, o17x2043, o17x2334, o17x2330, o17x1747, o17x2311, o17x1839, o17x2335, o17x2177,
   o17x2264, o17x2255] q17x2f5_part_0203 q17x2f5_part_0212 q17x2f5_part_0229 q17x2f5_part_0250)
/-- Generated certificate helper. -/
noncomputable def q17x2f5_part_0252 : Tree := (.split [] q17x2f5_part_0068 q17x2f5_part_0137
    q17x2f5_part_0194 q17x2f5_part_0251)

/-- Generated certificate tree. -/
noncomputable def q17x2f5 : Tree := q17x2f5_part_0252
theorem okq17x2f5 : (covered 17 dirs17 (1, 0, 3) (0, 0, -1) (1, 1, 0) q17x2f5 |||
  (sunMask% [
      "1000000001z224/52a8000010000008000001000az274/208z37/4000000002z185/1021z49/1z",
      "34/108z11/1z16/4008000104z210/cz29/2z16/4z123/1z110/4z259/811z38/8z39/9z17/400",
      "00000401z21/42z36/110000000002z28/8z67/4z109/1z200/1z93/8z493/1002z188/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
