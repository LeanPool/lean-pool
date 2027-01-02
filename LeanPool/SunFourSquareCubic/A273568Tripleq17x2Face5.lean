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
noncomputable def q17x2f5Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0004 : Tree := (.split [o17x1538, o17x1711, o17x1605,
    o17x1551, o17x2100, o17x1679] q17x2f5Part0000 q17x2f5Part0001 q17x2f5Part0002
    q17x2f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0005 : Tree := (.leaf [o17x1602,o17x1679])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0006 : Tree := (.leaf [o17x1602,o17x1679])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0007 : Tree := (.leaf [o17x1551])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0009 : Tree := (.split [o17x1829,o17x1711,o17x1605,o17x1689]
    q17x2f5Part0005 q17x2f5Part0006 q17x2f5Part0007 q17x2f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0010 : Tree := (.leaf [o17x1711,o17x1646,o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0011 : Tree := (.leaf [o17x1711,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0012 : Tree := (.leaf [o17x2045,o17x2035,o17x2138,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0013 : Tree := (.leaf [o17x2045,o17x2035,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0014 : Tree := (.split [o17x1538,o17x1551,o17x2100]
    q17x2f5Part0010 q17x2f5Part0011 q17x2f5Part0012 q17x2f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0015 : Tree := (.leaf [o17x1538,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0016 : Tree := (.leaf [o17x1794,o17x1689])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0017 : Tree := (.leaf [o17x1538,o17x1718,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0018 : Tree := (.leaf [o17x1718,o17x2100])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0019 : Tree := (.split [o17x1711,o17x1605] q17x2f5Part0015
    q17x2f5Part0016 q17x2f5Part0017 q17x2f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0020 : Tree := (.split [o17x1824, o17x1846, o17x1960,
    o17x1648, o17x1539, o17x1604, o17x1665, o17x1837, o17x1600, o17x1639, o17x1796, o17x1803,
    o17x1672, o17x1779, o17x2166, o17x1845, o17x1645, o17x1825, o17x2140, o17x2306, o17x1565]
    q17x2f5Part0004 q17x2f5Part0009 q17x2f5Part0014 q17x2f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0021 : Tree := (.leaf [o17x1602, o17x1829, o17x1845])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0022 : Tree := (.leaf [o17x1602,o17x1594,o17x1794,o17x1764])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0023 : Tree := (.leaf [o17x1960,o17x1845,o17x2140,o17x1565])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0024 : Tree := (.leaf
    [o17x1594,o17x1764,o17x1771,o17x2307,o17x2144])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0025 : Tree := (.split [o17x1824, o17x1604, o17x1608,
    o17x1837, o17x1803,
   o17x1645, o17x1828] q17x2f5Part0021 q17x2f5Part0022 q17x2f5Part0023 q17x2f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0026 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0027 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0028 : Tree := (.leaf [o17x1608])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0029 : Tree := (.leaf [o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0030 : Tree := (.split
    [o17x1739,o17x1594,o17x1717,o17x1764,o17x1670] q17x2f5Part0026 q17x2f5Part0027
    q17x2f5Part0028 q17x2f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0031 : Tree := (.leaf [o17x1803,
   o17x2140])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0033 : Tree := (.leaf [o17x2140])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0035 : Tree := (.split [o17x1960, o17x1594, o17x1764,
    o17x2307, o17x1828, o17x1565, o17x2144] q17x2f5Part0031 q17x2f5Part0032 q17x2f5Part0033
    q17x2f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0036 : Tree := (.leaf
    [o17x1739,o17x1594,o17x1717,o17x1764,o17x1765,o17x2308])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0037 : Tree := (.split [o17x1711, o17x1686, o17x1648,
    o17x1539, o17x1605, o17x1606, o17x1665, o17x1689,
   o17x1743, o17x1802, o17x1672, o17x1779, o17x1746, o17x1704, o17x1770, o17x1734, o17x2069,
   o17x1747, o17x2306, o17x1685] q17x2f5Part0025 q17x2f5Part0030 q17x2f5Part0035
    q17x2f5Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0040 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0041 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0042 : Tree := (.split [o17x1821, o17x1538, o17x2035]
    q17x2f5Part0038 q17x2f5Part0039 q17x2f5Part0040 q17x2f5Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0043 : Tree := (.leaf [o17x1538,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0044 : Tree := (.leaf [o17x1740])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0045 : Tree := (.leaf [o17x1740,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0046 : Tree := (.leaf [o17x1740,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0047 : Tree := (.split [o17x1960,o17x1665] q17x2f5Part0043
    q17x2f5Part0044 q17x2f5Part0045 q17x2f5Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0048 : Tree := (.leaf [o17x1740,o17x1821,o17x1937])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0049 : Tree := (.leaf [o17x1740,o17x1821,o17x2035])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0050 : Tree := (.split [o17x2045, o17x1824, o17x1846,
    o17x1648, o17x1539, o17x1936, o17x1922, o17x1837,
   o17x2197, o17x2166, o17x2309, o17x2310, o17x1645, o17x2100, o17x2088, o17x2311, o17x1961,
   o17x2016, o17x2306, o17x1565, o17x2144] q17x2f5Part0042 q17x2f5Part0047 q17x2f5Part0048
    q17x2f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0051 : Tree := (.leaf [o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0052 : Tree := (.leaf [o17x1594,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0053 : Tree := (.leaf [o17x2045,o17x2035,o17x2100,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0054 : Tree := (.leaf [o17x2045,o17x2088])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0055 : Tree := (.split [o17x2197, o17x1779, o17x1704,
    o17x1734, o17x2306,
   o17x2144] q17x2f5Part0051 q17x2f5Part0052 q17x2f5Part0053 q17x2f5Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0056 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0057 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0058 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0059 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0060 : Tree := (.split
    [o17x1594,o17x1717,o17x1689,o17x1779,o17x2308,o17x2306,o17x2144] q17x2f5Part0056
    q17x2f5Part0057 q17x2f5Part0058 q17x2f5Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0061 : Tree := (.leaf
    [o17x2045,o17x2313,o17x2035,o17x2197,o17x2100,o17x2088,o17x2144])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0063 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0064 : Tree := (.leaf [o17x2063,o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0065 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0066 : Tree := (.split
    [o17x2045,o17x1767,o17x1717,o17x2197,o17x2088,o17x2144] q17x2f5Part0062 q17x2f5Part0063
    q17x2f5Part0064 q17x2f5Part0065)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0067 : Tree := (.split [o17x1740, o17x1824, o17x1711,
    o17x1846, o17x1686, o17x1648, o17x2162, o17x2094,
   o17x1605, o17x1718, o17x1665, o17x1837, o17x1764, o17x1770, o17x2246, o17x2312, o17x2307,
   o17x2069, o17x1971, o17x2311] q17x2f5Part0055 q17x2f5Part0060 q17x2f5Part0061
    q17x2f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0068 : Tree := (.split [o17x1590, o17x1833, o17x1636,
    o17x1776, o17x1662, o17x1700, o17x1633,
    o17x1841, o17x2050, o17x1820, o17x1701, o17x1801, o17x1610, o17x1632, o17x2244, o17x1777,
    o17x1838, o17x1836, o17x1641, o17x1778, o17x1671, o17x2301, o17x1832, o17x1766, o17x2175,
    o17x2302, o17x2303, o17x1621, o17x1827, o17x1647, o17x1706, o17x1839, o17x2304, o17x1680,
    o17x1969, o17x1699, o17x1810, o17x1785, o17x2305] q17x2f5Part0020 q17x2f5Part0037
    q17x2f5Part0050 q17x2f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0069 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0070 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0071 : Tree := (.leaf [o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0072 : Tree := (.leaf [o17x1604])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0073 : Tree := (.split [o17x1590,
   o17x1539, o17x1801, o17x1777, o17x1779] q17x2f5Part0069 q17x2f5Part0070 q17x2f5Part0071
    q17x2f5Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0074 : Tree := (.leaf [o17x1661,
   o17x1539, o17x1664, o17x1777])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0075 : Tree := (.leaf [o17x1661,o17x1538,o17x1760])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0076 : Tree := (.leaf
    [o17x1539,o17x1777,o17x2319,o17x2212,o17x1826])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0077 : Tree := (.leaf [o17x2019,o17x2207,o17x2212,o17x1760])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0078 : Tree := (.split [o17x1740, o17x1604, o17x1757,
    o17x1608, o17x1713, o17x1773, o17x1751] q17x2f5Part0074 q17x2f5Part0075 q17x2f5Part0076
    q17x2f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0079 : Tree := (.leaf
    [o17x1590,o17x1539,o17x1801,o17x1777,o17x1773,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0081 : Tree := (.leaf [o17x1713,o17x2207])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0083 : Tree := (.leaf [o17x2207])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0084 : Tree := (.split
    [o17x2019,o17x1539,o17x1777,o17x2319,o17x1773,o17x2212,o17x1721] q17x2f5Part0080
    q17x2f5Part0081 q17x2f5Part0082 q17x2f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0085 : Tree := (.split [o17x1727, o17x1686, o17x1648,
    o17x1594,
   o17x1605, o17x1665, o17x1701, o17x1712, o17x1610, o17x1632, o17x1670, o17x1778, o17x1671,
   o17x1672, o17x1746, o17x2052, o17x1766, o17x2318, o17x1734, o17x1685] q17x2f5Part0073
    q17x2f5Part0078 q17x2f5Part0079 q17x2f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0086 : Tree := (.leaf [o17x1661, o17x1753])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0087 : Tree := (.leaf [o17x1661,o17x1753])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0089 : Tree := (.leaf [o17x1622])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0090 : Tree := (.split [o17x1538, o17x1727, o17x1665,
    o17x1610] q17x2f5Part0086 q17x2f5Part0087 q17x2f5Part0088 q17x2f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0095 : Tree := (.split
    [o17x1829,o17x1727,o17x1665,o17x1622,o17x2059,o17x1753] q17x2f5Part0091 q17x2f5Part0092
    q17x2f5Part0093 q17x2f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0096 : Tree := (.leaf [o17x1664,o17x1610])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0097 : Tree := (.leaf [o17x1829,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0098 : Tree := (.leaf [o17x1776,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0099 : Tree := (.leaf [o17x1829,o17x1776,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0100 : Tree := (.split [o17x1727,o17x1665] q17x2f5Part0096
    q17x2f5Part0097 q17x2f5Part0098 q17x2f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0101 : Tree := (.leaf [o17x1727,o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0102 : Tree := (.leaf [o17x1727,o17x2219,o17x1870])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0103 : Tree := (.leaf [o17x2063,o17x2038,o17x2076])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0104 : Tree := (.leaf [o17x2063,o17x2038,o17x2076,o17x2219])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0105 : Tree := (.split [o17x1829,o17x1622,o17x2059]
    q17x2f5Part0101 q17x2f5Part0102 q17x2f5Part0103 q17x2f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0106 : Tree := (.split [o17x1740, o17x1767, o17x1686,
    o17x2019, o17x1594, o17x1605, o17x1757, o17x1608,
   o17x1713, o17x1666, o17x1626, o17x1744, o17x1670, o17x2237, o17x1746, o17x2207, o17x2212,
   o17x2318, o17x1760, o17x1751, o17x1752] q17x2f5Part0090 q17x2f5Part0095 q17x2f5Part0100
    q17x2f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0107 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0108 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0109 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0110 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0111 : Tree := (.split [o17x1539, o17x1801, o17x1610,
    o17x1670, o17x2212,
   o17x2318, o17x1839] q17x2f5Part0107 q17x2f5Part0108 q17x2f5Part0109 q17x2f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0112 : Tree := (.leaf [o17x1539,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0113 : Tree := (.leaf [o17x1751])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0114 : Tree := (.leaf [o17x2063,o17x2053])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0115 : Tree := (.leaf [o17x2063,o17x2038,o17x2053,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0116 : Tree := (.split
    [o17x2269,o17x1670,o17x1671,o17x2125,o17x2318,o17x1685] q17x2f5Part0112 q17x2f5Part0113
    q17x2f5Part0114 q17x2f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0117 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0119 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0120 : Tree := (.leaf [o17x2045,o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0121 : Tree := (.split
    [o17x2063,o17x1846,o17x1801,o17x2269,o17x2053,o17x2125] q17x2f5Part0117 q17x2f5Part0118
    q17x2f5Part0119 q17x2f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0122 : Tree := (.leaf
    [o17x2063,o17x2038,o17x2269,o17x2320,o17x2053,o17x2125,o17x2059])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0123 : Tree := (.split [o17x1740, o17x1824, o17x1727,
    o17x1767, o17x1686, o17x1648, o17x1776, o17x1605,
   o17x1757, o17x2050, o17x2233, o17x1665, o17x1777, o17x1778, o17x2319, o17x2052, o17x2312,
   o17x2056, o17x2311, o17x2174] q17x2f5Part0111 q17x2f5Part0116 q17x2f5Part0121
    q17x2f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0124 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0125 : Tree := (.leaf [o17x1829,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0126 : Tree := (.leaf [o17x1824,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0127 : Tree := (.leaf [o17x1824,o17x1976])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0128 : Tree := (.split [o17x2019, o17x1605] q17x2f5Part0124
    q17x2f5Part0125 q17x2f5Part0126 q17x2f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0131 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0132 : Tree := (.leaf [o17x1824])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0133 : Tree := (.split [o17x1792,o17x1829,o17x2038]
    q17x2f5Part0129 q17x2f5Part0130 q17x2f5Part0131 q17x2f5Part0132)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0134 : Tree := (.leaf [o17x1792,o17x1824,o17x2038])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0135 : Tree := (.leaf [o17x1792,o17x1824,o17x1976])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0136 : Tree := (.split [o17x1740, o17x2063, o17x1767,
    o17x1686, o17x1594, o17x1757, o17x1972, o17x2051,
   o17x2269, o17x2237, o17x2076, o17x2124, o17x2312, o17x2125, o17x1721, o17x2058, o17x2318,
   o17x2321, o17x2059, o17x2322, o17x1751] q17x2f5Part0128 q17x2f5Part0133 q17x2f5Part0134
    q17x2f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0137 : Tree := (.split [o17x1754, o17x1739, o17x1774,
    o17x1741, o17x2094, o17x1723, o17x1606, o17x1717,
   o17x1718, o17x1649, o17x1709, o17x1702, o17x1755, o17x1689, o17x1743, o17x1764, o17x2173,
   o17x2314, o17x1745, o17x1673, o17x1704, o17x1770, o17x1728, o17x1614, o17x1765, o17x2308,
   o17x1615, o17x1616, o17x1784, o17x2315, o17x1558, o17x2023, o17x1807, o17x1733, o17x1747,
   o17x1761, o17x2247, o17x2316, o17x2317] q17x2f5Part0085 q17x2f5Part0106 q17x2f5Part0123
    q17x2f5Part0136)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0138 : Tree := (.leaf [o17x1740, o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0139 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0140 : Tree := (.leaf [o17x1727,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0141 : Tree := (.leaf [o17x1740,o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0142 : Tree := (.leaf [o17x1918,o17x1727,o17x2179])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0143 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0144 : Tree := (.split [o17x2193,o17x2069] q17x2f5Part0140
    q17x2f5Part0141 q17x2f5Part0142 q17x2f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0145 : Tree := (.leaf [o17x1740,o17x2135])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0146 : Tree := (.split [o17x1590, o17x1833, o17x1636,
    o17x2099, o17x1821, o17x1921,
   o17x1922, o17x2068, o17x2050, o17x1801, o17x1837, o17x1610, o17x1632, o17x2244, o17x2313,
   o17x1942, o17x1838, o17x1641, o17x1671, o17x2301, o17x1907, o17x2100, o17x2148, o17x2304,
   o17x1969] q17x2f5Part0138 q17x2f5Part0139 q17x2f5Part0144 q17x2f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0147 : Tree := (.leaf [o17x1590, o17x1833, o17x1636,
    o17x1821, o17x1686, o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0148 : Tree := (.leaf
    [o17x1590,o17x1754,o17x1636,o17x1686,o17x2196,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0149 : Tree := (.leaf
    [o17x1590,o17x1833,o17x1636,o17x1934,o17x1821,o17x2196])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0150 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0151 : Tree := (.leaf [o17x1636,o17x1774])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0152 : Tree := (.leaf [o17x1801,o17x2197,o17x2330])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0153 : Tree := (.leaf [o17x2078,o17x1782,o17x2330])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0154 : Tree := (.split [o17x1833, o17x1934, o17x1821,
    o17x1686, o17x1823, o17x2000, o17x2268, o17x2329,
   o17x1809] q17x2f5Part0150 q17x2f5Part0151 q17x2f5Part0152 q17x2f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0155 : Tree := (.split [o17x2327, o17x1740, o17x2063,
    o17x1776, o17x2033, o17x1818, o17x1723, o17x1605,
   o17x1922, o17x2050, o17x1665, o17x1820, o17x2064, o17x1837, o17x2242, o17x1755, o17x1632,
   o17x2313, o17x1838, o17x1898, o17x1804, o17x1641, o17x1714, o17x2052, o17x2308, o17x2056,
   o17x2023, o17x2328, o17x2167, o17x2069, o17x1971, o17x2311, o17x2304, o17x2036, o17x1969,
   o17x2067] q17x2f5Part0147 q17x2f5Part0148 q17x2f5Part0149 q17x2f5Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0156 : Tree := (.leaf [o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0158 : Tree := (.leaf [o17x1727])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0159 : Tree := (.leaf [o17x2067])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0160 : Tree := (.split [o17x1590] q17x2f5Part0156
    q17x2f5Part0157 q17x2f5Part0158 q17x2f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0161 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0162 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0163 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0164 : Tree := (.leaf [o17x1801,o17x2084])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0165 : Tree := (.split
    [o17x2327,o17x2063,o17x1818,o17x2050,o17x2167,o17x2067] q17x2f5Part0161 q17x2f5Part0162
    q17x2f5Part0163 q17x2f5Part0164)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0169 : Tree := (.leaf [o17x2063])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0170 : Tree := (.split [o17x1625,o17x2067] q17x2f5Part0166
    q17x2f5Part0167 q17x2f5Part0168 q17x2f5Part0169)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0171 : Tree := (.leaf [o17x1818,o17x2167])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0172 : Tree := (.leaf [o17x1818,o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0173 : Tree := (.leaf [o17x1896,o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0174 : Tree := (.leaf [o17x1818,o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0175 : Tree := (.split
    [o17x2091,o17x2063,o17x2050,o17x2084,o17x2097,o17x2067] q17x2f5Part0171 q17x2f5Part0172
    q17x2f5Part0173 q17x2f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0176 : Tree := (.split [o17x1833, o17x1918, o17x2099,
    o17x1821, o17x1960, o17x1823, o17x1922, o17x2196,
   o17x1817, o17x2068, o17x2003, o17x1942, o17x1898, o17x1641, o17x1728, o17x2319, o17x2058,
   o17x2193, o17x2100, o17x2331, o17x2181, o17x2148, o17x1948, o17x1809, o17x2069, o17x1931,
   o17x1760, o17x2332, o17x2036, o17x2168, o17x1969, o17x1840, o17x1815] q17x2f5Part0160
    q17x2f5Part0165 q17x2f5Part0170 q17x2f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0178 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0179 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0180 : Tree := (.leaf [o17x1896])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0181 : Tree := (.split [o17x2327, o17x1801,
   o17x1942, o17x1838, o17x2197, o17x1969] q17x2f5Part0177 q17x2f5Part0178 q17x2f5Part0179
    q17x2f5Part0180)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0182 : Tree := (.leaf [o17x1665,o17x2197])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0183 : Tree := (.leaf [o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0184 : Tree := (.leaf [o17x1960,o17x1912])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0185 : Tree := (.leaf [o17x1960,o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0186 : Tree := (.split [o17x2327,o17x2268,o17x1896,o17x1838]
    q17x2f5Part0182 q17x2f5Part0183 q17x2f5Part0184 q17x2f5Part0185)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0188 : Tree := (.leaf [o17x2037])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0189 : Tree := (.leaf [o17x2097])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0190 : Tree := (.leaf [o17x2037,o17x2097])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0191 : Tree := (.split
    [o17x2327,o17x1960,o17x1942,o17x1896,o17x1840] q17x2f5Part0187 q17x2f5Part0188
    q17x2f5Part0189 q17x2f5Part0190)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0192 : Tree := (.leaf
    [o17x1767,o17x1686,o17x1960,o17x2019,o17x2037,o17x1896,o17x1791,o17x1912])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0193 : Tree := (.split [o17x1833, o17x1918, o17x1740,
    o17x2063, o17x1821, o17x1776, o17x1823, o17x2033,
   o17x1818, o17x1723, o17x2000, o17x2196, o17x2078, o17x2068, o17x2050, o17x2003, o17x2313,
   o17x1898, o17x2081, o17x2308, o17x2061, o17x2083, o17x2328, o17x1809, o17x2069, o17x2087,
   o17x1971, o17x2311, o17x2332, o17x2168, o17x2067, o17x1815] q17x2f5Part0181 q17x2f5Part0186
    q17x2f5Part0191 q17x2f5Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0194 : Tree := (.split [o17x2045, o17x2188, o17x1824,
    o17x1846, o17x1648, o17x2094, o17x1633, o17x1936,
   o17x1718, o17x1967, o17x2035, o17x1803, o17x1819, o17x1745, o17x2150, o17x2166, o17x2323,
   o17x2324, o17x1765, o17x1766, o17x2312, o17x2325, o17x2248, o17x2192, o17x2180, o17x2088,
   o17x2102, o17x2089, o17x1839, o17x2326, o17x2093, o17x1957, o17x2189, o17x2016, o17x2177,
   o17x1929, o17x2090] q17x2f5Part0146 q17x2f5Part0155 q17x2f5Part0176 q17x2f5Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0195 : Tree := (.leaf [o17x1754, o17x1739, o17x1774,
    o17x1648, o17x1717,
   o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0196 : Tree := (.leaf
    [o17x1754,o17x1739,o17x1792,o17x1774,o17x1648,o17x2268])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0197 : Tree := (.leaf [o17x1636, o17x2327])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0198 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0199 : Tree := (.leaf [o17x2323,o17x2328])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0200 : Tree := (.leaf [o17x1717,o17x2269,o17x2323])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0201 : Tree := (.split [o17x1754, o17x2122, o17x1792,
    o17x1648, o17x2196, o17x1786, o17x1966, o17x1782,
   o17x2338] q17x2f5Part0197 q17x2f5Part0198 q17x2f5Part0199 q17x2f5Part0200)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0202 : Tree := (.leaf
    [o17x1754,o17x1739,o17x2122,o17x1792,o17x1774,o17x1717])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0203 : Tree := (.split [o17x2045, o17x2336, o17x1824,
    o17x2094, o17x1723, o17x1605,
   o17x2049, o17x1757, o17x1718, o17x1953, o17x1719, o17x1665, o17x1820, o17x1972, o17x1940,
   o17x1755, o17x1743, o17x2320, o17x1838, o17x2172, o17x1804, o17x1673, o17x1714, o17x2052,
   o17x2238, o17x2308, o17x2312, o17x2056, o17x2061, o17x2023, o17x2024, o17x2069, o17x1971,
   o17x2304, o17x2337, o17x1969] q17x2f5Part0195 q17x2f5Part0196 q17x2f5Part0201
    q17x2f5Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0204 : Tree := (.leaf [o17x1824, o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0205 : Tree := (.leaf [o17x1824,o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0206 : Tree := (.leaf [o17x1824,o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0207 : Tree := (.leaf [o17x1824,o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0208 : Tree := (.leaf [o17x1711,o17x2251])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0209 : Tree := (.leaf [o17x1824,o17x2206])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0210 : Tree := (.leaf [o17x1968,o17x1711,o17x2251])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0211 : Tree := (.split [o17x2052,o17x2265] q17x2f5Part0207
    q17x2f5Part0208 q17x2f5Part0209 q17x2f5Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0212 : Tree := (.split [o17x1754, o17x1739, o17x1792,
    o17x1774, o17x2047, o17x2037, o17x2094, o17x1717,
   o17x1757, o17x1972, o17x2114, o17x1939, o17x2269, o17x1755, o17x1689, o17x1743, o17x2173,
   o17x2314, o17x1673, o17x1704, o17x1782, o17x2308, o17x2023, o17x2106, o17x2059] q17x2f5Part0204
    q17x2f5Part0205 q17x2f5Part0206 q17x2f5Part0211)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0213 : Tree := (.leaf [o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0214 : Tree := (.leaf [o17x1605,o17x2269])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0215 : Tree := (.leaf [o17x1960,o17x2019])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0216 : Tree := (.leaf [o17x2019,o17x2007])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0217 : Tree := (.split [o17x2336, o17x2196,
   o17x1932, o17x1755] q17x2f5Part0213 q17x2f5Part0214 q17x2f5Part0215 q17x2f5Part0216)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0218 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0220 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0221 : Tree := (.leaf [o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0222 : Tree := (.split
    [o17x2336,o17x1717,o17x1939,o17x2269,o17x1755,o17x2023] q17x2f5Part0218 q17x2f5Part0219
    q17x2f5Part0220 q17x2f5Part0221)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0223 : Tree := (.leaf
    [o17x1846,o17x1960,o17x2019,o17x1648,o17x2068,o17x1932,o17x2007,o17x1815])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0224 : Tree := (.leaf [o17x2068])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0226 : Tree := (.leaf [o17x2068,o17x2040])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0227 : Tree := (.leaf [o17x2040])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0228 : Tree := (.split
    [o17x2336,o17x2019,o17x1939,o17x1932,o17x1775] q17x2f5Part0224 q17x2f5Part0225
    q17x2f5Part0226 q17x2f5Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0229 : Tree := (.split [o17x1754, o17x1968, o17x2045,
    o17x1792, o17x1824, o17x1999, o17x2037, o17x2094,
   o17x1786, o17x1718, o17x1953, o17x1719, o17x1966, o17x1820, o17x2268, o17x1940, o17x2320,
   o17x1962, o17x2005, o17x1782, o17x2052, o17x2055, o17x2312, o17x2056, o17x1791, o17x2061,
   o17x2339, o17x2240, o17x2304, o17x2337, o17x2017, o17x2067] q17x2f5Part0217 q17x2f5Part0222
    q17x2f5Part0223 q17x2f5Part0228)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0230 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0231 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0232 : Tree := (.leaf [o17x1717,o17x2010])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0233 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0234 : Tree := (.split [o17x2045,
   o17x2336, o17x2094, o17x1719, o17x2238, o17x2061] q17x2f5Part0230 q17x2f5Part0231
    q17x2f5Part0232 q17x2f5Part0233)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0236 : Tree := (.leaf [o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0237 : Tree := (.leaf [o17x2061])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0238 : Tree := (.leaf [o17x1711])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0239 : Tree := (.split [o17x1739] q17x2f5Part0235
    q17x2f5Part0236 q17x2f5Part0237 q17x2f5Part0238)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0240 : Tree := (.leaf [o17x1719,o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0241 : Tree := (.leaf [o17x1719,o17x2238])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0242 : Tree := (.leaf [o17x1719,o17x1932])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0243 : Tree := (.leaf [o17x1932,o17x2057])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0244 : Tree := (.split
    [o17x2045,o17x2048,o17x2094,o17x2010,o17x2040,o17x2061] q17x2f5Part0240 q17x2f5Part0241
    q17x2f5Part0242 q17x2f5Part0243)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0247 : Tree := (.leaf [o17x2045])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0249 : Tree := (.split [o17x1710,o17x2061] q17x2f5Part0245
    q17x2f5Part0246 q17x2f5Part0247 q17x2f5Part0248)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0250 : Tree := (.split [o17x1754, o17x1968, o17x1792,
    o17x2047, o17x2019, o17x2037, o17x1762, o17x1786,
   o17x1972, o17x2268, o17x1939, o17x1940, o17x1962, o17x1673, o17x1782, o17x2052, o17x2252,
   o17x2220, o17x2116, o17x2340, o17x2011, o17x1845, o17x1775, o17x1791, o17x2023, o17x2024,
   o17x2339, o17x2240, o17x2307, o17x1827, o17x2265, o17x2059, o17x2016] q17x2f5Part0234
    q17x2f5Part0239 q17x2f5Part0244 q17x2f5Part0249)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0251 : Tree := (.split [o17x2260, o17x1740, o17x2063,
    o17x1767, o17x1686, o17x1776, o17x2050, o17x2051,
   o17x1702, o17x2038, o17x1713, o17x1954, o17x1836, o17x2222, o17x2237, o17x1720, o17x2039,
   o17x2053, o17x2263, o17x1765, o17x2077, o17x2125, o17x2261, o17x2248, o17x2058, o17x2333,
   o17x2013, o17x2043, o17x2334, o17x2330, o17x1747, o17x2311, o17x1839, o17x2335, o17x2177,
   o17x2264, o17x2255] q17x2f5Part0203 q17x2f5Part0212 q17x2f5Part0229 q17x2f5Part0250)
/-- Generated certificate helper. -/
noncomputable def q17x2f5Part0252 : Tree := (.split [] q17x2f5Part0068 q17x2f5Part0137
    q17x2f5Part0194 q17x2f5Part0251)

/-- Generated certificate tree. -/
noncomputable def q17x2f5 : Tree := q17x2f5Part0252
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
