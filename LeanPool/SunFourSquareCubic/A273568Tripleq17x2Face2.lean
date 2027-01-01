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


/-- Subdivision tree `q17x2f2` for the tripleq17x2face2 case. -/
noncomputable def q17x2f2Part0000 : Tree := (.leaf [o17x1589, o17x1567, o17x1568,
    o17x1537, o17x1569])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0001 : Tree := (.leaf [o17x1567, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0002 : Tree := (.leaf [o17x1567,o17x1819,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0003 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0004 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0005 : Tree := (.split [o17x1589, o17x1537, o17x1602,
    o17x1821, o17x1538, o17x1921, o17x1817, o17x2068,
   o17x1801, o17x1591, o17x1688, o17x1632, o17x1549, o17x1926, o17x1813, o17x2148, o17x1584,
   o17x1593, o17x1588, o17x1789, o17x1810, o17x1811] q17x2f2Part0001 q17x2f2Part0002
    q17x2f2Part0003 q17x2f2Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0006 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0007 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0009 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0010 : Tree := (.split [o17x1568,
   o17x1602, o17x1591, o17x1732, o17x2157, o17x1850, o17x1800] q17x2f2Part0006 q17x2f2Part0007
    q17x2f2Part0008 q17x2f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0012 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0015 : Tree := (.split [o17x1602, o17x1538, o17x1539,
    o17x1541, o17x1628, o17x1817, o17x1591, o17x2158,
   o17x2157, o17x1593, o17x1789] q17x2f2Part0011 q17x2f2Part0012 q17x2f2Part0013
    q17x2f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0016 : Tree := (.leaf [o17x2158, o17x1989,
   o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0017 : Tree := (.leaf [o17x2064,o17x1842])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0018 : Tree := (.leaf [o17x1889,o17x2064,o17x1842])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0019 : Tree := (.leaf [o17x1846,o17x2064,o17x2159])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0020 : Tree := (.split [o17x1917, o17x1934, o17x1628,
    o17x1591, o17x1732, o17x1565] q17x2f2Part0016 q17x2f2Part0017 q17x2f2Part0018
    q17x2f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0021 : Tree := (.leaf [o17x2160])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0022 : Tree := (.leaf [o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0023 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0024 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0025 : Tree := (.split
    [o17x1917,o17x1934,o17x1897,o17x2159,o17x1732,o17x1989,o17x1974] q17x2f2Part0021
    q17x2f2Part0022 q17x2f2Part0023 q17x2f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0026 : Tree := (.split [o17x1589, o17x1998, o17x1821,
    o17x1700, o17x1921, o17x2078, o17x2068, o17x1573,
   o17x2149, o17x1871, o17x1801, o17x1688, o17x1777, o17x2035, o17x1796, o17x1551, o17x1691,
   o17x1926, o17x2150, o17x2151, o17x2152, o17x2153, o17x1979, o17x2154, o17x1997, o17x2155,
   o17x1583, o17x2148, o17x1996, o17x1931, o17x2156, o17x1844, o17x1840] q17x2f2Part0010
    q17x2f2Part0015 q17x2f2Part0020 q17x2f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0027 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0028 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0029 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0030 : Tree := (.leaf [o17x2152,o17x1985])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0031 : Tree := (.split [o17x1567, o17x1868] q17x2f2Part0027
    q17x2f2Part0028 q17x2f2Part0029 q17x2f2Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0032 : Tree := (.leaf [o17x1589,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0033 : Tree := (.leaf [o17x1589,o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0034 : Tree := (.leaf [o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0035 : Tree := (.leaf [o17x1918,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0036 : Tree := (.leaf [o17x1918,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0037 : Tree := (.leaf [o17x1918,o17x1893])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0038 : Tree := (.split
    [o17x1568,o17x2165,o17x2108,o17x1868,o17x1564] q17x2f2Part0034 q17x2f2Part0035
    q17x2f2Part0036 q17x2f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0039 : Tree := (.split [o17x1917, o17x2099, o17x1569,
    o17x2161, o17x2160, o17x1571, o17x2162, o17x1573,
   o17x1871, o17x1546, o17x1575, o17x1550, o17x1651, o17x2163, o17x2159, o17x1732, o17x2151,
   o17x1554, o17x1851, o17x1850, o17x2164] q17x2f2Part0031 q17x2f2Part0032 q17x2f2Part0033
    q17x2f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0040 : Tree := (.split [o17x1590, o17x1570, o17x1823,
    o17x1794, o17x1812, o17x1574, o17x2135,
    o17x1690, o17x1802, o17x1805, o17x1830, o17x1580, o17x1601, o17x1643, o17x1705, o17x1644,
    o17x2136, o17x2137, o17x2100, o17x1646, o17x2138, o17x2139, o17x1586, o17x2140, o17x1809,
    o17x2141, o17x2142, o17x1849, o17x2143, o17x2144, o17x2145, o17x1873, o17x2146, o17x1995,
    o17x2147, o17x1816] q17x2f2Part0000 q17x2f2Part0005 q17x2f2Part0026 q17x2f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0041 : Tree := (.leaf [o17x1648,
   o17x1609, o17x1548, o17x1584])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0042 : Tree := (.leaf [o17x1648,o17x1609,o17x1548,o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0043 : Tree := (.leaf [o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0044 : Tree := (.leaf [o17x1798])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0046 : Tree := (.leaf [o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0047 : Tree := (.split [o17x1548,o17x2173,o17x2132]
    q17x2f2Part0043 q17x2f2Part0044 q17x2f2Part0045 q17x2f2Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0048 : Tree := (.leaf [o17x1648,o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0049 : Tree := (.leaf [o17x1648,o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0050 : Tree := (.leaf [o17x2173,o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0051 : Tree := (.leaf [o17x1609,o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0052 : Tree := (.split [o17x1537,o17x1777,o17x2174]
    q17x2f2Part0048 q17x2f2Part0049 q17x2f2Part0050 q17x2f2Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0053 : Tree := (.split [o17x1625, o17x1570, o17x1824,
    o17x1539, o17x1605, o17x1541, o17x2171,
   o17x1812, o17x1591, o17x1802, o17x2172, o17x1746, o17x2151, o17x1643, o17x1813, o17x1807,
   o17x1645, o17x2086, o17x2138, o17x1583, o17x1931, o17x1849, o17x1850] q17x2f2Part0041
    q17x2f2Part0042 q17x2f2Part0047 q17x2f2Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0054 : Tree := (.leaf [o17x1541, o17x2151, o17x1798,
    o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0055 : Tree := (.leaf [o17x1541])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0057 : Tree := (.leaf [o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0058 : Tree := (.leaf [o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0059 : Tree := (.split [o17x1833,o17x2151,o17x1827,o17x1849]
    q17x2f2Part0055 q17x2f2Part0056 q17x2f2Part0057 q17x2f2Part0058)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0060 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0061 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0063 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0064 : Tree := (.split [o17x1833,o17x2035,o17x2138,o17x1849]
    q17x2f2Part0060 q17x2f2Part0061 q17x2f2Part0062 q17x2f2Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0065 : Tree := (.leaf [o17x1798])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0066 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0067 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0069 : Tree := (.split [o17x2151,o17x2086,o17x2138,o17x1849]
    q17x2f2Part0065 q17x2f2Part0066 q17x2f2Part0067 q17x2f2Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0070 : Tree := (.split [o17x1590, o17x1570, o17x1824,
    o17x1648, o17x1539, o17x1633, o17x1820, o17x1701,
   o17x1802, o17x1838, o17x1671, o17x1847, o17x1979, o17x1645, o17x2175, o17x2176, o17x1583,
   o17x1706, o17x1822] q17x2f2Part0054 q17x2f2Part0059 q17x2f2Part0064 q17x2f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0071 : Tree := (.leaf [o17x1633, o17x2078, o17x1583,
    o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0072 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0075 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0076 : Tree := (.split [o17x1633,o17x1583,o17x1827]
    q17x2f2Part0072 q17x2f2Part0073 q17x2f2Part0074 q17x2f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0077 : Tree := (.leaf [o17x2078])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0078 : Tree := (.leaf [o17x1740,o17x1827])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0079 : Tree := (.leaf [o17x1706])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0080 : Tree := (.leaf [o17x2078])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0081 : Tree := (.split [o17x1633,o17x1839] q17x2f2Part0077
    q17x2f2Part0078 q17x2f2Part0079 q17x2f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0082 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0083 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0084 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0086 : Tree := (.split [o17x2078,o17x1583,o17x1931]
    q17x2f2Part0082 q17x2f2Part0083 q17x2f2Part0084 q17x2f2Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0087 : Tree := (.split [o17x1590, o17x1833, o17x1824,
    o17x1539, o17x1937, o17x1719, o17x1820, o17x2173,
   o17x1942, o17x2035, o17x1838, o17x2132, o17x1847, o17x2153, o17x1979, o17x1807, o17x1645,
   o17x2138] q17x2f2Part0071 q17x2f2Part0076 q17x2f2Part0081 q17x2f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0088 : Tree := (.leaf [o17x1602, o17x1789])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0089 : Tree := (.leaf [o17x1820,o17x2173])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0090 : Tree := (.leaf [o17x1820,o17x2173])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0091 : Tree := (.leaf [o17x1998])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0092 : Tree := (.split [o17x1570, o17x1824, o17x1937,
    o17x1541, o17x1591, o17x2151, o17x1643, o17x1807, o17x1698] q17x2f2Part0088 q17x2f2Part0089
    q17x2f2Part0090 q17x2f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0093 : Tree := (.leaf [o17x1570, o17x1746])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0094 : Tree := (.leaf [o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0095 : Tree := (.leaf [o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0096 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0097 : Tree := (.split [o17x1824, o17x1539, o17x1937,
    o17x1541, o17x1820, o17x1591, o17x2173, o17x2151,
   o17x1807] q17x2f2Part0093 q17x2f2Part0094 q17x2f2Part0095 q17x2f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0098 : Tree := (.leaf [o17x1570,
   o17x1573])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0099 : Tree := (.leaf [o17x1833,o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0100 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0101 : Tree := (.leaf [o17x1573,o17x1591,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0102 : Tree := (.split [o17x1824, o17x1937, o17x2173,
    o17x1942, o17x1807, o17x1645, o17x2177] q17x2f2Part0098 q17x2f2Part0099 q17x2f2Part0100
    q17x2f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0103 : Tree := (.leaf [o17x1998, o17x1732])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0104 : Tree := (.leaf [o17x1824,o17x2177])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0105 : Tree := (.leaf
    [o17x1942,o17x1651,o17x1807,o17x2177,o17x2178])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0106 : Tree := (.leaf [o17x1917,o17x1732])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0107 : Tree := (.split [o17x1570, o17x1937, o17x1573,
    o17x2064, o17x1591, o17x2173, o17x1643, o17x2139,
   o17x1912] q17x2f2Part0103 q17x2f2Part0104 q17x2f2Part0105 q17x2f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0108 : Tree := (.split [o17x1590, o17x2078, o17x1801,
    o17x1842, o17x2171, o17x1812, o17x1777, o17x1690,
   o17x1802, o17x2035, o17x1838, o17x2172, o17x1691, o17x2132, o17x2150, o17x1847, o17x2153,
   o17x1979, o17x2138, o17x2155, o17x1583, o17x1931, o17x1849, o17x1811, o17x1844] q17x2f2Part0092
    q17x2f2Part0097 q17x2f2Part0102 q17x2f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0109 : Tree := (.split [o17x1589, o17x2091, o17x1821,
    o17x1538, o17x1727, o17x1960, o17x1841, o17x1628,
   o17x1817, o17x2068, o17x1574, o17x1632, o17x1600, o17x1796, o17x1803, o17x1551, o17x1926,
   o17x1836, o17x1819, o17x2166, o17x2158, o17x1806, o17x2137, o17x2100, o17x1646, o17x1730,
   o17x2167, o17x1593, o17x1852, o17x2168, o17x1707, o17x1810, o17x2169, o17x1565, o17x1815,
   o17x2170] q17x2f2Part0053 q17x2f2Part0070 q17x2f2Part0087 q17x2f2Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0110 : Tree := (.leaf [o17x1917, o17x1918, o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0111 : Tree := (.leaf [o17x1570,o17x1538,o17x1591,o17x2166])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0112 : Tree := (.leaf [o17x1918,o17x2188,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0113 : Tree := (.leaf [o17x1917,o17x1918,o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0114 : Tree := (.split [o17x1934, o17x1628, o17x1573,
   o17x1574, o17x1941, o17x1690, o17x1551, o17x1897, o17x1691, o17x2177, o17x1565, o17x2187,
   o17x2178] q17x2f2Part0110 q17x2f2Part0111 q17x2f2Part0112 q17x2f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0115 : Tree := (.leaf [o17x1824,
   o17x1538, o17x1573])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0116 : Tree := (.leaf [o17x1833,o17x1538,o17x1807,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0117 : Tree := (.leaf [o17x1833,o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0118 : Tree := (.leaf [o17x1833,o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0119 : Tree := (.split [o17x1936, o17x1628, o17x1610,
    o17x1632, o17x2172, o17x1691, o17x2100, o17x1583,
   o17x2189, o17x2016, o17x2177, o17x1969, o17x1810, o17x1565, o17x2090] q17x2f2Part0115
    q17x2f2Part0116 q17x2f2Part0117 q17x2f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0124 : Tree := (.split
    [o17x1833,o17x1918,o17x1628,o17x1574,o17x2100,o17x1910,o17x2177] q17x2f2Part0120
    q17x2f2Part0121 q17x2f2Part0122 q17x2f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0125 : Tree := (.leaf [o17x1917, o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0126 : Tree := (.leaf [o17x1917,o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0127 : Tree := (.leaf [o17x1917,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0128 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0129 : Tree := (.split [o17x1918, o17x2188, o17x1978,
    o17x1936, o17x1573, o17x1954, o17x2190, o17x2177] q17x2f2Part0125 q17x2f2Part0126
    q17x2f2Part0127 q17x2f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0130 : Tree := (.split [o17x1821,
   o17x1727, o17x1960, o17x2078, o17x1842, o17x1812, o17x1796, o17x1836, o17x1651, o17x2150,
   o17x1979, o17x2184, o17x2185, o17x1931, o17x2186] q17x2f2Part0114 q17x2f2Part0119
    q17x2f2Part0124 q17x2f2Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0131 : Tree := (.leaf [o17x1538, o17x1651,
   o17x1807, o17x1645, o17x1583, o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0132 : Tree := (.leaf [o17x1538,o17x1633,o17x1645,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0133 : Tree := (.leaf [o17x1633,o17x1910])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0134 : Tree := (.leaf [o17x1691,o17x1651,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0135 : Tree := (.split [o17x1824, o17x1719, o17x1632]
    q17x2f2Part0131 q17x2f2Part0132 q17x2f2Part0133 q17x2f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0136 : Tree := (.leaf [o17x1538,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0137 : Tree := (.leaf [o17x1538,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0138 : Tree := (.leaf [o17x1718,o17x2050])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0140 : Tree := (.split
    [o17x1824,o17x1648,o17x1633,o17x1632,o17x1839] q17x2f2Part0136 q17x2f2Part0137
    q17x2f2Part0138 q17x2f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0141 : Tree := (.leaf [o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0142 : Tree := (.leaf [o17x1718,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0143 : Tree := (.leaf [o17x1918,o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0144 : Tree := (.leaf [o17x1918,o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0145 : Tree := (.split
    [o17x1824,o17x1648,o17x1633,o17x1632,o17x1910] q17x2f2Part0141 q17x2f2Part0142
    q17x2f2Part0143 q17x2f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0146 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0147 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0148 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0149 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0150 : Tree := (.split [o17x1918,o17x1910,o17x1971]
    q17x2f2Part0146 q17x2f2Part0147 q17x2f2Part0148 q17x2f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0151 : Tree := (.split [o17x1833, o17x1821, o17x1727,
    o17x1960, o17x1936, o17x1628, o17x1574, o17x1836,
   o17x2150, o17x2166, o17x1979, o17x2100, o17x2102, o17x2191, o17x2186, o17x2016, o17x2177,
   o17x1565, o17x2090] q17x2f2Part0135 q17x2f2Part0140 q17x2f2Part0145 q17x2f2Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0152 : Tree := (.leaf [o17x1574, o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0153 : Tree := (.leaf [o17x1574,o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0154 : Tree := (.leaf [o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0155 : Tree := (.leaf [o17x2079,o17x2101])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0156 : Tree := (.split [o17x2192] q17x2f2Part0152
    q17x2f2Part0153 q17x2f2Part0154 q17x2f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0161 : Tree := (.split [o17x1718,o17x1574,o17x2102]
    q17x2f2Part0157 q17x2f2Part0158 q17x2f2Part0159 q17x2f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0162 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0163 : Tree := (.leaf [o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0164 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0165 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0166 : Tree := (.split [o17x2193,o17x2192,o17x2102]
    q17x2f2Part0162 q17x2f2Part0163 q17x2f2Part0164 q17x2f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0171 : Tree := (.split [o17x1935,o17x2079,o17x2101]
    q17x2f2Part0167 q17x2f2Part0168 q17x2f2Part0169 q17x2f2Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0172 : Tree := (.split [o17x1833, o17x1918, o17x1821,
    o17x1727, o17x1960, o17x1648, o17x1936, o17x1941,
   o17x2082, o17x1813, o17x2100, o17x1948, o17x2089, o17x1931, o17x2177] q17x2f2Part0156
    q17x2f2Part0161 q17x2f2Part0166 q17x2f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0173 : Tree := (.leaf [o17x1821, o17x1573,
   o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0174 : Tree := (.leaf [o17x1836,o17x2100,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0175 : Tree := (.leaf [o17x1821,o17x2100,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0176 : Tree := (.leaf [o17x1833,o17x1883,o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0177 : Tree := (.split [o17x1917, o17x2012] q17x2f2Part0173
    q17x2f2Part0174 q17x2f2Part0175 q17x2f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0178 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0179 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0182 : Tree := (.split
    [o17x1833,o17x1821,o17x1727,o17x1978,o17x2100,o17x2089] q17x2f2Part0178 q17x2f2Part0179
    q17x2f2Part0180 q17x2f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0185 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0186 : Tree := (.leaf [o17x1883])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0187 : Tree := (.split
    [o17x1833,o17x1821,o17x2079,o17x2012,o17x2100,o17x2089] q17x2f2Part0183 q17x2f2Part0184
    q17x2f2Part0185 q17x2f2Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0188 : Tree := (.leaf [o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0189 : Tree := (.leaf [o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0190 : Tree := (.leaf [o17x2089,o17x1913])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0191 : Tree := (.leaf [o17x1913,o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0192 : Tree := (.split
    [o17x1833,o17x1917,o17x1883,o17x1896,o17x1982] q17x2f2Part0188 q17x2f2Part0189
    q17x2f2Part0190 q17x2f2Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0193 : Tree := (.split [o17x1918, o17x2188, o17x1960,
    o17x1936, o17x2078, o17x1887, o17x2080, o17x1812,
   o17x1954, o17x1941, o17x1897, o17x1651, o17x2082, o17x2194, o17x1979, o17x2185, o17x1931,
   o17x2189, o17x1969, o17x2090] q17x2f2Part0177 q17x2f2Part0182 q17x2f2Part0187
    q17x2f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0194 : Tree := (.split [o17x1589, o17x1625, o17x1922,
    o17x1937, o17x1841, o17x1953, o17x1817, o17x2068,
   o17x1966, o17x2064, o17x1837, o17x2171, o17x1962, o17x1942, o17x2035, o17x1838, o17x2179,
   o17x2132, o17x1778, o17x1847, o17x2153, o17x1646, o17x2180, o17x2138, o17x1730, o17x2181,
   o17x2088, o17x2087, o17x2182, o17x1844, o17x2028, o17x2183, o17x1731] q17x2f2Part0130
    q17x2f2Part0151 q17x2f2Part0172 q17x2f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0195 : Tree := (.leaf [o17x1570, o17x1920, o17x1935,
    o17x1893,
   o17x2034])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0196 : Tree := (.leaf [o17x1935,o17x1801,o17x2034])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0197 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0198 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0199 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0200 : Tree := (.split [o17x1570,o17x1821] q17x2f2Part0196
    q17x2f2Part0197 q17x2f2Part0198 q17x2f2Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0201 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0202 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0203 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0204 : Tree := (.leaf [o17x1920,o17x1915])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0205 : Tree := (.split [o17x1589,o17x1984] q17x2f2Part0201
    q17x2f2Part0202 q17x2f2Part0203 q17x2f2Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0206 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0207 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0210 : Tree := (.split [o17x1589,o17x1920,o17x1543]
    q17x2f2Part0206 q17x2f2Part0207 q17x2f2Part0208 q17x2f2Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0211 : Tree := (.split [o17x1590, o17x1919, o17x1978,
    o17x1573, o17x1871, o17x2171,
   o17x2046, o17x1925, o17x1896, o17x2134, o17x2137, o17x2100, o17x2202, o17x1860, o17x1949,
   o17x2203, o17x2164, o17x2029, o17x2147] q17x2f2Part0195 q17x2f2Part0200 q17x2f2Part0205
    q17x2f2Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0212 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0213 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0214 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0215 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0216 : Tree := (.split [o17x1570, o17x1978, o17x2046,
    o17x1643, o17x1989, o17x2137, o17x1949] q17x2f2Part0212 q17x2f2Part0213 q17x2f2Part0214
    q17x2f2Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0217 : Tree := (.leaf [o17x1628,o17x1688,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0218 : Tree := (.leaf [o17x1538,o17x1922,o17x1842,o17x1565])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0219 : Tree := (.leaf [o17x1919,o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0220 : Tree := (.leaf [o17x1919,o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0221 : Tree := (.split [o17x1570,o17x2064,o17x1691,o17x2154]
    q17x2f2Part0217 q17x2f2Part0218 q17x2f2Part0219 q17x2f2Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0222 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0223 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0224 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0225 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0226 : Tree := (.split [o17x1919,o17x1570,o17x1978,o17x1949]
    q17x2f2Part0222 q17x2f2Part0223 q17x2f2Part0224 q17x2f2Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0227 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0228 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0229 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0231 : Tree := (.split
    [o17x1919,o17x1978,o17x2046,o17x1551,o17x1860,o17x1949] q17x2f2Part0227 q17x2f2Part0228
    q17x2f2Part0229 q17x2f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0232 : Tree := (.split [o17x1589, o17x1590, o17x1821,
    o17x1846, o17x1960, o17x2078, o17x1841, o17x1573,
   o17x2149, o17x1542, o17x2171, o17x1812, o17x1925, o17x1838, o17x2194, o17x2100] q17x2f2Part0216
    q17x2f2Part0221 q17x2f2Part0226 q17x2f2Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0235 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0237 : Tree := (.split [o17x1883, o17x2046, o17x1984]
    q17x2f2Part0233 q17x2f2Part0234 q17x2f2Part0235 q17x2f2Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0238 : Tree := (.leaf [o17x2046,o17x2147])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0239 : Tree := (.leaf [o17x1821,o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0240 : Tree := (.leaf [o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0241 : Tree := (.leaf [o17x2046,o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0242 : Tree := (.split [o17x2188,o17x1573] q17x2f2Part0238
    q17x2f2Part0239 q17x2f2Part0240 q17x2f2Part0241)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0247 : Tree := (.split [o17x2188,o17x1883,o17x1913,o17x1982]
    q17x2f2Part0243 q17x2f2Part0244 q17x2f2Part0245 q17x2f2Part0246)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0248 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0249 : Tree := (.leaf [o17x1984,o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0250 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0251 : Tree := (.leaf [o17x1881,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0252 : Tree := (.split [o17x1883,o17x2046,o17x1982]
    q17x2f2Part0248 q17x2f2Part0249 q17x2f2Part0250 q17x2f2Part0251)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0253 : Tree := (.split [o17x1589, o17x1625, o17x1919,
    o17x1846, o17x1960, o17x1978, o17x2078, o17x1841,
   o17x1966, o17x1837, o17x1892, o17x2171, o17x1942, o17x1925, o17x1896, o17x2035, o17x1898,
   o17x1949, o17x1915] q17x2f2Part0237 q17x2f2Part0242 q17x2f2Part0247 q17x2f2Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0257 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0258 : Tree := (.split [o17x1625, o17x1935, o17x1871,
    o17x2204] q17x2f2Part0254 q17x2f2Part0255 q17x2f2Part0256 q17x2f2Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0260 : Tree := (.leaf [o17x1960])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0261 : Tree := (.leaf [o17x1960])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0263 : Tree := (.split [o17x1625,o17x1927,o17x2204,o17x2147]
    q17x2f2Part0259 q17x2f2Part0260 q17x2f2Part0261 q17x2f2Part0262)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0266 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0267 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0268 : Tree := (.split
    [o17x1625,o17x1960,o17x1885,o17x1841,o17x1898] q17x2f2Part0264 q17x2f2Part0265
    q17x2f2Part0266 q17x2f2Part0267)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0269 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0270 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0271 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0272 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0273 : Tree := (.split
    [o17x1935,o17x1898,o17x1927,o17x2205,o17x2204,o17x1930] q17x2f2Part0269 q17x2f2Part0270
    q17x2f2Part0271 q17x2f2Part0272)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0274 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1978, o17x1883, o17x1922, o17x1886, o17x2078,
   o17x1889, o17x1598, o17x1923, o17x1890, o17x1933, o17x1892, o17x2171, o17x1893, o17x2046,
   o17x1925, o17x1896, o17x2035, o17x1905, o17x1987, o17x1956, o17x1980, o17x1949, o17x1993,
   o17x1915] q17x2f2Part0258 q17x2f2Part0263 q17x2f2Part0268 q17x2f2Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0275 : Tree := (.split [o17x1917, o17x1918, o17x2099,
    o17x2195, o17x2162, o17x2196, o17x1887, o17x1796,
   o17x2197, o17x1897, o17x1926, o17x1900, o17x1651, o17x2163, o17x1578, o17x2198, o17x1851,
   o17x2152, o17x1617, o17x2199, o17x2097, o17x2200, o17x2201, o17x1985, o17x2096, o17x1931,
   o17x1961, o17x2093] q17x2f2Part0211 q17x2f2Part0232 q17x2f2Part0253 q17x2f2Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x2f2Part0276 : Tree := (.split [] q17x2f2Part0040 q17x2f2Part0109
    q17x2f2Part0194 q17x2f2Part0275)

/-- Generated certificate tree. -/
noncomputable def q17x2f2 : Tree := q17x2f2Part0276
theorem okq17x2f2 : (covered 17 dirs17 (1, 0, 3) (0, 1, 0) (1, 0, 1) q17x2f2 |||
  (sunMask% [
      "422z13/88z11/2z759/81008z825/4z99/2z14/84z15/8z15/4z37/20008002z27/82020000181",
      "z15/2z15/8404z91/80024000002z207/4z22/8z75/2a0080008z33/2z123/2z29/4z308/4z38/",
      "20d000001az13/504z171/2z100/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
