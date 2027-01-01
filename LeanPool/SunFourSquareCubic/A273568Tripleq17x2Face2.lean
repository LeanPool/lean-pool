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
noncomputable def q17x2f2_part_0000 : Tree := (.leaf [o17x1589, o17x1567, o17x1568,
    o17x1537, o17x1569])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0001 : Tree := (.leaf [o17x1567, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0002 : Tree := (.leaf [o17x1567,o17x1819,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0003 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0004 : Tree := (.leaf [o17x1567,o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0005 : Tree := (.split [o17x1589, o17x1537, o17x1602,
    o17x1821, o17x1538, o17x1921, o17x1817, o17x2068,
   o17x1801, o17x1591, o17x1688, o17x1632, o17x1549, o17x1926, o17x1813, o17x2148, o17x1584,
   o17x1593, o17x1588, o17x1789, o17x1810, o17x1811] q17x2f2_part_0001 q17x2f2_part_0002
    q17x2f2_part_0003 q17x2f2_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0006 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0007 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0009 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0010 : Tree := (.split [o17x1568,
   o17x1602, o17x1591, o17x1732, o17x2157, o17x1850, o17x1800] q17x2f2_part_0006 q17x2f2_part_0007
    q17x2f2_part_0008 q17x2f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0011 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0012 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0015 : Tree := (.split [o17x1602, o17x1538, o17x1539,
    o17x1541, o17x1628, o17x1817, o17x1591, o17x2158,
   o17x2157, o17x1593, o17x1789] q17x2f2_part_0011 q17x2f2_part_0012 q17x2f2_part_0013
    q17x2f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0016 : Tree := (.leaf [o17x2158, o17x1989,
   o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0017 : Tree := (.leaf [o17x2064,o17x1842])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0018 : Tree := (.leaf [o17x1889,o17x2064,o17x1842])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0019 : Tree := (.leaf [o17x1846,o17x2064,o17x2159])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0020 : Tree := (.split [o17x1917, o17x1934, o17x1628,
    o17x1591, o17x1732, o17x1565] q17x2f2_part_0016 q17x2f2_part_0017 q17x2f2_part_0018
    q17x2f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0021 : Tree := (.leaf [o17x2160])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0022 : Tree := (.leaf [o17x2157])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0023 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0024 : Tree := (.leaf [o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0025 : Tree := (.split
    [o17x1917,o17x1934,o17x1897,o17x2159,o17x1732,o17x1989,o17x1974] q17x2f2_part_0021
    q17x2f2_part_0022 q17x2f2_part_0023 q17x2f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0026 : Tree := (.split [o17x1589, o17x1998, o17x1821,
    o17x1700, o17x1921, o17x2078, o17x2068, o17x1573,
   o17x2149, o17x1871, o17x1801, o17x1688, o17x1777, o17x2035, o17x1796, o17x1551, o17x1691,
   o17x1926, o17x2150, o17x2151, o17x2152, o17x2153, o17x1979, o17x2154, o17x1997, o17x2155,
   o17x1583, o17x2148, o17x1996, o17x1931, o17x2156, o17x1844, o17x1840] q17x2f2_part_0010
    q17x2f2_part_0015 q17x2f2_part_0020 q17x2f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0027 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0028 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0029 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0030 : Tree := (.leaf [o17x2152,o17x1985])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0031 : Tree := (.split [o17x1567, o17x1868] q17x2f2_part_0027
    q17x2f2_part_0028 q17x2f2_part_0029 q17x2f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0032 : Tree := (.leaf [o17x1589,o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0033 : Tree := (.leaf [o17x1589,o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0034 : Tree := (.leaf [o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0035 : Tree := (.leaf [o17x1918,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0036 : Tree := (.leaf [o17x1918,o17x1801])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0037 : Tree := (.leaf [o17x1918,o17x1893])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0038 : Tree := (.split
    [o17x1568,o17x2165,o17x2108,o17x1868,o17x1564] q17x2f2_part_0034 q17x2f2_part_0035
    q17x2f2_part_0036 q17x2f2_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0039 : Tree := (.split [o17x1917, o17x2099, o17x1569,
    o17x2161, o17x2160, o17x1571, o17x2162, o17x1573,
   o17x1871, o17x1546, o17x1575, o17x1550, o17x1651, o17x2163, o17x2159, o17x1732, o17x2151,
   o17x1554, o17x1851, o17x1850, o17x2164] q17x2f2_part_0031 q17x2f2_part_0032 q17x2f2_part_0033
    q17x2f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0040 : Tree := (.split [o17x1590, o17x1570, o17x1823,
    o17x1794, o17x1812, o17x1574, o17x2135,
    o17x1690, o17x1802, o17x1805, o17x1830, o17x1580, o17x1601, o17x1643, o17x1705, o17x1644,
    o17x2136, o17x2137, o17x2100, o17x1646, o17x2138, o17x2139, o17x1586, o17x2140, o17x1809,
    o17x2141, o17x2142, o17x1849, o17x2143, o17x2144, o17x2145, o17x1873, o17x2146, o17x1995,
    o17x2147, o17x1816] q17x2f2_part_0000 q17x2f2_part_0005 q17x2f2_part_0026 q17x2f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0041 : Tree := (.leaf [o17x1648,
   o17x1609, o17x1548, o17x1584])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0042 : Tree := (.leaf [o17x1648,o17x1609,o17x1548,o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0043 : Tree := (.leaf [o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0044 : Tree := (.leaf [o17x1798])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0046 : Tree := (.leaf [o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0047 : Tree := (.split [o17x1548,o17x2173,o17x2132]
    q17x2f2_part_0043 q17x2f2_part_0044 q17x2f2_part_0045 q17x2f2_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0048 : Tree := (.leaf [o17x1648,o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0049 : Tree := (.leaf [o17x1648,o17x1609])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0050 : Tree := (.leaf [o17x2173,o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0051 : Tree := (.leaf [o17x1609,o17x2153])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0052 : Tree := (.split [o17x1537,o17x1777,o17x2174]
    q17x2f2_part_0048 q17x2f2_part_0049 q17x2f2_part_0050 q17x2f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0053 : Tree := (.split [o17x1625, o17x1570, o17x1824,
    o17x1539, o17x1605, o17x1541, o17x2171,
   o17x1812, o17x1591, o17x1802, o17x2172, o17x1746, o17x2151, o17x1643, o17x1813, o17x1807,
   o17x1645, o17x2086, o17x2138, o17x1583, o17x1931, o17x1849, o17x1850] q17x2f2_part_0041
    q17x2f2_part_0042 q17x2f2_part_0047 q17x2f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0054 : Tree := (.leaf [o17x1541, o17x2151, o17x1798,
    o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0055 : Tree := (.leaf [o17x1541])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0057 : Tree := (.leaf [o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0058 : Tree := (.leaf [o17x2138])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0059 : Tree := (.split [o17x1833,o17x2151,o17x1827,o17x1849]
    q17x2f2_part_0055 q17x2f2_part_0056 q17x2f2_part_0057 q17x2f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0060 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0061 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0063 : Tree := (.leaf [o17x2151])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0064 : Tree := (.split [o17x1833,o17x2035,o17x2138,o17x1849]
    q17x2f2_part_0060 q17x2f2_part_0061 q17x2f2_part_0062 q17x2f2_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0065 : Tree := (.leaf [o17x1798])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0066 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0067 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0069 : Tree := (.split [o17x2151,o17x2086,o17x2138,o17x1849]
    q17x2f2_part_0065 q17x2f2_part_0066 q17x2f2_part_0067 q17x2f2_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0070 : Tree := (.split [o17x1590, o17x1570, o17x1824,
    o17x1648, o17x1539, o17x1633, o17x1820, o17x1701,
   o17x1802, o17x1838, o17x1671, o17x1847, o17x1979, o17x1645, o17x2175, o17x2176, o17x1583,
   o17x1706, o17x1822] q17x2f2_part_0054 q17x2f2_part_0059 q17x2f2_part_0064 q17x2f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0071 : Tree := (.leaf [o17x1633, o17x2078, o17x1583,
    o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0072 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0075 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0076 : Tree := (.split [o17x1633,o17x1583,o17x1827]
    q17x2f2_part_0072 q17x2f2_part_0073 q17x2f2_part_0074 q17x2f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0077 : Tree := (.leaf [o17x2078])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0078 : Tree := (.leaf [o17x1740,o17x1827])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0079 : Tree := (.leaf [o17x1706])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0080 : Tree := (.leaf [o17x2078])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0081 : Tree := (.split [o17x1633,o17x1839] q17x2f2_part_0077
    q17x2f2_part_0078 q17x2f2_part_0079 q17x2f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0082 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0083 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0084 : Tree := (.leaf [o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0086 : Tree := (.split [o17x2078,o17x1583,o17x1931]
    q17x2f2_part_0082 q17x2f2_part_0083 q17x2f2_part_0084 q17x2f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0087 : Tree := (.split [o17x1590, o17x1833, o17x1824,
    o17x1539, o17x1937, o17x1719, o17x1820, o17x2173,
   o17x1942, o17x2035, o17x1838, o17x2132, o17x1847, o17x2153, o17x1979, o17x1807, o17x1645,
   o17x2138] q17x2f2_part_0071 q17x2f2_part_0076 q17x2f2_part_0081 q17x2f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0088 : Tree := (.leaf [o17x1602, o17x1789])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0089 : Tree := (.leaf [o17x1820,o17x2173])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0090 : Tree := (.leaf [o17x1820,o17x2173])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0091 : Tree := (.leaf [o17x1998])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0092 : Tree := (.split [o17x1570, o17x1824, o17x1937,
    o17x1541, o17x1591, o17x2151, o17x1643, o17x1807, o17x1698] q17x2f2_part_0088 q17x2f2_part_0089
    q17x2f2_part_0090 q17x2f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0093 : Tree := (.leaf [o17x1570, o17x1746])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0094 : Tree := (.leaf [o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0095 : Tree := (.leaf [o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0096 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0097 : Tree := (.split [o17x1824, o17x1539, o17x1937,
    o17x1541, o17x1820, o17x1591, o17x2173, o17x2151,
   o17x1807] q17x2f2_part_0093 q17x2f2_part_0094 q17x2f2_part_0095 q17x2f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0098 : Tree := (.leaf [o17x1570,
   o17x1573])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0099 : Tree := (.leaf [o17x1833,o17x1719])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0100 : Tree := (.leaf [o17x1833])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0101 : Tree := (.leaf [o17x1573,o17x1591,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0102 : Tree := (.split [o17x1824, o17x1937, o17x2173,
    o17x1942, o17x1807, o17x1645, o17x2177] q17x2f2_part_0098 q17x2f2_part_0099 q17x2f2_part_0100
    q17x2f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0103 : Tree := (.leaf [o17x1998, o17x1732])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0104 : Tree := (.leaf [o17x1824,o17x2177])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0105 : Tree := (.leaf
    [o17x1942,o17x1651,o17x1807,o17x2177,o17x2178])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0106 : Tree := (.leaf [o17x1917,o17x1732])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0107 : Tree := (.split [o17x1570, o17x1937, o17x1573,
    o17x2064, o17x1591, o17x2173, o17x1643, o17x2139,
   o17x1912] q17x2f2_part_0103 q17x2f2_part_0104 q17x2f2_part_0105 q17x2f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0108 : Tree := (.split [o17x1590, o17x2078, o17x1801,
    o17x1842, o17x2171, o17x1812, o17x1777, o17x1690,
   o17x1802, o17x2035, o17x1838, o17x2172, o17x1691, o17x2132, o17x2150, o17x1847, o17x2153,
   o17x1979, o17x2138, o17x2155, o17x1583, o17x1931, o17x1849, o17x1811, o17x1844] q17x2f2_part_0092
    q17x2f2_part_0097 q17x2f2_part_0102 q17x2f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0109 : Tree := (.split [o17x1589, o17x2091, o17x1821,
    o17x1538, o17x1727, o17x1960, o17x1841, o17x1628,
   o17x1817, o17x2068, o17x1574, o17x1632, o17x1600, o17x1796, o17x1803, o17x1551, o17x1926,
   o17x1836, o17x1819, o17x2166, o17x2158, o17x1806, o17x2137, o17x2100, o17x1646, o17x1730,
   o17x2167, o17x1593, o17x1852, o17x2168, o17x1707, o17x1810, o17x2169, o17x1565, o17x1815,
   o17x2170] q17x2f2_part_0053 q17x2f2_part_0070 q17x2f2_part_0087 q17x2f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0110 : Tree := (.leaf [o17x1917, o17x1918, o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0111 : Tree := (.leaf [o17x1570,o17x1538,o17x1591,o17x2166])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0112 : Tree := (.leaf [o17x1918,o17x2188,o17x1969])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0113 : Tree := (.leaf [o17x1917,o17x1918,o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0114 : Tree := (.split [o17x1934, o17x1628, o17x1573,
   o17x1574, o17x1941, o17x1690, o17x1551, o17x1897, o17x1691, o17x2177, o17x1565, o17x2187,
   o17x2178] q17x2f2_part_0110 q17x2f2_part_0111 q17x2f2_part_0112 q17x2f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0115 : Tree := (.leaf [o17x1824,
   o17x1538, o17x1573])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0116 : Tree := (.leaf [o17x1833,o17x1538,o17x1807,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0117 : Tree := (.leaf [o17x1833,o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0118 : Tree := (.leaf [o17x1833,o17x1918])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0119 : Tree := (.split [o17x1936, o17x1628, o17x1610,
    o17x1632, o17x2172, o17x1691, o17x2100, o17x1583,
   o17x2189, o17x2016, o17x2177, o17x1969, o17x1810, o17x1565, o17x2090] q17x2f2_part_0115
    q17x2f2_part_0116 q17x2f2_part_0117 q17x2f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0124 : Tree := (.split
    [o17x1833,o17x1918,o17x1628,o17x1574,o17x2100,o17x1910,o17x2177] q17x2f2_part_0120
    q17x2f2_part_0121 q17x2f2_part_0122 q17x2f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0125 : Tree := (.leaf [o17x1917, o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0126 : Tree := (.leaf [o17x1917,o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0127 : Tree := (.leaf [o17x1917,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0128 : Tree := (.leaf [o17x1917])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0129 : Tree := (.split [o17x1918, o17x2188, o17x1978,
    o17x1936, o17x1573, o17x1954, o17x2190, o17x2177] q17x2f2_part_0125 q17x2f2_part_0126
    q17x2f2_part_0127 q17x2f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0130 : Tree := (.split [o17x1821,
   o17x1727, o17x1960, o17x2078, o17x1842, o17x1812, o17x1796, o17x1836, o17x1651, o17x2150,
   o17x1979, o17x2184, o17x2185, o17x1931, o17x2186] q17x2f2_part_0114 q17x2f2_part_0119
    q17x2f2_part_0124 q17x2f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0131 : Tree := (.leaf [o17x1538, o17x1651,
   o17x1807, o17x1645, o17x1583, o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0132 : Tree := (.leaf [o17x1538,o17x1633,o17x1645,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0133 : Tree := (.leaf [o17x1633,o17x1910])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0134 : Tree := (.leaf [o17x1691,o17x1651,o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0135 : Tree := (.split [o17x1824, o17x1719, o17x1632]
    q17x2f2_part_0131 q17x2f2_part_0132 q17x2f2_part_0133 q17x2f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0136 : Tree := (.leaf [o17x1538,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0137 : Tree := (.leaf [o17x1538,o17x1645])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0138 : Tree := (.leaf [o17x1718,o17x2050])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0140 : Tree := (.split
    [o17x1824,o17x1648,o17x1633,o17x1632,o17x1839] q17x2f2_part_0136 q17x2f2_part_0137
    q17x2f2_part_0138 q17x2f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0141 : Tree := (.leaf [o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0142 : Tree := (.leaf [o17x1718,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0143 : Tree := (.leaf [o17x1918,o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0144 : Tree := (.leaf [o17x1918,o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0145 : Tree := (.split
    [o17x1824,o17x1648,o17x1633,o17x1632,o17x1910] q17x2f2_part_0141 q17x2f2_part_0142
    q17x2f2_part_0143 q17x2f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0146 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0147 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0148 : Tree := (.leaf [o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0149 : Tree := (.leaf [o17x1931])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0150 : Tree := (.split [o17x1918,o17x1910,o17x1971]
    q17x2f2_part_0146 q17x2f2_part_0147 q17x2f2_part_0148 q17x2f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0151 : Tree := (.split [o17x1833, o17x1821, o17x1727,
    o17x1960, o17x1936, o17x1628, o17x1574, o17x1836,
   o17x2150, o17x2166, o17x1979, o17x2100, o17x2102, o17x2191, o17x2186, o17x2016, o17x2177,
   o17x1565, o17x2090] q17x2f2_part_0135 q17x2f2_part_0140 q17x2f2_part_0145 q17x2f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0152 : Tree := (.leaf [o17x1574, o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0153 : Tree := (.leaf [o17x1574,o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0154 : Tree := (.leaf [o17x2102])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0155 : Tree := (.leaf [o17x2079,o17x2101])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0156 : Tree := (.split [o17x2192] q17x2f2_part_0152
    q17x2f2_part_0153 q17x2f2_part_0154 q17x2f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0161 : Tree := (.split [o17x1718,o17x1574,o17x2102]
    q17x2f2_part_0157 q17x2f2_part_0158 q17x2f2_part_0159 q17x2f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0162 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0163 : Tree := (.leaf [o17x1718])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0164 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0165 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0166 : Tree := (.split [o17x2193,o17x2192,o17x2102]
    q17x2f2_part_0162 q17x2f2_part_0163 q17x2f2_part_0164 q17x2f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0171 : Tree := (.split [o17x1935,o17x2079,o17x2101]
    q17x2f2_part_0167 q17x2f2_part_0168 q17x2f2_part_0169 q17x2f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0172 : Tree := (.split [o17x1833, o17x1918, o17x1821,
    o17x1727, o17x1960, o17x1648, o17x1936, o17x1941,
   o17x2082, o17x1813, o17x2100, o17x1948, o17x2089, o17x1931, o17x2177] q17x2f2_part_0156
    q17x2f2_part_0161 q17x2f2_part_0166 q17x2f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0173 : Tree := (.leaf [o17x1821, o17x1573,
   o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0174 : Tree := (.leaf [o17x1836,o17x2100,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0175 : Tree := (.leaf [o17x1821,o17x2100,o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0176 : Tree := (.leaf [o17x1833,o17x1883,o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0177 : Tree := (.split [o17x1917, o17x2012] q17x2f2_part_0173
    q17x2f2_part_0174 q17x2f2_part_0175 q17x2f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0178 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0179 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0182 : Tree := (.split
    [o17x1833,o17x1821,o17x1727,o17x1978,o17x2100,o17x2089] q17x2f2_part_0178 q17x2f2_part_0179
    q17x2f2_part_0180 q17x2f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0185 : Tree := (.leaf [o17x1935])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0186 : Tree := (.leaf [o17x1883])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0187 : Tree := (.split
    [o17x1833,o17x1821,o17x2079,o17x2012,o17x2100,o17x2089] q17x2f2_part_0183 q17x2f2_part_0184
    q17x2f2_part_0185 q17x2f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0188 : Tree := (.leaf [o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0189 : Tree := (.leaf [o17x2089])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0190 : Tree := (.leaf [o17x2089,o17x1913])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0191 : Tree := (.leaf [o17x1913,o17x1949])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0192 : Tree := (.split
    [o17x1833,o17x1917,o17x1883,o17x1896,o17x1982] q17x2f2_part_0188 q17x2f2_part_0189
    q17x2f2_part_0190 q17x2f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0193 : Tree := (.split [o17x1918, o17x2188, o17x1960,
    o17x1936, o17x2078, o17x1887, o17x2080, o17x1812,
   o17x1954, o17x1941, o17x1897, o17x1651, o17x2082, o17x2194, o17x1979, o17x2185, o17x1931,
   o17x2189, o17x1969, o17x2090] q17x2f2_part_0177 q17x2f2_part_0182 q17x2f2_part_0187
    q17x2f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0194 : Tree := (.split [o17x1589, o17x1625, o17x1922,
    o17x1937, o17x1841, o17x1953, o17x1817, o17x2068,
   o17x1966, o17x2064, o17x1837, o17x2171, o17x1962, o17x1942, o17x2035, o17x1838, o17x2179,
   o17x2132, o17x1778, o17x1847, o17x2153, o17x1646, o17x2180, o17x2138, o17x1730, o17x2181,
   o17x2088, o17x2087, o17x2182, o17x1844, o17x2028, o17x2183, o17x1731] q17x2f2_part_0130
    q17x2f2_part_0151 q17x2f2_part_0172 q17x2f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0195 : Tree := (.leaf [o17x1570, o17x1920, o17x1935,
    o17x1893,
   o17x2034])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0196 : Tree := (.leaf [o17x1935,o17x1801,o17x2034])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0197 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0198 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0199 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0200 : Tree := (.split [o17x1570,o17x1821] q17x2f2_part_0196
    q17x2f2_part_0197 q17x2f2_part_0198 q17x2f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0201 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0202 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0203 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0204 : Tree := (.leaf [o17x1920,o17x1915])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0205 : Tree := (.split [o17x1589,o17x1984] q17x2f2_part_0201
    q17x2f2_part_0202 q17x2f2_part_0203 q17x2f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0206 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0207 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0210 : Tree := (.split [o17x1589,o17x1920,o17x1543]
    q17x2f2_part_0206 q17x2f2_part_0207 q17x2f2_part_0208 q17x2f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0211 : Tree := (.split [o17x1590, o17x1919, o17x1978,
    o17x1573, o17x1871, o17x2171,
   o17x2046, o17x1925, o17x1896, o17x2134, o17x2137, o17x2100, o17x2202, o17x1860, o17x1949,
   o17x2203, o17x2164, o17x2029, o17x2147] q17x2f2_part_0195 q17x2f2_part_0200 q17x2f2_part_0205
    q17x2f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0212 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0213 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0214 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0215 : Tree := (.leaf [o17x1919])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0216 : Tree := (.split [o17x1570, o17x1978, o17x2046,
    o17x1643, o17x1989, o17x2137, o17x1949] q17x2f2_part_0212 q17x2f2_part_0213 q17x2f2_part_0214
    q17x2f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0217 : Tree := (.leaf [o17x1628,o17x1688,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0218 : Tree := (.leaf [o17x1538,o17x1922,o17x1842,o17x1565])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0219 : Tree := (.leaf [o17x1919,o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0220 : Tree := (.leaf [o17x1919,o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0221 : Tree := (.split [o17x1570,o17x2064,o17x1691,o17x2154]
    q17x2f2_part_0217 q17x2f2_part_0218 q17x2f2_part_0219 q17x2f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0222 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0223 : Tree := (.leaf [o17x1836])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0224 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0225 : Tree := (.leaf [o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0226 : Tree := (.split [o17x1919,o17x1570,o17x1978,o17x1949]
    q17x2f2_part_0222 q17x2f2_part_0223 q17x2f2_part_0224 q17x2f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0227 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0228 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0229 : Tree := (.leaf [o17x1570])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0231 : Tree := (.split
    [o17x1919,o17x1978,o17x2046,o17x1551,o17x1860,o17x1949] q17x2f2_part_0227 q17x2f2_part_0228
    q17x2f2_part_0229 q17x2f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0232 : Tree := (.split [o17x1589, o17x1590, o17x1821,
    o17x1846, o17x1960, o17x2078, o17x1841, o17x1573,
   o17x2149, o17x1542, o17x2171, o17x1812, o17x1925, o17x1838, o17x2194, o17x2100] q17x2f2_part_0216
    q17x2f2_part_0221 q17x2f2_part_0226 q17x2f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0235 : Tree := (.leaf [o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0237 : Tree := (.split [o17x1883, o17x2046, o17x1984]
    q17x2f2_part_0233 q17x2f2_part_0234 q17x2f2_part_0235 q17x2f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0238 : Tree := (.leaf [o17x2046,o17x2147])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0239 : Tree := (.leaf [o17x1821,o17x2046])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0240 : Tree := (.leaf [o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0241 : Tree := (.leaf [o17x2046,o17x1982])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0242 : Tree := (.split [o17x2188,o17x1573] q17x2f2_part_0238
    q17x2f2_part_0239 q17x2f2_part_0240 q17x2f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0247 : Tree := (.split [o17x2188,o17x1883,o17x1913,o17x1982]
    q17x2f2_part_0243 q17x2f2_part_0244 q17x2f2_part_0245 q17x2f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0248 : Tree := (.leaf [o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0249 : Tree := (.leaf [o17x1984,o17x1778])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0250 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0251 : Tree := (.leaf [o17x1881,o17x1984])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0252 : Tree := (.split [o17x1883,o17x2046,o17x1982]
    q17x2f2_part_0248 q17x2f2_part_0249 q17x2f2_part_0250 q17x2f2_part_0251)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0253 : Tree := (.split [o17x1589, o17x1625, o17x1919,
    o17x1846, o17x1960, o17x1978, o17x2078, o17x1841,
   o17x1966, o17x1837, o17x1892, o17x2171, o17x1942, o17x1925, o17x1896, o17x2035, o17x1898,
   o17x1949, o17x1915] q17x2f2_part_0237 q17x2f2_part_0242 q17x2f2_part_0247 q17x2f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0257 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0258 : Tree := (.split [o17x1625, o17x1935, o17x1871,
    o17x2204] q17x2f2_part_0254 q17x2f2_part_0255 q17x2f2_part_0256 q17x2f2_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0260 : Tree := (.leaf [o17x1960])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0261 : Tree := (.leaf [o17x1960])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0263 : Tree := (.split [o17x1625,o17x1927,o17x2204,o17x2147]
    q17x2f2_part_0259 q17x2f2_part_0260 q17x2f2_part_0261 q17x2f2_part_0262)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0266 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0267 : Tree := (.leaf [o17x1881])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0268 : Tree := (.split
    [o17x1625,o17x1960,o17x1885,o17x1841,o17x1898] q17x2f2_part_0264 q17x2f2_part_0265
    q17x2f2_part_0266 q17x2f2_part_0267)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0269 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0270 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0271 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0272 : Tree := (.leaf [o17x1567])
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0273 : Tree := (.split
    [o17x1935,o17x1898,o17x1927,o17x2205,o17x2204,o17x1930] q17x2f2_part_0269 q17x2f2_part_0270
    q17x2f2_part_0271 q17x2f2_part_0272)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0274 : Tree := (.split [o17x1589, o17x1919, o17x1920,
    o17x1978, o17x1883, o17x1922, o17x1886, o17x2078,
   o17x1889, o17x1598, o17x1923, o17x1890, o17x1933, o17x1892, o17x2171, o17x1893, o17x2046,
   o17x1925, o17x1896, o17x2035, o17x1905, o17x1987, o17x1956, o17x1980, o17x1949, o17x1993,
   o17x1915] q17x2f2_part_0258 q17x2f2_part_0263 q17x2f2_part_0268 q17x2f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0275 : Tree := (.split [o17x1917, o17x1918, o17x2099,
    o17x2195, o17x2162, o17x2196, o17x1887, o17x1796,
   o17x2197, o17x1897, o17x1926, o17x1900, o17x1651, o17x2163, o17x1578, o17x2198, o17x1851,
   o17x2152, o17x1617, o17x2199, o17x2097, o17x2200, o17x2201, o17x1985, o17x2096, o17x1931,
   o17x1961, o17x2093] q17x2f2_part_0211 q17x2f2_part_0232 q17x2f2_part_0253 q17x2f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x2f2_part_0276 : Tree := (.split [] q17x2f2_part_0040 q17x2f2_part_0109
    q17x2f2_part_0194 q17x2f2_part_0275)

/-- Generated certificate tree. -/
noncomputable def q17x2f2 : Tree := q17x2f2_part_0276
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
