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
noncomputable def q17x2f2 : Tree :=
  (.split [] (.split [o17x1590, o17x1570, o17x1823, o17x1794, o17x1812, o17x1574, o17x2135,
    o17x1690, o17x1802, o17x1805, o17x1830, o17x1580, o17x1601, o17x1643, o17x1705, o17x1644,
    o17x2136, o17x2137, o17x2100, o17x1646, o17x2138, o17x2139, o17x1586, o17x2140, o17x1809,
    o17x2141, o17x2142, o17x1849, o17x2143, o17x2144, o17x2145, o17x1873, o17x2146, o17x1995,
    o17x2147, o17x1816] (.leaf [o17x1589, o17x1567, o17x1568, o17x1537, o17x1569])
 (.split [o17x1589, o17x1537, o17x1602, o17x1821, o17x1538, o17x1921, o17x1817, o17x2068,
   o17x1801, o17x1591, o17x1688, o17x1632, o17x1549, o17x1926, o17x1813, o17x2148, o17x1584,
   o17x1593, o17x1588, o17x1789, o17x1810, o17x1811] (.leaf [o17x1567, o17x1568])
 (.leaf [o17x1567,o17x1819,o17x1645])
 (.leaf [o17x1567,o17x1568])
 (.leaf [o17x1567,o17x1568]))
 (.split [o17x1589, o17x1998, o17x1821, o17x1700, o17x1921, o17x2078, o17x2068, o17x1573,
   o17x2149, o17x1871, o17x1801, o17x1688, o17x1777, o17x2035, o17x1796, o17x1551, o17x1691,
   o17x1926, o17x2150, o17x2151, o17x2152, o17x2153, o17x1979, o17x2154, o17x1997, o17x2155,
   o17x1583, o17x2148, o17x1996, o17x1931, o17x2156, o17x1844, o17x1840] (.split [o17x1568,
   o17x1602, o17x1591, o17x1732, o17x2157, o17x1850, o17x1800] (.leaf [o17x1567])
 (.leaf [o17x1567])
 (.leaf [])
 (.leaf [o17x1567]))
 (.split [o17x1602, o17x1538, o17x1539, o17x1541, o17x1628, o17x1817, o17x1591, o17x2158,
   o17x2157, o17x1593, o17x1789] (.leaf [o17x1567])
 (.leaf [o17x1567])
 (.leaf [])
 (.leaf []))
 (.split [o17x1917, o17x1934, o17x1628, o17x1591, o17x1732, o17x1565] (.leaf [o17x2158, o17x1989,
   o17x2157])
 (.leaf [o17x2064,o17x1842])
 (.leaf [o17x1889,o17x2064,o17x1842])
 (.leaf [o17x1846,o17x2064,o17x2159]))
 (.split [o17x1917,o17x1934,o17x1897,o17x2159,o17x1732,o17x1989,o17x1974] (.leaf [o17x2160])
 (.leaf [o17x2157])
 (.leaf [o17x1918])
 (.leaf [o17x1918])))
 (.split [o17x1917, o17x2099, o17x1569, o17x2161, o17x2160, o17x1571, o17x2162, o17x1573,
   o17x1871, o17x1546, o17x1575, o17x1550, o17x1651, o17x2163, o17x2159, o17x1732, o17x2151,
   o17x1554, o17x1851, o17x1850, o17x2164] (.split [o17x1567, o17x1868] (.leaf [o17x1537])
 (.leaf [o17x1589])
 (.leaf [o17x1589])
 (.leaf [o17x2152,o17x1985]))
 (.leaf [o17x1589,o17x1567])
 (.leaf [o17x1589,o17x1821])
 (.split [o17x1568,o17x2165,o17x2108,o17x1868,o17x1564] (.leaf [o17x1801])
 (.leaf [o17x1918,o17x1801])
 (.leaf [o17x1918,o17x1801])
 (.leaf [o17x1918,o17x1893]))))
 (.split [o17x1589, o17x2091, o17x1821, o17x1538, o17x1727, o17x1960, o17x1841, o17x1628,
   o17x1817, o17x2068, o17x1574, o17x1632, o17x1600, o17x1796, o17x1803, o17x1551, o17x1926,
   o17x1836, o17x1819, o17x2166, o17x2158, o17x1806, o17x2137, o17x2100, o17x1646, o17x1730,
   o17x2167, o17x1593, o17x1852, o17x2168, o17x1707, o17x1810, o17x2169, o17x1565, o17x1815,
   o17x2170] (.split [o17x1625, o17x1570, o17x1824, o17x1539, o17x1605, o17x1541, o17x2171,
   o17x1812, o17x1591, o17x1802, o17x2172, o17x1746, o17x2151, o17x1643, o17x1813, o17x1807,
   o17x1645, o17x2086, o17x2138, o17x1583, o17x1931, o17x1849, o17x1850] (.leaf [o17x1648,
   o17x1609, o17x1548, o17x1584])
 (.leaf [o17x1648,o17x1609,o17x1548,o17x1671])
 (.split [o17x1548,o17x2173,o17x2132] (.leaf [o17x1609])
 (.leaf [o17x1798])
 (.leaf [])
 (.leaf [o17x2153]))
 (.split [o17x1537,o17x1777,o17x2174] (.leaf [o17x1648,o17x1609])
 (.leaf [o17x1648,o17x1609])
 (.leaf [o17x2173,o17x2153])
 (.leaf [o17x1609,o17x2153])))
 (.split [o17x1590, o17x1570, o17x1824, o17x1648, o17x1539, o17x1633, o17x1820, o17x1701,
   o17x1802, o17x1838, o17x1671, o17x1847, o17x1979, o17x1645, o17x2175, o17x2176, o17x1583,
   o17x1706, o17x1822] (.leaf [o17x1541, o17x2151, o17x1798, o17x2138])
 (.split [o17x1833,o17x2151,o17x1827,o17x1849] (.leaf [o17x1541])
 (.leaf [])
 (.leaf [o17x2138])
 (.leaf [o17x2138]))
 (.split [o17x1833,o17x2035,o17x2138,o17x1849] (.leaf [o17x2151])
 (.leaf [o17x2151])
 (.leaf [])
 (.leaf [o17x2151]))
 (.split [o17x2151,o17x2086,o17x2138,o17x1849] (.leaf [o17x1798])
 (.leaf [o17x1833])
 (.leaf [o17x1833])
 (.leaf [])))
 (.split [o17x1590, o17x1833, o17x1824, o17x1539, o17x1937, o17x1719, o17x1820, o17x2173,
   o17x1942, o17x2035, o17x1838, o17x2132, o17x1847, o17x2153, o17x1979, o17x1807, o17x1645,
   o17x2138] (.leaf [o17x1633, o17x2078, o17x1583, o17x1931])
 (.split [o17x1633,o17x1583,o17x1827] (.leaf [o17x1931])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1931]))
 (.split [o17x1633,o17x1839] (.leaf [o17x2078])
 (.leaf [o17x1740,o17x1827])
 (.leaf [o17x1706])
 (.leaf [o17x2078]))
 (.split [o17x2078,o17x1583,o17x1931] (.leaf [o17x1633])
 (.leaf [o17x1633])
 (.leaf [o17x1633])
 (.leaf [])))
 (.split [o17x1590, o17x2078, o17x1801, o17x1842, o17x2171, o17x1812, o17x1777, o17x1690,
   o17x1802, o17x2035, o17x1838, o17x2172, o17x1691, o17x2132, o17x2150, o17x1847, o17x2153,
   o17x1979, o17x2138, o17x2155, o17x1583, o17x1931, o17x1849, o17x1811, o17x1844] (.split
   [o17x1570, o17x1824, o17x1937, o17x1541, o17x1591, o17x2151, o17x1643, o17x1807, o17x1698]
   (.leaf [o17x1602, o17x1789])
 (.leaf [o17x1820,o17x2173])
 (.leaf [o17x1820,o17x2173])
 (.leaf [o17x1998]))
 (.split [o17x1824, o17x1539, o17x1937, o17x1541, o17x1820, o17x1591, o17x2173, o17x2151,
   o17x1807] (.leaf [o17x1570, o17x1746])
 (.leaf [o17x1719])
 (.leaf [o17x1719])
 (.leaf [o17x1570]))
 (.split [o17x1824, o17x1937, o17x2173, o17x1942, o17x1807, o17x1645, o17x2177] (.leaf [o17x1570,
   o17x1573])
 (.leaf [o17x1833,o17x1719])
 (.leaf [o17x1833])
 (.leaf [o17x1573,o17x1591,o17x1643]))
 (.split [o17x1570, o17x1937, o17x1573, o17x2064, o17x1591, o17x2173, o17x1643, o17x2139,
   o17x1912] (.leaf [o17x1998, o17x1732])
 (.leaf [o17x1824,o17x2177])
 (.leaf [o17x1942,o17x1651,o17x1807,o17x2177,o17x2178])
 (.leaf [o17x1917,o17x1732]))))
 (.split [o17x1589, o17x1625, o17x1922, o17x1937, o17x1841, o17x1953, o17x1817, o17x2068,
   o17x1966, o17x2064, o17x1837, o17x2171, o17x1962, o17x1942, o17x2035, o17x1838, o17x2179,
   o17x2132, o17x1778, o17x1847, o17x2153, o17x1646, o17x2180, o17x2138, o17x1730, o17x2181,
   o17x2088, o17x2087, o17x2182, o17x1844, o17x2028, o17x2183, o17x1731] (.split [o17x1821,
   o17x1727, o17x1960, o17x2078, o17x1842, o17x1812, o17x1796, o17x1836, o17x1651, o17x2150,
   o17x1979, o17x2184, o17x2185, o17x1931, o17x2186] (.split [o17x1934, o17x1628, o17x1573,
   o17x1574, o17x1941, o17x1690, o17x1551, o17x1897, o17x1691, o17x2177, o17x1565, o17x2187,
   o17x2178] (.leaf [o17x1917, o17x1918, o17x1570])
 (.leaf [o17x1570,o17x1538,o17x1591,o17x2166])
 (.leaf [o17x1918,o17x2188,o17x1969])
 (.leaf [o17x1917,o17x1918,o17x1570]))
 (.split [o17x1936, o17x1628, o17x1610, o17x1632, o17x2172, o17x1691, o17x2100, o17x1583,
   o17x2189, o17x2016, o17x2177, o17x1969, o17x1810, o17x1565, o17x2090] (.leaf [o17x1824,
   o17x1538, o17x1573])
 (.leaf [o17x1833,o17x1538,o17x1807,o17x1645])
 (.leaf [o17x1833,o17x1918])
 (.leaf [o17x1833,o17x1918]))
 (.split [o17x1833,o17x1918,o17x1628,o17x1574,o17x2100,o17x1910,o17x2177] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1918, o17x2188, o17x1978, o17x1936, o17x1573, o17x1954, o17x2190, o17x2177] (.leaf
   [o17x1917, o17x1628])
 (.leaf [o17x1917,o17x1628])
 (.leaf [o17x1917,o17x2089])
 (.leaf [o17x1917])))
 (.split [o17x1833, o17x1821, o17x1727, o17x1960, o17x1936, o17x1628, o17x1574, o17x1836,
   o17x2150, o17x2166, o17x1979, o17x2100, o17x2102, o17x2191, o17x2186, o17x2016, o17x2177,
   o17x1565, o17x2090] (.split [o17x1824, o17x1719, o17x1632] (.leaf [o17x1538, o17x1651,
   o17x1807, o17x1645, o17x1583, o17x1931])
 (.leaf [o17x1538,o17x1633,o17x1645,o17x1931])
 (.leaf [o17x1633,o17x1910])
 (.leaf [o17x1691,o17x1651,o17x1931]))
 (.split [o17x1824,o17x1648,o17x1633,o17x1632,o17x1839] (.leaf [o17x1538,o17x1645])
 (.leaf [o17x1538,o17x1645])
 (.leaf [o17x1718,o17x2050])
 (.leaf []))
 (.split [o17x1824,o17x1648,o17x1633,o17x1632,o17x1910] (.leaf [o17x1839])
 (.leaf [o17x1718,o17x1839])
 (.leaf [o17x1918,o17x1718])
 (.leaf [o17x1918,o17x1718]))
 (.split [o17x1918,o17x1910,o17x1971] (.leaf [o17x1632])
 (.leaf [o17x1632])
 (.leaf [o17x1632])
 (.leaf [o17x1931])))
 (.split [o17x1833, o17x1918, o17x1821, o17x1727, o17x1960, o17x1648, o17x1936, o17x1941,
   o17x2082, o17x1813, o17x2100, o17x1948, o17x2089, o17x1931, o17x2177] (.split [o17x2192]
   (.leaf [o17x1574, o17x2102])
 (.leaf [o17x1574,o17x2102])
 (.leaf [o17x2102])
 (.leaf [o17x2079,o17x2101]))
 (.split [o17x1718,o17x1574,o17x2102] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x2193,o17x2192,o17x2102] (.leaf [o17x1935])
 (.leaf [o17x1718])
 (.leaf [o17x1935])
 (.leaf [o17x1935]))
 (.split [o17x1935,o17x2079,o17x2101] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1918, o17x2188, o17x1960, o17x1936, o17x2078, o17x1887, o17x2080, o17x1812,
   o17x1954, o17x1941, o17x1897, o17x1651, o17x2082, o17x2194, o17x1979, o17x2185, o17x1931,
   o17x2189, o17x1969, o17x2090] (.split [o17x1917, o17x2012] (.leaf [o17x1821, o17x1573,
   o17x1836])
 (.leaf [o17x1836,o17x2100,o17x2089])
 (.leaf [o17x1821,o17x2100,o17x2089])
 (.leaf [o17x1833,o17x1883,o17x1949]))
 (.split [o17x1833,o17x1821,o17x1727,o17x1978,o17x2100,o17x2089] (.leaf [o17x1836])
 (.leaf [o17x1836])
 (.leaf [])
 (.leaf []))
 (.split [o17x1833,o17x1821,o17x2079,o17x2012,o17x2100,o17x2089] (.leaf [])
 (.leaf [])
 (.leaf [o17x1935])
 (.leaf [o17x1883]))
 (.split [o17x1833,o17x1917,o17x1883,o17x1896,o17x1982] (.leaf [o17x1949])
 (.leaf [o17x2089])
 (.leaf [o17x2089,o17x1913])
 (.leaf [o17x1913,o17x1949]))))
 (.split [o17x1917, o17x1918, o17x2099, o17x2195, o17x2162, o17x2196, o17x1887, o17x1796,
   o17x2197, o17x1897, o17x1926, o17x1900, o17x1651, o17x2163, o17x1578, o17x2198, o17x1851,
   o17x2152, o17x1617, o17x2199, o17x2097, o17x2200, o17x2201, o17x1985, o17x2096, o17x1931,
   o17x1961, o17x2093] (.split [o17x1590, o17x1919, o17x1978, o17x1573, o17x1871, o17x2171,
   o17x2046, o17x1925, o17x1896, o17x2134, o17x2137, o17x2100, o17x2202, o17x1860, o17x1949,
   o17x2203, o17x2164, o17x2029, o17x2147] (.leaf [o17x1570, o17x1920, o17x1935, o17x1893,
   o17x2034])
 (.split [o17x1570,o17x1821] (.leaf [o17x1935,o17x1801,o17x2034])
 (.leaf [o17x1589])
 (.leaf [o17x1589])
 (.leaf [o17x1589]))
 (.split [o17x1589,o17x1984] (.leaf [o17x1570])
 (.leaf [o17x1570])
 (.leaf [o17x1821])
 (.leaf [o17x1920,o17x1915]))
 (.split [o17x1589,o17x1920,o17x1543] (.leaf [o17x1821])
 (.leaf [o17x1821])
 (.leaf [])
 (.leaf [])))
 (.split [o17x1589, o17x1590, o17x1821, o17x1846, o17x1960, o17x2078, o17x1841, o17x1573,
   o17x2149, o17x1542, o17x2171, o17x1812, o17x1925, o17x1838, o17x2194, o17x2100] (.split
   [o17x1570, o17x1978, o17x2046, o17x1643, o17x1989, o17x2137, o17x1949] (.leaf [o17x1919])
 (.leaf [o17x1919])
 (.leaf [o17x1919])
 (.leaf [o17x1919]))
 (.split [o17x1570,o17x2064,o17x1691,o17x2154] (.leaf [o17x1628,o17x1688,o17x1643])
 (.leaf [o17x1538,o17x1922,o17x1842,o17x1565])
 (.leaf [o17x1919,o17x1628])
 (.leaf [o17x1919,o17x2046]))
 (.split [o17x1919,o17x1570,o17x1978,o17x1949] (.leaf [o17x2046])
 (.leaf [o17x1836])
 (.leaf [o17x2046])
 (.leaf [o17x2046]))
 (.split [o17x1919,o17x1978,o17x2046,o17x1551,o17x1860,o17x1949] (.leaf [o17x1570])
 (.leaf [o17x1570])
 (.leaf [o17x1570])
 (.leaf [])))
 (.split [o17x1589, o17x1625, o17x1919, o17x1846, o17x1960, o17x1978, o17x2078, o17x1841,
   o17x1966, o17x1837, o17x1892, o17x2171, o17x1942, o17x1925, o17x1896, o17x2035, o17x1898,
   o17x1949, o17x1915] (.split [o17x1883, o17x2046, o17x1984] (.leaf [])
 (.leaf [])
 (.leaf [o17x1778])
 (.leaf []))
 (.split [o17x2188,o17x1573] (.leaf [o17x2046,o17x2147])
 (.leaf [o17x1821,o17x2046])
 (.leaf [o17x1982])
 (.leaf [o17x2046,o17x1982]))
 (.split [o17x2188,o17x1883,o17x1913,o17x1982] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x1883,o17x2046,o17x1982] (.leaf [o17x1984])
 (.leaf [o17x1984,o17x1778])
 (.leaf [o17x1881])
 (.leaf [o17x1881,o17x1984])))
 (.split [o17x1589, o17x1919, o17x1920, o17x1978, o17x1883, o17x1922, o17x1886, o17x2078,
   o17x1889, o17x1598, o17x1923, o17x1890, o17x1933, o17x1892, o17x2171, o17x1893, o17x2046,
   o17x1925, o17x1896, o17x2035, o17x1905, o17x1987, o17x1956, o17x1980, o17x1949, o17x1993,
   o17x1915] (.split [o17x1625, o17x1935, o17x1871, o17x2204] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1567]))
 (.split [o17x1625,o17x1927,o17x2204,o17x2147] (.leaf [])
 (.leaf [o17x1960])
 (.leaf [o17x1960])
 (.leaf []))
 (.split [o17x1625,o17x1960,o17x1885,o17x1841,o17x1898] (.leaf [])
 (.leaf [])
 (.leaf [o17x1881])
 (.leaf [o17x1881]))
 (.split [o17x1935,o17x1898,o17x1927,o17x2205,o17x2204,o17x1930] (.leaf [o17x1567])
 (.leaf [o17x1625])
 (.leaf [o17x1567])
 (.leaf [o17x1567])))))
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
