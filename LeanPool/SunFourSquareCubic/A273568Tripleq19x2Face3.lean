/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x2f3` for the tripleq19x2face3 case. -/
noncomputable def q19x2f3_part_0000 : Tree := (.leaf [o19x1727, o19x1913, o19x1701,
    o19x1655, o19x2030])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0001 : Tree := (.leaf [o19x1727, o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0002 : Tree := (.leaf [o19x1727,o19x1926])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0003 : Tree := (.leaf [o19x1727,o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0004 : Tree := (.leaf [o19x1727,o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0005 : Tree := (.split [o19x1913, o19x1701, o19x1928,
    o19x1789, o19x1848, o19x1920, o19x1659, o19x1772,
   o19x1872, o19x1661, o19x2018, o19x1792, o19x1936, o19x1757, o19x1906, o19x1931] q19x2f3_part_0001
    q19x2f3_part_0002 q19x2f3_part_0003 q19x2f3_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0006 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0007 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0009 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0010 : Tree := (.split [o19x1655, o19x1789, o19x1840,
   o19x2018] q19x2f3_part_0006 q19x2f3_part_0007 q19x2f3_part_0008 q19x2f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0011 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0012 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0013 : Tree := (.leaf [o19x2252])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0014 : Tree := (.leaf [o19x2018])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0015 : Tree := (.split
    [o19x1789,o19x1840,o19x1800,o19x1831,o19x1740,o19x2008] q19x2f3_part_0011 q19x2f3_part_0012
    q19x2f3_part_0013 q19x2f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0016 : Tree := (.leaf [o19x1772,
   o19x1840])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0017 : Tree := (.leaf [o19x1772,o19x2008,o19x2437,o19x2438])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0018 : Tree := (.leaf [o19x2041,o19x2008,o19x2437])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0019 : Tree := (.leaf [o19x2041,o19x2437])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0020 : Tree := (.split [o19x2344, o19x2345, o19x2252,
    o19x2328, o19x2141, o19x2271, o19x1757] q19x2f3_part_0016 q19x2f3_part_0017 q19x2f3_part_0018
    q19x2f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0021 : Tree := (.leaf [o19x2371, o19x2030])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0022 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0023 : Tree := (.leaf [o19x2137,o19x2041,o19x1757])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0024 : Tree := (.leaf [o19x2137,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0025 : Tree := (.split [o19x2344, o19x2345, o19x2031,
    o19x2328, o19x1840, o19x2103, o19x2018, o19x2271] q19x2f3_part_0021 q19x2f3_part_0022
    q19x2f3_part_0023 q19x2f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0026 : Tree := (.split [o19x1913, o19x2340, o19x1928,
    o19x1910, o19x2255, o19x1872, o19x2133, o19x2112,
   o19x2032, o19x2314, o19x1792, o19x1889, o19x2432, o19x2433, o19x2434, o19x2277, o19x2150,
   o19x2238, o19x2319, o19x2435, o19x2436, o19x1902] q19x2f3_part_0010 q19x2f3_part_0015
    q19x2f3_part_0020 q19x2f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0027 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0028 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0029 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0030 : Tree := (.leaf [o19x2103,o19x2069])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0031 : Tree := (.split [o19x1727, o19x1769, o19x1785]
    q19x2f3_part_0027 q19x2f3_part_0028 q19x2f3_part_0029 q19x2f3_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0032 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0033 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0034 : Tree := (.leaf [o19x1669,o19x1785])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0035 : Tree := (.leaf [o19x2137,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0036 : Tree := (.leaf [o19x2137,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0037 : Tree := (.leaf [o19x2137,o19x2230])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0038 : Tree := (.split [o19x2368,o19x2103,o19x2069]
    q19x2f3_part_0034 q19x2f3_part_0035 q19x2f3_part_0036 q19x2f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0039 : Tree := (.split [o19x2344, o19x2371, o19x2253,
    o19x2030, o19x2369, o19x1706, o19x2031, o19x1709,
   o19x2255, o19x2160, o19x1711, o19x1840, o19x2018, o19x2094, o19x2032, o19x2271, o19x2439,
   o19x2314, o19x1889, o19x2164, o19x2432, o19x2150, o19x2440, o19x2441, o19x2442] q19x2f3_part_0031
    q19x2f3_part_0032 q19x2f3_part_0033 q19x2f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0040 : Tree := (.split [o19x1885, o19x1788, o19x1753,
    o19x1878, o19x1865, o19x1731, o19x2338,
    o19x1883, o19x2424, o19x1929, o19x1887, o19x1914, o19x1861, o19x1868, o19x1873, o19x2425,
    o19x2426, o19x1922, o19x1879, o19x1851, o19x2427, o19x1890, o19x1796, o19x2332, o19x1852,
    o19x1915, o19x2428, o19x1894, o19x2214, o19x1682, o19x2429, o19x1812, o19x2430, o19x2431,
    o19x2021, o19x2336, o19x1822] q19x2f3_part_0000 q19x2f3_part_0005 q19x2f3_part_0026
    q19x2f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0041 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0042 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0044 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0045 : Tree := (.split [o19x1701, o19x1789, o19x1664,
    o19x1828, o19x1849] q19x2f3_part_0041 q19x2f3_part_0042 q19x2f3_part_0043 q19x2f3_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0046 : Tree := (.leaf [o19x1732])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0050 : Tree := (.split [o19x1701,o19x1789,o19x1828,o19x1849]
    q19x2f3_part_0046 q19x2f3_part_0047 q19x2f3_part_0048 q19x2f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0051 : Tree := (.leaf [o19x1701,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0052 : Tree := (.leaf [o19x1701,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0053 : Tree := (.leaf [o19x2112,o19x2180,o19x2437,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0054 : Tree := (.leaf [o19x1701,o19x1789,o19x2237])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0055 : Tree := (.split
    [o19x1753,o19x1828,o19x1849,o19x1925,o19x1927] q19x2f3_part_0051 q19x2f3_part_0052
    q19x2f3_part_0053 q19x2f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0056 : Tree := (.leaf [o19x1661,o19x1664,o19x2018])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0057 : Tree := (.leaf [o19x1664,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0058 : Tree := (.leaf [o19x1828,o19x2237])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0059 : Tree := (.leaf [o19x1661,o19x2018,o19x2452])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0060 : Tree := (.split [o19x1701,o19x1789,o19x2332]
    q19x2f3_part_0056 q19x2f3_part_0057 q19x2f3_part_0058 q19x2f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0061 : Tree := (.split [o19x1847, o19x1788, o19x1886,
    o19x1656, o19x1865, o19x1731, o19x1659,
   o19x1772, o19x1929, o19x1861, o19x2003, o19x1733, o19x1792, o19x1851, o19x1796, o19x1936,
   o19x1799, o19x1801, o19x1891, o19x1894, o19x1895, o19x2450, o19x1854, o19x1874, o19x2451,
   o19x1822] q19x2f3_part_0045 q19x2f3_part_0050 q19x2f3_part_0055 q19x2f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0062 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0063 : Tree := (.leaf [o19x1701,o19x1839,o19x1877,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0064 : Tree := (.leaf [o19x1918,o19x1877,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0065 : Tree := (.leaf [o19x1701,o19x1929])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0066 : Tree := (.split [o19x1789, o19x1828, o19x1795]
    q19x2f3_part_0062 q19x2f3_part_0063 q19x2f3_part_0064 q19x2f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0067 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0068 : Tree := (.leaf [o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0069 : Tree := (.leaf [o19x2227,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0070 : Tree := (.leaf [o19x2227,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0071 : Tree := (.split [o19x1907,o19x1839,o19x1714,o19x1795]
    q19x2f3_part_0067 q19x2f3_part_0068 q19x2f3_part_0069 q19x2f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0072 : Tree := (.leaf [o19x1753])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0073 : Tree := (.leaf [o19x2117])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0074 : Tree := (.leaf [o19x2259,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0075 : Tree := (.leaf [o19x1753,o19x1929,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0076 : Tree := (.split
    [o19x1907,o19x1918,o19x2227,o19x1795,o19x1911,o19x1912] q19x2f3_part_0072 q19x2f3_part_0073
    q19x2f3_part_0074 q19x2f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0077 : Tree := (.leaf [o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0078 : Tree := (.leaf [o19x1907,o19x1918,o19x2227])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0079 : Tree := (.leaf [o19x1907,o19x1918,o19x2227,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0080 : Tree := (.leaf [o19x2227,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0081 : Tree := (.split
    [o19x1753,o19x1929,o19x2180,o19x1795,o19x1911,o19x2437] q19x2f3_part_0077 q19x2f3_part_0078
    q19x2f3_part_0079 q19x2f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0082 : Tree := (.split [o19x1885, o19x1788, o19x1886,
    o19x1656, o19x1865, o19x1659, o19x1772, o19x1861,
   o19x1888, o19x2003, o19x1869, o19x1733, o19x1792, o19x1849, o19x1851, o19x1796, o19x1797,
   o19x1801, o19x1891, o19x1927, o19x1892, o19x1894, o19x1895, o19x2273, o19x1854, o19x2451,
   o19x1901, o19x2453, o19x1822] q19x2f3_part_0066 q19x2f3_part_0071 q19x2f3_part_0076
    q19x2f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0083 : Tree := (.leaf [o19x1865, o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0084 : Tree := (.leaf [o19x1865,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0085 : Tree := (.leaf [o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0086 : Tree := (.leaf [o19x1865,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0087 : Tree := (.split [o19x1659,
   o19x1918, o19x1861, o19x2455, o19x1822] q19x2f3_part_0083 q19x2f3_part_0084 q19x2f3_part_0085
    q19x2f3_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0088 : Tree := (.leaf [o19x1861])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0092 : Tree := (.split
    [o19x1659,o19x2258,o19x1918,o19x2261,o19x1804,o19x2456] q19x2f3_part_0088 q19x2f3_part_0089
    q19x2f3_part_0090 q19x2f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0093 : Tree := (.leaf [o19x1659,o19x1804,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0094 : Tree := (.leaf [o19x1974,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0095 : Tree := (.leaf [o19x2457,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0096 : Tree := (.leaf [o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0097 : Tree := (.split [o19x2351,o19x2258,o19x1918,o19x2261]
    q19x2f3_part_0093 q19x2f3_part_0094 q19x2f3_part_0095 q19x2f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0098 : Tree := (.leaf [o19x1659,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0099 : Tree := (.leaf [o19x1659,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0100 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0101 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0102 : Tree := (.split
    [o19x2351,o19x1918,o19x2112,o19x2261,o19x2458] q19x2f3_part_0098 q19x2f3_part_0099
    q19x2f3_part_0100 q19x2f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0103 : Tree := (.split [o19x1907, o19x1885, o19x1886,
    o19x2140, o19x2256, o19x2204, o19x2259, o19x2227,
   o19x2032, o19x2248, o19x1851, o19x2117, o19x2454, o19x1797, o19x2035, o19x1892, o19x1894,
   o19x1911, o19x2273, o19x2311, o19x2451, o19x1909, o19x1901, o19x1917] q19x2f3_part_0087
    q19x2f3_part_0092 q19x2f3_part_0097 q19x2f3_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0104 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0105 : Tree := (.leaf [o19x2003,o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0106 : Tree := (.leaf [o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0107 : Tree := (.leaf [o19x2340,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0108 : Tree := (.split [o19x1788, o19x1886,
   o19x2252, o19x1656, o19x1865, o19x1731, o19x1659, o19x1772, o19x1879, o19x2434, o19x2428,
   o19x1895, o19x2273, o19x2452, o19x2464, o19x2339, o19x1819, o19x1694, o19x2021, o19x1822]
    q19x2f3_part_0104 q19x2f3_part_0105 q19x2f3_part_0106 q19x2f3_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0109 : Tree := (.leaf [o19x1879, o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0110 : Tree := (.leaf [o19x2227,o19x2451,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0111 : Tree := (.leaf [o19x2227,o19x2451,o19x1909,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0112 : Tree := (.leaf [o19x1788,o19x2252,o19x1879,o19x2021])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0113 : Tree := (.split [o19x1886, o19x1656, o19x1865,
    o19x1659, o19x1772, o19x1861, o19x2003, o19x1791,
   o19x2248, o19x2117, o19x1891, o19x1927, o19x1892, o19x1895, o19x2273, o19x1819, o19x2437,
   o19x2453, o19x1822] q19x2f3_part_0109 q19x2f3_part_0110 q19x2f3_part_0111 q19x2f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0114 : Tree := (.leaf [o19x1865, o19x1659, o19x1772,
    o19x2314, o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0115 : Tree := (.leaf
    [o19x1907,o19x1659,o19x2261,o19x2451,o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0116 : Tree := (.leaf [o19x1907,o19x2261,o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0117 : Tree := (.leaf
    [o19x1772,o19x2109,o19x2314,o19x2261,o19x2452,o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0118 : Tree := (.split [o19x1886, o19x2252, o19x2351,
    o19x2204, o19x2227, o19x2465, o19x1791, o19x2248,
   o19x2117, o19x2035, o19x1892, o19x2273, o19x2339, o19x2466, o19x1909, o19x1901] q19x2f3_part_0114
    q19x2f3_part_0115 q19x2f3_part_0116 q19x2f3_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0119 : Tree := (.leaf [o19x2345, o19x2340, o19x1865,
    o19x1731, o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0120 : Tree := (.leaf
    [o19x1886,o19x1865,o19x1731,o19x2204,o19x1891,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0121 : Tree := (.leaf
    [o19x2204,o19x2271,o19x2035,o19x1892,o19x1911,o19x2273])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0122 : Tree := (.leaf [o19x2344,o19x2345,o19x2141,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0123 : Tree := (.split [o19x1788, o19x2252, o19x2255,
    o19x1772, o19x2314, o19x1879, o19x2248, o19x2427,
   o19x2117, o19x1890, o19x2428, o19x2214, o19x2452, o19x2467, o19x2339, o19x1694, o19x2437,
   o19x2021, o19x1822] q19x2f3_part_0119 q19x2f3_part_0120 q19x2f3_part_0121 q19x2f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0124 : Tree := (.split [o19x1885, o19x1753, o19x1929,
    o19x2112, o19x2032, o19x2180, o19x1869, o19x1792,
   o19x1851, o19x1889, o19x1796, o19x1936, o19x2332, o19x2459, o19x2460, o19x1894, o19x1808,
   o19x2461, o19x2435, o19x2462, o19x2463, o19x2237, o19x2336] q19x2f3_part_0108 q19x2f3_part_0113
    q19x2f3_part_0118 q19x2f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0125 : Tree := (.split [o19x1913, o19x1928, o19x2240,
    o19x1848, o19x1910, o19x1920, o19x1878, o19x2203,
   o19x2424, o19x1872, o19x1914, o19x1862, o19x1868, o19x1863, o19x1915, o19x2433, o19x2443,
   o19x2444, o19x2445, o19x2229, o19x1893, o19x2334, o19x1757, o19x2008, o19x2446, o19x1930,
   o19x1906, o19x2231, o19x2447, o19x2448, o19x2319, o19x1964, o19x1820, o19x1902, o19x2449,
   o19x2438] q19x2f3_part_0061 q19x2f3_part_0082 q19x2f3_part_0103 q19x2f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0126 : Tree := (.leaf [o19x2344, o19x2137, o19x1788,
    o19x2425, o19x2314])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0127 : Tree := (.leaf [o19x1788,o19x2314,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0128 : Tree := (.leaf [o19x2137,o19x2221,o19x1865])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0129 : Tree := (.leaf
    [o19x2344,o19x2137,o19x1788,o19x2221,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0130 : Tree := (.split [o19x2345, o19x1848, o19x1878,
    o19x1883, o19x2041,
   o19x2141, o19x2153, o19x1792, o19x2443, o19x2214, o19x1757, o19x1906, o19x2452, o19x2336]
    q19x2f3_part_0126 q19x2f3_part_0127 q19x2f3_part_0128 q19x2f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0131 : Tree := (.leaf [o19x1886,
   o19x2109, o19x2465, o19x1792, o19x2035, o19x2452, o19x2021])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0132 : Tree := (.leaf
    [o19x1907,o19x1886,o19x2258,o19x2465,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0133 : Tree := (.leaf
    [o19x1907,o19x2137,o19x2258,o19x2465,o19x2452])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0134 : Tree := (.leaf
    [o19x1907,o19x2137,o19x2258,o19x2141,o19x2465])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0135 : Tree := (.split [o19x1848, o19x1878, o19x2203,
    o19x2227, o19x1868, o19x2179, o19x2113, o19x1800,
   o19x2443, o19x2476, o19x2008, o19x1906, o19x1909, o19x1901, o19x2336] q19x2f3_part_0131
    q19x2f3_part_0132 q19x2f3_part_0133 q19x2f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0136 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0137 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0138 : Tree := (.leaf [o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0139 : Tree := (.leaf [o19x2108,o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0140 : Tree := (.split [o19x1907, o19x2137, o19x1848,
    o19x2221, o19x2258, o19x2141, o19x2227, o19x2113,
   o19x2295, o19x1800, o19x2055, o19x2452] q19x2f3_part_0136 q19x2f3_part_0137 q19x2f3_part_0138
    q19x2f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0141 : Tree := (.leaf [o19x2344, o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0142 : Tree := (.leaf [o19x2344,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0143 : Tree := (.leaf [o19x2344,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0144 : Tree := (.leaf [o19x2344,o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0145 : Tree := (.split [o19x2137, o19x2477, o19x2221,
    o19x1865, o19x1883, o19x2041, o19x2141, o19x2153,
   o19x2055, o19x2214, o19x2452, o19x2196, o19x2478] q19x2f3_part_0141 q19x2f3_part_0142
    q19x2f3_part_0143 q19x2f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0146 : Tree := (.split [o19x1928, o19x2252, o19x1910,
    o19x2424, o19x2133, o19x1914, o19x2439,
   o19x1889, o19x2473, o19x2460, o19x2474, o19x1808, o19x2277, o19x2475, o19x2446, o19x2462,
   o19x2339, o19x2437, o19x1820] q19x2f3_part_0130 q19x2f3_part_0135 q19x2f3_part_0140
    q19x2f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0147 : Tree := (.leaf [o19x2113, o19x2339])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0148 : Tree := (.leaf [o19x2454,o19x1917])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0149 : Tree := (.leaf [o19x2113,o19x2454,o19x1917])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0150 : Tree := (.leaf [o19x2271,o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0151 : Tree := (.split [o19x1886, o19x1848, o19x1878,
    o19x1918,
   o19x1797, o19x2462] q19x2f3_part_0147 q19x2f3_part_0148 q19x2f3_part_0149 q19x2f3_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0152 : Tree := (.leaf [o19x1848])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0153 : Tree := (.leaf [o19x1848,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0154 : Tree := (.leaf [o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0155 : Tree := (.leaf [o19x1848,o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0156 : Tree := (.split [o19x1886, o19x1878, o19x1918,
    o19x1968, o19x2454, o19x1797, o19x1798, o19x1893,
   o19x1917] q19x2f3_part_0152 q19x2f3_part_0153 q19x2f3_part_0154 q19x2f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0158 : Tree := (.leaf [o19x2480])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0159 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0160 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0161 : Tree := (.split [o19x1886, o19x1878, o19x1918,
    o19x2113, o19x1968, o19x2454, o19x1797, o19x1798,
   o19x1893, o19x2264] q19x2f3_part_0157 q19x2f3_part_0158 q19x2f3_part_0159 q19x2f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0162 : Tree := (.leaf [o19x1878,o19x2271,o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0163 : Tree := (.leaf [o19x1878,o19x1918,o19x1797,o19x2264])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0164 : Tree := (.leaf [o19x1878,o19x1918,o19x2271,o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0165 : Tree := (.leaf [o19x2221,o19x2271,o19x1797,o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0166 : Tree := (.split
    [o19x2137,o19x2113,o19x2452,o19x2242,o19x2481] q19x2f3_part_0162 q19x2f3_part_0163
    q19x2f3_part_0164 q19x2f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0167 : Tree := (.split [o19x1907, o19x1928, o19x1910,
    o19x1824, o19x2203, o19x2424, o19x2109, o19x2258,
   o19x1914, o19x2227, o19x1888, o19x2295, o19x2236, o19x1889, o19x1800, o19x2005, o19x2479,
   o19x2476, o19x2451, o19x1909, o19x1901] q19x2f3_part_0151 q19x2f3_part_0156 q19x2f3_part_0161
    q19x2f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0168 : Tree := (.leaf [o19x2055])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0169 : Tree := (.leaf [o19x2046,o19x2457])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0170 : Tree := (.leaf [o19x2176,o19x2046])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0171 : Tree := (.leaf [o19x2176,o19x2046])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0172 : Tree := (.split [o19x2221, o19x2482] q19x2f3_part_0168
    q19x2f3_part_0169 q19x2f3_part_0170 q19x2f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0173 : Tree := (.leaf [o19x2221,o19x1797,o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0174 : Tree := (.leaf [o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0175 : Tree := (.leaf [o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0176 : Tree := (.leaf [o19x2221,o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0177 : Tree := (.split [o19x2046,o19x2457] q19x2f3_part_0173
    q19x2f3_part_0174 q19x2f3_part_0175 q19x2f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0182 : Tree := (.split [o19x2221,o19x2176,o19x2106,o19x2046]
    q19x2f3_part_0178 q19x2f3_part_0179 q19x2f3_part_0180 q19x2f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0187 : Tree := (.split [o19x2221,o19x2176,o19x2106,o19x2046]
    q19x2f3_part_0183 q19x2f3_part_0184 q19x2f3_part_0185 q19x2f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0188 : Tree := (.split [o19x1907, o19x2137, o19x1928,
    o19x2252, o19x2038, o19x2203, o19x2424, o19x2177,
   o19x2256, o19x2109, o19x2258, o19x2227, o19x2113, o19x2236, o19x2183, o19x1800, o19x2452,
   o19x2196, o19x2264, o19x2242, o19x1909] q19x2f3_part_0172 q19x2f3_part_0177 q19x2f3_part_0182
    q19x2f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0189 : Tree := (.leaf [o19x1928, o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0190 : Tree := (.leaf [o19x1928,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0191 : Tree := (.leaf [o19x1928,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0192 : Tree := (.leaf [o19x1907,o19x1883])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0193 : Tree := (.split [o19x2344, o19x1910, o19x2165,
    o19x2277, o19x2437] q19x2f3_part_0189 q19x2f3_part_0190 q19x2f3_part_0191 q19x2f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0194 : Tree := (.leaf [o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0195 : Tree := (.leaf [o19x2109,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0196 : Tree := (.leaf [o19x2109])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0197 : Tree := (.leaf [o19x2106,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0198 : Tree := (.split [o19x1907,o19x1928,o19x2258]
    q19x2f3_part_0194 q19x2f3_part_0195 q19x2f3_part_0196 q19x2f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0199 : Tree := (.leaf [o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0203 : Tree := (.split [o19x1907,o19x1928,o19x2258,o19x2106]
    q19x2f3_part_0199 q19x2f3_part_0200 q19x2f3_part_0201 q19x2f3_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0205 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0208 : Tree := (.split
    [o19x1907,o19x2344,o19x2038,o19x2106,o19x2425,o19x2165,o19x2277] q19x2f3_part_0204
    q19x2f3_part_0205 q19x2f3_part_0206 q19x2f3_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0209 : Tree := (.split [o19x2137, o19x2477, o19x2252,
    o19x2221, o19x2108, o19x2203, o19x2278, o19x2041,
   o19x2141, o19x1861, o19x2032, o19x2271, o19x2182, o19x2113, o19x2236, o19x2260, o19x2183,
   o19x2055, o19x1867, o19x2214, o19x2475, o19x2482, o19x2196, o19x2478, o19x2242, o19x2202]
    q19x2f3_part_0193 q19x2f3_part_0198 q19x2f3_part_0203 q19x2f3_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0210 : Tree := (.split [o19x1913, o19x1847, o19x2254,
    o19x2255, o19x2351, o19x2140, o19x1872, o19x2204,
   o19x2259, o19x2112, o19x1862, o19x1869, o19x2468, o19x1863, o19x2248, o19x2117, o19x1890,
   o19x1915, o19x1832, o19x2459, o19x2469, o19x2470, o19x2243, o19x2471, o19x2458, o19x2273,
   o19x2461, o19x2132, o19x2472, o19x2467, o19x2251, o19x2197, o19x2466, o19x1902, o19x1908,
   o19x2274] q19x2f3_part_0146 q19x2f3_part_0167 q19x2f3_part_0188 q19x2f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0211 : Tree := (.leaf [o19x2036,
   o19x1887])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0212 : Tree := (.leaf [o19x1788,o19x2369,o19x1887])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0213 : Tree := (.leaf [o19x1913,o19x2252,o19x2112,o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0214 : Tree := (.leaf [o19x1913,o19x2036])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0215 : Tree := (.split [o19x1885, o19x2037, o19x1753,
    o19x2341, o19x1910, o19x2031, o19x2338, o19x1709, o19x2368,
   o19x2133, o19x2041, o19x2439, o19x1796, o19x2183, o19x2230, o19x2081] q19x2f3_part_0211
    q19x2f3_part_0212 q19x2f3_part_0213 q19x2f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0216 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0217 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0218 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0219 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0220 : Tree := (.split [o19x1913, o19x1885, o19x1928,
    o19x2252, o19x1753, o19x1910, o19x2133, o19x2041,
   o19x2141, o19x2112, o19x2426, o19x1796, o19x2473, o19x2459, o19x1860] q19x2f3_part_0216
    q19x2f3_part_0217 q19x2f3_part_0218 q19x2f3_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0221 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0222 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0225 : Tree := (.split [o19x2459] q19x2f3_part_0221
    q19x2f3_part_0222 q19x2f3_part_0223 q19x2f3_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0226 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0227 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0229 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0230 : Tree := (.split [o19x2477] q19x2f3_part_0226
    q19x2f3_part_0227 q19x2f3_part_0228 q19x2f3_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0235 : Tree := (.split [o19x2477] q19x2f3_part_0231
    q19x2f3_part_0232 q19x2f3_part_0233 q19x2f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0236 : Tree := (.leaf [o19x2459])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0237 : Tree := (.leaf [o19x2459])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0238 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0239 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0240 : Tree := (.split [] q19x2f3_part_0236 q19x2f3_part_0237
    q19x2f3_part_0238 q19x2f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0241 : Tree := (.split [o19x1913, o19x1847, o19x2037,
    o19x2252, o19x2108, o19x2176, o19x2203, o19x2140,
   o19x2041, o19x2141, o19x2227, o19x2260, o19x2183, o19x2165, o19x2315, o19x2472] q19x2f3_part_0225
    q19x2f3_part_0230 q19x2f3_part_0235 q19x2f3_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0242 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0243 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0244 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0245 : Tree := (.leaf [o19x2088])
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0246 : Tree := (.split [o19x1913, o19x2036, o19x2037,
    o19x2252, o19x2341, o19x2176, o19x2203, o19x2327,
   o19x2140, o19x1924, o19x1872, o19x2041, o19x2141, o19x2329, o19x2163, o19x2116, o19x2260,
   o19x2183, o19x2165, o19x2315, o19x2273, o19x2063, o19x2188] q19x2f3_part_0242 q19x2f3_part_0243
    q19x2f3_part_0244 q19x2f3_part_0245)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0247 : Tree := (.split [o19x2344, o19x2137, o19x2253,
    o19x2221, o19x1865, o19x1883, o19x2255, o19x2351,
   o19x2328, o19x2160, o19x2103, o19x1914, o19x1861, o19x2425, o19x2032, o19x2271, o19x2206,
   o19x2182, o19x1922, o19x2033, o19x2034, o19x2164, o19x2332, o19x2483, o19x2277, o19x2150,
   o19x2213, o19x2440, o19x2214, o19x2484, o19x2353, o19x2343, o19x2430, o19x2441, o19x2190,
   o19x2485, o19x2020, o19x2251, o19x2466, o19x2463, o19x2135, o19x2335, o19x2486] q19x2f3_part_0215
    q19x2f3_part_0220 q19x2f3_part_0241 q19x2f3_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f3_part_0248 : Tree := (.split [] q19x2f3_part_0040 q19x2f3_part_0125
    q19x2f3_part_0210 q19x2f3_part_0247)

/-- Generated certificate tree. -/
noncomputable def q19x2f3 : Tree := q19x2f3_part_0248
theorem okq19x2f3 : (covered 19 dirs19 (1, 0, 3) (0, -1, 0) (1, 0, 1) q19x2f3 |||
  (sunMask% [
      "9108001z20/2z1396/115z10/1400000000201142001909z65/4z44/8z20/200208z15/14z33/8",
      "z201/2z19/2z40/1z141/1z747/508z31/21000200000200600018z23/200000000882z149/21z",
      "20/22180004200000000c1z52/80010000000002003z10/4z18/1z99/4z945/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
