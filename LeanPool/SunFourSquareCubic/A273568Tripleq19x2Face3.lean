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
noncomputable def q19x2f3Part0000 : Tree := (.leaf [o19x1727, o19x1913, o19x1701,
    o19x1655, o19x2030])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0001 : Tree := (.leaf [o19x1727, o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0002 : Tree := (.leaf [o19x1727,o19x1926])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0003 : Tree := (.leaf [o19x1727,o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0004 : Tree := (.leaf [o19x1727,o19x1655])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0005 : Tree := (.split [o19x1913, o19x1701, o19x1928,
    o19x1789, o19x1848, o19x1920, o19x1659, o19x1772,
   o19x1872, o19x1661, o19x2018, o19x1792, o19x1936, o19x1757, o19x1906, o19x1931] q19x2f3Part0001
    q19x2f3Part0002 q19x2f3Part0003 q19x2f3Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0006 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0007 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0009 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0010 : Tree := (.split [o19x1655, o19x1789, o19x1840,
   o19x2018] q19x2f3Part0006 q19x2f3Part0007 q19x2f3Part0008 q19x2f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0011 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0012 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0013 : Tree := (.leaf [o19x2252])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0014 : Tree := (.leaf [o19x2018])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0015 : Tree := (.split
    [o19x1789,o19x1840,o19x1800,o19x1831,o19x1740,o19x2008] q19x2f3Part0011 q19x2f3Part0012
    q19x2f3Part0013 q19x2f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0016 : Tree := (.leaf [o19x1772,
   o19x1840])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0017 : Tree := (.leaf [o19x1772,o19x2008,o19x2437,o19x2438])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0018 : Tree := (.leaf [o19x2041,o19x2008,o19x2437])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0019 : Tree := (.leaf [o19x2041,o19x2437])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0020 : Tree := (.split [o19x2344, o19x2345, o19x2252,
    o19x2328, o19x2141, o19x2271, o19x1757] q19x2f3Part0016 q19x2f3Part0017 q19x2f3Part0018
    q19x2f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0021 : Tree := (.leaf [o19x2371, o19x2030])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0022 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0023 : Tree := (.leaf [o19x2137,o19x2041,o19x1757])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0024 : Tree := (.leaf [o19x2137,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0025 : Tree := (.split [o19x2344, o19x2345, o19x2031,
    o19x2328, o19x1840, o19x2103, o19x2018, o19x2271] q19x2f3Part0021 q19x2f3Part0022
    q19x2f3Part0023 q19x2f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0026 : Tree := (.split [o19x1913, o19x2340, o19x1928,
    o19x1910, o19x2255, o19x1872, o19x2133, o19x2112,
   o19x2032, o19x2314, o19x1792, o19x1889, o19x2432, o19x2433, o19x2434, o19x2277, o19x2150,
   o19x2238, o19x2319, o19x2435, o19x2436, o19x1902] q19x2f3Part0010 q19x2f3Part0015
    q19x2f3Part0020 q19x2f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0027 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0028 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0029 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0030 : Tree := (.leaf [o19x2103,o19x2069])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0031 : Tree := (.split [o19x1727, o19x1769, o19x1785]
    q19x2f3Part0027 q19x2f3Part0028 q19x2f3Part0029 q19x2f3Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0032 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0033 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0034 : Tree := (.leaf [o19x1669,o19x1785])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0035 : Tree := (.leaf [o19x2137,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0036 : Tree := (.leaf [o19x2137,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0037 : Tree := (.leaf [o19x2137,o19x2230])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0038 : Tree := (.split [o19x2368,o19x2103,o19x2069]
    q19x2f3Part0034 q19x2f3Part0035 q19x2f3Part0036 q19x2f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0039 : Tree := (.split [o19x2344, o19x2371, o19x2253,
    o19x2030, o19x2369, o19x1706, o19x2031, o19x1709,
   o19x2255, o19x2160, o19x1711, o19x1840, o19x2018, o19x2094, o19x2032, o19x2271, o19x2439,
   o19x2314, o19x1889, o19x2164, o19x2432, o19x2150, o19x2440, o19x2441, o19x2442] q19x2f3Part0031
    q19x2f3Part0032 q19x2f3Part0033 q19x2f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0040 : Tree := (.split [o19x1885, o19x1788, o19x1753,
    o19x1878, o19x1865, o19x1731, o19x2338,
    o19x1883, o19x2424, o19x1929, o19x1887, o19x1914, o19x1861, o19x1868, o19x1873, o19x2425,
    o19x2426, o19x1922, o19x1879, o19x1851, o19x2427, o19x1890, o19x1796, o19x2332, o19x1852,
    o19x1915, o19x2428, o19x1894, o19x2214, o19x1682, o19x2429, o19x1812, o19x2430, o19x2431,
    o19x2021, o19x2336, o19x1822] q19x2f3Part0000 q19x2f3Part0005 q19x2f3Part0026
    q19x2f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0041 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0042 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0044 : Tree := (.leaf [o19x1661])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0045 : Tree := (.split [o19x1701, o19x1789, o19x1664,
    o19x1828, o19x1849] q19x2f3Part0041 q19x2f3Part0042 q19x2f3Part0043 q19x2f3Part0044)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0046 : Tree := (.leaf [o19x1732])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0050 : Tree := (.split [o19x1701,o19x1789,o19x1828,o19x1849]
    q19x2f3Part0046 q19x2f3Part0047 q19x2f3Part0048 q19x2f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0051 : Tree := (.leaf [o19x1701,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0052 : Tree := (.leaf [o19x1701,o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0053 : Tree := (.leaf [o19x2112,o19x2180,o19x2437,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0054 : Tree := (.leaf [o19x1701,o19x1789,o19x2237])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0055 : Tree := (.split
    [o19x1753,o19x1828,o19x1849,o19x1925,o19x1927] q19x2f3Part0051 q19x2f3Part0052
    q19x2f3Part0053 q19x2f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0056 : Tree := (.leaf [o19x1661,o19x1664,o19x2018])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0057 : Tree := (.leaf [o19x1664,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0058 : Tree := (.leaf [o19x1828,o19x2237])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0059 : Tree := (.leaf [o19x1661,o19x2018,o19x2452])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0060 : Tree := (.split [o19x1701,o19x1789,o19x2332]
    q19x2f3Part0056 q19x2f3Part0057 q19x2f3Part0058 q19x2f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0061 : Tree := (.split [o19x1847, o19x1788, o19x1886,
    o19x1656, o19x1865, o19x1731, o19x1659,
   o19x1772, o19x1929, o19x1861, o19x2003, o19x1733, o19x1792, o19x1851, o19x1796, o19x1936,
   o19x1799, o19x1801, o19x1891, o19x1894, o19x1895, o19x2450, o19x1854, o19x1874, o19x2451,
   o19x1822] q19x2f3Part0045 q19x2f3Part0050 q19x2f3Part0055 q19x2f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0062 : Tree := (.leaf [o19x1701])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0063 : Tree := (.leaf [o19x1701,o19x1839,o19x1877,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0064 : Tree := (.leaf [o19x1918,o19x1877,o19x1904])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0065 : Tree := (.leaf [o19x1701,o19x1929])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0066 : Tree := (.split [o19x1789, o19x1828, o19x1795]
    q19x2f3Part0062 q19x2f3Part0063 q19x2f3Part0064 q19x2f3Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0067 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0068 : Tree := (.leaf [o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0069 : Tree := (.leaf [o19x2227,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0070 : Tree := (.leaf [o19x2227,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0071 : Tree := (.split [o19x1907,o19x1839,o19x1714,o19x1795]
    q19x2f3Part0067 q19x2f3Part0068 q19x2f3Part0069 q19x2f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0072 : Tree := (.leaf [o19x1753])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0073 : Tree := (.leaf [o19x2117])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0074 : Tree := (.leaf [o19x2259,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0075 : Tree := (.leaf [o19x1753,o19x1929,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0076 : Tree := (.split
    [o19x1907,o19x1918,o19x2227,o19x1795,o19x1911,o19x1912] q19x2f3Part0072 q19x2f3Part0073
    q19x2f3Part0074 q19x2f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0077 : Tree := (.leaf [o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0078 : Tree := (.leaf [o19x1907,o19x1918,o19x2227])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0079 : Tree := (.leaf [o19x1907,o19x1918,o19x2227,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0080 : Tree := (.leaf [o19x2227,o19x1828])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0081 : Tree := (.split
    [o19x1753,o19x1929,o19x2180,o19x1795,o19x1911,o19x2437] q19x2f3Part0077 q19x2f3Part0078
    q19x2f3Part0079 q19x2f3Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0082 : Tree := (.split [o19x1885, o19x1788, o19x1886,
    o19x1656, o19x1865, o19x1659, o19x1772, o19x1861,
   o19x1888, o19x2003, o19x1869, o19x1733, o19x1792, o19x1849, o19x1851, o19x1796, o19x1797,
   o19x1801, o19x1891, o19x1927, o19x1892, o19x1894, o19x1895, o19x2273, o19x1854, o19x2451,
   o19x1901, o19x2453, o19x1822] q19x2f3Part0066 q19x2f3Part0071 q19x2f3Part0076
    q19x2f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0083 : Tree := (.leaf [o19x1865, o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0084 : Tree := (.leaf [o19x1865,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0085 : Tree := (.leaf [o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0086 : Tree := (.leaf [o19x1865,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0087 : Tree := (.split [o19x1659,
   o19x1918, o19x1861, o19x2455, o19x1822] q19x2f3Part0083 q19x2f3Part0084 q19x2f3Part0085
    q19x2f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0088 : Tree := (.leaf [o19x1861])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0092 : Tree := (.split
    [o19x1659,o19x2258,o19x1918,o19x2261,o19x1804,o19x2456] q19x2f3Part0088 q19x2f3Part0089
    q19x2f3Part0090 q19x2f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0093 : Tree := (.leaf [o19x1659,o19x1804,o19x2456])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0094 : Tree := (.leaf [o19x1974,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0095 : Tree := (.leaf [o19x2457,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0096 : Tree := (.leaf [o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0097 : Tree := (.split [o19x2351,o19x2258,o19x1918,o19x2261]
    q19x2f3Part0093 q19x2f3Part0094 q19x2f3Part0095 q19x2f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0098 : Tree := (.leaf [o19x1659,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0099 : Tree := (.leaf [o19x1659,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0100 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0101 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0102 : Tree := (.split
    [o19x2351,o19x1918,o19x2112,o19x2261,o19x2458] q19x2f3Part0098 q19x2f3Part0099
    q19x2f3Part0100 q19x2f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0103 : Tree := (.split [o19x1907, o19x1885, o19x1886,
    o19x2140, o19x2256, o19x2204, o19x2259, o19x2227,
   o19x2032, o19x2248, o19x1851, o19x2117, o19x2454, o19x1797, o19x2035, o19x1892, o19x1894,
   o19x1911, o19x2273, o19x2311, o19x2451, o19x1909, o19x1901, o19x1917] q19x2f3Part0087
    q19x2f3Part0092 q19x2f3Part0097 q19x2f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0104 : Tree := (.leaf [o19x1789])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0105 : Tree := (.leaf [o19x2003,o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0106 : Tree := (.leaf [o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0107 : Tree := (.leaf [o19x2340,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0108 : Tree := (.split [o19x1788, o19x1886,
   o19x2252, o19x1656, o19x1865, o19x1731, o19x1659, o19x1772, o19x1879, o19x2434, o19x2428,
   o19x1895, o19x2273, o19x2452, o19x2464, o19x2339, o19x1819, o19x1694, o19x2021, o19x1822]
    q19x2f3Part0104 q19x2f3Part0105 q19x2f3Part0106 q19x2f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0109 : Tree := (.leaf [o19x1879, o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0110 : Tree := (.leaf [o19x2227,o19x2451,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0111 : Tree := (.leaf [o19x2227,o19x2451,o19x1909,o19x1901])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0112 : Tree := (.leaf [o19x1788,o19x2252,o19x1879,o19x2021])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0113 : Tree := (.split [o19x1886, o19x1656, o19x1865,
    o19x1659, o19x1772, o19x1861, o19x2003, o19x1791,
   o19x2248, o19x2117, o19x1891, o19x1927, o19x1892, o19x1895, o19x2273, o19x1819, o19x2437,
   o19x2453, o19x1822] q19x2f3Part0109 q19x2f3Part0110 q19x2f3Part0111 q19x2f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0114 : Tree := (.leaf [o19x1865, o19x1659, o19x1772,
    o19x2314, o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0115 : Tree := (.leaf
    [o19x1907,o19x1659,o19x2261,o19x2451,o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0116 : Tree := (.leaf [o19x1907,o19x2261,o19x2451])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0117 : Tree := (.leaf
    [o19x1772,o19x2109,o19x2314,o19x2261,o19x2452,o19x1822])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0118 : Tree := (.split [o19x1886, o19x2252, o19x2351,
    o19x2204, o19x2227, o19x2465, o19x1791, o19x2248,
   o19x2117, o19x2035, o19x1892, o19x2273, o19x2339, o19x2466, o19x1909, o19x1901] q19x2f3Part0114
    q19x2f3Part0115 q19x2f3Part0116 q19x2f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0119 : Tree := (.leaf [o19x2345, o19x2340, o19x1865,
    o19x1731, o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0120 : Tree := (.leaf
    [o19x1886,o19x1865,o19x1731,o19x2204,o19x1891,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0121 : Tree := (.leaf
    [o19x2204,o19x2271,o19x2035,o19x1892,o19x1911,o19x2273])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0122 : Tree := (.leaf [o19x2344,o19x2345,o19x2141,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0123 : Tree := (.split [o19x1788, o19x2252, o19x2255,
    o19x1772, o19x2314, o19x1879, o19x2248, o19x2427,
   o19x2117, o19x1890, o19x2428, o19x2214, o19x2452, o19x2467, o19x2339, o19x1694, o19x2437,
   o19x2021, o19x1822] q19x2f3Part0119 q19x2f3Part0120 q19x2f3Part0121 q19x2f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0124 : Tree := (.split [o19x1885, o19x1753, o19x1929,
    o19x2112, o19x2032, o19x2180, o19x1869, o19x1792,
   o19x1851, o19x1889, o19x1796, o19x1936, o19x2332, o19x2459, o19x2460, o19x1894, o19x1808,
   o19x2461, o19x2435, o19x2462, o19x2463, o19x2237, o19x2336] q19x2f3Part0108 q19x2f3Part0113
    q19x2f3Part0118 q19x2f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0125 : Tree := (.split [o19x1913, o19x1928, o19x2240,
    o19x1848, o19x1910, o19x1920, o19x1878, o19x2203,
   o19x2424, o19x1872, o19x1914, o19x1862, o19x1868, o19x1863, o19x1915, o19x2433, o19x2443,
   o19x2444, o19x2445, o19x2229, o19x1893, o19x2334, o19x1757, o19x2008, o19x2446, o19x1930,
   o19x1906, o19x2231, o19x2447, o19x2448, o19x2319, o19x1964, o19x1820, o19x1902, o19x2449,
   o19x2438] q19x2f3Part0061 q19x2f3Part0082 q19x2f3Part0103 q19x2f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0126 : Tree := (.leaf [o19x2344, o19x2137, o19x1788,
    o19x2425, o19x2314])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0127 : Tree := (.leaf [o19x1788,o19x2314,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0128 : Tree := (.leaf [o19x2137,o19x2221,o19x1865])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0129 : Tree := (.leaf
    [o19x2344,o19x2137,o19x1788,o19x2221,o19x2425])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0130 : Tree := (.split [o19x2345, o19x1848, o19x1878,
    o19x1883, o19x2041,
   o19x2141, o19x2153, o19x1792, o19x2443, o19x2214, o19x1757, o19x1906, o19x2452, o19x2336]
    q19x2f3Part0126 q19x2f3Part0127 q19x2f3Part0128 q19x2f3Part0129)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0131 : Tree := (.leaf [o19x1886,
   o19x2109, o19x2465, o19x1792, o19x2035, o19x2452, o19x2021])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0132 : Tree := (.leaf
    [o19x1907,o19x1886,o19x2258,o19x2465,o19x2035])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0133 : Tree := (.leaf
    [o19x1907,o19x2137,o19x2258,o19x2465,o19x2452])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0134 : Tree := (.leaf
    [o19x1907,o19x2137,o19x2258,o19x2141,o19x2465])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0135 : Tree := (.split [o19x1848, o19x1878, o19x2203,
    o19x2227, o19x1868, o19x2179, o19x2113, o19x1800,
   o19x2443, o19x2476, o19x2008, o19x1906, o19x1909, o19x1901, o19x2336] q19x2f3Part0131
    q19x2f3Part0132 q19x2f3Part0133 q19x2f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0136 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0137 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0138 : Tree := (.leaf [o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0139 : Tree := (.leaf [o19x2108,o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0140 : Tree := (.split [o19x1907, o19x2137, o19x1848,
    o19x2221, o19x2258, o19x2141, o19x2227, o19x2113,
   o19x2295, o19x1800, o19x2055, o19x2452] q19x2f3Part0136 q19x2f3Part0137 q19x2f3Part0138
    q19x2f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0141 : Tree := (.leaf [o19x2344, o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0142 : Tree := (.leaf [o19x2344,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0143 : Tree := (.leaf [o19x2344,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0144 : Tree := (.leaf [o19x2344,o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0145 : Tree := (.split [o19x2137, o19x2477, o19x2221,
    o19x1865, o19x1883, o19x2041, o19x2141, o19x2153,
   o19x2055, o19x2214, o19x2452, o19x2196, o19x2478] q19x2f3Part0141 q19x2f3Part0142
    q19x2f3Part0143 q19x2f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0146 : Tree := (.split [o19x1928, o19x2252, o19x1910,
    o19x2424, o19x2133, o19x1914, o19x2439,
   o19x1889, o19x2473, o19x2460, o19x2474, o19x1808, o19x2277, o19x2475, o19x2446, o19x2462,
   o19x2339, o19x2437, o19x1820] q19x2f3Part0130 q19x2f3Part0135 q19x2f3Part0140
    q19x2f3Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0147 : Tree := (.leaf [o19x2113, o19x2339])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0148 : Tree := (.leaf [o19x2454,o19x1917])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0149 : Tree := (.leaf [o19x2113,o19x2454,o19x1917])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0150 : Tree := (.leaf [o19x2271,o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0151 : Tree := (.split [o19x1886, o19x1848, o19x1878,
    o19x1918,
   o19x1797, o19x2462] q19x2f3Part0147 q19x2f3Part0148 q19x2f3Part0149 q19x2f3Part0150)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0152 : Tree := (.leaf [o19x1848])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0153 : Tree := (.leaf [o19x1848,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0154 : Tree := (.leaf [o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0155 : Tree := (.leaf [o19x1848,o19x2113])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0156 : Tree := (.split [o19x1886, o19x1878, o19x1918,
    o19x1968, o19x2454, o19x1797, o19x1798, o19x1893,
   o19x1917] q19x2f3Part0152 q19x2f3Part0153 q19x2f3Part0154 q19x2f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0158 : Tree := (.leaf [o19x2480])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0159 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0160 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0161 : Tree := (.split [o19x1886, o19x1878, o19x1918,
    o19x2113, o19x1968, o19x2454, o19x1797, o19x1798,
   o19x1893, o19x2264] q19x2f3Part0157 q19x2f3Part0158 q19x2f3Part0159 q19x2f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0162 : Tree := (.leaf [o19x1878,o19x2271,o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0163 : Tree := (.leaf [o19x1878,o19x1918,o19x1797,o19x2264])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0164 : Tree := (.leaf [o19x1878,o19x1918,o19x2271,o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0165 : Tree := (.leaf [o19x2221,o19x2271,o19x1797,o19x2196])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0166 : Tree := (.split
    [o19x2137,o19x2113,o19x2452,o19x2242,o19x2481] q19x2f3Part0162 q19x2f3Part0163
    q19x2f3Part0164 q19x2f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0167 : Tree := (.split [o19x1907, o19x1928, o19x1910,
    o19x1824, o19x2203, o19x2424, o19x2109, o19x2258,
   o19x1914, o19x2227, o19x1888, o19x2295, o19x2236, o19x1889, o19x1800, o19x2005, o19x2479,
   o19x2476, o19x2451, o19x1909, o19x1901] q19x2f3Part0151 q19x2f3Part0156 q19x2f3Part0161
    q19x2f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0168 : Tree := (.leaf [o19x2055])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0169 : Tree := (.leaf [o19x2046,o19x2457])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0170 : Tree := (.leaf [o19x2176,o19x2046])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0171 : Tree := (.leaf [o19x2176,o19x2046])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0172 : Tree := (.split [o19x2221, o19x2482] q19x2f3Part0168
    q19x2f3Part0169 q19x2f3Part0170 q19x2f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0173 : Tree := (.leaf [o19x2221,o19x1797,o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0174 : Tree := (.leaf [o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0175 : Tree := (.leaf [o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0176 : Tree := (.leaf [o19x2221,o19x2482])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0177 : Tree := (.split [o19x2046,o19x2457] q19x2f3Part0173
    q19x2f3Part0174 q19x2f3Part0175 q19x2f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0182 : Tree := (.split [o19x2221,o19x2176,o19x2106,o19x2046]
    q19x2f3Part0178 q19x2f3Part0179 q19x2f3Part0180 q19x2f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0187 : Tree := (.split [o19x2221,o19x2176,o19x2106,o19x2046]
    q19x2f3Part0183 q19x2f3Part0184 q19x2f3Part0185 q19x2f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0188 : Tree := (.split [o19x1907, o19x2137, o19x1928,
    o19x2252, o19x2038, o19x2203, o19x2424, o19x2177,
   o19x2256, o19x2109, o19x2258, o19x2227, o19x2113, o19x2236, o19x2183, o19x1800, o19x2452,
   o19x2196, o19x2264, o19x2242, o19x1909] q19x2f3Part0172 q19x2f3Part0177 q19x2f3Part0182
    q19x2f3Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0189 : Tree := (.leaf [o19x1928, o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0190 : Tree := (.leaf [o19x1928,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0191 : Tree := (.leaf [o19x1928,o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0192 : Tree := (.leaf [o19x1907,o19x1883])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0193 : Tree := (.split [o19x2344, o19x1910, o19x2165,
    o19x2277, o19x2437] q19x2f3Part0189 q19x2f3Part0190 q19x2f3Part0191 q19x2f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0194 : Tree := (.leaf [o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0195 : Tree := (.leaf [o19x2109,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0196 : Tree := (.leaf [o19x2109])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0197 : Tree := (.leaf [o19x2106,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0198 : Tree := (.split [o19x1907,o19x1928,o19x2258]
    q19x2f3Part0194 q19x2f3Part0195 q19x2f3Part0196 q19x2f3Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0199 : Tree := (.leaf [o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0203 : Tree := (.split [o19x1907,o19x1928,o19x2258,o19x2106]
    q19x2f3Part0199 q19x2f3Part0200 q19x2f3Part0201 q19x2f3Part0202)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0205 : Tree := (.leaf [o19x2258])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0208 : Tree := (.split
    [o19x1907,o19x2344,o19x2038,o19x2106,o19x2425,o19x2165,o19x2277] q19x2f3Part0204
    q19x2f3Part0205 q19x2f3Part0206 q19x2f3Part0207)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0209 : Tree := (.split [o19x2137, o19x2477, o19x2252,
    o19x2221, o19x2108, o19x2203, o19x2278, o19x2041,
   o19x2141, o19x1861, o19x2032, o19x2271, o19x2182, o19x2113, o19x2236, o19x2260, o19x2183,
   o19x2055, o19x1867, o19x2214, o19x2475, o19x2482, o19x2196, o19x2478, o19x2242, o19x2202]
    q19x2f3Part0193 q19x2f3Part0198 q19x2f3Part0203 q19x2f3Part0208)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0210 : Tree := (.split [o19x1913, o19x1847, o19x2254,
    o19x2255, o19x2351, o19x2140, o19x1872, o19x2204,
   o19x2259, o19x2112, o19x1862, o19x1869, o19x2468, o19x1863, o19x2248, o19x2117, o19x1890,
   o19x1915, o19x1832, o19x2459, o19x2469, o19x2470, o19x2243, o19x2471, o19x2458, o19x2273,
   o19x2461, o19x2132, o19x2472, o19x2467, o19x2251, o19x2197, o19x2466, o19x1902, o19x1908,
   o19x2274] q19x2f3Part0146 q19x2f3Part0167 q19x2f3Part0188 q19x2f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0211 : Tree := (.leaf [o19x2036,
   o19x1887])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0212 : Tree := (.leaf [o19x1788,o19x2369,o19x1887])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0213 : Tree := (.leaf [o19x1913,o19x2252,o19x2112,o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0214 : Tree := (.leaf [o19x1913,o19x2036])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0215 : Tree := (.split [o19x1885, o19x2037, o19x1753,
    o19x2341, o19x1910, o19x2031, o19x2338, o19x1709, o19x2368,
   o19x2133, o19x2041, o19x2439, o19x1796, o19x2183, o19x2230, o19x2081] q19x2f3Part0211
    q19x2f3Part0212 q19x2f3Part0213 q19x2f3Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0216 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0217 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0218 : Tree := (.leaf [o19x1788])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0219 : Tree := (.leaf [o19x2037])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0220 : Tree := (.split [o19x1913, o19x1885, o19x1928,
    o19x2252, o19x1753, o19x1910, o19x2133, o19x2041,
   o19x2141, o19x2112, o19x2426, o19x1796, o19x2473, o19x2459, o19x1860] q19x2f3Part0216
    q19x2f3Part0217 q19x2f3Part0218 q19x2f3Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0221 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0222 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0225 : Tree := (.split [o19x2459] q19x2f3Part0221
    q19x2f3Part0222 q19x2f3Part0223 q19x2f3Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0226 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0227 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0229 : Tree := (.leaf [o19x1860])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0230 : Tree := (.split [o19x2477] q19x2f3Part0226
    q19x2f3Part0227 q19x2f3Part0228 q19x2f3Part0229)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0235 : Tree := (.split [o19x2477] q19x2f3Part0231
    q19x2f3Part0232 q19x2f3Part0233 q19x2f3Part0234)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0236 : Tree := (.leaf [o19x2459])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0237 : Tree := (.leaf [o19x2459])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0238 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0239 : Tree := (.leaf [o19x2084])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0240 : Tree := (.split [] q19x2f3Part0236 q19x2f3Part0237
    q19x2f3Part0238 q19x2f3Part0239)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0241 : Tree := (.split [o19x1913, o19x1847, o19x2037,
    o19x2252, o19x2108, o19x2176, o19x2203, o19x2140,
   o19x2041, o19x2141, o19x2227, o19x2260, o19x2183, o19x2165, o19x2315, o19x2472] q19x2f3Part0225
    q19x2f3Part0230 q19x2f3Part0235 q19x2f3Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0242 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0243 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0244 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0245 : Tree := (.leaf [o19x2088])
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0246 : Tree := (.split [o19x1913, o19x2036, o19x2037,
    o19x2252, o19x2341, o19x2176, o19x2203, o19x2327,
   o19x2140, o19x1924, o19x1872, o19x2041, o19x2141, o19x2329, o19x2163, o19x2116, o19x2260,
   o19x2183, o19x2165, o19x2315, o19x2273, o19x2063, o19x2188] q19x2f3Part0242 q19x2f3Part0243
    q19x2f3Part0244 q19x2f3Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0247 : Tree := (.split [o19x2344, o19x2137, o19x2253,
    o19x2221, o19x1865, o19x1883, o19x2255, o19x2351,
   o19x2328, o19x2160, o19x2103, o19x1914, o19x1861, o19x2425, o19x2032, o19x2271, o19x2206,
   o19x2182, o19x1922, o19x2033, o19x2034, o19x2164, o19x2332, o19x2483, o19x2277, o19x2150,
   o19x2213, o19x2440, o19x2214, o19x2484, o19x2353, o19x2343, o19x2430, o19x2441, o19x2190,
   o19x2485, o19x2020, o19x2251, o19x2466, o19x2463, o19x2135, o19x2335, o19x2486] q19x2f3Part0215
    q19x2f3Part0220 q19x2f3Part0241 q19x2f3Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f3Part0248 : Tree := (.split [] q19x2f3Part0040 q19x2f3Part0125
    q19x2f3Part0210 q19x2f3Part0247)

/-- Generated certificate tree. -/
noncomputable def q19x2f3 : Tree := q19x2f3Part0248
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
