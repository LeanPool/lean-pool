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


/-- Subdivision tree `q19x2f5` for the tripleq19x2face5 case. -/
noncomputable def q19x2f5Part0000 : Tree := (.leaf [o19x1784, o19x1815, o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0001 : Tree := (.leaf [o19x1728,o19x1792,o19x1815])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0002 : Tree := (.leaf [o19x2305,o19x1957,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0003 : Tree := (.leaf [o19x1792,o19x2392,o19x2305,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0004 : Tree := (.split [o19x1705, o19x1708, o19x1991,
    o19x1785, o19x1989, o19x1992, o19x2001, o19x1952] q19x2f5Part0000 q19x2f5Part0001
    q19x2f5Part0002 q19x2f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0005 : Tree := (.leaf [o19x1728, o19x1708, o19x1992,
    o19x1995,
   o19x1815, o19x2001, o19x1952])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0006 : Tree := (.leaf
    [o19x1728,o19x1708,o19x1992,o19x1804,o19x1995,o19x1815,o19x2027])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0007 : Tree := (.leaf
    [o19x1705,o19x1708,o19x2392,o19x2305,o19x1992,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0008 : Tree := (.leaf
    [o19x2392,o19x2305,o19x1804,o19x1995,o19x1815,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0009 : Tree := (.split [o19x1792, o19x1991, o19x1989,
    o19x1816] q19x2f5Part0005 q19x2f5Part0006 q19x2f5Part0007 q19x2f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0010 : Tree := (.leaf [o19x1970, o19x2354, o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0011 : Tree := (.leaf [o19x1785,o19x1989])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0012 : Tree := (.leaf
    [o19x2266,o19x1970,o19x2354,o19x2247,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0013 : Tree := (.leaf
    [o19x2266,o19x1970,o19x2354,o19x2247,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0014 : Tree := (.split [o19x1705, o19x1713, o19x1991,
    o19x2392, o19x2305, o19x2376, o19x2001, o19x2002] q19x2f5Part0010 q19x2f5Part0011
    q19x2f5Part0012 q19x2f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0015 : Tree := (.leaf [o19x1705, o19x1713, o19x1792,
    o19x1991,
   o19x1989, o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0016 : Tree := (.leaf [o19x1792,o19x1991,o19x1804])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0017 : Tree := (.leaf
    [o19x1705,o19x1713,o19x1991,o19x2211,o19x2158,o19x2002])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0018 : Tree := (.leaf
    [o19x1792,o19x2457,o19x1804,o19x2211,o19x2158])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0019 : Tree := (.split [o19x1785, o19x2392, o19x2305,
    o19x2001] q19x2f5Part0015 q19x2f5Part0016 q19x2f5Part0017 q19x2f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0020 : Tree := (.split [o19x1974, o19x1848, o19x1767,
    o19x1730, o19x1920,
    o19x1839, o19x1990, o19x1662, o19x1790, o19x1664, o19x1826, o19x1752, o19x1950, o19x1980,
    o19x1841, o19x1981, o19x1779, o19x1780, o19x1935, o19x1936, o19x1876, o19x1938, o19x1680,
    o19x1809, o19x1781, o19x1988, o19x2389, o19x1943, o19x1856, o19x2423, o19x1953, o19x1698]
    q19x2f5Part0004 q19x2f5Part0009 q19x2f5Part0014 q19x2f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0021 : Tree := (.leaf [o19x1728, o19x1950, o19x1889,
    o19x1799, o19x1992, o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0022 : Tree := (.leaf
    [o19x1728,o19x1955,o19x2305,o19x1889,o19x1799,o19x1992,o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0023 : Tree := (.leaf
    [o19x1950,o19x2392,o19x2305,o19x1889,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0024 : Tree := (.leaf
    [o19x2245,o19x2392,o19x2305,o19x1889,o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0025 : Tree := (.split [o19x1974, o19x1730, o19x1990,
    o19x1662, o19x1981, o19x1785, o19x1852, o19x1988, o19x1815,
   o19x2027] q19x2f5Part0021 q19x2f5Part0022 q19x2f5Part0023 q19x2f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0026 : Tree := (.leaf [o19x1974, o19x1656])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0027 : Tree := (.leaf [o19x1974,o19x1656])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0028 : Tree := (.leaf [o19x1974,o19x1990,o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0029 : Tree := (.leaf [o19x1656])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0030 : Tree := (.split [o19x1885, o19x1730, o19x1955,
    o19x2236, o19x1785, o19x2305, o19x1889, o19x1799,
   o19x2261, o19x1852, o19x1818] q19x2f5Part0026 q19x2f5Part0027 q19x2f5Part0028
    q19x2f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0031 : Tree := (.leaf [o19x1950, o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0032 : Tree := (.leaf [o19x2245,o19x1889,o19x1988,o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0033 : Tree := (.leaf [o19x1950,o19x2211,o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0034 : Tree := (.leaf
    [o19x2245,o19x1889,o19x2528,o19x1988,o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0035 : Tree := (.split [o19x1974, o19x1730, o19x1990,
    o19x1662, o19x1981, o19x1785, o19x2392, o19x2305,
   o19x2001] q19x2f5Part0031 q19x2f5Part0032 q19x2f5Part0033 q19x2f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0036 : Tree := (.leaf [o19x1974, o19x1730, o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0037 : Tree := (.leaf [o19x1730,o19x2256,o19x2236])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0038 : Tree := (.leaf
    [o19x1974,o19x1730,o19x2269,o19x2256,o19x1662,o19x2528])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0039 : Tree := (.leaf
    [o19x1886,o19x1974,o19x2256,o19x1662,o19x2528])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0040 : Tree := (.split [o19x1885, o19x1990, o19x2259,
    o19x1955, o19x2392, o19x2305, o19x1889, o19x2457,
   o19x2261, o19x1852, o19x1818] q19x2f5Part0036 q19x2f5Part0037 q19x2f5Part0038
    q19x2f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0041 : Tree := (.split [o19x1848, o19x1767, o19x1824,
    o19x1839, o19x1661, o19x1790, o19x1664, o19x1826,
   o19x1792, o19x1752, o19x1877, o19x1841, o19x1780, o19x1935, o19x1797, o19x1876, o19x1875,
   o19x1804, o19x1938, o19x1740, o19x1680, o19x2526, o19x2447, o19x2527, o19x1809, o19x1781,
   o19x1811, o19x1816, o19x1943, o19x1856, o19x2300, o19x1953, o19x1901, o19x1944] q19x2f5Part0025
    q19x2f5Part0030 q19x2f5Part0035 q19x2f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0042 : Tree := (.leaf [o19x1920])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0043 : Tree := (.leaf [o19x1920])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0044 : Tree := (.leaf [o19x2304])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0045 : Tree := (.leaf [o19x2304])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0046 : Tree := (.split [o19x1970, o19x1705, o19x2177,
    o19x2354, o19x1664,
   o19x1752, o19x2144, o19x1957, o19x2347, o19x2530, o19x2376, o19x1988, o19x1953] q19x2f5Part0042
    q19x2f5Part0043 q19x2f5Part0044 q19x2f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0047 : Tree := (.leaf [o19x1970, o19x1705, o19x2177,
    o19x2354, o19x2144,
   o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0048 : Tree := (.leaf
    [o19x1886,o19x1826,o19x1792,o19x1935,o19x2457,o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0049 : Tree := (.leaf
    [o19x2304,o19x1970,o19x2177,o19x2354,o19x2144,o19x1988])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0050 : Tree := (.leaf
    [o19x1970,o19x2177,o19x2144,o19x2457,o19x2233])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0051 : Tree := (.split [o19x1920, o19x1664, o19x1752,
    o19x1938, o19x2386, o19x1781, o19x1896, o19x2531,
   o19x1697, o19x1953, o19x1698] q19x2f5Part0047 q19x2f5Part0048 q19x2f5Part0049
    q19x2f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0054 : Tree := (.leaf [o19x2092])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0055 : Tree := (.leaf [o19x2092])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0056 : Tree := (.split [o19x2304, o19x1886, o19x1970,
    o19x2177, o19x2354, o19x2257, o19x2144, o19x2347,
   o19x2376, o19x2390, o19x2309] q19x2f5Part0052 q19x2f5Part0053 q19x2f5Part0054
    q19x2f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0058 : Tree := (.leaf [o19x2457])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0060 : Tree := (.leaf [o19x2416])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0061 : Tree := (.split [o19x2304, o19x1886, o19x1970,
    o19x2177, o19x2354, o19x2257, o19x1752, o19x2144,
   o19x2347, o19x2309] q19x2f5Part0057 q19x2f5Part0058 q19x2f5Part0059 q19x2f5Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0062 : Tree := (.split [o19x2266, o19x1974, o19x1657,
    o19x2126, o19x1839, o19x1990, o19x1662, o19x2299,
   o19x2156, o19x1918, o19x2111, o19x1849, o19x1950, o19x2247, o19x1980, o19x1934, o19x2392,
   o19x2305, o19x1780, o19x2529, o19x1680, o19x1722, o19x2158, o19x2467, o19x1810, o19x2389,
   o19x2001, o19x1943, o19x2423] q19x2f5Part0046 q19x2f5Part0051 q19x2f5Part0056
    q19x2f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0063 : Tree := (.leaf [o19x1826, o19x1935])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0064 : Tree := (.leaf [o19x1826,o19x2245,o19x1935,o19x2471])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0065 : Tree := (.leaf [o19x2266,o19x2177,o19x2295,o19x2413])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0066 : Tree := (.leaf [o19x2266,o19x2177,o19x2295,o19x2413])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0067 : Tree := (.split [o19x1839, o19x1661, o19x2299,
    o19x1918,
   o19x2111, o19x1792, o19x1877, o19x1841, o19x1936, o19x1876, o19x2211, o19x2529, o19x1680,
   o19x2389, o19x2001, o19x1943, o19x1953] q19x2f5Part0063 q19x2f5Part0064 q19x2f5Part0065
    q19x2f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0068 : Tree := (.leaf [o19x1885, o19x1955,
   o19x1889, o19x2529, o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0069 : Tree := (.leaf [o19x1885,o19x1955,o19x2236,o19x1889])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0070 : Tree := (.leaf
    [o19x1885,o19x1955,o19x2295,o19x2275,o19x2211,o19x2529,o19x2001])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0071 : Tree := (.leaf
    [o19x1885,o19x1955,o19x2295,o19x2275,o19x2236,o19x1889])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0072 : Tree := (.split [o19x1839, o19x1661, o19x1918,
    o19x1826, o19x1792, o19x1877, o19x1841, o19x2245,
   o19x1797, o19x1876, o19x2471, o19x1680, o19x1818, o19x2309] q19x2f5Part0068 q19x2f5Part0069
    q19x2f5Part0070 q19x2f5Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0073 : Tree := (.leaf [o19x1970, o19x2144, o19x2531])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0074 : Tree := (.leaf [o19x1792,o19x2531])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0075 : Tree := (.leaf [o19x1970,o19x2144,o19x2531])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0076 : Tree := (.leaf [o19x2267,o19x1970,o19x2144])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0077 : Tree := (.split [o19x2266, o19x2254, o19x2177,
    o19x1839, o19x2299, o19x2257, o19x1918, o19x2111,
   o19x2295, o19x2245, o19x2347, o19x2529, o19x2389, o19x1943, o19x2309, o19x2413] q19x2f5Part0073
    q19x2f5Part0074 q19x2f5Part0075 q19x2f5Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0078 : Tree := (.leaf [o19x1839, o19x2529, o19x1943])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0079 : Tree := (.leaf [o19x1885,o19x2236,o19x1818])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0080 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0081 : Tree := (.leaf [o19x1885,o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0082 : Tree := (.split [o19x2266, o19x2254, o19x2177,
    o19x2256, o19x2257, o19x1918, o19x2111, o19x1792,
   o19x1877, o19x2295, o19x2275, o19x1841, o19x2245, o19x2192, o19x2534, o19x2309, o19x2413]
    q19x2f5Part0078 q19x2f5Part0079 q19x2f5Part0080 q19x2f5Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0083 : Tree := (.split [o19x1886, o19x1974, o19x1848,
    o19x1767, o19x1920, o19x1990, o19x2259, o19x1752,
   o19x2392, o19x2289, o19x2305, o19x2457, o19x1875, o19x1804, o19x2528, o19x2291, o19x2447,
   o19x2233, o19x2532, o19x1697, o19x2533] q19x2f5Part0067 q19x2f5Part0072 q19x2f5Part0077
    q19x2f5Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0084 : Tree := (.split [o19x1724, o19x1984, o19x1770,
    o19x1725, o19x1754, o19x2296, o19x1916,
    o19x2288, o19x1734, o19x1975, o19x2401, o19x1777, o19x1735, o19x1982, o19x2387, o19x1961,
    o19x1853, o19x1994, o19x2000, o19x2362, o19x1833, o19x2524, o19x2448, o19x1985, o19x1977,
    o19x1996, o19x1919, o19x1761, o19x1969, o19x1814, o19x2364, o19x1986, o19x2380, o19x1987,
    o19x1859, o19x1979, o19x2525] q19x2f5Part0020 q19x2f5Part0041 q19x2f5Part0062
    q19x2f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0085 : Tree := (.leaf [o19x1886, o19x1730])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0086 : Tree := (.leaf [o19x1886,o19x1730])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0087 : Tree := (.leaf [o19x1730])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0088 : Tree := (.leaf [o19x1886,o19x1878,o19x1918])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0089 : Tree := (.split [o19x1724, o19x1656, o19x1661,
    o19x2288, o19x1785, o19x2305, o19x1780,
   o19x1799, o19x1876, o19x2261, o19x1680] q19x2f5Part0085 q19x2f5Part0086 q19x2f5Part0087
    q19x2f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0090 : Tree := (.leaf [o19x1789, o19x1661, o19x1785,
    o19x1890, o19x1876, o19x2261,
   o19x1680])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0091 : Tree := (.leaf
    [o19x1789,o19x1863,o19x1785,o19x1890,o19x1876,o19x1680])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0092 : Tree := (.leaf
    [o19x2228,o19x2457,o19x1876,o19x2261,o19x1680])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0093 : Tree := (.leaf
    [o19x1863,o19x2457,o19x1876,o19x2261,o19x1911])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0094 : Tree := (.split [o19x1886, o19x1656, o19x1878,
    o19x1918, o19x1868, o19x1780, o19x1799, o19x1803,
   o19x1892, o19x1740] q19x2f5Part0090 q19x2f5Part0091 q19x2f5Part0092 q19x2f5Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0095 : Tree := (.leaf [o19x1656, o19x2296, o19x2288])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0096 : Tree := (.leaf [o19x1886,o19x1656,o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0097 : Tree := (.leaf
    [o19x1886,o19x1974,o19x1878,o19x2296,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0098 : Tree := (.leaf
    [o19x1886,o19x1656,o19x1878,o19x2259,o19x2296,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0099 : Tree := (.split [o19x1724, o19x2269, o19x1661,
    o19x1918, o19x2392, o19x2305, o19x1780, o19x2457,
   o19x1876, o19x2261, o19x1680] q19x2f5Part0095 q19x2f5Part0096 q19x2f5Part0097
    q19x2f5Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0100 : Tree := (.leaf [o19x2228, o19x1876, o19x1892,
    o19x1680])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0101 : Tree := (.leaf [o19x1863,o19x1892])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0102 : Tree := (.leaf
    [o19x2228,o19x1876,o19x1892,o19x1680,o19x2532])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0103 : Tree := (.leaf [o19x1863,o19x1892,o19x2220])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0104 : Tree := (.split [o19x1886, o19x1656, o19x1878,
    o19x1918, o19x1868, o19x2457, o19x1799, o19x2261,
   o19x1911] q19x2f5Part0100 q19x2f5Part0101 q19x2f5Part0102 q19x2f5Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0105 : Tree := (.split [o19x1848, o19x1767, o19x1659,
    o19x1772, o19x1839, o19x1754,
   o19x1955, o19x1826, o19x1714, o19x1916, o19x1792, o19x1752, o19x1735, o19x1889, o19x1852,
   o19x1801, o19x1808, o19x1853, o19x2238, o19x1854, o19x1833, o19x1811, o19x1996, o19x1919,
   o19x1761, o19x2027, o19x1817, o19x1818, o19x2270, o19x2381, o19x2537, o19x1944, o19x1946,
   o19x1822] q19x2f5Part0089 q19x2f5Part0094 q19x2f5Part0099 q19x2f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0106 : Tree := (.leaf [o19x1789, o19x1887, o19x1890,
    o19x1803, o19x1740, o19x1761,
   o19x1898])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0107 : Tree := (.leaf
    [o19x1789,o19x1865,o19x1890,o19x1803,o19x1911,o19x1906,o19x1898])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0108 : Tree := (.leaf
    [o19x2457,o19x2261,o19x1803,o19x1911,o19x1761,o19x1898])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0109 : Tree := (.leaf
    [o19x1910,o19x1865,o19x1890,o19x2457,o19x2261,o19x1911])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0110 : Tree := (.split [o19x1861, o19x1752,
   o19x1891, o19x1853] q19x2f5Part0106 q19x2f5Part0107 q19x2f5Part0108 q19x2f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0111 : Tree := (.leaf [o19x1789, o19x1752, o19x1803])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0112 : Tree := (.leaf [o19x1803,o19x1867,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0113 : Tree := (.leaf [o19x1752,o19x2457,o19x2261,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0114 : Tree := (.leaf [o19x2261,o19x1915,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0115 : Tree := (.split [o19x1910, o19x1865, o19x1861,
    o19x1890, o19x1799, o19x1891, o19x1911, o19x1906] q19x2f5Part0111 q19x2f5Part0112
    q19x2f5Part0113 q19x2f5Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0116 : Tree := (.leaf [o19x1861,o19x1752,o19x1761])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0117 : Tree := (.leaf
    [o19x1910,o19x1865,o19x1861,o19x1752,o19x1891,o19x1912])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0118 : Tree := (.leaf
    [o19x1752,o19x2392,o19x2220,o19x1761,o19x2202])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0119 : Tree := (.leaf
    [o19x1910,o19x1865,o19x1861,o19x1912,o19x2220,o19x2202])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0120 : Tree := (.split [o19x2457,o19x1799,o19x2261,o19x1911]
    q19x2f5Part0116 q19x2f5Part0117 q19x2f5Part0118 q19x2f5Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0121 : Tree := (.leaf [o19x1799, o19x1891])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0122 : Tree := (.leaf [o19x1928,o19x2424,o19x2227])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0123 : Tree := (.leaf
    [o19x1928,o19x2267,o19x2424,o19x2227,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0124 : Tree := (.leaf
    [o19x1928,o19x2267,o19x2424,o19x2227,o19x2248])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0125 : Tree := (.split [o19x1910, o19x1865, o19x1861,
    o19x2457, o19x2261, o19x1911, o19x1912, o19x2449] q19x2f5Part0121 q19x2f5Part0122
    q19x2f5Part0123 q19x2f5Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0126 : Tree := (.split [o19x1886, o19x1848, o19x1767,
    o19x1656, o19x1878, o19x1659, o19x1772, o19x1839,
   o19x1773, o19x1918, o19x1826, o19x1714, o19x1862, o19x1868, o19x1792, o19x1863, o19x1795,
   o19x1889, o19x1796, o19x1852, o19x1801, o19x1892, o19x1808, o19x2273, o19x2440, o19x1854,
   o19x1833, o19x1844, o19x1817, o19x1818, o19x1946, o19x1822] q19x2f5Part0110 q19x2f5Part0115
    q19x2f5Part0120 q19x2f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0127 : Tree := (.leaf [o19x1724, o19x1661, o19x2288,
    o19x1876])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0128 : Tree := (.leaf
    [o19x1724,o19x1661,o19x1876,o19x1911,o19x2539])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0129 : Tree := (.leaf
    [o19x1724,o19x1661,o19x2295,o19x2288,o19x2275,o19x1876])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0130 : Tree := (.leaf
    [o19x1724,o19x1661,o19x2295,o19x2275,o19x1911,o19x2220,o19x2539])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0131 : Tree := (.split [o19x1839, o19x1990, o19x1955,
    o19x1826,
   o19x1714, o19x2228, o19x1916, o19x1752, o19x1735, o19x1889, o19x1680, o19x2241, o19x2380,
   o19x1818] q19x2f5Part0127 q19x2f5Part0128 q19x2f5Part0129 q19x2f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0132 : Tree := (.leaf [o19x1839, o19x2228, o19x1801,
    o19x2380])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0133 : Tree := (.leaf [o19x1839,o19x1801])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0134 : Tree := (.leaf [o19x2267,o19x2258,o19x2248,o19x2476])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0135 : Tree := (.leaf [o19x2267,o19x2258,o19x2248,o19x2476])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0136 : Tree := (.split [o19x2203, o19x2109, o19x1990,
    o19x1955, o19x1826, o19x1714, o19x1916, o19x1752,
   o19x1795, o19x1889, o19x1911, o19x1808, o19x2273, o19x1854, o19x2220, o19x2539] q19x2f5Part0132
    q19x2f5Part0133 q19x2f5Part0134 q19x2f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0137 : Tree := (.leaf [o19x1724, o19x2288, o19x1680])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0138 : Tree := (.leaf [o19x1826,o19x1808,o19x2539])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0139 : Tree := (.leaf [o19x1724,o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0140 : Tree := (.leaf [o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0141 : Tree := (.split [o19x2267, o19x2254, o19x2109,
    o19x1990, o19x2257, o19x2258, o19x2296, o19x1714,
   o19x2228, o19x1916, o19x1752, o19x2295, o19x2248, o19x2225, o19x2540, o19x2241, o19x2476]
    q19x2f5Part0137 q19x2f5Part0138 q19x2f5Part0139 q19x2f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0142 : Tree := (.leaf [o19x1752, o19x2541])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0143 : Tree := (.leaf [o19x1928,o19x2227,o19x2541])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0144 : Tree := (.leaf [o19x2266,o19x1928,o19x2227])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0145 : Tree := (.leaf [o19x1928,o19x2227,o19x2541])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0146 : Tree := (.split [o19x2267, o19x2254, o19x2203,
    o19x2109, o19x1990, o19x2257, o19x2258, o19x1826,
   o19x2228, o19x2248, o19x2117, o19x1808, o19x2273, o19x2241, o19x2476, o19x2539] q19x2f5Part0142
    q19x2f5Part0143 q19x2f5Part0144 q19x2f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0147 : Tree := (.split [o19x1886, o19x1974, o19x1848,
    o19x1767, o19x2269, o19x1773, o19x1918, o19x1792,
   o19x2392, o19x2260, o19x2457, o19x2261, o19x2184, o19x2528, o19x1741, o19x2538, o19x1919,
   o19x1761, o19x2532, o19x2381, o19x2237] q19x2f5Part0131 q19x2f5Part0136 q19x2f5Part0141
    q19x2f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0148 : Tree := (.leaf [o19x1974, o19x1839,
   o19x1752, o19x2392, o19x1801, o19x1892])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0149 : Tree := (.leaf
    [o19x1928,o19x1910,o19x2424,o19x2258,o19x2227,o19x1892])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0150 : Tree := (.leaf
    [o19x1928,o19x2258,o19x2227,o19x2392,o19x2184])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0151 : Tree := (.leaf
    [o19x1928,o19x2253,o19x2424,o19x2258,o19x2227,o19x2184])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0152 : Tree := (.split [o19x1659, o19x1773, o19x1792,
    o19x1993, o19x2541,
   o19x1741, o19x1854, o19x1844, o19x1817, o19x2456, o19x1822] q19x2f5Part0148 q19x2f5Part0149
    q19x2f5Part0150 q19x2f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0153 : Tree := (.leaf [o19x1773])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0154 : Tree := (.leaf [o19x1773])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0155 : Tree := (.leaf [o19x2253])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0156 : Tree := (.leaf [o19x2253])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0157 : Tree := (.split [o19x1928, o19x1910, o19x2424,
    o19x1659, o19x2258, o19x2227, o19x1792, o19x2117,
   o19x1915, o19x1892, o19x1854, o19x2543, o19x2449] q19x2f5Part0153 q19x2f5Part0154
    q19x2f5Part0155 q19x2f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0158 : Tree := (.leaf [o19x2392])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0160 : Tree := (.leaf [o19x2480])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0162 : Tree := (.split [o19x1928, o19x2253, o19x1974,
    o19x2254, o19x2424, o19x2258, o19x2227, o19x1792,
   o19x2117, o19x2241] q19x2f5Part0158 q19x2f5Part0159 q19x2f5Part0160 q19x2f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0165 : Tree := (.leaf [o19x2351])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0166 : Tree := (.leaf [o19x2351])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0167 : Tree := (.split [o19x1928, o19x2253, o19x1974,
    o19x2254, o19x2424, o19x2258, o19x2227, o19x2117,
   o19x2311, o19x2241, o19x2449] q19x2f5Part0163 q19x2f5Part0164 q19x2f5Part0165
    q19x2f5Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0168 : Tree := (.split [o19x1886, o19x2267, o19x1878,
    o19x2203, o19x2255, o19x2109, o19x1990, o19x1825,
   o19x2204, o19x1918, o19x1826, o19x1862, o19x1968, o19x1863, o19x2248, o19x1798, o19x2457,
   o19x2261, o19x1852, o19x1911, o19x1808, o19x2273, o19x2440, o19x2542, o19x2539, o19x1964,
   o19x1947, o19x2402, o19x2202] q19x2f5Part0152 q19x2f5Part0157 q19x2f5Part0162
    q19x2f5Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0169 : Tree := (.split [o19x1907, o19x1885, o19x1903,
    o19x1824, o19x2256, o19x1960, o19x1888, o19x2003,
   o19x2465, o19x1877, o19x2236, o19x2454, o19x1797, o19x1800, o19x1905, o19x2433, o19x1937,
   o19x1927, o19x1875, o19x1804, o19x1893, o19x1894, o19x2471, o19x1871, o19x1951, o19x2535,
   o19x1864, o19x1816, o19x1897, o19x2382, o19x2536, o19x2451, o19x1909, o19x1856, o19x1901,
   o19x1908, o19x1917] q19x2f5Part0105 q19x2f5Part0126 q19x2f5Part0147 q19x2f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0170 : Tree := (.leaf [o19x1992, o19x1814])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0171 : Tree := (.leaf [o19x1814])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0172 : Tree := (.leaf [o19x2208,o19x1992])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0173 : Tree := (.leaf [o19x2208,o19x1992,o19x1814])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0174 : Tree := (.split [o19x1966,
   o19x1662, o19x2354, o19x1734, o19x1876, o19x2390] q19x2f5Part0170 q19x2f5Part0171
    q19x2f5Part0172 q19x2f5Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0175 : Tree := (.leaf [o19x1662, o19x2390])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0176 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0177 : Tree := (.leaf [o19x1662,o19x2208,o19x2390])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0178 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0179 : Tree := (.split [o19x2354, o19x1734, o19x1981,
    o19x1876, o19x1814, o19x2416, o19x2532, o19x1943] q19x2f5Part0175 q19x2f5Part0176
    q19x2f5Part0177 q19x2f5Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0180 : Tree := (.leaf [o19x1966, o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0181 : Tree := (.leaf [o19x1966])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0182 : Tree := (.leaf [o19x1966,o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0183 : Tree := (.leaf [o19x2048])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0184 : Tree := (.split [o19x1662, o19x2354, o19x2208,
    o19x1876, o19x1992, o19x2416, o19x1943, o19x2390] q19x2f5Part0180 q19x2f5Part0181
    q19x2f5Part0182 q19x2f5Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0185 : Tree := (.leaf [o19x1662])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0186 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0187 : Tree := (.leaf [o19x2308])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0188 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0189 : Tree := (.split [o19x2107,o19x2354,o19x1877,o19x2208]
    q19x2f5Part0185 q19x2f5Part0186 q19x2f5Part0187 q19x2f5Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0190 : Tree := (.split [o19x1724, o19x1984, o19x1770,
   o19x2304, o19x1970, o19x2126, o19x1754, o19x2299, o19x2156, o19x2092, o19x1849, o19x2144,
   o19x2245, o19x1777, o19x1934, o19x1735, o19x2118, o19x2347, o19x2000, o19x2362, o19x2306,
   o19x2467, o19x2412, o19x1998, o19x2389, o19x2400, o19x2423, o19x2309] q19x2f5Part0174
    q19x2f5Part0179 q19x2f5Part0184 q19x2f5Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0191 : Tree := (.leaf [o19x1752, o19x1734])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0192 : Tree := (.leaf [o19x2107,o19x1752])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0193 : Tree := (.leaf [o19x2107,o19x1877])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0194 : Tree := (.leaf [o19x2107,o19x1877])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0195 : Tree := (.split [o19x1724, o19x1984,
   o19x1770, o19x1970, o19x1848, o19x2299, o19x1849, o19x2144, o19x2347, o19x2529, o19x2000,
   o19x2448, o19x1814] q19x2f5Part0191 q19x2f5Part0192 q19x2f5Part0193 q19x2f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0196 : Tree := (.leaf [o19x1734, o19x2401])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0197 : Tree := (.leaf [o19x1885])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0198 : Tree := (.leaf [o19x2107,o19x1970])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0199 : Tree := (.leaf [o19x2550,o19x2108,o19x2551,o19x2149])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0200 : Tree := (.split [o19x1724, o19x1907, o19x1770,
    o19x1848, o19x1767, o19x2256, o19x1773, o19x1752,
   o19x1877, o19x2000, o19x2448] q19x2f5Part0196 q19x2f5Part0197 q19x2f5Part0198
    q19x2f5Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0201 : Tree := (.leaf
    [o19x1724,o19x1984,o19x1770,o19x2107,o19x1970,o19x2092,o19x1877,o19x2144,o19x2268])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0202 : Tree := (.leaf [o19x1724, o19x1770])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0203 : Tree := (.leaf [o19x1770,o19x1903])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0204 : Tree := (.leaf [o19x2137,o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0205 : Tree := (.leaf [o19x2137,o19x2083,o19x2038])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0206 : Tree := (.split [o19x1984, o19x2107, o19x1970,
    o19x1848, o19x2108, o19x2256, o19x2174, o19x1888,
   o19x1877, o19x2260, o19x2232, o19x2229, o19x2282, o19x2448, o19x2246, o19x1814, o19x2244,
   o19x2301, o19x2268] q19x2f5Part0202 q19x2f5Part0203 q19x2f5Part0204 q19x2f5Part0205)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0207 : Tree := (.split [o19x2547, o19x1886, o19x2267,
    o19x2254, o19x2126, o19x2259, o19x2411, o19x2245,
   o19x1934, o19x2305, o19x2457, o19x2261, o19x1763, o19x2187, o19x1893, o19x1965, o19x2446,
   o19x2362, o19x2302, o19x2447, o19x2412, o19x2159, o19x2192, o19x1969, o19x2548, o19x2532,
   o19x2381, o19x2382, o19x2549, o19x2310, o19x2309, o19x2533] q19x2f5Part0195 q19x2f5Part0200
    q19x2f5Part0201 q19x2f5Part0206)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0208 : Tree := (.leaf [o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0209 : Tree := (.leaf [o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0210 : Tree := (.leaf [o19x1735])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0212 : Tree := (.split [o19x1724, o19x2126,
   o19x1754, o19x1849, o19x2048] q19x2f5Part0208 q19x2f5Part0209 q19x2f5Part0210
    q19x2f5Part0211)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0213 : Tree := (.leaf [o19x1724, o19x1886,
   o19x1849])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0214 : Tree := (.leaf [o19x1724,o19x1886,o19x2040])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0215 : Tree := (.leaf [o19x1724,o19x2040,o19x1754])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0216 : Tree := (.leaf [o19x1886,o19x2040,o19x1888,o19x2297])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0217 : Tree := (.split [o19x2547, o19x2267, o19x2259,
    o19x2187, o19x1969, o19x2310] q19x2f5Part0213 q19x2f5Part0214 q19x2f5Part0215
    q19x2f5Part0216)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0218 : Tree := (.leaf [o19x1849])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0219 : Tree := (.leaf [o19x1849])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0220 : Tree := (.leaf [o19x2423])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0221 : Tree := (.leaf [o19x2267])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0222 : Tree := (.split
    [o19x1750,o19x2298,o19x2126,o19x2040,o19x2110,o19x2116,o19x2290] q19x2f5Part0218
    q19x2f5Part0219 q19x2f5Part0220 q19x2f5Part0221)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0223 : Tree := (.leaf [o19x1754,
   o19x1849, o19x1969, o19x1998, o19x2300])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0224 : Tree := (.leaf [o19x2137,o19x2259,o19x1969])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0225 : Tree := (.leaf [o19x2137,o19x2290,o19x2300])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0226 : Tree := (.leaf [o19x2137,o19x2300,o19x2268])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0227 : Tree := (.split [o19x2294, o19x2267, o19x2040,
    o19x2110, o19x1888, o19x2297, o19x2310] q19x2f5Part0223 q19x2f5Part0224 q19x2f5Part0225
    q19x2f5Part0226)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0228 : Tree := (.split [o19x1984, o19x2083, o19x2304,
    o19x1970, o19x2108, o19x2299, o19x2156, o19x2092,
   o19x2106, o19x1877, o19x2208, o19x2280, o19x2144, o19x2245, o19x1777, o19x1934, o19x2118,
   o19x2232, o19x2348, o19x2349, o19x2000, o19x2149, o19x2067, o19x2306, o19x2552, o19x2159,
   o19x2068, o19x2246, o19x2389, o19x2250, o19x2308, o19x2309] q19x2f5Part0212 q19x2f5Part0217
    q19x2f5Part0222 q19x2f5Part0227)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0229 : Tree := (.leaf [o19x2304, o19x2244,
   o19x2250])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0230 : Tree := (.leaf [o19x2137,o19x2244])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0231 : Tree := (.leaf [o19x2137,o19x2244,o19x2250])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0232 : Tree := (.leaf [o19x2137,o19x2244])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0233 : Tree := (.split [o19x2547, o19x2156, o19x2297,
    o19x2305, o19x2348] q19x2f5Part0229 q19x2f5Part0230 q19x2f5Part0231 q19x2f5Part0232)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0234 : Tree := (.leaf [o19x2156,o19x2297,o19x2348])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0235 : Tree := (.leaf [o19x2038])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0236 : Tree := (.leaf [o19x2038,o19x2156,o19x2116])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0237 : Tree := (.leaf [o19x2038,o19x2116])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0238 : Tree := (.split [o19x2137,o19x2547,o19x2244,o19x2533]
    q19x2f5Part0234 q19x2f5Part0235 q19x2f5Part0236 q19x2f5Part0237)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0243 : Tree := (.split
    [o19x2137,o19x2547,o19x2278,o19x2156,o19x2297,o19x2116,o19x2244,o19x2250] q19x2f5Part0239
    q19x2f5Part0240 q19x2f5Part0241 q19x2f5Part0242)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0244 : Tree := (.leaf [o19x2547])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0246 : Tree := (.leaf [o19x2547])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0247 : Tree := (.leaf [o19x2130])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0248 : Tree := (.split [o19x2137,o19x2038,o19x2116,o19x2244]
    q19x2f5Part0244 q19x2f5Part0245 q19x2f5Part0246 q19x2f5Part0247)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0249 : Tree := (.split [o19x1984, o19x2083, o19x1886,
    o19x2267, o19x1970, o19x2108, o19x2254, o19x2040,
   o19x2109, o19x2174, o19x2259, o19x1888, o19x2106, o19x1877, o19x2208, o19x2245, o19x2232,
   o19x2187, o19x2229, o19x1893, o19x2282, o19x2283, o19x2241, o19x2216, o19x2302, o19x2149,
   o19x2067, o19x2159, o19x2246, o19x2192, o19x1969, o19x2553, o19x2301, o19x2268, o19x2310]
    q19x2f5Part0233 q19x2f5Part0238 q19x2f5Part0243 q19x2f5Part0248)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0250 : Tree := (.split [o19x2266, o19x2414, o19x1974,
    o19x2177, o19x2269, o19x1839, o19x1990, o19x2257,
   o19x2258, o19x1918, o19x2296, o19x2111, o19x2228, o19x2372, o19x1916, o19x2295, o19x2288,
   o19x2275, o19x1975, o19x2392, o19x2289, o19x2454, o19x1905, o19x1927, o19x2225, o19x2528,
   o19x2064, o19x2249, o19x2476, o19x2544, o19x2366, o19x1985, o19x2545, o19x1919, o19x1986,
   o19x2270, o19x2195, o19x2407, o19x2546, o19x2413] q19x2f5Part0190 q19x2f5Part0207
    q19x2f5Part0228 q19x2f5Part0249)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0251 : Tree := (.leaf [o19x1724])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0252 : Tree := (.leaf [o19x2003,o19x2465])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0253 : Tree := (.leaf [o19x2547,o19x2038,o19x2559,o19x2197])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0254 : Tree := (.leaf [o19x2345,o19x1928])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0255 : Tree := (.split [o19x1907, o19x1885, o19x1903,
    o19x1848, o19x1767, o19x1920, o19x2296,
   o19x1916, o19x1792, o19x2195, o19x2382] q19x2f5Part0251 q19x2f5Part0252 q19x2f5Part0253
    q19x2f5Part0254)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0256 : Tree := (.leaf [o19x2345, o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0257 : Tree := (.leaf [o19x2003,o19x1792])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0258 : Tree := (.leaf [o19x2345,o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0259 : Tree := (.leaf [o19x2345,o19x1916])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0260 : Tree := (.split [o19x1907, o19x1885, o19x1928,
    o19x1903, o19x1767, o19x2203, o19x2227, o19x1968,
   o19x2117, o19x1937, o19x2539, o19x2382, o19x1909] q19x2f5Part0256 q19x2f5Part0257
    q19x2f5Part0258 q19x2f5Part0259)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0261 : Tree := (.leaf [o19x1770, o19x2547, o19x1903])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0262 : Tree := (.leaf [o19x1885,o19x1903])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0263 : Tree := (.leaf [o19x2137,o19x2083,o19x2108])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0264 : Tree := (.leaf [o19x2137,o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0265 : Tree := (.split [o19x1907, o19x2345, o19x1928,
    o19x1767, o19x2038, o19x2040, o19x2296, o19x1916,
   o19x1975, o19x2289, o19x1937, o19x2232, o19x2229, o19x2249, o19x2132, o19x2246, o19x2244,
   o19x2193, o19x2382] q19x2f5Part0261 q19x2f5Part0262 q19x2f5Part0263 q19x2f5Part0264)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0266 : Tree := (.leaf
    [o19x1907,o19x1885,o19x2345,o19x1928,o19x1903,o19x2351,o19x2227,o19x1916,o19x2249])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0267 : Tree := (.split [o19x2266, o19x2550, o19x1974,
   o19x2269, o19x2257, o19x2204, o19x2228, o19x2556, o19x2392, o19x2305, o19x1798, o19x2261,
   o19x1927, o19x2225, o19x2187, o19x2557, o19x2528, o19x2064, o19x2538, o19x2241, o19x2544,
   o19x2447, o19x2448, o19x2159, o19x1855, o19x1986, o19x2270, o19x2381, o19x1899, o19x2383,
   o19x2558] q19x2f5Part0255 q19x2f5Part0260 q19x2f5Part0265 q19x2f5Part0266)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0268 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0269 : Tree := (.leaf [o19x1878,o19x2311])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0270 : Tree := (.leaf [o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0271 : Tree := (.leaf [o19x1878,o19x2113,o19x2311])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0272 : Tree := (.split [o19x2424, o19x2003, o19x1868,
    o19x1889, o19x1937, o19x2480,
   o19x2528, o19x1808] q19x2f5Part0268 q19x2f5Part0269 q19x2f5Part0270 q19x2f5Part0271)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0273 : Tree := (.leaf [o19x1937])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0274 : Tree := (.leaf [o19x1890,o19x1937])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0275 : Tree := (.leaf [o19x2113,o19x1890,o19x1937])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0276 : Tree := (.leaf [o19x2113,o19x1890])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0277 : Tree := (.split
    [o19x1878,o19x2424,o19x1914,o19x2003,o19x1889,o19x2311] q19x2f5Part0273 q19x2f5Part0274
    q19x2f5Part0275 q19x2f5Part0276)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0278 : Tree := (.leaf [o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0279 : Tree := (.leaf [o19x1878])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0280 : Tree := (.leaf [o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0281 : Tree := (.leaf [o19x2213])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0282 : Tree := (.split [o19x2345,o19x2424,o19x1916,o19x2113]
    q19x2f5Part0278 q19x2f5Part0279 q19x2f5Part0280 q19x2f5Part0281)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0283 : Tree := (.leaf [o19x1914])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0284 : Tree := (.leaf [o19x1914,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0285 : Tree := (.leaf [o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0286 : Tree := (.leaf [o19x1914,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0287 : Tree := (.split [o19x1878, o19x2424, o19x2113,
    o19x1889, o19x1890, o19x2480, o19x1808, o19x2311] q19x2f5Part0283 q19x2f5Part0284
    q19x2f5Part0285 q19x2f5Part0286)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0288 : Tree := (.split [o19x1907, o19x1885, o19x1928,
    o19x1903, o19x2253, o19x1824, o19x2203, o19x2255,
   o19x2351, o19x2204, o19x2227, o19x2228, o19x1968, o19x2117, o19x1797, o19x1798, o19x1800,
   o19x2134, o19x1832, o19x2273, o19x2440, o19x2241, o19x2452, o19x2264, o19x2451, o19x1909,
   o19x1901, o19x2402] q19x2f5Part0272 q19x2f5Part0277 q19x2f5Part0282 q19x2f5Part0287)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0289 : Tree := (.leaf [o19x2108])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0290 : Tree := (.leaf [o19x2255,o19x2163,o19x2121])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0291 : Tree := (.leaf [o19x2108,o19x2106])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0292 : Tree := (.leaf [o19x2108,o19x2255,o19x2106])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0293 : Tree := (.split [o19x2083, o19x2550, o19x2232,
    o19x2538] q19x2f5Part0289 q19x2f5Part0290 q19x2f5Part0291 q19x2f5Part0292)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0294 : Tree := (.leaf [o19x2083,o19x2232])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0295 : Tree := (.leaf [o19x2253,o19x2232,o19x2213])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0296 : Tree := (.leaf [o19x2083,o19x2232])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0297 : Tree := (.leaf [o19x2083,o19x2232,o19x2213])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0298 : Tree := (.split
    [o19x2550,o19x2255,o19x2163,o19x2261,o19x2121] q19x2f5Part0294 q19x2f5Part0295
    q19x2f5Part0296 q19x2f5Part0297)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0299 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0300 : Tree := (.leaf [o19x2550])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0301 : Tree := (.leaf [o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0302 : Tree := (.leaf [o19x2550])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0303 : Tree := (.split [o19x2083,o19x2108,o19x2106,o19x2232]
    q19x2f5Part0299 q19x2f5Part0300 q19x2f5Part0301 q19x2f5Part0302)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0306 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0307 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0308 : Tree := (.split
    [o19x2083,o19x2550,o19x2255,o19x2178,o19x2106,o19x2163,o19x2232,o19x2213] q19x2f5Part0304
    q19x2f5Part0305 q19x2f5Part0306 q19x2f5Part0307)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0309 : Tree := (.split [o19x1907, o19x2137, o19x2266,
    o19x1928, o19x1974, o19x2038, o19x2040, o19x2269,
   o19x2257, o19x2174, o19x2111, o19x2228, o19x1916, o19x2113, o19x1975, o19x2116, o19x1927,
   o19x2225, o19x2187, o19x2229, o19x2560, o19x2060, o19x2064, o19x2249, o19x2132, o19x2241,
   o19x2149, o19x2159, o19x2246, o19x2244, o19x2193, o19x2194, o19x2270, o19x2195, o19x2196]
    q19x2f5Part0293 q19x2f5Part0298 q19x2f5Part0303 q19x2f5Part0308)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0310 : Tree := (.leaf [o19x1885, o19x1974, o19x2174])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0311 : Tree := (.leaf [o19x1885,o19x1974,o19x2112])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0312 : Tree := (.leaf [o19x1974,o19x2174,o19x1975,o19x2163])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0313 : Tree := (.leaf [o19x1885,o19x1824,o19x2174])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0314 : Tree := (.split [o19x2266, o19x2550,
   o19x2269, o19x1927, o19x2064, o19x2159] q19x2f5Part0310 q19x2f5Part0311 q19x2f5Part0312
    q19x2f5Part0313)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0315 : Tree := (.leaf [o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0316 : Tree := (.leaf [o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0317 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0318 : Tree := (.leaf [o19x1797])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0319 : Tree := (.split
    [o19x1885,o19x1824,o19x2204,o19x2112,o19x1968] q19x2f5Part0315 q19x2f5Part0316
    q19x2f5Part0317 q19x2f5Part0318)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0320 : Tree := (.leaf [o19x2083,
   o19x2269, o19x1927])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0321 : Tree := (.leaf
    [o19x1824,o19x1968,o19x1832,o19x1927,o19x2238])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0322 : Tree := (.leaf [o19x2083,o19x2249,o19x2238])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0323 : Tree := (.leaf [o19x2083,o19x2249,o19x2238])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0324 : Tree := (.split [o19x2266, o19x2240, o19x2176,
    o19x2174, o19x1975, o19x2163, o19x2064] q19x2f5Part0320 q19x2f5Part0321 q19x2f5Part0322
    q19x2f5Part0323)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0325 : Tree := (.leaf [o19x1968])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0326 : Tree := (.leaf [o19x1968])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0327 : Tree := (.leaf [o19x2266])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0328 : Tree := (.leaf [o19x2440])
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0329 : Tree := (.split
    [o19x1847,o19x2176,o19x1824,o19x2174,o19x2204,o19x2106,o19x2242] q19x2f5Part0325
    q19x2f5Part0326 q19x2f5Part0327 q19x2f5Part0328)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0330 : Tree := (.split [o19x1907, o19x2137, o19x1928,
    o19x2253, o19x2038, o19x2203, o19x2255, o19x2351,
   o19x2227, o19x2228, o19x1916, o19x2113, o19x2046, o19x2116, o19x1798, o19x1800, o19x2134,
   o19x2262, o19x2187, o19x2229, o19x2273, o19x2213, o19x2241, o19x2263, o19x2121, o19x2244,
   o19x2196, o19x2197, o19x2264, o19x1909, o19x2123, o19x2561] q19x2f5Part0314 q19x2f5Part0319
    q19x2f5Part0324 q19x2f5Part0329)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0331 : Tree := (.split [o19x2477, o19x1886, o19x2267,
    o19x2254, o19x2177, o19x2256, o19x2109, o19x1990,
   o19x2258, o19x2259, o19x1918, o19x1826, o19x1888, o19x2439, o19x1877, o19x2295, o19x2248,
   o19x2236, o19x2245, o19x1982, o19x2260, o19x2457, o19x2387, o19x1875, o19x1893, o19x2476,
   o19x2472, o19x2554, o19x2216, o19x2302, o19x2192, o19x1969, o19x2532, o19x2549, o19x2437,
   o19x2268, o19x2310, o19x2413, o19x1908, o19x2555] q19x2f5Part0267 q19x2f5Part0288
    q19x2f5Part0309 q19x2f5Part0330)
/-- Generated certificate helper. -/
noncomputable def q19x2f5Part0332 : Tree := (.split [] q19x2f5Part0084 q19x2f5Part0169
    q19x2f5Part0250 q19x2f5Part0331)

/-- Generated certificate tree. -/
noncomputable def q19x2f5 : Tree := q19x2f5Part0332
theorem okq19x2f5 : (covered 19 dirs19 (1, 0, 3) (0, 0, -1) (1, 1, 0) q19x2f5 |||
  (sunMask% [
      "290080000080000004z10/2z15/4z114/100800000008a0000000002z279/1z40/210c40000011",
      "08z120/8z18/1z99/1554c800002200000050000002a64z12/2200248z356/3000000120000c00",
      "08121004z15/18z14/4140000800040605z112/2000002z17/dc4303z63/31z11/201803001101",
      "000000044444000000888z12/22z10/8z19/400002220000002z12/2000000000400000008z35/",
      "4z272/4800010100008001z29/108z11/1z113/1008z16/2100002004z99/5402z13/500800020",
      "1000002z305/13z13/1802000000802009800004z12/84z33/1z35/40401008000402z30/1z14/",
      "1z17/200800001088000000008000000004z27/az15/42001001z49/802z28/220000000002000",
      "004z351/1000000800000000220000008z40/108004z38/840000001z142/4z99/1z345/480000",
      "024000002200000008z46/42460030004z35/1z26/22z20/3200000008z65/2z24/400000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
