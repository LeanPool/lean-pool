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


/-- Subdivision tree `q19x2f1` for the tripleq19x2face1 case. -/
noncomputable def q19x2f1_part_0000 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0001 : Tree := (.leaf [o19x2103,o19x2104,o19x2105])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0002 : Tree := (.leaf [o19x2106,o19x2104,o19x2105])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0003 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0004 : Tree := (.split [o19x1723, o19x2082, o19x2083,
    o19x2084, o19x2085,
    o19x2086, o19x2087, o19x2088, o19x2089, o19x1966, o19x2090, o19x2091, o19x1774, o19x2092,
    o19x1948, o19x2093, o19x1716, o19x2094, o19x2095, o19x2096, o19x2097, o19x2098, o19x2099,
    o19x2100, o19x2101, o19x2102] q19x2f1_part_0000 q19x2f1_part_0001 q19x2f1_part_0002
    q19x2f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0005 : Tree := (.leaf [o19x1716, o19x2099])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0006 : Tree := (.leaf [o19x2130,o19x2131])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0007 : Tree := (.leaf [o19x1716,o19x2099])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0008 : Tree := (.leaf [o19x2132,o19x2130])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0009 : Tree := (.split [o19x2083, o19x2085, o19x2086,
   o19x2087, o19x2126, o19x1966, o19x2090, o19x2091, o19x1948, o19x2094, o19x2095, o19x2127,
   o19x2096, o19x2097, o19x2128, o19x2129] q19x2f1_part_0005 q19x2f1_part_0006 q19x2f1_part_0007
    q19x2f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0010 : Tree := (.leaf [o19x2083, o19x2086, o19x2087,
    o19x1966, o19x2096, o19x2097, o19x2129,
   o19x2105])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0011 : Tree := (.leaf
    [o19x2137,o19x2083,o19x2087,o19x2138,o19x2105])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0012 : Tree := (.leaf
    [o19x2137,o19x2083,o19x2086,o19x2087,o19x2139,o19x2129,o19x2105])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0013 : Tree := (.leaf
    [o19x2140,o19x2141,o19x2097,o19x2142,o19x2129,o19x2143])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0014 : Tree := (.split [o19x2085, o19x2126, o19x2091,
    o19x2133, o19x2134, o19x2130, o19x2131, o19x2135,
   o19x2136] q19x2f1_part_0010 q19x2f1_part_0011 q19x2f1_part_0012 q19x2f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0015 : Tree := (.leaf [o19x1950, o19x2148, o19x2149])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0016 : Tree := (.leaf [o19x2137,o19x2139,o19x2149])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0017 : Tree := (.leaf [o19x2137,o19x1950,o19x2149])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0018 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0019 : Tree := (.split [o19x2083, o19x2086, o19x2087,
    o19x2088, o19x2126, o19x1966, o19x2091, o19x1948,
   o19x2144, o19x2127, o19x2096, o19x2097, o19x2145, o19x2130, o19x2000, o19x2131, o19x2129,
   o19x2146, o19x2102, o19x2147, o19x2135] q19x2f1_part_0015 q19x2f1_part_0016 q19x2f1_part_0017
    q19x2f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0020 : Tree := (.leaf [o19x2091, o19x2132])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0021 : Tree := (.leaf [o19x2091,o19x2132])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0022 : Tree := (.leaf [o19x2091,o19x2131])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0023 : Tree := (.leaf [o19x2132])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0024 : Tree := (.split [o19x2085, o19x2086, o19x2140,
    o19x1966, o19x2022, o19x2090, o19x2133, o19x2094,
   o19x2097, o19x2142, o19x2134, o19x2150, o19x2130, o19x2128, o19x2151, o19x2152, o19x2143]
    q19x2f1_part_0020 q19x2f1_part_0021 q19x2f1_part_0022 q19x2f1_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0025 : Tree := (.split [o19x1723, o19x2084, o19x2107,
    o19x2108, o19x2089, o19x2109, o19x2110, o19x2111,
   o19x2112, o19x2113, o19x2114, o19x2115, o19x2116, o19x2117, o19x2118, o19x2119, o19x2120,
   o19x2121, o19x2122, o19x2123, o19x2124, o19x2125] q19x2f1_part_0009 q19x2f1_part_0014
    q19x2f1_part_0019 q19x2f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0029 : Tree := (.leaf [o19x2085])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0030 : Tree := (.split [o19x1750, o19x2082, o19x2156,
   o19x2149, o19x2157] q19x2f1_part_0026 q19x2f1_part_0027 q19x2f1_part_0028 q19x2f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0031 : Tree := (.leaf [o19x2156,
   o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0032 : Tree := (.leaf [o19x2118])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0033 : Tree := (.leaf [o19x2156,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0034 : Tree := (.leaf [o19x2095,o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0035 : Tree := (.split [o19x1950, o19x2097, o19x2145,
    o19x2149, o19x2131, o19x2158, o19x2159] q19x2f1_part_0031 q19x2f1_part_0032 q19x2f1_part_0033
    q19x2f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0040 : Tree := (.split
    [o19x1750,o19x2082,o19x2156,o19x2149,o19x2157] q19x2f1_part_0036 q19x2f1_part_0037
    q19x2f1_part_0038 q19x2f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0041 : Tree := (.leaf [o19x2085,o19x2094])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0042 : Tree := (.leaf [o19x2085,o19x2094])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0043 : Tree := (.leaf [o19x2145,o19x2149])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0044 : Tree := (.leaf [o19x2085,o19x2094])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0045 : Tree := (.split
    [o19x1716,o19x1950,o19x2095,o19x2097,o19x2098,o19x2157] q19x2f1_part_0041 q19x2f1_part_0042
    q19x2f1_part_0043 q19x2f1_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0046 : Tree := (.split [o19x1723, o19x2083, o19x2084,
    o19x2086, o19x2087, o19x2108, o19x2088, o19x2089,
   o19x2126, o19x1966, o19x2110, o19x2091, o19x1774, o19x1948, o19x2093, o19x2106, o19x2153,
   o19x1718, o19x2144, o19x1991, o19x2148, o19x2127, o19x2096, o19x2099, o19x2129, o19x2102,
   o19x2147, o19x1958, o19x2105, o19x2154, o19x2155] q19x2f1_part_0030 q19x2f1_part_0035
    q19x2f1_part_0040 q19x2f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0047 : Tree := (.leaf [o19x1727, o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0048 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0049 : Tree := (.leaf [o19x2109])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0050 : Tree := (.leaf [o19x2109])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0051 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0052 : Tree := (.split
    [o19x2140,o19x1774,o19x2174,o19x2118,o19x2132] q19x2f1_part_0048 q19x2f1_part_0049
    q19x2f1_part_0050 q19x2f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0053 : Tree := (.leaf [o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0054 : Tree := (.leaf [o19x2087,o19x2118])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0055 : Tree := (.leaf [o19x2175,o19x2118])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0056 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0057 : Tree := (.split
    [o19x2083,o19x2091,o19x1948,o19x1718,o19x2100,o19x2157] q19x2f1_part_0053 q19x2f1_part_0054
    q19x2f1_part_0055 q19x2f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0058 : Tree := (.leaf [o19x1727,o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0059 : Tree := (.split [o19x1723, o19x2084, o19x2085,
    o19x2086, o19x2089, o19x1966, o19x2160, o19x2022,
   o19x2090, o19x2133, o19x2103, o19x2161, o19x2093, o19x2112, o19x2162, o19x2094, o19x2113,
   o19x2115, o19x2163, o19x2095, o19x2127, o19x2097, o19x2119, o19x2164, o19x2165, o19x2166,
   o19x2142, o19x2150, o19x2099, o19x2128, o19x2167, o19x2168, o19x2169, o19x2170, o19x2171,
   o19x2122, o19x2101, o19x2172, o19x2143, o19x2173] q19x2f1_part_0047 q19x2f1_part_0052
    q19x2f1_part_0057 q19x2f1_part_0058)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0060 : Tree := (.split [o19x2036, o19x2037, o19x2038,
    o19x2039, o19x2040, o19x2041, o19x2042,
    o19x2043, o19x2044, o19x2045, o19x2046, o19x2047, o19x2048, o19x2049, o19x2050, o19x2051,
    o19x2052, o19x2053, o19x2054, o19x2055, o19x2056, o19x2057, o19x2058, o19x2059, o19x2060,
    o19x2061, o19x2062, o19x2063, o19x2064, o19x2065, o19x2066, o19x2067, o19x2068, o19x2069,
    o19x2070, o19x2071, o19x2072, o19x2073, o19x2074, o19x2075, o19x2076, o19x2077, o19x2078,
    o19x2079, o19x2080, o19x2081] q19x2f1_part_0004 q19x2f1_part_0025 q19x2f1_part_0046
    q19x2f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0061 : Tree := (.leaf [o19x2085, o19x2039, o19x2224,
   o19x2225, o19x2226, o19x2128])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0062 : Tree := (.leaf
    [o19x1907,o19x2227,o19x2228,o19x2229,o19x2230,o19x1930,o19x2231,o19x2128])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0063 : Tree := (.leaf [o19x1907, o19x2039, o19x2225,
    o19x2232, o19x2229, o19x2139, o19x2149, o19x2068,
   o19x2233, o19x2076])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0064 : Tree := (.leaf
    [o19x1913,o19x2141,o19x2227,o19x2234,o19x2138,o19x2231,o19x2128,o19x2235])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0065 : Tree := (.split [o19x2221, o19x2126, o19x2110,
    o19x2133, o19x2044, o19x2047,
   o19x2115, o19x2222, o19x2056, o19x2073, o19x2223] q19x2f1_part_0061 q19x2f1_part_0062
    q19x2f1_part_0063 q19x2f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0066 : Tree := (.leaf [o19x2056, o19x2238,
   o19x2231, o19x2235])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0067 : Tree := (.leaf
    [o19x2239,o19x2240,o19x2238,o19x2241,o19x2231,o19x2242])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0068 : Tree := (.leaf [o19x2239,o19x2238,o19x2241])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0069 : Tree := (.leaf
    [o19x1913,o19x2240,o19x1872,o19x2238,o19x2231])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0070 : Tree := (.split [o19x1907, o19x2221, o19x2110,
    o19x2103, o19x2227, o19x1888, o19x2228, o19x1863,
   o19x2236, o19x2229, o19x2230, o19x1930, o19x2149, o19x2237] q19x2f1_part_0066 q19x2f1_part_0067
    q19x2f1_part_0068 q19x2f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0071 : Tree := (.leaf [o19x2221, o19x2126,
   o19x2133, o19x1888, o19x2245, o19x2068, o19x2246])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0072 : Tree := (.leaf
    [o19x2221,o19x2227,o19x1888,o19x2247,o19x2248,o19x1975,o19x2245,o19x2230])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0073 : Tree := (.leaf
    [o19x1888,o19x2247,o19x2248,o19x1975,o19x2245,o19x2249,o19x2250])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0074 : Tree := (.leaf
    [o19x2221,o19x2227,o19x1888,o19x2230,o19x1930])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0075 : Tree := (.split [o19x1907, o19x2110, o19x2228,
    o19x1916, o19x2225, o19x2232, o19x2056, o19x2243,
   o19x2229, o19x2139, o19x2149, o19x2244, o19x2233, o19x2223] q19x2f1_part_0071 q19x2f1_part_0072
    q19x2f1_part_0073 q19x2f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0076 : Tree := (.leaf [o19x2252, o19x2133])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0077 : Tree := (.leaf [o19x2252,o19x2242])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0078 : Tree := (.leaf [o19x2133])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0079 : Tree := (.leaf [o19x2252,o19x2133])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0080 : Tree := (.split [o19x1913, o19x2221, o19x2141,
    o19x2227, o19x1863, o19x2047, o19x2115, o19x2056,
   o19x2226, o19x2234, o19x2231, o19x2128, o19x2235, o19x2251] q19x2f1_part_0076 q19x2f1_part_0077
    q19x2f1_part_0078 q19x2f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0081 : Tree := (.split [o19x2083, o19x2037,
   o19x2108, o19x2203, o19x2204, o19x2111, o19x2112, o19x2205, o19x2206, o19x2207, o19x2208,
   o19x2114, o19x2116, o19x2209, o19x2210, o19x2211, o19x2212, o19x2064, o19x2213, o19x2065,
   o19x2214, o19x2130, o19x2215, o19x2216, o19x2217, o19x2218, o19x2219, o19x2146, o19x2072,
   o19x2220, o19x1909] q19x2f1_part_0065 q19x2f1_part_0070 q19x2f1_part_0075 q19x2f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0082 : Tree := (.leaf [o19x2130])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0083 : Tree := (.leaf [o19x1847])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0084 : Tree := (.leaf [o19x1975,o19x2130])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0085 : Tree := (.leaf [o19x1913])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0086 : Tree := (.split [o19x2083, o19x1877, o19x2230,
    o19x2064, o19x2242] q19x2f1_part_0082 q19x2f1_part_0083 q19x2f1_part_0084 q19x2f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0087 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0089 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0091 : Tree := (.split [o19x1847,o19x2242] q19x2f1_part_0087
    q19x2f1_part_0088 q19x2f1_part_0089 q19x2f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0092 : Tree := (.leaf [o19x2230,o19x2249])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0093 : Tree := (.leaf [o19x2249])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0094 : Tree := (.leaf [o19x2249])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0095 : Tree := (.leaf [o19x2230,o19x2242])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0096 : Tree := (.split
    [o19x2083,o19x2266,o19x1975,o19x2064,o19x1969] q19x2f1_part_0092 q19x2f1_part_0093
    q19x2f1_part_0094 q19x2f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0097 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0099 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0101 : Tree := (.split [o19x1847,o19x1872] q19x2f1_part_0097
    q19x2f1_part_0098 q19x2f1_part_0099 q19x2f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0102 : Tree := (.split [o19x1907, o19x1928, o19x2239,
    o19x2253, o19x2240, o19x2254, o19x2203, o19x2255,
   o19x2256, o19x2257, o19x2204, o19x2103, o19x2258, o19x2259, o19x2112, o19x2227, o19x1888,
   o19x2228, o19x1916, o19x1863, o19x2248, o19x2236, o19x2163, o19x2116, o19x2260, o19x2261,
   o19x1905, o19x2211, o19x2262, o19x2229, o19x2238, o19x2213, o19x2241, o19x2263, o19x2244,
   o19x2264, o19x2265] q19x2f1_part_0086 q19x2f1_part_0091 q19x2f1_part_0096 q19x2f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0103 : Tree := (.leaf [o19x2212])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0104 : Tree := (.leaf [o19x2227,o19x2212])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0106 : Tree := (.leaf [o19x2227,o19x2212,o19x2230])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0107 : Tree := (.split [o19x1975, o19x2225,
   o19x2232, o19x2249, o19x2213, o19x2139, o19x2130, o19x2246] q19x2f1_part_0103 q19x2f1_part_0104
    q19x2f1_part_0105 q19x2f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0108 : Tree := (.leaf [o19x2240, o19x2204, o19x2130])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0109 : Tree := (.leaf [o19x2240,o19x2255])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0110 : Tree := (.leaf [o19x2269,o19x2270])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0111 : Tree := (.leaf [o19x2240,o19x2255,o19x2238])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0112 : Tree := (.split [o19x2203, o19x2227, o19x1975,
    o19x2232, o19x2212, o19x2249, o19x2213, o19x1969] q19x2f1_part_0108 q19x2f1_part_0109
    q19x2f1_part_0110 q19x2f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0114 : Tree := (.leaf [o19x2212,o19x2213,o19x1969,o19x2270])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0115 : Tree := (.leaf [o19x1927,o19x1969,o19x2270])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0116 : Tree := (.leaf [o19x2212,o19x2213])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0117 : Tree := (.split
    [o19x1975,o19x2225,o19x2232,o19x2249,o19x2132,o19x2139,o19x2130,o19x2246] q19x2f1_part_0113
    q19x2f1_part_0114 q19x2f1_part_0115 q19x2f1_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0118 : Tree := (.leaf [o19x2240, o19x1975, o19x2232,
    o19x2139])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0119 : Tree := (.leaf [o19x2240,o19x2255,o19x1975])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0120 : Tree := (.leaf [o19x2240,o19x1975,o19x2232,o19x2249])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0121 : Tree := (.leaf [o19x2240,o19x2255,o19x1975])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0122 : Tree := (.split [o19x2203, o19x2204, o19x2103,
    o19x2227, o19x2212, o19x2230, o19x2238, o19x2213,
   o19x2130] q19x2f1_part_0118 q19x2f1_part_0119 q19x2f1_part_0120 q19x2f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0123 : Tree := (.split [o19x1907, o19x2083, o19x2266,
    o19x2267, o19x2256, o19x2257, o19x2111, o19x1888,
   o19x2228, o19x1877, o19x2208, o19x2114, o19x2248, o19x2163, o19x2245, o19x2116, o19x2229,
   o19x2064, o19x2216, o19x2149, o19x2244, o19x2268, o19x2223] q19x2f1_part_0107 q19x2f1_part_0112
    q19x2f1_part_0117 q19x2f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0124 : Tree := (.leaf [o19x1847, o19x2083, o19x2211])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0125 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0127 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0129 : Tree := (.split [o19x1847,o19x2211,o19x2136]
    q19x2f1_part_0125 q19x2f1_part_0126 q19x2f1_part_0127 q19x2f1_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0130 : Tree := (.leaf [o19x2083,o19x2240,o19x2275,o19x2211])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0131 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0132 : Tree := (.leaf [o19x2136])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0133 : Tree := (.leaf [o19x2083])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0134 : Tree := (.leaf [o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0135 : Tree := (.split [o19x1847,o19x2276] q19x2f1_part_0131
    q19x2f1_part_0132 q19x2f1_part_0133 q19x2f1_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0136 : Tree := (.split [o19x1913, o19x1907, o19x1928,
    o19x2252, o19x2221, o19x2108, o19x2254, o19x2203,
   o19x2140, o19x1872, o19x2204, o19x2227, o19x2228, o19x2271, o19x2272, o19x2114, o19x1863,
   o19x2236, o19x2116, o19x2260, o19x2165, o19x2210, o19x2212, o19x2234, o19x2273, o19x2230,
   o19x2214, o19x2130, o19x1930, o19x2231, o19x2235, o19x2242, o19x2237, o19x2223, o19x2274]
    q19x2f1_part_0124 q19x2f1_part_0129 q19x2f1_part_0130 q19x2f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0137 : Tree := (.split [o19x2137, o19x2084, o19x2038,
    o19x2176, o19x2040, o19x2177, o19x2109, o19x2178,
   o19x2174, o19x2106, o19x2179, o19x2180, o19x2181, o19x2182, o19x2113, o19x2045, o19x2046,
   o19x2183, o19x2184, o19x2185, o19x2186, o19x2187, o19x2060, o19x2067, o19x2188, o19x2189,
   o19x2190, o19x2191, o19x2192, o19x2193, o19x2194, o19x2195, o19x2196, o19x2197, o19x2198,
   o19x2199, o19x2200, o19x2135, o19x2078, o19x2201, o19x2202] q19x2f1_part_0081 q19x2f1_part_0102
    q19x2f1_part_0123 q19x2f1_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0138 : Tree := (.leaf [o19x2157])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0139 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0140 : Tree := (.leaf [o19x2131])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0141 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0142 : Tree := (.split [o19x1750, o19x1784] q19x2f1_part_0138
    q19x2f1_part_0139 q19x2f1_part_0140 q19x2f1_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0143 : Tree := (.leaf [o19x2137,o19x2294,o19x2295,o19x2220])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0145 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0147 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0148 : Tree := (.split [o19x1750,o19x2131,o19x2220]
    q19x2f1_part_0144 q19x2f1_part_0145 q19x2f1_part_0146 q19x2f1_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0149 : Tree := (.leaf [o19x1750,o19x2137,o19x2220])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0150 : Tree := (.split [o19x1723, o19x1984,
   o19x1970, o19x2086, o19x2087, o19x2038, o19x2126, o19x2091, o19x2257, o19x1948, o19x2042,
   o19x2106, o19x2153, o19x2045, o19x1950, o19x2288, o19x2144, o19x2148, o19x2245, o19x2289,
   o19x2096, o19x2139, o19x2000, o19x2290, o19x2291, o19x2292, o19x2068, o19x2129, o19x2073,
   o19x2102, o19x2147, o19x1958, o19x2293, o19x2078] q19x2f1_part_0142 q19x2f1_part_0143
    q19x2f1_part_0148 q19x2f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0151 : Tree := (.leaf [o19x2294,
   o19x2156, o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0152 : Tree := (.leaf [o19x2294,o19x1888,o19x2244,o19x2268])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0153 : Tree := (.leaf [o19x2294,o19x2156,o19x1888])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0154 : Tree := (.leaf [o19x2294,o19x1888,o19x2244,o19x2223])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0155 : Tree := (.split [o19x2298, o19x2126,
   o19x2299, o19x2144, o19x2068, o19x2250, o19x2300, o19x2293, o19x2078] q19x2f1_part_0151
    q19x2f1_part_0152 q19x2f1_part_0153 q19x2f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0156 : Tree := (.leaf [o19x2068, o19x2250])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0157 : Tree := (.leaf [o19x1927,o19x2132,o19x1969])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0158 : Tree := (.leaf [o19x1927,o19x2302,o19x2068,o19x2250])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0160 : Tree := (.split [o19x1888, o19x2229, o19x2192,
    o19x2244, o19x2301, o19x2268, o19x2223, o19x2078] q19x2f1_part_0156 q19x2f1_part_0157
    q19x2f1_part_0158 q19x2f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0161 : Tree := (.leaf [o19x2294, o19x2156, o19x2300])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0162 : Tree := (.leaf [o19x2259,o19x2302])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0163 : Tree := (.leaf [o19x2294,o19x2156])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0164 : Tree := (.leaf [o19x2294,o19x2126,o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0165 : Tree := (.split [o19x2299, o19x1888, o19x2144,
    o19x1927, o19x2068, o19x2244, o19x2250, o19x2268] q19x2f1_part_0161 q19x2f1_part_0162
    q19x2f1_part_0163 q19x2f1_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0166 : Tree := (.leaf [o19x2144, o19x2068, o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0168 : Tree := (.leaf [o19x2144,o19x2068])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0169 : Tree := (.leaf [o19x2068])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0170 : Tree := (.split [o19x1888, o19x2229, o19x2192,
    o19x2244, o19x2250, o19x2268, o19x2223, o19x2078] q19x2f1_part_0166 q19x2f1_part_0167
    q19x2f1_part_0168 q19x2f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0171 : Tree := (.split [o19x1984, o19x2137, o19x2266,
    o19x2267, o19x2254, o19x2109, o19x2296, o19x2228,
   o19x2106, o19x2297, o19x1916, o19x2113, o19x2045, o19x2247, o19x1975, o19x2245, o19x2232,
   o19x2249, o19x2139, o19x2246, o19x2195, o19x2197, o19x2199] q19x2f1_part_0155 q19x2f1_part_0160
    q19x2f1_part_0165 q19x2f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0173 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0175 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0176 : Tree := (.split [o19x1750, o19x1948] q19x2f1_part_0172
    q19x2f1_part_0173 q19x2f1_part_0174 q19x2f1_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0177 : Tree := (.leaf [o19x2290,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0178 : Tree := (.leaf [o19x2268])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0179 : Tree := (.leaf [o19x2290])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0180 : Tree := (.leaf [o19x2290,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0181 : Tree := (.split
    [o19x2137,o19x2267,o19x1888,o19x1927,o19x2310] q19x2f1_part_0177 q19x2f1_part_0178
    q19x2f1_part_0179 q19x2f1_part_0180)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0183 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0185 : Tree := (.leaf [o19x2137])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0186 : Tree := (.split [o19x1750,o19x2290] q19x2f1_part_0182
    q19x2f1_part_0183 q19x2f1_part_0184 q19x2f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0187 : Tree := (.leaf [o19x1723])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0188 : Tree := (.leaf [o19x1888,o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0189 : Tree := (.leaf [o19x1750])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0190 : Tree := (.leaf [o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0191 : Tree := (.split
    [o19x2137,o19x1916,o19x2290,o19x2293,o19x2310] q19x2f1_part_0187 q19x2f1_part_0188
    q19x2f1_part_0189 q19x2f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0192 : Tree := (.split [o19x1984, o19x2303, o19x2304,
    o19x2294, o19x1970, o19x2254, o19x2298, o19x2126,
   o19x2177, o19x2269, o19x2091, o19x2257, o19x2156, o19x2296, o19x2106, o19x2297, o19x1877,
   o19x1950, o19x2295, o19x2288, o19x2144, o19x2048, o19x1975, o19x2245, o19x2289, o19x2305,
   o19x1982, o19x2232, o19x2306, o19x2307, o19x2068, o19x2246, o19x2220, o19x2250, o19x2300,
   o19x2308, o19x2309] q19x2f1_part_0176 q19x2f1_part_0181 q19x2f1_part_0186 q19x2f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0193 : Tree := (.leaf [o19x2086, o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0194 : Tree := (.leaf [o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0195 : Tree := (.leaf [o19x2086,o19x2290])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0196 : Tree := (.leaf [o19x2086,o19x2039])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0197 : Tree := (.split [o19x1723, o19x2087, o19x1950,
   o19x2047, o19x2115, o19x2144, o19x2049, o19x2139, o19x2312, o19x2069, o19x2146, o19x2102,
   o19x2075, o19x2147] q19x2f1_part_0193 q19x2f1_part_0194 q19x2f1_part_0195 q19x2f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0198 : Tree := (.leaf [o19x2087, o19x2144,
   o19x1975, o19x1958, o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0199 : Tree := (.leaf
    [o19x1888,o19x2228,o19x2247,o19x2248,o19x1975,o19x2213,o19x2268])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0200 : Tree := (.leaf
    [o19x2087,o19x1888,o19x2228,o19x2247,o19x2248,o19x2144,o19x1975,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0201 : Tree := (.leaf
    [o19x2087,o19x2039,o19x2204,o19x2228,o19x1975,o19x2212,o19x2229])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0202 : Tree := (.split [o19x1907, o19x2176, o19x1877,
    o19x2245, o19x2232, o19x2184, o19x2139, o19x2246,
   o19x2146, o19x2313, o19x2192, o19x2244, o19x2197, o19x2223] q19x2f1_part_0198 q19x2f1_part_0199
    q19x2f1_part_0200 q19x2f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0203 : Tree := (.leaf [o19x1723, o19x2294,
   o19x1948, o19x2102, o19x2147])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0204 : Tree := (.leaf [o19x2303,o19x2300,o19x2309])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0205 : Tree := (.leaf
    [o19x2303,o19x2294,o19x2290,o19x2102,o19x2147,o19x2300])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0206 : Tree := (.leaf [o19x2146,o19x2102,o19x2147,o19x2300])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0207 : Tree := (.split [o19x1984, o19x2087, o19x2176,
    o19x2298, o19x1950, o19x2288, o19x2144, o19x1975,
   o19x2245, o19x2291, o19x2246, o19x2197, o19x1958, o19x2293] q19x2f1_part_0203 q19x2f1_part_0204
    q19x2f1_part_0205 q19x2f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0208 : Tree := (.leaf [o19x1723, o19x2144, o19x2049,
    o19x2129, o19x2102,
   o19x2075, o19x2147, o19x2124])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0209 : Tree := (.leaf [o19x1907, o19x2133, o19x2184,
    o19x2212, o19x2214, o19x2246, o19x2192, o19x2244,
   o19x2197, o19x2223])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0210 : Tree := (.leaf
    [o19x1984,o19x2144,o19x2245,o19x2246,o19x2102,o19x2075,o19x1958,o19x2293])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0211 : Tree := (.leaf
    [o19x2036,o19x2133,o19x2182,o19x2069,o19x2192,o19x2075])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0212 : Tree := (.split [o19x2087, o19x2176, o19x2039,
    o19x2204, o19x2207, o19x2047, o19x2115, o19x2210,
   o19x2139, o19x2190, o19x2146] q19x2f1_part_0208 q19x2f1_part_0209 q19x2f1_part_0210
    q19x2f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0213 : Tree := (.split [o19x2137, o19x2084, o19x2038,
    o19x2126, o19x2109, o19x2299, o19x2106, o19x2205,
   o19x2206, o19x2044, o19x2113, o19x2045, o19x2048, o19x2053, o19x2209, o19x2185, o19x2056,
   o19x2057, o19x2211, o19x2311, o19x2068, o19x2218, o19x2220, o19x2073, o19x2195, o19x2250,
   o19x2076, o19x2199, o19x2135, o19x2078, o19x2105] q19x2f1_part_0197 q19x2f1_part_0202
    q19x2f1_part_0207 q19x2f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0214 : Tree := (.split [o19x2083, o19x2037, o19x2108,
    o19x2278, o19x2040, o19x2110, o19x2174, o19x2258,
   o19x2111, o19x2179, o19x2279, o19x2181, o19x2224, o19x2208, o19x2114, o19x2280, o19x2116,
   o19x2127, o19x2225, o19x2222, o19x2054, o19x2281, o19x2282, o19x2283, o19x2284, o19x2065,
   o19x2145, o19x2130, o19x2066, o19x2216, o19x2149, o19x2067, o19x2285, o19x2158, o19x2159,
   o19x2219, o19x2286, o19x2233, o19x2122, o19x2196, o19x2287] q19x2f1_part_0150 q19x2f1_part_0171
    q19x2f1_part_0192 q19x2f1_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0215 : Tree := (.leaf [o19x1727,
   o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0216 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0217 : Tree := (.leaf [o19x2340,o19x2134])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0218 : Tree := (.leaf [o19x2221,o19x2134])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0219 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0220 : Tree := (.split
    [o19x2137,o19x2338,o19x1872,o19x1879,o19x2277,o19x2339] q19x2f1_part_0216 q19x2f1_part_0217
    q19x2f1_part_0218 q19x2f1_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0221 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0222 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0223 : Tree := (.leaf [o19x2111])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0224 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0225 : Tree := (.split
    [o19x1883,o19x2040,o19x2042,o19x2134,o19x2301] q19x2f1_part_0221 q19x2f1_part_0222
    q19x2f1_part_0223 q19x2f1_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0226 : Tree := (.leaf [o19x1727,o19x1700])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0227 : Tree := (.split [o19x1913, o19x2036, o19x2037,
    o19x2252, o19x2326, o19x1707,
   o19x2327, o19x2298, o19x2039, o19x2328, o19x2041, o19x1914, o19x2297, o19x2208, o19x2047,
   o19x2048, o19x2329, o19x2330, o19x2331, o19x2051, o19x2096, o19x2097, o19x2119, o19x2183,
   o19x2332, o19x2166, o19x2142, o19x2333, o19x2334, o19x2060, o19x2063, o19x2152, o19x2169,
   o19x2075, o19x2077, o19x2335, o19x2079, o19x2336, o19x2173, o19x2337] q19x2f1_part_0215
    q19x2f1_part_0220 q19x2f1_part_0225 q19x2f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0228 : Tree := (.leaf [o19x2036, o19x2331])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0229 : Tree := (.leaf [o19x2276,o19x2200])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0230 : Tree := (.leaf [o19x2036,o19x2331])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0231 : Tree := (.leaf [o19x2036,o19x2331])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0232 : Tree := (.split [o19x1863, o19x2033, o19x2332,
   o19x2142, o19x2277, o19x2273] q19x2f1_part_0228 q19x2f1_part_0229 q19x2f1_part_0230
    q19x2f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0237 : Tree := (.split [o19x2344,o19x1847,o19x2276,o19x2277]
    q19x2f1_part_0233 q19x2f1_part_0234 q19x2f1_part_0235 q19x2f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0238 : Tree := (.leaf [o19x2332,
   o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0239 : Tree := (.leaf [o19x2255,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0240 : Tree := (.leaf [o19x2134])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0241 : Tree := (.leaf [o19x2255,o19x2277])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0242 : Tree := (.split [o19x1863, o19x2142, o19x2187,
    o19x2197, o19x2200, o19x2136, o19x2202] q19x2f1_part_0238 q19x2f1_part_0239 q19x2f1_part_0240
    q19x2f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0243 : Tree := (.leaf [o19x2036])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0244 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0245 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0247 : Tree := (.split [o19x2344,o19x1847,o19x2276,o19x2277]
    q19x2f1_part_0243 q19x2f1_part_0244 q19x2f1_part_0245 q19x2f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0248 : Tree := (.split [o19x1913, o19x2137, o19x2037,
    o19x2252, o19x2221, o19x2341, o19x2038, o19x2176,
   o19x2203, o19x1883, o19x1872, o19x2109, o19x2204, o19x2041, o19x1861, o19x2227, o19x2271,
   o19x1879, o19x2272, o19x2329, o19x2116, o19x2183, o19x2165, o19x2234, o19x2214, o19x1930,
   o19x2231, o19x2235, o19x2342, o19x2343, o19x2078] q19x2f1_part_0232 q19x2f1_part_0237
    q19x2f1_part_0242 q19x2f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0249 : Tree := (.leaf [o19x2301])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0250 : Tree := (.leaf [o19x2203,o19x2136])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0251 : Tree := (.leaf [o19x2338,o19x2301])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0252 : Tree := (.leaf [o19x2338,o19x2301])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0253 : Tree := (.split [o19x2036, o19x2252, o19x1707,
   o19x2327, o19x2039, o19x2042, o19x1914, o19x2331, o19x2118, o19x2097, o19x2142, o19x2056,
   o19x2065, o19x2152, o19x2077, o19x2078, o19x2143] q19x2f1_part_0249 q19x2f1_part_0250
    q19x2f1_part_0251 q19x2f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0254 : Tree := (.leaf [o19x2036])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0255 : Tree := (.leaf [o19x2083,o19x1863,o19x2197])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0256 : Tree := (.leaf [o19x2083,o19x2197,o19x2223])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0257 : Tree := (.leaf [o19x2271,o19x1863,o19x2197])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0258 : Tree := (.split [o19x2137, o19x2252, o19x2221,
    o19x2341, o19x2203, o19x1872, o19x2204, o19x1914,
   o19x2227, o19x2183, o19x2165, o19x2142, o19x2056, o19x2333, o19x2234, o19x2065, o19x2214,
   o19x2231, o19x2200, o19x2078, o19x2136] q19x2f1_part_0254 q19x2f1_part_0255 q19x2f1_part_0256
    q19x2f1_part_0257)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0259 : Tree := (.leaf [o19x2042, o19x2049, o19x2097,
    o19x2142, o19x2234, o19x2152])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0260 : Tree := (.leaf
    [o19x2137,o19x2083,o19x2252,o19x2221,o19x2234,o19x2214,o19x2223])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0261 : Tree := (.leaf
    [o19x2137,o19x2083,o19x2221,o19x2214,o19x2124])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0262 : Tree := (.leaf
    [o19x2137,o19x2252,o19x2221,o19x1914,o19x2165,o19x2142,o19x2234,o19x2214])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0263 : Tree := (.split [o19x2036, o19x2203, o19x2039,
    o19x2204, o19x2118, o19x2065, o19x2131, o19x2078,
   o19x2136] q19x2f1_part_0259 q19x2f1_part_0260 q19x2f1_part_0261 q19x2f1_part_0262)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0264 : Tree := (.leaf [o19x2277, o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0265 : Tree := (.leaf [o19x2033,o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0266 : Tree := (.leaf [o19x2078,o19x2136])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0267 : Tree := (.leaf [o19x2033,o19x2078])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0268 : Tree := (.split [o19x2137, o19x2036, o19x2252,
    o19x2221, o19x2203, o19x1883, o19x2327, o19x1872,
   o19x2204, o19x2331, o19x2183, o19x2332, o19x2165, o19x2142, o19x2234, o19x2214] q19x2f1_part_0264
    q19x2f1_part_0265 q19x2f1_part_0266 q19x2f1_part_0267)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0269 : Tree := (.split [o19x1913, o19x2345, o19x2037,
    o19x2038, o19x2176, o19x2109, o19x2041, o19x2111,
   o19x2106, o19x2208, o19x2045, o19x2047, o19x2048, o19x2346, o19x2347, o19x2166, o19x2134,
   o19x2348, o19x2060, o19x2349, o19x2138, o19x2350] q19x2f1_part_0253 q19x2f1_part_0258
    q19x2f1_part_0263 q19x2f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0270 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0271 : Tree := (.leaf [o19x2116,o19x2214,o19x2353])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0272 : Tree := (.leaf [o19x2298,o19x2214,o19x2353])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0273 : Tree := (.leaf [o19x1727])
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0274 : Tree := (.split [o19x1913, o19x2344, o19x2137,
    o19x2036, o19x2037, o19x2252, o19x2221, o19x2341,
   o19x2338, o19x1883, o19x2327, o19x2351, o19x1872, o19x2041, o19x1914, o19x2033, o19x2329,
   o19x2331, o19x2332, o19x2165, o19x2142, o19x2063, o19x2231, o19x2339, o19x2352, o19x2335]
    q19x2f1_part_0270 q19x2f1_part_0271 q19x2f1_part_0272 q19x2f1_part_0273)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0275 : Tree := (.split [o19x2084, o19x2085, o19x2108,
    o19x2089, o19x2140, o19x2133, o19x2174, o19x2141,
   o19x2112, o19x2314, o19x2207, o19x2114, o19x2280, o19x2115, o19x2164, o19x2120, o19x2315,
   o19x2316, o19x2317, o19x2057, o19x2210, o19x2226, o19x2212, o19x2318, o19x2150, o19x2130,
   o19x2215, o19x2128, o19x2319, o19x2320, o19x2168, o19x2321, o19x2189, o19x2217, o19x2146,
   o19x2322, o19x2072, o19x2122, o19x2323, o19x2324, o19x2325, o19x2101, o19x2196, o19x2198,
   o19x2310, o19x2135] q19x2f1_part_0227 q19x2f1_part_0248 q19x2f1_part_0269 q19x2f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q19x2f1_part_0276 : Tree := (.split [] q19x2f1_part_0060 q19x2f1_part_0137
    q19x2f1_part_0214 q19x2f1_part_0275)

/-- Generated certificate tree. -/
noncomputable def q19x2f1 : Tree := q19x2f1_part_0276
theorem okq19x2f1 : (covered 19 dirs19 (1, 0, 3) (-1, 0, 0) (0, 1, 1) q19x2f1 |||
  (sunMask% [
      "840014004z12/10810000002z340/8z70/2z272/157a100000a74000005a040003d08002816854",
      "042z635/42z22/4z12/d44c11100298800000200000022z75/8z23/2z217/4z22/88z161/2z154",
      "/1z18/8800000005c0200000a10000007208000601az49/1z273/82z18/1z130/1000004z166/1",
      "00000000cz18/20010000014084000008z15/42z45/4z60/8z210/6000008z16/8z10/4z34/820",
      "001z41/240002z43/2z13/2z179/800000001102000000244z13/1z351/6z22/8z216/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
