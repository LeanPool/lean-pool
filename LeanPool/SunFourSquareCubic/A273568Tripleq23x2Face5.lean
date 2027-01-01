/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x2f5` for the tripleq23x2face5 case. -/
noncomputable def q23x2f5_part_0000 : Tree := (.leaf [o23x2200, o23x2275, o23x2222])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0001 : Tree := (.leaf [o23x2006,o23x2200,o23x2275,o23x2222])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0002 : Tree := (.leaf [o23x2122])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0003 : Tree := (.leaf [o23x2200,o23x2222])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0004 : Tree := (.split [o23x2280, o23x2468, o23x2314,
    o23x2136, o23x2523, o23x2319] q23x2f5_part_0000 q23x2f5_part_0001 q23x2f5_part_0002
    q23x2f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0005 : Tree := (.leaf [o23x2006,
   o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0006 : Tree := (.leaf [o23x2006,o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0009 : Tree := (.split [o23x2280, o23x2076, o23x2229,
    o23x2200, o23x2136, o23x2285, o23x2222] q23x2f5_part_0005 q23x2f5_part_0006 q23x2f5_part_0007
    q23x2f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0010 : Tree := (.leaf [o23x2474,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0011 : Tree := (.leaf [o23x2474,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0012 : Tree := (.leaf [o23x2474,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0013 : Tree := (.leaf [o23x2474])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0014 : Tree := (.split
    [o23x2280,o23x2215,o23x2468,o23x2314,o23x2523] q23x2f5_part_0010 q23x2f5_part_0011
    q23x2f5_part_0012 q23x2f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0015 : Tree := (.leaf [o23x2136,o23x2285,o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0016 : Tree := (.leaf [o23x2200,o23x2136,o23x2285,o23x2222])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0017 : Tree := (.leaf [o23x2424,o23x2523])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0018 : Tree := (.leaf [o23x2285,o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0019 : Tree := (.split [o23x2280,o23x2215,o23x2229,o23x2445]
    q23x2f5_part_0015 q23x2f5_part_0016 q23x2f5_part_0017 q23x2f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0020 : Tree := (.split [o23x2281,
    o23x2068, o23x2258, o23x1923, o23x2317, o23x2273, o23x2318, o23x2259, o23x2581, o23x2032,
    o23x2128, o23x1928, o23x1974, o23x2010, o23x1936, o23x2244, o23x2889, o23x2293, o23x2559,
    o23x2208, o23x2263, o23x2152, o23x2890, o23x2046, o23x2087, o23x2250, o23x2491, o23x2592,
    o23x2099, o23x2104, o23x2255, o23x2299, o23x2891] q23x2f5_part_0004 q23x2f5_part_0009
    q23x2f5_part_0014 q23x2f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0021 : Tree := (.leaf [o23x2006, o23x2317, o23x2275,
    o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0022 : Tree := (.leaf [o23x2006,o23x2044,o23x2275,o23x2061])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0023 : Tree := (.leaf [o23x2068,o23x2317,o23x2559,o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0024 : Tree := (.leaf [o23x2317])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0025 : Tree := (.split [o23x2281, o23x1923,
   o23x2318, o23x2292, o23x2200, o23x2086, o23x2302, o23x2167, o23x2894, o23x2222, o23x2109]
    q23x2f5_part_0021 q23x2f5_part_0022 q23x2f5_part_0023 q23x2f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0026 : Tree := (.leaf [o23x2281, o23x2008, o23x2302])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0027 : Tree := (.leaf [o23x2281,o23x2008,o23x2162])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0028 : Tree := (.leaf [o23x2281,o23x2162])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0029 : Tree := (.leaf [o23x2077,o23x2162,o23x2165,o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0030 : Tree := (.split [o23x2179, o23x1923, o23x2821,
    o23x2086, o23x2824, o23x2167, o23x2251, o23x2102] q23x2f5_part_0026 q23x2f5_part_0027
    q23x2f5_part_0028 q23x2f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0031 : Tree := (.leaf [o23x2280, o23x2318, o23x2200,
    o23x2086, o23x2167, o23x2222])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0032 : Tree := (.leaf [o23x2200,o23x2086,o23x2824])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0033 : Tree := (.leaf [o23x2280,o23x2318])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0034 : Tree := (.leaf [o23x2280,o23x2445,o23x2086])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0035 : Tree := (.split [o23x2281, o23x1923, o23x2317,
    o23x2559, o23x2890, o23x2592, o23x2100, o23x2895] q23x2f5_part_0031 q23x2f5_part_0032
    q23x2f5_part_0033 q23x2f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0036 : Tree := (.leaf [o23x2281,o23x1923])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0037 : Tree := (.leaf [o23x1923,o23x2114,o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0038 : Tree := (.leaf [o23x2281,o23x1923])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0039 : Tree := (.leaf [o23x2180,o23x2281,o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0040 : Tree := (.split
    [o23x2179,o23x2317,o23x2821,o23x2165,o23x2086,o23x2824] q23x2f5_part_0036 q23x2f5_part_0037
    q23x2f5_part_0038 q23x2f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0041 : Tree := (.split [o23x2258, o23x2076, o23x2215,
    o23x2229, o23x2032, o23x2128, o23x2082, o23x2010,
   o23x2304, o23x2342, o23x2244, o23x2616, o23x2208, o23x2735, o23x2152, o23x2046, o23x2087,
   o23x2089, o23x2892, o23x2250, o23x2285, o23x2893, o23x2191, o23x2099, o23x2048, o23x2223,
   o23x2004, o23x2104, o23x2255, o23x2299, o23x2257, o23x2226] q23x2f5_part_0025 q23x2f5_part_0030
    q23x2f5_part_0035 q23x2f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0042 : Tree := (.leaf [o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0043 : Tree := (.leaf [o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0044 : Tree := (.leaf [o23x2625,o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0045 : Tree := (.leaf [o23x2625,o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0046 : Tree := (.split [o23x1923, o23x2474, o23x2318,
    o23x2082, o23x1936, o23x2889, o23x2263, o23x2722,
   o23x2099] q23x2f5_part_0042 q23x2f5_part_0043 q23x2f5_part_0044 q23x2f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0047 : Tree := (.leaf [o23x2272, o23x2523])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0048 : Tree := (.leaf [o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0049 : Tree := (.leaf [o23x2625,o23x2180,o23x2523])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0050 : Tree := (.leaf [o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0051 : Tree := (.split [o23x1923, o23x2318, o23x2082,
    o23x2010, o23x1936, o23x2244, o23x2889, o23x2263,
   o23x2099] q23x2f5_part_0047 q23x2f5_part_0048 q23x2f5_part_0049 q23x2f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0052 : Tree := (.leaf [o23x1967,
   o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0053 : Tree := (.leaf [o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0054 : Tree := (.leaf [o23x1967,o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0055 : Tree := (.leaf [o23x1967])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0056 : Tree := (.split [o23x2625, o23x2180, o23x2272,
    o23x1923, o23x2474, o23x2243, o23x2099] q23x2f5_part_0052 q23x2f5_part_0053 q23x2f5_part_0054
    q23x2f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0057 : Tree := (.leaf [o23x1923, o23x1936, o23x2244,
    o23x2523,
   o23x2099])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0058 : Tree := (.leaf [o23x1923,o23x2244,o23x2889,o23x2099])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0059 : Tree := (.leaf [o23x1923,o23x2370,o23x2523])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0060 : Tree := (.leaf [o23x2594,o23x2523])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0061 : Tree := (.split [o23x2625, o23x2180, o23x2272,
    o23x2747] q23x2f5_part_0057 q23x2f5_part_0058 q23x2f5_part_0059 q23x2f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0062 : Tree := (.split [o23x2569, o23x2281, o23x2280,
    o23x2068, o23x2258, o23x2215, o23x2317, o23x2273,
   o23x2259, o23x2581, o23x2128, o23x2069, o23x1974, o23x2468, o23x2446, o23x2559, o23x2424,
   o23x2890, o23x2450, o23x2592, o23x2619, o23x2255, o23x2105, o23x2257, o23x2891, o23x2896]
    q23x2f5_part_0046 q23x2f5_part_0051 q23x2f5_part_0056 q23x2f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0063 : Tree := (.leaf [o23x1923, o23x2559, o23x2046,
    o23x2285, o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0064 : Tree := (.leaf
    [o23x1923,o23x2559,o23x2046,o23x2285,o23x2191,o23x2100])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0065 : Tree := (.leaf [o23x2569,o23x1923,o23x2559])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0066 : Tree := (.leaf [o23x2569,o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0067 : Tree := (.split [o23x2280, o23x2273, o23x2069,
    o23x2231, o23x2244, o23x2735, o23x2087, o23x2250, o23x2099,
   o23x2460] q23x2f5_part_0063 q23x2f5_part_0064 q23x2f5_part_0065 q23x2f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0068 : Tree := (.leaf [o23x2179, o23x2824])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0069 : Tree := (.leaf [o23x2179,o23x2824,o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0070 : Tree := (.leaf [o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0071 : Tree := (.leaf [o23x2179,o23x2824,o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0072 : Tree := (.split [o23x2205, o23x2231, o23x2208,
    o23x2735, o23x2087, o23x2250, o23x2285, o23x2191] q23x2f5_part_0068 q23x2f5_part_0069
    q23x2f5_part_0070 q23x2f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0073 : Tree := (.leaf [o23x2280, o23x2559,
   o23x2099])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0074 : Tree := (.leaf [o23x2280,o23x2205])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0075 : Tree := (.leaf [o23x2280,o23x2500,o23x2747])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0076 : Tree := (.leaf [o23x2590,o23x2205])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0077 : Tree := (.split [o23x2569, o23x2068, o23x2069,
    o23x2231, o23x2424, o23x2460] q23x2f5_part_0073 q23x2f5_part_0074 q23x2f5_part_0075
    q23x2f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0078 : Tree := (.leaf [o23x2068,
   o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0079 : Tree := (.leaf [o23x2179,o23x1947,o23x2191])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0080 : Tree := (.leaf [o23x2590,o23x2068,o23x2899])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0081 : Tree := (.leaf [o23x2179,o23x2590,o23x2148])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0082 : Tree := (.split [o23x2569, o23x2205, o23x2069,
    o23x2231, o23x2673, o23x2255, o23x2460] q23x2f5_part_0078 q23x2f5_part_0079 q23x2f5_part_0080
    q23x2f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0083 : Tree := (.split [o23x2180, o23x2281, o23x2258,
    o23x2076, o23x2215, o23x2317, o23x2229, o23x2581,
   o23x2032, o23x2128, o23x2010, o23x2304, o23x2114, o23x2594, o23x2616, o23x2152, o23x2890,
   o23x2090, o23x2592, o23x2897, o23x2619, o23x2898, o23x2895, o23x2891, o23x2896] q23x2f5_part_0067
    q23x2f5_part_0072 q23x2f5_part_0077 q23x2f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0084 : Tree := (.split [o23x1998, o23x2297, o23x2051,
    o23x2204, o23x1999, o23x2211, o23x2282,
    o23x2274, o23x2078, o23x2230, o23x2059, o23x2303, o23x2232, o23x2305, o23x2734, o23x2132,
    o23x2300, o23x2116, o23x2294, o23x2185, o23x2212, o23x2883, o23x2884, o23x2885, o23x2091,
    o23x2023, o23x2202, o23x2228, o23x2286, o23x2310, o23x2145, o23x2312, o23x2886, o23x2887,
    o23x2253, o23x2254, o23x2335, o23x2567, o23x2290, o23x2197, o23x2888] q23x2f5_part_0020
    q23x2f5_part_0041 q23x2f5_part_0062 q23x2f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0085 : Tree := (.leaf [o23x2180, o23x1924, o23x2232])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0086 : Tree := (.leaf [o23x2180,o23x1924,o23x2184])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0087 : Tree := (.leaf [o23x1923,o23x2274,o23x2232,o23x2255])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0088 : Tree := (.leaf [o23x2180,o23x2232])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0089 : Tree := (.split [o23x1998, o23x2077, o23x2130,
    o23x2132, o23x2735,
   o23x2250, o23x2101, o23x2103] q23x2f5_part_0085 q23x2f5_part_0086 q23x2f5_part_0087
    q23x2f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0090 : Tree := (.leaf [o23x2075, o23x1927, o23x2130,
    o23x2121])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0091 : Tree := (.leaf [o23x2075,o23x2205,o23x1927,o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0092 : Tree := (.leaf [o23x2205])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0093 : Tree := (.leaf [o23x2205,o23x2148,o23x2528,o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0094 : Tree := (.split [o23x2180, o23x2077, o23x2079,
    o23x2163, o23x2206, o23x2132, o23x2184, o23x2050,
   o23x2021, o23x2103, o23x2589, o23x2110] q23x2f5_part_0090 q23x2f5_part_0091 q23x2f5_part_0092
    q23x2f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0095 : Tree := (.leaf [o23x2077, o23x2128,
   o23x2250, o23x2255])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0096 : Tree := (.leaf [o23x2180,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0097 : Tree := (.leaf [o23x2180,o23x2281,o23x2250])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0098 : Tree := (.leaf [o23x2180,o23x2077])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0099 : Tree := (.split [o23x1998, o23x2205, o23x2274,
    o23x2734, o23x2132, o23x2735] q23x2f5_part_0095 q23x2f5_part_0096 q23x2f5_part_0097
    q23x2f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0100 : Tree := (.leaf [o23x2079, o23x2132, o23x2735])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0101 : Tree := (.leaf
    [o23x2203,o23x2079,o23x2206,o23x2132,o23x2103,o23x2110])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0102 : Tree := (.leaf [o23x2203,o23x2132,o23x2530])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0103 : Tree := (.leaf [o23x2203,o23x2206])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0104 : Tree := (.split [o23x2180, o23x2181, o23x2205,
    o23x2077, o23x2528, o23x2904, o23x2245, o23x2899,
   o23x2905, o23x2589] q23x2f5_part_0100 q23x2f5_part_0101 q23x2f5_part_0102 q23x2f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0105 : Tree := (.split [o23x2215, o23x1999,
   o23x2229, o23x2142, o23x2078, o23x2230, o23x2242, o23x2032, o23x2342, o23x2114, o23x2599,
   o23x2033, o23x2208, o23x2152, o23x2824, o23x2330, o23x2284, o23x2046, o23x2087, o23x1947,
   o23x2089, o23x2093, o23x2202, o23x2286, o23x2099, o23x2048, o23x2102, o23x2903, o23x2104,
   o23x2195, o23x2197, o23x2888] q23x2f5_part_0089 q23x2f5_part_0094 q23x2f5_part_0099
    q23x2f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0106 : Tree := (.leaf [o23x2075, o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0107 : Tree := (.leaf [o23x2075,o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0110 : Tree := (.split [o23x2215,
   o23x1999, o23x2203, o23x2079, o23x2017, o23x2195, o23x2110] q23x2f5_part_0106 q23x2f5_part_0107
    q23x2f5_part_0108 q23x2f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0111 : Tree := (.leaf [o23x2075, o23x2079,
   o23x1927, o23x2110])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0112 : Tree := (.leaf [o23x2079,o23x1927,o23x2110])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0113 : Tree := (.leaf [o23x2079,o23x2110])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0114 : Tree := (.leaf [o23x2050])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0115 : Tree := (.split [o23x2203, o23x2475, o23x2207,
    o23x2017, o23x2209, o23x2654] q23x2f5_part_0111 q23x2f5_part_0112 q23x2f5_part_0113
    q23x2f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0116 : Tree := (.leaf [o23x2079,o23x2017,o23x2195,o23x2110])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0117 : Tree := (.leaf [o23x2017,o23x2195,o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0118 : Tree := (.leaf [o23x2195,o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0119 : Tree := (.leaf [o23x2519,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0120 : Tree := (.split [o23x2215,o23x2229,o23x2203,o23x2530]
    q23x2f5_part_0116 q23x2f5_part_0117 q23x2f5_part_0118 q23x2f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0121 : Tree := (.leaf [o23x2526,o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0122 : Tree := (.leaf [o23x2526,o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0123 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0124 : Tree := (.leaf [o23x2526,o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0125 : Tree := (.split
    [o23x2229,o23x2203,o23x2475,o23x2207,o23x2654] q23x2f5_part_0121 q23x2f5_part_0122
    q23x2f5_part_0123 q23x2f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0126 : Tree := (.split [o23x2180, o23x2181, o23x2205,
    o23x2148, o23x2077, o23x2142, o23x2078, o23x2182,
   o23x1925, o23x2206, o23x2164, o23x2342, o23x2612, o23x2114, o23x2528, o23x2906, o23x2150,
   o23x2033, o23x2030, o23x2208, o23x2904, o23x2117, o23x2152, o23x2087, o23x1947, o23x2089,
   o23x2905, o23x2202, o23x2099, o23x2048, o23x2102, o23x2576, o23x2589] q23x2f5_part_0110
    q23x2f5_part_0115 q23x2f5_part_0120 q23x2f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0127 : Tree := (.leaf [o23x1998, o23x2735, o23x2255])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0128 : Tree := (.leaf [o23x1998,o23x2735])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0129 : Tree := (.leaf [o23x1998,o23x2735,o23x2255])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0130 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0131 : Tree := (.split [o23x2317, o23x2300, o23x2152,
    o23x2824, o23x1947, o23x2099, o23x2195, o23x2197] q23x2f5_part_0127 q23x2f5_part_0128
    q23x2f5_part_0129 q23x2f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0132 : Tree := (.leaf [o23x2077, o23x2528, o23x2245,
    o23x2048, o23x2195, o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0133 : Tree := (.leaf
    [o23x2077,o23x2528,o23x2048,o23x2195,o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0134 : Tree := (.leaf [o23x2590,o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0135 : Tree := (.leaf [o23x2590,o23x2077,o23x2528])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0136 : Tree := (.split [o23x2181, o23x2203, o23x2340,
    o23x2033, o23x2300, o23x2824, o23x2087, o23x1947,
   o23x2670, o23x2099] q23x2f5_part_0132 q23x2f5_part_0133 q23x2f5_part_0134 q23x2f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0137 : Tree := (.leaf [o23x1998,
   o23x2895, o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0138 : Tree := (.leaf [o23x2148,o23x2197])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0139 : Tree := (.leaf [o23x1998,o23x2569,o23x2068])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0140 : Tree := (.leaf [o23x2569,o23x2148,o23x2895])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0141 : Tree := (.split [o23x2590, o23x2317, o23x2340,
    o23x2462, o23x2300, o23x1947, o23x2670] q23x2f5_part_0137 q23x2f5_part_0138 q23x2f5_part_0139
    q23x2f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0142 : Tree := (.leaf [o23x2317,o23x2203])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0143 : Tree := (.leaf [o23x2203,o23x2528,o23x2087])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0144 : Tree := (.leaf [o23x2569,o23x2317])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0145 : Tree := (.leaf [o23x2203,o23x2144,o23x2832])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0146 : Tree := (.split
    [o23x2590,o23x2148,o23x2340,o23x2300,o23x2519,o23x2670] q23x2f5_part_0142 q23x2f5_part_0143
    q23x2f5_part_0144 q23x2f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0147 : Tree := (.split [o23x2180, o23x2281, o23x2215,
    o23x2205, o23x1999, o23x2229, o23x2142, o23x2078,
   o23x2230, o23x2128, o23x2342, o23x2612, o23x2114, o23x2599, o23x2505, o23x2208, o23x2904,
   o23x2584, o23x2884, o23x2899, o23x2885, o23x2905, o23x2907, o23x2254, o23x2589, o23x2908]
    q23x2f5_part_0131 q23x2f5_part_0136 q23x2f5_part_0141 q23x2f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0148 : Tree := (.leaf [o23x2281])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0149 : Tree := (.leaf [o23x2240,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0150 : Tree := (.leaf [o23x2281])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0151 : Tree := (.leaf [o23x2579,o23x2281,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0152 : Tree := (.split [o23x2077, o23x2078, o23x2242,
    o23x2206, o23x2906, o23x2033, o23x2030, o23x2117, o23x2087] q23x2f5_part_0148 q23x2f5_part_0149
    q23x2f5_part_0150 q23x2f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0153 : Tree := (.leaf [o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0154 : Tree := (.leaf [o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0155 : Tree := (.leaf [o23x2579,o23x2281])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0156 : Tree := (.leaf [o23x2579,o23x2281])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0157 : Tree := (.split [o23x2526, o23x2077, o23x2242,
    o23x2206, o23x2906, o23x2030, o23x2117, o23x2087,
   o23x2814] q23x2f5_part_0153 q23x2f5_part_0154 q23x2f5_part_0155 q23x2f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0158 : Tree := (.leaf [o23x2077,o23x2906,o23x2033,o23x2087])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0159 : Tree := (.leaf
    [o23x2077,o23x2033,o23x2030,o23x2087,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0160 : Tree := (.leaf [o23x2505,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0161 : Tree := (.leaf [o23x2077,o23x2476,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0162 : Tree := (.split [o23x2240,o23x2579,o23x2281,o23x2832]
    q23x2f5_part_0158 q23x2f5_part_0159 q23x2f5_part_0160 q23x2f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0163 : Tree := (.leaf [o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0164 : Tree := (.leaf [o23x2174,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0165 : Tree := (.leaf [o23x2174])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0166 : Tree := (.leaf [o23x2174,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0167 : Tree := (.split
    [o23x2579,o23x2281,o23x2526,o23x2077,o23x2081,o23x2087] q23x2f5_part_0163 q23x2f5_part_0164
    q23x2f5_part_0165 q23x2f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0168 : Tree := (.split [o23x2180, o23x2590, o23x2181,
    o23x2205, o23x2229, o23x2203, o23x2148, o23x2142,
   o23x2182, o23x2475, o23x2340, o23x2612, o23x2114, o23x2528, o23x2481, o23x2904, o23x2519,
   o23x2584, o23x2249, o23x1947, o23x2905, o23x2093, o23x2907, o23x2589, o23x2555] q23x2f5_part_0152
    q23x2f5_part_0157 q23x2f5_part_0162 q23x2f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0169 : Tree := (.split [o23x2201, o23x2179, o23x2199,
    o23x2204, o23x2147, o23x2076, o23x2211, o23x2183,
   o23x2821, o23x2162, o23x2216, o23x2165, o23x2010, o23x2304, o23x2276, o23x2115, o23x2086,
   o23x2231, o23x2185, o23x2212, o23x2168, o23x2187, o23x2900, o23x2090, o23x2778, o23x2091,
   o23x2189, o23x2065, o23x2628, o23x2893, o23x2191, o23x2901, o23x2898, o23x2253, o23x2902,
   o23x2210, o23x2344, o23x2299, o23x2224, o23x2198, o23x2226] q23x2f5_part_0105 q23x2f5_part_0126
    q23x2f5_part_0147 q23x2f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0172 : Tree := (.leaf [o23x2365,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0173 : Tree := (.leaf [o23x2365,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0174 : Tree := (.split [o23x2180, o23x2280, o23x2474,
    o23x1967, o23x2282, o23x1974, o23x2243,
   o23x2133] q23x2f5_part_0170 q23x2f5_part_0171 q23x2f5_part_0172 q23x2f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0175 : Tree := (.leaf [o23x2492])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0176 : Tree := (.leaf [o23x2897])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0177 : Tree := (.leaf [o23x2365,o23x2243,o23x2389,o23x2454])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0178 : Tree := (.leaf [o23x2590,o23x2492])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0179 : Tree := (.split
    [o23x2180,o23x2280,o23x2229,o23x2282,o23x2594,o23x2312] q23x2f5_part_0175 q23x2f5_part_0176
    q23x2f5_part_0177 q23x2f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0180 : Tree := (.leaf [o23x2282, o23x2133, o23x2024,
    o23x2636])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0181 : Tree := (.leaf [o23x2180,o23x2282,o23x2133])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0182 : Tree := (.leaf [o23x2410,o23x2442,o23x2133,o23x2636])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0183 : Tree := (.leaf [o23x2410,o23x2180,o23x2607])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0184 : Tree := (.split [o23x2280, o23x2474, o23x1967,
    o23x2365, o23x2243, o23x2506, o23x2389, o23x2120] q23x2f5_part_0180 q23x2f5_part_0181
    q23x2f5_part_0182 q23x2f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0185 : Tree := (.leaf [o23x2280, o23x2312])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0186 : Tree := (.leaf [o23x2590])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0187 : Tree := (.leaf [o23x2312])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0188 : Tree := (.leaf [o23x2590])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0189 : Tree := (.split [o23x2180, o23x2438, o23x2282,
    o23x2216, o23x2163, o23x2389, o23x2607, o23x2454] q23x2f5_part_0185 q23x2f5_part_0186
    q23x2f5_part_0187 q23x2f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0190 : Tree := (.split [o23x1998,
   o23x2297, o23x2051, o23x2625, o23x2272, o23x2525, o23x1999, o23x2413, o23x2128, o23x2417,
   o23x2370, o23x2305, o23x2132, o23x1981, o23x2424, o23x2705, o23x2212, o23x2737, o23x2450,
   o23x2523, o23x2391, o23x2310, o23x2145, o23x2500, o23x2501, o23x2728, o23x2747, o23x2176,
   o23x2567] q23x2f5_part_0174 q23x2f5_part_0179 q23x2f5_part_0184 q23x2f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0191 : Tree := (.leaf [o23x2500])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0192 : Tree := (.leaf [o23x2438])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0193 : Tree := (.leaf [o23x2438])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0194 : Tree := (.leaf [o23x2438])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0195 : Tree := (.split [o23x1998, o23x2297, o23x2051,
    o23x2272, o23x2229, o23x2413, o23x2282, o23x2078,
   o23x2032, o23x2594, o23x2212, o23x2884, o23x2926, o23x2898] q23x2f5_part_0191 q23x2f5_part_0192
    q23x2f5_part_0193 q23x2f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0196 : Tree := (.leaf [o23x2887])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0197 : Tree := (.leaf [o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0198 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0199 : Tree := (.leaf [o23x2927])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0200 : Tree := (.split [o23x1998, o23x2201, o23x2051,
    o23x2076, o23x2205, o23x2229, o23x2413, o23x2148,
   o23x2282, o23x2078, o23x2032, o23x2116, o23x2594, o23x2673, o23x2779, o23x2185, o23x2212,
   o23x2088, o23x2884, o23x2898] q23x2f5_part_0196 q23x2f5_part_0197 q23x2f5_part_0198
    q23x2f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0201 : Tree := (.leaf [o23x2417,
   o23x2594])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0202 : Tree := (.leaf [o23x2594])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0203 : Tree := (.leaf [o23x2417])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0204 : Tree := (.leaf [o23x2181])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0205 : Tree := (.split [o23x1998, o23x2297, o23x2051,
    o23x2438, o23x2272, o23x2282, o23x2404] q23x2f5_part_0201 q23x2f5_part_0202 q23x2f5_part_0203
    q23x2f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0206 : Tree := (.leaf [o23x1998, o23x2051, o23x2282])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0207 : Tree := (.leaf [o23x2051,o23x2199,o23x2927])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0208 : Tree := (.leaf [o23x2487,o23x2580,o23x2116,o23x2603])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0209 : Tree := (.leaf
    [o23x2487,o23x2580,o23x2340,o23x2833,o23x2568])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0210 : Tree := (.split [o23x2297, o23x2438, o23x2272,
    o23x2181, o23x2205, o23x2229, o23x2413, o23x2148,
   o23x2370, o23x2749, o23x2673, o23x2928, o23x2566, o23x2929, o23x2930, o23x2404] q23x2f5_part_0206
    q23x2f5_part_0207 q23x2f5_part_0208 q23x2f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0211 : Tree := (.split [o23x2922, o23x2180, o23x2590,
    o23x2215, o23x1999, o23x2128, o23x2216, o23x2171,
   o23x2468, o23x2114, o23x2462, o23x2034, o23x2761, o23x2057, o23x2444, o23x2424, o23x2705,
   o23x2923, o23x2166, o23x2309, o23x2154, o23x2450, o23x2825, o23x2897, o23x2924, o23x2454,
   o23x2254, o23x2925, o23x2589, o23x2588, o23x2567, o23x2257, o23x2700, o23x2908, o23x2460]
    q23x2f5_part_0195 q23x2f5_part_0200 q23x2f5_part_0205 q23x2f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0212 : Tree := (.leaf [o23x2280, o23x2128, o23x2133,
    o23x2120])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0213 : Tree := (.leaf [o23x2128,o23x2216,o23x2163])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0214 : Tree := (.leaf [o23x2280,o23x2448,o23x2644])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0215 : Tree := (.leaf [o23x2280,o23x2128,o23x2216,o23x2163])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0216 : Tree := (.split [o23x1998, o23x1999, o23x1967,
    o23x2243, o23x1981, o23x2208,
   o23x2636, o23x2176] q23x2f5_part_0212 q23x2f5_part_0213 q23x2f5_part_0214 q23x2f5_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0217 : Tree := (.leaf [o23x1998, o23x2180,
   o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0218 : Tree := (.leaf [o23x1998,o23x2180,o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0219 : Tree := (.leaf [o23x1998,o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0220 : Tree := (.leaf [o23x2180,o23x2230])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0221 : Tree := (.split [o23x2922, o23x2590, o23x2128,
    o23x2216, o23x2163, o23x1981] q23x2f5_part_0217 q23x2f5_part_0218 q23x2f5_part_0219
    q23x2f5_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0222 : Tree := (.leaf [o23x1999,
   o23x1967, o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0223 : Tree := (.leaf [o23x1967,o23x2163,o23x2214])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0224 : Tree := (.leaf [o23x1967,o23x2214,o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0225 : Tree := (.leaf [o23x2590,o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0226 : Tree := (.split [o23x2029, o23x2280, o23x2441,
    o23x1981, o23x2448, o23x2644, o23x2636] q23x2f5_part_0222 q23x2f5_part_0223 q23x2f5_part_0224
    q23x2f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0228 : Tree := (.leaf [o23x2487,o23x2230])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0229 : Tree := (.leaf [o23x2487,o23x2230])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0230 : Tree := (.leaf [o23x2487,o23x2181,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0231 : Tree := (.split
    [o23x2617,o23x2590,o23x2280,o23x2526,o23x2414,o23x2216,o23x2163,o23x2589] q23x2f5_part_0227
    q23x2f5_part_0228 q23x2f5_part_0229 q23x2f5_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0232 : Tree := (.split [o23x2297, o23x2410, o23x2625,
    o23x2272, o23x2525, o23x2413, o23x2931, o23x2492,
   o23x2365, o23x2417, o23x2370, o23x2305, o23x2612, o23x2574, o23x2749, o23x2462, o23x2480,
   o23x2132, o23x2506, o23x2445, o23x2483, o23x2447, o23x2559, o23x2603, o23x2378, o23x2189,
   o23x2385, o23x2450, o23x2389, o23x2391, o23x2932, o23x2607, o23x2454, o23x2399, o23x2501,
   o23x2728, o23x2588] q23x2f5_part_0216 q23x2f5_part_0221 q23x2f5_part_0226 q23x2f5_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0233 : Tree := (.leaf [o23x2625, o23x2282, o23x2417])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0234 : Tree := (.leaf [o23x2487,o23x2181,o23x2282])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0235 : Tree := (.leaf [o23x2487,o23x2181,o23x2417])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0236 : Tree := (.leaf [o23x2487,o23x2181,o23x2417,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0237 : Tree := (.split [o23x2922, o23x2931, o23x2116,
    o23x2450,
   o23x2566] q23x2f5_part_0233 q23x2f5_part_0234 q23x2f5_part_0235 q23x2f5_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0238 : Tree := (.leaf [o23x2378])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0239 : Tree := (.leaf [o23x2340])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0240 : Tree := (.leaf [o23x2378])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0241 : Tree := (.leaf [o23x2340])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0242 : Tree := (.split [o23x2487,o23x2922,o23x2181,o23x2450]
    q23x2f5_part_0238 q23x2f5_part_0239 q23x2f5_part_0240 q23x2f5_part_0241)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0243 : Tree := (.leaf
    [o23x2487,o23x2922,o23x2181,o23x2417,o23x2378,o23x2450,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0244 : Tree := (.leaf [o23x2922,o23x2450,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0245 : Tree := (.leaf [o23x2340,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0246 : Tree := (.leaf [o23x2922,o23x2280,o23x2450,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0247 : Tree := (.leaf [o23x2340,o23x2449,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0248 : Tree := (.split
    [o23x2487,o23x2181,o23x2439,o23x2480,o23x2378] q23x2f5_part_0244 q23x2f5_part_0245
    q23x2f5_part_0246 q23x2f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0249 : Tree := (.split [o23x2297, o23x2410, o23x2180,
    o23x2590, o23x2272, o23x2525, o23x2474, o23x2526,
   o23x2413, o23x2230, o23x2365, o23x2163, o23x2370, o23x2612, o23x2574, o23x2749, o23x2483,
   o23x2447, o23x2559, o23x2923, o23x2603, o23x2928, o23x2568, o23x2604, o23x2385, o23x2486,
   o23x2399, o23x2930, o23x2589, o23x2588] q23x2f5_part_0237 q23x2f5_part_0242 q23x2f5_part_0243
    q23x2f5_part_0248)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0250 : Tree := (.split [o23x2569, o23x2744, o23x2281,
    o23x2068, o23x2317, o23x2211, o23x2273, o23x2909,
   o23x2622, o23x2362, o23x2581, o23x2069, o23x2510, o23x2529, o23x2150, o23x2910, o23x2293,
   o23x2294, o23x2890, o23x2669, o23x2911, o23x2912, o23x2913, o23x2629, o23x2914, o23x2915,
   o23x2892, o23x2916, o23x2228, o23x2565, o23x2592, o23x2917, o23x2918, o23x2626, o23x2619,
   o23x2503, o23x2919, o23x2920, o23x2210, o23x2891, o23x2896, o23x2921] q23x2f5_part_0190
    q23x2f5_part_0211 q23x2f5_part_0232 q23x2f5_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0251 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0252 : Tree := (.leaf [o23x2778])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0253 : Tree := (.leaf [o23x2922])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0254 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0255 : Tree := (.split [o23x2201, o23x2179, o23x2199,
    o23x2068, o23x2580, o23x2147, o23x2215, o23x1999, o23x2317,
   o23x2010, o23x2342, o23x2462, o23x2505, o23x2115, o23x2185, o23x2212, o23x2691, o23x2884,
   o23x2916, o23x2898] q23x2f5_part_0251 q23x2f5_part_0252 q23x2f5_part_0253 q23x2f5_part_0254)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0256 : Tree := (.leaf [o23x2656])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0257 : Tree := (.leaf [o23x2144])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0258 : Tree := (.leaf [o23x2656])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0259 : Tree := (.leaf [o23x2656])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0260 : Tree := (.split [o23x2201, o23x2179, o23x2240,
    o23x2199, o23x2580, o23x2147, o23x2215, o23x2010,
   o23x2342, o23x2505, o23x2185, o23x2885, o23x2898, o23x2946] q23x2f5_part_0256 q23x2f5_part_0257
    q23x2f5_part_0258 q23x2f5_part_0259)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0261 : Tree := (.leaf [o23x2051, o23x2922, o23x2199])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0262 : Tree := (.leaf [o23x2179,o23x2199,o23x2147])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0263 : Tree := (.leaf
    [o23x2410,o23x2413,o23x2069,o23x2749,o23x2541])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0264 : Tree := (.leaf [o23x2410,o23x2413,o23x2115,o23x2543])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0265 : Tree := (.split [o23x2201, o23x2656, o23x2240,
    o23x2068, o23x2580, o23x2215, o23x2317, o23x2273,
   o23x2476, o23x2462, o23x2833, o23x2928, o23x2629, o23x2916, o23x2386, o23x2929] q23x2f5_part_0261
    q23x2f5_part_0262 q23x2f5_part_0263 q23x2f5_part_0264)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0266 : Tree := (.leaf [o23x2505])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0267 : Tree := (.leaf [o23x2646,o23x2505])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0268 : Tree := (.leaf [o23x2273])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0269 : Tree := (.leaf [o23x2646])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0270 : Tree := (.split
    [o23x2201,o23x2179,o23x2656,o23x2240,o23x2199,o23x2147,o23x2386] q23x2f5_part_0266
    q23x2f5_part_0267 q23x2f5_part_0268 q23x2f5_part_0269)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0271 : Tree := (.split [o23x2569,
   o23x2927, o23x2281, o23x2076, o23x2229, o23x2170, o23x2128, o23x2475, o23x2303, o23x2114,
   o23x2034, o23x2844, o23x2057, o23x2482, o23x2673, o23x2795, o23x2519, o23x2669, o23x2943,
   o23x2090, o23x2787, o23x2093, o23x2628, o23x2565, o23x2944, o23x2894, o23x2670, o23x2897,
   o23x2808, o23x2945, o23x2288, o23x2289, o23x2194, o23x2555, o23x2908, o23x2740] q23x2f5_part_0255
    q23x2f5_part_0260 q23x2f5_part_0265 q23x2f5_part_0270)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0272 : Tree := (.leaf [o23x1947])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0273 : Tree := (.leaf [o23x2478])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0274 : Tree := (.leaf [o23x2569,o23x2478])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0275 : Tree := (.leaf [o23x2081,o23x2433,o23x2669,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0276 : Tree := (.split [o23x2281, o23x2147, o23x2215,
    o23x2203, o23x2505,
   o23x2187] q23x2f5_part_0272 q23x2f5_part_0273 q23x2f5_part_0274 q23x2f5_part_0275)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0278 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0279 : Tree := (.leaf [o23x2433,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0280 : Tree := (.leaf [o23x2433,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0281 : Tree := (.split
    [o23x2281,o23x2174,o23x2147,o23x2526,o23x2203,o23x2182,o23x2081,o23x2035] q23x2f5_part_0277
    q23x2f5_part_0278 q23x2f5_part_0279 q23x2f5_part_0280)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0282 : Tree := (.leaf [o23x2569])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0283 : Tree := (.leaf [o23x2203,o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0284 : Tree := (.leaf [o23x2569])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0285 : Tree := (.leaf [o23x2187])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0286 : Tree := (.split [o23x2656, o23x2281, o23x2147,
    o23x2292, o23x2303, o23x2532, o23x2669, o23x2587] q23x2f5_part_0282 q23x2f5_part_0283
    q23x2f5_part_0284 q23x2f5_part_0285)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0287 : Tree := (.leaf [o23x2281, o23x2147, o23x2035])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0288 : Tree := (.leaf [o23x2147,o23x2035,o23x2123,o23x2408])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0289 : Tree := (.leaf [o23x2487,o23x2281,o23x2532])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0290 : Tree := (.leaf [o23x2487,o23x2547,o23x2035,o23x2408])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0291 : Tree := (.split [o23x2174, o23x2526, o23x2203,
    o23x2081, o23x2433, o23x2463, o23x2118, o23x2587] q23x2f5_part_0287 q23x2f5_part_0288
    q23x2f5_part_0289 q23x2f5_part_0290)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0292 : Tree := (.split [o23x2201, o23x2179, o23x2240,
    o23x2199, o23x2579, o23x2580, o23x2076, o23x2508,
   o23x2183, o23x2646, o23x2476, o23x2114, o23x2480, o23x2351, o23x2795, o23x2185, o23x2823,
   o23x2519, o23x2144, o23x2832, o23x2815, o23x2595, o23x2628, o23x2301, o23x2654, o23x2555,
   o23x2224, o23x2198, o23x2546] q23x2f5_part_0276 q23x2f5_part_0281 q23x2f5_part_0286
    q23x2f5_part_0291)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0293 : Tree := (.leaf [o23x2069])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0294 : Tree := (.leaf [o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0295 : Tree := (.leaf [o23x2069])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0296 : Tree := (.leaf [o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0297 : Tree := (.split [o23x2410, o23x2927, o23x2273,
    o23x2555] q23x2f5_part_0293 q23x2f5_part_0294 q23x2f5_part_0295 q23x2f5_part_0296)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0298 : Tree := (.leaf [o23x2410,o23x2147,o23x2273])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0299 : Tree := (.leaf [o23x2579,o23x2147,o23x2646])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0300 : Tree := (.leaf [o23x2410,o23x2273,o23x2646,o23x2449])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0301 : Tree := (.leaf [o23x2410,o23x2273,o23x2646])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0302 : Tree := (.split
    [o23x2927,o23x2947,o23x2115,o23x2629,o23x2555] q23x2f5_part_0298 q23x2f5_part_0299
    q23x2f5_part_0300 q23x2f5_part_0301)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0303 : Tree := (.leaf [o23x2069,o23x2449])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0304 : Tree := (.leaf [o23x2927,o23x2449,o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0305 : Tree := (.leaf [o23x2069,o23x2449,o23x2457])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0306 : Tree := (.leaf [o23x2927,o23x2203,o23x2449,o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0307 : Tree := (.split
    [o23x2410,o23x2360,o23x2273,o23x2483,o23x2488] q23x2f5_part_0303 q23x2f5_part_0304
    q23x2f5_part_0305 q23x2f5_part_0306)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0308 : Tree := (.leaf
    [o23x2410,o23x2927,o23x2273,o23x2646,o23x2449,o23x2488,o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0309 : Tree := (.split [o23x2201, o23x2487, o23x2569,
    o23x2240, o23x2281, o23x2580, o23x2474, o23x2526,
   o23x2508, o23x2292, o23x2581, o23x2527, o23x2476, o23x2304, o23x2433, o23x2528, o23x2529,
   o23x2480, o23x2833, o23x2532, o23x2536, o23x2916, o23x2565, o23x2592, o23x2541, o23x2929,
   o23x2543, o23x2945, o23x2545, o23x2458] q23x2f5_part_0297 q23x2f5_part_0302 q23x2f5_part_0307
    q23x2f5_part_0308)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0310 : Tree := (.leaf [o23x2179, o23x2281, o23x2301])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0311 : Tree := (.leaf [o23x2179,o23x2281,o23x2301])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0312 : Tree := (.leaf [o23x2281,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0313 : Tree := (.leaf [o23x2179,o23x2301])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0314 : Tree := (.split [o23x2569, o23x2927, o23x2292,
    o23x2303, o23x2114, o23x2351] q23x2f5_part_0310 q23x2f5_part_0311 q23x2f5_part_0312
    q23x2f5_part_0313)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0315 : Tree := (.leaf [o23x2292, o23x2303, o23x2114])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0316 : Tree := (.leaf [o23x2203,o23x2114,o23x2035,o23x2118])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0317 : Tree := (.leaf [o23x2203,o23x2292,o23x2303,o23x2114])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0318 : Tree := (.leaf [o23x2203,o23x2511,o23x2456])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0319 : Tree := (.split [o23x2179, o23x2174, o23x2076,
    o23x2081, o23x2351, o23x2152, o23x2301, o23x2408] q23x2f5_part_0315 q23x2f5_part_0316
    q23x2f5_part_0317 q23x2f5_part_0318)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0320 : Tree := (.leaf [o23x2410, o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0321 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0322 : Tree := (.leaf [o23x2410,o23x2273,o23x2449])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0323 : Tree := (.leaf [o23x2410,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0324 : Tree := (.split [o23x2569, o23x2571, o23x2474,
    o23x2203, o23x2292, o23x2303, o23x2479, o23x2894] q23x2f5_part_0320 q23x2f5_part_0321
    q23x2f5_part_0322 q23x2f5_part_0323)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0325 : Tree := (.leaf [o23x2174,
   o23x2292, o23x2316])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0326 : Tree := (.leaf [o23x2174,o23x2076,o23x2301])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0327 : Tree := (.leaf [o23x2569,o23x2474])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0328 : Tree := (.leaf [o23x2174,o23x2316,o23x2301])
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0329 : Tree := (.split [o23x2141, o23x2203, o23x2362,
    o23x2351, o23x2511, o23x2456, o23x2408] q23x2f5_part_0325 q23x2f5_part_0326 q23x2f5_part_0327
    q23x2f5_part_0328)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0330 : Tree := (.split [o23x2201, o23x2487, o23x2240,
    o23x2579, o23x2580, o23x2508, o23x2581, o23x2527,
   o23x2183, o23x2646, o23x2476, o23x2947, o23x2433, o23x2478, o23x2528, o23x2529, o23x2480,
   o23x2530, o23x2463, o23x2086, o23x2483, o23x2673, o23x2833, o23x2532, o23x2669, o23x2535,
   o23x2948, o23x2815, o23x2595, o23x2565, o23x2488, o23x2543, o23x2587, o23x2555, o23x2290,
   o23x2458, o23x2546] q23x2f5_part_0314 q23x2f5_part_0319 q23x2f5_part_0324 q23x2f5_part_0329)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0331 : Tree := (.split [o23x2829, o23x2180, o23x2590,
    o23x2204, o23x2181, o23x2205, o23x2148, o23x2666,
   o23x2441, o23x2582, o23x2933, o23x2340, o23x2612, o23x2150, o23x2934, o23x2293, o23x2447,
   o23x2904, o23x2168, o23x2564, o23x2584, o23x2585, o23x2935, o23x2936, o23x2905, o23x2228,
   o23x2937, o23x2917, o23x2907, o23x2566, o23x2938, o23x2939, o23x2940, o23x2454, o23x2930,
   o23x2903, o23x2941, o23x2942, o23x2589, o23x2588, o23x2210, o23x2921] q23x2f5_part_0271
    q23x2f5_part_0292 q23x2f5_part_0309 q23x2f5_part_0330)
/-- Generated certificate helper. -/
noncomputable def q23x2f5_part_0332 : Tree := (.split [] q23x2f5_part_0084 q23x2f5_part_0169
    q23x2f5_part_0250 q23x2f5_part_0331)

/-- Generated certificate tree. -/
noncomputable def q23x2f5 : Tree := q23x2f5_part_0332
theorem okq23x2f5 : (covered 23 dirs23 (1, 0, 3) (0, 0, -1) (1, 1, 0) q23x2f5 |||
  (sunMask% [
      "322z36/24401000001z611/400008z268/3z15/2z734/4z68/4z185/21z19/100000201002z114",
      "/408a000000005450000001z49/10001z31/108408z16/21z19/1z15/4z11/84z19/5000000040",
      "980000000054c000000100000000020002z361/8000000021z19/101z13/2z40/4209000000001",
      "048z12/9000000008z138/1084z18/21z19/1z179/cz474/4008z15/1002000008010000c00000",
      "2000008z39/430021801z14/2004008z48/18z12/205002z19/100400902004z10/1002z12/c02",
      "0002110208z36/82z24/2110220000000002z53/2110220000000002z105/492z19/8020000020",
      "0008z489/100000870004z21/10002z38/401z58/2z62/8z835/22008z15/18020000000008020",
      "008z99/28z219/20100004z40/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
