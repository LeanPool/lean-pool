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


/-- Subdivision tree `q23x2f3` for the tripleq23x2face3 case. -/
noncomputable def q23x2f3Part0000 : Tree := (.leaf [o23x2001, o23x2213, o23x1964,
    o23x1921, o23x2349])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0001 : Tree := (.leaf [o23x2001,
   o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0002 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0005 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0006 : Tree := (.split [o23x2001,o23x2307,o23x2778,o23x2111]
    q23x2f3Part0002 q23x2f3Part0003 q23x2f3Part0004 q23x2f3Part0005)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0007 : Tree := (.leaf [o23x2001,o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0008 : Tree := (.leaf [o23x2001,o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0009 : Tree := (.split [o23x2213, o23x1964, o23x2240,
    o23x2075, o23x2076, o23x2077, o23x2142, o23x1925,
   o23x2081, o23x2646, o23x1930, o23x2113, o23x2033, o23x2261, o23x2013, o23x1934, o23x1978,
   o23x2337, o23x2776, o23x2144, o23x2138, o23x2777, o23x2313, o23x2106] q23x2f3Part0001
    q23x2f3Part0006 q23x2f3Part0007 q23x2f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0010 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0011 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0012 : Tree := (.leaf [o23x2656])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0013 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0014 : Tree := (.split [o23x2522, o23x1921, o23x2075,
    o23x2159,
   o23x1930, o23x1934, o23x2324, o23x2795, o23x2144, o23x2796, o23x2797, o23x2798, o23x2194,
   o23x2466] q23x2f3Part0010 q23x2f3Part0011 q23x2f3Part0012 q23x2f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0015 : Tree := (.leaf [o23x1964, o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0016 : Tree := (.leaf [o23x1964,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0017 : Tree := (.leaf [o23x2656,o23x2595,o23x2798])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0018 : Tree := (.leaf [o23x2522,o23x2656,o23x2798])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0019 : Tree := (.split [o23x2075, o23x2181, o23x2205,
    o23x2526, o23x2203, o23x1925, o23x1930, o23x2113,
   o23x2324, o23x2017, o23x2316, o23x2144, o23x2799, o23x2194] q23x2f3Part0015 q23x2f3Part0016
    q23x2f3Part0017 q23x2f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0020 : Tree := (.leaf [o23x2668, o23x2493, o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0021 : Tree := (.leaf [o23x2668,o23x2493,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0022 : Tree := (.leaf [o23x2668])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0023 : Tree := (.leaf [o23x2668,o23x2493,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0024 : Tree := (.split [o23x2522, o23x2656, o23x2181,
    o23x2526, o23x2203, o23x2547, o23x2527, o23x2666,
   o23x1930, o23x2219, o23x2316, o23x2796, o23x2800, o23x2801, o23x2798, o23x2194] q23x2f3Part0020
    q23x2f3Part0021 q23x2f3Part0022 q23x2f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0025 : Tree := (.leaf [o23x2349])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0026 : Tree := (.leaf [o23x2075])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0027 : Tree := (.leaf [o23x2203,o23x2666])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0028 : Tree := (.leaf [o23x2075])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0029 : Tree := (.split [o23x2522, o23x2656, o23x2547,
    o23x1930, o23x2478, o23x2668, o23x2219, o23x2324,
   o23x2316, o23x2493, o23x2554, o23x2798, o23x2194, o23x2802, o23x2466] q23x2f3Part0025
    q23x2f3Part0026 q23x2f3Part0027 q23x2f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0030 : Tree := (.split [o23x2213, o23x2651, o23x2240,
    o23x2142, o23x2033, o23x2012, o23x2239, o23x2013,
   o23x2000, o23x2337, o23x2779, o23x2780, o23x2781, o23x2782, o23x2549, o23x2649, o23x2783,
   o23x2784, o23x2785, o23x2786, o23x2787, o23x2788, o23x2789, o23x2790, o23x2791, o23x2650,
   o23x2792, o23x2654, o23x2793, o23x2794] q23x2f3Part0014 q23x2f3Part0019 q23x2f3Part0024
    q23x2f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0031 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0032 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0033 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0034 : Tree := (.leaf [o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0035 : Tree := (.split [o23x2001, o23x2008, o23x2159,
   o23x2056, o23x2668, o23x2261, o23x2025] q23x2f3Part0031 q23x2f3Part0032 q23x2f3Part0033
    q23x2f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0036 : Tree := (.leaf [o23x2001,o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0037 : Tree := (.leaf [o23x2213,o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0038 : Tree := (.leaf [o23x2008,
   o23x2159, o23x2808])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0039 : Tree := (.leaf [o23x2487])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0040 : Tree := (.leaf [o23x2487])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0041 : Tree := (.leaf [o23x2487])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0042 : Tree := (.split [o23x1921, o23x2580, o23x2070,
    o23x2056, o23x2416, o23x2668, o23x2558] q23x2f3Part0038 q23x2f3Part0039 q23x2f3Part0040
    q23x2f3Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0043 : Tree := (.split [o23x2522, o23x2711, o23x2579,
    o23x2349, o23x2712, o23x2077, o23x1971, o23x1927,
   o23x2557, o23x2164, o23x2267, o23x2083, o23x1930, o23x2129, o23x2011, o23x2803, o23x2423,
   o23x2795, o23x2425, o23x2781, o23x2782, o23x2804, o23x2784, o23x2785, o23x2805, o23x1993,
   o23x2235, o23x2806, o23x2807, o23x2329, o23x2762] q23x2f3Part0035 q23x2f3Part0036
    q23x2f3Part0037 q23x2f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0044 : Tree := (.split [o23x2179, o23x2074, o23x2174,
    o23x2182, o23x2055, o23x2765, o23x2044,
    o23x2149, o23x2143, o23x2340, o23x2298, o23x2071, o23x2331, o23x2233, o23x2766, o23x2151,
    o23x2177, o23x2767, o23x2220, o23x2092, o23x2041, o23x2768, o23x2155, o23x2769, o23x2770,
    o23x2771, o23x2352, o23x2518, o23x2772, o23x2773, o23x2237, o23x2338, o23x2339, o23x2178,
    o23x2774, o23x2775, o23x2225] q23x2f3Part0000 q23x2f3Part0009 q23x2f3Part0030
    q23x2f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0045 : Tree := (.leaf [o23x2765])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0046 : Tree := (.leaf [o23x2011,o23x2046])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0047 : Tree := (.leaf [o23x2205])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0048 : Tree := (.leaf [o23x2765])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0049 : Tree := (.split [o23x1964, o23x2075, o23x1924,
   o23x2776, o23x1983, o23x2307, o23x2094] q23x2f3Part0045 q23x2f3Part0046 q23x2f3Part0047
    q23x2f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0050 : Tree := (.leaf [o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0051 : Tree := (.leaf [o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0052 : Tree := (.leaf [o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0053 : Tree := (.leaf [o23x2635])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0054 : Tree := (.split [o23x1964, o23x2075, o23x1924,
    o23x2205, o23x2059, o23x2087, o23x2307, o23x2786,
   o23x2094] q23x2f3Part0050 q23x2f3Part0051 q23x2f3Part0052 q23x2f3Part0053)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0055 : Tree := (.leaf [o23x1964,
   o23x2075, o23x2059])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0056 : Tree := (.leaf [o23x1964,o23x2075,o23x2059])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0057 : Tree := (.leaf
    [o23x2526,o23x2059,o23x2000,o23x2816,o23x2198])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0058 : Tree := (.leaf [o23x1964,o23x2075,o23x2059,o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0059 : Tree := (.split [o23x2205, o23x2114, o23x2481,
    o23x2779, o23x2087, o23x2786, o23x2094] q23x2f3Part0055 q23x2f3Part0056 q23x2f3Part0057
    q23x2f3Part0058)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0060 : Tree := (.leaf [o23x1924,
   o23x2765])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0061 : Tree := (.leaf [o23x1924,o23x2094])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0062 : Tree := (.leaf [o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0063 : Tree := (.leaf [o23x2765,o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0064 : Tree := (.split [o23x1964, o23x2075, o23x2205,
    o23x2776, o23x1983, o23x2635, o23x2786] q23x2f3Part0060 q23x2f3Part0061 q23x2f3Part0062
    q23x2f3Part0063)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0065 : Tree := (.split [o23x2141, o23x2074, o23x2180,
    o23x2076, o23x2077,
   o23x2142, o23x1925, o23x2080, o23x2081, o23x2340, o23x1930, o23x2528, o23x1934, o23x1978,
   o23x2086, o23x2780, o23x2017, o23x2249, o23x1947, o23x2815, o23x2595, o23x2138, o23x2091,
   o23x2092, o23x2796, o23x2768, o23x2155, o23x2236] q23x2f3Part0049 q23x2f3Part0054
    q23x2f3Part0059 q23x2f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0066 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0067 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0069 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0070 : Tree := (.split [o23x2075, o23x1978, o23x2050,
    o23x2138] q23x2f3Part0066 q23x2f3Part0067 q23x2f3Part0068 q23x2f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0071 : Tree := (.leaf [o23x2075,o23x1978])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0072 : Tree := (.leaf [o23x2079,o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0073 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0074 : Tree := (.leaf [o23x1978])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0075 : Tree := (.split
    [o23x2201,o23x2204,o23x2078,o23x2050,o23x2138] q23x2f3Part0071 q23x2f3Part0072
    q23x2f3Part0073 q23x2f3Part0074)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0076 : Tree := (.leaf [o23x2050,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0077 : Tree := (.leaf [o23x2050,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0079 : Tree := (.leaf [o23x2050,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0080 : Tree := (.split [o23x2204,o23x2526,o23x2078]
    q23x2f3Part0076 q23x2f3Part0077 q23x2f3Part0078 q23x2f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0082 : Tree := (.leaf [o23x2204,o23x2078])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0083 : Tree := (.leaf [o23x2204])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0085 : Tree := (.split [o23x2526,o23x2050,o23x2138]
    q23x2f3Part0081 q23x2f3Part0082 q23x2f3Part0083 q23x2f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0086 : Tree := (.split [o23x2179, o23x2074, o23x2180,
    o23x2147, o23x2205, o23x2077, o23x2142, o23x2031,
   o23x1925, o23x2080, o23x2162, o23x2114, o23x2528, o23x1975, o23x2030, o23x2086, o23x2779,
   o23x2017, o23x2185, o23x2186, o23x2087, o23x2249, o23x1947, o23x2090, o23x2815, o23x2595,
   o23x2786, o23x2538, o23x2796, o23x2155, o23x2094, o23x1950, o23x2217, o23x2198] q23x2f3Part0070
    q23x2f3Part0075 q23x2f3Part0080 q23x2f3Part0085)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0087 : Tree := (.leaf [o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0088 : Tree := (.leaf [o23x2017])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0090 : Tree := (.leaf [o23x2017,o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0091 : Tree := (.split [o23x2147,
   o23x2031, o23x1925, o23x2816, o23x2087, o23x2050, o23x2138, o23x1950] q23x2f3Part0087
    q23x2f3Part0088 q23x2f3Part0089 q23x2f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0092 : Tree := (.leaf [o23x2017,o23x2050,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0094 : Tree := (.leaf [o23x2816])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0095 : Tree := (.leaf [o23x2816,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0096 : Tree := (.split [o23x2147,o23x2076,o23x1925,o23x2087]
    q23x2f3Part0092 q23x2f3Part0093 q23x2f3Part0094 q23x2f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0098 : Tree := (.leaf [o23x2281])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0099 : Tree := (.leaf [o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0100 : Tree := (.leaf [o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0101 : Tree := (.split
    [o23x2174,o23x2147,o23x2076,o23x2612,o23x2087] q23x2f3Part0097 q23x2f3Part0098
    q23x2f3Part0099 q23x2f3Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0102 : Tree := (.leaf
    [o23x2547,o23x1925,o23x2516,o23x2050,o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0103 : Tree := (.leaf [o23x2147,o23x2031,o23x1925,o23x2475])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0104 : Tree := (.leaf
    [o23x2547,o23x2621,o23x2031,o23x2612,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0105 : Tree := (.leaf
    [o23x2547,o23x2621,o23x2612,o23x2516,o23x2050,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0106 : Tree := (.split [o23x2174,o23x2087] q23x2f3Part0102
    q23x2f3Part0103 q23x2f3Part0104 q23x2f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0107 : Tree := (.split [o23x2201, o23x2179, o23x2180,
    o23x2204, o23x2205, o23x2526, o23x2077, o23x2142,
   o23x2080, o23x2081, o23x2114, o23x2528, o23x2530, o23x2030, o23x2481, o23x2779, o23x2263,
   o23x2185, o23x2249, o23x2815, o23x2595, o23x2796, o23x2279, o23x2198] q23x2f3Part0091
    q23x2f3Part0096 q23x2f3Part0101 q23x2f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0108 : Tree := (.leaf [o23x1964, o23x2075, o23x2765])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0109 : Tree := (.leaf [o23x1964,o23x2162,o23x2820,o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0110 : Tree := (.leaf [o23x2162,o23x2820,o23x2185,o23x2198])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0111 : Tree := (.leaf [o23x2651,o23x2162,o23x2820,o23x2784])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0112 : Tree := (.split [o23x2074, o23x2180, o23x1925,
    o23x2080,
   o23x1930, o23x2516, o23x2000, o23x2780, o23x2017, o23x1983, o23x2138, o23x2092, o23x2793]
    q23x2f3Part0108 q23x2f3Part0109 q23x2f3Part0110 q23x2f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0113 : Tree := (.leaf [o23x2074, o23x2031, o23x2000,
    o23x2092])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0114 : Tree := (.leaf
    [o23x2074,o23x2031,o23x2059,o23x2000,o23x2094])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0115 : Tree := (.leaf [o23x2031,o23x2247,o23x2091])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0116 : Tree := (.leaf [o23x2074,o23x2516,o23x2000,o23x2092])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0117 : Tree := (.split [o23x2180, o23x2077, o23x1925,
    o23x2080, o23x2162, o23x1930, o23x2114, o23x2820,
   o23x2017, o23x2185, o23x2249, o23x2088, o23x2138, o23x1950, o23x2279, o23x2198] q23x2f3Part0113
    q23x2f3Part0114 q23x2f3Part0115 q23x2f3Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0118 : Tree := (.leaf [o23x2074, o23x1925, o23x2030,
    o23x2000, o23x2780, o23x2017,
   o23x2249, o23x2138, o23x2092, o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0119 : Tree := (.leaf
    [o23x2201,o23x2204,o23x1925,o23x2114,o23x2030,o23x2249,o23x2138])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0120 : Tree := (.leaf
    [o23x2201,o23x2204,o23x2621,o23x2030,o23x2587,o23x2279])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0121 : Tree := (.leaf
    [o23x2621,o23x2000,o23x2092,o23x2587,o23x2407])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0122 : Tree := (.split [o23x2180, o23x2547, o23x2162,
    o23x2820, o23x2530, o23x2516, o23x2185, o23x2627,
   o23x2251, o23x2198] q23x2f3Part0118 q23x2f3Part0119 q23x2f3Part0120 q23x2f3Part0121)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0123 : Tree := (.leaf [o23x2656,
   o23x2651, o23x2071, o23x2801])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0124 : Tree := (.leaf [o23x2180,o23x1925,o23x2017,o23x2198])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0125 : Tree := (.leaf [o23x2621,o23x2198,o23x2466])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0126 : Tree := (.leaf [o23x2522,o23x2656,o23x2071,o23x2801])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0127 : Tree := (.split [o23x2074, o23x2547, o23x2162,
    o23x2149, o23x2820, o23x2516, o23x2000, o23x2780,
   o23x2185, o23x2564, o23x2648, o23x2784, o23x2092, o23x2587, o23x2407] q23x2f3Part0123
    q23x2f3Part0124 q23x2f3Part0125 q23x2f3Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0128 : Tree := (.split [o23x2179, o23x2205, o23x2526,
    o23x2142, o23x2527, o23x2081, o23x2657, o23x2340,
   o23x2528, o23x2012, o23x2779, o23x2263, o23x2186, o23x2816, o23x2817, o23x2019, o23x2634,
   o23x2635, o23x2050, o23x2815, o23x2595, o23x2786, o23x2796, o23x2768, o23x2155, o23x2285,
   o23x2818, o23x2217, o23x2792, o23x2819] q23x2f3Part0112 q23x2f3Part0117 q23x2f3Part0122
    q23x2f3Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0129 : Tree := (.split [o23x2213, o23x2240, o23x2571,
    o23x2181, o23x2229, o23x2203, o23x2148, o23x2182,
   o23x2113, o23x2033, o23x2239, o23x2013, o23x2809, o23x2207, o23x2035, o23x2647, o23x2184,
   o23x2322, o23x2316, o23x2177, o23x2782, o23x2584, o23x2188, o23x2787, o23x2810, o23x2811,
   o23x2238, o23x2812, o23x2770, o23x2813, o23x2576, o23x2589, o23x2289, o23x2194, o23x2654,
   o23x2299, o23x2196, o23x2814] q23x2f3Part0065 q23x2f3Part0086 q23x2f3Part0107
    q23x2f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0130 : Tree := (.leaf [o23x2522, o23x2487, o23x2074,
    o23x2765])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0131 : Tree := (.leaf
    [o23x2074,o23x2181,o23x2186,o23x2801,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0132 : Tree := (.leaf [o23x2487,o23x2829,o23x2181,o23x2642])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0133 : Tree := (.leaf
    [o23x2522,o23x2487,o23x2074,o23x2765,o23x2830,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0134 : Tree := (.split [o23x2656, o23x2580, o23x2148,
    o23x2182, o23x2149, o23x2113,
   o23x2033, o23x2012, o23x2516, o23x2000, o23x2782, o23x2817, o23x2584, o23x2092, o23x2792,
   o23x2466, o23x2408] q23x2f3Part0130 q23x2f3Part0131 q23x2f3Part0132 q23x2f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0135 : Tree := (.leaf [o23x2180, o23x2516, o23x2092,
    o23x2792, o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0136 : Tree := (.leaf
    [o23x2201,o23x2180,o23x2516,o23x2792,o23x2279,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0137 : Tree := (.leaf [o23x2201,o23x2487,o23x2086,o23x2228])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0138 : Tree := (.leaf
    [o23x2201,o23x2487,o23x2516,o23x2642,o23x2228,o23x2792])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0139 : Tree := (.split [o23x2204, o23x2181, o23x2508,
    o23x2148, o23x2182, o23x2033, o23x2012, o23x2530,
   o23x2263, o23x2782, o23x2817, o23x2627, o23x2584, o23x2538, o23x2589, o23x2555, o23x2408]
    q23x2f3Part0135 q23x2f3Part0136 q23x2f3Part0137 q23x2f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0140 : Tree := (.leaf [o23x2598])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0141 : Tree := (.leaf [o23x2480,o23x2584,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0142 : Tree := (.leaf [o23x2480,o23x2659,o23x2584])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0143 : Tree := (.leaf [o23x2480,o23x2659])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0144 : Tree := (.split [o23x2201, o23x2487, o23x2204,
    o23x2508, o23x2642, o23x2228, o23x2831, o23x2555] q23x2f3Part0140 q23x2f3Part0141
    q23x2f3Part0142 q23x2f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0145 : Tree := (.leaf [o23x2522,
   o23x2359, o23x2218, o23x2830, o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0146 : Tree := (.leaf [o23x2522,o23x2204])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0147 : Tree := (.leaf
    [o23x2201,o23x2522,o23x2204,o23x2480,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0148 : Tree := (.leaf
    [o23x2522,o23x2359,o23x2361,o23x2218,o23x2830,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0149 : Tree := (.split [o23x2487, o23x2829, o23x2659,
    o23x2804, o23x2642, o23x2470, o23x2555] q23x2f3Part0145 q23x2f3Part0146 q23x2f3Part0147
    q23x2f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0150 : Tree := (.split [o23x2240, o23x2439, o23x2229,
    o23x2203, o23x2142, o23x2547, o23x2081,
   o23x2231, o23x2035, o23x2185, o23x2322, o23x2316, o23x2827, o23x2634, o23x2045, o23x2188,
   o23x2786, o23x2800, o23x2768, o23x2812, o23x2587, o23x2828, o23x2194, o23x2169, o23x2473,
   o23x2407, o23x2127] q23x2f3Part0134 q23x2f3Part0139 q23x2f3Part0144 q23x2f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0151 : Tree := (.leaf [o23x2030, o23x2299, o23x2473])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0152 : Tree := (.leaf [o23x2114,o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0153 : Tree := (.leaf [o23x2433,o23x2299])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0154 : Tree := (.leaf [o23x2433])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0155 : Tree := (.split [o23x2180, o23x2282, o23x2547,
    o23x2612, o23x2831,
   o23x2828] q23x2f3Part0151 q23x2f3Part0152 q23x2f3Part0153 q23x2f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0156 : Tree := (.leaf [o23x2547,
   o23x2030])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0157 : Tree := (.leaf [o23x2147])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0158 : Tree := (.leaf [o23x2547,o23x2433])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0159 : Tree := (.leaf [o23x2547,o23x2433])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0160 : Tree := (.split [o23x2180, o23x2076, o23x2282,
    o23x2612, o23x2114, o23x2831, o23x2828] q23x2f3Part0156 q23x2f3Part0157 q23x2f3Part0158
    q23x2f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0161 : Tree := (.leaf [o23x2282, o23x2114,
   o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0162 : Tree := (.leaf [o23x2282,o23x2114,o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0163 : Tree := (.leaf [o23x2487,o23x2114])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0164 : Tree := (.leaf [o23x2487,o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0165 : Tree := (.split [o23x2180, o23x2076, o23x2547,
    o23x2433, o23x2612, o23x2408] q23x2f3Part0161 q23x2f3Part0162 q23x2f3Part0163
    q23x2f3Part0164)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0166 : Tree := (.leaf [o23x2142])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0167 : Tree := (.leaf [o23x2282])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0169 : Tree := (.leaf [o23x2142])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0170 : Tree := (.split
    [o23x2487,o23x2547,o23x2433,o23x2480,o23x2831,o23x2828] q23x2f3Part0166 q23x2f3Part0167
    q23x2f3Part0168 q23x2f3Part0169)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0171 : Tree := (.split [o23x2201, o23x2240, o23x2204,
    o23x2181, o23x2205, o23x2229, o23x2203, o23x2508,
   o23x2148, o23x2081, o23x2351, o23x2530, o23x2086, o23x2035, o23x2263, o23x2185, o23x2316,
   o23x2118, o23x2045, o23x2584, o23x2832, o23x2119, o23x2538, o23x2228, o23x2818, o23x2589,
   o23x2587, o23x2555, o23x2198] q23x2f3Part0155 q23x2f3Part0160 q23x2f3Part0165
    q23x2f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0172 : Tree := (.leaf [o23x2142, o23x2589, o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0173 : Tree := (.leaf [o23x2589,o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0174 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0175 : Tree := (.leaf [o23x2142])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0176 : Tree := (.split [o23x2081,
   o23x2351, o23x2316] q23x2f3Part0172 q23x2f3Part0173 q23x2f3Part0174 q23x2f3Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0177 : Tree := (.leaf [o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0181 : Tree := (.split [o23x2081,o23x2351,o23x2316,o23x2589]
    q23x2f3Part0177 q23x2f3Part0178 q23x2f3Part0179 q23x2f3Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0182 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0183 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0184 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0186 : Tree := (.split [o23x2081,o23x2351,o23x2316]
    q23x2f3Part0182 q23x2f3Part0183 q23x2f3Part0184 q23x2f3Part0185)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0187 : Tree := (.leaf [o23x2316])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0188 : Tree := (.leaf [o23x2351,o23x2316])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0191 : Tree := (.split [o23x2081] q23x2f3Part0187
    q23x2f3Part0188 q23x2f3Part0189 q23x2f3Part0190)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0192 : Tree := (.split [o23x2201, o23x2487, o23x2240,
    o23x2204, o23x2181, o23x2229, o23x2203, o23x2508,
   o23x2148, o23x2547, o23x2476, o23x2433, o23x2529, o23x2480, o23x2463, o23x2086, o23x2511,
   o23x2046, o23x2584, o23x2301, o23x2587, o23x2555, o23x2456, o23x2408] q23x2f3Part0176
    q23x2f3Part0181 q23x2f3Part0186 q23x2f3Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0193 : Tree := (.leaf [o23x2359, o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0194 : Tree := (.leaf [o23x2201,o23x2830])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0195 : Tree := (.leaf [o23x2201,o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0196 : Tree := (.leaf [o23x2201,o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0197 : Tree := (.split [o23x2522, o23x2332, o23x2479,
    o23x2554] q23x2f3Part0193 q23x2f3Part0194 q23x2f3Part0195 q23x2f3Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0199 : Tree := (.leaf [o23x2831])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0200 : Tree := (.leaf [o23x2529])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0201 : Tree := (.leaf [o23x2529,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0202 : Tree := (.split
    [o23x2201,o23x2240,o23x2508,o23x2081,o23x2316,o23x2127] q23x2f3Part0198 q23x2f3Part0199
    q23x2f3Part0200 q23x2f3Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0203 : Tree := (.leaf [o23x2081])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0204 : Tree := (.leaf [o23x2181,o23x2081])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0205 : Tree := (.leaf [o23x2181,o23x2081])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0206 : Tree := (.leaf
    [o23x2181,o23x2332,o23x2597,o23x2081,o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0207 : Tree := (.split
    [o23x2201,o23x2240,o23x2508,o23x2529,o23x2598,o23x2554] q23x2f3Part0203 q23x2f3Part0204
    q23x2f3Part0205 q23x2f3Part0206)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0208 : Tree := (.leaf
    [o23x2201,o23x2522,o23x2332,o23x2597,o23x2830])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0209 : Tree := (.split [o23x2487, o23x2829, o23x2204,
    o23x2580, o23x2439, o23x2203, o23x2142, o23x2547,
   o23x2433, o23x2530, o23x2506, o23x2231, o23x2035, o23x2511, o23x2493, o23x2659, o23x2550,
   o23x2045, o23x2642, o23x2652, o23x2800, o23x2818, o23x2539, o23x2662, o23x2470, o23x2587,
   o23x2553, o23x2555, o23x2408] q23x2f3Part0197 q23x2f3Part0202 q23x2f3Part0207
    q23x2f3Part0208)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0210 : Tree := (.split [o23x2213, o23x2141, o23x2174,
    o23x2526, o23x2621, o23x2593, o23x2527, o23x2183,
   o23x2821, o23x2162, o23x2216, o23x2340, o23x2528, o23x2599, o23x2331, o23x2820, o23x2219,
   o23x2481, o23x2779, o23x2184, o23x2822, o23x2823, o23x2824, o23x2564, o23x2177, o23x2815,
   o23x2595, o23x2796, o23x2777, o23x2140, o23x2573, o23x2452, o23x2825, o23x2826, o23x2667,
   o23x2819] q23x2f3Part0150 q23x2f3Part0171 q23x2f3Part0192 q23x2f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0211 : Tree := (.leaf [o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0212 : Tree := (.leaf [o23x1927])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0213 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0214 : Tree := (.leaf [o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0215 : Tree := (.split [o23x2358, o23x2074, o23x2240,
    o23x2558, o23x1993, o23x2806] q23x2f3Part0211 q23x2f3Part0212 q23x2f3Part0213
    q23x2f3Part0214)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0216 : Tree := (.leaf [o23x1927,o23x2558,o23x1993])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0217 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0218 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0219 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0220 : Tree := (.split [o23x2074,o23x2240,o23x2712,o23x2237]
    q23x2f3Part0216 q23x2f3Part0217 q23x2f3Part0218 q23x2f3Part0219)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0221 : Tree := (.leaf [o23x2074, o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0222 : Tree := (.leaf [o23x2074,o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0223 : Tree := (.leaf [o23x2240,o23x2527])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0224 : Tree := (.leaf [o23x2358,o23x2361,o23x2666])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0225 : Tree := (.split [o23x2213, o23x2640, o23x2350,
    o23x2478, o23x2558, o23x2844, o23x2632, o23x2564] q23x2f3Part0221 q23x2f3Part0222
    q23x2f3Part0223 q23x2f3Part0224)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0226 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0227 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0230 : Tree := (.split [o23x2213, o23x2358, o23x2640,
    o23x2350, o23x2558, o23x2632, o23x2519, o23x1993,
   o23x2716] q23x2f3Part0226 q23x2f3Part0227 q23x2f3Part0228 q23x2f3Part0229)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0231 : Tree := (.split [o23x2179,
   o23x2359, o23x2332, o23x2070, o23x2077, o23x2142, o23x2055, o23x2765, o23x2149, o23x2071,
   o23x2668, o23x2809, o23x2493, o23x2841, o23x2782, o23x2054, o23x2842, o23x2634, o23x2830,
   o23x2785, o23x2767, o23x2805, o23x2786, o23x2518, o23x2772, o23x2843, o23x2667] q23x2f3Part0215
    q23x2f3Part0220 q23x2f3Part0225 q23x2f3Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0232 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0233 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0234 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0235 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0236 : Tree := (.split [o23x2074, o23x2765,
   o23x2668, o23x2493, o23x2841] q23x2f3Part0232 q23x2f3Part0233 q23x2f3Part0234
    q23x2f3Part0235)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0237 : Tree := (.leaf [o23x2493,o23x2841])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0238 : Tree := (.leaf [o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0239 : Tree := (.leaf [o23x2218,o23x2587])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0240 : Tree := (.leaf [o23x2493,o23x2841])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0241 : Tree := (.split [o23x2074,o23x2229,o23x2765,o23x2668]
    q23x2f3Part0237 q23x2f3Part0238 q23x2f3Part0239 q23x2f3Part0240)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0242 : Tree := (.leaf [o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0243 : Tree := (.leaf [o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0244 : Tree := (.leaf [o23x2361])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0245 : Tree := (.leaf [o23x2361])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0246 : Tree := (.split [o23x2074,o23x2359,o23x2218,o23x2587]
    q23x2f3Part0242 q23x2f3Part0243 q23x2f3Part0244 q23x2f3Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0247 : Tree := (.leaf
    [o23x2359,o23x2599,o23x2668,o23x2493,o23x2841])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0248 : Tree := (.split [o23x2213, o23x2179, o23x2240,
    o23x2526, o23x2203, o23x2332, o23x2142, o23x2547,
   o23x2055, o23x2527, o23x2666, o23x2340, o23x2331, o23x2820, o23x2564, o23x2782, o23x2634,
   o23x2830, o23x2786, o23x2768, o23x2667, o23x2798, o23x2408] q23x2f3Part0236 q23x2f3Part0241
    q23x2f3Part0246 q23x2f3Part0247)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0249 : Tree := (.leaf [o23x2011, o23x2785])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0250 : Tree := (.leaf [o23x2011,o23x2785])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0251 : Tree := (.leaf [o23x2665])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0252 : Tree := (.leaf [o23x2558])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0253 : Tree := (.split [o23x2055, o23x2599,
   o23x2668, o23x2054, o23x2786, o23x2517, o23x2539] q23x2f3Part0249 q23x2f3Part0250
    q23x2f3Part0251 q23x2f3Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0254 : Tree := (.leaf [o23x2517])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0255 : Tree := (.leaf [o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0256 : Tree := (.leaf [o23x2517])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0257 : Tree := (.leaf [o23x2517])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0258 : Tree := (.split
    [o23x2829,o23x2183,o23x2786,o23x2539,o23x2665] q23x2f3Part0254 q23x2f3Part0255
    q23x2f3Part0256 q23x2f3Part0257)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0259 : Tree := (.leaf [o23x2183])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0260 : Tree := (.leaf [o23x2525,o23x2183])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0261 : Tree := (.leaf [o23x2525,o23x2183])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0262 : Tree := (.leaf [o23x2668])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0263 : Tree := (.split [o23x2829,o23x2548,o23x2517,o23x2665]
    q23x2f3Part0259 q23x2f3Part0260 q23x2f3Part0261 q23x2f3Part0262)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0264 : Tree := (.leaf [o23x2002,o23x2599])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0265 : Tree := (.leaf [o23x2599,o23x2786])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0266 : Tree := (.leaf [o23x2411,o23x2664])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0267 : Tree := (.leaf [o23x2411,o23x2002])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0268 : Tree := (.split
    [o23x2548,o23x2350,o23x2668,o23x2175,o23x2054,o23x2665] q23x2f3Part0264 q23x2f3Part0265
    q23x2f3Part0266 q23x2f3Part0267)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0269 : Tree := (.split [o23x2213, o23x2141, o23x2359,
    o23x2526, o23x2203, o23x2332, o23x2142, o23x2547,
   o23x2361, o23x2597, o23x2527, o23x2666, o23x2476, o23x2479, o23x2331, o23x2493, o23x2564,
   o23x2533, o23x2634, o23x2830, o23x2595, o23x2576, o23x2667] q23x2f3Part0253 q23x2f3Part0258
    q23x2f3Part0263 q23x2f3Part0268)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0272 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0273 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0274 : Tree := (.split [o23x2141, o23x2011, o23x2071,
    o23x2785, o23x1993] q23x2f3Part0270 q23x2f3Part0271 q23x2f3Part0272 q23x2f3Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0276 : Tree := (.leaf [o23x2527])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0277 : Tree := (.leaf [o23x2527])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0278 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0279 : Tree := (.split
    [o23x2141,o23x2203,o23x2666,o23x2011,o23x2785] q23x2f3Part0275 q23x2f3Part0276
    q23x2f3Part0277 q23x2f3Part0278)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0281 : Tree := (.leaf [o23x2527])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0282 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0283 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0284 : Tree := (.split [o23x2141,o23x2203,o23x2666,o23x2548]
    q23x2f3Part0280 q23x2f3Part0281 q23x2f3Part0282 q23x2f3Part0283)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0285 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0286 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0287 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0288 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0289 : Tree := (.split
    [o23x2070,o23x2548,o23x2641,o23x1993,o23x2847,o23x2354] q23x2f3Part0285 q23x2f3Part0286
    q23x2f3Part0287 q23x2f3Part0288)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0290 : Tree := (.split [o23x2213, o23x2358, o23x2359,
    o23x2332, o23x2361, o23x2597, o23x2640, o23x2149,
   o23x2476, o23x2557, o23x2350, o23x2479, o23x2002, o23x2668, o23x2558, o23x2844, o23x2809,
   o23x2632, o23x2673, o23x2375, o23x2356, o23x2519, o23x2493, o23x2054, o23x2676, o23x2815,
   o23x2830, o23x2595, o23x2845, o23x2768, o23x2576, o23x2553, o23x2107, o23x2846, o23x2577]
    q23x2f3Part0274 q23x2f3Part0279 q23x2f3Part0284 q23x2f3Part0289)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0291 : Tree := (.split [o23x2522, o23x2487, o23x2579,
    o23x2174, o23x2580, o23x2439, o23x2593, o23x2164,
   o23x2647, o23x2633, o23x2833, o23x2827, o23x2151, o23x2532, o23x2659, o23x2804, o23x2550,
   o23x2652, o23x2800, o23x2834, o23x2769, o23x2661, o23x2662, o23x2192, o23x2835, o23x2836,
   o23x2837, o23x2791, o23x2554, o23x2838, o23x2839, o23x2840, o23x2407] q23x2f3Part0231
    q23x2f3Part0248 q23x2f3Part0269 q23x2f3Part0290)
/-- Generated certificate helper. -/
noncomputable def q23x2f3Part0292 : Tree := (.split [] q23x2f3Part0044 q23x2f3Part0129
    q23x2f3Part0210 q23x2f3Part0291)

/-- Generated certificate tree. -/
noncomputable def q23x2f3 : Tree := q23x2f3Part0292
theorem okq23x2f3 : (covered 23 dirs23 (1, 0, 3) (0, -1, 0) (1, 0, 1) q23x2f3 |||
  (sunMask% [
      "4z42/18z18/801z471/cz12/8z121/1z541/1z859/8z44/9092z10/c2590000801010c8z17/402",
      "08z69/2084z12/19010000000800042400000000012z41/9012000004841042590000000052c8z",
      "11/48000040248z12/8z10/12z33/4z137/4z68/5000008z90/911002100000004240000000001",
      "z14/4z27/80020210000001d2594218841210c8z11/59000040208z159/1210000000424000000",
      "000128z12/4z1057/2z68/a004z15/a0100000402z176/4z68/400100001z343/8z12/2z1348/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
