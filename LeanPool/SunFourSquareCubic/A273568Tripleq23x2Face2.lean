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


/-- Subdivision tree `q23x2f2` for the tripleq23x2face2 case. -/
noncomputable def q23x2f2_part_0000 : Tree := (.leaf [o23x1997, o23x1963, o23x1964,
    o23x1921, o23x1965])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0001 : Tree := (.leaf [o23x1963, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0002 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0005 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0006 : Tree := (.split [o23x1963,o23x2065,o23x2067,o23x1959]
    q23x2f2_part_0002 q23x2f2_part_0003 q23x2f2_part_0004 q23x2f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0007 : Tree := (.leaf [o23x1963,o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0008 : Tree := (.leaf [o23x1963,o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0009 : Tree := (.split [o23x1997, o23x1921, o23x2006,
    o23x2272, o23x2258, o23x1923, o23x1999, o23x1926,
   o23x1973, o23x1928, o23x2417, o23x2243, o23x2261, o23x1934, o23x1935, o23x1977, o23x2689,
   o23x2262, o23x1948, o23x1950, o23x2190, o23x2296, o23x1958] q23x2f2_part_0001 q23x2f2_part_0006
    q23x2f2_part_0007 q23x2f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0010 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0011 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0012 : Tree := (.leaf [o23x2438])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0013 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0014 : Tree := (.split [o23x2409, o23x1964, o23x2006,
    o23x1973,
   o23x1929, o23x2261, o23x2705, o23x2137, o23x2309, o23x2706, o23x2494, o23x2500, o23x2707,
   o23x2708] q23x2f2_part_0010 q23x2f2_part_0011 q23x2f2_part_0012 q23x2f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0015 : Tree := (.leaf [o23x1963, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0016 : Tree := (.leaf [o23x1921,o23x1950])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0017 : Tree := (.leaf [o23x2438,o23x2706,o23x2501])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0018 : Tree := (.leaf [o23x2409,o23x2438,o23x2706])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0019 : Tree := (.split [o23x2006, o23x2280, o23x2474,
    o23x2317, o23x2273, o23x1926, o23x1973, o23x1928,
   o23x2214, o23x2136, o23x2137, o23x2309, o23x2500, o23x2709] q23x2f2_part_0015 q23x2f2_part_0016
    q23x2f2_part_0017 q23x2f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0020 : Tree := (.leaf [o23x2422, o23x2376,
   o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0021 : Tree := (.leaf [o23x2422,o23x2376,o23x1958])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0022 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0023 : Tree := (.leaf [o23x2422,o23x2376,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0024 : Tree := (.split [o23x2409, o23x2438, o23x2280,
    o23x2474, o23x2273, o23x1973, o23x2442, o23x2510,
   o23x2283, o23x2214, o23x2309, o23x2706, o23x2494, o23x2707] q23x2f2_part_0020 q23x2f2_part_0021
    q23x2f2_part_0022 q23x2f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0025 : Tree := (.leaf [o23x1965])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0026 : Tree := (.leaf [o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0027 : Tree := (.leaf [o23x2280,o23x2510])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0028 : Tree := (.leaf [o23x2006])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0029 : Tree := (.split [o23x2409, o23x2438, o23x2492,
    o23x1973, o23x2442, o23x2283, o23x2422, o23x2376,
   o23x2214, o23x2137, o23x2309, o23x2706, o23x2710, o23x2494] q23x2f2_part_0025 q23x2f2_part_0026
    q23x2f2_part_0027 q23x2f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0030 : Tree := (.split [o23x1997, o23x2524, o23x2272,
    o23x2258, o23x1935, o23x2268, o23x1977, o23x2049,
   o23x2244, o23x2134, o23x2690, o23x2691, o23x2692, o23x2523, o23x2693, o23x2509, o23x2694,
   o23x1953, o23x2695, o23x2696, o23x2521, o23x2697, o23x2398, o23x2698, o23x2699, o23x2700,
   o23x2701, o23x2702, o23x2703, o23x2704] q23x2f2_part_0014 q23x2f2_part_0019 q23x2f2_part_0024
    q23x2f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0031 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0032 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0033 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0034 : Tree := (.leaf [o23x2413])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0035 : Tree := (.split [o23x1963, o23x1924,
   o23x1970, o23x1929, o23x1934, o23x2422, o23x1942] q23x2f2_part_0031 q23x2f2_part_0032
    q23x2f2_part_0033 q23x2f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0036 : Tree := (.leaf [o23x1997,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0037 : Tree := (.leaf [o23x1997,o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0038 : Tree := (.leaf [o23x1924,
   o23x1929, o23x2720])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0039 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0040 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0041 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0042 : Tree := (.split [o23x1964, o23x1922, o23x2413,
    o23x2640, o23x1970, o23x2421, o23x2422] q23x2f2_part_0038 q23x2f2_part_0039 q23x2f2_part_0040
    q23x2f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0043 : Tree := (.split [o23x2409, o23x2625, o23x1965,
    o23x2711, o23x2712, o23x1923, o23x1968, o23x2241,
   o23x2259, o23x2009, o23x1973, o23x2341, o23x2418, o23x2275, o23x2713, o23x1938, o23x2705,
   o23x2641, o23x2690, o23x2512, o23x2248, o23x2714, o23x2715, o23x2716, o23x1949, o23x2717,
   o23x2698, o23x2699, o23x2718, o23x2353, o23x2719, o23x1962] q23x2f2_part_0035 q23x2f2_part_0036
    q23x2f2_part_0037 q23x2f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0044 : Tree := (.split [o23x1998, o23x1966, o23x1967,
    o23x1969, o23x2160, o23x2069, o23x2058,
    o23x1974, o23x2260, o23x2130, o23x2677, o23x1976, o23x1979, o23x1982, o23x2060, o23x2678,
    o23x1941, o23x1986, o23x1988, o23x2679, o23x2680, o23x2655, o23x2681, o23x1990, o23x2682,
    o23x2683, o23x2066, o23x1996, o23x2287, o23x2684, o23x2265, o23x2685, o23x2686, o23x2266,
    o23x2125, o23x2687, o23x2688] q23x2f2_part_0000 q23x2f2_part_0009 q23x2f2_part_0030
    q23x2f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0045 : Tree := (.leaf [o23x2677])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0046 : Tree := (.leaf [o23x1938,o23x2048])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0047 : Tree := (.leaf [o23x2317])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0048 : Tree := (.leaf [o23x2677])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0049 : Tree := (.split [o23x1921, o23x2006, o23x2008,
   o23x2689, o23x2270, o23x1959, o23x2227] q23x2f2_part_0045 q23x2f2_part_0046 q23x2f2_part_0047
    q23x2f2_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0050 : Tree := (.leaf [o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0051 : Tree := (.leaf [o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0052 : Tree := (.leaf [o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0053 : Tree := (.leaf [o23x2396])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0054 : Tree := (.split [o23x1921, o23x2006, o23x2008,
    o23x2317, o23x2276, o23x2099, o23x1959, o23x2227] q23x2f2_part_0050 q23x2f2_part_0051
    q23x2f2_part_0052 q23x2f2_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0055 : Tree := (.leaf [o23x1921,
   o23x2006, o23x2276])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0056 : Tree := (.leaf [o23x1921,o23x2006,o23x2276])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0057 : Tree := (.leaf
    [o23x2474,o23x2276,o23x2049,o23x2310,o23x2729])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0058 : Tree := (.leaf [o23x1921,o23x2006,o23x2276,o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0059 : Tree := (.split [o23x2317, o23x2128, o23x2232,
    o23x2446, o23x2691, o23x2099, o23x2227] q23x2f2_part_0055 q23x2f2_part_0056 q23x2f2_part_0057
    q23x2f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0060 : Tree := (.leaf [o23x2008,
   o23x2677])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0061 : Tree := (.leaf [o23x2008,o23x2227])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0062 : Tree := (.leaf [o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0063 : Tree := (.leaf [o23x2677,o23x2190])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0064 : Tree := (.split [o23x1921, o23x2006, o23x2317,
    o23x2689, o23x2396, o23x2270, o23x2701] q23x2f2_part_0060 q23x2f2_part_0061 q23x2f2_part_0062
    q23x2f2_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0065 : Tree := (.split [o23x2029, o23x1966, o23x2281,
    o23x2258, o23x1923,
   o23x1999, o23x2069, o23x1973, o23x1928, o23x2243, o23x2084, o23x2261, o23x2132, o23x2262,
   o23x1936, o23x2136, o23x2692, o23x2252, o23x2066, o23x2253, o23x1958, o23x2728, o23x2255,
   o23x2105, o23x2265, o23x2686, o23x2707, o23x2125] q23x2f2_part_0049 q23x2f2_part_0054
    q23x2f2_part_0059 q23x2f2_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0066 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0067 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0069 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0070 : Tree := (.split [o23x2006, o23x2262, o23x2222,
    o23x1958] q23x2f2_part_0066 q23x2f2_part_0067 q23x2f2_part_0068 q23x2f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0071 : Tree := (.leaf [o23x2006,o23x2262])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0072 : Tree := (.leaf [o23x2200,o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0073 : Tree := (.leaf [o23x2474])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0074 : Tree := (.leaf [o23x2262])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0075 : Tree := (.split
    [o23x2297,o23x2211,o23x2010,o23x1958,o23x2122] q23x2f2_part_0071 q23x2f2_part_0072
    q23x2f2_part_0073 q23x2f2_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0076 : Tree := (.leaf [o23x1958,o23x2122])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0077 : Tree := (.leaf [o23x1958,o23x2122])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0079 : Tree := (.leaf [o23x1958,o23x2122])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0080 : Tree := (.split [o23x2474,o23x2211,o23x2010]
    q23x2f2_part_0076 q23x2f2_part_0077 q23x2f2_part_0078 q23x2f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0082 : Tree := (.leaf [o23x2211,o23x2010])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0083 : Tree := (.leaf [o23x2211])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0085 : Tree := (.split [o23x2474,o23x1958,o23x2122]
    q23x2f2_part_0081 q23x2f2_part_0082 q23x2f2_part_0083 q23x2f2_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0086 : Tree := (.split [o23x1998, o23x1966, o23x2281,
    o23x2258, o23x1923, o23x2317, o23x2282, o23x2128,
   o23x1928, o23x2345, o23x2232, o23x2084, o23x2132, o23x1936, o23x1937, o23x2559, o23x2277,
   o23x2212, o23x2136, o23x2691, o23x2315, o23x2252, o23x2310, o23x2099, o23x2254, o23x2728,
   o23x2255, o23x2105, o23x2265, o23x2106, o23x2227, o23x2707, o23x2701, o23x2609] q23x2f2_part_0070
    q23x2f2_part_0075 q23x2f2_part_0080 q23x2f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0087 : Tree := (.leaf [o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0088 : Tree := (.leaf [o23x2136])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0090 : Tree := (.leaf [o23x2136,o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0091 : Tree := (.split [o23x2282,
   o23x1928, o23x2345, o23x2099, o23x2729, o23x1958, o23x2122, o23x2106] q23x2f2_part_0087
    q23x2f2_part_0088 q23x2f2_part_0089 q23x2f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0092 : Tree := (.leaf [o23x2136,o23x1958,o23x2122])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0094 : Tree := (.leaf [o23x2729])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0095 : Tree := (.leaf [o23x2729,o23x1958])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0096 : Tree := (.split [o23x1999,o23x2282,o23x2581,o23x2099]
    q23x2f2_part_0092 q23x2f2_part_0093 q23x2f2_part_0094 q23x2f2_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0098 : Tree := (.leaf [o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0099 : Tree := (.leaf [o23x2413])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0100 : Tree := (.leaf [o23x2413])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0101 : Tree := (.split
    [o23x1999,o23x1967,o23x2282,o23x2581,o23x2099] q23x2f2_part_0097 q23x2f2_part_0098
    q23x2f2_part_0099 q23x2f2_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0102 : Tree := (.leaf
    [o23x1928,o23x2442,o23x2374,o23x2693,o23x2672])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0103 : Tree := (.leaf [o23x2282,o23x2581,o23x2345,o23x2468])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0104 : Tree := (.leaf
    [o23x2581,o23x2345,o23x2442,o23x2591,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0105 : Tree := (.leaf
    [o23x2581,o23x2442,o23x2591,o23x2374,o23x2389,o23x2672])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0106 : Tree := (.split [o23x1967,o23x2099] q23x2f2_part_0102
    q23x2f2_part_0103 q23x2f2_part_0104 q23x2f2_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0107 : Tree := (.split [o23x1998, o23x2297, o23x2281,
    o23x2258, o23x1923, o23x2474, o23x2317, o23x2211,
   o23x2128, o23x2243, o23x2084, o23x2445, o23x2446, o23x1936, o23x2559, o23x2212, o23x2117,
   o23x2691, o23x2156, o23x2310, o23x2501, o23x2728, o23x2105, o23x2707] q23x2f2_part_0091
    q23x2f2_part_0096 q23x2f2_part_0101 q23x2f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0108 : Tree := (.leaf [o23x1921, o23x2006, o23x2677])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0109 : Tree := (.leaf [o23x1921,o23x2232,o23x2733,o23x2156])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0110 : Tree := (.leaf [o23x2232,o23x2733,o23x2212,o23x2310])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0111 : Tree := (.leaf [o23x2524,o23x2232,o23x2733,o23x2699])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0112 : Tree := (.split [o23x1966, o23x2281, o23x1973,
    o23x1928,
   o23x2084, o23x2049, o23x2374, o23x2136, o23x2692, o23x2696, o23x2270, o23x1958, o23x2125]
    q23x2f2_part_0108 q23x2f2_part_0109 q23x2f2_part_0110 q23x2f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0113 : Tree := (.leaf [o23x1966, o23x2345, o23x2049,
    o23x2125])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0114 : Tree := (.leaf
    [o23x1966,o23x2345,o23x2276,o23x2049,o23x2227])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0115 : Tree := (.leaf [o23x2345,o23x2096,o23x2253])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0116 : Tree := (.leaf [o23x1966,o23x2049,o23x2374,o23x2125])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0117 : Tree := (.split [o23x2281, o23x1923, o23x2128,
    o23x1973, o23x1928, o23x2232, o23x2084, o23x2733,
   o23x2212, o23x2136, o23x2156, o23x2310, o23x1958, o23x2105, o23x2256, o23x2106] q23x2f2_part_0113
    q23x2f2_part_0114 q23x2f2_part_0115 q23x2f2_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0118 : Tree := (.leaf [o23x1966, o23x1928, o23x2049,
    o23x1936, o23x2136, o23x2692,
   o23x2156, o23x2389, o23x2105, o23x2125])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0119 : Tree := (.leaf
    [o23x2297,o23x2211,o23x2128,o23x1928,o23x1936,o23x1958,o23x2105])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0120 : Tree := (.leaf
    [o23x2297,o23x2211,o23x2591,o23x1936,o23x2156,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0121 : Tree := (.leaf
    [o23x2591,o23x2049,o23x2389,o23x2637,o23x2125])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0122 : Tree := (.split [o23x2281, o23x2442, o23x2232,
    o23x2733, o23x2374, o23x2445, o23x2212, o23x2310,
   o23x2552, o23x2101] q23x2f2_part_0118 q23x2f2_part_0119 q23x2f2_part_0120 q23x2f2_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0123 : Tree := (.leaf [o23x2438,
   o23x2524, o23x1982, o23x2494])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0124 : Tree := (.leaf [o23x2281,o23x1928,o23x2136,o23x2310])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0125 : Tree := (.leaf [o23x2591,o23x2494,o23x2310])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0126 : Tree := (.leaf [o23x2409,o23x2438,o23x1982,o23x2494])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0127 : Tree := (.split [o23x1966, o23x2442, o23x2260,
    o23x2232, o23x2733, o23x2049, o23x2374, o23x2212,
   o23x2692, o23x2389, o23x2637, o23x2520, o23x2503, o23x2699, o23x2125] q23x2f2_part_0123
    q23x2f2_part_0124 q23x2f2_part_0125 q23x2f2_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0128 : Tree := (.split [o23x1998, o23x2258, o23x2474,
    o23x2317, o23x2069, o23x2496, o23x2243, o23x2574,
   o23x2134, o23x2559, o23x2277, o23x2117, o23x2691, o23x2693, o23x2315, o23x2730, o23x2395,
   o23x2731, o23x2097, o23x2396, o23x2729, o23x2501, o23x2728, o23x2122, o23x2265, o23x2686,
   o23x2732, o23x2195, o23x2707, o23x2701] q23x2f2_part_0112 q23x2f2_part_0117 q23x2f2_part_0122
    q23x2f2_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0129 : Tree := (.split [o23x1997, o23x2617, o23x2272,
    o23x2280, o23x2068, o23x2215, o23x2273, o23x1926,
   o23x1974, o23x2420, o23x2721, o23x1935, o23x2268, o23x2133, o23x2314, o23x2244, o23x2214,
   o23x2135, o23x2302, o23x2309, o23x2154, o23x2202, o23x2523, o23x2491, o23x2592, o23x2722,
   o23x2311, o23x2619, o23x2698, o23x1996, o23x2723, o23x2724, o23x2725, o23x2271, o23x2726,
   o23x2700, o23x2688, o23x2727] q23x2f2_part_0065 q23x2f2_part_0086 q23x2f2_part_0107
    q23x2f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0130 : Tree := (.leaf [o23x2409, o23x2410, o23x1966,
    o23x2677])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0131 : Tree := (.leaf
    [o23x1966,o23x2273,o23x2277,o23x2592,o23x2743])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0132 : Tree := (.leaf [o23x2410,o23x2744,o23x2273,o23x2490])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0133 : Tree := (.leaf
    [o23x2409,o23x2410,o23x1966,o23x2677,o23x2388,o23x2745])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0134 : Tree := (.split [o23x2438, o23x2068, o23x2413,
    o23x1926, o23x1974, o23x2049,
   o23x2374, o23x2244, o23x2134, o23x2693, o23x2390, o23x2636, o23x2494, o23x2731, o23x2619,
   o23x2698] q23x2f2_part_0130 q23x2f2_part_0131 q23x2f2_part_0132 q23x2f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0135 : Tree := (.leaf [o23x2281, o23x2374, o23x2202,
    o23x2693, o23x2390])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0136 : Tree := (.leaf
    [o23x2297,o23x2281,o23x2374,o23x2156,o23x2202,o23x2693])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0137 : Tree := (.leaf [o23x2297,o23x2410,o23x2132,o23x2390])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0138 : Tree := (.leaf
    [o23x2297,o23x2410,o23x2374,o23x2693,o23x2390,o23x2490])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0139 : Tree := (.split [o23x2525, o23x2068, o23x2211,
    o23x2273, o23x1974, o23x2445, o23x2244, o23x2134,
   o23x2117, o23x2450, o23x2592, o23x2636, o23x2310, o23x2731, o23x2552, o23x2619, o23x2609]
    q23x2f2_part_0135 q23x2f2_part_0136 q23x2f2_part_0137 q23x2f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0140 : Tree := (.leaf [o23x2620])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0141 : Tree := (.leaf [o23x2483,o23x2592,o23x2619])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0142 : Tree := (.leaf [o23x2483,o23x2619,o23x2499])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0143 : Tree := (.leaf [o23x2483,o23x2620])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0144 : Tree := (.split [o23x2297, o23x2410, o23x2525,
    o23x2211, o23x2450, o23x2746, o23x2390, o23x2490] q23x2f2_part_0140 q23x2f2_part_0141
    q23x2f2_part_0142 q23x2f2_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0145 : Tree := (.leaf [o23x2409,
   o23x2411, o23x2269, o23x2388, o23x2745])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0146 : Tree := (.leaf [o23x2409,o23x2211])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0147 : Tree := (.leaf
    [o23x2297,o23x2409,o23x2211,o23x2483,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0148 : Tree := (.leaf
    [o23x2409,o23x2411,o23x2369,o23x2269,o23x2388,o23x2745])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0149 : Tree := (.split [o23x2410, o23x2744, o23x2450,
    o23x2390, o23x2490, o23x2620, o23x2717] q23x2f2_part_0145 q23x2f2_part_0146 q23x2f2_part_0147
    q23x2f2_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0150 : Tree := (.split [o23x2272, o23x2280, o23x2258,
    o23x2215, o23x2360, o23x2442, o23x2243,
   o23x2300, o23x2133, o23x2214, o23x2741, o23x2212, o23x2135, o23x2309, o23x2295, o23x2742,
   o23x2389, o23x2637, o23x2286, o23x2672, o23x2395, o23x2042, o23x2723, o23x2686, o23x2725,
   o23x2732, o23x2701] q23x2f2_part_0134 q23x2f2_part_0139 q23x2f2_part_0144 q23x2f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0151 : Tree := (.leaf [o23x1936, o23x2202, o23x2672])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0152 : Tree := (.leaf [o23x2128,o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0153 : Tree := (.leaf [o23x2365,o23x2202])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0154 : Tree := (.leaf [o23x2365])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0155 : Tree := (.split [o23x2281, o23x2147, o23x2581,
    o23x2442, o23x2746,
   o23x2742] q23x2f2_part_0151 q23x2f2_part_0152 q23x2f2_part_0153 q23x2f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0156 : Tree := (.leaf [o23x2442,
   o23x1936])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0157 : Tree := (.leaf [o23x2282])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0158 : Tree := (.leaf [o23x2365,o23x2442])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0159 : Tree := (.leaf [o23x2365,o23x2442])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0160 : Tree := (.split [o23x2281, o23x2147, o23x1999,
    o23x2581, o23x2128, o23x2746, o23x2742] q23x2f2_part_0156 q23x2f2_part_0157 q23x2f2_part_0158
    q23x2f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0161 : Tree := (.leaf [o23x2147, o23x2128,
   o23x2746])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0162 : Tree := (.leaf [o23x2147,o23x2128,o23x2746])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0163 : Tree := (.leaf [o23x2410,o23x2128])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0164 : Tree := (.leaf [o23x2410,o23x2746])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0165 : Tree := (.split [o23x2281, o23x1999, o23x2581,
    o23x2365, o23x2442, o23x2636] q23x2f2_part_0161 q23x2f2_part_0162 q23x2f2_part_0163
    q23x2f2_part_0164)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0166 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0167 : Tree := (.leaf [o23x2147])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0169 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0170 : Tree := (.split
    [o23x2410,o23x2365,o23x2442,o23x2483,o23x2746,o23x2742] q23x2f2_part_0166 q23x2f2_part_0167
    q23x2f2_part_0168 q23x2f2_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0171 : Tree := (.split [o23x2297, o23x2272, o23x2280,
    o23x2525, o23x2068, o23x2215, o23x2317, o23x2211,
   o23x2273, o23x2243, o23x2132, o23x2133, o23x2445, o23x1981, o23x2214, o23x2212, o23x2117,
   o23x2450, o23x2389, o23x2592, o23x2310, o23x2619, o23x2042, o23x2120, o23x2321, o23x2747,
   o23x2732, o23x2210, o23x2609] q23x2f2_part_0155 q23x2f2_part_0160 q23x2f2_part_0165
    q23x2f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0172 : Tree := (.leaf [o23x2258, o23x2746, o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0173 : Tree := (.leaf [o23x2746,o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0174 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0175 : Tree := (.leaf [o23x2258])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0176 : Tree := (.split [o23x2243,
   o23x1981, o23x2214] q23x2f2_part_0172 q23x2f2_part_0173 q23x2f2_part_0174 q23x2f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0177 : Tree := (.leaf [o23x2746])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0181 : Tree := (.split [o23x2243,o23x1981,o23x2214,o23x2592]
    q23x2f2_part_0177 q23x2f2_part_0178 q23x2f2_part_0179 q23x2f2_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0182 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0183 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0184 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0186 : Tree := (.split [o23x2243,o23x1981,o23x2214]
    q23x2f2_part_0182 q23x2f2_part_0183 q23x2f2_part_0184 q23x2f2_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0187 : Tree := (.leaf [o23x2214])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0188 : Tree := (.leaf [o23x1981,o23x2214])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0191 : Tree := (.split [o23x2243] q23x2f2_part_0187
    q23x2f2_part_0188 q23x2f2_part_0189 q23x2f2_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0192 : Tree := (.split [o23x2297, o23x2410, o23x2272,
    o23x2280, o23x2525, o23x2068, o23x2215, o23x2508,
   o23x2273, o23x2365, o23x2442, o23x2370, o23x2132, o23x2506, o23x2483, o23x2447, o23x2448,
   o23x2644, o23x2450, o23x2389, o23x2636, o23x2619, o23x2048, o23x2176] q23x2f2_part_0176
    q23x2f2_part_0181 q23x2f2_part_0186 q23x2f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0193 : Tree := (.leaf [o23x2411, o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0194 : Tree := (.leaf [o23x2297,o23x2745])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0195 : Tree := (.leaf [o23x2297,o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0196 : Tree := (.leaf [o23x2297,o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0197 : Tree := (.split [o23x2409, o23x2073, o23x2414,
    o23x2388] q23x2f2_part_0193 q23x2f2_part_0194 q23x2f2_part_0195 q23x2f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0199 : Tree := (.leaf [o23x2746])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0200 : Tree := (.leaf [o23x2447])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0201 : Tree := (.leaf [o23x2447,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0202 : Tree := (.split
    [o23x2297,o23x2272,o23x2525,o23x2243,o23x2214,o23x2286] q23x2f2_part_0198 q23x2f2_part_0199
    q23x2f2_part_0200 q23x2f2_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0203 : Tree := (.leaf [o23x2243])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0204 : Tree := (.leaf [o23x2273,o23x2243])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0205 : Tree := (.leaf [o23x2273,o23x2243])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0206 : Tree := (.leaf
    [o23x2073,o23x2273,o23x2367,o23x2368,o23x2243])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0207 : Tree := (.split
    [o23x2297,o23x2272,o23x2525,o23x2447,o23x2388,o23x2620] q23x2f2_part_0203 q23x2f2_part_0204
    q23x2f2_part_0205 q23x2f2_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0208 : Tree := (.leaf
    [o23x2297,o23x2409,o23x2073,o23x2368,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0209 : Tree := (.split [o23x2410, o23x2744, o23x2280,
    o23x2258, o23x2360, o23x2211, o23x2413, o23x2365,
   o23x2442, o23x2300, o23x2133, o23x2463, o23x2445, o23x2376, o23x2448, o23x2450, o23x2427,
   o23x2389, o23x2390, o23x2636, o23x2490, o23x2042, o23x2498, o23x2499, o23x2732, o23x2431,
   o23x2748, o23x2502, o23x2611] q23x2f2_part_0197 q23x2f2_part_0202 q23x2f2_part_0207
    q23x2f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0210 : Tree := (.split [o23x1997, o23x2029, o23x2474,
    o23x1967, o23x2069, o23x2415, o23x2591, o23x2303,
   o23x2232, o23x2305, o23x2734, o23x2574, o23x2283, o23x2733, o23x1976, o23x2446, o23x2559,
   o23x2616, o23x2735, o23x2736, o23x2737, o23x2302, o23x2691, o23x2504, o23x2730, o23x1996,
   o23x2503, o23x2501, o23x2728, o23x2323, o23x2738, o23x2615, o23x2707, o23x2739, o23x2740,
   o23x2461] q23x2f2_part_0150 q23x2f2_part_0171 q23x2f2_part_0192 q23x2f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0211 : Tree := (.leaf [o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0212 : Tree := (.leaf [o23x2275])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0213 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0214 : Tree := (.leaf [o23x2597])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0215 : Tree := (.split [o23x1965, o23x1966, o23x2412,
    o23x2421, o23x2760, o23x2715] q23x2f2_part_0211 q23x2f2_part_0212 q23x2f2_part_0213
    q23x2f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0216 : Tree := (.leaf [o23x2275,o23x2283,o23x1990])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0217 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0218 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0219 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0220 : Tree := (.split [o23x2711,o23x1966,o23x2272,o23x1941]
    q23x2f2_part_0216 q23x2f2_part_0217 q23x2f2_part_0218 q23x2f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0221 : Tree := (.leaf [o23x2711, o23x1966, o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0222 : Tree := (.leaf [o23x1966,o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0223 : Tree := (.leaf [o23x2272,o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0224 : Tree := (.leaf [o23x2412,o23x2369,o23x2510])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0225 : Tree := (.split [o23x1997, o23x2492, o23x1972,
    o23x2416, o23x2372, o23x2761, o23x2421, o23x2491] q23x2f2_part_0221 q23x2f2_part_0222
    q23x2f2_part_0223 q23x2f2_part_0224)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0226 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0227 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0230 : Tree := (.split [o23x1997, o23x2412, o23x1972,
    o23x2416, o23x2372, o23x2421, o23x2424, o23x2762,
   o23x2353] q23x2f2_part_0226 q23x2f2_part_0227 q23x2f2_part_0228 q23x2f2_part_0229)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0231 : Tree := (.split [o23x1998,
   o23x2411, o23x2073, o23x1922, o23x2258, o23x1923, o23x2058, o23x2260, o23x2677, o23x2721,
   o23x2422, o23x1982, o23x2376, o23x2757, o23x2680, o23x2655, o23x2504, o23x2395, o23x2758,
   o23x1955, o23x2698, o23x2759, o23x2684, o23x2718, o23x2745, o23x2719, o23x2701] q23x2f2_part_0215
    q23x2f2_part_0220 q23x2f2_part_0225 q23x2f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0232 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0233 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0234 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0235 : Tree := (.leaf [o23x2411])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0236 : Tree := (.split [o23x1966, o23x2677,
   o23x2422, o23x2376, o23x2759] q23x2f2_part_0232 q23x2f2_part_0233 q23x2f2_part_0234
    q23x2f2_part_0235)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0237 : Tree := (.leaf [o23x2376,o23x2066])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0238 : Tree := (.leaf [o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0239 : Tree := (.leaf [o23x2269,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0240 : Tree := (.leaf [o23x2376,o23x2389])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0241 : Tree := (.split [o23x1966,o23x2215,o23x2677,o23x2422]
    q23x2f2_part_0237 q23x2f2_part_0238 q23x2f2_part_0239 q23x2f2_part_0240)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0242 : Tree := (.leaf [o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0243 : Tree := (.leaf [o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0244 : Tree := (.leaf [o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0245 : Tree := (.leaf [o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0246 : Tree := (.split [o23x2411,o23x1966,o23x2269,o23x2389]
    q23x2f2_part_0242 q23x2f2_part_0243 q23x2f2_part_0244 q23x2f2_part_0245)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0247 : Tree := (.leaf
    [o23x2411,o23x2422,o23x2616,o23x2376,o23x2759])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0248 : Tree := (.split [o23x1997, o23x1998, o23x2272,
    o23x2280, o23x2073, o23x2258, o23x2474, o23x2069,
   o23x2058, o23x2442, o23x2510, o23x2574, o23x2733, o23x1976, o23x2706, o23x2504, o23x2636,
   o23x2395, o23x1955, o23x2698, o23x2745, o23x2686, o23x2701] q23x2f2_part_0236 q23x2f2_part_0241
    q23x2f2_part_0246 q23x2f2_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0249 : Tree := (.leaf [o23x2421, o23x2718])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0250 : Tree := (.leaf [o23x1938,o23x2718])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0251 : Tree := (.leaf [o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0252 : Tree := (.leaf [o23x2421])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0253 : Tree := (.split [o23x2058, o23x2422,
   o23x2616, o23x1955, o23x2405, o23x2701, o23x2611] q23x2f2_part_0249 q23x2f2_part_0250
    q23x2f2_part_0251 q23x2f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0254 : Tree := (.leaf [o23x2405])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0255 : Tree := (.leaf [o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0256 : Tree := (.leaf [o23x2405])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0257 : Tree := (.leaf [o23x2405])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0258 : Tree := (.split
    [o23x2744,o23x2305,o23x2507,o23x2701,o23x2611] q23x2f2_part_0254 q23x2f2_part_0255
    q23x2f2_part_0256 q23x2f2_part_0257)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0259 : Tree := (.leaf [o23x2305])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0260 : Tree := (.leaf [o23x2508,o23x2305])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0261 : Tree := (.leaf [o23x2508,o23x2305])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0262 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0263 : Tree := (.split [o23x2744,o23x2367,o23x2507,o23x2405]
    q23x2f2_part_0259 q23x2f2_part_0260 q23x2f2_part_0261 q23x2f2_part_0262)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0264 : Tree := (.leaf [o23x2356,o23x2616])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0265 : Tree := (.leaf [o23x2616,o23x2701])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0266 : Tree := (.leaf [o23x2359,o23x2465])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0267 : Tree := (.leaf [o23x2359,o23x2356])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0268 : Tree := (.split
    [o23x1972,o23x2367,o23x2422,o23x2507,o23x1955,o23x2043] q23x2f2_part_0264 q23x2f2_part_0265
    q23x2f2_part_0266 q23x2f2_part_0267)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0269 : Tree := (.split [o23x1997, o23x2029, o23x2411,
    o23x2280, o23x2073, o23x2258, o23x2474, o23x2414,
   o23x2368, o23x2369, o23x2442, o23x2370, o23x2510, o23x2574, o23x1976, o23x2376, o23x2504,
   o23x2491, o23x2395, o23x2606, o23x2503, o23x2501, o23x2745] q23x2f2_part_0253 q23x2f2_part_0258
    q23x2f2_part_0263 q23x2f2_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0272 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0273 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0274 : Tree := (.split [o23x2029, o23x1938, o23x1982,
    o23x2718, o23x2353] q23x2f2_part_0270 q23x2f2_part_0271 q23x2f2_part_0272 q23x2f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0276 : Tree := (.leaf [o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0277 : Tree := (.leaf [o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0278 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0279 : Tree := (.split
    [o23x2029,o23x2280,o23x2510,o23x1938,o23x2718] q23x2f2_part_0275 q23x2f2_part_0276
    q23x2f2_part_0277 q23x2f2_part_0278)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0281 : Tree := (.leaf [o23x2574])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0282 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0283 : Tree := (.leaf [o23x2359])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0284 : Tree := (.split [o23x2029,o23x2280,o23x2367,o23x2510]
    q23x2f2_part_0280 q23x2f2_part_0281 q23x2f2_part_0282 q23x2f2_part_0283)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0285 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0286 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0287 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0288 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0289 : Tree := (.split
    [o23x1922,o23x2367,o23x2417,o23x2425,o23x1992,o23x2515] q23x2f2_part_0285 q23x2f2_part_0286
    q23x2f2_part_0287 q23x2f2_part_0288)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0290 : Tree := (.split [o23x1997, o23x2411, o23x2412,
    o23x2073, o23x2414, o23x1972, o23x2416, o23x2368,
   o23x2369, o23x2260, o23x2370, o23x2418, o23x2419, o23x2002, o23x2462, o23x2372, o23x2721,
   o23x2761, o23x2421, o23x2422, o23x2356, o23x2376, o23x2424, o23x2426, o23x2063, o23x2763,
   o23x2427, o23x2491, o23x2437, o23x1955, o23x2728, o23x2745, o23x2764, o23x2686] q23x2f2_part_0274
    q23x2f2_part_0279 q23x2f2_part_0284 q23x2f2_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0291 : Tree := (.split [o23x2409, o23x2410, o23x2625,
    o23x2360, o23x1967, o23x2413, o23x2259, o23x2415,
   o23x2749, o23x2420, o23x2371, o23x2060, o23x2741, o23x2750, o23x2751, o23x2306, o23x2752,
   o23x2753, o23x2754, o23x2755, o23x2388, o23x2694, o23x2637, o23x2717, o23x2498, o23x2499,
   o23x2399, o23x2467, o23x2685, o23x2756, o23x2431, o23x2748, o23x2502] q23x2f2_part_0231
    q23x2f2_part_0248 q23x2f2_part_0269 q23x2f2_part_0290)
/-- Generated certificate helper. -/
noncomputable def q23x2f2_part_0292 : Tree := (.split [] q23x2f2_part_0044 q23x2f2_part_0129
    q23x2f2_part_0210 q23x2f2_part_0291)

/-- Generated certificate tree. -/
noncomputable def q23x2f2 : Tree := q23x2f2_part_0292
theorem okq23x2f2 : (covered 23 dirs23 (1, 0, 3) (0, 1, 0) (1, 0, 1) q23x2f2 |||
  (sunMask% [
      "2z1500/2008z45/1z15/400008z65/402z10/4z57/2z67/8004200000102004000000000418420",
      "801z14/208610802000000004000820020000010600c000000000438461c01z14/301e03802010",
      "00000401002042z35/400000002014128z10/40008304200000182004000000000430520801000",
      "000004000002024148z10/408001042z43/2104348000000010240000300200000002z35/20140",
      "28z12/2z349/6z60/4z59/2z163/1044z38/2220001000004z130/21z72/4z560/4z120/cz10/4",
      "z85/4z40/20000000024z74/4z271/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
