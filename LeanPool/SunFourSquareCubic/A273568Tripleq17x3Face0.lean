/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x3f0` for the tripleq17x3face0 case. -/
noncomputable def q17x3f0_part_0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0002 : Tree := (.leaf [o17x2412,o17x2413,o17x2414,o17x2415])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0003 : Tree := (.leaf [o17x2416,o17x2417])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0004 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0005 : Tree := (.split [o17x2396, o17x2397, o17x2398,
    o17x2399, o17x2400, o17x2401,
   o17x2402, o17x2403, o17x2404, o17x2405, o17x2406, o17x2407, o17x2408, o17x2409, o17x2410,
   o17x2411] q17x3f0_part_0001 q17x3f0_part_0002 q17x3f0_part_0003 q17x3f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0006 : Tree := (.leaf [o17x2396, o17x2397, o17x2401,
   o17x2403])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0007 : Tree := (.leaf [o17x2396,o17x2403])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0008 : Tree := (.leaf [o17x2434,o17x2435,o17x2436])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0009 : Tree := (.leaf [o17x2396,o17x2437,o17x2403])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0010 : Tree := (.split [o17x2412, o17x2398, o17x2418,
    o17x2419, o17x2413, o17x2420, o17x2414, o17x2421,
   o17x2422, o17x2423, o17x2424, o17x2425, o17x2426, o17x2405, o17x2427, o17x2428, o17x2429,
   o17x2430, o17x2407, o17x2431, o17x2432, o17x2433] q17x3f0_part_0006 q17x3f0_part_0007
    q17x3f0_part_0008 q17x3f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0011 : Tree := (.leaf [o17x2446, o17x2398, o17x2447,
    o17x2400, o17x2406, o17x2410, o17x2448])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0012 : Tree := (.leaf
    [o17x2435,o17x2436,o17x2413,o17x2429,o17x2448,o17x2449,o17x2433])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0013 : Tree := (.leaf
    [o17x2446,o17x2447,o17x2435,o17x2400,o17x2413,o17x2450,o17x2451,o17x2452,o17x2448])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0014 : Tree := (.leaf
    [o17x2396,o17x2398,o17x2400,o17x2413,o17x2429,o17x2406,o17x2432,o17x2410])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0015 : Tree := (.split [o17x2437, o17x2419, o17x2401,
    o17x2438, o17x2439, o17x2424, o17x2440, o17x2405,
   o17x2441, o17x2430, o17x2407, o17x2442, o17x2408, o17x2443, o17x2444, o17x2411, o17x2445]
    q17x3f0_part_0011 q17x3f0_part_0012 q17x3f0_part_0013 q17x3f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0016 : Tree := (.leaf [o17x2401, o17x2454, o17x2455,
    o17x2407])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0017 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0018 : Tree := (.leaf [o17x2401,o17x2405,o17x2407])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0019 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0020 : Tree := (.split [o17x2396, o17x2397, o17x2412,
    o17x2398, o17x2400, o17x2453, o17x2413, o17x2414,
   o17x2403, o17x2415, o17x2429, o17x2433] q17x3f0_part_0016 q17x3f0_part_0017 q17x3f0_part_0018
    q17x3f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0021 : Tree := (.split [o17x2377, o17x2378, o17x2379,
    o17x2380, o17x2381, o17x2382, o17x2383, o17x2384,
   o17x2385, o17x2386, o17x2387, o17x2388, o17x2389, o17x2390, o17x2391, o17x2392, o17x2393,
   o17x2394, o17x2395] q17x3f0_part_0005 q17x3f0_part_0010 q17x3f0_part_0015 q17x3f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0022 : Tree := (.leaf [o17x2418, o17x2405])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0023 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0024 : Tree := (.leaf [o17x2423,o17x2405])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0025 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0026 : Tree := (.split [o17x2377, o17x2412,
   o17x2435, o17x2378, o17x2438, o17x2379, o17x2382, o17x2424] q17x3f0_part_0022 q17x3f0_part_0023
    q17x3f0_part_0024 q17x3f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0027 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0028 : Tree := (.leaf [o17x2379, o17x2405])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0029 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0030 : Tree := (.leaf [o17x2475,o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0031 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0032 : Tree := (.split [o17x2468, o17x2469, o17x2435,
    o17x2378, o17x2438, o17x2470, o17x2424, o17x2471,
   o17x2472, o17x2473] q17x3f0_part_0028 q17x3f0_part_0029 q17x3f0_part_0030 q17x3f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0033 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0034 : Tree := (.split [o17x2456, o17x2434, o17x2436,
    o17x2419, o17x2457, o17x2420, o17x2458, o17x2414,
   o17x2421, o17x2459, o17x2439, o17x2460, o17x2440, o17x2385, o17x2461, o17x2426, o17x2427,
   o17x2462, o17x2463, o17x2464, o17x2441, o17x2389, o17x2390, o17x2430, o17x2465, o17x2392,
   o17x2466, o17x2407, o17x2431, o17x2467, o17x2444, o17x2433] q17x3f0_part_0026 q17x3f0_part_0027
    q17x3f0_part_0032 q17x3f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0035 : Tree := (.leaf [o17x2446, o17x2450, o17x2482,
    o17x2411])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0036 : Tree := (.leaf [o17x2436,o17x2450,o17x2473,o17x2433])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0037 : Tree := (.leaf
    [o17x2446,o17x2463,o17x2450,o17x2482,o17x2473,o17x2411])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0038 : Tree := (.leaf [o17x2436,o17x2450,o17x2445,o17x2433])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0039 : Tree := (.split [o17x2447, o17x2479, o17x2378,
    o17x2383, o17x2480, o17x2481,
   o17x2389, o17x2452, o17x2408, o17x2448] q17x3f0_part_0035 q17x3f0_part_0036 q17x3f0_part_0037
    q17x3f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0040 : Tree := (.leaf [o17x2447, o17x2479, o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0041 : Tree := (.leaf [o17x2468,o17x2469,o17x2475,o17x2472])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0042 : Tree := (.leaf [o17x2469,o17x2447,o17x2479,o17x2472])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0043 : Tree := (.leaf [o17x2461])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0044 : Tree := (.split [o17x2456, o17x2436, o17x2378,
    o17x2421, o17x2483, o17x2427, o17x2481, o17x2389,
   o17x2473, o17x2408, o17x2448, o17x2443, o17x2433] q17x3f0_part_0040 q17x3f0_part_0041
    q17x3f0_part_0042 q17x3f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0045 : Tree := (.leaf [o17x2485])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0046 : Tree := (.leaf [o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0047 : Tree := (.leaf [o17x2485,o17x2486])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0048 : Tree := (.leaf [o17x2378,o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0049 : Tree := (.split [o17x2447, o17x2479, o17x2436,
    o17x2484, o17x2463, o17x2450, o17x2480, o17x2481,
   o17x2473, o17x2452, o17x2408, o17x2448, o17x2433] q17x3f0_part_0045 q17x3f0_part_0046
    q17x3f0_part_0047 q17x3f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0050 : Tree := (.leaf [o17x2401, o17x2428, o17x2480,
    o17x2408, o17x2443])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0051 : Tree := (.leaf
    [o17x2456,o17x2483,o17x2426,o17x2408,o17x2443])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0052 : Tree := (.leaf [o17x2456,o17x2473,o17x2408,o17x2443])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0053 : Tree := (.leaf [o17x2456,o17x2412,o17x2483,o17x2426])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0054 : Tree := (.split [o17x2436, o17x2378, o17x2421,
    o17x2383, o17x2427, o17x2429, o17x2389, o17x2392,
   o17x2433] q17x3f0_part_0050 q17x3f0_part_0051 q17x3f0_part_0052 q17x3f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0055 : Tree := (.split [o17x2377, o17x2434, o17x2435,
    o17x2419, o17x2438, o17x2379, o17x2457, o17x2476,
   o17x2420, o17x2381, o17x2414, o17x2382, o17x2384, o17x2439, o17x2423, o17x2424, o17x2440,
   o17x2385, o17x2405, o17x2388, o17x2441, o17x2390, o17x2477, o17x2430, o17x2478, o17x2442,
   o17x2444, o17x2395] q17x3f0_part_0039 q17x3f0_part_0044 q17x3f0_part_0049 q17x3f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0056 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0057 : Tree := (.split [o17x2342, o17x2343, o17x2344,
    o17x2345, o17x2346, o17x2347, o17x2348, o17x2349,
   o17x2350, o17x2351, o17x2352, o17x2353, o17x2354, o17x2355, o17x2356, o17x2357, o17x2358,
   o17x2359, o17x2360, o17x2361, o17x2362, o17x2363, o17x2364, o17x2365, o17x2366, o17x2367,
   o17x2368, o17x2369, o17x2370, o17x2371, o17x2372, o17x2373, o17x2374, o17x2375, o17x2376]
    q17x3f0_part_0021 q17x3f0_part_0034 q17x3f0_part_0055 q17x3f0_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0058 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0059 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0060 : Tree := (.leaf [o17x2541, o17x2542])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0061 : Tree := (.leaf [o17x2543,o17x2345])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0062 : Tree := (.leaf [o17x2543,o17x2345])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0063 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0064 : Tree := (.split [o17x2533, o17x2534, o17x2535,
    o17x2536, o17x2351, o17x2537, o17x2538, o17x2480,
   o17x2539, o17x2540] q17x3f0_part_0060 q17x3f0_part_0061 q17x3f0_part_0062 q17x3f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0065 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0066 : Tree := (.split [o17x2512,
   o17x2485, o17x2437, o17x2447, o17x2400, o17x2438, o17x2380, o17x2513, o17x2514, o17x2402,
   o17x2515, o17x2516, o17x2517, o17x2518, o17x2519, o17x2520, o17x2521, o17x2424, o17x2522,
   o17x2523, o17x2415, o17x2524, o17x2358, o17x2389, o17x2525, o17x2526, o17x2361, o17x2527,
   o17x2528, o17x2529, o17x2530, o17x2531, o17x2391, o17x2410, o17x2532, o17x2448] q17x3f0_part_0058
    q17x3f0_part_0059 q17x3f0_part_0064 q17x3f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0067 : Tree := (.leaf [o17x2377, o17x2557,
   o17x2437, o17x2344, o17x2383, o17x2521, o17x2389, o17x2410])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0068 : Tree := (.leaf [o17x2543,
   o17x2486])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0069 : Tree := (.leaf [o17x2543,o17x2486])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0070 : Tree := (.leaf [o17x2543,o17x2486])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0071 : Tree := (.leaf [o17x2358,o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0072 : Tree := (.split [o17x2557, o17x2558, o17x2434,
    o17x2344, o17x2484, o17x2381, o17x2473] q17x3f0_part_0068 q17x3f0_part_0069 q17x3f0_part_0070
    q17x3f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0073 : Tree := (.leaf [o17x2515])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0074 : Tree := (.leaf [o17x2558,o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0075 : Tree := (.leaf [o17x2558,o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0076 : Tree := (.leaf [o17x2557])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0077 : Tree := (.split
    [o17x2543,o17x2486,o17x2434,o17x2484,o17x2559,o17x2560] q17x3f0_part_0073 q17x3f0_part_0074
    q17x3f0_part_0075 q17x3f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0078 : Tree := (.leaf [o17x2437, o17x2521])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0079 : Tree := (.leaf [o17x2473])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0080 : Tree := (.leaf [o17x2521])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0081 : Tree := (.leaf [o17x2437])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0082 : Tree := (.split [o17x2377, o17x2557, o17x2558,
    o17x2344, o17x2383, o17x2358, o17x2389, o17x2362,
   o17x2562] q17x3f0_part_0078 q17x3f0_part_0079 q17x3f0_part_0080 q17x3f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0083 : Tree := (.split [o17x2485, o17x2544, o17x2545,
    o17x2447, o17x2435, o17x2345, o17x2438, o17x2346,
   o17x2347, o17x2546, o17x2547, o17x2548, o17x2516, o17x2470, o17x2349, o17x2517, o17x2549,
   o17x2519, o17x2550, o17x2551, o17x2424, o17x2523, o17x2552, o17x2351, o17x2537, o17x2463,
   o17x2553, o17x2524, o17x2554, o17x2450, o17x2480, o17x2361, o17x2529, o17x2482, o17x2391,
   o17x2555, o17x2366, o17x2556, o17x2371, o17x2448, o17x2374] q17x3f0_part_0067 q17x3f0_part_0072
    q17x3f0_part_0077 q17x3f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0084 : Tree := (.leaf [o17x2391])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0085 : Tree := (.leaf [o17x2391])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0087 : Tree := (.leaf [o17x2391])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0088 : Tree := (.split [o17x2437, o17x2400,
   o17x2568, o17x2539] q17x3f0_part_0084 q17x3f0_part_0085 q17x3f0_part_0086 q17x3f0_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0089 : Tree := (.leaf [o17x2568])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0090 : Tree := (.leaf [o17x2434,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0091 : Tree := (.leaf [o17x2434,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0092 : Tree := (.leaf [o17x2434])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0093 : Tree := (.split [o17x2569,o17x2548,o17x2550,o17x2570]
    q17x3f0_part_0089 q17x3f0_part_0090 q17x3f0_part_0091 q17x3f0_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0095 : Tree := (.leaf [o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0096 : Tree := (.leaf [o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0098 : Tree := (.split [o17x2437,o17x2400,o17x2568,o17x2391]
    q17x3f0_part_0094 q17x3f0_part_0095 q17x3f0_part_0096 q17x3f0_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0102 : Tree := (.leaf [o17x2557])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0103 : Tree := (.split [o17x2437,o17x2400,o17x2568,o17x2391]
    q17x3f0_part_0099 q17x3f0_part_0100 q17x3f0_part_0101 q17x3f0_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0104 : Tree := (.split [o17x2485, o17x2543, o17x2544,
    o17x2545, o17x2447, o17x2533, o17x2345, o17x2438,
   o17x2380, o17x2535, o17x2513, o17x2563, o17x2547, o17x2402, o17x2515, o17x2516, o17x2564,
   o17x2470, o17x2349, o17x2517, o17x2549, o17x2519, o17x2521, o17x2424, o17x2351, o17x2537,
   o17x2553, o17x2524, o17x2565, o17x2566, o17x2554, o17x2480, o17x2529, o17x2482, o17x2531,
   o17x2366, o17x2406, o17x2410, o17x2448, o17x2567, o17x2540] q17x3f0_part_0088 q17x3f0_part_0093
    q17x3f0_part_0098 q17x3f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0105 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0106 : Tree := (.leaf [o17x2485, o17x2568, o17x2514,
    o17x2417])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0107 : Tree := (.leaf [o17x2435,o17x2378,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0108 : Tree := (.leaf
    [o17x2485,o17x2435,o17x2568,o17x2463,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0109 : Tree := (.leaf [o17x2378,o17x2417])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0110 : Tree := (.split [o17x2342, o17x2345, o17x2438,
    o17x2346, o17x2347, o17x2381, o17x2517, o17x2351,
   o17x2352, o17x2353, o17x2481, o17x2441, o17x2366, o17x2578, o17x2448, o17x2579] q17x3f0_part_0106
    q17x3f0_part_0107 q17x3f0_part_0108 q17x3f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0111 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0112 : Tree := (.leaf [o17x2435,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0113 : Tree := (.leaf [o17x2435,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0114 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0115 : Tree := (.split [o17x2485, o17x2345, o17x2438,
    o17x2346, o17x2347, o17x2513, o17x2568, o17x2514,
   o17x2515, o17x2517, o17x2523, o17x2351, o17x2417, o17x2578, o17x2448] q17x3f0_part_0111
    q17x3f0_part_0112 q17x3f0_part_0113 q17x3f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0116 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0117 : Tree := (.split [o17x2377, o17x2557, o17x2545,
    o17x2437, o17x2344, o17x2400, o17x2572, o17x2383,
   o17x2573, o17x2519, o17x2521, o17x2424, o17x2385, o17x2358, o17x2554, o17x2389, o17x2361,
   o17x2530, o17x2391, o17x2365, o17x2406, o17x2407, o17x2371, o17x2410, o17x2574, o17x2575,
   o17x2576, o17x2577, o17x2376, o17x2395] q17x3f0_part_0105 q17x3f0_part_0110 q17x3f0_part_0115
    q17x3f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0118 : Tree := (.split [o17x2446, o17x2487, o17x2488,
    o17x2479, o17x2401, o17x2379, o17x2489, o17x2423,
   o17x2490, o17x2491, o17x2405, o17x2492, o17x2493, o17x2359, o17x2494, o17x2495, o17x2387,
   o17x2496, o17x2497, o17x2498, o17x2477, o17x2499, o17x2500, o17x2501, o17x2502, o17x2430,
   o17x2466, o17x2503, o17x2504, o17x2505, o17x2506, o17x2369, o17x2452, o17x2393, o17x2507,
   o17x2508, o17x2408, o17x2509, o17x2443, o17x2411, o17x2510, o17x2511] q17x3f0_part_0066
    q17x3f0_part_0083 q17x3f0_part_0104 q17x3f0_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0119 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0120 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0121 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0122 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0123 : Tree := (.split [o17x2396, o17x2342, o17x2398,
    o17x2378, o17x2580, o17x2380, o17x2581, o17x2582,
   o17x2583, o17x2402, o17x2403, o17x2584, o17x2585, o17x2573, o17x2404, o17x2426, o17x2586,
   o17x2587, o17x2588, o17x2428, o17x2392, o17x2589, o17x2590, o17x2449, o17x2591, o17x2373,
   o17x2394, o17x2375] q17x3f0_part_0119 q17x3f0_part_0120 q17x3f0_part_0121 q17x3f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x3f0_part_0124 : Tree := (.split [] q17x3f0_part_0000 q17x3f0_part_0057
    q17x3f0_part_0118 q17x3f0_part_0123)

/-- Generated certificate tree. -/
noncomputable def q17x3f0 : Tree := q17x3f0_part_0124
theorem okq17x3f0 : (covered 17 dirs17 (1, 2, 4) (1, 0, 0) (0, 1, 1) q17x3f0 |||
  (sunMask% [
      "8z16/2z19/1z69/8z43/4z437/8z63/2401000100002008000000008z14/2z236/10004z141/8z",
      "81/98z26/401z43/40020000411000000011z11/8z19/4z10/2z376/2z62/4001z139/2z217/8z",
      "127/404z16/12z14/2z50/48z22/1z115/284z217/2z37/2z12/884z10/2z11/8z75/1z54/1z79",
      "/100002008000000008z51/8z196/4z185/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
