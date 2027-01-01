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


/-- Subdivision tree `q23x2f1` for the tripleq23x2face1 case. -/
noncomputable def q23x2f1_part_0000 : Tree := (.leaf [o23x1963, o23x1922, o23x1972])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0001 : Tree := (.leaf
    [o23x1972,o23x2433,o23x2434,o23x2435,o23x2436])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0002 : Tree := (.leaf [o23x1963,o23x1922])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0003 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0004 : Tree := (.leaf [o23x2029])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0005 : Tree := (.leaf [o23x1963,o23x1922])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0006 : Tree := (.split [o23x1972,o23x2437] q23x2f1_part_0002
    q23x2f1_part_0003 q23x2f1_part_0004 q23x2f1_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0007 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0008 : Tree := (.split [o23x1997, o23x2409, o23x2410,
    o23x2411, o23x2412, o23x2073, o23x2413, o23x2414,
    o23x2415, o23x2416, o23x2417, o23x2418, o23x2419, o23x2002, o23x2420, o23x2421, o23x2422,
    o23x2356, o23x2423, o23x2424, o23x2060, o23x2264, o23x2425, o23x2426, o23x2427, o23x2428,
    o23x2429, o23x2430, o23x2431, o23x2432] q23x2f1_part_0000 q23x2f1_part_0001 q23x2f1_part_0006
    q23x2f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0009 : Tree := (.leaf [o23x2433, o23x2420, o23x2060,
   o23x2467])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0010 : Tree := (.leaf
    [o23x2433,o23x2468,o23x2469,o23x2470,o23x2471])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0011 : Tree := (.leaf
    [o23x2468,o23x2469,o23x2472,o23x2471,o23x2473])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0012 : Tree := (.leaf [o23x2433,o23x2469,o23x2470,o23x2471])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0013 : Tree := (.split [o23x2410,
   o23x2412, o23x2280, o23x2073, o23x2413, o23x2415, o23x2462, o23x2463, o23x2314, o23x2427,
   o23x2464, o23x2465, o23x2436, o23x2431, o23x2466] q23x2f1_part_0009 q23x2f1_part_0010
    q23x2f1_part_0011 q23x2f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0014 : Tree := (.leaf [o23x2410, o23x2073, o23x2431])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0015 : Tree := (.leaf [o23x2487,o23x2410,o23x2203,o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0016 : Tree := (.leaf [o23x2487,o23x2410,o23x2431])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0017 : Tree := (.leaf [o23x2489,o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0018 : Tree := (.split [o23x2412, o23x2280, o23x2474,
    o23x2475, o23x2476, o23x2477, o23x2478, o23x2468,
   o23x2479, o23x2480, o23x2481, o23x2482, o23x2483, o23x2484, o23x2485, o23x2486, o23x2469,
   o23x2471, o23x2473] q23x2f1_part_0014 q23x2f1_part_0015 q23x2f1_part_0016 q23x2f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0019 : Tree := (.leaf [o23x2491, o23x2465])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0020 : Tree := (.leaf [o23x2487,o23x2482,o23x2491])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0021 : Tree := (.leaf [o23x2487,o23x2482,o23x2491])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0022 : Tree := (.leaf
    [o23x2412,o23x2479,o23x2481,o23x2482,o23x2491])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0023 : Tree := (.split [o23x2410, o23x2280, o23x2073,
    o23x2474, o23x2413, o23x2415, o23x2478, o23x2468,
   o23x2480, o23x2463, o23x2484, o23x2427, o23x2486, o23x2469, o23x2490, o23x2431, o23x2471,
   o23x2473] q23x2f1_part_0019 q23x2f1_part_0020 q23x2f1_part_0021 q23x2f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0024 : Tree := (.leaf [o23x2415, o23x2465, o23x2489])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0025 : Tree := (.leaf
    [o23x2475,o23x2477,o23x2468,o23x2479,o23x2482,o23x2484,o23x2489,o23x2485,o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0026 : Tree := (.leaf
    [o23x2415,o23x2468,o23x2463,o23x2484,o23x2465,o23x2489])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0027 : Tree := (.leaf
    [o23x2332,o23x2415,o23x2477,o23x2479,o23x2482,o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0028 : Tree := (.split [o23x2412, o23x2280, o23x2073,
    o23x2492, o23x2476, o23x2433, o23x2478, o23x2481,
   o23x2493, o23x2427, o23x2494, o23x2469, o23x2495, o23x2436, o23x2470, o23x2471, o23x2466]
    q23x2f1_part_0024 q23x2f1_part_0025 q23x2f1_part_0026 q23x2f1_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0029 : Tree := (.split [o23x1997, o23x2411, o23x2438,
    o23x2439, o23x2414, o23x2440, o23x2441, o23x2442,
   o23x2418, o23x2434, o23x2419, o23x2443, o23x2444, o23x2445, o23x2446, o23x2421, o23x2447,
   o23x2424, o23x2448, o23x2426, o23x2449, o23x2450, o23x2451, o23x2452, o23x2453, o23x2454,
   o23x2455, o23x2456, o23x2457, o23x2458, o23x2459, o23x2460, o23x2461] q23x2f1_part_0013
    q23x2f1_part_0018 q23x2f1_part_0023 q23x2f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0030 : Tree := (.leaf [o23x2504])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0032 : Tree := (.leaf [o23x2504])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0033 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0034 : Tree := (.split [o23x2029, o23x2409,
   o23x2421, o23x2422, o23x2060, o23x2503] q23x2f1_part_0030 q23x2f1_part_0031 q23x2f1_part_0032
    q23x2f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0035 : Tree := (.leaf [o23x2029, o23x2409, o23x2464,
    o23x2503])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0036 : Tree := (.leaf [o23x2441,o23x2434,o23x2469])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0037 : Tree := (.leaf [o23x2029,o23x2409,o23x2508,o23x2503])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0038 : Tree := (.leaf [o23x2441,o23x2434,o23x2465,o23x2469])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0039 : Tree := (.split [o23x2439, o23x2468, o23x2480,
    o23x2505, o23x2506, o23x2421, o23x2060, o23x2449,
   o23x2507, o23x2486, o23x2456] q23x2f1_part_0035 q23x2f1_part_0036 q23x2f1_part_0037
    q23x2f1_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0040 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0041 : Tree := (.leaf [o23x2508])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0042 : Tree := (.leaf [o23x2508])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0043 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0044 : Tree := (.split
    [o23x2029,o23x2409,o23x2060,o23x2504,o23x2507,o23x2503] q23x2f1_part_0040 q23x2f1_part_0041
    q23x2f1_part_0042 q23x2f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0045 : Tree := (.leaf [o23x2409, o23x2412, o23x1972,
    o23x2510, o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0046 : Tree := (.leaf
    [o23x2412,o23x2439,o23x2441,o23x2468,o23x2507])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0047 : Tree := (.leaf
    [o23x2409,o23x2439,o23x2468,o23x2505,o23x2507,o23x2503])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0048 : Tree := (.leaf [o23x2412,o23x2439,o23x2433,o23x2436])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0049 : Tree := (.split [o23x2434, o23x2420, o23x2314,
    o23x2421, o23x2060, o23x2264, o23x2449, o23x2509,
   o23x2464, o23x2043, o23x2456] q23x2f1_part_0045 q23x2f1_part_0046 q23x2f1_part_0047
    q23x2f1_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0050 : Tree := (.split [o23x1997, o23x2410, o23x2411,
    o23x2280, o23x2073, o23x2474, o23x2413, o23x2414,
   o23x2496, o23x2415, o23x2497, o23x2442, o23x2418, o23x2419, o23x2444, o23x2463, o23x2445,
   o23x2448, o23x2426, o23x2450, o23x2427, o23x2491, o23x2453, o23x2490, o23x2498, o23x2499,
   o23x2500, o23x2501, o23x2467, o23x2472, o23x2431, o23x2502] q23x2f1_part_0034 q23x2f1_part_0039
    q23x2f1_part_0044 q23x2f1_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0051 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0052 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0053 : Tree := (.leaf
    [o23x2438,o23x2476,o23x2481,o23x2519,o23x2469,o23x2488,o23x2520])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0054 : Tree := (.leaf
    [o23x2438,o23x2417,o23x2478,o23x2481,o23x2314,o23x2427,o23x2469,o23x2520])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0055 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0056 : Tree := (.split [o23x2439, o23x2332, o23x2440,
    o23x2441, o23x2479, o23x2419, o23x2516, o23x2446,
   o23x2493, o23x2517, o23x2518, o23x2471] q23x2f1_part_0052 q23x2f1_part_0053 q23x2f1_part_0054
    q23x2f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0057 : Tree := (.leaf [o23x1963, o23x2522, o23x1972,
   o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0058 : Tree := (.leaf [o23x2439,o23x2441,o23x2523,o23x2471])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0059 : Tree := (.leaf
    [o23x2524,o23x2413,o23x1972,o23x2060,o23x2430,o23x2431])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0060 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0061 : Tree := (.split [o23x2410, o23x2417, o23x2419,
    o23x2420, o23x2463, o23x2314, o23x2446, o23x2426,
   o23x2450, o23x2509, o23x2427, o23x2521, o23x2520] q23x2f1_part_0057 q23x2f1_part_0058
    q23x2f1_part_0059 q23x2f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0062 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0063 : Tree := (.split [o23x1997, o23x2411, o23x2412,
    o23x2073, o23x2414, o23x2415, o23x2416, o23x2442,
   o23x2433, o23x2418, o23x2434, o23x2002, o23x2435, o23x2443, o23x2356, o23x2423, o23x2424,
   o23x2448, o23x2425, o23x2511, o23x2512, o23x2449, o23x2451, o23x2464, o23x2494, o23x2513,
   o23x2428, o23x2490, o23x2495, o23x2436, o23x2514, o23x2470, o23x2456, o23x2466, o23x2515]
    q23x2f1_part_0051 q23x2f1_part_0056 q23x2f1_part_0061 q23x2f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0064 : Tree := (.split [o23x2358, o23x2359, o23x2360,
    o23x2361, o23x2362, o23x2363, o23x2364,
    o23x2365, o23x2366, o23x2367, o23x2368, o23x2369, o23x2370, o23x2371, o23x2372, o23x2373,
    o23x2374, o23x2375, o23x2376, o23x2377, o23x2378, o23x2379, o23x2380, o23x2381, o23x2382,
    o23x2383, o23x2384, o23x2385, o23x2386, o23x2387, o23x2388, o23x2389, o23x2390, o23x2391,
    o23x2392, o23x2393, o23x2394, o23x2395, o23x2072, o23x2396, o23x2397, o23x2398, o23x2399,
    o23x2400, o23x2401, o23x2402, o23x2403, o23x2404, o23x2405, o23x2406, o23x2407, o23x2408]
    q23x2f1_part_0008 q23x2f1_part_0029 q23x2f1_part_0050 q23x2f1_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0065 : Tree := (.leaf [o23x2412, o23x2280, o23x2374,
    o23x2378])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0066 : Tree := (.leaf [o23x2201])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0067 : Tree := (.leaf [o23x2201,o23x2280,o23x2374])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0068 : Tree := (.leaf [o23x2213,o23x2562])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0069 : Tree := (.split [o23x2556,
   o23x2557, o23x2442, o23x2434, o23x2443, o23x2558, o23x2446, o23x2421, o23x2447, o23x2559,
   o23x2560, o23x2561, o23x2498, o23x2470] q23x2f1_part_0065 q23x2f1_part_0066 q23x2f1_part_0067
    q23x2f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0070 : Tree := (.leaf [o23x2557, o23x2559, o23x2568])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0071 : Tree := (.leaf
    [o23x2569,o23x2570,o23x2571,o23x2572,o23x2573])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0072 : Tree := (.leaf
    [o23x2569,o23x2570,o23x2572,o23x2574,o23x2568])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0073 : Tree := (.leaf [o23x2213,o23x2571,o23x2557])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0074 : Tree := (.split [o23x2201, o23x2181, o23x2304,
    o23x2433, o23x2446, o23x2447, o23x2563, o23x2564,
   o23x2565, o23x2566, o23x2399, o23x2470, o23x2567] q23x2f1_part_0070 q23x2f1_part_0071
    q23x2f1_part_0072 q23x2f1_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0075 : Tree := (.leaf [o23x2556, o23x2365, o23x2557,
    o23x2374])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0076 : Tree := (.leaf [o23x2569,o23x2563,o23x2575])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0077 : Tree := (.leaf [o23x2569,o23x2365,o23x2563])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0078 : Tree := (.leaf [o23x2556,o23x2557,o23x2563,o23x2470])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0079 : Tree := (.split [o23x2201, o23x2280, o23x2181,
    o23x2442, o23x2304, o23x2433, o23x2574, o23x2446,
   o23x2447, o23x2559, o23x2568] q23x2f1_part_0075 q23x2f1_part_0076 q23x2f1_part_0077
    q23x2f1_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0080 : Tree := (.leaf [o23x2558])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0082 : Tree := (.leaf [o23x2578])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0083 : Tree := (.leaf [o23x2558])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0084 : Tree := (.split [o23x2213, o23x2181, o23x2557,
    o23x2433, o23x2562, o23x2576, o23x2470, o23x2577] q23x2f1_part_0080 q23x2f1_part_0081
    q23x2f1_part_0082 q23x2f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0085 : Tree := (.split [o23x2410, o23x2359, o23x2474,
   o23x2439, o23x2360, o23x2547, o23x2362, o23x2414, o23x2366, o23x2440, o23x2477, o23x2548,
   o23x2419, o23x2239, o23x2481, o23x2516, o23x2375, o23x2549, o23x2550, o23x2379, o23x2449,
   o23x2551, o23x2469, o23x2552, o23x2553, o23x2554, o23x2555, o23x2457] q23x2f1_part_0069
    q23x2f1_part_0074 q23x2f1_part_0079 q23x2f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0086 : Tree := (.leaf [o23x2304, o23x2419, o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0087 : Tree := (.leaf [o23x2141,o23x2174])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0088 : Tree := (.leaf [o23x2569,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0089 : Tree := (.leaf [o23x2213,o23x2174,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0090 : Tree := (.split [o23x2410, o23x2474, o23x2360,
    o23x2548, o23x2550,
   o23x2449] q23x2f1_part_0086 q23x2f1_part_0087 q23x2f1_part_0088 q23x2f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0091 : Tree := (.leaf
    [o23x2410,o23x2174,o23x2474,o23x2550,o23x2588])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0092 : Tree := (.leaf [o23x2174,o23x2351,o23x2301,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0093 : Tree := (.leaf [o23x2410,o23x2474,o23x2351,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0094 : Tree := (.leaf [o23x2174,o23x2550])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0095 : Tree := (.split [o23x2141,o23x2511] q23x2f1_part_0091
    q23x2f1_part_0092 q23x2f1_part_0093 q23x2f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0096 : Tree := (.leaf [o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0097 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0098 : Tree := (.leaf [o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0100 : Tree := (.split
    [o23x2410,o23x2569,o23x2360,o23x2304,o23x2449] q23x2f1_part_0096 q23x2f1_part_0097
    q23x2f1_part_0098 q23x2f1_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0101 : Tree := (.leaf [o23x2410,o23x2548,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0103 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0104 : Tree := (.leaf [o23x2548,o23x2554])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0105 : Tree := (.split
    [o23x2141,o23x2174,o23x2360,o23x2511,o23x2550] q23x2f1_part_0101 q23x2f1_part_0102
    q23x2f1_part_0103 q23x2f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0106 : Tree := (.split [o23x2201, o23x2240, o23x2570,
    o23x2579, o23x2571, o23x2580, o23x2181, o23x2148,
   o23x2362, o23x2581, o23x2183, o23x2162, o23x2206, o23x2582, o23x2165, o23x2340, o23x2433,
   o23x2583, o23x2563, o23x2168, o23x2493, o23x2564, o23x2584, o23x2585, o23x2573, o23x2565,
   o23x2586, o23x2587, o23x2555] q23x2f1_part_0090 q23x2f1_part_0095 q23x2f1_part_0100
    q23x2f1_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0107 : Tree := (.leaf [o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0108 : Tree := (.leaf [o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0110 : Tree := (.leaf [o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0111 : Tree := (.split [o23x2439, o23x2365,
   o23x2450, o23x2551, o23x2588, o23x2555] q23x2f1_part_0107 q23x2f1_part_0108 q23x2f1_part_0109
    q23x2f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0112 : Tree := (.leaf [o23x2571,o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0113 : Tree := (.leaf [o23x2571,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0114 : Tree := (.leaf [o23x2592,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0115 : Tree := (.leaf [o23x2571,o23x2548])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0116 : Tree := (.split
    [o23x2148,o23x2583,o23x2551,o23x2588,o23x2555] q23x2f1_part_0112 q23x2f1_part_0113
    q23x2f1_part_0114 q23x2f1_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0117 : Tree := (.leaf [o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0118 : Tree := (.leaf [o23x2592,o23x2589,o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0119 : Tree := (.leaf [o23x2592,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0120 : Tree := (.leaf [o23x2551,o23x2555])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0121 : Tree := (.split [o23x2439,o23x2365,o23x2568,o23x2588]
    q23x2f1_part_0117 q23x2f1_part_0118 q23x2f1_part_0119 q23x2f1_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0122 : Tree := (.leaf [o23x2571])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0123 : Tree := (.leaf [o23x2571,o23x2573])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0124 : Tree := (.leaf [o23x2571,o23x2588])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0125 : Tree := (.leaf [o23x2571,o23x2573])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0126 : Tree := (.split
    [o23x2439,o23x2148,o23x2548,o23x2568,o23x2586,o23x2555] q23x2f1_part_0122 q23x2f1_part_0123
    q23x2f1_part_0124 q23x2f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0127 : Tree := (.split [o23x2201, o23x2410, o23x2569,
    o23x2590, o23x2181, o23x2474, o23x2360, o23x2362,
   o23x2581, o23x2582, o23x2591, o23x2304, o23x2468, o23x2574, o23x2447, o23x2563, o23x2564,
   o23x2575, o23x2449, o23x2565, o23x2469, o23x2566, o23x2457] q23x2f1_part_0111 q23x2f1_part_0116
    q23x2f1_part_0121 q23x2f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0128 : Tree := (.leaf [o23x2474])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0129 : Tree := (.leaf [o23x2183])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0130 : Tree := (.leaf [o23x2474])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0131 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0132 : Tree := (.split [o23x2141, o23x2410, o23x2181,
    o23x2597, o23x2362, o23x2562, o23x2449] q23x2f1_part_0128 q23x2f1_part_0129 q23x2f1_part_0130
    q23x2f1_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0133 : Tree := (.leaf
    [o23x2410,o23x2332,o23x2142,o23x2362,o23x2231])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0134 : Tree := (.leaf [o23x2148,o23x2597,o23x2362,o23x2598])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0135 : Tree := (.leaf [o23x2410,o23x2148,o23x2597,o23x2362])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0136 : Tree := (.leaf
    [o23x2332,o23x2142,o23x2597,o23x2231,o23x2598])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0137 : Tree := (.split [o23x2141,o23x2181,o23x2183]
    q23x2f1_part_0133 q23x2f1_part_0134 q23x2f1_part_0135 q23x2f1_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0140 : Tree := (.leaf [o23x2584])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0142 : Tree := (.split [o23x2410, o23x2571, o23x2181,
    o23x2597, o23x2362, o23x2183, o23x2516, o23x2563,
   o23x2564, o23x2449, o23x2565] q23x2f1_part_0138 q23x2f1_part_0139 q23x2f1_part_0140
    q23x2f1_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0143 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0144 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0145 : Tree := (.leaf [o23x2410,o23x2362])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0146 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0147 : Tree := (.split
    [o23x2141,o23x2332,o23x2597,o23x2183,o23x2599,o23x2516,o23x2231] q23x2f1_part_0143
    q23x2f1_part_0144 q23x2f1_part_0145 q23x2f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0148 : Tree := (.split [o23x2213, o23x2201, o23x2240,
    o23x2580, o23x2360, o23x2547, o23x2593, o23x2581,
   o23x2433, o23x2548, o23x2419, o23x2594, o23x2583, o23x2375, o23x2511, o23x2493, o23x2550,
   o23x2595, o23x2596, o23x2573, o23x2586, o23x2576, o23x2470, o23x2553, o23x2554, o23x2555,
   o23x2577] q23x2f1_part_0132 q23x2f1_part_0137 q23x2f1_part_0142 q23x2f1_part_0147)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0149 : Tree := (.split [o23x2487, o23x2411, o23x2525,
    o23x2526, o23x2203, o23x2508, o23x2527, o23x2475,
   o23x2476, o23x2497, o23x2479, o23x2528, o23x2529, o23x2435, o23x2480, o23x2373, o23x2530,
   o23x2463, o23x2506, o23x2483, o23x2531, o23x2532, o23x2533, o23x2534, o23x2535, o23x2536,
   o23x2537, o23x2383, o23x2538, o23x2451, o23x2539, o23x2540, o23x2486, o23x2541, o23x2488,
   o23x2542, o23x2543, o23x2544, o23x2545, o23x2546] q23x2f1_part_0085 q23x2f1_part_0106
    q23x2f1_part_0127 q23x2f1_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0150 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0151 : Tree := (.leaf [o23x2487,o23x2441])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0152 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0153 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0154 : Tree := (.split [o23x2029, o23x2073,
   o23x2368, o23x2305, o23x2300, o23x2374, o23x2616] q23x2f1_part_0150 q23x2f1_part_0151
    q23x2f1_part_0152 q23x2f1_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0156 : Tree := (.leaf [o23x2619])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0159 : Tree := (.split [o23x2487, o23x2617, o23x2273,
    o23x2441, o23x2368, o23x2305, o23x2618, o23x2374,
   o23x2503, o23x2588, o23x2457] q23x2f1_part_0155 q23x2f1_part_0156 q23x2f1_part_0157
    q23x2f1_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0160 : Tree := (.leaf
    [o23x2073,o23x2258,o23x2368,o23x2300,o23x2620])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0161 : Tree := (.leaf [o23x2487,o23x2068,o23x2441,o23x2368])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0162 : Tree := (.leaf [o23x2068,o23x2441,o23x2368,o23x2620])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0163 : Tree := (.leaf
    [o23x2487,o23x2073,o23x2258,o23x2441,o23x2300])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0164 : Tree := (.split [o23x2029,o23x2273,o23x2305]
    q23x2f1_part_0160 q23x2f1_part_0161 q23x2f1_part_0162 q23x2f1_part_0163)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0165 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0166 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0167 : Tree := (.leaf [o23x2305])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0168 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0169 : Tree := (.split
    [o23x2029,o23x2487,o23x2273,o23x2364,o23x2441,o23x2368,o23x2457] q23x2f1_part_0165
    q23x2f1_part_0166 q23x2f1_part_0167 q23x2f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0170 : Tree := (.split [o23x1997, o23x2297, o23x2272,
   o23x2439, o23x2413, o23x2365, o23x2367, o23x2415, o23x2442, o23x2612, o23x2419, o23x2613,
   o23x2505, o23x2375, o23x2376, o23x2448, o23x2426, o23x2450, o23x2388, o23x2427, o23x2390,
   o23x2491, o23x2498, o23x2501, o23x2614, o23x2615, o23x2403] q23x2f1_part_0154 q23x2f1_part_0159
    q23x2f1_part_0164 q23x2f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0171 : Tree := (.leaf [o23x2617, o23x2615])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0172 : Tree := (.leaf [o23x2617,o23x2565])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0173 : Tree := (.leaf [o23x2617,o23x2565])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0174 : Tree := (.leaf [o23x2617])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0175 : Tree := (.split [o23x2068, o23x2360,
   o23x2367, o23x2450, o23x2541, o23x2614] q23x2f1_part_0171 q23x2f1_part_0172 q23x2f1_part_0173
    q23x2f1_part_0174)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0176 : Tree := (.leaf [o23x2450,o23x2401])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0177 : Tree := (.leaf [o23x2592,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0178 : Tree := (.leaf [o23x2450,o23x2592,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0179 : Tree := (.leaf [o23x2450])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0180 : Tree := (.split [o23x2181,o23x2360,o23x2433,o23x2565]
    q23x2f1_part_0176 q23x2f1_part_0177 q23x2f1_part_0178 q23x2f1_part_0179)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0181 : Tree := (.leaf [o23x2617,o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0182 : Tree := (.leaf [o23x2592,o23x2589])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0183 : Tree := (.leaf [o23x2617,o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0184 : Tree := (.leaf [o23x2617,o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0185 : Tree := (.split
    [o23x2068,o23x2613,o23x2450,o23x2565,o23x2401] q23x2f1_part_0181 q23x2f1_part_0182
    q23x2f1_part_0183 q23x2f1_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0186 : Tree := (.leaf [o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0188 : Tree := (.leaf [o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0189 : Tree := (.leaf [o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0190 : Tree := (.split
    [o23x2360,o23x2433,o23x2450,o23x2565,o23x2401,o23x2555] q23x2f1_part_0186 q23x2f1_part_0187
    q23x2f1_part_0188 q23x2f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0191 : Tree := (.split [o23x2297, o23x2487, o23x2569,
    o23x2590, o23x2439, o23x2526, o23x2273, o23x2621,
   o23x2230, o23x2622, o23x2527, o23x2475, o23x2441, o23x2612, o23x2529, o23x2618, o23x2532,
   o23x2379, o23x2449, o23x2623, o23x2503, o23x2588, o23x2457] q23x2f1_part_0175 q23x2f1_part_0180
    q23x2f1_part_0185 q23x2f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0192 : Tree := (.leaf [o23x2367, o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0193 : Tree := (.leaf [o23x2487])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0195 : Tree := (.leaf [o23x2487,o23x2367,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0196 : Tree := (.split [o23x2029, o23x2439, o23x1967,
    o23x2448, o23x2498] q23x2f1_part_0192 q23x2f1_part_0193 q23x2f1_part_0194 q23x2f1_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0198 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0199 : Tree := (.leaf [o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0200 : Tree := (.leaf [o23x2367])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0201 : Tree := (.split
    [o23x2487,o23x2590,o23x2439,o23x2230,o23x2457] q23x2f1_part_0197 q23x2f1_part_0198
    q23x2f1_part_0199 q23x2f1_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0202 : Tree := (.leaf [o23x1967,o23x2498])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0203 : Tree := (.leaf [o23x2487,o23x2526,o23x1981,o23x2592])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0204 : Tree := (.leaf [o23x1967,o23x1981,o23x2592,o23x2176])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0205 : Tree := (.leaf
    [o23x2487,o23x2526,o23x1967,o23x2565,o23x2498])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0206 : Tree := (.split [o23x2029,o23x2448] q23x2f1_part_0202
    q23x2f1_part_0203 q23x2f1_part_0204 q23x2f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0207 : Tree := (.leaf [o23x1997,
   o23x1967, o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0208 : Tree := (.leaf [o23x2590,o23x2230])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0209 : Tree := (.leaf [o23x2029,o23x1967])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0210 : Tree := (.leaf [o23x2230,o23x2375,o23x2388])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0211 : Tree := (.split [o23x2487, o23x2439, o23x2526,
    o23x2367, o23x2379, o23x2498, o23x2457] q23x2f1_part_0207 q23x2f1_part_0208 q23x2f1_part_0209
    q23x2f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0212 : Tree := (.split [o23x2297, o23x2624, o23x2625,
    o23x2617, o23x2272, o23x2068, o23x2413, o23x2273,
   o23x2274, o23x2622, o23x2318, o23x2069, o23x2365, o23x2441, o23x2232, o23x2305, o23x2612,
   o23x2618, o23x2613, o23x2376, o23x2294, o23x2450, o23x2389, o23x2626, o23x2619, o23x2503,
   o23x2614, o23x2588, o23x2615] q23x2f1_part_0196 q23x2f1_part_0201 q23x2f1_part_0206
    q23x2f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0213 : Tree := (.leaf [o23x2421])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0214 : Tree := (.leaf [o23x2628])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0216 : Tree := (.leaf [o23x2421])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0217 : Tree := (.split [o23x1997, o23x2273, o23x2364,
    o23x2365, o23x2418, o23x2426,
   o23x2390, o23x2491] q23x2f1_part_0213 q23x2f1_part_0214 q23x2f1_part_0215 q23x2f1_part_0216)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0218 : Tree := (.leaf [o23x2477, o23x2418, o23x2618,
    o23x2390])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0219 : Tree := (.leaf [o23x2590,o23x2433,o23x2618])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0220 : Tree := (.leaf [o23x2590,o23x2618,o23x2623])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0221 : Tree := (.leaf [o23x2477,o23x2433,o23x2418,o23x2516])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0222 : Tree := (.split [o23x2201, o23x2203, o23x2273,
    o23x2547, o23x2230, o23x2527, o23x2365, o23x2528,
   o23x2529, o23x2481, o23x2549, o23x2541] q23x2f1_part_0218 q23x2f1_part_0219 q23x2f1_part_0220
    q23x2f1_part_0221)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0223 : Tree := (.leaf [o23x1997, o23x2617, o23x2418])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0224 : Tree := (.leaf
    [o23x2624,o23x2590,o23x2630,o23x2527,o23x2541])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0225 : Tree := (.leaf
    [o23x2624,o23x2617,o23x2590,o23x2630,o23x2615])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0226 : Tree := (.leaf [o23x2418,o23x2528,o23x2541])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0227 : Tree := (.split [o23x2297, o23x2273, o23x2230,
    o23x2365, o23x2529, o23x2618, o23x2481, o23x2532,
   o23x2629, o23x2628, o23x2390, o23x2503, o23x2588] q23x2f1_part_0223 q23x2f1_part_0224
    q23x2f1_part_0225 q23x2f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0228 : Tree := (.leaf [o23x1997, o23x2364])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0229 : Tree := (.leaf [o23x2201,o23x2203,o23x2516])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0230 : Tree := (.leaf [o23x2297])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0231 : Tree := (.leaf [o23x2358,o23x2203,o23x2516,o23x2488])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0232 : Tree := (.split [o23x2547, o23x2366, o23x2477,
    o23x2418, o23x2528, o23x2529, o23x2371, o23x2481,
   o23x2421, o23x2531, o23x2550, o23x2631, o23x2390, o23x2397] q23x2f1_part_0228 q23x2f1_part_0229
    q23x2f1_part_0230 q23x2f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0233 : Tree := (.split [o23x2487, o23x2411, o23x2439,
    o23x2526, o23x2360, o23x2363, o23x2556, o23x2367,
   o23x2441, o23x2442, o23x2434, o23x2479, o23x2419, o23x2268, o23x2374, o23x2446, o23x2375,
   o23x2627, o23x2379, o23x2449, o23x2450, o23x2388, o23x2427, o23x2469, o23x2398, o23x2498,
   o23x2401, o23x2457] q23x2f1_part_0217 q23x2f1_part_0222 q23x2f1_part_0227 q23x2f1_part_0232)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0234 : Tree := (.split [o23x2410, o23x2359, o23x2280,
    o23x2525, o23x2474, o23x2508, o23x2600, o23x2414,
   o23x2370, o23x2468, o23x2574, o23x2480, o23x2443, o23x2601, o23x2463, o23x2506, o23x2445,
   o23x2483, o23x2447, o23x2602, o23x2559, o23x2603, o23x2534, o23x2378, o23x2536, o23x2568,
   o23x2604, o23x2605, o23x2391, o23x2485, o23x2486, o23x2542, o23x2606, o23x2607, o23x2399,
   o23x2608, o23x2402, o23x2609, o23x2610, o23x2611] q23x2f1_part_0170 q23x2f1_part_0191
    q23x2f1_part_0212 q23x2f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0235 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0236 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0237 : Tree := (.leaf
    [o23x2651,o23x2580,o23x2350,o23x2151,o23x2652,o23x2653])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0238 : Tree := (.leaf [o23x2360,o23x2362,o23x2394,o23x2654])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0239 : Tree := (.leaf [o23x2001,o23x2409,o23x2350,o23x2151])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0240 : Tree := (.split [o23x2487, o23x2646, o23x2207,
    o23x2481, o23x2506, o23x2647, o23x2375, o23x2648,
   o23x2649, o23x2553, o23x2650, o23x2555] q23x2f1_part_0236 q23x2f1_part_0237 q23x2f1_part_0238
    q23x2f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0241 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0242 : Tree := (.leaf
    [o23x2656,o23x2492,o23x2646,o23x2207,o23x2446,o23x2648,o23x2379,o23x2553])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0243 : Tree := (.leaf
    [o23x2656,o23x2370,o23x2446,o23x2424,o23x2648,o23x2378,o23x2379])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0244 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0245 : Tree := (.split [o23x2073, o23x2360, o23x2362,
    o23x2363, o23x2414, o23x2481, o23x2374, o23x2375,
   o23x2376, o23x2655, o23x2394, o23x2405] q23x2f1_part_0241 q23x2f1_part_0242 q23x2f1_part_0243
    q23x2f1_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0246 : Tree := (.leaf [o23x2001,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0247 : Tree := (.split [o23x2213, o23x2358, o23x2359,
    o23x2332, o23x2547, o23x2640, o23x2593, o23x2365, o23x2366,
   o23x2557, o23x2479, o23x2002, o23x2531, o23x2602, o23x2356, o23x2423, o23x2448, o23x2641,
   o23x2511, o23x2519, o23x2512, o23x2377, o23x2642, o23x2643, o23x2380, o23x2384, o23x2644,
   o23x2390, o23x2494, o23x2392, o23x2645, o23x2402, o23x2457, o23x2466, o23x2406] q23x2f1_part_0235
    q23x2f1_part_0240 q23x2f1_part_0245 q23x2f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0248 : Tree := (.leaf [o23x2358, o23x2360, o23x2365,
    o23x2384])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0249 : Tree := (.leaf
    [o23x2522,o23x2360,o23x2475,o23x2594,o23x2564,o23x2665])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0250 : Tree := (.leaf
    [o23x2358,o23x2360,o23x2362,o23x2475,o23x2665])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0251 : Tree := (.leaf
    [o23x2522,o23x2358,o23x2666,o23x2350,o23x2665])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0252 : Tree := (.split [o23x2366, o23x2558,
   o23x2207, o23x2647, o23x2234, o23x2151, o23x2175, o23x2644, o23x2664, o23x2645, o23x2650]
    q23x2f1_part_0248 q23x2f1_part_0249 q23x2f1_part_0250 q23x2f1_part_0251)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0253 : Tree := (.leaf [o23x2668])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0254 : Tree := (.leaf [o23x2525])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0255 : Tree := (.leaf [o23x2525])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0256 : Tree := (.leaf [o23x2668])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0257 : Tree := (.split
    [o23x2522,o23x2141,o23x2151,o23x2564,o23x2667,o23x2665] q23x2f1_part_0253 q23x2f1_part_0254
    q23x2f1_part_0255 q23x2f1_part_0256)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0258 : Tree := (.leaf [o23x2362, o23x2366, o23x2379,
    o23x2664])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0259 : Tree := (.leaf [o23x2522,o23x2141,o23x2525,o23x2564])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0260 : Tree := (.leaf [o23x2362,o23x2366,o23x2379])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0261 : Tree := (.leaf [o23x2522,o23x2141,o23x2564,o23x2664])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0262 : Tree := (.split [o23x2360, o23x2475, o23x2558,
    o23x2463, o23x2483, o23x2594, o23x2151, o23x2536,
   o23x2644, o23x2457, o23x2665] q23x2f1_part_0258 q23x2f1_part_0259 q23x2f1_part_0260
    q23x2f1_part_0261)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0263 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0264 : Tree := (.leaf [o23x2667])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0266 : Tree := (.leaf [o23x2667])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0267 : Tree := (.split
    [o23x2522,o23x2141,o23x2668,o23x2558,o23x2151,o23x2564] q23x2f1_part_0263 q23x2f1_part_0264
    q23x2f1_part_0265 q23x2f1_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0268 : Tree := (.split [o23x2213, o23x2487, o23x2359,
    o23x2580, o23x2526, o23x2203, o23x2332, o23x2547,
   o23x2600, o23x2593, o23x2557, o23x2657, o23x2479, o23x2530, o23x2506, o23x2482, o23x2375,
   o23x2511, o23x2658, o23x2659, o23x2550, o23x2642, o23x2595, o23x2652, o23x2660, o23x2661,
   o23x2662, o23x2576, o23x2553, o23x2555, o23x2577, o23x2663] q23x2f1_part_0252 q23x2f1_part_0257
    q23x2f1_part_0262 q23x2f1_part_0267)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0269 : Tree := (.leaf [o23x2073,
   o23x2593, o23x2556, o23x2414, o23x2444, o23x2378])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0270 : Tree := (.leaf
    [o23x2593,o23x2475,o23x2506,o23x2664,o23x2455,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0271 : Tree := (.leaf
    [o23x2556,o23x2414,o23x2475,o23x2468,o23x2444,o23x2378,o23x2537,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0272 : Tree := (.leaf [o23x2593,o23x2664,o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0273 : Tree := (.split [o23x2358,
   o23x2203, o23x2332, o23x2492, o23x2365, o23x2370, o23x2478, o23x2446, o23x2376, o23x2377,
   o23x2379, o23x2384, o23x2390, o23x2391, o23x2494, o23x2394, o23x2553] q23x2f1_part_0269
    q23x2f1_part_0270 q23x2f1_part_0271 q23x2f1_part_0272)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0274 : Tree := (.leaf [o23x2358, o23x2414, o23x2444,
    o23x2446, o23x2576])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0275 : Tree := (.leaf [o23x2410,o23x2444,o23x2576])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0276 : Tree := (.leaf [o23x2410,o23x2444,o23x2576])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0277 : Tree := (.leaf [o23x2576,o23x2664])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0278 : Tree := (.split [o23x2487, o23x2580, o23x2526,
    o23x2203, o23x2332, o23x2593, o23x2492, o23x2475,
   o23x2506, o23x2483, o23x2642, o23x2379, o23x2536, o23x2652, o23x2394, o23x2672, o23x2553,
   o23x2455] q23x2f1_part_0274 q23x2f1_part_0275 q23x2f1_part_0276 q23x2f1_part_0277)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0279 : Tree := (.leaf [o23x2378, o23x2671])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0280 : Tree := (.leaf [o23x2487,o23x2410,o23x2652])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0281 : Tree := (.leaf [o23x2487,o23x2410,o23x2280,o23x2378])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0282 : Tree := (.leaf [o23x2487,o23x2332,o23x2652])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0283 : Tree := (.split [o23x2358, o23x2526, o23x2203,
    o23x2556, o23x2414, o23x2492, o23x2475, o23x2370,
   o23x2468, o23x2480, o23x2444, o23x2446, o23x2483, o23x2379, o23x2536, o23x2537, o23x2394,
   o23x2672] q23x2f1_part_0279 q23x2f1_part_0280 q23x2f1_part_0281 q23x2f1_part_0282)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0284 : Tree := (.leaf [o23x2365,
   o23x2379, o23x2390, o23x2394])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0285 : Tree := (.leaf
    [o23x2475,o23x2379,o23x2660,o23x2394,o23x2672])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0286 : Tree := (.leaf
    [o23x2475,o23x2365,o23x2379,o23x2390,o23x2394])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0287 : Tree := (.leaf [o23x2365,o23x2647,o23x2151,o23x2661])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0288 : Tree := (.split [o23x2487, o23x2358, o23x2580,
    o23x2203, o23x2332, o23x2593, o23x2207, o23x2506,
   o23x2673, o23x2384, o23x2652, o23x2494, o23x2664, o23x2645, o23x2553] q23x2f1_part_0284
    q23x2f1_part_0285 q23x2f1_part_0286 q23x2f1_part_0287)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0289 : Tree := (.split [o23x2213, o23x2656, o23x2359,
    o23x2360, o23x2547, o23x2362, o23x2363, o23x2366,
   o23x2557, o23x2479, o23x2529, o23x2558, o23x2530, o23x2481, o23x2482, o23x2531, o23x2375,
   o23x2511, o23x2519, o23x2669, o23x2385, o23x2449, o23x2644, o23x2484, o23x2452, o23x2392,
   o23x2670, o23x2402, o23x2555, o23x2457, o23x2577, o23x2663, o23x2461] q23x2f1_part_0273
    q23x2f1_part_0278 q23x2f1_part_0283 q23x2f1_part_0288)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0290 : Tree := (.leaf [o23x2001, o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0291 : Tree := (.leaf [o23x2001,o23x2070])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0292 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0293 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0294 : Tree := (.leaf [o23x2001,o23x2070])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0295 : Tree := (.split [o23x2350,o23x2676] q23x2f1_part_0291
    q23x2f1_part_0292 q23x2f1_part_0293 q23x2f1_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0296 : Tree := (.leaf
    [o23x2365,o23x2366,o23x2350,o23x2602,o23x2384])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0297 : Tree := (.leaf [o23x2001,o23x2070,o23x2350])
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0298 : Tree := (.split [o23x2213, o23x2522, o23x2487,
    o23x2358, o23x2359, o23x2580, o23x2332, o23x2640,
   o23x2593, o23x2646, o23x2557, o23x2479, o23x2002, o23x2668, o23x2558, o23x2647, o23x2375,
   o23x2356, o23x2674, o23x2641, o23x2519, o23x2512, o23x2151, o23x2643, o23x2675, o23x2652,
   o23x2653, o23x2393, o23x2553, o23x2577] q23x2f1_part_0290 q23x2f1_part_0295 q23x2f1_part_0296
    q23x2f1_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0299 : Tree := (.split [o23x2411, o23x2412, o23x2439,
    o23x2361, o23x2597, o23x2476, o23x2440, o23x2441,
   o23x2369, o23x2433, o23x2548, o23x2434, o23x2562, o23x2419, o23x2601, o23x2632, o23x2516,
   o23x2633, o23x2493, o23x2532, o23x2549, o23x2634, o23x2560, o23x2635, o23x2333, o23x2382,
   o23x2517, o23x2386, o23x2451, o23x2596, o23x2551, o23x2636, o23x2637, o23x2513, o23x2469,
   o23x2488, o23x2495, o23x2436, o23x2608, o23x2638, o23x2400, o23x2514, o23x2470, o23x2587,
   o23x2554, o23x2639, o23x2404, o23x2458, o23x2471, o23x2432, o23x2515, o23x2546] q23x2f1_part_0247
    q23x2f1_part_0268 q23x2f1_part_0289 q23x2f1_part_0298)
/-- Generated certificate helper. -/
noncomputable def q23x2f1_part_0300 : Tree := (.split [] q23x2f1_part_0064 q23x2f1_part_0149
    q23x2f1_part_0234 q23x2f1_part_0299)

/-- Generated certificate tree. -/
noncomputable def q23x2f1 : Tree := q23x2f1_part_0300
theorem okq23x2f1 : (covered 23 dirs23 (1, 0, 3) (-1, 0, 0) (0, 1, 1) q23x2f1 |||
  (sunMask% [
      "412z40/1z25/4z112/808z336/44z28/241z12/1z95/2z140/c018z24/8020002z132/1z309/20",
      "084z31/42z25/1z53/8z641/4001z26/4009z10/48z20/48z10/8z22/1z14/4z17/4z102/4019z",
      "10/c8z19/648z298/4008z15/200000024z18/8z100/c209000084121048z12/9010000248z76/",
      "40108z28/252z18/10002408z151/101z10/4020001z24/8z25/6048z67/181200000040800248",
      "z12/1000000001z370/8z13/410820801z20/80000000008z14/18z13/438023c01z14/3006008",
      "02z91/182004800000000410020801z20/8z227/20d049105410000001000000041z10/dz15/a0",
      "4z12/800500000000028z41/4z12/20240000000002800000008z17/12000000010000004z12/2",
      "20c00000001z26/cz15/8z290/814400000440a210000800000001000000022000220000058z10",
      "/40400000000144z36/22000005z22/20c00000001z26/cz15/8z15/144z36/220000050000000",
      "01z12/840dz10/8z19/31z20/1z12/2004z52/1z91/4z23/202z17/410008z45/2z20/2z18/120",
      "000208z33/104000004z366/4z21/10002z40/1z170/2z15/4z143/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
