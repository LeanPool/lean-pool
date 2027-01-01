/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x2f0` for the tripleq29x2face0 case. -/
noncomputable def q29x2f0_part_0000 : Tree := (.leaf [o29x2545, o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0001 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0003 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0004 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0005 : Tree := (.split
    [o29x2546,o29x2547,o29x2548,o29x2549,o29x2550,o29x2551,o29x2552] q29x2f0_part_0001
    q29x2f0_part_0002 q29x2f0_part_0003 q29x2f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0006 : Tree := (.leaf [o29x2545,o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0007 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0008 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0009 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0010 : Tree := (.leaf [o29x2556])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0011 : Tree := (.split [o29x2553,o29x2554,o29x2555]
    q29x2f0_part_0007 q29x2f0_part_0008 q29x2f0_part_0009 q29x2f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0012 : Tree := (.split [o29x2510, o29x2511, o29x2512,
    o29x2513, o29x2514, o29x2515, o29x2516, o29x2517, o29x2518, o29x2519, o29x2520, o29x2521,
    o29x2522, o29x2523, o29x2524, o29x2525, o29x2526, o29x2527, o29x2528, o29x2529, o29x2530,
    o29x2531, o29x2532, o29x2533, o29x2534, o29x2535, o29x2536, o29x2537, o29x2538, o29x2539,
    o29x2540, o29x2541, o29x2542, o29x2543, o29x2544] q29x2f0_part_0000 q29x2f0_part_0005
    q29x2f0_part_0006 q29x2f0_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0013 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0014 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0015 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0016 : Tree := (.leaf [o29x2553,o29x2554])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0017 : Tree := (.split [o29x2511, o29x2513, o29x2516,
   o29x2585, o29x2586, o29x2527, o29x2528, o29x2531, o29x2587, o29x2588, o29x2589, o29x2590,
   o29x2538, o29x2591] q29x2f0_part_0013 q29x2f0_part_0014 q29x2f0_part_0015 q29x2f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0018 : Tree := (.leaf [o29x2511, o29x2528, o29x2588,
    o29x2538])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0019 : Tree := (.leaf
    [o29x2511,o29x2606,o29x2607,o29x2608,o29x2538])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0020 : Tree := (.leaf [o29x2592,o29x2609,o29x2610,o29x2611])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0021 : Tree := (.leaf [o29x2553,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0022 : Tree := (.split [o29x2513, o29x2593, o29x2594,
    o29x2595, o29x2596, o29x2531, o29x2597, o29x2598,
   o29x2587, o29x2599, o29x2600, o29x2601, o29x2602, o29x2603, o29x2604, o29x2589, o29x2605,
   o29x2591] q29x2f0_part_0018 q29x2f0_part_0019 q29x2f0_part_0020 q29x2f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0023 : Tree := (.leaf [o29x2595, o29x2609, o29x2617])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0024 : Tree := (.leaf [o29x2609,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0025 : Tree := (.leaf [o29x2609,o29x2617,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0026 : Tree := (.leaf [o29x2595,o29x2604])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0027 : Tree := (.split [o29x2592, o29x2513, o29x2597,
    o29x2587, o29x2613, o29x2601, o29x2614, o29x2615,
   o29x2616, o29x2611] q29x2f0_part_0023 q29x2f0_part_0024 q29x2f0_part_0025 q29x2f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0028 : Tree := (.leaf [o29x2554, o29x2587])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0029 : Tree := (.leaf
    [o29x2554,o29x2623,o29x2587,o29x2600,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0030 : Tree := (.leaf [o29x2513,o29x2554])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0031 : Tree := (.leaf [o29x2554,o29x2623,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0032 : Tree := (.split [o29x2553, o29x2585, o29x2619,
    o29x2528, o29x2534, o29x2620, o29x2621, o29x2622] q29x2f0_part_0028 q29x2f0_part_0029
    q29x2f0_part_0030 q29x2f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0033 : Tree := (.split [o29x2510, o29x2557, o29x2558,
    o29x2514, o29x2559, o29x2560, o29x2561, o29x2562,
   o29x2563, o29x2564, o29x2523, o29x2547, o29x2565, o29x2566, o29x2529, o29x2567, o29x2532,
   o29x2549, o29x2568, o29x2569, o29x2570, o29x2571, o29x2572, o29x2573, o29x2536, o29x2574,
   o29x2575, o29x2576, o29x2577, o29x2550, o29x2551, o29x2578, o29x2579, o29x2580, o29x2540,
   o29x2581, o29x2582, o29x2583, o29x2552, o29x2584] q29x2f0_part_0017 q29x2f0_part_0022
    q29x2f0_part_0027 q29x2f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0034 : Tree := (.leaf [o29x2545, o29x2546, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0035 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0036 : Tree := (.leaf [o29x2558,o29x2602,o29x2540])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0037 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0038 : Tree := (.leaf [o29x2558,o29x2595,o29x2615,o29x2540])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0039 : Tree := (.split [o29x2592, o29x2634, o29x2587,
    o29x2609, o29x2617, o29x2574, o29x2635, o29x2551,
   o29x2580] q29x2f0_part_0035 q29x2f0_part_0036 q29x2f0_part_0037 q29x2f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0040 : Tree := (.leaf [o29x2545,o29x2592,o29x2634,o29x2610])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0041 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0042 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0043 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0044 : Tree := (.leaf [o29x2591])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0045 : Tree := (.split
    [o29x2511,o29x2562,o29x2595,o29x2531,o29x2574,o29x2551,o29x2540] q29x2f0_part_0041
    q29x2f0_part_0042 q29x2f0_part_0043 q29x2f0_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0046 : Tree := (.split [o29x2510, o29x2624, o29x2557,
    o29x2513, o29x2514, o29x2516, o29x2517, o29x2518,
   o29x2519, o29x2625, o29x2522, o29x2586, o29x2523, o29x2529, o29x2567, o29x2532, o29x2626,
   o29x2613, o29x2627, o29x2588, o29x2570, o29x2628, o29x2536, o29x2614, o29x2629, o29x2630,
   o29x2576, o29x2631, o29x2611, o29x2550, o29x2538, o29x2539, o29x2632, o29x2542, o29x2633]
    q29x2f0_part_0034 q29x2f0_part_0039 q29x2f0_part_0040 q29x2f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0047 : Tree := (.leaf [o29x2640, o29x2533, o29x2555,
    o29x2641])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0048 : Tree := (.leaf
    [o29x2547,o29x2567,o29x2642,o29x2533,o29x2573])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0049 : Tree := (.leaf
    [o29x2513,o29x2547,o29x2533,o29x2573,o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0050 : Tree := (.leaf [o29x2643,o29x2640,o29x2642,o29x2644])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0051 : Tree := (.split [o29x2521, o29x2556, o29x2534,
    o29x2536, o29x2541, o29x2639] q29x2f0_part_0047 q29x2f0_part_0048 q29x2f0_part_0049
    q29x2f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0052 : Tree := (.leaf [o29x2567, o29x2534, o29x2570,
    o29x2645])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0053 : Tree := (.leaf
    [o29x2596,o29x2623,o29x2567,o29x2534,o29x2570])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0054 : Tree := (.leaf [o29x2567,o29x2587,o29x2534,o29x2570])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0056 : Tree := (.split [o29x2562, o29x2563, o29x2547,
    o29x2532, o29x2642, o29x2549, o29x2573, o29x2536] q29x2f0_part_0052 q29x2f0_part_0053
    q29x2f0_part_0054 q29x2f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0057 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0058 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0059 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0060 : Tree := (.leaf [o29x2521])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0061 : Tree := (.split [o29x2562, o29x2563, o29x2547,
    o29x2567, o29x2532, o29x2549, o29x2534, o29x2570,
   o29x2573, o29x2536, o29x2639, o29x2552] q29x2f0_part_0057 q29x2f0_part_0058 q29x2f0_part_0059
    q29x2f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0062 : Tree := (.leaf [o29x2521, o29x2640,
   o29x2536, o29x2639, o29x2647, o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0063 : Tree := (.leaf [o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0064 : Tree := (.leaf [o29x2532,o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0065 : Tree := (.leaf [o29x2640,o29x2648,o29x2649,o29x2647])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0066 : Tree := (.split [o29x2643, o29x2562, o29x2642,
    o29x2644, o29x2645, o29x2646] q29x2f0_part_0062 q29x2f0_part_0063 q29x2f0_part_0064
    q29x2f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0067 : Tree := (.split [o29x2553, o29x2510, o29x2511,
    o29x2514, o29x2559, o29x2636, o29x2554, o29x2516,
   o29x2637, o29x2585, o29x2523, o29x2526, o29x2528, o29x2531, o29x2548, o29x2638, o29x2537,
   o29x2621, o29x2582] q29x2f0_part_0051 q29x2f0_part_0056 q29x2f0_part_0061 q29x2f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0068 : Tree := (.split [o29x2453, o29x2454, o29x2455,
    o29x2456, o29x2457, o29x2458, o29x2459,
    o29x2460, o29x2461, o29x2462, o29x2463, o29x2464, o29x2465, o29x2466, o29x2467, o29x2468,
    o29x2469, o29x2470, o29x2471, o29x2472, o29x2473, o29x2474, o29x2475, o29x2476, o29x2477,
    o29x2478, o29x2479, o29x2480, o29x2481, o29x2482, o29x2483, o29x2484, o29x2485, o29x2486,
    o29x2487, o29x2488, o29x2489, o29x2490, o29x2491, o29x2492, o29x2493, o29x2494, o29x2495,
    o29x2496, o29x2497, o29x2498, o29x2499, o29x2500, o29x2501, o29x2502, o29x2503, o29x2504,
    o29x2505, o29x2506, o29x2507, o29x2508, o29x2509] q29x2f0_part_0012 q29x2f0_part_0033
    q29x2f0_part_0046 q29x2f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0069 : Tree := (.leaf [o29x2453, o29x2513, o29x2587,
    o29x2492, o29x2506, o29x2731])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0070 : Tree := (.leaf [o29x2732, o29x2733, o29x2734,
    o29x2735, o29x2736, o29x2587, o29x2737, o29x2492,
   o29x2738, o29x2621, o29x2739])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0071 : Tree := (.leaf [o29x2732,o29x2453,o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0072 : Tree := (.leaf [o29x2732, o29x2740, o29x2736,
    o29x2741, o29x2737, o29x2492, o29x2494, o29x2738,
   o29x2621, o29x2507, o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0073 : Tree := (.split [o29x2514, o29x2636, o29x2560,
    o29x2561,
   o29x2455, o29x2457, o29x2458, o29x2721, o29x2722, o29x2464, o29x2597, o29x2723, o29x2570,
   o29x2724, o29x2486, o29x2536, o29x2725, o29x2726, o29x2502, o29x2727, o29x2728, o29x2729,
   o29x2730] q29x2f0_part_0069 q29x2f0_part_0070 q29x2f0_part_0071 q29x2f0_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0074 : Tree := (.leaf [o29x2514, o29x2733, o29x2561,
    o29x2749, o29x2750,
   o29x2724, o29x2492, o29x2621, o29x2502, o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0075 : Tree := (.leaf [o29x2733, o29x2752, o29x2749,
    o29x2753, o29x2754, o29x2587, o29x2724, o29x2755,
   o29x2756, o29x2757, o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0076 : Tree := (.leaf
    [o29x2514,o29x2733,o29x2758,o29x2749,o29x2587,o29x2724,o29x2757,o29x2759,o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0077 : Tree := (.leaf
    [o29x2514,o29x2733,o29x2752,o29x2561,o29x2754,o29x2755,o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0078 : Tree := (.split [o29x2732, o29x2636, o29x2742,
    o29x2722, o29x2734, o29x2735, o29x2736, o29x2743,
   o29x2597, o29x2744, o29x2737, o29x2570, o29x2745, o29x2494, o29x2738, o29x2739, o29x2746,
   o29x2747, o29x2748, o29x2729] q29x2f0_part_0074 q29x2f0_part_0075 q29x2f0_part_0076
    q29x2f0_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0079 : Tree := (.leaf [o29x2453, o29x2457])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0080 : Tree := (.leaf [o29x2742,o29x2736,o29x2744,o29x2738])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0081 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0082 : Tree := (.leaf
    [o29x2636,o29x2464,o29x2736,o29x2744,o29x2477,o29x2738,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0083 : Tree := (.split [o29x2732, o29x2513, o29x2514,
    o29x2733, o29x2560, o29x2760, o29x2749, o29x2761,
   o29x2734, o29x2597, o29x2587, o29x2737, o29x2570, o29x2724, o29x2757, o29x2745, o29x2759,
   o29x2751, o29x2746, o29x2748] q29x2f0_part_0079 q29x2f0_part_0080 q29x2f0_part_0081
    q29x2f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0084 : Tree := (.leaf [o29x2740, o29x2752, o29x2457,
   o29x2743, o29x2597, o29x2741, o29x2502, o29x2727, o29x2728, o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0085 : Tree := (.leaf
    [o29x2752,o29x2734,o29x2735,o29x2743,o29x2597,o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0086 : Tree := (.leaf
    [o29x2457,o29x2734,o29x2735,o29x2743,o29x2597,o29x2502,o29x2727,o29x2728])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0087 : Tree := (.leaf
    [o29x2752,o29x2457,o29x2734,o29x2741,o29x2766,o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0088 : Tree := (.split [o29x2732, o29x2514, o29x2636,
    o29x2561, o29x2762, o29x2763, o29x2458, o29x2722,
   o29x2464, o29x2764, o29x2736, o29x2737, o29x2750, o29x2765, o29x2492, o29x2494, o29x2738,
   o29x2726, o29x2621, o29x2739, o29x2751, o29x2729] q29x2f0_part_0084 q29x2f0_part_0085
    q29x2f0_part_0086 q29x2f0_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0089 : Tree := (.split [o29x2511, o29x2518, o29x2562,
    o29x2563, o29x2695, o29x2460, o29x2523,
   o29x2696, o29x2697, o29x2698, o29x2468, o29x2526, o29x2699, o29x2529, o29x2623, o29x2700,
   o29x2701, o29x2642, o29x2549, o29x2702, o29x2638, o29x2703, o29x2599, o29x2573, o29x2704,
   o29x2705, o29x2706, o29x2607, o29x2707, o29x2550, o29x2580, o29x2708, o29x2709, o29x2710,
   o29x2591, o29x2582, o29x2503, o29x2711, o29x2712, o29x2713, o29x2714, o29x2715, o29x2716,
   o29x2717, o29x2718, o29x2719, o29x2720] q29x2f0_part_0073 q29x2f0_part_0078 q29x2f0_part_0083
    q29x2f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0090 : Tree := (.leaf [o29x2563, o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0091 : Tree := (.leaf [o29x2805,o29x2806,o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0092 : Tree := (.leaf [o29x2805,o29x2808,o29x2724])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0093 : Tree := (.leaf [o29x2806,o29x2807,o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0094 : Tree := (.split [o29x2511, o29x2798, o29x2733,
    o29x2518, o29x2695, o29x2749, o29x2696, o29x2736, o29x2699,
   o29x2799, o29x2623, o29x2754, o29x2800, o29x2801, o29x2802, o29x2757, o29x2803, o29x2804,
   o29x2729] q29x2f0_part_0090 q29x2f0_part_0091 q29x2f0_part_0092 q29x2f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0095 : Tree := (.leaf [o29x2511,
   o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0096 : Tree := (.leaf [o29x2814,o29x2815,o29x2629,o29x2816])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0097 : Tree := (.leaf [o29x2815,o29x2629])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0098 : Tree := (.leaf [o29x2817,o29x2511,o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0099 : Tree := (.split [o29x2805, o29x2798, o29x2809,
    o29x2749, o29x2806, o29x2808, o29x2800, o29x2476,
   o29x2807, o29x2801, o29x2810, o29x2811, o29x2729, o29x2812, o29x2813] q29x2f0_part_0095
    q29x2f0_part_0096 q29x2f0_part_0097 q29x2f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0100 : Tree := (.leaf [o29x2511, o29x2724, o29x2818,
    o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0101 : Tree := (.leaf
    [o29x2819,o29x2807,o29x2724,o29x2801,o29x2810])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0102 : Tree := (.leaf
    [o29x2820,o29x2761,o29x2819,o29x2807,o29x2724,o29x2803])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0103 : Tree := (.leaf
    [o29x2511,o29x2806,o29x2807,o29x2801,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0104 : Tree := (.split [o29x2805, o29x2798, o29x2809,
    o29x2518, o29x2749, o29x2808, o29x2800, o29x2476,
   o29x2811, o29x2815, o29x2812, o29x2813] q29x2f0_part_0100 q29x2f0_part_0101 q29x2f0_part_0102
    q29x2f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0106 : Tree := (.leaf [o29x2821])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0107 : Tree := (.leaf [o29x2821])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0108 : Tree := (.leaf [o29x2822,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0109 : Tree := (.split
    [o29x2817,o29x2511,o29x2806,o29x2736,o29x2623,o29x2807,o29x2801,o29x2729] q29x2f0_part_0105
    q29x2f0_part_0106 q29x2f0_part_0107 q29x2f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0110 : Tree := (.split [o29x2767, o29x2768, o29x2752,
    o29x2769, o29x2742, o29x2763, o29x2770, o29x2771,
   o29x2772, o29x2760, o29x2773, o29x2774, o29x2775, o29x2734, o29x2753, o29x2698, o29x2468,
   o29x2526, o29x2700, o29x2776, o29x2587, o29x2626, o29x2744, o29x2777, o29x2778, o29x2737,
   o29x2779, o29x2780, o29x2781, o29x2782, o29x2607, o29x2756, o29x2783, o29x2784, o29x2785,
   o29x2578, o29x2745, o29x2494, o29x2786, o29x2738, o29x2739, o29x2787, o29x2788, o29x2789,
   o29x2790, o29x2746, o29x2714, o29x2791, o29x2792, o29x2715, o29x2747, o29x2716, o29x2717,
   o29x2793, o29x2748, o29x2719, o29x2794, o29x2795, o29x2796, o29x2797, o29x2720] q29x2f0_part_0094
    q29x2f0_part_0099 q29x2f0_part_0104 q29x2f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0111 : Tree := (.leaf [o29x2592, o29x2808, o29x2573])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0112 : Tree := (.leaf
    [o29x2798,o29x2758,o29x2825,o29x2826,o29x2808,o29x2778])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0113 : Tree := (.leaf [o29x2546,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0114 : Tree := (.leaf [o29x2758,o29x2825,o29x2778,o29x2738])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0115 : Tree := (.split [o29x2805, o29x2511, o29x2514,
    o29x2560, o29x2562, o29x2698, o29x2706, o29x2707, o29x2580,
   o29x2759, o29x2751] q29x2f0_part_0111 q29x2f0_part_0112 q29x2f0_part_0113 q29x2f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0116 : Tree := (.leaf [o29x2511, o29x2560, o29x2707,
    o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0117 : Tree := (.leaf [o29x2809,o29x2819,o29x2803])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0118 : Tree := (.leaf [o29x2625,o29x2826,o29x2819,o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0119 : Tree := (.leaf [o29x2511,o29x2707])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0120 : Tree := (.split [o29x2805, o29x2798, o29x2820,
    o29x2758, o29x2825, o29x2772, o29x2698, o29x2808,
   o29x2800, o29x2609, o29x2778, o29x2811, o29x2815, o29x2759, o29x2738, o29x2794] q29x2f0_part_0116
    q29x2f0_part_0117 q29x2f0_part_0118 q29x2f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0121 : Tree := (.leaf [o29x2546, o29x2511, o29x2706])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0122 : Tree := (.leaf [o29x2546,o29x2825,o29x2828,o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0123 : Tree := (.leaf
    [o29x2546,o29x2825,o29x2828,o29x2829,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0124 : Tree := (.leaf [o29x2511,o29x2825,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0125 : Tree := (.split [o29x2805, o29x2798, o29x2514,
    o29x2560, o29x2758, o29x2826, o29x2808, o29x2800,
   o29x2609, o29x2778, o29x2811, o29x2815, o29x2707, o29x2580, o29x2759, o29x2751, o29x2827]
    q29x2f0_part_0121 q29x2f0_part_0122 q29x2f0_part_0123 q29x2f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0126 : Tree := (.leaf [o29x2513, o29x2514,
   o29x2751, o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0127 : Tree := (.leaf [o29x2805,o29x2798,o29x2820,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0128 : Tree := (.leaf
    [o29x2805,o29x2798,o29x2514,o29x2560,o29x2808,o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0129 : Tree := (.leaf
    [o29x2753,o29x2756,o29x2783,o29x2804,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0130 : Tree := (.split [o29x2511, o29x2758, o29x2771,
    o29x2772, o29x2698, o29x2736, o29x2623, o29x2800,
   o29x2778, o29x2607, o29x2707, o29x2550, o29x2759, o29x2738] q29x2f0_part_0126 q29x2f0_part_0127
    q29x2f0_part_0128 q29x2f0_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0131 : Tree := (.split [o29x2732, o29x2768, o29x2733,
    o29x2769, o29x2518, o29x2742, o29x2760, o29x2695,
   o29x2749, o29x2460, o29x2696, o29x2697, o29x2775, o29x2734, o29x2468, o29x2699, o29x2529,
   o29x2700, o29x2743, o29x2597, o29x2587, o29x2610, o29x2476, o29x2744, o29x2737, o29x2780,
   o29x2570, o29x2724, o29x2603, o29x2757, o29x2745, o29x2494, o29x2786, o29x2824, o29x2710,
   o29x2739, o29x2790, o29x2712, o29x2713, o29x2746, o29x2714, o29x2715, o29x2747, o29x2716,
   o29x2717, o29x2793, o29x2748, o29x2728, o29x2719, o29x2812, o29x2797, o29x2813] q29x2f0_part_0115
    q29x2f0_part_0120 q29x2f0_part_0125 q29x2f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0132 : Tree := (.leaf [o29x2762, o29x2822,
   o29x2695, o29x2741, o29x2704, o29x2708, o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0133 : Tree := (.leaf [o29x2817,o29x2822,o29x2776,o29x2704])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0134 : Tree := (.leaf [o29x2822, o29x2695, o29x2696,
    o29x2776, o29x2744, o29x2750, o29x2704, o29x2708,
   o29x2717, o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0135 : Tree := (.leaf [o29x2817,o29x2762,o29x2822,o29x2741])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0136 : Tree := (.split [o29x2834, o29x2561, o29x2458,
    o29x2734, o29x2464,
   o29x2468, o29x2754, o29x2599, o29x2835, o29x2715, o29x2804] q29x2f0_part_0132 q29x2f0_part_0133
    q29x2f0_part_0134 q29x2f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0137 : Tree := (.leaf [o29x2561, o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0138 : Tree := (.leaf [o29x2836,o29x2717,o29x2823,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0139 : Tree := (.leaf [o29x2785,o29x2717,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0140 : Tree := (.leaf [o29x2837,o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0141 : Tree := (.split [o29x2817, o29x2834, o29x2822,
    o29x2734, o29x2468, o29x2776, o29x2754, o29x2587,
   o29x2744, o29x2807, o29x2599, o29x2784] q29x2f0_part_0137 q29x2f0_part_0138 q29x2f0_part_0139
    q29x2f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0142 : Tree := (.leaf [o29x2561, o29x2743, o29x2708])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0143 : Tree := (.leaf
    [o29x2743,o29x2778,o29x2807,o29x2783,o29x2784,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0144 : Tree := (.leaf [o29x2733,o29x2743,o29x2778,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0145 : Tree := (.leaf [o29x2817,o29x2561,o29x2822,o29x2784])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0146 : Tree := (.split [o29x2769, o29x2834, o29x2518,
    o29x2563, o29x2695, o29x2696, o29x2734, o29x2468,
   o29x2776, o29x2754, o29x2587, o29x2744, o29x2790, o29x2746, o29x2715, o29x2717, o29x2804,
   o29x2720] q29x2f0_part_0142 q29x2f0_part_0143 q29x2f0_part_0144 q29x2f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0147 : Tree := (.leaf [o29x2762, o29x2458, o29x2741])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0148 : Tree := (.leaf [o29x2837,o29x2838])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0149 : Tree := (.leaf [o29x2458,o29x2468,o29x2587,o29x2784])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0150 : Tree := (.leaf [o29x2837,o29x2838])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0151 : Tree := (.split [o29x2817, o29x2834, o29x2561,
    o29x2822, o29x2734, o29x2464, o29x2776, o29x2754,
   o29x2599] q29x2f0_part_0147 q29x2f0_part_0148 q29x2f0_part_0149 q29x2f0_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0152 : Tree := (.split [o29x2732, o29x2511, o29x2798,
    o29x2636, o29x2752, o29x2742, o29x2771, o29x2774,
   o29x2697, o29x2722, o29x2753, o29x2698, o29x2806, o29x2736, o29x2526, o29x2699, o29x2623,
   o29x2700, o29x2703, o29x2831, o29x2737, o29x2779, o29x2801, o29x2755, o29x2492, o29x2494,
   o29x2738, o29x2832, o29x2621, o29x2739, o29x2833, o29x2591, o29x2714, o29x2716, o29x2748,
   o29x2718, o29x2506, o29x2729] q29x2f0_part_0136 q29x2f0_part_0141 q29x2f0_part_0146
    q29x2f0_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0153 : Tree := (.split [o29x2650, o29x2557, o29x2651,
    o29x2559, o29x2593, o29x2652, o29x2653, o29x2654,
   o29x2456, o29x2655, o29x2656, o29x2547, o29x2657, o29x2658, o29x2659, o29x2467, o29x2660,
   o29x2598, o29x2606, o29x2473, o29x2661, o29x2662, o29x2663, o29x2664, o29x2479, o29x2665,
   o29x2666, o29x2667, o29x2668, o29x2669, o29x2670, o29x2601, o29x2671, o29x2672, o29x2602,
   o29x2673, o29x2674, o29x2590, o29x2608, o29x2675, o29x2676, o29x2677, o29x2605, o29x2678,
   o29x2679, o29x2680, o29x2681, o29x2682, o29x2683, o29x2612, o29x2684, o29x2685, o29x2584,
   o29x2686, o29x2687, o29x2688, o29x2689, o29x2690, o29x2505, o29x2691, o29x2692, o29x2693,
   o29x2694] q29x2f0_part_0089 q29x2f0_part_0110 q29x2f0_part_0131 q29x2f0_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0154 : Tree := (.leaf [o29x2868, o29x2535])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0155 : Tree := (.leaf [o29x2464,o29x2606,o29x2638,o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0156 : Tree := (.leaf [o29x2868,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0157 : Tree := (.leaf [o29x2517,o29x2464,o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0158 : Tree := (.split [o29x2545, o29x2864, o29x2455,
    o29x2458,
   o29x2826, o29x2865, o29x2866, o29x2867, o29x2503] q29x2f0_part_0154 q29x2f0_part_0155
    q29x2f0_part_0156 q29x2f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0159 : Tree := (.leaf [o29x2545, o29x2455, o29x2865,
    o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0160 : Tree := (.leaf [o29x2769,o29x2660,o29x2872,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0161 : Tree := (.leaf
    [o29x2660,o29x2874,o29x2872,o29x2873,o29x2875,o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0162 : Tree := (.leaf [o29x2455,o29x2660,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0163 : Tree := (.split [o29x2733, o29x2864, o29x2652,
    o29x2870, o29x2655, o29x2826, o29x2547, o29x2866,
   o29x2867, o29x2606, o29x2638, o29x2828, o29x2815, o29x2782, o29x2551, o29x2871, o29x2608,
   o29x2618] q29x2f0_part_0159 q29x2f0_part_0160 q29x2f0_part_0161 q29x2f0_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0164 : Tree := (.leaf [o29x2868, o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0165 : Tree := (.leaf [o29x2873,o29x2608,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0166 : Tree := (.leaf [o29x2877,o29x2608,o29x2878,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0167 : Tree := (.leaf [o29x2455,o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0168 : Tree := (.split [o29x2545, o29x2864, o29x2826,
    o29x2865, o29x2866, o29x2867, o29x2606, o29x2638,
   o29x2828, o29x2874, o29x2503, o29x2869] q29x2f0_part_0164 q29x2f0_part_0165 q29x2f0_part_0166
    q29x2f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0169 : Tree := (.leaf [o29x2545, o29x2517, o29x2865,
    o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0170 : Tree := (.leaf [o29x2870, o29x2655, o29x2865,
    o29x2866, o29x2828, o29x2608, o29x2618, o29x2879,
   o29x2544, o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0171 : Tree := (.leaf [o29x2545,o29x2865,o29x2866,o29x2879])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0172 : Tree := (.leaf
    [o29x2517,o29x2870,o29x2865,o29x2475,o29x2618,o29x2879,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0173 : Tree := (.split [o29x2864, o29x2455, o29x2458,
    o29x2826, o29x2464, o29x2867, o29x2638, o29x2574,
   o29x2551, o29x2871, o29x2503] q29x2f0_part_0169 q29x2f0_part_0170 q29x2f0_part_0171
    q29x2f0_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0174 : Tree := (.split [o29x2592, o29x2453, o29x2624,
    o29x2634, o29x2454, o29x2854, o29x2457,
   o29x2855, o29x2522, o29x2619, o29x2529, o29x2567, o29x2532, o29x2856, o29x2549, o29x2471,
   o29x2533, o29x2534, o29x2474, o29x2857, o29x2858, o29x2627, o29x2483, o29x2484, o29x2617,
   o29x2859, o29x2486, o29x2488, o29x2611, o29x2490, o29x2860, o29x2492, o29x2493, o29x2861,
   o29x2862, o29x2506, o29x2507, o29x2863] q29x2f0_part_0158 q29x2f0_part_0163 q29x2f0_part_0168
    q29x2f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0175 : Tree := (.leaf [o29x2856, o29x2871, o29x2493,
   o29x2875, o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0176 : Tree := (.leaf
    [o29x2893,o29x2624,o29x2559,o29x2593,o29x2894,o29x2671])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0177 : Tree := (.leaf [o29x2893,o29x2624,o29x2895,o29x2894])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0178 : Tree := (.leaf [o29x2650,o29x2559,o29x2671,o29x2493])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0179 : Tree := (.split [o29x2453, o29x2889, o29x2619,
    o29x2890, o29x2567, o29x2891, o29x2549, o29x2534, o29x2872,
   o29x2690, o29x2691, o29x2730, o29x2692, o29x2863] q29x2f0_part_0175 q29x2f0_part_0176
    q29x2f0_part_0177 q29x2f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0180 : Tree := (.leaf [o29x2453, o29x2898, o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0181 : Tree := (.leaf
    [o29x2767,o29x2898,o29x2744,o29x2899,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0182 : Tree := (.leaf [o29x2767,o29x2898,o29x2900,o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0183 : Tree := (.leaf [o29x2767,o29x2453,o29x2901])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0184 : Tree := (.split [o29x2805, o29x2624, o29x2559,
    o29x2593, o29x2889, o29x2734, o29x2891, o29x2894,
   o29x2872, o29x2662, o29x2671, o29x2674, o29x2896, o29x2897, o29x2505, o29x2691, o29x2692]
    q29x2f0_part_0180 q29x2f0_part_0181 q29x2f0_part_0182 q29x2f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0185 : Tree := (.leaf [o29x2453, o29x2692])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0186 : Tree := (.leaf [o29x2903,o29x2734,o29x2900,o29x2896])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0187 : Tree := (.leaf [o29x2904,o29x2900,o29x2905])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0188 : Tree := (.leaf [o29x2453,o29x2593,o29x2671,o29x2692])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0189 : Tree := (.split [o29x2805, o29x2624, o29x2895,
    o29x2889, o29x2898, o29x2890, o29x2891, o29x2894,
   o29x2549, o29x2872, o29x2662, o29x2902, o29x2897, o29x2790, o29x2691, o29x2863] q29x2f0_part_0185
    q29x2f0_part_0186 q29x2f0_part_0187 q29x2f0_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0190 : Tree := (.leaf [o29x2889, o29x2898, o29x2872,
    o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0191 : Tree := (.leaf [o29x2767,o29x2894])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0192 : Tree := (.leaf
    [o29x2624,o29x2889,o29x2898,o29x2734,o29x2894,o29x2872])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0193 : Tree := (.leaf [o29x2732,o29x2894,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0194 : Tree := (.split [o29x2893, o29x2453, o29x2559,
    o29x2593, o29x2460, o29x2549, o29x2671, o29x2901,
   o29x2505, o29x2691, o29x2692] q29x2f0_part_0190 q29x2f0_part_0191 q29x2f0_part_0192
    q29x2f0_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0195 : Tree := (.split [o29x2592, o29x2880, o29x2733,
    o29x2769, o29x2652, o29x2870, o29x2562, o29x2654,
   o29x2655, o29x2855, o29x2881, o29x2826, o29x2522, o29x2761, o29x2699, o29x2529, o29x2532,
   o29x2660, o29x2598, o29x2606, o29x2638, o29x2828, o29x2858, o29x2663, o29x2882, o29x2600,
   o29x2617, o29x2883, o29x2815, o29x2884, o29x2601, o29x2488, o29x2782, o29x2611, o29x2873,
   o29x2551, o29x2608, o29x2675, o29x2860, o29x2745, o29x2605, o29x2885, o29x2786, o29x2886,
   o29x2887, o29x2685, o29x2711, o29x2688, o29x2888, o29x2719, o29x2507, o29x2812] q29x2f0_part_0179
    q29x2f0_part_0184 q29x2f0_part_0189 q29x2f0_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0196 : Tree := (.leaf [o29x2865, o29x2878])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0197 : Tree := (.leaf [o29x2888])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0198 : Tree := (.leaf [o29x2878])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0200 : Tree := (.split [o29x2545, o29x2453,
   o29x2567, o29x2533, o29x2534, o29x2874, o29x2493, o29x2861] q29x2f0_part_0196 q29x2f0_part_0197
    q29x2f0_part_0198 q29x2f0_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0201 : Tree := (.leaf [o29x2453, o29x2533, o29x2874,
    o29x2493,
   o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0202 : Tree := (.leaf
    [o29x2760,o29x2895,o29x2874,o29x2900,o29x2905,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0203 : Tree := (.leaf
    [o29x2874,o29x2900,o29x2861,o29x2711,o29x2917])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0204 : Tree := (.leaf [o29x2453,o29x2493,o29x2711,o29x2918])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0205 : Tree := (.split [o29x2893, o29x2624, o29x2904,
    o29x2652, o29x2654, o29x2891, o29x2894, o29x2882,
   o29x2885, o29x2786, o29x2897, o29x2790] q29x2f0_part_0201 q29x2f0_part_0202 q29x2f0_part_0203
    q29x2f0_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0206 : Tree := (.leaf [o29x2545,
   o29x2453, o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0207 : Tree := (.leaf [o29x2790,o29x2919])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0208 : Tree := (.leaf [o29x2920,o29x2921,o29x2790,o29x2919])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0209 : Tree := (.leaf [o29x2453,o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0210 : Tree := (.split [o29x2893, o29x2624, o29x2904,
    o29x2654, o29x2891, o29x2894, o29x2533, o29x2874,
   o29x2664, o29x2493, o29x2885, o29x2786, o29x2861, o29x2917, o29x2897] q29x2f0_part_0206
    q29x2f0_part_0207 q29x2f0_part_0208 q29x2f0_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0211 : Tree := (.leaf [o29x2533, o29x2874, o29x2924])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0212 : Tree := (.leaf [o29x2893,o29x2894,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0213 : Tree := (.leaf [o29x2893,o29x2533,o29x2874])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0214 : Tree := (.leaf [o29x2547,o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0215 : Tree := (.split [o29x2453, o29x2624, o29x2769,
    o29x2652, o29x2870, o29x2654, o29x2655, o29x2922,
   o29x2529, o29x2567, o29x2867, o29x2891, o29x2534, o29x2905, o29x2871, o29x2493, o29x2861,
   o29x2923, o29x2888] q29x2f0_part_0211 q29x2f0_part_0212 q29x2f0_part_0213 q29x2f0_part_0214)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0216 : Tree := (.split [o29x2546, o29x2880, o29x2634,
    o29x2733, o29x2854, o29x2881, o29x2826, o29x2522,
   o29x2586, o29x2619, o29x2906, o29x2761, o29x2890, o29x2907, o29x2532, o29x2866, o29x2606,
   o29x2856, o29x2549, o29x2471, o29x2638, o29x2828, o29x2908, o29x2858, o29x2872, o29x2627,
   o29x2661, o29x2617, o29x2909, o29x2815, o29x2910, o29x2488, o29x2782, o29x2911, o29x2912,
   o29x2489, o29x2611, o29x2873, o29x2551, o29x2608, o29x2675, o29x2860, o29x2745, o29x2618,
   o29x2902, o29x2680, o29x2913, o29x2886, o29x2887, o29x2914, o29x2875, o29x2915, o29x2869,
   o29x2916, o29x2719, o29x2507, o29x2892, o29x2812, o29x2863] q29x2f0_part_0200 q29x2f0_part_0205
    q29x2f0_part_0210 q29x2f0_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0217 : Tree := (.leaf [o29x2634, o29x2826, o29x2722,
    o29x2475, o29x2572, o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0218 : Tree := (.leaf
    [o29x2826,o29x2722,o29x2660,o29x2598,o29x2928,o29x2573,o29x2590,o29x2605])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0219 : Tree := (.leaf
    [o29x2634,o29x2826,o29x2660,o29x2598,o29x2928,o29x2828])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0220 : Tree := (.leaf [o29x2558, o29x2634, o29x2722,
    o29x2660, o29x2598, o29x2475, o29x2573, o29x2590,
   o29x2605, o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0221 : Tree := (.split [o29x2592, o29x2559, o29x2454,
    o29x2517, o29x2455,
   o29x2457, o29x2458, o29x2586, o29x2464, o29x2926, o29x2534, o29x2613, o29x2484, o29x2617,
   o29x2725, o29x2671, o29x2493, o29x2544, o29x2927, o29x2506, o29x2507, o29x2863] q29x2f0_part_0217
    q29x2f0_part_0218 q29x2f0_part_0219 q29x2f0_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0222 : Tree := (.leaf [o29x2454, o29x2458, o29x2534,
    o29x2828, o29x2493,
   o29x2582, o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0223 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0224 : Tree := (.leaf [o29x2522,o29x2534,o29x2828,o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0225 : Tree := (.leaf [o29x2511,o29x2457,o29x2722])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0226 : Tree := (.split [o29x2592, o29x2650, o29x2559,
    o29x2769, o29x2593, o29x2654, o29x2760, o29x2826,
   o29x2761, o29x2598, o29x2606, o29x2613, o29x2671, o29x2782, o29x2860, o29x2685, o29x2711,
   o29x2888, o29x2719, o29x2691] q29x2f0_part_0222 q29x2f0_part_0223 q29x2f0_part_0224
    q29x2f0_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0227 : Tree := (.leaf [o29x2559, o29x2634, o29x2769,
    o29x2455, o29x2867,
   o29x2862, o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0228 : Tree := (.leaf
    [o29x2559,o29x2769,o29x2654,o29x2889,o29x2606,o29x2671,o29x2711,o29x2888,o29x2691])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0229 : Tree := (.leaf [o29x2634, o29x2769, o29x2654,
    o29x2867, o29x2606, o29x2856, o29x2711, o29x2862,
   o29x2888, o29x2506, o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0230 : Tree := (.leaf [o29x2559, o29x2769, o29x2455,
    o29x2594, o29x2484, o29x2573, o29x2671, o29x2544,
   o29x2711, o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0231 : Tree := (.split [o29x2592, o29x2454, o29x2457,
    o29x2826, o29x2522, o29x2660, o29x2598, o29x2928,
   o29x2534, o29x2828, o29x2858, o29x2617, o29x2782, o29x2873, o29x2860, o29x2493, o29x2685,
   o29x2719, o29x2507, o29x2863] q29x2f0_part_0227 q29x2f0_part_0228 q29x2f0_part_0229
    q29x2f0_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0232 : Tree := (.leaf [o29x2592, o29x2558,
   o29x2534, o29x2475, o29x2613, o29x2484, o29x2540, o29x2494, o29x2506, o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0233 : Tree := (.leaf [o29x2592,o29x2511,o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0234 : Tree := (.leaf [o29x2592, o29x2769, o29x2826,
    o29x2606, o29x2928, o29x2534, o29x2613, o29x2484,
   o29x2617, o29x2506, o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0235 : Tree := (.leaf
    [o29x2511,o29x2650,o29x2606,o29x2589,o29x2492,o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0236 : Tree := (.split [o29x2559, o29x2454, o29x2593,
    o29x2561, o29x2455, o29x2594, o29x2457, o29x2458,
   o29x2722, o29x2464, o29x2598, o29x2568, o29x2573, o29x2725, o29x2607, o29x2590, o29x2605,
   o29x2493, o29x2726, o29x2591, o29x2612, o29x2685, o29x2711] q29x2f0_part_0232 q29x2f0_part_0233
    q29x2f0_part_0234 q29x2f0_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0237 : Tree := (.split [o29x2453, o29x2652, o29x2870,
    o29x2562, o29x2653, o29x2655, o29x2855, o29x2460,
   o29x2547, o29x2659, o29x2698, o29x2467, o29x2468, o29x2565, o29x2699, o29x2529, o29x2567,
   o29x2532, o29x2549, o29x2471, o29x2638, o29x2474, o29x2477, o29x2599, o29x2724, o29x2600,
   o29x2486, o29x2487, o29x2884, o29x2601, o29x2488, o29x2611, o29x2551, o29x2608, o29x2490,
   o29x2745, o29x2618, o29x2925, o29x2502, o29x2879, o29x2503, o29x2901, o29x2690, o29x2505,
   o29x2730, o29x2692, o29x2876] q29x2f0_part_0221 q29x2f0_part_0226 q29x2f0_part_0231
    q29x2f0_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0238 : Tree := (.split [o29x2557, o29x2513, o29x2651,
    o29x2514, o29x2560, o29x2518, o29x2563, o29x2656,
   o29x2564, o29x2749, o29x2523, o29x2461, o29x2696, o29x2657, o29x2743, o29x2597, o29x2587,
   o29x2701, o29x2642, o29x2626, o29x2609, o29x2610, o29x2476, o29x2839, o29x2569, o29x2570,
   o29x2840, o29x2841, o29x2536, o29x2842, o29x2843, o29x2635, o29x2602, o29x2603, o29x2616,
   o29x2707, o29x2550, o29x2580, o29x2759, o29x2497, o29x2844, o29x2845, o29x2581, o29x2846,
   o29x2641, o29x2583, o29x2622, o29x2847, o29x2848, o29x2686, o29x2849, o29x2712, o29x2751,
   o29x2830, o29x2727, o29x2850, o29x2717, o29x2793, o29x2851, o29x2728, o29x2852, o29x2795,
   o29x2853] q29x2f0_part_0174 q29x2f0_part_0195 q29x2f0_part_0216 q29x2f0_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0239 : Tree := (.leaf [o29x2946, o29x2648, o29x2645,
    o29x2647])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0240 : Tree := (.leaf [o29x2700,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0241 : Tree := (.leaf [o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0242 : Tree := (.leaf
    [o29x2947,o29x2946,o29x2948,o29x2648,o29x2949,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0243 : Tree := (.split [o29x2516, o29x2460,
   o29x2467, o29x2480, o29x2649, o29x2500] q29x2f0_part_0239 q29x2f0_part_0240 q29x2f0_part_0241
    q29x2f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0244 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0245 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0246 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0247 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0248 : Tree := (.split [o29x2563, o29x2460, o29x2547,
    o29x2698, o29x2736, o29x2623, o29x2700, o29x2950,
   o29x2948, o29x2502, o29x2612, o29x2685] q29x2f0_part_0244 q29x2f0_part_0245 q29x2f0_part_0246
    q29x2f0_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0250 : Tree := (.leaf [o29x2736,o29x2623,o29x2606,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0251 : Tree := (.leaf
    [o29x2463,o29x2736,o29x2623,o29x2567,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0252 : Tree := (.leaf [o29x2736,o29x2623,o29x2649,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0253 : Tree := (.split
    [o29x2563,o29x2460,o29x2547,o29x2698,o29x2467,o29x2700,o29x2502,o29x2612] q29x2f0_part_0249
    q29x2f0_part_0250 q29x2f0_part_0251 q29x2f0_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0254 : Tree := (.leaf [o29x2516, o29x2946,
   o29x2467, o29x2953])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0255 : Tree := (.leaf
    [o29x2650,o29x2563,o29x2806,o29x2950,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0256 : Tree := (.leaf
    [o29x2563,o29x2467,o29x2806,o29x2623,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0257 : Tree := (.leaf [o29x2946,o29x2806,o29x2949,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0258 : Tree := (.split [o29x2947, o29x2736, o29x2951,
    o29x2948, o29x2952, o29x2612] q29x2f0_part_0254 q29x2f0_part_0255 q29x2f0_part_0256
    q29x2f0_part_0257)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0259 : Tree := (.split [o29x2553, o29x2510, o29x2453,
    o29x2514,
   o29x2559, o29x2454, o29x2554, o29x2643, o29x2637, o29x2653, o29x2459, o29x2468, o29x2943,
   o29x2944, o29x2470, o29x2471, o29x2477, o29x2484, o29x2945] q29x2f0_part_0243 q29x2f0_part_0248
    q29x2f0_part_0253 q29x2f0_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0260 : Tree := (.leaf [o29x2486])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0261 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0262 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0263 : Tree := (.leaf [o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0264 : Tree := (.split [o29x2453, o29x2459, o29x2460,
    o29x2944, o29x2835, o29x2715, o29x2508] q29x2f0_part_0260 q29x2f0_part_0261 q29x2f0_part_0262
    q29x2f0_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0265 : Tree := (.leaf [o29x2817,o29x2732,o29x2752,o29x2663])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0266 : Tree := (.leaf [o29x2740, o29x2459, o29x2966,
    o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0267 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0268 : Tree := (.leaf [o29x2740,o29x2686,o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0269 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0270 : Tree := (.split [o29x2732, o29x2752, o29x2606,
    o29x2662, o29x2739, o29x2835, o29x2687, o29x2715,
   o29x2505] q29x2f0_part_0266 q29x2f0_part_0267 q29x2f0_part_0268 q29x2f0_part_0269)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0271 : Tree := (.leaf [o29x2817,o29x2767,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0272 : Tree := (.split [o29x2553, o29x2650, o29x2798,
    o29x2651, o29x2559, o29x2643, o29x2762, o29x2652,
   o29x2653, o29x2742, o29x2763, o29x2903, o29x2954, o29x2699, o29x2623, o29x2700, o29x2661,
   o29x2737, o29x2779, o29x2955, o29x2956, o29x2612, o29x2957, o29x2958, o29x2685, o29x2919,
   o29x2959, o29x2690, o29x2716, o29x2960, o29x2961, o29x2962, o29x2963, o29x2964, o29x2965]
    q29x2f0_part_0264 q29x2f0_part_0265 q29x2f0_part_0270 q29x2f0_part_0271)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0273 : Tree := (.leaf [o29x2637, o29x2567, o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0274 : Tree := (.leaf [o29x2650,o29x2637])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0275 : Tree := (.leaf
    [o29x2637,o29x2567,o29x2606,o29x2600,o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0276 : Tree := (.leaf [o29x2637,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0277 : Tree := (.split [o29x2510, o29x2771, o29x2459,
   o29x2736, o29x2943, o29x2665, o29x2484, o29x2969] q29x2f0_part_0273 q29x2f0_part_0274
    q29x2f0_part_0275 q29x2f0_part_0276)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0278 : Tree := (.leaf [o29x2459, o29x2970])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0279 : Tree := (.leaf [o29x2662,o29x2739,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0280 : Tree := (.leaf [o29x2662,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0281 : Tree := (.leaf [o29x2459,o29x2662,o29x2739])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0282 : Tree := (.split [o29x2732, o29x2650, o29x2736,
    o29x2598, o29x2606, o29x2737, o29x2966, o29x2959,
   o29x2712, o29x2689, o29x2716] q29x2f0_part_0278 q29x2f0_part_0279 q29x2f0_part_0280
    q29x2f0_part_0281)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0283 : Tree := (.leaf [o29x2510, o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0284 : Tree := (.leaf [o29x2732,o29x2662,o29x2663,o29x2716])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0285 : Tree := (.leaf [o29x2453,o29x2536,o29x2716,o29x2717])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0286 : Tree := (.leaf [o29x2453,o29x2943,o29x2957,o29x2960])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0287 : Tree := (.split [o29x2650, o29x2560, o29x2721,
    o29x2459, o29x2463, o29x2944, o29x2597, o29x2598,
   o29x2606, o29x2486, o29x2710, o29x2503, o29x2686, o29x2712, o29x2970, o29x2688, o29x2728,
   o29x2731] q29x2f0_part_0283 q29x2f0_part_0284 q29x2f0_part_0285 q29x2f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0288 : Tree := (.leaf [o29x2510, o29x2637])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0289 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0290 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0291 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0292 : Tree := (.split [o29x2453, o29x2650, o29x2643,
    o29x2763, o29x2459, o29x2736, o29x2971, o29x2943,
   o29x2944, o29x2486, o29x2957, o29x2727, o29x2960, o29x2731] q29x2f0_part_0288 q29x2f0_part_0289
    q29x2f0_part_0290 q29x2f0_part_0291)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0293 : Tree := (.split [o29x2553, o29x2740, o29x2651,
    o29x2514, o29x2559, o29x2593, o29x2455, o29x2653,
   o29x2563, o29x2460, o29x2547, o29x2658, o29x2698, o29x2699, o29x2623, o29x2700, o29x2702,
   o29x2472, o29x2723, o29x2477, o29x2950, o29x2479, o29x2840, o29x2667, o29x2766, o29x2502,
   o29x2612, o29x2835, o29x2684, o29x2685, o29x2967, o29x2968, o29x2715, o29x2690, o29x2916,
   o29x2504, o29x2505, o29x2508, o29x2964, o29x2509] q29x2f0_part_0277 q29x2f0_part_0282
    q29x2f0_part_0287 q29x2f0_part_0292)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0294 : Tree := (.leaf [o29x2951])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0295 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0296 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0297 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0298 : Tree := (.split [o29x2510, o29x2637, o29x2949]
    q29x2f0_part_0294 q29x2f0_part_0295 q29x2f0_part_0296 q29x2f0_part_0297)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0299 : Tree := (.leaf [o29x2817,o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0300 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0301 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0303 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0304 : Tree := (.split
    [o29x2767,o29x2563,o29x2698,o29x2470,o29x2950,o29x2715,o29x2690] q29x2f0_part_0300
    q29x2f0_part_0301 q29x2f0_part_0302 q29x2f0_part_0303)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0305 : Tree := (.leaf [o29x2817,o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0306 : Tree := (.split [o29x2553, o29x2453, o29x2650,
    o29x2972, o29x2559, o29x2973, o29x2643, o29x2762,
   o29x2652, o29x2947, o29x2653, o29x2742, o29x2974, o29x2954, o29x2975, o29x2838, o29x2806,
   o29x2736, o29x2971, o29x2699, o29x2976, o29x2943, o29x2944, o29x2700, o29x2977, o29x2471,
   o29x2750, o29x2978, o29x2952, o29x2945, o29x2612, o29x2960, o29x2508, o29x2961] q29x2f0_part_0298
    q29x2f0_part_0299 q29x2f0_part_0304 q29x2f0_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0307 : Tree := (.split [o29x2511, o29x2636, o29x2561,
    o29x2562, o29x2595, o29x2456, o29x2929, o29x2596,
   o29x2458, o29x2461, o29x2722, o29x2464, o29x2526, o29x2566, o29x2930, o29x2548, o29x2931,
   o29x2642, o29x2932, o29x2638, o29x2703, o29x2839, o29x2741, o29x2664, o29x2599, o29x2933,
   o29x2573, o29x2934, o29x2644, o29x2577, o29x2579, o29x2492, o29x2580, o29x2540, o29x2494,
   o29x2709, o29x2935, o29x2832, o29x2621, o29x2936, o29x2591, o29x2582, o29x2937, o29x2583,
   o29x2646, o29x2938, o29x2714, o29x2939, o29x2940, o29x2792, o29x2718, o29x2506, o29x2941,
   o29x2507, o29x2729, o29x2693, o29x2942] q29x2f0_part_0259 q29x2f0_part_0272 q29x2f0_part_0293
    q29x2f0_part_0306)
/-- Generated certificate helper. -/
noncomputable def q29x2f0_part_0308 : Tree := (.split [] q29x2f0_part_0068 q29x2f0_part_0153
    q29x2f0_part_0238 q29x2f0_part_0307)

/-- Generated certificate tree. -/
noncomputable def q29x2f0 : Tree := q29x2f0_part_0308
theorem okq29x2f0 : (covered 29 dirs29 (1, 0, 3) (1, 0, 0) (0, 1, 1) q29x2f0 |||
  (sunMask% [
      "1z55/40132z42/502z26/10000024000001z239/11z20/80204z18/81z27/800000200140008z1",
      "8/2z40/8z20/802z192/4005z27/1z15/2z273/c0000440000c01z48/404z11/888z40/15c0cz1",
      "3/403000000400000d2201000000001z280/804z15/1z39/211z84/440000001z12/802z62/108",
      "40801a4042z10/8z342/100004b0000096z77/280000601z14/128z89/5001z229/208z62/8000",
      "04800020400d0000480000002z451/14z654/426068z30/1201z20/c0d0000000103402z13/14z",
      "68/1100000000802z13/8z31/100008z30/10004z13/2z34/8z187/240008z44/80004z34/2z50",
      "/2z154/12z24/2z292/44z45/28z10/2z95/24002z276/2z16/84z68/80c5cz21/211z34/11700",
      "48z10/7000101z239/40002z14/80004000008z59/8z236/20001z24/4z58/2z894/5z16/8z30/",
      "4z34/4z171/4006000000003z34/6z38/20004800000000024z51/104z180/202z11/8z12/8z10",
      "/404z36/808z34/8z14/80000000006z898/4z28/2z38/208z58/4z212/1z15/az30/2z22/2z19",
      "/8000660000000010084z40/4z25/4408z22/8088002020003a109z37/2101011802000000404z",
      "11/9z34/180608000000100000002z79/220000000080042z20/108z17/2z25/1a004z143/201z",
      "55/4z20/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
