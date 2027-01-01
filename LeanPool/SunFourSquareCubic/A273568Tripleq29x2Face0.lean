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
noncomputable def q29x2f0Part0000 : Tree := (.leaf [o29x2545, o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0001 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0003 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0004 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0005 : Tree := (.split
    [o29x2546,o29x2547,o29x2548,o29x2549,o29x2550,o29x2551,o29x2552] q29x2f0Part0001
    q29x2f0Part0002 q29x2f0Part0003 q29x2f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0006 : Tree := (.leaf [o29x2545,o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0007 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0008 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0009 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0010 : Tree := (.leaf [o29x2556])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0011 : Tree := (.split [o29x2553,o29x2554,o29x2555]
    q29x2f0Part0007 q29x2f0Part0008 q29x2f0Part0009 q29x2f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0012 : Tree := (.split [o29x2510, o29x2511, o29x2512,
    o29x2513, o29x2514, o29x2515, o29x2516, o29x2517, o29x2518, o29x2519, o29x2520, o29x2521,
    o29x2522, o29x2523, o29x2524, o29x2525, o29x2526, o29x2527, o29x2528, o29x2529, o29x2530,
    o29x2531, o29x2532, o29x2533, o29x2534, o29x2535, o29x2536, o29x2537, o29x2538, o29x2539,
    o29x2540, o29x2541, o29x2542, o29x2543, o29x2544] q29x2f0Part0000 q29x2f0Part0005
    q29x2f0Part0006 q29x2f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0013 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0014 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0015 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0016 : Tree := (.leaf [o29x2553,o29x2554])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0017 : Tree := (.split [o29x2511, o29x2513, o29x2516,
   o29x2585, o29x2586, o29x2527, o29x2528, o29x2531, o29x2587, o29x2588, o29x2589, o29x2590,
   o29x2538, o29x2591] q29x2f0Part0013 q29x2f0Part0014 q29x2f0Part0015 q29x2f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0018 : Tree := (.leaf [o29x2511, o29x2528, o29x2588,
    o29x2538])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0019 : Tree := (.leaf
    [o29x2511,o29x2606,o29x2607,o29x2608,o29x2538])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0020 : Tree := (.leaf [o29x2592,o29x2609,o29x2610,o29x2611])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0021 : Tree := (.leaf [o29x2553,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0022 : Tree := (.split [o29x2513, o29x2593, o29x2594,
    o29x2595, o29x2596, o29x2531, o29x2597, o29x2598,
   o29x2587, o29x2599, o29x2600, o29x2601, o29x2602, o29x2603, o29x2604, o29x2589, o29x2605,
   o29x2591] q29x2f0Part0018 q29x2f0Part0019 q29x2f0Part0020 q29x2f0Part0021)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0023 : Tree := (.leaf [o29x2595, o29x2609, o29x2617])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0024 : Tree := (.leaf [o29x2609,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0025 : Tree := (.leaf [o29x2609,o29x2617,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0026 : Tree := (.leaf [o29x2595,o29x2604])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0027 : Tree := (.split [o29x2592, o29x2513, o29x2597,
    o29x2587, o29x2613, o29x2601, o29x2614, o29x2615,
   o29x2616, o29x2611] q29x2f0Part0023 q29x2f0Part0024 q29x2f0Part0025 q29x2f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0028 : Tree := (.leaf [o29x2554, o29x2587])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0029 : Tree := (.leaf
    [o29x2554,o29x2623,o29x2587,o29x2600,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0030 : Tree := (.leaf [o29x2513,o29x2554])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0031 : Tree := (.leaf [o29x2554,o29x2623,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0032 : Tree := (.split [o29x2553, o29x2585, o29x2619,
    o29x2528, o29x2534, o29x2620, o29x2621, o29x2622] q29x2f0Part0028 q29x2f0Part0029
    q29x2f0Part0030 q29x2f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0033 : Tree := (.split [o29x2510, o29x2557, o29x2558,
    o29x2514, o29x2559, o29x2560, o29x2561, o29x2562,
   o29x2563, o29x2564, o29x2523, o29x2547, o29x2565, o29x2566, o29x2529, o29x2567, o29x2532,
   o29x2549, o29x2568, o29x2569, o29x2570, o29x2571, o29x2572, o29x2573, o29x2536, o29x2574,
   o29x2575, o29x2576, o29x2577, o29x2550, o29x2551, o29x2578, o29x2579, o29x2580, o29x2540,
   o29x2581, o29x2582, o29x2583, o29x2552, o29x2584] q29x2f0Part0017 q29x2f0Part0022
    q29x2f0Part0027 q29x2f0Part0032)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0034 : Tree := (.leaf [o29x2545, o29x2546, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0035 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0036 : Tree := (.leaf [o29x2558,o29x2602,o29x2540])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0037 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0038 : Tree := (.leaf [o29x2558,o29x2595,o29x2615,o29x2540])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0039 : Tree := (.split [o29x2592, o29x2634, o29x2587,
    o29x2609, o29x2617, o29x2574, o29x2635, o29x2551,
   o29x2580] q29x2f0Part0035 q29x2f0Part0036 q29x2f0Part0037 q29x2f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0040 : Tree := (.leaf [o29x2545,o29x2592,o29x2634,o29x2610])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0041 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0042 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0043 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0044 : Tree := (.leaf [o29x2591])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0045 : Tree := (.split
    [o29x2511,o29x2562,o29x2595,o29x2531,o29x2574,o29x2551,o29x2540] q29x2f0Part0041
    q29x2f0Part0042 q29x2f0Part0043 q29x2f0Part0044)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0046 : Tree := (.split [o29x2510, o29x2624, o29x2557,
    o29x2513, o29x2514, o29x2516, o29x2517, o29x2518,
   o29x2519, o29x2625, o29x2522, o29x2586, o29x2523, o29x2529, o29x2567, o29x2532, o29x2626,
   o29x2613, o29x2627, o29x2588, o29x2570, o29x2628, o29x2536, o29x2614, o29x2629, o29x2630,
   o29x2576, o29x2631, o29x2611, o29x2550, o29x2538, o29x2539, o29x2632, o29x2542, o29x2633]
    q29x2f0Part0034 q29x2f0Part0039 q29x2f0Part0040 q29x2f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0047 : Tree := (.leaf [o29x2640, o29x2533, o29x2555,
    o29x2641])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0048 : Tree := (.leaf
    [o29x2547,o29x2567,o29x2642,o29x2533,o29x2573])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0049 : Tree := (.leaf
    [o29x2513,o29x2547,o29x2533,o29x2573,o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0050 : Tree := (.leaf [o29x2643,o29x2640,o29x2642,o29x2644])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0051 : Tree := (.split [o29x2521, o29x2556, o29x2534,
    o29x2536, o29x2541, o29x2639] q29x2f0Part0047 q29x2f0Part0048 q29x2f0Part0049
    q29x2f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0052 : Tree := (.leaf [o29x2567, o29x2534, o29x2570,
    o29x2645])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0053 : Tree := (.leaf
    [o29x2596,o29x2623,o29x2567,o29x2534,o29x2570])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0054 : Tree := (.leaf [o29x2567,o29x2587,o29x2534,o29x2570])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0056 : Tree := (.split [o29x2562, o29x2563, o29x2547,
    o29x2532, o29x2642, o29x2549, o29x2573, o29x2536] q29x2f0Part0052 q29x2f0Part0053
    q29x2f0Part0054 q29x2f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0057 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0058 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0059 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0060 : Tree := (.leaf [o29x2521])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0061 : Tree := (.split [o29x2562, o29x2563, o29x2547,
    o29x2567, o29x2532, o29x2549, o29x2534, o29x2570,
   o29x2573, o29x2536, o29x2639, o29x2552] q29x2f0Part0057 q29x2f0Part0058 q29x2f0Part0059
    q29x2f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0062 : Tree := (.leaf [o29x2521, o29x2640,
   o29x2536, o29x2639, o29x2647, o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0063 : Tree := (.leaf [o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0064 : Tree := (.leaf [o29x2532,o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0065 : Tree := (.leaf [o29x2640,o29x2648,o29x2649,o29x2647])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0066 : Tree := (.split [o29x2643, o29x2562, o29x2642,
    o29x2644, o29x2645, o29x2646] q29x2f0Part0062 q29x2f0Part0063 q29x2f0Part0064
    q29x2f0Part0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0067 : Tree := (.split [o29x2553, o29x2510, o29x2511,
    o29x2514, o29x2559, o29x2636, o29x2554, o29x2516,
   o29x2637, o29x2585, o29x2523, o29x2526, o29x2528, o29x2531, o29x2548, o29x2638, o29x2537,
   o29x2621, o29x2582] q29x2f0Part0051 q29x2f0Part0056 q29x2f0Part0061 q29x2f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0068 : Tree := (.split [o29x2453, o29x2454, o29x2455,
    o29x2456, o29x2457, o29x2458, o29x2459,
    o29x2460, o29x2461, o29x2462, o29x2463, o29x2464, o29x2465, o29x2466, o29x2467, o29x2468,
    o29x2469, o29x2470, o29x2471, o29x2472, o29x2473, o29x2474, o29x2475, o29x2476, o29x2477,
    o29x2478, o29x2479, o29x2480, o29x2481, o29x2482, o29x2483, o29x2484, o29x2485, o29x2486,
    o29x2487, o29x2488, o29x2489, o29x2490, o29x2491, o29x2492, o29x2493, o29x2494, o29x2495,
    o29x2496, o29x2497, o29x2498, o29x2499, o29x2500, o29x2501, o29x2502, o29x2503, o29x2504,
    o29x2505, o29x2506, o29x2507, o29x2508, o29x2509] q29x2f0Part0012 q29x2f0Part0033
    q29x2f0Part0046 q29x2f0Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0069 : Tree := (.leaf [o29x2453, o29x2513, o29x2587,
    o29x2492, o29x2506, o29x2731])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0070 : Tree := (.leaf [o29x2732, o29x2733, o29x2734,
    o29x2735, o29x2736, o29x2587, o29x2737, o29x2492,
   o29x2738, o29x2621, o29x2739])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0071 : Tree := (.leaf [o29x2732,o29x2453,o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0072 : Tree := (.leaf [o29x2732, o29x2740, o29x2736,
    o29x2741, o29x2737, o29x2492, o29x2494, o29x2738,
   o29x2621, o29x2507, o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0073 : Tree := (.split [o29x2514, o29x2636, o29x2560,
    o29x2561,
   o29x2455, o29x2457, o29x2458, o29x2721, o29x2722, o29x2464, o29x2597, o29x2723, o29x2570,
   o29x2724, o29x2486, o29x2536, o29x2725, o29x2726, o29x2502, o29x2727, o29x2728, o29x2729,
   o29x2730] q29x2f0Part0069 q29x2f0Part0070 q29x2f0Part0071 q29x2f0Part0072)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0074 : Tree := (.leaf [o29x2514, o29x2733, o29x2561,
    o29x2749, o29x2750,
   o29x2724, o29x2492, o29x2621, o29x2502, o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0075 : Tree := (.leaf [o29x2733, o29x2752, o29x2749,
    o29x2753, o29x2754, o29x2587, o29x2724, o29x2755,
   o29x2756, o29x2757, o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0076 : Tree := (.leaf
    [o29x2514,o29x2733,o29x2758,o29x2749,o29x2587,o29x2724,o29x2757,o29x2759,o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0077 : Tree := (.leaf
    [o29x2514,o29x2733,o29x2752,o29x2561,o29x2754,o29x2755,o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0078 : Tree := (.split [o29x2732, o29x2636, o29x2742,
    o29x2722, o29x2734, o29x2735, o29x2736, o29x2743,
   o29x2597, o29x2744, o29x2737, o29x2570, o29x2745, o29x2494, o29x2738, o29x2739, o29x2746,
   o29x2747, o29x2748, o29x2729] q29x2f0Part0074 q29x2f0Part0075 q29x2f0Part0076
    q29x2f0Part0077)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0079 : Tree := (.leaf [o29x2453, o29x2457])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0080 : Tree := (.leaf [o29x2742,o29x2736,o29x2744,o29x2738])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0081 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0082 : Tree := (.leaf
    [o29x2636,o29x2464,o29x2736,o29x2744,o29x2477,o29x2738,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0083 : Tree := (.split [o29x2732, o29x2513, o29x2514,
    o29x2733, o29x2560, o29x2760, o29x2749, o29x2761,
   o29x2734, o29x2597, o29x2587, o29x2737, o29x2570, o29x2724, o29x2757, o29x2745, o29x2759,
   o29x2751, o29x2746, o29x2748] q29x2f0Part0079 q29x2f0Part0080 q29x2f0Part0081
    q29x2f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0084 : Tree := (.leaf [o29x2740, o29x2752, o29x2457,
   o29x2743, o29x2597, o29x2741, o29x2502, o29x2727, o29x2728, o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0085 : Tree := (.leaf
    [o29x2752,o29x2734,o29x2735,o29x2743,o29x2597,o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0086 : Tree := (.leaf
    [o29x2457,o29x2734,o29x2735,o29x2743,o29x2597,o29x2502,o29x2727,o29x2728])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0087 : Tree := (.leaf
    [o29x2752,o29x2457,o29x2734,o29x2741,o29x2766,o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0088 : Tree := (.split [o29x2732, o29x2514, o29x2636,
    o29x2561, o29x2762, o29x2763, o29x2458, o29x2722,
   o29x2464, o29x2764, o29x2736, o29x2737, o29x2750, o29x2765, o29x2492, o29x2494, o29x2738,
   o29x2726, o29x2621, o29x2739, o29x2751, o29x2729] q29x2f0Part0084 q29x2f0Part0085
    q29x2f0Part0086 q29x2f0Part0087)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0089 : Tree := (.split [o29x2511, o29x2518, o29x2562,
    o29x2563, o29x2695, o29x2460, o29x2523,
   o29x2696, o29x2697, o29x2698, o29x2468, o29x2526, o29x2699, o29x2529, o29x2623, o29x2700,
   o29x2701, o29x2642, o29x2549, o29x2702, o29x2638, o29x2703, o29x2599, o29x2573, o29x2704,
   o29x2705, o29x2706, o29x2607, o29x2707, o29x2550, o29x2580, o29x2708, o29x2709, o29x2710,
   o29x2591, o29x2582, o29x2503, o29x2711, o29x2712, o29x2713, o29x2714, o29x2715, o29x2716,
   o29x2717, o29x2718, o29x2719, o29x2720] q29x2f0Part0073 q29x2f0Part0078 q29x2f0Part0083
    q29x2f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0090 : Tree := (.leaf [o29x2563, o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0091 : Tree := (.leaf [o29x2805,o29x2806,o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0092 : Tree := (.leaf [o29x2805,o29x2808,o29x2724])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0093 : Tree := (.leaf [o29x2806,o29x2807,o29x2492])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0094 : Tree := (.split [o29x2511, o29x2798, o29x2733,
    o29x2518, o29x2695, o29x2749, o29x2696, o29x2736, o29x2699,
   o29x2799, o29x2623, o29x2754, o29x2800, o29x2801, o29x2802, o29x2757, o29x2803, o29x2804,
   o29x2729] q29x2f0Part0090 q29x2f0Part0091 q29x2f0Part0092 q29x2f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0095 : Tree := (.leaf [o29x2511,
   o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0096 : Tree := (.leaf [o29x2814,o29x2815,o29x2629,o29x2816])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0097 : Tree := (.leaf [o29x2815,o29x2629])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0098 : Tree := (.leaf [o29x2817,o29x2511,o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0099 : Tree := (.split [o29x2805, o29x2798, o29x2809,
    o29x2749, o29x2806, o29x2808, o29x2800, o29x2476,
   o29x2807, o29x2801, o29x2810, o29x2811, o29x2729, o29x2812, o29x2813] q29x2f0Part0095
    q29x2f0Part0096 q29x2f0Part0097 q29x2f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0100 : Tree := (.leaf [o29x2511, o29x2724, o29x2818,
    o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0101 : Tree := (.leaf
    [o29x2819,o29x2807,o29x2724,o29x2801,o29x2810])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0102 : Tree := (.leaf
    [o29x2820,o29x2761,o29x2819,o29x2807,o29x2724,o29x2803])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0103 : Tree := (.leaf
    [o29x2511,o29x2806,o29x2807,o29x2801,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0104 : Tree := (.split [o29x2805, o29x2798, o29x2809,
    o29x2518, o29x2749, o29x2808, o29x2800, o29x2476,
   o29x2811, o29x2815, o29x2812, o29x2813] q29x2f0Part0100 q29x2f0Part0101 q29x2f0Part0102
    q29x2f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0106 : Tree := (.leaf [o29x2821])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0107 : Tree := (.leaf [o29x2821])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0108 : Tree := (.leaf [o29x2822,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0109 : Tree := (.split
    [o29x2817,o29x2511,o29x2806,o29x2736,o29x2623,o29x2807,o29x2801,o29x2729] q29x2f0Part0105
    q29x2f0Part0106 q29x2f0Part0107 q29x2f0Part0108)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0110 : Tree := (.split [o29x2767, o29x2768, o29x2752,
    o29x2769, o29x2742, o29x2763, o29x2770, o29x2771,
   o29x2772, o29x2760, o29x2773, o29x2774, o29x2775, o29x2734, o29x2753, o29x2698, o29x2468,
   o29x2526, o29x2700, o29x2776, o29x2587, o29x2626, o29x2744, o29x2777, o29x2778, o29x2737,
   o29x2779, o29x2780, o29x2781, o29x2782, o29x2607, o29x2756, o29x2783, o29x2784, o29x2785,
   o29x2578, o29x2745, o29x2494, o29x2786, o29x2738, o29x2739, o29x2787, o29x2788, o29x2789,
   o29x2790, o29x2746, o29x2714, o29x2791, o29x2792, o29x2715, o29x2747, o29x2716, o29x2717,
   o29x2793, o29x2748, o29x2719, o29x2794, o29x2795, o29x2796, o29x2797, o29x2720] q29x2f0Part0094
    q29x2f0Part0099 q29x2f0Part0104 q29x2f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0111 : Tree := (.leaf [o29x2592, o29x2808, o29x2573])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0112 : Tree := (.leaf
    [o29x2798,o29x2758,o29x2825,o29x2826,o29x2808,o29x2778])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0113 : Tree := (.leaf [o29x2546,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0114 : Tree := (.leaf [o29x2758,o29x2825,o29x2778,o29x2738])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0115 : Tree := (.split [o29x2805, o29x2511, o29x2514,
    o29x2560, o29x2562, o29x2698, o29x2706, o29x2707, o29x2580,
   o29x2759, o29x2751] q29x2f0Part0111 q29x2f0Part0112 q29x2f0Part0113 q29x2f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0116 : Tree := (.leaf [o29x2511, o29x2560, o29x2707,
    o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0117 : Tree := (.leaf [o29x2809,o29x2819,o29x2803])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0118 : Tree := (.leaf [o29x2625,o29x2826,o29x2819,o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0119 : Tree := (.leaf [o29x2511,o29x2707])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0120 : Tree := (.split [o29x2805, o29x2798, o29x2820,
    o29x2758, o29x2825, o29x2772, o29x2698, o29x2808,
   o29x2800, o29x2609, o29x2778, o29x2811, o29x2815, o29x2759, o29x2738, o29x2794] q29x2f0Part0116
    q29x2f0Part0117 q29x2f0Part0118 q29x2f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0121 : Tree := (.leaf [o29x2546, o29x2511, o29x2706])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0122 : Tree := (.leaf [o29x2546,o29x2825,o29x2828,o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0123 : Tree := (.leaf
    [o29x2546,o29x2825,o29x2828,o29x2829,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0124 : Tree := (.leaf [o29x2511,o29x2825,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0125 : Tree := (.split [o29x2805, o29x2798, o29x2514,
    o29x2560, o29x2758, o29x2826, o29x2808, o29x2800,
   o29x2609, o29x2778, o29x2811, o29x2815, o29x2707, o29x2580, o29x2759, o29x2751, o29x2827]
    q29x2f0Part0121 q29x2f0Part0122 q29x2f0Part0123 q29x2f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0126 : Tree := (.leaf [o29x2513, o29x2514,
   o29x2751, o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0127 : Tree := (.leaf [o29x2805,o29x2798,o29x2820,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0128 : Tree := (.leaf
    [o29x2805,o29x2798,o29x2514,o29x2560,o29x2808,o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0129 : Tree := (.leaf
    [o29x2753,o29x2756,o29x2783,o29x2804,o29x2729])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0130 : Tree := (.split [o29x2511, o29x2758, o29x2771,
    o29x2772, o29x2698, o29x2736, o29x2623, o29x2800,
   o29x2778, o29x2607, o29x2707, o29x2550, o29x2759, o29x2738] q29x2f0Part0126 q29x2f0Part0127
    q29x2f0Part0128 q29x2f0Part0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0131 : Tree := (.split [o29x2732, o29x2768, o29x2733,
    o29x2769, o29x2518, o29x2742, o29x2760, o29x2695,
   o29x2749, o29x2460, o29x2696, o29x2697, o29x2775, o29x2734, o29x2468, o29x2699, o29x2529,
   o29x2700, o29x2743, o29x2597, o29x2587, o29x2610, o29x2476, o29x2744, o29x2737, o29x2780,
   o29x2570, o29x2724, o29x2603, o29x2757, o29x2745, o29x2494, o29x2786, o29x2824, o29x2710,
   o29x2739, o29x2790, o29x2712, o29x2713, o29x2746, o29x2714, o29x2715, o29x2747, o29x2716,
   o29x2717, o29x2793, o29x2748, o29x2728, o29x2719, o29x2812, o29x2797, o29x2813] q29x2f0Part0115
    q29x2f0Part0120 q29x2f0Part0125 q29x2f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0132 : Tree := (.leaf [o29x2762, o29x2822,
   o29x2695, o29x2741, o29x2704, o29x2708, o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0133 : Tree := (.leaf [o29x2817,o29x2822,o29x2776,o29x2704])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0134 : Tree := (.leaf [o29x2822, o29x2695, o29x2696,
    o29x2776, o29x2744, o29x2750, o29x2704, o29x2708,
   o29x2717, o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0135 : Tree := (.leaf [o29x2817,o29x2762,o29x2822,o29x2741])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0136 : Tree := (.split [o29x2834, o29x2561, o29x2458,
    o29x2734, o29x2464,
   o29x2468, o29x2754, o29x2599, o29x2835, o29x2715, o29x2804] q29x2f0Part0132 q29x2f0Part0133
    q29x2f0Part0134 q29x2f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0137 : Tree := (.leaf [o29x2561, o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0138 : Tree := (.leaf [o29x2836,o29x2717,o29x2823,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0139 : Tree := (.leaf [o29x2785,o29x2717,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0140 : Tree := (.leaf [o29x2837,o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0141 : Tree := (.split [o29x2817, o29x2834, o29x2822,
    o29x2734, o29x2468, o29x2776, o29x2754, o29x2587,
   o29x2744, o29x2807, o29x2599, o29x2784] q29x2f0Part0137 q29x2f0Part0138 q29x2f0Part0139
    q29x2f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0142 : Tree := (.leaf [o29x2561, o29x2743, o29x2708])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0143 : Tree := (.leaf
    [o29x2743,o29x2778,o29x2807,o29x2783,o29x2784,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0144 : Tree := (.leaf [o29x2733,o29x2743,o29x2778,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0145 : Tree := (.leaf [o29x2817,o29x2561,o29x2822,o29x2784])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0146 : Tree := (.split [o29x2769, o29x2834, o29x2518,
    o29x2563, o29x2695, o29x2696, o29x2734, o29x2468,
   o29x2776, o29x2754, o29x2587, o29x2744, o29x2790, o29x2746, o29x2715, o29x2717, o29x2804,
   o29x2720] q29x2f0Part0142 q29x2f0Part0143 q29x2f0Part0144 q29x2f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0147 : Tree := (.leaf [o29x2762, o29x2458, o29x2741])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0148 : Tree := (.leaf [o29x2837,o29x2838])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0149 : Tree := (.leaf [o29x2458,o29x2468,o29x2587,o29x2784])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0150 : Tree := (.leaf [o29x2837,o29x2838])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0151 : Tree := (.split [o29x2817, o29x2834, o29x2561,
    o29x2822, o29x2734, o29x2464, o29x2776, o29x2754,
   o29x2599] q29x2f0Part0147 q29x2f0Part0148 q29x2f0Part0149 q29x2f0Part0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0152 : Tree := (.split [o29x2732, o29x2511, o29x2798,
    o29x2636, o29x2752, o29x2742, o29x2771, o29x2774,
   o29x2697, o29x2722, o29x2753, o29x2698, o29x2806, o29x2736, o29x2526, o29x2699, o29x2623,
   o29x2700, o29x2703, o29x2831, o29x2737, o29x2779, o29x2801, o29x2755, o29x2492, o29x2494,
   o29x2738, o29x2832, o29x2621, o29x2739, o29x2833, o29x2591, o29x2714, o29x2716, o29x2748,
   o29x2718, o29x2506, o29x2729] q29x2f0Part0136 q29x2f0Part0141 q29x2f0Part0146
    q29x2f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0153 : Tree := (.split [o29x2650, o29x2557, o29x2651,
    o29x2559, o29x2593, o29x2652, o29x2653, o29x2654,
   o29x2456, o29x2655, o29x2656, o29x2547, o29x2657, o29x2658, o29x2659, o29x2467, o29x2660,
   o29x2598, o29x2606, o29x2473, o29x2661, o29x2662, o29x2663, o29x2664, o29x2479, o29x2665,
   o29x2666, o29x2667, o29x2668, o29x2669, o29x2670, o29x2601, o29x2671, o29x2672, o29x2602,
   o29x2673, o29x2674, o29x2590, o29x2608, o29x2675, o29x2676, o29x2677, o29x2605, o29x2678,
   o29x2679, o29x2680, o29x2681, o29x2682, o29x2683, o29x2612, o29x2684, o29x2685, o29x2584,
   o29x2686, o29x2687, o29x2688, o29x2689, o29x2690, o29x2505, o29x2691, o29x2692, o29x2693,
   o29x2694] q29x2f0Part0089 q29x2f0Part0110 q29x2f0Part0131 q29x2f0Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0154 : Tree := (.leaf [o29x2868, o29x2535])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0155 : Tree := (.leaf [o29x2464,o29x2606,o29x2638,o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0156 : Tree := (.leaf [o29x2868,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0157 : Tree := (.leaf [o29x2517,o29x2464,o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0158 : Tree := (.split [o29x2545, o29x2864, o29x2455,
    o29x2458,
   o29x2826, o29x2865, o29x2866, o29x2867, o29x2503] q29x2f0Part0154 q29x2f0Part0155
    q29x2f0Part0156 q29x2f0Part0157)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0159 : Tree := (.leaf [o29x2545, o29x2455, o29x2865,
    o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0160 : Tree := (.leaf [o29x2769,o29x2660,o29x2872,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0161 : Tree := (.leaf
    [o29x2660,o29x2874,o29x2872,o29x2873,o29x2875,o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0162 : Tree := (.leaf [o29x2455,o29x2660,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0163 : Tree := (.split [o29x2733, o29x2864, o29x2652,
    o29x2870, o29x2655, o29x2826, o29x2547, o29x2866,
   o29x2867, o29x2606, o29x2638, o29x2828, o29x2815, o29x2782, o29x2551, o29x2871, o29x2608,
   o29x2618] q29x2f0Part0159 q29x2f0Part0160 q29x2f0Part0161 q29x2f0Part0162)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0164 : Tree := (.leaf [o29x2868, o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0165 : Tree := (.leaf [o29x2873,o29x2608,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0166 : Tree := (.leaf [o29x2877,o29x2608,o29x2878,o29x2618])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0167 : Tree := (.leaf [o29x2455,o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0168 : Tree := (.split [o29x2545, o29x2864, o29x2826,
    o29x2865, o29x2866, o29x2867, o29x2606, o29x2638,
   o29x2828, o29x2874, o29x2503, o29x2869] q29x2f0Part0164 q29x2f0Part0165 q29x2f0Part0166
    q29x2f0Part0167)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0169 : Tree := (.leaf [o29x2545, o29x2517, o29x2865,
    o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0170 : Tree := (.leaf [o29x2870, o29x2655, o29x2865,
    o29x2866, o29x2828, o29x2608, o29x2618, o29x2879,
   o29x2544, o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0171 : Tree := (.leaf [o29x2545,o29x2865,o29x2866,o29x2879])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0172 : Tree := (.leaf
    [o29x2517,o29x2870,o29x2865,o29x2475,o29x2618,o29x2879,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0173 : Tree := (.split [o29x2864, o29x2455, o29x2458,
    o29x2826, o29x2464, o29x2867, o29x2638, o29x2574,
   o29x2551, o29x2871, o29x2503] q29x2f0Part0169 q29x2f0Part0170 q29x2f0Part0171
    q29x2f0Part0172)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0174 : Tree := (.split [o29x2592, o29x2453, o29x2624,
    o29x2634, o29x2454, o29x2854, o29x2457,
   o29x2855, o29x2522, o29x2619, o29x2529, o29x2567, o29x2532, o29x2856, o29x2549, o29x2471,
   o29x2533, o29x2534, o29x2474, o29x2857, o29x2858, o29x2627, o29x2483, o29x2484, o29x2617,
   o29x2859, o29x2486, o29x2488, o29x2611, o29x2490, o29x2860, o29x2492, o29x2493, o29x2861,
   o29x2862, o29x2506, o29x2507, o29x2863] q29x2f0Part0158 q29x2f0Part0163 q29x2f0Part0168
    q29x2f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0175 : Tree := (.leaf [o29x2856, o29x2871, o29x2493,
   o29x2875, o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0176 : Tree := (.leaf
    [o29x2893,o29x2624,o29x2559,o29x2593,o29x2894,o29x2671])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0177 : Tree := (.leaf [o29x2893,o29x2624,o29x2895,o29x2894])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0178 : Tree := (.leaf [o29x2650,o29x2559,o29x2671,o29x2493])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0179 : Tree := (.split [o29x2453, o29x2889, o29x2619,
    o29x2890, o29x2567, o29x2891, o29x2549, o29x2534, o29x2872,
   o29x2690, o29x2691, o29x2730, o29x2692, o29x2863] q29x2f0Part0175 q29x2f0Part0176
    q29x2f0Part0177 q29x2f0Part0178)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0180 : Tree := (.leaf [o29x2453, o29x2898, o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0181 : Tree := (.leaf
    [o29x2767,o29x2898,o29x2744,o29x2899,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0182 : Tree := (.leaf [o29x2767,o29x2898,o29x2900,o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0183 : Tree := (.leaf [o29x2767,o29x2453,o29x2901])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0184 : Tree := (.split [o29x2805, o29x2624, o29x2559,
    o29x2593, o29x2889, o29x2734, o29x2891, o29x2894,
   o29x2872, o29x2662, o29x2671, o29x2674, o29x2896, o29x2897, o29x2505, o29x2691, o29x2692]
    q29x2f0Part0180 q29x2f0Part0181 q29x2f0Part0182 q29x2f0Part0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0185 : Tree := (.leaf [o29x2453, o29x2692])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0186 : Tree := (.leaf [o29x2903,o29x2734,o29x2900,o29x2896])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0187 : Tree := (.leaf [o29x2904,o29x2900,o29x2905])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0188 : Tree := (.leaf [o29x2453,o29x2593,o29x2671,o29x2692])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0189 : Tree := (.split [o29x2805, o29x2624, o29x2895,
    o29x2889, o29x2898, o29x2890, o29x2891, o29x2894,
   o29x2549, o29x2872, o29x2662, o29x2902, o29x2897, o29x2790, o29x2691, o29x2863] q29x2f0Part0185
    q29x2f0Part0186 q29x2f0Part0187 q29x2f0Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0190 : Tree := (.leaf [o29x2889, o29x2898, o29x2872,
    o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0191 : Tree := (.leaf [o29x2767,o29x2894])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0192 : Tree := (.leaf
    [o29x2624,o29x2889,o29x2898,o29x2734,o29x2894,o29x2872])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0193 : Tree := (.leaf [o29x2732,o29x2894,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0194 : Tree := (.split [o29x2893, o29x2453, o29x2559,
    o29x2593, o29x2460, o29x2549, o29x2671, o29x2901,
   o29x2505, o29x2691, o29x2692] q29x2f0Part0190 q29x2f0Part0191 q29x2f0Part0192
    q29x2f0Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0195 : Tree := (.split [o29x2592, o29x2880, o29x2733,
    o29x2769, o29x2652, o29x2870, o29x2562, o29x2654,
   o29x2655, o29x2855, o29x2881, o29x2826, o29x2522, o29x2761, o29x2699, o29x2529, o29x2532,
   o29x2660, o29x2598, o29x2606, o29x2638, o29x2828, o29x2858, o29x2663, o29x2882, o29x2600,
   o29x2617, o29x2883, o29x2815, o29x2884, o29x2601, o29x2488, o29x2782, o29x2611, o29x2873,
   o29x2551, o29x2608, o29x2675, o29x2860, o29x2745, o29x2605, o29x2885, o29x2786, o29x2886,
   o29x2887, o29x2685, o29x2711, o29x2688, o29x2888, o29x2719, o29x2507, o29x2812] q29x2f0Part0179
    q29x2f0Part0184 q29x2f0Part0189 q29x2f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0196 : Tree := (.leaf [o29x2865, o29x2878])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0197 : Tree := (.leaf [o29x2888])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0198 : Tree := (.leaf [o29x2878])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0200 : Tree := (.split [o29x2545, o29x2453,
   o29x2567, o29x2533, o29x2534, o29x2874, o29x2493, o29x2861] q29x2f0Part0196 q29x2f0Part0197
    q29x2f0Part0198 q29x2f0Part0199)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0201 : Tree := (.leaf [o29x2453, o29x2533, o29x2874,
    o29x2493,
   o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0202 : Tree := (.leaf
    [o29x2760,o29x2895,o29x2874,o29x2900,o29x2905,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0203 : Tree := (.leaf
    [o29x2874,o29x2900,o29x2861,o29x2711,o29x2917])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0204 : Tree := (.leaf [o29x2453,o29x2493,o29x2711,o29x2918])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0205 : Tree := (.split [o29x2893, o29x2624, o29x2904,
    o29x2652, o29x2654, o29x2891, o29x2894, o29x2882,
   o29x2885, o29x2786, o29x2897, o29x2790] q29x2f0Part0201 q29x2f0Part0202 q29x2f0Part0203
    q29x2f0Part0204)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0206 : Tree := (.leaf [o29x2545,
   o29x2453, o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0207 : Tree := (.leaf [o29x2790,o29x2919])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0208 : Tree := (.leaf [o29x2920,o29x2921,o29x2790,o29x2919])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0209 : Tree := (.leaf [o29x2453,o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0210 : Tree := (.split [o29x2893, o29x2624, o29x2904,
    o29x2654, o29x2891, o29x2894, o29x2533, o29x2874,
   o29x2664, o29x2493, o29x2885, o29x2786, o29x2861, o29x2917, o29x2897] q29x2f0Part0206
    q29x2f0Part0207 q29x2f0Part0208 q29x2f0Part0209)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0211 : Tree := (.leaf [o29x2533, o29x2874, o29x2924])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0212 : Tree := (.leaf [o29x2893,o29x2894,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0213 : Tree := (.leaf [o29x2893,o29x2533,o29x2874])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0214 : Tree := (.leaf [o29x2547,o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0215 : Tree := (.split [o29x2453, o29x2624, o29x2769,
    o29x2652, o29x2870, o29x2654, o29x2655, o29x2922,
   o29x2529, o29x2567, o29x2867, o29x2891, o29x2534, o29x2905, o29x2871, o29x2493, o29x2861,
   o29x2923, o29x2888] q29x2f0Part0211 q29x2f0Part0212 q29x2f0Part0213 q29x2f0Part0214)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0216 : Tree := (.split [o29x2546, o29x2880, o29x2634,
    o29x2733, o29x2854, o29x2881, o29x2826, o29x2522,
   o29x2586, o29x2619, o29x2906, o29x2761, o29x2890, o29x2907, o29x2532, o29x2866, o29x2606,
   o29x2856, o29x2549, o29x2471, o29x2638, o29x2828, o29x2908, o29x2858, o29x2872, o29x2627,
   o29x2661, o29x2617, o29x2909, o29x2815, o29x2910, o29x2488, o29x2782, o29x2911, o29x2912,
   o29x2489, o29x2611, o29x2873, o29x2551, o29x2608, o29x2675, o29x2860, o29x2745, o29x2618,
   o29x2902, o29x2680, o29x2913, o29x2886, o29x2887, o29x2914, o29x2875, o29x2915, o29x2869,
   o29x2916, o29x2719, o29x2507, o29x2892, o29x2812, o29x2863] q29x2f0Part0200 q29x2f0Part0205
    q29x2f0Part0210 q29x2f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0217 : Tree := (.leaf [o29x2634, o29x2826, o29x2722,
    o29x2475, o29x2572, o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0218 : Tree := (.leaf
    [o29x2826,o29x2722,o29x2660,o29x2598,o29x2928,o29x2573,o29x2590,o29x2605])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0219 : Tree := (.leaf
    [o29x2634,o29x2826,o29x2660,o29x2598,o29x2928,o29x2828])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0220 : Tree := (.leaf [o29x2558, o29x2634, o29x2722,
    o29x2660, o29x2598, o29x2475, o29x2573, o29x2590,
   o29x2605, o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0221 : Tree := (.split [o29x2592, o29x2559, o29x2454,
    o29x2517, o29x2455,
   o29x2457, o29x2458, o29x2586, o29x2464, o29x2926, o29x2534, o29x2613, o29x2484, o29x2617,
   o29x2725, o29x2671, o29x2493, o29x2544, o29x2927, o29x2506, o29x2507, o29x2863] q29x2f0Part0217
    q29x2f0Part0218 q29x2f0Part0219 q29x2f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0222 : Tree := (.leaf [o29x2454, o29x2458, o29x2534,
    o29x2828, o29x2493,
   o29x2582, o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0223 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0224 : Tree := (.leaf [o29x2522,o29x2534,o29x2828,o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0225 : Tree := (.leaf [o29x2511,o29x2457,o29x2722])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0226 : Tree := (.split [o29x2592, o29x2650, o29x2559,
    o29x2769, o29x2593, o29x2654, o29x2760, o29x2826,
   o29x2761, o29x2598, o29x2606, o29x2613, o29x2671, o29x2782, o29x2860, o29x2685, o29x2711,
   o29x2888, o29x2719, o29x2691] q29x2f0Part0222 q29x2f0Part0223 q29x2f0Part0224
    q29x2f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0227 : Tree := (.leaf [o29x2559, o29x2634, o29x2769,
    o29x2455, o29x2867,
   o29x2862, o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0228 : Tree := (.leaf
    [o29x2559,o29x2769,o29x2654,o29x2889,o29x2606,o29x2671,o29x2711,o29x2888,o29x2691])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0229 : Tree := (.leaf [o29x2634, o29x2769, o29x2654,
    o29x2867, o29x2606, o29x2856, o29x2711, o29x2862,
   o29x2888, o29x2506, o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0230 : Tree := (.leaf [o29x2559, o29x2769, o29x2455,
    o29x2594, o29x2484, o29x2573, o29x2671, o29x2544,
   o29x2711, o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0231 : Tree := (.split [o29x2592, o29x2454, o29x2457,
    o29x2826, o29x2522, o29x2660, o29x2598, o29x2928,
   o29x2534, o29x2828, o29x2858, o29x2617, o29x2782, o29x2873, o29x2860, o29x2493, o29x2685,
   o29x2719, o29x2507, o29x2863] q29x2f0Part0227 q29x2f0Part0228 q29x2f0Part0229
    q29x2f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0232 : Tree := (.leaf [o29x2592, o29x2558,
   o29x2534, o29x2475, o29x2613, o29x2484, o29x2540, o29x2494, o29x2506, o29x2507])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0233 : Tree := (.leaf [o29x2592,o29x2511,o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0234 : Tree := (.leaf [o29x2592, o29x2769, o29x2826,
    o29x2606, o29x2928, o29x2534, o29x2613, o29x2484,
   o29x2617, o29x2506, o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0235 : Tree := (.leaf
    [o29x2511,o29x2650,o29x2606,o29x2589,o29x2492,o29x2506])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0236 : Tree := (.split [o29x2559, o29x2454, o29x2593,
    o29x2561, o29x2455, o29x2594, o29x2457, o29x2458,
   o29x2722, o29x2464, o29x2598, o29x2568, o29x2573, o29x2725, o29x2607, o29x2590, o29x2605,
   o29x2493, o29x2726, o29x2591, o29x2612, o29x2685, o29x2711] q29x2f0Part0232 q29x2f0Part0233
    q29x2f0Part0234 q29x2f0Part0235)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0237 : Tree := (.split [o29x2453, o29x2652, o29x2870,
    o29x2562, o29x2653, o29x2655, o29x2855, o29x2460,
   o29x2547, o29x2659, o29x2698, o29x2467, o29x2468, o29x2565, o29x2699, o29x2529, o29x2567,
   o29x2532, o29x2549, o29x2471, o29x2638, o29x2474, o29x2477, o29x2599, o29x2724, o29x2600,
   o29x2486, o29x2487, o29x2884, o29x2601, o29x2488, o29x2611, o29x2551, o29x2608, o29x2490,
   o29x2745, o29x2618, o29x2925, o29x2502, o29x2879, o29x2503, o29x2901, o29x2690, o29x2505,
   o29x2730, o29x2692, o29x2876] q29x2f0Part0221 q29x2f0Part0226 q29x2f0Part0231
    q29x2f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0238 : Tree := (.split [o29x2557, o29x2513, o29x2651,
    o29x2514, o29x2560, o29x2518, o29x2563, o29x2656,
   o29x2564, o29x2749, o29x2523, o29x2461, o29x2696, o29x2657, o29x2743, o29x2597, o29x2587,
   o29x2701, o29x2642, o29x2626, o29x2609, o29x2610, o29x2476, o29x2839, o29x2569, o29x2570,
   o29x2840, o29x2841, o29x2536, o29x2842, o29x2843, o29x2635, o29x2602, o29x2603, o29x2616,
   o29x2707, o29x2550, o29x2580, o29x2759, o29x2497, o29x2844, o29x2845, o29x2581, o29x2846,
   o29x2641, o29x2583, o29x2622, o29x2847, o29x2848, o29x2686, o29x2849, o29x2712, o29x2751,
   o29x2830, o29x2727, o29x2850, o29x2717, o29x2793, o29x2851, o29x2728, o29x2852, o29x2795,
   o29x2853] q29x2f0Part0174 q29x2f0Part0195 q29x2f0Part0216 q29x2f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0239 : Tree := (.leaf [o29x2946, o29x2648, o29x2645,
    o29x2647])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0240 : Tree := (.leaf [o29x2700,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0241 : Tree := (.leaf [o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0242 : Tree := (.leaf
    [o29x2947,o29x2946,o29x2948,o29x2648,o29x2949,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0243 : Tree := (.split [o29x2516, o29x2460,
   o29x2467, o29x2480, o29x2649, o29x2500] q29x2f0Part0239 q29x2f0Part0240 q29x2f0Part0241
    q29x2f0Part0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0244 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0245 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0246 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0247 : Tree := (.leaf [o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0248 : Tree := (.split [o29x2563, o29x2460, o29x2547,
    o29x2698, o29x2736, o29x2623, o29x2700, o29x2950,
   o29x2948, o29x2502, o29x2612, o29x2685] q29x2f0Part0244 q29x2f0Part0245 q29x2f0Part0246
    q29x2f0Part0247)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0250 : Tree := (.leaf [o29x2736,o29x2623,o29x2606,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0251 : Tree := (.leaf
    [o29x2463,o29x2736,o29x2623,o29x2567,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0252 : Tree := (.leaf [o29x2736,o29x2623,o29x2649,o29x2685])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0253 : Tree := (.split
    [o29x2563,o29x2460,o29x2547,o29x2698,o29x2467,o29x2700,o29x2502,o29x2612] q29x2f0Part0249
    q29x2f0Part0250 q29x2f0Part0251 q29x2f0Part0252)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0254 : Tree := (.leaf [o29x2516, o29x2946,
   o29x2467, o29x2953])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0255 : Tree := (.leaf
    [o29x2650,o29x2563,o29x2806,o29x2950,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0256 : Tree := (.leaf
    [o29x2563,o29x2467,o29x2806,o29x2623,o29x2502])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0257 : Tree := (.leaf [o29x2946,o29x2806,o29x2949,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0258 : Tree := (.split [o29x2947, o29x2736, o29x2951,
    o29x2948, o29x2952, o29x2612] q29x2f0Part0254 q29x2f0Part0255 q29x2f0Part0256
    q29x2f0Part0257)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0259 : Tree := (.split [o29x2553, o29x2510, o29x2453,
    o29x2514,
   o29x2559, o29x2454, o29x2554, o29x2643, o29x2637, o29x2653, o29x2459, o29x2468, o29x2943,
   o29x2944, o29x2470, o29x2471, o29x2477, o29x2484, o29x2945] q29x2f0Part0243 q29x2f0Part0248
    q29x2f0Part0253 q29x2f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0260 : Tree := (.leaf [o29x2486])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0261 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0262 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0263 : Tree := (.leaf [o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0264 : Tree := (.split [o29x2453, o29x2459, o29x2460,
    o29x2944, o29x2835, o29x2715, o29x2508] q29x2f0Part0260 q29x2f0Part0261 q29x2f0Part0262
    q29x2f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0265 : Tree := (.leaf [o29x2817,o29x2732,o29x2752,o29x2663])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0266 : Tree := (.leaf [o29x2740, o29x2459, o29x2966,
    o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0267 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0268 : Tree := (.leaf [o29x2740,o29x2686,o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0269 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0270 : Tree := (.split [o29x2732, o29x2752, o29x2606,
    o29x2662, o29x2739, o29x2835, o29x2687, o29x2715,
   o29x2505] q29x2f0Part0266 q29x2f0Part0267 q29x2f0Part0268 q29x2f0Part0269)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0271 : Tree := (.leaf [o29x2817,o29x2767,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0272 : Tree := (.split [o29x2553, o29x2650, o29x2798,
    o29x2651, o29x2559, o29x2643, o29x2762, o29x2652,
   o29x2653, o29x2742, o29x2763, o29x2903, o29x2954, o29x2699, o29x2623, o29x2700, o29x2661,
   o29x2737, o29x2779, o29x2955, o29x2956, o29x2612, o29x2957, o29x2958, o29x2685, o29x2919,
   o29x2959, o29x2690, o29x2716, o29x2960, o29x2961, o29x2962, o29x2963, o29x2964, o29x2965]
    q29x2f0Part0264 q29x2f0Part0265 q29x2f0Part0270 q29x2f0Part0271)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0273 : Tree := (.leaf [o29x2637, o29x2567, o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0274 : Tree := (.leaf [o29x2650,o29x2637])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0275 : Tree := (.leaf
    [o29x2637,o29x2567,o29x2606,o29x2600,o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0276 : Tree := (.leaf [o29x2637,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0277 : Tree := (.split [o29x2510, o29x2771, o29x2459,
   o29x2736, o29x2943, o29x2665, o29x2484, o29x2969] q29x2f0Part0273 q29x2f0Part0274
    q29x2f0Part0275 q29x2f0Part0276)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0278 : Tree := (.leaf [o29x2459, o29x2970])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0279 : Tree := (.leaf [o29x2662,o29x2739,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0280 : Tree := (.leaf [o29x2662,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0281 : Tree := (.leaf [o29x2459,o29x2662,o29x2739])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0282 : Tree := (.split [o29x2732, o29x2650, o29x2736,
    o29x2598, o29x2606, o29x2737, o29x2966, o29x2959,
   o29x2712, o29x2689, o29x2716] q29x2f0Part0278 q29x2f0Part0279 q29x2f0Part0280
    q29x2f0Part0281)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0283 : Tree := (.leaf [o29x2510, o29x2536])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0284 : Tree := (.leaf [o29x2732,o29x2662,o29x2663,o29x2716])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0285 : Tree := (.leaf [o29x2453,o29x2536,o29x2716,o29x2717])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0286 : Tree := (.leaf [o29x2453,o29x2943,o29x2957,o29x2960])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0287 : Tree := (.split [o29x2650, o29x2560, o29x2721,
    o29x2459, o29x2463, o29x2944, o29x2597, o29x2598,
   o29x2606, o29x2486, o29x2710, o29x2503, o29x2686, o29x2712, o29x2970, o29x2688, o29x2728,
   o29x2731] q29x2f0Part0283 q29x2f0Part0284 q29x2f0Part0285 q29x2f0Part0286)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0288 : Tree := (.leaf [o29x2510, o29x2637])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0289 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0290 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0291 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0292 : Tree := (.split [o29x2453, o29x2650, o29x2643,
    o29x2763, o29x2459, o29x2736, o29x2971, o29x2943,
   o29x2944, o29x2486, o29x2957, o29x2727, o29x2960, o29x2731] q29x2f0Part0288 q29x2f0Part0289
    q29x2f0Part0290 q29x2f0Part0291)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0293 : Tree := (.split [o29x2553, o29x2740, o29x2651,
    o29x2514, o29x2559, o29x2593, o29x2455, o29x2653,
   o29x2563, o29x2460, o29x2547, o29x2658, o29x2698, o29x2699, o29x2623, o29x2700, o29x2702,
   o29x2472, o29x2723, o29x2477, o29x2950, o29x2479, o29x2840, o29x2667, o29x2766, o29x2502,
   o29x2612, o29x2835, o29x2684, o29x2685, o29x2967, o29x2968, o29x2715, o29x2690, o29x2916,
   o29x2504, o29x2505, o29x2508, o29x2964, o29x2509] q29x2f0Part0277 q29x2f0Part0282
    q29x2f0Part0287 q29x2f0Part0292)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0294 : Tree := (.leaf [o29x2951])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0295 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0296 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0297 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0298 : Tree := (.split [o29x2510, o29x2637, o29x2949]
    q29x2f0Part0294 q29x2f0Part0295 q29x2f0Part0296 q29x2f0Part0297)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0299 : Tree := (.leaf [o29x2817,o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0300 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0301 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0303 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0304 : Tree := (.split
    [o29x2767,o29x2563,o29x2698,o29x2470,o29x2950,o29x2715,o29x2690] q29x2f0Part0300
    q29x2f0Part0301 q29x2f0Part0302 q29x2f0Part0303)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0305 : Tree := (.leaf [o29x2817,o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0306 : Tree := (.split [o29x2553, o29x2453, o29x2650,
    o29x2972, o29x2559, o29x2973, o29x2643, o29x2762,
   o29x2652, o29x2947, o29x2653, o29x2742, o29x2974, o29x2954, o29x2975, o29x2838, o29x2806,
   o29x2736, o29x2971, o29x2699, o29x2976, o29x2943, o29x2944, o29x2700, o29x2977, o29x2471,
   o29x2750, o29x2978, o29x2952, o29x2945, o29x2612, o29x2960, o29x2508, o29x2961] q29x2f0Part0298
    q29x2f0Part0299 q29x2f0Part0304 q29x2f0Part0305)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0307 : Tree := (.split [o29x2511, o29x2636, o29x2561,
    o29x2562, o29x2595, o29x2456, o29x2929, o29x2596,
   o29x2458, o29x2461, o29x2722, o29x2464, o29x2526, o29x2566, o29x2930, o29x2548, o29x2931,
   o29x2642, o29x2932, o29x2638, o29x2703, o29x2839, o29x2741, o29x2664, o29x2599, o29x2933,
   o29x2573, o29x2934, o29x2644, o29x2577, o29x2579, o29x2492, o29x2580, o29x2540, o29x2494,
   o29x2709, o29x2935, o29x2832, o29x2621, o29x2936, o29x2591, o29x2582, o29x2937, o29x2583,
   o29x2646, o29x2938, o29x2714, o29x2939, o29x2940, o29x2792, o29x2718, o29x2506, o29x2941,
   o29x2507, o29x2729, o29x2693, o29x2942] q29x2f0Part0259 q29x2f0Part0272 q29x2f0Part0293
    q29x2f0Part0306)
/-- Generated certificate helper. -/
noncomputable def q29x2f0Part0308 : Tree := (.split [] q29x2f0Part0068 q29x2f0Part0153
    q29x2f0Part0238 q29x2f0Part0307)

/-- Generated certificate tree. -/
noncomputable def q29x2f0 : Tree := q29x2f0Part0308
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
