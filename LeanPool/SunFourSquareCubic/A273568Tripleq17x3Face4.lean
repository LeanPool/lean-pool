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


/-- Subdivision tree `q17x3f4` for the tripleq17x3face4 case. -/
noncomputable def q17x3f4_part_0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0002 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0003 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0004 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0005 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0006 : Tree := (.split [o17x2512, o17x2593, o17x2735,
    o17x2446, o17x2794,
   o17x2994, o17x2401, o17x2817, o17x2605] q17x3f4_part_0002 q17x3f4_part_0003 q17x3f4_part_0004
    q17x3f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0007 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0008 : Tree := (.leaf
    [o17x2764,o17x2428,o17x2392,o17x2867,o17x2508])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0009 : Tree := (.leaf
    [o17x2592,o17x2594,o17x2489,o17x2817,o17x2620])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0010 : Tree := (.leaf [o17x2592,o17x2594,o17x2768])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0011 : Tree := (.split [o17x2396, o17x2398, o17x2399,
    o17x2994, o17x2401, o17x2871, o17x2583, o17x2548,
   o17x2774, o17x2602, o17x2415, o17x2952, o17x2493, o17x2359, o17x2804, o17x2807] q17x3f4_part_0007
    q17x3f4_part_0008 q17x3f4_part_0009 q17x3f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0012 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0013 : Tree := (.leaf [o17x2410,o17x2448])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0014 : Tree := (.leaf [o17x2567])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0016 : Tree := (.split [o17x2592, o17x2593, o17x2657,
    o17x2840, o17x2594, o17x2794, o17x2886, o17x2817,
   o17x2605, o17x2807, o17x2676] q17x3f4_part_0012 q17x3f4_part_0013 q17x3f4_part_0014
    q17x3f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0017 : Tree := (.leaf [o17x2593, o17x2446, o17x2774,
    o17x2817, o17x2997,
   o17x2807])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0018 : Tree := (.leaf
    [o17x2396,o17x2548,o17x2774,o17x2817,o17x2807])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0019 : Tree := (.leaf
    [o17x2593,o17x2657,o17x2658,o17x2794,o17x2630,o17x2817,o17x2838])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0020 : Tree := (.leaf [o17x2658, o17x2545, o17x2630,
    o17x2774, o17x2817, o17x2855, o17x2998, o17x2769,
   o17x2838, o17x2999])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0021 : Tree := (.split [o17x2592, o17x2594, o17x2398,
    o17x2768, o17x2602, o17x2605, o17x2608, o17x2995,
   o17x2996, o17x2410, o17x2676] q17x3f4_part_0017 q17x3f4_part_0018 q17x3f4_part_0019
    q17x3f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0022 : Tree := (.split [o17x2779, o17x2816, o17x2797,
    o17x2597, o17x2887, o17x2515, o17x2808, o17x2771,
   o17x2800, o17x2818, o17x2990, o17x2991, o17x2518, o17x2490, o17x2550, o17x2782, o17x2552,
   o17x2951, o17x2491, o17x2405, o17x2813, o17x2809, o17x2784, o17x2773, o17x2785, o17x2832,
   o17x2836, o17x2992, o17x2746, o17x2539, o17x2892, o17x2845, o17x2993, o17x2847, o17x2409,
   o17x2371, o17x2449, o17x2850] q17x3f4_part_0006 q17x3f4_part_0011 q17x3f4_part_0016
    q17x3f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0023 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0024 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0025 : Tree := (.leaf [o17x2592,o17x2594,o17x2490,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0026 : Tree := (.leaf
    [o17x2377,o17x2594,o17x2963,o17x2912,o17x2490,o17x2491,o17x2392,o17x2506])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0027 : Tree := (.split [o17x2396, o17x2779, o17x2816,
    o17x2401, o17x2583, o17x2768, o17x2548, o17x2991,
   o17x2782, o17x2552, o17x2415, o17x2493, o17x2359, o17x2773, o17x2785, o17x2832, o17x2804,
   o17x2508, o17x2371, o17x2449, o17x2807, o17x2850] q17x3f4_part_0023 q17x3f4_part_0024
    q17x3f4_part_0025 q17x3f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0028 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0029 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0030 : Tree := (.leaf [o17x2779,o17x2785])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0031 : Tree := (.leaf [o17x2414,o17x2604])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0032 : Tree := (.split [o17x2396, o17x2914, o17x2377,
    o17x2342, o17x2344, o17x2400, o17x2912, o17x2955] q17x3f4_part_0028 q17x3f4_part_0029
    q17x3f4_part_0030 q17x3f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0033 : Tree := (.leaf [o17x2396, o17x2548])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0034 : Tree := (.leaf [o17x2396,o17x2377,o17x2548])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0035 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0036 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0037 : Tree := (.split [o17x2592, o17x2594, o17x2816,
    o17x2963, o17x2596, o17x2768, o17x2564, o17x2737,
   o17x2782, o17x2491, o17x2605, o17x2608, o17x2845, o17x2769, o17x2890, o17x2838, o17x2371,
   o17x2931, o17x2676] q17x3f4_part_0033 q17x3f4_part_0034 q17x3f4_part_0035 q17x3f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0038 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0039 : Tree := (.leaf [o17x2344,o17x2400])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0040 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0041 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0042 : Tree := (.split [o17x2914, o17x2377, o17x2342,
    o17x2816, o17x2548, o17x2912, o17x3008, o17x2990,
   o17x3009, o17x2604, o17x2955, o17x2605, o17x2729] q17x3f4_part_0038 q17x3f4_part_0039
    q17x3f4_part_0040 q17x3f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0043 : Tree := (.split [o17x2398, o17x2994, o17x2795,
    o17x2797, o17x2938, o17x2514, o17x2887, o17x2774,
   o17x2771, o17x2800, o17x2888, o17x2602, o17x2550, o17x2951, o17x2952, o17x2954, o17x2428,
   o17x2610, o17x3000, o17x3001, o17x2995, o17x2746, o17x3002, o17x3003, o17x2365, o17x3004,
   o17x2847, o17x3005, o17x3006, o17x2409, o17x2410, o17x2999, o17x2576, o17x3007, o17x2821]
    q17x3f4_part_0027 q17x3f4_part_0032 q17x3f4_part_0037 q17x3f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0044 : Tree := (.split [o17x2763, o17x2397, o17x2378,
    o17x2780, o17x2777, o17x2798, o17x2799,
    o17x2584, o17x2982, o17x2953, o17x2586, o17x2983, o17x2802, o17x2837, o17x2834, o17x2984,
    o17x2526, o17x2985, o17x2986, o17x2987, o17x2805, o17x2988, o17x2828, o17x2455, o17x2589,
    o17x2989, o17x2814, o17x2575, o17x2793, o17x2835] q17x3f4_part_0000 q17x3f4_part_0001
    q17x3f4_part_0022 q17x3f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0045 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0046 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0047 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0048 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0049 : Tree := (.leaf [o17x2348, o17x2414, o17x2887,
    o17x2988])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0050 : Tree := (.leaf [o17x2580,o17x2414,o17x2988])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0051 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0052 : Tree := (.leaf [o17x2580,o17x2887,o17x2775,o17x3014])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0053 : Tree := (.split [o17x2714, o17x2400, o17x2378,
    o17x2780, o17x2453, o17x2990, o17x2586, o17x2742,
   o17x3013, o17x2605, o17x2793] q17x3f4_part_0049 q17x3f4_part_0050 q17x3f4_part_0051
    q17x3f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0054 : Tree := (.leaf [o17x2400,
   o17x2414, o17x2462, o17x2925])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0055 : Tree := (.leaf [o17x2400,o17x2414,o17x2462,o17x2925])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0056 : Tree := (.leaf [o17x2595,o17x2780,o17x2775])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0057 : Tree := (.leaf [o17x2759,o17x2775,o17x2606,o17x2925])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0058 : Tree := (.split [o17x2412, o17x2714, o17x2580,
    o17x2453, o17x2404, o17x2426, o17x2896] q17x3f4_part_0054 q17x3f4_part_0055 q17x3f4_part_0056
    q17x3f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0059 : Tree := (.split [o17x2397, o17x2344, o17x2994,
    o17x2777, o17x2798, o17x3008, o17x2982, o17x3009,
   o17x2951, o17x2604, o17x2954, o17x2834, o17x2729, o17x2526, o17x2992, o17x2995, o17x2945,
   o17x2410, o17x2934] q17x3f4_part_0047 q17x3f4_part_0048 q17x3f4_part_0053 q17x3f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0060 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0061 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0062 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0063 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0064 : Tree := (.leaf [o17x2410])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0065 : Tree := (.leaf [o17x2394])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0066 : Tree := (.split
    [o17x2759,o17x2421,o17x2426,o17x2834,o17x2526,o17x2606,o17x2995] q17x3f4_part_0062
    q17x3f4_part_0063 q17x3f4_part_0064 q17x3f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0067 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0068 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0069 : Tree := (.leaf [o17x2834,o17x2526,o17x2606,o17x3015])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0070 : Tree := (.leaf [o17x2396,o17x2436])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0071 : Tree := (.split
    [o17x2759,o17x2421,o17x2732,o17x2775,o17x2647,o17x2394] q17x3f4_part_0067 q17x3f4_part_0068
    q17x3f4_part_0069 q17x3f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0072 : Tree := (.split [o17x2412, o17x2344, o17x2975,
    o17x2580, o17x2453, o17x2777, o17x3008, o17x3009,
   o17x2951, o17x2404, o17x2604, o17x2954, o17x2947, o17x2698, o17x2930, o17x2729, o17x2992,
   o17x2959, o17x2896, o17x2945, o17x2925, o17x2445] q17x3f4_part_0060 q17x3f4_part_0061
    q17x3f4_part_0066 q17x3f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0073 : Tree := (.split [o17x2914, o17x2377, o17x2342,
    o17x2398, o17x2963, o17x2795, o17x2839, o17x2689,
   o17x2383, o17x2912, o17x3010, o17x3011, o17x2955, o17x2588, o17x2428, o17x2776, o17x3012,
   o17x2395] q17x3f4_part_0045 q17x3f4_part_0046 q17x3f4_part_0059 q17x3f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0074 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0075 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0076 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0077 : Tree := (.leaf
    [o17x2397,o17x2344,o17x2975,o17x2404,o17x2410])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0078 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0079 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0080 : Tree := (.split [o17x2377, o17x2342, o17x2412,
    o17x2580, o17x2453, o17x2839, o17x2635, o17x2383,
   o17x3011, o17x2956, o17x2428, o17x2526, o17x2606, o17x2959, o17x2896, o17x2945] q17x3f4_part_0076
    q17x3f4_part_0077 q17x3f4_part_0078 q17x3f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0081 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0082 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0083 : Tree := (.split [o17x2398, o17x2595, o17x2795,
    o17x2800,
   o17x2888, o17x2737, o17x2602, o17x2928, o17x2668, o17x3019, o17x2610, o17x3001, o17x2805,
   o17x2874, o17x3020] q17x3f4_part_0075 q17x3f4_part_0080 q17x3f4_part_0081 q17x3f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0084 : Tree := (.leaf [o17x2344, o17x2975,
   o17x3010])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0085 : Tree := (.leaf
    [o17x2344,o17x2975,o17x2421,o17x2403,o17x3010,o17x3015,o17x2394])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0086 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0087 : Tree := (.leaf
    [o17x2728,o17x2730,o17x2421,o17x2403,o17x2743,o17x2394])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0088 : Tree := (.split [o17x2377, o17x2342, o17x2795,
    o17x2453,
   o17x2635, o17x2383, o17x3011, o17x2428, o17x2992, o17x2874] q17x3f4_part_0084 q17x3f4_part_0085
    q17x3f4_part_0086 q17x3f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0089 : Tree := (.leaf [o17x2344,
   o17x2428])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0090 : Tree := (.leaf [o17x2396,o17x2436,o17x2344])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0091 : Tree := (.leaf
    [o17x2728,o17x2344,o17x2730,o17x2635,o17x2721,o17x2428,o17x2874])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0092 : Tree := (.leaf
    [o17x2728,o17x2436,o17x2344,o17x2730,o17x2874])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0093 : Tree := (.split [o17x2377, o17x2342, o17x2975,
    o17x2795, o17x2453, o17x2421, o17x2403, o17x2383,
   o17x2732, o17x3011, o17x2667, o17x2743, o17x3015, o17x2432, o17x2394] q17x3f4_part_0089
    q17x3f4_part_0090 q17x3f4_part_0091 q17x3f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0094 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0095 : Tree := (.leaf [o17x2421])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0096 : Tree := (.leaf [o17x2436,o17x2421])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0097 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0098 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0099 : Tree := (.split [o17x2377, o17x2342, o17x2728,
    o17x2594, o17x2730, o17x2403, o17x2353, o17x2721,
   o17x2874] q17x3f4_part_0095 q17x3f4_part_0096 q17x3f4_part_0097 q17x3f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0100 : Tree := (.split [o17x2412, o17x2398, o17x2580,
    o17x2839, o17x2689, o17x2800, o17x2737, o17x2928,
   o17x2955, o17x2956, o17x2429, o17x2606, o17x2686, o17x2610, o17x2647, o17x2612, o17x2747,
   o17x2959, o17x2896, o17x2945, o17x2925] q17x3f4_part_0088 q17x3f4_part_0093 q17x3f4_part_0094
    q17x3f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0101 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0102 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0103 : Tree := (.split [o17x2914, o17x2762, o17x2714,
    o17x2963, o17x2759, o17x2777, o17x2454, o17x2585,
   o17x2601, o17x2778, o17x2951, o17x2604, o17x3016, o17x2954, o17x2809, o17x2836, o17x2834,
   o17x3017, o17x2775, o17x2995, o17x2776, o17x2958, o17x3012, o17x2823, o17x2750, o17x2931,
   o17x3018, o17x2949, o17x2934, o17x3014] q17x3f4_part_0083 q17x3f4_part_0100 q17x3f4_part_0101
    q17x3f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x3f4_part_0104 : Tree := (.split [] q17x3f4_part_0044 q17x3f4_part_0073
    q17x3f4_part_0074 q17x3f4_part_0103)

/-- Generated certificate tree. -/
noncomputable def q17x3f4 : Tree := q17x3f4_part_0104
theorem okq17x3f4 : (covered 17 dirs17 (1, 2, 4) (0, 0, 1) (1, 1, 0) q17x3f4 |||
  (sunMask% [
      "200002z109/4z225/2808808z31/1c008048z107/28080080008z74/8z36/840000008z70/8z18",
      "9/8z158/8z103/b104200044z70/4z16/18z24/8z256/80000000001z103/6000004z46/4z573/",
      "80000000388z12/42022004z65/412008z14/8z21/40400001z262/8z113/20000000180000000",
      "01z17/8z12/90100004z60/4z45/1z107/8000000002z35/9010008z187/8z16/4z67/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
