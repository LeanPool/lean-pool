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


/-- Subdivision tree `q17x3f2` for the tripleq17x3face2 case. -/
noncomputable def q17x3f2_part_0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0002 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0003 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0005 : Tree := (.leaf [o17x2777])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0006 : Tree := (.split [o17x2479,o17x2524,o17x2358,o17x2450]
    q17x3f2_part_0002 q17x3f2_part_0003 q17x3f2_part_0004 q17x3f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0007 : Tree := (.leaf [o17x2777,o17x2808,o17x2809])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0008 : Tree := (.split [o17x2485, o17x2763, o17x2447,
    o17x2794, o17x2378, o17x2795, o17x2796, o17x2380,
    o17x2348, o17x2797, o17x2563, o17x2798, o17x2514, o17x2402, o17x2515, o17x2799, o17x2516,
    o17x2584, o17x2800, o17x2550, o17x2552, o17x2586, o17x2801, o17x2802, o17x2803, o17x2804,
    o17x2389, o17x2805, o17x2806, o17x2448, o17x2807] q17x3f2_part_0000 q17x3f2_part_0001
    q17x3f2_part_0006 q17x3f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0009 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0010 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0011 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0012 : Tree := (.leaf [o17x2534])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0013 : Tree := (.leaf [o17x2795,o17x2802,o17x2773])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0014 : Tree := (.split [o17x2813,o17x2499,o17x2408,o17x2814]
    q17x3f2_part_0010 q17x3f2_part_0011 q17x3f2_part_0012 q17x3f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0015 : Tree := (.leaf [o17x2795,o17x2800,o17x2802])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0016 : Tree := (.leaf [o17x2534,o17x2815,o17x2408])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0017 : Tree := (.leaf [o17x2534,o17x2815])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0018 : Tree := (.leaf
    [o17x2378,o17x2795,o17x2534,o17x2800,o17x2802])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0019 : Tree := (.split [o17x2813,o17x2773,o17x2499]
    q17x3f2_part_0015 q17x3f2_part_0016 q17x3f2_part_0017 q17x3f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0021 : Tree := (.leaf [o17x2813,o17x2499])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0022 : Tree := (.leaf [o17x2813])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0023 : Tree := (.leaf [o17x2813])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0024 : Tree := (.split [o17x2763,o17x2378,o17x2795,o17x2800]
    q17x3f2_part_0020 q17x3f2_part_0021 q17x3f2_part_0022 q17x3f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0025 : Tree := (.split [o17x2485, o17x2447, o17x2479,
    o17x2794, o17x2400, o17x2379, o17x2380, o17x2569,
   o17x2513, o17x2810, o17x2514, o17x2402, o17x2515, o17x2799, o17x2516, o17x2349, o17x2542,
   o17x2571, o17x2521, o17x2524, o17x2358, o17x2494, o17x2389, o17x2811, o17x2812, o17x2530,
   o17x2448, o17x2449, o17x2621, o17x2411] q17x3f2_part_0009 q17x3f2_part_0014 q17x3f2_part_0019
    q17x3f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0026 : Tree := (.leaf [o17x2447,
   o17x2378, o17x2799, o17x2349])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0027 : Tree := (.leaf [o17x2447,o17x2378,o17x2799,o17x2349])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0028 : Tree := (.leaf [o17x2534,o17x2349,o17x2824])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0029 : Tree := (.leaf [o17x2593,o17x2657,o17x2378,o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0030 : Tree := (.split [o17x2485, o17x2763, o17x2595,
    o17x2795, o17x2380, o17x2798, o17x2584, o17x2800, o17x2822,
   o17x2802, o17x2358, o17x2494, o17x2389, o17x2823, o17x2409, o17x2448] q17x3f2_part_0026
    q17x3f2_part_0027 q17x3f2_part_0028 q17x3f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0031 : Tree := (.leaf [o17x2798,
   o17x2799, o17x2521, o17x2802])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0032 : Tree := (.leaf [o17x2692,o17x2521,o17x2825,o17x2826])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0033 : Tree := (.leaf [o17x2692,o17x2798,o17x2536,o17x2521])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0034 : Tree := (.leaf [o17x2692,o17x2798,o17x2802])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0035 : Tree := (.split [o17x2485, o17x2595, o17x2534,
    o17x2380, o17x2514, o17x2349, o17x2822, o17x2815,
   o17x2824, o17x2494, o17x2389, o17x2811, o17x2430, o17x2448, o17x2443] q17x3f2_part_0031
    q17x3f2_part_0032 q17x3f2_part_0033 q17x3f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0036 : Tree := (.leaf [o17x2593, o17x2657, o17x2380,
   o17x2481, o17x2441])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0037 : Tree := (.leaf
    [o17x2485,o17x2488,o17x2380,o17x2536,o17x2430])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0038 : Tree := (.leaf
    [o17x2657,o17x2626,o17x2488,o17x2758,o17x2536,o17x2480,o17x2830])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0039 : Tree := (.leaf
    [o17x2657,o17x2488,o17x2758,o17x2536,o17x2830])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0040 : Tree := (.split [o17x2692, o17x2595, o17x2534,
    o17x2798, o17x2521, o17x2802, o17x2815, o17x2827,
   o17x2828, o17x2826, o17x2829, o17x2443, o17x2695] q17x3f2_part_0036 q17x3f2_part_0037
    q17x3f2_part_0038 q17x3f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0041 : Tree := (.leaf [o17x2584,
   o17x2441, o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0042 : Tree := (.leaf [o17x2692,o17x2534,o17x2441])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0043 : Tree := (.leaf [o17x2692,o17x2534,o17x2604])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0044 : Tree := (.leaf [o17x2692,o17x2676])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0045 : Tree := (.split [o17x2593, o17x2657, o17x2763,
    o17x2595, o17x2798, o17x2514, o17x2800, o17x2690,
   o17x2831, o17x2493, o17x2802, o17x2832, o17x2828, o17x2409, o17x2829] q17x3f2_part_0041
    q17x3f2_part_0042 q17x3f2_part_0043 q17x3f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0046 : Tree := (.split [o17x2479, o17x2794, o17x2816,
    o17x2400, o17x2379, o17x2569, o17x2513, o17x2810,
   o17x2516, o17x2817, o17x2818, o17x2571, o17x2415, o17x2813, o17x2524, o17x2450, o17x2773,
   o17x2812, o17x2449, o17x2819, o17x2621, o17x2579, o17x2511, o17x2820, o17x2821] q17x3f2_part_0030
    q17x3f2_part_0035 q17x3f2_part_0040 q17x3f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0047 : Tree := (.leaf [o17x2593, o17x2657, o17x2446,
    o17x2378, o17x2777,
   o17x2799, o17x2804, o17x2836, o17x2837, o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0048 : Tree := (.leaf [o17x2485, o17x2348, o17x2777,
    o17x2809])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0049 : Tree := (.leaf [o17x2485,o17x2348,o17x2358,o17x2450])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0050 : Tree := (.leaf [o17x2593,o17x2657,o17x2836])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0051 : Tree := (.leaf [o17x2593,o17x2657,o17x2777,o17x2836])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0052 : Tree := (.split [o17x2479, o17x2378, o17x2799,
    o17x2822, o17x2571, o17x2524, o17x2441, o17x2389,
   o17x2363, o17x2448, o17x2579] q17x3f2_part_0048 q17x3f2_part_0049 q17x3f2_part_0050
    q17x3f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0053 : Tree := (.leaf [o17x2378,
   o17x2777, o17x2799, o17x2837, o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0054 : Tree := (.leaf [o17x2799,o17x2441,o17x2389,o17x2676])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0055 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0056 : Tree := (.leaf [o17x2658,o17x2839])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0057 : Tree := (.split [o17x2593, o17x2657, o17x2404,
    o17x2813, o17x2831, o17x2836, o17x2838] q17x3f2_part_0053 q17x3f2_part_0054 q17x3f2_part_0055
    q17x3f2_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0058 : Tree := (.leaf [o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0059 : Tree := (.leaf [o17x2389])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0061 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0062 : Tree := (.split
    [o17x2593,o17x2657,o17x2658,o17x2839,o17x2777,o17x2799,o17x2813] q17x3f2_part_0058
    q17x3f2_part_0059 q17x3f2_part_0060 q17x3f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0063 : Tree := (.split [o17x2763, o17x2595, o17x2794,
    o17x2816, o17x2795, o17x2833, o17x2797, o17x2810,
   o17x2798, o17x2597, o17x2515, o17x2584, o17x2800, o17x2586, o17x2493, o17x2802, o17x2359,
   o17x2832, o17x2834, o17x2805, o17x2501, o17x2828, o17x2823, o17x2409, o17x2578, o17x2449,
   o17x2814, o17x2621, o17x2835] q17x3f2_part_0047 q17x3f2_part_0052 q17x3f2_part_0057
    q17x3f2_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0064 : Tree := (.split [o17x2512, o17x2437, o17x2779,
    o17x2399, o17x2780, o17x2781, o17x2489,
    o17x2541, o17x2518, o17x2490, o17x2782, o17x2385, o17x2783, o17x2386, o17x2784, o17x2785,
    o17x2786, o17x2787, o17x2788, o17x2789, o17x2567, o17x2790, o17x2791, o17x2792, o17x2793]
    q17x3f2_part_0008 q17x3f2_part_0025 q17x3f2_part_0046 q17x3f2_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0065 : Tree := (.leaf [o17x2488, o17x2794, o17x2799])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0066 : Tree := (.leaf [o17x2488,o17x2527])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0067 : Tree := (.leaf
    [o17x2692,o17x2488,o17x2794,o17x2536,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0068 : Tree := (.leaf [o17x2794,o17x2799,o17x2791])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0069 : Tree := (.split [o17x2781, o17x2851, o17x2784,
    o17x2389, o17x2497, o17x2525,
   o17x2391, o17x2408] q17x3f2_part_0065 q17x3f2_part_0066 q17x3f2_part_0067 q17x3f2_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0070 : Tree := (.leaf
    [o17x2543,o17x2488,o17x2533,o17x2535,o17x2536,o17x2351,o17x2480,o17x2539,o17x2391])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0071 : Tree := (.leaf
    [o17x2692,o17x2488,o17x2533,o17x2794,o17x2569,o17x2536,o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0073 : Tree := (.leaf [o17x2488,o17x2536,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0074 : Tree := (.leaf [o17x2536,o17x2480])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0075 : Tree := (.leaf [o17x2536])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0076 : Tree := (.split
    [o17x2692,o17x2794,o17x2569,o17x2781,o17x2815,o17x2826,o17x2791] q17x3f2_part_0072
    q17x3f2_part_0073 q17x3f2_part_0074 q17x3f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0077 : Tree := (.split [o17x2512, o17x2485, o17x2437,
   o17x2447, o17x2779, o17x2479, o17x2400, o17x2534, o17x2810, o17x2514, o17x2402, o17x2515,
   o17x2541, o17x2349, o17x2542, o17x2549, o17x2571, o17x2490, o17x2521, o17x2522, o17x2415,
   o17x2783, o17x2494, o17x2361, o17x2531, o17x2499, o17x2410, o17x2448, o17x2449, o17x2790,
   o17x2621, o17x2540] q17x3f2_part_0069 q17x3f2_part_0070 q17x3f2_part_0071 q17x3f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0078 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0079 : Tree := (.leaf [o17x2553])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0081 : Tree := (.leaf [o17x2512,o17x2569,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0082 : Tree := (.split [o17x2437, o17x2490,
   o17x2537] q17x3f2_part_0078 q17x3f2_part_0079 q17x3f2_part_0080 q17x3f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0084 : Tree := (.leaf [o17x2569,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0085 : Tree := (.leaf [o17x2569,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0086 : Tree := (.leaf [o17x2569,o17x2571])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0087 : Tree := (.split
    [o17x2437,o17x2852,o17x2490,o17x2537,o17x2553] q17x3f2_part_0083 q17x3f2_part_0084
    q17x3f2_part_0085 q17x3f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0088 : Tree := (.leaf
    [o17x2512,o17x2486,o17x2569,o17x2852,o17x2571,o17x2853])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0089 : Tree := (.leaf
    [o17x2512,o17x2569,o17x2852,o17x2571,o17x2490])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0090 : Tree := (.split [o17x2485, o17x2543, o17x2487,
    o17x2488, o17x2447, o17x2479, o17x2533, o17x2345,
   o17x2484, o17x2400, o17x2534, o17x2535, o17x2347, o17x2402, o17x2515, o17x2536, o17x2470,
   o17x2349, o17x2521, o17x2424, o17x2415, o17x2351, o17x2565, o17x2494, o17x2554, o17x2480,
   o17x2531, o17x2539, o17x2366, o17x2452, o17x2408, o17x2540] q17x3f2_part_0082 q17x3f2_part_0087
    q17x3f2_part_0088 q17x3f2_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0091 : Tree := (.leaf [o17x2437, o17x2490, o17x2494])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0092 : Tree := (.leaf [o17x2486,o17x2437,o17x2494])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0093 : Tree := (.leaf [o17x2486,o17x2565,o17x2494])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0094 : Tree := (.leaf [o17x2437,o17x2494])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0095 : Tree := (.split [o17x2779, o17x2541, o17x2423,
   o17x2853] q17x3f2_part_0091 q17x3f2_part_0092 q17x3f2_part_0093 q17x3f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0096 : Tree := (.leaf [o17x2400])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0099 : Tree := (.leaf [o17x2423])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0100 : Tree := (.split
    [o17x2486,o17x2345,o17x2853,o17x2565,o17x2494] q17x3f2_part_0096 q17x3f2_part_0097
    q17x3f2_part_0098 q17x3f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0101 : Tree := (.leaf [o17x2423])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0104 : Tree := (.leaf [o17x2423])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0105 : Tree := (.split
    [o17x2486,o17x2345,o17x2853,o17x2565,o17x2494] q17x3f2_part_0101 q17x3f2_part_0102
    q17x3f2_part_0103 q17x3f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0110 : Tree := (.split
    [o17x2486,o17x2779,o17x2796,o17x2423,o17x2853,o17x2622] q17x3f2_part_0106 q17x3f2_part_0107
    q17x3f2_part_0108 q17x3f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0111 : Tree := (.split [o17x2512, o17x2485, o17x2692,
    o17x2488, o17x2533, o17x2484, o17x2401, o17x2534,
   o17x2535, o17x2347, o17x2569, o17x2475, o17x2681, o17x2810, o17x2536, o17x2349, o17x2852,
   o17x2571, o17x2854, o17x2521, o17x2424, o17x2855, o17x2522, o17x2856, o17x2480, o17x2827,
   o17x2857, o17x2826, o17x2621, o17x2444, o17x2561] q17x3f2_part_0095 q17x3f2_part_0100
    q17x3f2_part_0105 q17x3f2_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0112 : Tree := (.leaf [o17x2817])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0113 : Tree := (.leaf [o17x2488])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0114 : Tree := (.leaf [o17x2488])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0115 : Tree := (.leaf [o17x2488])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0116 : Tree := (.split [o17x2485, o17x2447,
   o17x2479, o17x2400, o17x2781, o17x2514, o17x2402, o17x2490, o17x2494, o17x2499, o17x2449,
   o17x2791] q17x3f2_part_0112 q17x3f2_part_0113 q17x3f2_part_0114 q17x3f2_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0117 : Tree := (.leaf [o17x2485, o17x2488, o17x2447,
    o17x2479, o17x2533, o17x2400, o17x2402, o17x2490,
   o17x2494, o17x2622])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0118 : Tree := (.leaf [o17x2490, o17x2860])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0119 : Tree := (.leaf [o17x2853,o17x2444])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0120 : Tree := (.leaf [o17x2626,o17x2853,o17x2860])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0121 : Tree := (.leaf [o17x2626,o17x2853,o17x2860])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0122 : Tree := (.split [o17x2485, o17x2488, o17x2533,
    o17x2401, o17x2347, o17x2475, o17x2681, o17x2622] q17x3f2_part_0118 q17x3f2_part_0119
    q17x3f2_part_0120 q17x3f2_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0123 : Tree := (.leaf [o17x2485, o17x2479, o17x2784])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0124 : Tree := (.leaf [o17x2485,o17x2479,o17x2533,o17x2401])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0125 : Tree := (.leaf
    [o17x2446,o17x2626,o17x2533,o17x2475,o17x2860])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0126 : Tree := (.leaf [o17x2657,o17x2400,o17x2782])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0127 : Tree := (.split [o17x2488, o17x2595, o17x2781,
    o17x2490, o17x2861, o17x2862, o17x2622, o17x2695] q17x3f2_part_0123 q17x3f2_part_0124
    q17x3f2_part_0125 q17x3f2_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0128 : Tree := (.split [o17x2512, o17x2692, o17x2437,
    o17x2779, o17x2794, o17x2534, o17x2569, o17x2810,
   o17x2536, o17x2541, o17x2818, o17x2349, o17x2542, o17x2571, o17x2521, o17x2415, o17x2385,
   o17x2815, o17x2480, o17x2858, o17x2827, o17x2828, o17x2789, o17x2857, o17x2826, o17x2591,
   o17x2792, o17x2859, o17x2621, o17x2511, o17x2793, o17x2821] q17x3f2_part_0116 q17x3f2_part_0117
    q17x3f2_part_0122 q17x3f2_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0129 : Tree := (.split [o17x2545, o17x2840, o17x2399,
    o17x2379, o17x2380, o17x2841, o17x2513, o17x2516,
   o17x2564, o17x2382, o17x2842, o17x2384, o17x2843, o17x2354, o17x2492, o17x2524, o17x2386,
   o17x2495, o17x2538, o17x2786, o17x2481, o17x2528, o17x2529, o17x2482, o17x2844, o17x2430,
   o17x2788, o17x2845, o17x2846, o17x2847, o17x2393, o17x2848, o17x2406, o17x2849, o17x2509,
   o17x2819, o17x2443, o17x2411, o17x2579, o17x2850] q17x3f2_part_0077 q17x3f2_part_0090
    q17x3f2_part_0111 q17x3f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0130 : Tree := (.leaf [o17x2820])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0131 : Tree := (.leaf [o17x2446,o17x2637])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0132 : Tree := (.leaf [o17x2592,o17x2874])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0133 : Tree := (.leaf [o17x2874])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0134 : Tree := (.split [o17x2593, o17x2657,
   o17x2861, o17x2481, o17x2607, o17x2873] q17x3f2_part_0130 q17x3f2_part_0131 q17x3f2_part_0132
    q17x3f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0135 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0136 : Tree := (.leaf [o17x2435,o17x2401,o17x2349])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0137 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0138 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0139 : Tree := (.split [o17x2446, o17x2875, o17x2384,
    o17x2854, o17x2853, o17x2876, o17x2637, o17x2481,
   o17x2527, o17x2498, o17x2430, o17x2620] q17x3f2_part_0135 q17x3f2_part_0136 q17x3f2_part_0137
    q17x3f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0140 : Tree := (.leaf [o17x2657])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0141 : Tree := (.leaf [o17x2446])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0142 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0143 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0144 : Tree := (.split
    [o17x2592,o17x2877,o17x2598,o17x2878,o17x2854,o17x2688] q17x3f2_part_0140 q17x3f2_part_0141
    q17x3f2_part_0142 q17x3f2_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0145 : Tree := (.leaf
    [o17x2592,o17x2593,o17x2657,o17x2730,o17x2598])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0146 : Tree := (.split [o17x2512, o17x2626,
   o17x2488, o17x2816, o17x2399, o17x2871, o17x2569, o17x2681, o17x2513, o17x2810, o17x2693,
   o17x2423, o17x2571, o17x2524, o17x2872, o17x2825, o17x2670, o17x2830, o17x2792, o17x2819,
   o17x2621, o17x2443, o17x2860, o17x2695, o17x2511, o17x2821] q17x3f2_part_0134 q17x3f2_part_0139
    q17x3f2_part_0144 q17x3f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0147 : Tree := (.leaf [o17x2485, o17x2379, o17x2475])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0148 : Tree := (.leaf [o17x2485,o17x2379,o17x2494])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0149 : Tree := (.leaf [o17x2881,o17x2882])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0150 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0151 : Tree := (.split [o17x2446, o17x2626, o17x2816,
    o17x2347, o17x2423, o17x2481, o17x2430, o17x2620, o17x2621,
   o17x2860] q17x3f2_part_0147 q17x3f2_part_0148 q17x3f2_part_0149 q17x3f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0152 : Tree := (.leaf [o17x2401, o17x2457, o17x2423])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0153 : Tree := (.leaf [o17x2883,o17x2401,o17x2457])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0154 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0155 : Tree := (.leaf [o17x2883,o17x2457,o17x2423,o17x2620])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0156 : Tree := (.split [o17x2446, o17x2486, o17x2699,
    o17x2479, o17x2345, o17x2347, o17x2494, o17x2882] q17x3f2_part_0152 q17x3f2_part_0153
    q17x3f2_part_0154 q17x3f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0157 : Tree := (.leaf
    [o17x2468,o17x2347,o17x2881,o17x2878,o17x2884])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0158 : Tree := (.leaf [o17x2446])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0159 : Tree := (.leaf [o17x2446])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0160 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0161 : Tree := (.leaf [o17x2877])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0162 : Tree := (.split
    [o17x2592,o17x2816,o17x2598,o17x2878,o17x2688] q17x3f2_part_0158 q17x3f2_part_0159
    q17x3f2_part_0160 q17x3f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0163 : Tree := (.split [o17x2512, o17x2488, o17x2435,
    o17x2419, o17x2569, o17x2681, o17x2810, o17x2382,
   o17x2536, o17x2470, o17x2384, o17x2852, o17x2571, o17x2854, o17x2551, o17x2853, o17x2637,
   o17x2638, o17x2879, o17x2872, o17x2670, o17x2880, o17x2443, o17x2411, o17x2511] q17x3f2_part_0151
    q17x3f2_part_0156 q17x3f2_part_0157 q17x3f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0164 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0165 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0166 : Tree := (.split [o17x2692, o17x2779, o17x2484,
    o17x2534, o17x2796, o17x2833, o17x2863, o17x2817,
   o17x2600, o17x2818, o17x2521, o17x2855, o17x2864, o17x2815, o17x2480, o17x2858, o17x2865,
   o17x2862, o17x2866, o17x2827, o17x2529, o17x2669, o17x2539, o17x2844, o17x2828, o17x2867,
   o17x2868, o17x2826, o17x2618, o17x2869, o17x2870, o17x2622] q17x3f2_part_0146 q17x3f2_part_0163
    q17x3f2_part_0164 q17x3f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0167 : Tree := (.leaf [o17x2592, o17x2779, o17x2596])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0168 : Tree := (.leaf [o17x2779,o17x2489,o17x2449])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0169 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0170 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0171 : Tree := (.split [o17x2839, o17x2891, o17x2584,
    o17x2586, o17x2526, o17x2892] q17x3f2_part_0167 q17x3f2_part_0168 q17x3f2_part_0169
    q17x3f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0172 : Tree := (.leaf [o17x2512,o17x2399,o17x2839,o17x2489])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0173 : Tree := (.leaf [o17x2512,o17x2399,o17x2489,o17x2823])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0174 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0175 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0176 : Tree := (.split [o17x2779,o17x2449] q17x3f2_part_0172
    q17x3f2_part_0173 q17x3f2_part_0174 q17x3f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0177 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0178 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0179 : Tree := (.split [o17x2658, o17x2763, o17x2816,
    o17x2730, o17x2810, o17x2597, o17x2800, o17x2782, o17x2523,
   o17x2813, o17x2831, o17x2861, o17x2802, o17x2387, o17x2812, o17x2845, o17x2409, o17x2791,
   o17x2676] q17x3f2_part_0171 q17x3f2_part_0176 q17x3f2_part_0177 q17x3f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0180 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0181 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0182 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0183 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0184 : Tree := (.split [o17x2512, o17x2762, o17x2763,
    o17x2730, o17x2450, o17x2835] q17x3f2_part_0180 q17x3f2_part_0181 q17x3f2_part_0182
    q17x3f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0185 : Tree := (.leaf [o17x2762, o17x2385, o17x2820])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0186 : Tree := (.leaf [o17x2536,o17x2385,o17x2480,o17x2820])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0187 : Tree := (.leaf [o17x2536,o17x2480,o17x2874])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0188 : Tree := (.leaf [o17x2658])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0189 : Tree := (.split [o17x2512, o17x2488, o17x2399,
    o17x2534, o17x2730, o17x2521, o17x2802, o17x2443] q17x3f2_part_0185 q17x3f2_part_0186
    q17x3f2_part_0187 q17x3f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0190 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0191 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0192 : Tree := (.split [o17x2692, o17x2626, o17x2779,
    o17x2816, o17x2569, o17x2513, o17x2810, o17x2891,
   o17x2491, o17x2813, o17x2831, o17x2861, o17x2815, o17x2893, o17x2845, o17x2791] q17x3f2_part_0184
    q17x3f2_part_0189 q17x3f2_part_0190 q17x3f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0193 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0194 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0195 : Tree := (.split [o17x2593, o17x2657, o17x2840,
    o17x2595, o17x2794, o17x2758, o17x2833, o17x2885,
   o17x2781, o17x2886, o17x2568, o17x2863, o17x2798, o17x2887, o17x2515, o17x2564, o17x2842,
   o17x2817, o17x2888, o17x2843, o17x2773, o17x2607, o17x2866, o17x2830, o17x2889, o17x2828,
   o17x2613, o17x2615, o17x2890, o17x2838, o17x2829, o17x2623, o17x2873, o17x2695] q17x3f2_part_0179
    q17x3f2_part_0192 q17x3f2_part_0193 q17x3f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x3f2_part_0196 : Tree := (.split [] q17x3f2_part_0064 q17x3f2_part_0129
    q17x3f2_part_0166 q17x3f2_part_0195)

/-- Generated certificate tree. -/
noncomputable def q17x3f2 : Tree := q17x3f2_part_0196
theorem okq17x3f2 : (covered 17 dirs17 (1, 2, 4) (0, 1, 0) (1, 0, 1) q17x3f2 |||
  (sunMask% [
      "210001z16/2z212/1z33/2c8z18/24000000800000002040004z147/2z75/401z70/1z233/1z38",
      "0/30021002z34/1z162/188z12/100000444z25/40000800000000100400000000082z11/8z61/",
      "2z130/4200000088z870/8z37/8z83/8z41/84400400000002z28/12z13/8z45/100000008z144",
      "/1z431/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
