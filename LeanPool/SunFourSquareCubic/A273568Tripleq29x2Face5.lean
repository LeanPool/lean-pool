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


/-- Subdivision tree `q29x2f5` for the tripleq29x2face5 case. -/
noncomputable def q29x2f5_part_0000 : Tree := (.leaf [o29x2769, o29x2654])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0001 : Tree := (.leaf [o29x2557,o29x2769,o29x2654])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0002 : Tree := (.leaf [o29x3316,o29x3672])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0003 : Tree := (.leaf [o29x2769,o29x2654])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0004 : Tree := (.split [o29x2514, o29x2563, o29x2461,
    o29x2920,
    o29x2533, o29x3057, o29x2857, o29x2874, o29x2839, o29x2661, o29x2493, o29x2917, o29x2686,
    o29x3327, o29x2730, o29x3671] q29x2f5_part_0000 q29x2f5_part_0001 q29x2f5_part_0002
    q29x2f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0005 : Tree := (.leaf [o29x2557, o29x2920, o29x2638,
    o29x2711, o29x2917])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0006 : Tree := (.leaf
    [o29x2557,o29x2652,o29x2760,o29x2638,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0007 : Tree := (.leaf [o29x2920,o29x2533,o29x2917,o29x3671])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0008 : Tree := (.leaf
    [o29x2760,o29x3580,o29x2920,o29x3299,o29x2896,o29x2711])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0009 : Tree := (.split [o29x2514, o29x2769, o29x2854,
    o29x2563, o29x2461, o29x2660, o29x2874, o29x2839,
   o29x3336, o29x2730] q29x2f5_part_0005 q29x2f5_part_0006 q29x2f5_part_0007 q29x2f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0010 : Tree := (.leaf [o29x2563, o29x2839])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0011 : Tree := (.leaf [o29x2563,o29x2461,o29x2839])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0012 : Tree := (.leaf [o29x3251,o29x3350])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0013 : Tree := (.leaf [o29x3251])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0014 : Tree := (.split [o29x3316, o29x2920, o29x2533,
    o29x3057, o29x2857, o29x2874, o29x2661, o29x2493,
   o29x3672, o29x2861, o29x3294, o29x3327, o29x2730, o29x3232] q29x2f5_part_0010 q29x2f5_part_0011
    q29x2f5_part_0012 q29x2f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0015 : Tree := (.leaf [o29x2654, o29x2461, o29x2597,
    o29x2533, o29x2493, o29x2917, o29x2686])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0016 : Tree := (.leaf
    [o29x2654,o29x2461,o29x2597,o29x3299,o29x2896,o29x2686])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0017 : Tree := (.leaf
    [o29x2533,o29x3610,o29x3146,o29x2896,o29x2917])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0018 : Tree := (.leaf
    [o29x2597,o29x3610,o29x3299,o29x3146,o29x2896])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0019 : Tree := (.split [o29x2769, o29x3580, o29x2920,
    o29x3057, o29x2874, o29x2839, o29x3336, o29x2711,
   o29x3671] q29x2f5_part_0015 q29x2f5_part_0016 q29x2f5_part_0017 q29x2f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0020 : Tree := (.split [o29x2880, o29x2634, o29x2733,
    o29x2904, o29x2560, o29x2518, o29x2820, o29x3292, o29x3326,
    o29x2519, o29x2749, o29x2522, o29x2586, o29x2743, o29x2598, o29x2866, o29x2587, o29x2894,
    o29x2701, o29x2549, o29x3130, o29x2609, o29x2610, o29x2908, o29x2858, o29x2476, o29x2872,
    o29x2627, o29x2664, o29x2635, o29x2910, o29x2911, o29x2580, o29x3670, o29x3493, o29x2618,
    o29x2786, o29x2902, o29x2787, o29x2846, o29x2641, o29x2583, o29x2848, o29x2919, o29x2712,
    o29x2830, o29x2812, o29x2795, o29x2863] q29x2f5_part_0004 q29x2f5_part_0009 q29x2f5_part_0014
    q29x2f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0021 : Tree := (.leaf [o29x2557, o29x2563])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0022 : Tree := (.leaf [o29x2557,o29x2563])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0023 : Tree := (.leaf [o29x3314])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0025 : Tree := (.split [o29x2880, o29x2560, o29x2652,
    o29x2889, o29x2522, o29x2461, o29x2660, o29x2638, o29x2662,
   o29x2884, o29x2580, o29x3499, o29x2902, o29x2846, o29x2848, o29x2712, o29x2830, o29x2691,
   o29x2863] q29x2f5_part_0021 q29x2f5_part_0022 q29x2f5_part_0023 q29x2f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0026 : Tree := (.leaf [o29x2880,
   o29x2562, o29x2848])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0027 : Tree := (.leaf [o29x2880,o29x2819,o29x2899,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0028 : Tree := (.leaf [o29x2880,o29x2889,o29x2899,o29x2848])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0029 : Tree := (.leaf [o29x2819,o29x2899])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0030 : Tree := (.split [o29x2767, o29x2560, o29x2652,
    o29x2654, o29x2522, o29x2461, o29x2903, o29x2744,
   o29x2662, o29x2666, o29x2580, o29x2846, o29x2712, o29x2830, o29x2691] q29x2f5_part_0026
    q29x2f5_part_0027 q29x2f5_part_0028 q29x2f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0031 : Tree := (.leaf [o29x2634, o29x2461,
   o29x3543, o29x2660, o29x2549, o29x2874])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0032 : Tree := (.leaf
    [o29x2652,o29x2461,o29x3543,o29x2660,o29x2662])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0033 : Tree := (.leaf
    [o29x2549,o29x2874,o29x3610,o29x3146,o29x2863])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0034 : Tree := (.leaf
    [o29x3543,o29x2662,o29x3610,o29x3146,o29x3671])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0035 : Tree := (.split [o29x2880, o29x2560, o29x2654,
    o29x2889, o29x2522, o29x2920, o29x3130, o29x2744,
   o29x2580, o29x3499, o29x3314, o29x2848, o29x2712, o29x2830] q29x2f5_part_0031 q29x2f5_part_0032
    q29x2f5_part_0033 q29x2f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0036 : Tree := (.leaf [o29x2880, o29x2560, o29x2652,
    o29x2461, o29x2580,
   o29x2848, o29x2712, o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0037 : Tree := (.leaf
    [o29x2809,o29x2652,o29x2461,o29x2954,o29x2819,o29x2666])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0038 : Tree := (.leaf [o29x2880,o29x2652,o29x3610])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0039 : Tree := (.leaf [o29x2809,o29x2652,o29x2954,o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0040 : Tree := (.split [o29x2767, o29x2654, o29x3268,
    o29x3543, o29x2744, o29x2662, o29x2899, o29x2846,
   o29x3504, o29x3600, o29x3206] q29x2f5_part_0036 q29x2f5_part_0037 q29x2f5_part_0038
    q29x2f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0041 : Tree := (.split [o29x2733, o29x2769, o29x2518,
    o29x2820, o29x2770, o29x2655, o29x2656, o29x2519,
   o29x2760, o29x2895, o29x2749, o29x2697, o29x2657, o29x2890, o29x3580, o29x2743, o29x2597,
   o29x2598, o29x2587, o29x2894, o29x2701, o29x2642, o29x2609, o29x2610, o29x2858, o29x2476,
   o29x2872, o29x2627, o29x2839, o29x2663, o29x2882, o29x2909, o29x2635, o29x2602, o29x3299,
   o29x2745, o29x3336, o29x2497, o29x2618, o29x2896, o29x2786, o29x2641, o29x2583, o29x2711,
   o29x2847, o29x2686, o29x2919, o29x2812, o29x2795, o29x2827, o29x2720, o29x3673] q29x2f5_part_0025
    q29x2f5_part_0030 q29x2f5_part_0035 q29x2f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0042 : Tree := (.leaf [o29x2476,
   o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0043 : Tree := (.leaf [o29x3181,o29x2476,o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0044 : Tree := (.leaf [o29x2768,o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0045 : Tree := (.leaf [o29x2768])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0046 : Tree := (.split [o29x2868, o29x2634, o29x2560,
    o29x3049, o29x3350, o29x3421,
   o29x2749, o29x2522, o29x2598, o29x2894, o29x3058, o29x2857, o29x2609, o29x2610, o29x2627,
   o29x2781, o29x3344, o29x2580, o29x2618, o29x2787, o29x2861, o29x3495] q29x2f5_part_0042
    q29x2f5_part_0043 q29x2f5_part_0044 q29x2f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0047 : Tree := (.leaf [o29x2868, o29x2518, o29x2861,
    o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0048 : Tree := (.leaf [o29x2768,o29x2895,o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0049 : Tree := (.leaf [o29x3338,o29x2768,o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0050 : Tree := (.leaf [o29x2768,o29x2895,o29x3189])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0051 : Tree := (.split [o29x2634, o29x2560, o29x3181,
    o29x2749, o29x2522, o29x2597, o29x2598, o29x2894,
   o29x2470, o29x2609, o29x2610, o29x2476, o29x2627, o29x3336, o29x3094, o29x2618, o29x2896,
   o29x2787, o29x2919] q29x2f5_part_0047 q29x2f5_part_0048 q29x2f5_part_0049 q29x2f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0056 : Tree := (.split [o29x3338, o29x2768, o29x2868,
    o29x2560, o29x3049, o29x3180, o29x3350, o29x2522,
   o29x2995, o29x3081, o29x2800, o29x3189, o29x3344, o29x2861, o29x3294] q29x2f5_part_0052
    q29x2f5_part_0053 q29x2f5_part_0054 q29x2f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0057 : Tree := (.leaf [o29x2560, o29x3350, o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0058 : Tree := (.leaf [o29x2895])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0059 : Tree := (.leaf [o29x2864])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0060 : Tree := (.leaf [o29x2864,o29x2895])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0061 : Tree := (.split [o29x3338, o29x2768, o29x2868,
    o29x3049, o29x3421, o29x2522, o29x2598, o29x2894,
   o29x3189, o29x3211, o29x3336, o29x3294] q29x2f5_part_0057 q29x2f5_part_0058 q29x2f5_part_0059
    q29x2f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0062 : Tree := (.split [o29x3251, o29x2880, o29x2733,
    o29x2904, o29x3326, o29x2519, o29x2889, o29x2586,
   o29x3106, o29x3580, o29x2743, o29x2920, o29x2866, o29x3078, o29x2701, o29x2549, o29x3130,
   o29x2533, o29x3057, o29x3577, o29x2908, o29x2858, o29x2874, o29x3508, o29x2872, o29x3478,
   o29x3610, o29x2911, o29x3146, o29x2641, o29x3507, o29x2583, o29x3504, o29x3471, o29x3497,
   o29x2812, o29x3674] q29x2f5_part_0046 q29x2f5_part_0051 q29x2f5_part_0056 q29x2f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0063 : Tree := (.leaf [o29x2634,
   o29x2560, o29x2518, o29x3181, o29x2760, o29x2522, o29x2909])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0064 : Tree := (.leaf
    [o29x2518,o29x2654,o29x2760,o29x2522,o29x2697,o29x3106,o29x2662,o29x2909])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0065 : Tree := (.leaf
    [o29x3251,o29x2889,o29x2522,o29x3308,o29x3189,o29x3149])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0066 : Tree := (.leaf
    [o29x3251,o29x2760,o29x2522,o29x3106,o29x3308,o29x3189])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0067 : Tree := (.split [o29x2656, o29x2749,
   o29x2586, o29x2463, o29x3078, o29x2587, o29x2549, o29x3130, o29x2609, o29x2908, o29x2874,
   o29x2872, o29x2627, o29x2745, o29x2787, o29x2641, o29x2583, o29x3471] q29x2f5_part_0063
    q29x2f5_part_0064 q29x2f5_part_0065 q29x2f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0068 : Tree := (.leaf [o29x2767, o29x2518,
   o29x2654, o29x2519, o29x2627])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0069 : Tree := (.leaf [o29x2767, o29x2809, o29x2518,
    o29x2654, o29x2519, o29x2775, o29x2814, o29x2627,
   o29x2819, o29x2686])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0070 : Tree := (.leaf
    [o29x2767,o29x2809,o29x3181,o29x2519,o29x3308,o29x3189,o29x2819,o29x3676])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0071 : Tree := (.leaf [o29x2767, o29x2809, o29x2654,
    o29x2773, o29x2775, o29x2814, o29x2819, o29x2616,
   o29x3677, o29x3678])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0072 : Tree := (.split [o29x2760, o29x2749, o29x3268,
    o29x2587, o29x2609, o29x2872, o29x2662, o29x2909,
   o29x2615, o29x2579, o29x2745, o29x2787, o29x3260, o29x2689] q29x2f5_part_0068 q29x2f5_part_0069
    q29x2f5_part_0070 q29x2f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0073 : Tree := (.leaf [o29x2868, o29x3049, o29x3326,
    o29x2522, o29x2463])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0074 : Tree := (.leaf
    [o29x3049,o29x2760,o29x2749,o29x2463,o29x2745,o29x3260])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0075 : Tree := (.leaf
    [o29x2868,o29x2864,o29x3049,o29x3326,o29x2641])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0076 : Tree := (.leaf [o29x3286,o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0077 : Tree := (.split [o29x3251, o29x2586, o29x3075,
    o29x3106, o29x3268, o29x3308, o29x2743, o29x3189,
   o29x2549, o29x3130, o29x3058, o29x2874, o29x2615, o29x3679, o29x3149, o29x3294] q29x2f5_part_0073
    q29x2f5_part_0074 q29x2f5_part_0075 q29x2f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0078 : Tree := (.leaf [o29x2749, o29x2549, o29x3058,
    o29x2874,
   o29x2615, o29x2745, o29x3679, o29x2689])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0079 : Tree := (.leaf
    [o29x2767,o29x2825,o29x2773,o29x2775,o29x3605,o29x2745])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0080 : Tree := (.leaf
    [o29x3286,o29x2586,o29x3209,o29x2549,o29x3058])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0081 : Tree := (.leaf
    [o29x2767,o29x3286,o29x2825,o29x3058,o29x3605])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0082 : Tree := (.split [o29x3251, o29x2760, o29x3075,
    o29x3268, o29x2587, o29x3189, o29x3130, o29x2819,
   o29x3260, o29x3278, o29x3678, o29x3294] q29x2f5_part_0078 q29x2f5_part_0079 q29x2f5_part_0080
    q29x2f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0083 : Tree := (.split [o29x2768, o29x2880, o29x2733,
    o29x2769, o29x2904, o29x2820, o29x2655, o29x2895,
   o29x3325, o29x2734, o29x2597, o29x2598, o29x2920, o29x2894, o29x3211, o29x2476, o29x3508,
   o29x2744, o29x3610, o29x2882, o29x3572, o29x3299, o29x3146, o29x3336, o29x3314, o29x3675,
   o29x2711, o29x3504, o29x2919, o29x3152, o29x2795, o29x2797] q29x2f5_part_0067 q29x2f5_part_0072
    q29x2f5_part_0077 q29x2f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0084 : Tree := (.split [o29x2546, o29x2893, o29x2624,
    o29x3267, o29x2881, o29x3319, o29x3437,
    o29x2826, o29x2898, o29x2906, o29x2696, o29x3295, o29x2761, o29x2907, o29x2532, o29x2891,
    o29x2606, o29x2928, o29x2828, o29x2900, o29x2815, o29x2629, o29x2782, o29x2818, o29x2912,
    o29x2677, o29x3669, o29x3247, o29x2885, o29x3312, o29x2680, o29x2886, o29x2829, o29x2887,
    o29x2622, o29x2918, o29x3156, o29x2897, o29x2790, o29x2687, o29x3472, o29x2746, o29x2914,
    o29x2504, o29x2719, o29x3291, o29x2964, o29x2892, o29x2796, o29x3609, o29x2813]
    q29x2f5_part_0020 q29x2f5_part_0041 q29x2f5_part_0062 q29x2f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0085 : Tree := (.leaf [o29x2768, o29x2900, o29x2829,
   o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0086 : Tree := (.leaf [o29x2768,o29x2758,o29x2670])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0087 : Tree := (.leaf [o29x2900,o29x2829])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0088 : Tree := (.leaf [o29x2768,o29x2758,o29x2670,o29x2829])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0089 : Tree := (.split [o29x2546, o29x2593,
   o29x2518, o29x2742, o29x2456, o29x2625, o29x2749, o29x2461, o29x2828, o29x2609, o29x2666,
   o29x2601, o29x2673, o29x2759, o29x2846, o29x2505] q29x2f5_part_0085 q29x2f5_part_0086
    q29x2f5_part_0087 q29x2f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0090 : Tree := (.leaf [o29x2651, o29x2547])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0091 : Tree := (.leaf [o29x2651,o29x2547])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0093 : Tree := (.leaf [o29x3196])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0094 : Tree := (.split [o29x2768, o29x2593, o29x2518,
    o29x2742, o29x2758, o29x2456, o29x2749, o29x2468,
   o29x2743, o29x2609, o29x2666, o29x2670, o29x2601, o29x2673, o29x2759, o29x2738, o29x3599,
   o29x2505, o29x2794] q29x2f5_part_0090 q29x2f5_part_0091 q29x2f5_part_0092 q29x2f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0095 : Tree := (.leaf [o29x2904, o29x2518, o29x2456,
    o29x2519, o29x2900,
   o29x2846])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0096 : Tree := (.leaf
    [o29x2768,o29x2593,o29x2518,o29x2456,o29x2670,o29x2601,o29x2673,o29x2505])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0097 : Tree := (.leaf [o29x2904,o29x2518,o29x2519,o29x2900])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0098 : Tree := (.leaf [o29x2768,o29x2518,o29x3508])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0099 : Tree := (.split [o29x2546, o29x3319, o29x3437,
    o29x2749, o29x2828, o29x2609, o29x2666, o29x3605,
   o29x3498, o29x3312, o29x2829] q29x2f5_part_0095 q29x2f5_part_0096 q29x2f5_part_0097
    q29x2f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0100 : Tree := (.leaf [o29x2518, o29x2456,
   o29x3437, o29x2743, o29x2609])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0101 : Tree := (.leaf
    [o29x2752,o29x2456,o29x3437,o29x2698,o29x2743,o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0102 : Tree := (.leaf
    [o29x3437,o29x2609,o29x3508,o29x3672,o29x3278])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0103 : Tree := (.leaf
    [o29x2698,o29x3508,o29x2807,o29x2738,o29x3278])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0104 : Tree := (.split [o29x2768, o29x2593, o29x2742,
    o29x2758, o29x2749, o29x3404, o29x2814, o29x2828,
   o29x3196, o29x2670, o29x2601, o29x2673, o29x3599, o29x2505] q29x2f5_part_0100 q29x2f5_part_0101
    q29x2f5_part_0102 q29x2f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0105 : Tree := (.split [o29x2733,
   o29x2769, o29x2652, o29x2820, o29x2654, o29x2855, o29x2656, o29x2772, o29x3446, o29x2895,
   o29x2906, o29x2696, o29x2657, o29x2761, o29x2954, o29x2659, o29x2467, o29x2597, o29x2660,
   o29x2598, o29x2808, o29x2606, o29x2473, o29x2610, o29x2476, o29x2662, o29x2663, o29x2778,
   o29x2882, o29x3272, o29x2779, o29x2479, o29x2724, o29x2668, o29x2602, o29x2629, o29x2674,
   o29x3681, o29x2618, o29x2896, o29x2786, o29x2680, o29x2787, o29x3156, o29x2686, o29x2687,
   o29x3296, o29x2719, o29x2812, o29x2693, o29x2827, o29x2720] q29x2f5_part_0089 q29x2f5_part_0094
    q29x2f5_part_0099 q29x2f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0106 : Tree := (.leaf [o29x2651,
   o29x2518, o29x2761, o29x2468, o29x2724])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0107 : Tree := (.leaf
    [o29x2651,o29x2468,o29x2814,o29x2724,o29x2810])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0108 : Tree := (.leaf
    [o29x3446,o29x2761,o29x2814,o29x2724,o29x3156,o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0109 : Tree := (.leaf [o29x2806,o29x2814,o29x2810,o29x3672])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0110 : Tree := (.split [o29x2559, o29x2733, o29x2456,
   o29x2774, o29x2547, o29x2743, o29x2473, o29x2807, o29x2607, o29x3296] q29x2f5_part_0106
    q29x2f5_part_0107 q29x2f5_part_0108 q29x2f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0111 : Tree := (.leaf [o29x2651, o29x2733, o29x2749])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0112 : Tree := (.leaf [o29x2733,o29x2749])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0113 : Tree := (.leaf [o29x2733,o29x2749])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0114 : Tree := (.leaf [o29x3298,o29x3671])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0115 : Tree := (.split [o29x2559, o29x2456, o29x2547,
    o29x2806, o29x2814, o29x2473, o29x2626, o29x3406,
   o29x2831, o29x2807, o29x2810, o29x2602, o29x3282, o29x2607, o29x3672, o29x2729] q29x2f5_part_0111
    q29x2f5_part_0112 q29x2f5_part_0113 q29x2f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0116 : Tree := (.leaf [o29x2456, o29x2749, o29x2598,
    o29x2602, o29x3156, o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0117 : Tree := (.leaf
    [o29x2456,o29x2749,o29x2806,o29x2598,o29x2810,o29x2602,o29x3282])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0118 : Tree := (.leaf
    [o29x2598,o29x3508,o29x3156,o29x3278,o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0119 : Tree := (.leaf
    [o29x2806,o29x3508,o29x2810,o29x3278,o29x2827])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0120 : Tree := (.split [o29x2733, o29x3446, o29x2814,
    o29x2473, o29x3406, o29x2807, o29x2724, o29x3672,
   o29x3296] q29x2f5_part_0116 q29x2f5_part_0117 q29x2f5_part_0118 q29x2f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0121 : Tree := (.leaf [o29x2456, o29x2547,
   o29x2473])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0122 : Tree := (.leaf [o29x2547,o29x2473])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0123 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0124 : Tree := (.leaf [o29x3286,o29x3241])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0125 : Tree := (.split [o29x3298, o29x2806, o29x2814,
    o29x2626, o29x3406, o29x2831, o29x2807, o29x2801,
   o29x3256, o29x3134, o29x3282, o29x2607, o29x2729, o29x3671] q29x2f5_part_0121 q29x2f5_part_0122
    q29x2f5_part_0123 q29x2f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0126 : Tree := (.split [o29x2768, o29x2752, o29x2769,
    o29x2593, o29x2809, o29x2652, o29x2742, o29x2763,
   o29x2654, o29x2895, o29x3295, o29x3245, o29x2954, o29x2659, o29x3404, o29x2698, o29x2776,
   o29x2597, o29x2660, o29x2808, o29x2606, o29x2476, o29x2777, o29x2662, o29x2663, o29x2778,
   o29x2882, o29x2737, o29x2779, o29x3607, o29x2479, o29x2909, o29x2666, o29x2668, o29x2670,
   o29x2601, o29x2629, o29x2673, o29x2786, o29x2680, o29x2738, o29x2788, o29x2687, o29x2791,
   o29x2505, o29x2812, o29x2794, o29x3598, o29x2720] q29x2f5_part_0110 q29x2f5_part_0115
    q29x2f5_part_0120 q29x2f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0127 : Tree := (.leaf [o29x2546, o29x2904, o29x2652,
    o29x2881, o29x2749,
   o29x2954, o29x2920, o29x2900, o29x2779, o29x2602])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0128 : Tree := (.leaf
    [o29x2546,o29x2652,o29x2749,o29x2954,o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0129 : Tree := (.leaf [o29x2546, o29x2904, o29x2881,
    o29x2749, o29x2907, o29x2920, o29x2900, o29x3677,
   o29x2689, o29x3678])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0130 : Tree := (.leaf
    [o29x2546,o29x2904,o29x3184,o29x3209,o29x2954,o29x3083,o29x2900,o29x3683])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0131 : Tree := (.split [o29x2654, o29x3319,
   o29x2761, o29x2606, o29x2609, o29x2662, o29x2778, o29x3330, o29x2909, o29x2616, o29x2787,
   o29x2966, o29x2504, o29x2719] q29x2f5_part_0127 q29x2f5_part_0128 q29x2f5_part_0129
    q29x2f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0132 : Tree := (.leaf [o29x2652, o29x2742, o29x2855,
    o29x3403, o29x2749, o29x2761, o29x2609,
   o29x2787])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0133 : Tree := (.leaf
    [o29x2752,o29x2593,o29x2652,o29x2742,o29x3209,o29x2761,o29x2787])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0134 : Tree := (.leaf
    [o29x3286,o29x2742,o29x3403,o29x3184,o29x2761,o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0135 : Tree := (.leaf
    [o29x3286,o29x2742,o29x2758,o29x3184,o29x3083,o29x3339])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0136 : Tree := (.split [o29x2763, o29x2654, o29x2596,
    o29x2657, o29x3404, o29x2698, o29x3118, o29x2606,
   o29x2777, o29x2662, o29x2778, o29x2807, o29x2779, o29x2479, o29x2909, o29x2668, o29x3571,
   o29x2719] q29x2f5_part_0132 q29x2f5_part_0133 q29x2f5_part_0134 q29x2f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0137 : Tree := (.leaf [o29x2546, o29x2881, o29x2898,
    o29x2907,
   o29x3504, o29x2719])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0138 : Tree := (.leaf
    [o29x2654,o29x2698,o29x3137,o29x2807,o29x2616,o29x3684,o29x2966,o29x2719])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0139 : Tree := (.leaf
    [o29x2546,o29x3251,o29x3181,o29x3137,o29x3504])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0140 : Tree := (.leaf
    [o29x3251,o29x2763,o29x3181,o29x2698,o29x3137])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0141 : Tree := (.split [o29x3286, o29x3208, o29x3319,
    o29x2761, o29x3404, o29x2606, o29x3083, o29x2900,
   o29x3330, o29x3256, o29x3146, o29x3677] q29x2f5_part_0137 q29x2f5_part_0138 q29x2f5_part_0139
    q29x2f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0142 : Tree := (.leaf [o29x3136, o29x2654, o29x2596,
    o29x2761, o29x3330, o29x2719])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0143 : Tree := (.leaf
    [o29x2837,o29x3136,o29x2742,o29x2596,o29x3245])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0144 : Tree := (.leaf [o29x3251,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0145 : Tree := (.leaf
    [o29x2837,o29x2834,o29x3136,o29x3245,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0146 : Tree := (.split [o29x3286, o29x2763, o29x3208,
    o29x3403, o29x3319, o29x3184, o29x3404, o29x2698,
   o29x2660, o29x3083, o29x3137, o29x2807, o29x3684, o29x3256, o29x3339, o29x2966] q29x2f5_part_0142
    q29x2f5_part_0143 q29x2f5_part_0144 q29x2f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0147 : Tree := (.split [o29x2768, o29x2880, o29x2733,
    o29x2769, o29x2809, o29x2820, o29x3267, o29x2826,
   o29x2895, o29x2696, o29x3077, o29x2814, o29x2597, o29x2598, o29x2808, o29x2828, o29x2476,
   o29x3508, o29x3610, o29x2882, o29x3682, o29x2724, o29x3196, o29x3605, o29x2629, o29x3411,
   o29x2680, o29x2886, o29x3156, o29x3472, o29x3296, o29x3278] q29x2f5_part_0131 q29x2f5_part_0136
    q29x2f5_part_0141 q29x2f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0148 : Tree := (.leaf [o29x2880, o29x2820, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0149 : Tree := (.leaf [o29x2837,o29x2652,o29x2801,o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0150 : Tree := (.leaf [o29x2880,o29x2820,o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0151 : Tree := (.leaf [o29x2837,o29x3265,o29x2801])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0152 : Tree := (.split [o29x2752, o29x2593, o29x2742,
    o29x2654, o29x3209, o29x2597,
   o29x2598, o29x2808, o29x2548, o29x2662, o29x2663, o29x2882, o29x2779, o29x2909, o29x2629,
   o29x3296, o29x3407, o29x2827, o29x2720] q29x2f5_part_0148 q29x2f5_part_0149 q29x2f5_part_0150
    q29x2f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0153 : Tree := (.leaf [o29x3209, o29x2882, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0154 : Tree := (.leaf [o29x2882,o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0155 : Tree := (.leaf [o29x2880])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0156 : Tree := (.leaf [o29x2880,o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0157 : Tree := (.split [o29x2837, o29x2752, o29x2593,
    o29x3136, o29x2742, o29x2654, o29x3241, o29x3526,
   o29x2597, o29x2808, o29x3137, o29x2662, o29x2663, o29x2831, o29x2779, o29x2801, o29x2909,
   o29x2629, o29x3339, o29x2914, o29x3407, o29x2720] q29x2f5_part_0153 q29x2f5_part_0154
    q29x2f5_part_0155 q29x2f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0158 : Tree := (.leaf [o29x2820])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0159 : Tree := (.leaf [o29x2593,o29x3241,o29x2801])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0160 : Tree := (.leaf [o29x2834,o29x2820])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0161 : Tree := (.leaf [o29x2834])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0162 : Tree := (.split [o29x2837, o29x3265, o29x2880,
    o29x3136, o29x2742, o29x3526, o29x3077, o29x2597,
   o29x2808, o29x3083, o29x3256, o29x3339] q29x2f5_part_0158 q29x2f5_part_0159 q29x2f5_part_0160
    q29x2f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0167 : Tree := (.split [o29x2837, o29x3265, o29x2880,
    o29x2593, o29x3136, o29x3073, o29x2742, o29x3241,
   o29x3242, o29x2891, o29x3188, o29x3083, o29x2801, o29x3256, o29x3283] q29x2f5_part_0163
    q29x2f5_part_0164 q29x2f5_part_0165 q29x2f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0168 : Tree := (.split [o29x2768, o29x3286, o29x2769,
    o29x2809, o29x2763, o29x2758, o29x3403, o29x3446,
   o29x3245, o29x2954, o29x2659, o29x3404, o29x2698, o29x2806, o29x2814, o29x2776, o29x2660,
   o29x3118, o29x3474, o29x3508, o29x3406, o29x3475, o29x2777, o29x2778, o29x3610, o29x3272,
   o29x2807, o29x3607, o29x2479, o29x2668, o29x3571, o29x3605, o29x3414, o29x2786, o29x3685,
   o29x2788, o29x3278] q29x2f5_part_0152 q29x2f5_part_0157 q29x2f5_part_0162 q29x2f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0169 : Tree := (.split [o29x2805, o29x2767, o29x2798,
    o29x2770, o29x2825, o29x2655, o29x3292, o29x2760,
   o29x2773, o29x3325, o29x2775, o29x3268, o29x2734, o29x3543, o29x2735, o29x2700, o29x2587,
   o29x2800, o29x2744, o29x2819, o29x2780, o29x2665, o29x2899, o29x2811, o29x2815, o29x2635,
   o29x2781, o29x3572, o29x2782, o29x2818, o29x3299, o29x3250, o29x2576, o29x2756, o29x2579,
   o29x2745, o29x3346, o29x2885, o29x2913, o29x2918, o29x2789, o29x2790, o29x2919, o29x2746,
   o29x3680, o29x3328, o29x2851, o29x2795, o29x2797, o29x2813, o29x3206] q29x2f5_part_0105
    q29x2f5_part_0126 q29x2f5_part_0147 q29x2f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0170 : Tree := (.leaf [o29x2560, o29x2532, o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0171 : Tree := (.leaf [o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0172 : Tree := (.leaf
    [o29x2996,o29x2819,o29x3290,o29x3341,o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0173 : Tree := (.leaf [o29x2819,o29x3290,o29x3341])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0174 : Tree := (.split [o29x2768, o29x3267, o29x2521,
    o29x2906, o29x3344, o29x3327] q29x2f5_part_0170 q29x2f5_part_0171 q29x2f5_part_0172
    q29x2f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0175 : Tree := (.leaf [o29x2532,o29x3327])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0176 : Tree := (.leaf [o29x2895,o29x2532])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0177 : Tree := (.leaf [o29x2819,o29x3341,o29x3327])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0178 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0179 : Tree := (.split
    [o29x2768,o29x3267,o29x2906,o29x2598,o29x3290] q29x2f5_part_0175 q29x2f5_part_0176
    q29x2f5_part_0177 q29x2f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0180 : Tree := (.leaf [o29x3267, o29x2828])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0181 : Tree := (.leaf [o29x2768,o29x3267])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0182 : Tree := (.leaf [o29x3045,o29x3084,o29x3346])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0183 : Tree := (.leaf [o29x3045,o29x2768])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0184 : Tree := (.split [o29x2521, o29x2906, o29x2996,
    o29x2819, o29x3344, o29x3290, o29x3341, o29x3327] q29x2f5_part_0180 q29x2f5_part_0181
    q29x2f5_part_0182 q29x2f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0185 : Tree := (.leaf [o29x3327])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0186 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0187 : Tree := (.leaf [o29x3327])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0188 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0189 : Tree := (.split
    [o29x2768,o29x3071,o29x3267,o29x3211,o29x3290,o29x3336,o29x3341] q29x2f5_part_0185
    q29x2f5_part_0186 q29x2f5_part_0187 q29x2f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0190 : Tree := (.split [o29x2546, o29x2893, o29x2624,
    o29x3338, o29x2868, o29x2904,
   o29x2864, o29x3049, o29x3180, o29x3326, o29x3319, o29x3437, o29x2889, o29x2586, o29x2898,
   o29x3157, o29x2743, o29x3081, o29x3317, o29x2701, o29x2549, o29x2533, o29x3058, o29x2858,
   o29x2744, o29x3023, o29x2879, o29x2887, o29x3507, o29x3495, o29x3504, o29x3471, o29x3472,
   o29x2892] q29x2f5_part_0174 q29x2f5_part_0179 q29x2f5_part_0184 q29x2f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0191 : Tree := (.leaf [o29x2874, o29x3002])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0192 : Tree := (.leaf [o29x3071])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0193 : Tree := (.leaf [o29x3338])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0194 : Tree := (.leaf [o29x3071])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0195 : Tree := (.split [o29x2546, o29x2893, o29x2624,
    o29x2868, o29x2889,
   o29x2586, o29x2549, o29x3675, o29x3504, o29x3149, o29x3692] q29x2f5_part_0191 q29x2f5_part_0192
    q29x2f5_part_0193 q29x2f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0196 : Tree := (.leaf [o29x2586, o29x2549, o29x2858,
    o29x3393])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0197 : Tree := (.leaf [o29x2767,o29x3137,o29x3605])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0198 : Tree := (.leaf [o29x3071,o29x2868,o29x2549,o29x3204])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0199 : Tree := (.leaf [o29x3693,o29x3179,o29x3145])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0200 : Tree := (.split [o29x2546, o29x2805, o29x2624,
    o29x2655, o29x2775, o29x2814, o29x2815, o29x3411,
   o29x3675, o29x3504, o29x2919] q29x2f5_part_0196 q29x2f5_part_0197 q29x2f5_part_0198
    q29x2f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0201 : Tree := (.leaf
    [o29x2546,o29x2893,o29x2624,o29x3071,o29x2868,o29x3081,o29x2533,o29x3419])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0202 : Tree := (.leaf [o29x2546, o29x2624])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0203 : Tree := (.leaf [o29x2624,o29x2798,o29x3693])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0204 : Tree := (.leaf
    [o29x3133,o29x3045,o29x3334,o29x3081,o29x3144,o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0205 : Tree := (.leaf
    [o29x3133,o29x3045,o29x3136,o29x2825,o29x3266,o29x3334])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0206 : Tree := (.split [o29x2893, o29x3071, o29x2868,
    o29x3179, o29x3128, o29x2769, o29x3049, o29x3182,
   o29x2991, o29x2775, o29x3268, o29x3145, o29x2724, o29x3411, o29x3694, o29x3204] q29x2f5_part_0202
    q29x2f5_part_0203 q29x2f5_part_0204 q29x2f5_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0207 : Tree := (.split [o29x3689, o29x2768, o29x3286,
    o29x2904, o29x2864, o29x3267, o29x3326, o29x3319,
   o29x2895, o29x2898, o29x3157, o29x3332, o29x2598, o29x3211, o29x2828, o29x3058, o29x3358,
   o29x2744, o29x3610, o29x3003, o29x3682, o29x2571, o29x3586, o29x3690, o29x2883, o29x3594,
   o29x3589, o29x3299, o29x2611, o29x2608, o29x2675, o29x2821, o29x3492, o29x2860, o29x3290,
   o29x3336, o29x3112, o29x2711, o29x3495, o29x3156, o29x2790, o29x3472, o29x3343, o29x2875,
   o29x3691, o29x3596, o29x2892] q29x2f5_part_0195 q29x2f5_part_0200 q29x2f5_part_0201
    q29x2f5_part_0206)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0209 : Tree := (.leaf [o29x2879])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0212 : Tree := (.split [o29x2546, o29x2521, o29x3333,
    o29x2996,
   o29x2549, o29x3344, o29x3507, o29x3327] q29x2f5_part_0208 q29x2f5_part_0209 q29x2f5_part_0210
    q29x2f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0213 : Tree := (.leaf [o29x2546, o29x2768, o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0214 : Tree := (.leaf [o29x2546,o29x2768,o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0215 : Tree := (.leaf [o29x2546,o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0216 : Tree := (.leaf [o29x3336])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0217 : Tree := (.split [o29x3689, o29x3286, o29x3182,
    o29x2586, o29x2701, o29x3239, o29x3289, o29x3507,
   o29x3345] q29x2f5_part_0213 q29x2f5_part_0214 q29x2f5_part_0215 q29x2f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0218 : Tree := (.leaf [o29x3507])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0219 : Tree := (.leaf [o29x3507])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0220 : Tree := (.leaf [o29x3141])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0221 : Tree := (.leaf [o29x3286])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0222 : Tree := (.split
    [o29x2592,o29x3182,o29x3333,o29x2996,o29x3344,o29x2887,o29x3327] q29x2f5_part_0218
    q29x2f5_part_0219 q29x2f5_part_0220 q29x2f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0223 : Tree := (.leaf [o29x3333, o29x2701,
   o29x3344, o29x3507, o29x3345, o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0224 : Tree := (.leaf [o29x2586,o29x3336,o29x3507,o29x3345])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0225 : Tree := (.leaf
    [o29x3133,o29x3333,o29x2998,o29x3344,o29x3345,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0226 : Tree := (.leaf [o29x3336,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0227 : Tree := (.split [o29x3322, o29x3286, o29x3182,
    o29x3239, o29x3289, o29x3141] q29x2f5_part_0223 q29x2f5_part_0224 q29x2f5_part_0225
    q29x2f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0228 : Tree := (.split [o29x2893, o29x3045, o29x3338,
    o29x2868, o29x3128, o29x2864, o29x3049, o29x3073,
   o29x3180, o29x3329, o29x3326, o29x3319, o29x2987, o29x2889, o29x2898, o29x3209, o29x3157,
   o29x3185, o29x2890, o29x3332, o29x3293, o29x3334, o29x2743, o29x3081, o29x3317, o29x3211,
   o29x3335, o29x3144, o29x3145, o29x2858, o29x3297, o29x3330, o29x3250, o29x3111, o29x3013,
   o29x3014, o29x3290, o29x3112, o29x3346, o29x3095, o29x3023, o29x3340, o29x3026, o29x3341,
   o29x3695, o29x3343, o29x3696, o29x3328] q29x2f5_part_0212 q29x2f5_part_0217 q29x2f5_part_0222
    q29x2f5_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0229 : Tree := (.leaf [o29x3338, o29x3329, o29x2586,
    o29x3293, o29x2701, o29x3345, o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0230 : Tree := (.leaf [o29x3133,o29x3293,o29x2892])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0231 : Tree := (.leaf
    [o29x3133,o29x3329,o29x3293,o29x2701,o29x3239,o29x3345,o29x3141])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0232 : Tree := (.leaf [o29x3133,o29x3329,o29x3293,o29x3141])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0233 : Tree := (.split [o29x3689, o29x3179, o29x2987,
    o29x3157, o29x3332,
   o29x3334, o29x3335, o29x3144, o29x3297, o29x3570, o29x3690, o29x3112, o29x3328] q29x2f5_part_0229
    q29x2f5_part_0230 q29x2f5_part_0231 q29x2f5_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0234 : Tree := (.leaf [o29x2987, o29x3112, o29x3694,
    o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0235 : Tree := (.leaf
    [o29x2769,o29x3136,o29x3268,o29x3112,o29x3694])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0236 : Tree := (.leaf
    [o29x3136,o29x2987,o29x3293,o29x3112,o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0237 : Tree := (.leaf
    [o29x2769,o29x3136,o29x2987,o29x3293,o29x3126,o29x3112,o29x3694,o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0238 : Tree := (.split [o29x3133, o29x3689, o29x3179,
    o29x3157, o29x3332, o29x3334, o29x3144, o29x3690,
   o29x3141] q29x2f5_part_0234 q29x2f5_part_0235 q29x2f5_part_0236 q29x2f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0239 : Tree := (.leaf [o29x3330])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0241 : Tree := (.leaf [o29x3330,o29x3026])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0242 : Tree := (.leaf [o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0243 : Tree := (.split [o29x3133, o29x3689, o29x3179,
    o29x3329, o29x2987, o29x3157, o29x3332, o29x3293,
   o29x3334, o29x3144, o29x3297, o29x3239, o29x3112, o29x3328, o29x3141] q29x2f5_part_0239
    q29x2f5_part_0240 q29x2f5_part_0241 q29x2f5_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0244 : Tree := (.leaf [o29x3689, o29x3157, o29x3332,
   o29x3334, o29x3126, o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0245 : Tree := (.leaf [o29x3319,o29x3117,o29x3126])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0246 : Tree := (.leaf
    [o29x3689,o29x3332,o29x3334,o29x3126,o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0247 : Tree := (.leaf [o29x3117,o29x3126,o29x3249])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0248 : Tree := (.split [o29x3133, o29x3179, o29x3292,
    o29x2987, o29x2992, o29x3293, o29x3186, o29x3188,
   o29x3144, o29x3297, o29x3112, o29x3123, o29x3141] q29x2f5_part_0244 q29x2f5_part_0245
    q29x2f5_part_0246 q29x2f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0249 : Tree := (.split [o29x2893, o29x3045, o29x2768,
    o29x3286, o29x2868, o29x3128, o29x2864, o29x3049,
   o29x3073, o29x3180, o29x3208, o29x3182, o29x3326, o29x2895, o29x2889, o29x2991, o29x3077,
   o29x3118, o29x3081, o29x3211, o29x3145, o29x3289, o29x3697, o29x3250, o29x3256, o29x3111,
   o29x3013, o29x3623, o29x3014, o29x3290, o29x3336, o29x3419, o29x3698, o29x3495, o29x3230,
   o29x3132, o29x3343, o29x3204] q29x2f5_part_0233 q29x2f5_part_0238 q29x2f5_part_0243
    q29x2f5_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0250 : Tree := (.split [o29x3251, o29x3503, o29x2880,
    o29x2733, o29x2820, o29x3181, o29x2881, o29x2826,
   o29x3075, o29x3325, o29x3288, o29x3580, o29x3308, o29x3448, o29x2597, o29x2920, o29x2866,
   o29x3078, o29x2867, o29x2891, o29x2800, o29x3189, o29x2928, o29x3191, o29x3085, o29x3577,
   o29x2900, o29x3508, o29x3478, o29x3686, o29x3687, o29x2783, o29x3016, o29x2871, o29x3688,
   o29x3146, o29x3094, o29x2885, o29x3312, o29x3672, o29x2886, o29x3153, o29x3468, o29x3199,
   o29x3135, o29x3202, o29x3679, o29x3476, o29x2914, o29x3296, o29x2719, o29x3294, o29x3523,
   o29x2812, o29x3152] q29x2f5_part_0190 q29x2f5_part_0207 q29x2f5_part_0228 q29x2f5_part_0249)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0251 : Tree := (.leaf [o29x2546,
   o29x3058, o29x3504])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0252 : Tree := (.leaf [o29x2763,o29x2698,o29x3272,o29x3162])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0253 : Tree := (.leaf [o29x3689,o29x3128,o29x3001])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0254 : Tree := (.leaf [o29x3400,o29x2837,o29x2698,o29x3014])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0255 : Tree := (.split [o29x2805, o29x2767, o29x2798,
   o29x2881, o29x2696, o29x2920, o29x3682, o29x3605, o29x2629, o29x2790] q29x2f5_part_0251
    q29x2f5_part_0252 q29x2f5_part_0253 q29x2f5_part_0254)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0256 : Tree := (.leaf [o29x3400])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0257 : Tree := (.leaf [o29x3357,o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0258 : Tree := (.leaf [o29x3400])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0259 : Tree := (.leaf [o29x3400])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0260 : Tree := (.split [o29x2805, o29x2767, o29x2837,
    o29x2798, o29x2763, o29x2758, o29x2698, o29x3682,
   o29x3605, o29x3703, o29x3339] q29x2f5_part_0256 q29x2f5_part_0257 q29x2f5_part_0258
    q29x2f5_part_0259)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0261 : Tree := (.leaf [o29x2624, o29x3689, o29x2798])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0262 : Tree := (.leaf [o29x2767,o29x2798])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0263 : Tree := (.leaf
    [o29x3133,o29x3045,o29x3049,o29x2898,o29x3157,o29x3271])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0264 : Tree := (.leaf
    [o29x3133,o29x3045,o29x3126,o29x3188,o29x3271,o29x3247])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0265 : Tree := (.split [o29x2805, o29x3400, o29x2837,
    o29x3179, o29x2733, o29x3128, o29x3136, o29x2881,
   o29x3182, o29x3319, o29x2991, o29x3001, o29x3690, o29x3014, o29x3199, o29x3152] q29x2f5_part_0261
    q29x2f5_part_0262 q29x2f5_part_0263 q29x2f5_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0266 : Tree := (.leaf
    [o29x2805,o29x2767,o29x3400,o29x2837,o29x2798,o29x2806,o29x3188,o29x3703])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0267 : Tree := (.split [o29x3251, o29x3693, o29x2880,
    o29x2834, o29x2809, o29x2820,
   o29x2825, o29x3266, o29x3325, o29x3268, o29x3245, o29x3077, o29x2597, o29x3254, o29x2828,
   o29x3508, o29x3358, o29x2744, o29x3137, o29x3003, o29x2724, o29x2815, o29x2635, o29x3572,
   o29x3594, o29x3299, o29x2756, o29x2783, o29x3702, o29x3492, o29x3277, o29x3694, o29x2824,
   o29x3486, o29x3675, o29x2967, o29x3488, o29x3156, o29x3230, o29x3296, o29x3123, o29x2716,
   o29x2717, o29x2793, o29x2748, o29x3596, o29x3477] q29x2f5_part_0255 q29x2f5_part_0260
    q29x2f5_part_0265 q29x2f5_part_0266)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0268 : Tree := (.leaf [o29x2820, o29x2700])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0269 : Tree := (.leaf [o29x2700,o29x3282])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0270 : Tree := (.leaf [o29x3251])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0271 : Tree := (.leaf [o29x2900,o29x3273,o29x3282])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0272 : Tree := (.split [o29x2880, o29x2770, o29x3325,
    o29x2597, o29x3230] q29x2f5_part_0268 q29x2f5_part_0269 q29x2f5_part_0270 q29x2f5_part_0271)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0273 : Tree := (.leaf [o29x2700])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0274 : Tree := (.leaf [o29x2593,o29x2700,o29x2801])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0275 : Tree := (.leaf [o29x2900,o29x3273,o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0276 : Tree := (.leaf
    [o29x3082,o29x2900,o29x2801,o29x3273,o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0277 : Tree := (.split
    [o29x2880,o29x2947,o29x2770,o29x3325,o29x3282,o29x3283] q29x2f5_part_0273 q29x2f5_part_0274
    q29x2f5_part_0275 q29x2f5_part_0276)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0278 : Tree := (.leaf [o29x3251])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0279 : Tree := (.leaf [o29x3282])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0280 : Tree := (.leaf [o29x3251])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0281 : Tree := (.leaf [o29x3282])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0282 : Tree := (.split
    [o29x3400,o29x2880,o29x3325,o29x3077,o29x3273,o29x2677,o29x3230] q29x2f5_part_0278
    q29x2f5_part_0279 q29x2f5_part_0280 q29x2f5_part_0281)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0283 : Tree := (.leaf [o29x2880, o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0284 : Tree := (.leaf [o29x3325,o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0285 : Tree := (.leaf [o29x3133,o29x2880])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0286 : Tree := (.leaf [o29x3133,o29x3053,o29x3609])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0287 : Tree := (.split [o29x2947, o29x2770, o29x3082,
    o29x2900, o29x3273, o29x3282, o29x2677, o29x3230] q29x2f5_part_0283 q29x2f5_part_0284
    q29x2f5_part_0285 q29x2f5_part_0286)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0288 : Tree := (.split [o29x2805, o29x2767, o29x2837,
    o29x2798, o29x3265, o29x2834, o29x2809, o29x3136,
   o29x3073, o29x2763, o29x2758, o29x2825, o29x3266, o29x3268, o29x3245, o29x3543, o29x2659,
   o29x3269, o29x2698, o29x2806, o29x2660, o29x3188, o29x2828, o29x3137, o29x3272, o29x3607,
   o29x2780, o29x2704, o29x3571, o29x3605, o29x3572, o29x3594, o29x2756, o29x3279] q29x2f5_part_0272
    q29x2f5_part_0277 q29x2f5_part_0282 q29x2f5_part_0287)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0289 : Tree := (.leaf [o29x2733, o29x3049, o29x3319,
    o29x3690,
   o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0290 : Tree := (.leaf [o29x3117,o29x3690,o29x3247,o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0291 : Tree := (.leaf
    [o29x2733,o29x3049,o29x3117,o29x3190,o29x3144,o29x3690,o29x3112,o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0292 : Tree := (.leaf
    [o29x3049,o29x3117,o29x3190,o29x3247,o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0293 : Tree := (.split [o29x3045, o29x3693, o29x3128,
    o29x3266, o29x3126,
   o29x3254, o29x3271, o29x3013, o29x3694] q29x2f5_part_0289 q29x2f5_part_0290 q29x2f5_part_0291
    q29x2f5_part_0292)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0294 : Tree := (.leaf [o29x3045, o29x3190, o29x2756])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0295 : Tree := (.leaf
    [o29x3265,o29x2763,o29x3233,o29x2659,o29x3190,o29x2756,o29x3285])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0296 : Tree := (.leaf [o29x3045,o29x3233,o29x3190,o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0297 : Tree := (.leaf
    [o29x3045,o29x3233,o29x2659,o29x3190,o29x3013,o29x3285,o29x3229])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0298 : Tree := (.split [o29x3693, o29x3128, o29x3266,
    o29x3117, o29x3126, o29x3270, o29x3254, o29x3271,
   o29x3706, o29x3247, o29x3694, o29x3249, o29x3123] q29x2f5_part_0294 q29x2f5_part_0295
    q29x2f5_part_0296 q29x2f5_part_0297)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0299 : Tree := (.leaf [o29x2987, o29x3268, o29x3144])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0300 : Tree := (.leaf
    [o29x3693,o29x3266,o29x3254,o29x3271,o29x3144,o29x3247])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0301 : Tree := (.leaf [o29x2987,o29x3144,o29x3297])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0302 : Tree := (.leaf
    [o29x3693,o29x3254,o29x3271,o29x3144,o29x3247])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0303 : Tree := (.split [o29x3045, o29x3128, o29x3115,
    o29x3295, o29x3117, o29x3126, o29x3081, o29x3190,
   o29x3127, o29x3013, o29x3112, o29x3694, o29x3123] q29x2f5_part_0299 q29x2f5_part_0300
    q29x2f5_part_0301 q29x2f5_part_0302)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0304 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0305 : Tree := (.leaf [o29x3260])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0306 : Tree := (.leaf [o29x3112])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0307 : Tree := (.leaf [o29x3220,o29x3260])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0308 : Tree := (.split [o29x3045, o29x3693, o29x3128,
    o29x3266, o29x3233, o29x3117, o29x3126, o29x3254,
   o29x3190, o29x3271, o29x3013, o29x3247, o29x3694, o29x3229, o29x3123] q29x2f5_part_0304
    q29x2f5_part_0305 q29x2f5_part_0306 q29x2f5_part_0307)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0309 : Tree := (.split [o29x2805, o29x3133, o29x3251,
    o29x2837, o29x2880, o29x3179, o29x2834, o29x3136,
   o29x3073, o29x3180, o29x2820, o29x2758, o29x3182, o29x3075, o29x2991, o29x3245, o29x3077,
   o29x3078, o29x3188, o29x3211, o29x3001, o29x3704, o29x3594, o29x3111, o29x3014, o29x3290,
   o29x3107, o29x3199, o29x3705, o29x3230, o29x3296, o29x3063, o29x3294, o29x3291, o29x3036,
   o29x3523, o29x3141, o29x3204] q29x2f5_part_0293 q29x2f5_part_0298 q29x2f5_part_0303
    q29x2f5_part_0308)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0310 : Tree := (.leaf [o29x2767, o29x2880, o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0311 : Tree := (.leaf [o29x2767,o29x2880,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0312 : Tree := (.leaf [o29x3296])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0313 : Tree := (.leaf [o29x2767,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0314 : Tree := (.split [o29x3251, o29x3693, o29x2763,
    o29x2991,
   o29x2659, o29x3607, o29x3285, o29x3199, o29x3229] q29x2f5_part_0310 q29x2f5_part_0311
    q29x2f5_part_0312 q29x2f5_part_0313)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0315 : Tree := (.leaf [o29x2704])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0316 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0317 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0318 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0319 : Tree := (.split [o29x2767, o29x2947, o29x3284,
    o29x2698, o29x3082, o29x3607, o29x3282, o29x2677] q29x2f5_part_0315 q29x2f5_part_0316
    q29x2f5_part_0317 q29x2f5_part_0318)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0320 : Tree := (.leaf [o29x2763, o29x3607,
   o29x3285, o29x3296])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0321 : Tree := (.leaf
    [o29x3284,o29x2659,o29x3607,o29x3108,o29x3285,o29x3283])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0322 : Tree := (.leaf [o29x3108,o29x3296])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0323 : Tree := (.leaf
    [o29x3045,o29x3284,o29x3246,o29x3108,o29x3285,o29x3283])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0324 : Tree := (.split [o29x3251, o29x3253, o29x2991,
    o29x3013, o29x3199, o29x3229] q29x2f5_part_0320 q29x2f5_part_0321 q29x2f5_part_0322
    q29x2f5_part_0323)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0325 : Tree := (.leaf [o29x3607])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0326 : Tree := (.leaf [o29x3607])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0327 : Tree := (.leaf [o29x3251])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0328 : Tree := (.leaf [o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0329 : Tree := (.split
    [o29x2732,o29x3284,o29x2991,o29x3082,o29x2780,o29x3282,o29x3283] q29x2f5_part_0325
    q29x2f5_part_0326 q29x2f5_part_0327 q29x2f5_part_0328)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0330 : Tree := (.split [o29x2805, o29x3133, o29x2837,
    o29x3265, o29x3179, o29x2834, o29x3136, o29x3073,
   o29x3180, o29x2758, o29x3181, o29x2825, o29x3266, o29x3074, o29x2772, o29x3233, o29x3268,
   o29x3245, o29x3117, o29x3269, o29x3077, o29x3126, o29x3270, o29x2660, o29x3188, o29x3254,
   o29x3190, o29x3271, o29x3001, o29x3272, o29x3706, o29x3273, o29x3220, o29x3594, o29x3277,
   o29x3247, o29x3707, o29x3694, o29x3260, o29x3230, o29x3123, o29x3291, o29x3036, o29x3141,
   o29x3204, o29x3609, o29x3279, o29x3280] q29x2f5_part_0314 q29x2f5_part_0319 q29x2f5_part_0324
    q29x2f5_part_0329)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0331 : Tree := (.split [o29x3604, o29x2768, o29x3286,
    o29x2769, o29x3208, o29x3267, o29x3287, o29x3446,
   o29x3184, o29x2895, o29x3209, o29x2775, o29x2734, o29x2735, o29x3067, o29x3554, o29x2814,
   o29x2776, o29x2598, o29x2754, o29x3118, o29x2891, o29x2800, o29x3083, o29x3474, o29x3192,
   o29x3475, o29x2819, o29x3610, o29x3310, o29x3412, o29x3570, o29x3221, o29x3289, o29x3578,
   o29x2781, o29x3684, o29x3256, o29x3623, o29x2745, o29x3336, o29x2786, o29x3411, o29x3699,
   o29x3700, o29x3407, o29x3369, o29x2875, o29x3701, o29x2804, o29x3278, o29x2797, o29x3671,
   o29x2813, o29x3206] q29x2f5_part_0267 q29x2f5_part_0288 q29x2f5_part_0309 q29x2f5_part_0330)
/-- Generated certificate helper. -/
noncomputable def q29x2f5_part_0332 : Tree := (.split [] q29x2f5_part_0084 q29x2f5_part_0169
    q29x2f5_part_0250 q29x2f5_part_0331)

/-- Generated certificate tree. -/
noncomputable def q29x2f5 : Tree := q29x2f5_part_0332
theorem okq29x2f5 : (covered 29 dirs29 (1, 0, 3) (0, 0, -1) (1, 1, 0) q29x2f5 |||
  (sunMask% [
      "40c042z20/20108z31/c40008z78/8246z20/918z16/2300000300004z132/1z16/49000024z14",
      "/4001z12/2z25/1z610/8z67/40c002z14/8002000000088060000014108000000002801144300",
      "0108508410c02000003000018z227/4z51/804z15/1z246/5c000007d41410fa00821a8z10/f00",
      "504ea0a09a82825414114141000002020800000104z16/2080004z814/1000008z18/882100001",
      "04z11/108z10/4z44/2z15/4z12/5104z11/440000082000000008z230/aa8214z14/8a0850000",
      "000041000000002820000000104280000008z31/8z113/4z101/1z46/1211cz29/108a00000000",
      "208z11/a000008z125/8z16/2z619/20010040001z19/4z40/401080000023z23/6z88/4z618/8",
      "744z23/282z13/a200110008z656/2z105/8z80/2z37/8004z12/208z36/8z22/1106000208000",
      "00003z20/1z48/2z413/14z35/3z21/4z821/28z32/9z13/4z808/20e4z31/72z17/641202z676",
      "/80948z33/a4z31/2000000013z14/8094z24/a120000000044202000000014z16/21210100ca4",
      "4090148400000200002300004z32/4z82/4z23/c014z18/100400004z36/800004z127/8z18/20",
      "1z55/4z20/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
