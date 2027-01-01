/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x3f2` for the tripleq19x3face2 case. -/
noncomputable def q19x3f2_part_0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0002 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0003 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0004 : Tree := (.leaf [o19x2791,o19x2716,o19x3023])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0005 : Tree := (.leaf [o19x2791,o19x3024,o19x2716,o19x3023])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0006 : Tree := (.split
    [o19x3019,o19x3020,o19x2657,o19x3021,o19x2594,o19x3022] q19x3f2_part_0002 q19x3f2_part_0003
    q19x3f2_part_0004 q19x3f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0007 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0008 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0009 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0010 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0011 : Tree := (.split [o19x3019, o19x3024, o19x3020,
    o19x3023, o19x2657, o19x3025, o19x3021, o19x3026] q19x3f2_part_0007 q19x3f2_part_0008
    q19x3f2_part_0009 q19x3f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0012 : Tree := (.split [o19x2691, o19x2955, o19x3000,
    o19x2713, o19x3001,
    o19x2624, o19x2732, o19x3002, o19x2715, o19x3003, o19x2960, o19x2717, o19x3004, o19x3005,
    o19x3006, o19x2720, o19x3007, o19x2722, o19x3008, o19x3009, o19x3010, o19x3011, o19x3012,
    o19x2702, o19x3013, o19x3014, o19x2736, o19x3015, o19x3016, o19x2784, o19x3017, o19x3018]
    q19x3f2_part_0000 q19x3f2_part_0001 q19x3f2_part_0006 q19x3f2_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0013 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0014 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0015 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0016 : Tree := (.leaf [o19x3019,o19x2570,o19x3020])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0017 : Tree := (.leaf
    [o19x3019,o19x3020,o19x3006,o19x3013,o19x2784,o19x3034])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0018 : Tree := (.split [o19x2729, o19x3032, o19x2623,
    o19x2568, o19x2649, o19x2666, o19x3033, o19x3010,
   o19x2672, o19x3016] q19x3f2_part_0014 q19x3f2_part_0015 q19x3f2_part_0016 q19x3f2_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0019 : Tree := (.leaf [o19x2729, o19x2568, o19x3006,
    o19x3007, o19x3013, o19x2672, o19x2784, o19x3034])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0020 : Tree := (.leaf [o19x2729,o19x2568,o19x2570,o19x3007])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0021 : Tree := (.leaf [o19x2908,o19x3007,o19x3013,o19x2672])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0022 : Tree := (.leaf
    [o19x2729,o19x3006,o19x3007,o19x3008,o19x3009,o19x3013,o19x2784,o19x3034])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0023 : Tree := (.split [o19x3032, o19x2649, o19x3019,
    o19x3020, o19x2666, o19x3035, o19x2582, o19x3010] q19x3f2_part_0019 q19x3f2_part_0020
    q19x3f2_part_0021 q19x3f2_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0024 : Tree := (.leaf [o19x2568,
   o19x2657])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0025 : Tree := (.leaf [o19x2568,o19x2666])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0026 : Tree := (.leaf [o19x2657])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0027 : Tree := (.leaf [o19x2791,o19x3021])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0028 : Tree := (.split [o19x2955, o19x3032, o19x2649,
    o19x3019, o19x3020, o19x3006, o19x3007, o19x2582,
   o19x3008, o19x3009, o19x3010, o19x3012, o19x3013, o19x3016, o19x2784] q19x3f2_part_0024
    q19x3f2_part_0025 q19x3f2_part_0026 q19x3f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0029 : Tree := (.split [o19x2691, o19x2712, o19x2662,
    o19x2713, o19x2624, o19x2732, o19x3027, o19x2715,
   o19x3003, o19x2716, o19x2717, o19x2720, o19x2722, o19x2612, o19x3028, o19x3029, o19x2651,
   o19x3030, o19x2702, o19x3031, o19x2594, o19x2736, o19x2673, o19x3015, o19x3017, o19x3018,
   o19x3022, o19x2709] q19x3f2_part_0013 q19x3f2_part_0018 q19x3f2_part_0023 q19x3f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0030 : Tree := (.leaf [o19x3002, o19x3006, o19x3023])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0031 : Tree := (.leaf [o19x2662,o19x3006,o19x3030])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0032 : Tree := (.leaf
    [o19x2908,o19x3006,o19x3023,o19x3030,o19x3046])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0033 : Tree := (.leaf [o19x2789,o19x2858,o19x3002,o19x3006])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0034 : Tree := (.split [o19x2691, o19x2955, o19x2624,
   o19x2658, o19x3043, o19x2720, o19x2722, o19x3010, o19x3044, o19x3012, o19x2702, o19x2594,
   o19x2959, o19x3016, o19x3018, o19x3022, o19x3045] q19x3f2_part_0030 q19x3f2_part_0031
    q19x3f2_part_0032 q19x3f2_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0035 : Tree := (.leaf [o19x2662, o19x2960, o19x2666,
    o19x3028, o19x3044,
   o19x3012, o19x3016])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0036 : Tree := (.leaf
    [o19x2884,o19x2662,o19x2666,o19x2582,o19x2672])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0037 : Tree := (.leaf
    [o19x2884,o19x2666,o19x3050,o19x3044,o19x3046])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0038 : Tree := (.leaf
    [o19x2884,o19x3044,o19x3046,o19x3051,o19x3016])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0039 : Tree := (.split [o19x2691, o19x3047, o19x2715,
    o19x2658, o19x2908, o19x2720, o19x2756, o19x3048,
   o19x2722, o19x2612, o19x3035, o19x3049, o19x3030, o19x2702, o19x3031, o19x2594, o19x3015,
   o19x3018, o19x3022, o19x3034] q19x3f2_part_0035 q19x3f2_part_0036 q19x3f2_part_0037
    q19x3f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0040 : Tree := (.leaf [o19x2789, o19x2858, o19x2722,
    o19x2575, o19x3056, o19x2594, o19x3015, o19x3016])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0041 : Tree := (.leaf
    [o19x2691,o19x2697,o19x3047,o19x2720,o19x2722,o19x2594])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0042 : Tree := (.leaf
    [o19x2789,o19x2858,o19x2816,o19x2697,o19x3057,o19x3058])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0043 : Tree := (.leaf
    [o19x2789,o19x2858,o19x2697,o19x2722,o19x3059,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0044 : Tree := (.split [o19x2884, o19x2908, o19x3052,
    o19x3048, o19x3053, o19x2655, o19x3030, o19x3050,
   o19x3044, o19x3046, o19x3031, o19x3054, o19x3022, o19x3034, o19x3055, o19x3045] q19x3f2_part_0040
    q19x3f2_part_0041 q19x3f2_part_0042 q19x3f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0045 : Tree := (.leaf [o19x2658, o19x3043, o19x3006,
   o19x2575, o19x2655, o19x3058, o19x2594, o19x3060])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0046 : Tree := (.leaf
    [o19x2884,o19x3043,o19x2575,o19x3057,o19x2594])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0047 : Tree := (.leaf
    [o19x2884,o19x2827,o19x2655,o19x3057,o19x3050])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0048 : Tree := (.leaf
    [o19x2884,o19x2827,o19x3057,o19x3061,o19x3060])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0049 : Tree := (.split [o19x2789, o19x2858, o19x2955,
    o19x2908, o19x2722, o19x3053, o19x3059, o19x3049,
   o19x2951, o19x2959, o19x3016, o19x3054, o19x3045] q19x3f2_part_0045 q19x3f2_part_0046
    q19x3f2_part_0047 q19x3f2_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0050 : Tree := (.split [o19x3032, o19x2712, o19x2791,
    o19x3019, o19x2732, o19x3003, o19x2716, o19x3020,
   o19x2717, o19x3004, o19x3036, o19x3009, o19x3037, o19x3013, o19x3038, o19x2688, o19x3039,
   o19x2806, o19x3040, o19x3041, o19x2736, o19x3042] q19x3f2_part_0034 q19x3f2_part_0039
    q19x3f2_part_0044 q19x3f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0054 : Tree := (.leaf [o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0055 : Tree := (.split [o19x2858, o19x2653, o19x3000,
    o19x2713, o19x3024, o19x2575, o19x3068] q19x3f2_part_0051 q19x3f2_part_0052 q19x3f2_part_0053
    q19x3f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0056 : Tree := (.leaf [o19x3024, o19x2717, o19x3007])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0057 : Tree := (.leaf [o19x2717,o19x3007,o19x2594,o19x3022])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0058 : Tree := (.leaf [o19x2789,o19x2858,o19x2594])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0059 : Tree := (.leaf [o19x2858,o19x3024])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0060 : Tree := (.split [o19x3000, o19x2975, o19x2713,
    o19x2716, o19x3070, o19x2575, o19x3011, o19x2688,
   o19x3018] q19x3f2_part_0056 q19x3f2_part_0057 q19x3f2_part_0058 q19x3f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0061 : Tree := (.leaf [o19x3000,
   o19x3024, o19x2575, o19x3011])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0062 : Tree := (.leaf [o19x3000,o19x2827,o19x2575])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0063 : Tree := (.leaf [o19x2859,o19x2827,o19x3072])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0064 : Tree := (.leaf [o19x2859,o19x3000,o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0065 : Tree := (.split [o19x2789, o19x2858, o19x2713,
    o19x2716, o19x2688, o19x3058, o19x3071] q19x3f2_part_0061 q19x3f2_part_0062 q19x3f2_part_0063
    q19x3f2_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0066 : Tree := (.leaf [o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0067 : Tree := (.leaf [o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0068 : Tree := (.leaf [o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0069 : Tree := (.leaf [o19x2788,o19x2886,o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0070 : Tree := (.split
    [o19x2789,o19x2858,o19x2859,o19x3000,o19x3024,o19x3069] q19x3f2_part_0066 q19x3f2_part_0067
    q19x3f2_part_0068 q19x3f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0071 : Tree := (.split [o19x2955, o19x2712, o19x2791,
    o19x3019, o19x2624, o19x2732, o19x3002, o19x3003,
   o19x3020, o19x3004, o19x3006, o19x3023, o19x3062, o19x2722, o19x2657, o19x3059, o19x3008,
   o19x3021, o19x3009, o19x3063, o19x2951, o19x3010, o19x3012, o19x3013, o19x2806, o19x3061,
   o19x3040, o19x2959, o19x3014, o19x2736, o19x3064, o19x3015, o19x3016, o19x3065, o19x3066,
   o19x3067] q19x3f2_part_0055 q19x3f2_part_0060 q19x3f2_part_0065 q19x3f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0072 : Tree := (.split [o19x2711, o19x2648, o19x2698,
    o19x2731, o19x2714, o19x2977, o19x2978,
    o19x2979, o19x2980, o19x2718, o19x2981, o19x2982, o19x2983, o19x2723, o19x2984, o19x2985,
    o19x2986, o19x2987, o19x2988, o19x2989, o19x2725, o19x2767, o19x2990, o19x2991, o19x2758,
    o19x2992, o19x2759, o19x2703, o19x2993, o19x2687, o19x2994, o19x2995, o19x2996, o19x2997,
    o19x2708, o19x2998, o19x2999] q19x3f2_part_0012 q19x3f2_part_0029 q19x3f2_part_0050
    q19x3f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0073 : Tree := (.leaf [o19x2697, o19x2729, o19x2602,
   o19x2568, o19x3027, o19x3029])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0074 : Tree := (.leaf
    [o19x2697,o19x2729,o19x2661,o19x2602,o19x2568,o19x3086,o19x2734,o19x2735,o19x3051])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0075 : Tree := (.leaf
    [o19x2884,o19x2697,o19x2661,o19x3019,o19x2772,o19x2982,o19x3086,o19x2735])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0076 : Tree := (.leaf
    [o19x2729,o19x2568,o19x3019,o19x3027,o19x2980,o19x3029])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0077 : Tree := (.split [o19x2623, o19x2624, o19x2570,
    o19x2607,
   o19x2650, o19x2651, o19x3015, o19x2996, o19x2709] q19x3f2_part_0073 q19x3f2_part_0074
    q19x3f2_part_0075 q19x3f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0078 : Tree := (.leaf [o19x2602])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0079 : Tree := (.leaf [o19x2602,o19x2634])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0080 : Tree := (.leaf [o19x2762,o19x2753])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0081 : Tree := (.leaf [o19x2762,o19x2753])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0082 : Tree := (.split [o19x2693, o19x2697, o19x2623,
    o19x2661, o19x2569, o19x2772, o19x2570, o19x2663,
   o19x2733, o19x2734, o19x2735] q19x3f2_part_0078 q19x3f2_part_0079 q19x3f2_part_0080
    q19x3f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0083 : Tree := (.leaf [o19x2623, o19x2661, o19x2569])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0084 : Tree := (.leaf [o19x2623,o19x2661,o19x2569,o19x3087])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0085 : Tree := (.leaf
    [o19x2661,o19x2569,o19x3088,o19x3089,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0086 : Tree := (.leaf [o19x3019,o19x2982,o19x3087])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0087 : Tree := (.split [o19x2884, o19x2697, o19x2762,
    o19x2772, o19x2570, o19x2733, o19x3086, o19x2734,
   o19x2753, o19x2735] q19x3f2_part_0083 q19x3f2_part_0084 q19x3f2_part_0085 q19x3f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0088 : Tree := (.leaf [o19x2624, o19x3027, o19x2980,
    o19x3007, o19x3029])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0089 : Tree := (.leaf [o19x2697,o19x2762,o19x2623])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0090 : Tree := (.leaf [o19x2762,o19x3086,o19x3091])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0091 : Tree := (.leaf
    [o19x2624,o19x3027,o19x2908,o19x2980,o19x3029])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0092 : Tree := (.split [o19x2884, o19x3019, o19x2570,
    o19x3020, o19x2981, o19x2982, o19x3015, o19x2996] q19x3f2_part_0088 q19x3f2_part_0089
    q19x3f2_part_0090 q19x3f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0093 : Tree := (.split [o19x2711, o19x2691, o19x2648,
    o19x2712, o19x2662, o19x2649, o19x2714, o19x2732,
   o19x2979, o19x2718, o19x2666, o19x2720, o19x2612, o19x2667, o19x2723, o19x2582, o19x2984,
   o19x2668, o19x2987, o19x2725, o19x2702, o19x2992, o19x2759, o19x2672, o19x2594, o19x2727,
   o19x2994, o19x3018, o19x2708, o19x2737] q19x3f2_part_0077 q19x3f2_part_0082 q19x3f2_part_0087
    q19x3f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0094 : Tree := (.leaf [o19x2711, o19x2602, o19x2987])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0095 : Tree := (.leaf
    [o19x2738,o19x2565,o19x2602,o19x2741,o19x2745])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0096 : Tree := (.leaf
    [o19x2565,o19x3088,o19x2987,o19x3090,o19x3099])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0097 : Tree := (.leaf [o19x2711,o19x2987,o19x3087])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0098 : Tree := (.split [o19x2648, o19x2623, o19x2714,
    o19x3098, o19x2755, o19x2702, o19x2727,
   o19x2737] q19x3f2_part_0094 q19x3f2_part_0095 q19x3f2_part_0096 q19x3f2_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0099 : Tree := (.leaf [o19x2602])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0100 : Tree := (.leaf [o19x2602,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0101 : Tree := (.leaf [o19x3100,o19x3090,o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0102 : Tree := (.leaf [o19x3090,o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0103 : Tree := (.split [o19x2738, o19x2648, o19x2565,
    o19x2623, o19x2714, o19x3088, o19x2741, o19x3099,
   o19x2727] q19x3f2_part_0099 q19x3f2_part_0100 q19x3f2_part_0101 q19x3f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0104 : Tree := (.leaf [o19x2648, o19x2623, o19x2714])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0105 : Tree := (.leaf [o19x2623,o19x2725])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0106 : Tree := (.leaf [o19x3102,o19x2746])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0107 : Tree := (.leaf [o19x2725,o19x3089])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0108 : Tree := (.split [o19x2711, o19x2694, o19x3100,
    o19x3088, o19x2741, o19x3090, o19x3101, o19x3087,
   o19x2785] q19x3f2_part_0104 q19x3f2_part_0105 q19x3f2_part_0106 q19x3f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0109 : Tree := (.leaf [o19x2623, o19x2987])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0110 : Tree := (.leaf [o19x2623,o19x3100])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0111 : Tree := (.leaf [o19x3100,o19x3089])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0112 : Tree := (.leaf [o19x3100,o19x3089])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0113 : Tree := (.split [o19x2711, o19x2648, o19x2714,
    o19x3088, o19x3103, o19x3090, o19x3087, o19x2737] q19x3f2_part_0109 q19x3f2_part_0110
    q19x3f2_part_0111 q19x3f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0114 : Tree := (.split [o19x2691, o19x2693, o19x2696,
    o19x2697, o19x2762, o19x2712, o19x2764, o19x2661,
   o19x2603, o19x2649, o19x2569, o19x2772, o19x2570, o19x2663, o19x2609, o19x3092, o19x2718,
   o19x2719, o19x2720, o19x2733, o19x2721, o19x3086, o19x2667, o19x2734, o19x2723, o19x3093,
   o19x2753, o19x3094, o19x2735, o19x2759, o19x2652, o19x3095, o19x2630, o19x3096, o19x3097,
   o19x2708] q19x3f2_part_0098 q19x3f2_part_0103 q19x3f2_part_0108 q19x3f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0115 : Tree := (.leaf [o19x2648, o19x2714, o19x3019,
    o19x2772, o19x2735])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0116 : Tree := (.leaf
    [o19x2648,o19x2889,o19x2714,o19x2772,o19x2609])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0117 : Tree := (.leaf [o19x2889,o19x2609,o19x3108])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0118 : Tree := (.leaf
    [o19x2648,o19x2714,o19x3019,o19x2982,o19x3108])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0119 : Tree := (.split [o19x2712, o19x2569, o19x2570,
    o19x2723, o19x3107, o19x3094, o19x2708] q19x3f2_part_0115 q19x3f2_part_0116 q19x3f2_part_0117
    q19x3f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0120 : Tree := (.leaf [o19x2712, o19x2609])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0121 : Tree := (.leaf [o19x2712,o19x2609,o19x3109])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0122 : Tree := (.leaf [o19x3108,o19x3110,o19x3111])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0123 : Tree := (.leaf [o19x3108,o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0124 : Tree := (.split [o19x2889, o19x2569, o19x2570,
    o19x2741, o19x2723, o19x3107, o19x3094, o19x2735] q19x3f2_part_0120 q19x3f2_part_0121
    q19x3f2_part_0122 q19x3f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0125 : Tree := (.leaf [o19x2569, o19x2723])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0126 : Tree := (.leaf [o19x2569])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0127 : Tree := (.leaf [o19x2746])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0129 : Tree := (.split [o19x2889, o19x2570, o19x3052,
    o19x3112, o19x3108, o19x3113, o19x3094, o19x3111] q19x3f2_part_0125 q19x3f2_part_0126
    q19x3f2_part_0127 q19x3f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0130 : Tree := (.leaf [o19x2570, o19x2723,
   o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0131 : Tree := (.leaf [o19x2712,o19x2570,o19x2723,o19x3094])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0132 : Tree := (.leaf [o19x2570,o19x2723,o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0133 : Tree := (.leaf [o19x2723,o19x2725,o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0134 : Tree := (.split [o19x2889, o19x3019, o19x2982,
    o19x3052, o19x3108, o19x3111] q19x3f2_part_0130 q19x3f2_part_0131 q19x3f2_part_0132
    q19x3f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0135 : Tree := (.split [o19x2711, o19x2691, o19x2884,
    o19x2697, o19x2762, o19x2764, o19x2603, o19x3100,
   o19x2663, o19x3020, o19x2686, o19x3092, o19x2719, o19x2647, o19x2733, o19x2721, o19x3088,
   o19x3103, o19x2734, o19x3091, o19x3093, o19x2880, o19x3037, o19x3104, o19x3089, o19x2726,
   o19x3090, o19x3038, o19x2672, o19x3105, o19x3106, o19x3087, o19x3097, o19x2737, o19x3045]
    q19x3f2_part_0119 q19x3f2_part_0124 q19x3f2_part_0129 q19x3f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0136 : Tree := (.leaf [o19x2980, o19x3048, o19x3036,
    o19x3013,
   o19x3015, o19x3018, o19x2996])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0137 : Tree := (.leaf [o19x2697,o19x2762,o19x3086])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0138 : Tree := (.leaf
    [o19x2697,o19x2762,o19x2791,o19x3100,o19x3086,o19x3045])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0139 : Tree := (.leaf
    [o19x2697,o19x2791,o19x3117,o19x3036,o19x3009,o19x3013,o19x3018])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0140 : Tree := (.split [o19x2691,
   o19x2662, o19x2714, o19x2979, o19x2718, o19x2666, o19x2722, o19x2612, o19x2582, o19x2984,
   o19x2987, o19x2725, o19x2702, o19x2672] q19x3f2_part_0136 q19x3f2_part_0137 q19x3f2_part_0138
    q19x3f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0141 : Tree := (.leaf [o19x3088, o19x2702])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0142 : Tree := (.leaf [o19x2772,o19x3088,o19x2735,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0143 : Tree := (.leaf [o19x3088,o19x3108,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0144 : Tree := (.leaf [o19x2791,o19x3088,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0145 : Tree := (.split [o19x2691, o19x2697, o19x2762,
    o19x2662, o19x2714, o19x3100, o19x2570, o19x3092,
   o19x2666, o19x3086, o19x3089, o19x3087, o19x3045] q19x3f2_part_0141 q19x3f2_part_0142
    q19x3f2_part_0143 q19x3f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0146 : Tree := (.leaf [o19x2714, o19x3047])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0147 : Tree := (.leaf [o19x2714,o19x3047])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0148 : Tree := (.leaf [o19x3119])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0149 : Tree := (.leaf [o19x2714,o19x3119])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0150 : Tree := (.split [o19x2691, o19x2697, o19x2762,
    o19x2791, o19x3100, o19x3092, o19x3052, o19x3088,
   o19x3118, o19x2725, o19x3090, o19x3111, o19x2672, o19x3045] q19x3f2_part_0146 q19x3f2_part_0147
    q19x3f2_part_0148 q19x3f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0151 : Tree := (.leaf [o19x2691, o19x3036, o19x3009])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0152 : Tree := (.leaf [o19x2691,o19x2762,o19x3088])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0153 : Tree := (.leaf
    [o19x2653,o19x2816,o19x2762,o19x3100,o19x3088,o19x2722,o19x3009,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0154 : Tree := (.leaf [o19x2858,o19x3009,o19x3057,o19x3040])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0155 : Tree := (.split [o19x2697, o19x2791, o19x2714,
    o19x3047, o19x2978, o19x3052, o19x3053, o19x3120,
   o19x2984, o19x3118, o19x3117, o19x2987, o19x2725, o19x3013, o19x2672, o19x3058, o19x2806,
   o19x3121, o19x3045, o19x3042] q19x3f2_part_0151 q19x3f2_part_0152 q19x3f2_part_0153
    q19x3f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0156 : Tree := (.split [o19x2711, o19x2884, o19x2648,
    o19x2712, o19x3019, o19x2732, o19x3020, o19x2686,
   o19x2908, o19x2982, o19x3114, o19x3115, o19x3103, o19x2723, o19x3091, o19x3116, o19x2986,
   o19x3093, o19x2880, o19x3037, o19x2991, o19x2992, o19x3104, o19x2726, o19x3038, o19x2688,
   o19x3039, o19x3041, o19x2594, o19x2994, o19x2708, o19x2737, o19x2998] q19x3f2_part_0140
    q19x3f2_part_0145 q19x3f2_part_0150 q19x3f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0157 : Tree := (.split [o19x2739, o19x3073, o19x3032,
    o19x3074, o19x2731, o19x3001, o19x2715, o19x3003,
   o19x3075, o19x3076, o19x2716, o19x2658, o19x2717, o19x3077, o19x2756, o19x2983, o19x2761,
   o19x2655, o19x3035, o19x3078, o19x3079, o19x2988, o19x3030, o19x2687, o19x3031, o19x3080,
   o19x3081, o19x3082, o19x3083, o19x3084, o19x2736, o19x2673, o19x2760, o19x3085, o19x3022]
    q19x3f2_part_0093 q19x3f2_part_0114 q19x3f2_part_0135 q19x3f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0158 : Tree := (.leaf [o19x2979, o19x2723, o19x3009,
    o19x3040])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0159 : Tree := (.leaf [o19x2653,o19x2723,o19x3009,o19x2672])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0160 : Tree := (.leaf [o19x2788])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0161 : Tree := (.leaf
    [o19x2961,o19x2827,o19x2800,o19x3059,o19x3040])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0162 : Tree := (.split [o19x2789,
   o19x2858, o19x2791, o19x2714, o19x3003, o19x2687, o19x3111, o19x3031, o19x2806, o19x2999]
    q19x3f2_part_0158 q19x3f2_part_0159 q19x3f2_part_0160 q19x3f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0163 : Tree := (.leaf [o19x2788, o19x2858, o19x2648])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0164 : Tree := (.leaf
    [o19x2889,o19x3001,o19x2719,o19x2756,o19x3145,o19x2723,o19x3093,o19x3097])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0165 : Tree := (.leaf [o19x2788,o19x2889])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0166 : Tree := (.leaf [o19x2788,o19x2858,o19x2889])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0167 : Tree := (.split [o19x2653, o19x2762, o19x2604,
    o19x3119, o19x2983, o19x3088, o19x3143, o19x3116,
   o19x3144, o19x2687, o19x3111, o19x2672, o19x3022] q19x3f2_part_0163 q19x3f2_part_0164
    q19x3f2_part_0165 q19x3f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0168 : Tree := (.leaf [o19x2858, o19x2653])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0169 : Tree := (.leaf [o19x2653])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0170 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0171 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0172 : Tree := (.split [o19x2788, o19x2762, o19x2889,
    o19x2961, o19x3088, o19x3146, o19x3013, o19x3111] q19x3f2_part_0168 q19x3f2_part_0169
    q19x3f2_part_0170 q19x3f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0173 : Tree := (.leaf [o19x2729])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0175 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0176 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0177 : Tree := (.split
    [o19x2788,o19x2789,o19x2858,o19x3059,o19x3146] q19x3f2_part_0173 q19x3f2_part_0174
    q19x3f2_part_0175 q19x3f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0178 : Tree := (.split [o19x2711, o19x2816,
   o19x2697, o19x2764, o19x2698, o19x3100, o19x3137, o19x3138, o19x2982, o19x2761, o19x3139,
   o19x2986, o19x3057, o19x2906, o19x3037, o19x2725, o19x3140, o19x2991, o19x3141, o19x3046,
   o19x3142, o19x3041, o19x2760, o19x3106, o19x3085, o19x2708, o19x2737] q19x3f2_part_0162
    q19x3f2_part_0167 q19x3f2_part_0172 q19x3f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0179 : Tree := (.leaf [o19x2691, o19x3001, o19x3093])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0180 : Tree := (.leaf [o19x2691,o19x3001,o19x3093])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0181 : Tree := (.leaf
    [o19x3152,o19x2961,o19x2800,o19x3153,o19x3154])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0182 : Tree := (.leaf [o19x2788])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0183 : Tree := (.split [o19x2653,
   o19x2816, o19x3119, o19x2982, o19x2761, o19x3143, o19x2722, o19x2725, o19x3141, o19x2672,
   o19x2708] q19x3f2_part_0179 q19x3f2_part_0180 q19x3f2_part_0181 q19x3f2_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0184 : Tree := (.leaf [o19x2566, o19x3001, o19x2982,
    o19x2761])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0185 : Tree := (.leaf
    [o19x2566,o19x3001,o19x2570,o19x2761,o19x3094])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0186 : Tree := (.leaf [o19x2679,o19x2982,o19x2963])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0187 : Tree := (.leaf [o19x2961,o19x2982,o19x2761,o19x2800])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0188 : Tree := (.split [o19x2653, o19x2694, o19x2888,
    o19x2603, o19x3145, o19x2722, o19x3093, o19x2672] q19x3f2_part_0184 q19x3f2_part_0185
    q19x3f2_part_0186 q19x3f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0189 : Tree := (.leaf [o19x2653, o19x2800, o19x2725])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0190 : Tree := (.leaf [o19x2653,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0191 : Tree := (.leaf [o19x2788])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0192 : Tree := (.leaf [o19x2788])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0193 : Tree := (.split [o19x2679, o19x3152, o19x3119,
    o19x2982, o19x2722, o19x2963, o19x3154, o19x3057,
   o19x2672] q19x3f2_part_0189 q19x3f2_part_0190 q19x3f2_part_0191 q19x3f2_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0194 : Tree := (.leaf [o19x2653,o19x3143,o19x2991])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0195 : Tree := (.leaf [o19x2653,o19x3143])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0196 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0197 : Tree := (.leaf [o19x2991])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0198 : Tree := (.split [o19x2788,o19x2961,o19x2829,o19x2800]
    q19x3f2_part_0194 q19x3f2_part_0195 q19x3f2_part_0196 q19x3f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0199 : Tree := (.split [o19x2711, o19x2697, o19x2762,
    o19x2889, o19x2764, o19x2604, o19x3100, o19x3137,
   o19x2717, o19x3138, o19x2983, o19x3088, o19x3146, o19x3147, o19x3035, o19x3078, o19x3148,
   o19x3116, o19x3144, o19x3149, o19x3037, o19x3111, o19x2690, o19x3142, o19x3150, o19x2760,
   o19x2746, o19x3106, o19x3151, o19x3085, o19x3022, o19x3097, o19x2737] q19x3f2_part_0183
    q19x3f2_part_0188 q19x3f2_part_0193 q19x3f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0200 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0201 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0202 : Tree := (.split [o19x2884, o19x2730, o19x3122,
    o19x2731, o19x3019, o19x2754, o19x3020, o19x2686,
   o19x2908, o19x3077, o19x3123, o19x2733, o19x2757, o19x3052, o19x3108, o19x3053, o19x3120,
   o19x3124, o19x3103, o19x3125, o19x3126, o19x2880, o19x3104, o19x2726, o19x3090, o19x3038,
   o19x3058, o19x3039, o19x2807, o19x3127, o19x3128, o19x3083, o19x3129, o19x3130, o19x3131,
   o19x3132, o19x3133, o19x2850, o19x2656, o19x3096, o19x3134, o19x2995, o19x3105, o19x3135,
   o19x3136, o19x3055, o19x3045, o19x3042, o19x2998, o19x2710] q19x3f2_part_0178 q19x3f2_part_0199
    q19x3f2_part_0200 q19x3f2_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0203 : Tree := (.leaf [o19x2788, o19x3064])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0204 : Tree := (.leaf [o19x3064])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0205 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0206 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0207 : Tree := (.split [o19x3000, o19x2975, o19x2886,
    o19x2624,
   o19x2794, o19x3168, o19x2774, o19x3092, o19x3006, o19x2657, o19x3010, o19x2994, o19x2939]
    q19x3f2_part_0203 q19x3f2_part_0204 q19x3f2_part_0205 q19x3f2_part_0206)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0208 : Tree := (.leaf [o19x2711, o19x3000,
   o19x2975, o19x2886, o19x2794, o19x3006, o19x3064])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0209 : Tree := (.leaf
    [o19x2711,o19x2731,o19x3006,o19x2989,o19x3064])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0210 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0211 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0212 : Tree := (.split [o19x2624, o19x3169, o19x3072,
    o19x2751, o19x3010, o19x2994] q19x3f2_part_0208 q19x3f2_part_0209 q19x3f2_part_0210
    q19x3f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0213 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0214 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0215 : Tree := (.split [o19x2859, o19x2955, o19x2729,
    o19x2712,
   o19x2714, o19x3162, o19x2795, o19x3163, o19x3020, o19x2718, o19x2969, o19x3048, o19x2722,
   o19x3049, o19x2986, o19x3164, o19x2952, o19x3165, o19x3166, o19x2959, o19x3014, o19x2736,
   o19x3167, o19x3016, o19x2995, o19x3034] q19x3f2_part_0207 q19x3f2_part_0212 q19x3f2_part_0213
    q19x3f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0216 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0217 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0218 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0219 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0220 : Tree := (.split [o19x2711, o19x2954, o19x2955,
    o19x2729, o19x2718, o19x2987, o19x3039] q19x3f2_part_0216 q19x3f2_part_0217 q19x3f2_part_0218
    q19x3f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0221 : Tree := (.leaf [o19x2954, o19x2729])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0222 : Tree := (.leaf [o19x2723])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0223 : Tree := (.leaf [o19x2729,o19x2817,o19x2800])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0224 : Tree := (.leaf [o19x2859,o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0225 : Tree := (.split [o19x2711, o19x2697, o19x2731,
    o19x2979, o19x3077, o19x2984, o19x2987, o19x2687,
   o19x3031, o19x3039, o19x2998] q19x3f2_part_0221 q19x3f2_part_0222 q19x3f2_part_0223
    q19x3f2_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0226 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0227 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0228 : Tree := (.split [o19x2884, o19x2816, o19x2712,
    o19x2714, o19x3162, o19x3170, o19x3003, o19x2754,
   o19x3163, o19x3137, o19x3020, o19x3169, o19x2717, o19x2908, o19x3053, o19x3059, o19x3049,
   o19x2986, o19x3057, o19x3040, o19x3131, o19x2994, o19x2708, o19x3055, o19x2999] q19x3f2_part_0220
    q19x3f2_part_0225 q19x3f2_part_0226 q19x3f2_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0229 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0230 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0231 : Tree := (.split [o19x2789, o19x2858, o19x3073,
    o19x2791, o19x2698, o19x3075, o19x2978, o19x3004,
   o19x2980, o19x3005, o19x2827, o19x3113, o19x3156, o19x3009, o19x3157, o19x2988, o19x3063,
   o19x3158, o19x3126, o19x3058, o19x2806, o19x3061, o19x3041, o19x3159, o19x3160, o19x3161,
   o19x3069, o19x3045, o19x3042, o19x3071] q19x3f2_part_0215 q19x3f2_part_0228 q19x3f2_part_0229
    q19x3f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x3f2_part_0232 : Tree := (.split [] q19x3f2_part_0072 q19x3f2_part_0157
    q19x3f2_part_0202 q19x3f2_part_0231)

/-- Generated certificate tree. -/
noncomputable def q19x3f2 : Tree := q19x3f2_part_0232
theorem okq19x3f2 : (covered 19 dirs19 (1, 2, 4) (0, 1, 0) (1, 0, 1) q19x3f2 |||
  (sunMask% [
      "5c05800000000c000000807000006z12/a400000000az30/100000020000014068z15/80100000",
      "2000240000000aa000600018z36/2z28/2z33/14z12/101000008z10/2000001c04800004z12/1",
      "008002z12/a0000302010000004z14/2z16/4z25/20200240000008z13/2100a00001z14/20000",
      "8z12/2a000080000000034z15/91044000004z53/201008906000004b2z11/2080000012000000",
      "008z50/404z33/8z11/2z14/2020000000004z132/2z187/1z366/1401z16/812000004z87/120",
      "000240000044020030000080000cz29/100000004z26/1000002z89/2000024z11/80000001003",
      "4z35/2z125/c0881004z39/30220401z26/4z13/198000001004000008z31/4z45/c0880004z29",
      "/284000000010800004z311/4z370/8401000002z10/802000004z118/41z149/22z11/8802400",
      "00001z11/89z13/224z10/900000005z18/az10/8z90/1890000c0089024z63/10220051000200",
      "0000104000448000241000011z53/7z19/10008008z731/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
