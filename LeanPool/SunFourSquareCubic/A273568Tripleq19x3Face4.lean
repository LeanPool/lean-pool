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


/-- Subdivision tree `q19x3f4` for the tripleq19x3face4 case. -/
noncomputable def q19x3f4_part_0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0002 : Tree := (.leaf [o19x2621,
   o19x2609, o19x2717])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0003 : Tree := (.leaf [o19x2788,o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0004 : Tree := (.leaf [o19x2788,o19x2858])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0005 : Tree := (.leaf [o19x2788,o19x2609,o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0006 : Tree := (.split [o19x2711, o19x2789, o19x2927,
    o19x2653, o19x2698,
   o19x2713, o19x2949, o19x3279, o19x3068, o19x2989, o19x3089, o19x3280] q19x3f4_part_0002
    q19x3f4_part_0003 q19x3f4_part_0004 q19x3f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0007 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0008 : Tree := (.leaf [o19x2956,o19x3074,o19x2720,o19x3283])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0009 : Tree := (.leaf [o19x2788,o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0010 : Tree := (.leaf [o19x2788,o19x2790,o19x3284,o19x3283])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0011 : Tree := (.split [o19x2621, o19x2713, o19x2772,
    o19x2609, o19x2717, o19x3281, o19x3068, o19x3087,
   o19x3282] q19x3f4_part_0007 q19x3f4_part_0008 q19x3f4_part_0009 q19x3f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0012 : Tree := (.leaf [o19x2711, o19x2989])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0013 : Tree := (.leaf [o19x2989])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0016 : Tree := (.split [o19x2788, o19x2789, o19x2858,
    o19x3073, o19x2790, o19x2791, o19x2928, o19x3075,
   o19x3043, o19x3069] q19x3f4_part_0012 q19x3f4_part_0013 q19x3f4_part_0014 q19x3f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0017 : Tree := (.leaf [o19x2715, o19x2609, o19x2759,
   o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0018 : Tree := (.leaf [o19x2621,o19x2797,o19x2609,o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0019 : Tree := (.leaf
    [o19x2858,o19x2886,o19x2791,o19x3043,o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0020 : Tree := (.leaf
    [o19x2886,o19x2793,o19x2715,o19x2797,o19x2808,o19x3069])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0021 : Tree := (.split [o19x2788, o19x2790, o19x2928,
    o19x2949, o19x3087] q19x3f4_part_0017 q19x3f4_part_0018 q19x3f4_part_0019 q19x3f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0022 : Tree := (.split [o19x3000, o19x2712, o19x2714,
    o19x2624, o19x3003, o19x2795, o19x3163, o19x2774,
   o19x2978, o19x3253, o19x2983, o19x2777, o19x3242, o19x2722, o19x3277, o19x3278, o19x2923,
   o19x2993, o19x2806, o19x3040, o19x2952, o19x3165, o19x2705, o19x2768, o19x2959, o19x2736,
   o19x3065, o19x3034, o19x2999] q19x3f4_part_0006 q19x3f4_part_0011 q19x3f4_part_0016
    q19x3f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0024 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0025 : Tree := (.leaf [o19x2788,o19x2790,o19x2797])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0026 : Tree := (.leaf
    [o19x2601,o19x2790,o19x2797,o19x2798,o19x3081])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0027 : Tree := (.split [o19x2621, o19x2713, o19x2772,
    o19x2795, o19x2609, o19x2978, o19x2717, o19x3043,
   o19x2722, o19x3078, o19x3281, o19x3277, o19x2952, o19x2705, o19x3251, o19x2768, o19x3284]
    q19x3f4_part_0023 q19x3f4_part_0024 q19x3f4_part_0025 q19x3f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0028 : Tree := (.leaf
    [o19x2621,o19x3197,o19x2601,o19x2563,o19x2623,o19x2602])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0029 : Tree := (.leaf [o19x2621, o19x2609, o19x2717,
    o19x3284,
   o19x3087])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0030 : Tree := (.leaf [o19x2621,o19x2601,o19x3290,o19x2609])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0031 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0032 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0033 : Tree := (.split [o19x2788, o19x2790, o19x2928,
    o19x2949, o19x2795, o19x2797, o19x2978, o19x3242,
   o19x3289, o19x3278, o19x3040, o19x2952] q19x3f4_part_0029 q19x3f4_part_0030 q19x3f4_part_0031
    q19x3f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0034 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0035 : Tree := (.leaf [o19x2602,o19x3291])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0036 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0037 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0038 : Tree := (.split [o19x3197, o19x2601, o19x2563,
    o19x3255, o19x3240, o19x2971, o19x2798, o19x2924] q19x3f4_part_0034 q19x3f4_part_0035
    q19x3f4_part_0036 q19x3f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0039 : Tree := (.split [o19x3000, o19x2712, o19x2624,
    o19x2793, o19x3003, o19x3163, o19x2774, o19x3253,
   o19x2777, o19x3079, o19x3285, o19x3286, o19x3068, o19x2923, o19x2808, o19x3287, o19x2959,
   o19x2736, o19x2727, o19x3065, o19x3288, o19x3283, o19x2938, o19x3034, o19x3282, o19x2787]
    q19x3f4_part_0027 q19x3f4_part_0028 q19x3f4_part_0033 q19x3f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0040 : Tree := (.split [o19x2955, o19x2622, o19x2729,
    o19x2975, o19x2732, o19x3024, o19x3002,
    o19x2654, o19x3168, o19x2960, o19x3004, o19x2775, o19x3006, o19x3241, o19x2982, o19x3023,
    o19x3062, o19x3263, o19x2657, o19x3070, o19x3059, o19x3139, o19x3264, o19x3025, o19x2723,
    o19x3265, o19x3008, o19x2613, o19x3021, o19x3009, o19x3266, o19x3267, o19x3029, o19x2614,
    o19x2987, o19x3044, o19x3012, o19x3268, o19x3269, o19x3026, o19x3013, o19x3270, o19x3061,
    o19x2618, o19x3271, o19x3272, o19x3273, o19x3166, o19x3274, o19x3275, o19x3276, o19x3014,
    o19x3064, o19x3016, o19x2784, o19x3017, o19x3066, o19x3067] q19x3f4_part_0000 q19x3f4_part_0001
    q19x3f4_part_0022 q19x3f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0041 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0042 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0043 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0044 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0045 : Tree := (.leaf [o19x2602, o19x3059, o19x2736])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0046 : Tree := (.leaf [o19x2602,o19x3299])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0047 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0048 : Tree := (.leaf [o19x3299,o19x2823,o19x3300])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0049 : Tree := (.split [o19x2624, o19x3162, o19x3002,
    o19x2948, o19x2646, o19x3070, o19x2950, o19x3025,
   o19x2951, o19x2959, o19x2924, o19x3034, o19x3066] q19x3f4_part_0045 q19x3f4_part_0046
    q19x3f4_part_0047 q19x3f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0050 : Tree := (.leaf [o19x2602, o19x2948, o19x3302])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0051 : Tree := (.leaf [o19x2602,o19x3302])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0052 : Tree := (.leaf [o19x2948,o19x3025,o19x3225,o19x3300])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0053 : Tree := (.leaf
    [o19x2948,o19x3225,o19x3300,o19x3302,o19x3303])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0054 : Tree := (.split [o19x2627, o19x3000, o19x2631,
    o19x2878, o19x2970, o19x3299, o19x3301, o19x2950] q19x3f4_part_0050 q19x3f4_part_0051
    q19x3f4_part_0052 q19x3f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0055 : Tree := (.split [o19x2622, o19x3240, o19x3024,
    o19x3027, o19x2654, o19x2971, o19x2797, o19x2960,
   o19x2798, o19x3004, o19x2981, o19x3253, o19x2777, o19x3296, o19x3264, o19x3009, o19x3266,
   o19x3029, o19x3297, o19x3298, o19x2931, o19x3289, o19x3270, o19x3014, o19x2770, o19x3291]
    q19x3f4_part_0043 q19x3f4_part_0044 q19x3f4_part_0049 q19x3f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0056 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0057 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0058 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0059 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0060 : Tree := (.leaf
    [o19x3000,o19x2948,o19x2823,o19x3225,o19x3300,o19x3304])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0061 : Tree := (.leaf
    [o19x2877,o19x2740,o19x2948,o19x2823,o19x3300,o19x3304])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0062 : Tree := (.split [o19x2654, o19x2894, o19x2962,
    o19x2981, o19x2898, o19x2777, o19x3264, o19x2835,
   o19x3297, o19x3289] q19x3f4_part_0058 q19x3f4_part_0059 q19x3f4_part_0060 q19x3f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0063 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0064 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0065 : Tree := (.leaf [o19x2823,o19x2777,o19x3232,o19x3300])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0066 : Tree := (.leaf [o19x2621,o19x2823])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0067 : Tree := (.split [o19x2877, o19x2740, o19x2654,
    o19x2894, o19x2962, o19x3305, o19x2898, o19x2611,
   o19x2835, o19x3217] q19x3f4_part_0063 q19x3f4_part_0064 q19x3f4_part_0065 q19x3f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0068 : Tree := (.split [o19x2627, o19x2631, o19x2970,
    o19x3240, o19x3024, o19x2971, o19x2646, o19x3299,
   o19x2940, o19x2798, o19x2969, o19x2899, o19x3301, o19x3192, o19x3296, o19x2950, o19x3243,
   o19x3244, o19x3173, o19x3302, o19x3270, o19x3248, o19x3291] q19x3f4_part_0056 q19x3f4_part_0057
    q19x3f4_part_0062 q19x3f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0069 : Tree := (.split [o19x3197, o19x2601, o19x2563,
    o19x2975, o19x3255, o19x2793, o19x3290, o19x3241,
   o19x3292, o19x3048, o19x2657, o19x2943, o19x2973, o19x3286, o19x3068, o19x3293, o19x3010,
   o19x3196, o19x2926, o19x3294, o19x3051, o19x3202, o19x2782, o19x3167, o19x3064, o19x3295,
   o19x3282, o19x3067, o19x3239, o19x2786, o19x2787] q19x3f4_part_0041 q19x3f4_part_0042
    q19x3f4_part_0055 q19x3f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0070 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0071 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0072 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0073 : Tree := (.leaf [o19x2622,o19x3302])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0074 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0075 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0076 : Tree := (.split [o19x2563, o19x2627, o19x2878,
    o19x3024, o19x3299, o19x2962, o19x2777, o19x3023,
   o19x3303] q19x3f4_part_0072 q19x3f4_part_0073 q19x3f4_part_0074 q19x3f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0077 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0078 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0079 : Tree := (.split [o19x3000, o19x2975, o19x3255,
    o19x3240, o19x2654, o19x2948, o19x2646,
   o19x2823, o19x2979, o19x3253, o19x3062, o19x3070, o19x3264, o19x3008, o19x3311, o19x3009,
   o19x3029, o19x2951, o19x2926, o19x3300, o19x3268, o19x3269, o19x3270, o19x3284, o19x3017,
   o19x3065, o19x3034, o19x2786, o19x2787, o19x3291] q19x3f4_part_0071 q19x3f4_part_0076
    q19x3f4_part_0077 q19x3f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0080 : Tree := (.leaf [o19x2777, o19x3070])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0081 : Tree := (.leaf [o19x2777])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0082 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0083 : Tree := (.leaf [o19x2920,o19x2921,o19x3070])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0084 : Tree := (.split [o19x2563, o19x3000,
   o19x2835] q19x3f4_part_0080 q19x3f4_part_0081 q19x3f4_part_0082 q19x3f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0086 : Tree := (.leaf [o19x2621,o19x3217])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0087 : Tree := (.leaf [o19x2920,o19x3000])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0088 : Tree := (.leaf [o19x2920,o19x2866,o19x3217])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0089 : Tree := (.split
    [o19x2563,o19x2921,o19x2835,o19x2946,o19x3248] q19x3f4_part_0085 q19x3f4_part_0086
    q19x3f4_part_0087 q19x3f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0090 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0091 : Tree := (.leaf [o19x3070])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0093 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0094 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0095 : Tree := (.split
    [o19x2563,o19x2920,o19x2790,o19x3000,o19x2835,o19x3217] q19x3f4_part_0091 q19x3f4_part_0092
    q19x3f4_part_0093 q19x3f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0096 : Tree := (.split [o19x2627, o19x2975, o19x2878,
    o19x3255, o19x3240, o19x3024, o19x2654, o19x2948,
   o19x3299, o19x2823, o19x2894, o19x2962, o19x2898, o19x3292, o19x3062, o19x2976, o19x2899,
   o19x2830, o19x3192, o19x3312, o19x3313, o19x2926, o19x3300, o19x3314, o19x3237, o19x3270,
   o19x3284, o19x2919, o19x3065, o19x3239, o19x2787, o19x3291] q19x3f4_part_0084 q19x3f4_part_0089
    q19x3f4_part_0090 q19x3f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0097 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0098 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0099 : Tree := (.split [o19x3197, o19x2954, o19x2886,
    o19x2970, o19x2793, o19x3002, o19x2971, o19x2797,
   o19x3290, o19x2960, o19x3220, o19x3305, o19x3241, o19x3242, o19x3301, o19x2950, o19x3261,
   o19x3306, o19x2973, o19x3244, o19x3068, o19x3225, o19x2931, o19x3307, o19x3289, o19x3308,
   o19x3309, o19x3195, o19x2917, o19x3262, o19x3249, o19x3304, o19x3254, o19x3310, o19x3283,
   o19x2924] q19x3f4_part_0079 q19x3f4_part_0096 q19x3f4_part_0097 q19x3f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x3f4_part_0100 : Tree := (.split [] q19x3f4_part_0040 q19x3f4_part_0069
    q19x3f4_part_0070 q19x3f4_part_0099)

/-- Generated certificate tree. -/
noncomputable def q19x3f4 : Tree := q19x3f4_part_0100
theorem okq19x3f4 : (covered 19 dirs19 (1, 2, 4) (0, 0, 1) (1, 1, 0) q19x3f4 |||
  (sunMask% [
      "5z23/2z111/200a0014000000002z14/8z284/8z22/5z20/4002z142/8z33/1080001z41/20000",
      "4z20/211z13/44z11/1z65/221z12/2840001080001z183/1080001z136/4z73/804z13/1z73/1",
      "001z18/2z40/8z24/20000001009z17/12z17/2z10/cz37/4z20/4z79/1801z15/1002002z25/4",
      "z236/1z151/28000000001z77/504z20/2080004z583/c01z21/2004z34/2z13/12z10/8z94/8z",
      "18/204z14/6z77/22z14/2z237/1z10/2z265/5z17/3z32/8z61/32z114/8z361/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
