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


/-- Subdivision tree `q29x2f1` for the tripleq29x2face1 case. -/
noncomputable def q29x2f1_part_0000 : Tree := (.leaf [o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0001 : Tree := (.leaf [o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0003 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0004 : Tree := (.split [o29x2510] q29x2f1_part_0000
    q29x2f1_part_0001 q29x2f1_part_0002 q29x2f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0005 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0007 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0008 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0009 : Tree := (.split
    [o29x3066,o29x3067,o29x3068,o29x3065,o29x3069,o29x3070] q29x2f1_part_0005 q29x2f1_part_0006
    q29x2f1_part_0007 q29x2f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0010 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0011 : Tree := (.leaf [o29x2510,o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0012 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0013 : Tree := (.leaf [o29x2510,o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0014 : Tree := (.split [o29x2637,o29x3067,o29x3069]
    q29x2f1_part_0010 q29x2f1_part_0011 q29x2f1_part_0012 q29x2f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0015 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0016 : Tree := (.split [o29x2545, o29x3044, o29x3045,
    o29x3046, o29x3047, o29x2634, o29x3048, o29x2515, o29x3049, o29x3050, o29x3051, o29x3052,
    o29x2640, o29x2865, o29x3053, o29x3054, o29x3055, o29x3056, o29x3057, o29x3058, o29x3059,
    o29x2874, o29x3060, o29x3061, o29x3062, o29x3063, o29x3064] q29x2f1_part_0004 q29x2f1_part_0009
    q29x2f1_part_0014 q29x2f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0017 : Tree := (.leaf [o29x3048, o29x3108, o29x3069])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0018 : Tree := (.leaf [o29x3109,o29x3110,o29x3111,o29x3108])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0019 : Tree := (.leaf [o29x3112,o29x3069])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0020 : Tree := (.leaf
    [o29x3048,o29x3109,o29x3113,o29x3110,o29x3108])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0021 : Tree := (.split [o29x3045, o29x3047, o29x2515,
    o29x3049, o29x3105, o29x3106, o29x2865,
   o29x3067, o29x2874, o29x3107, o29x3070] q29x2f1_part_0017 q29x2f1_part_0018 q29x2f1_part_0019
    q29x2f1_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0022 : Tree := (.leaf [o29x2515, o29x3049])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0023 : Tree := (.leaf [o29x3126,o29x3127])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0024 : Tree := (.leaf [o29x2515,o29x3049])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0025 : Tree := (.leaf [o29x2515,o29x3049])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0026 : Tree := (.split [o29x3047, o29x3109, o29x3114,
    o29x3115, o29x3116, o29x3117, o29x3110, o29x3067,
   o29x3118, o29x3119, o29x3120, o29x3121, o29x2874, o29x3111, o29x3107, o29x3122, o29x3123,
   o29x3124, o29x3070, o29x3125] q29x2f1_part_0022 q29x2f1_part_0023 q29x2f1_part_0024
    q29x2f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0028 : Tree := (.leaf [o29x3133,o29x3114,o29x3134,o29x3135])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0029 : Tree := (.leaf [o29x3133,o29x3114,o29x3135])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0030 : Tree := (.leaf [o29x3047,o29x3114,o29x3110,o29x3070])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0031 : Tree := (.split [o29x3045, o29x2515, o29x3128,
    o29x3049, o29x3129, o29x3106, o29x2865, o29x3067,
   o29x3118, o29x3130, o29x2874, o29x3107, o29x3112, o29x3069, o29x3131, o29x3132] q29x2f1_part_0027
    q29x2f1_part_0028 q29x2f1_part_0029 q29x2f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0032 : Tree := (.leaf [o29x3067, o29x3142, o29x3143])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0033 : Tree := (.leaf [o29x3067,o29x2814,o29x3118,o29x3142])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0034 : Tree := (.leaf [o29x3067,o29x3118,o29x3122,o29x3143])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0035 : Tree := (.leaf [o29x2865,o29x3121,o29x3142])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0036 : Tree := (.split [o29x3047, o29x2515, o29x3049,
    o29x3109, o29x3136, o29x3051, o29x3105, o29x3117,
   o29x3110, o29x3137, o29x3111, o29x3108, o29x3138, o29x3139, o29x3140, o29x3141, o29x3070,
   o29x3125] q29x2f1_part_0032 q29x2f1_part_0033 q29x2f1_part_0034 q29x2f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0037 : Tree := (.split [o29x2545, o29x3046, o29x3071,
    o29x3072, o29x3073, o29x3050, o29x3074, o29x3075,
   o29x3076, o29x3053, o29x3077, o29x2920, o29x3078, o29x3079, o29x3080, o29x3081, o29x3082,
   o29x3083, o29x3084, o29x3056, o29x3085, o29x3065, o29x3058, o29x3086, o29x3087, o29x3088,
   o29x3089, o29x3090, o29x3091, o29x3092, o29x3093, o29x3094, o29x3095, o29x3096, o29x3060,
   o29x3097, o29x3098, o29x3062, o29x3099, o29x3100, o29x3101, o29x3102, o29x3064, o29x3103,
   o29x3104] q29x2f1_part_0021 q29x2f1_part_0026 q29x2f1_part_0031 q29x2f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0038 : Tree := (.leaf [o29x3048, o29x3056])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0039 : Tree := (.leaf [o29x3056,o29x3065])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0040 : Tree := (.leaf [o29x3152])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0041 : Tree := (.leaf [o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0042 : Tree := (.split [o29x2592, o29x3044, o29x2634,
    o29x3151, o29x3064] q29x2f1_part_0038 q29x2f1_part_0039 q29x2f1_part_0040 q29x2f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0043 : Tree := (.leaf [o29x2592, o29x3044, o29x2634,
    o29x3056, o29x3151, o29x3064])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0044 : Tree := (.leaf
    [o29x3050,o29x3118,o29x3056,o29x3155,o29x2829,o29x3156])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0045 : Tree := (.leaf
    [o29x2592,o29x3044,o29x2634,o29x3155,o29x3151,o29x3156])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0046 : Tree := (.leaf
    [o29x2634,o29x3050,o29x3056,o29x3132,o29x3064])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0047 : Tree := (.split [o29x3053, o29x3078, o29x3081,
    o29x3055, o29x3065, o29x3089, o29x3112, o29x3153,
   o29x3154] q29x2f1_part_0043 q29x2f1_part_0044 q29x2f1_part_0045 q29x2f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0048 : Tree := (.leaf [o29x3157,o29x3156])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0049 : Tree := (.leaf [o29x3156])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0050 : Tree := (.leaf [o29x3157,o29x3156])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0051 : Tree := (.leaf [o29x3064])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0052 : Tree := (.split
    [o29x2592,o29x3044,o29x2634,o29x3151,o29x3152] q29x2f1_part_0048 q29x2f1_part_0049
    q29x2f1_part_0050 q29x2f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0053 : Tree := (.leaf [o29x3044, o29x3047, o29x3048,
    o29x3070])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0054 : Tree := (.leaf [o29x3047,o29x3089,o29x3112,o29x3070])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0055 : Tree := (.leaf [o29x3044,o29x3089,o29x3151])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0056 : Tree := (.leaf
    [o29x3047,o29x3048,o29x3089,o29x3090,o29x3070])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0057 : Tree := (.split [o29x2634, o29x3050, o29x3053,
    o29x3055, o29x3056, o29x3065, o29x3059, o29x3158,
   o29x3064] q29x2f1_part_0053 q29x2f1_part_0054 q29x2f1_part_0055 q29x2f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0058 : Tree := (.split [o29x2545, o29x3045, o29x3046,
    o29x2515, o29x3128, o29x2904, o29x3049, o29x3073,
   o29x3129, o29x3076, o29x3106, o29x2865, o29x3067, o29x3079, o29x3082, o29x3083, o29x3084,
   o29x3130, o29x3144, o29x3145, o29x3057, o29x2874, o29x3086, o29x3146, o29x3107, o29x3147,
   o29x3094, o29x3148, o29x3095, o29x3060, o29x3069, o29x3131, o29x3098, o29x3062, o29x3099,
   o29x3149, o29x3150] q29x2f1_part_0042 q29x2f1_part_0047 q29x2f1_part_0052 q29x2f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0059 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0060 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0061 : Tree := (.leaf
    [o29x3071,o29x3136,o29x3137,o29x3088,o29x3091,o29x3062,o29x3104])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0062 : Tree := (.leaf
    [o29x3071,o29x2920,o29x2874,o29x3137,o29x3088,o29x3091,o29x3062,o29x3143,o29x3104])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0063 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0064 : Tree := (.split [o29x3173, o29x3072, o29x3109,
    o29x3075, o29x3117, o29x2865, o29x3174, o29x3175,
   o29x3142, o29x3176, o29x3098] q29x2f1_part_0060 q29x2f1_part_0061 q29x2f1_part_0062
    q29x2f1_part_0063)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0065 : Tree := (.leaf [o29x2510, o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0066 : Tree := (.leaf [o29x3109,o29x3117,o29x2920,o29x3078])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0067 : Tree := (.leaf [o29x3178,o29x2920])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0068 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0069 : Tree := (.split [o29x3045, o29x2515, o29x2516,
    o29x3075, o29x2865, o29x2556, o29x3081, o29x2874,
   o29x3091, o29x3061, o29x3098, o29x3062, o29x3100] q29x2f1_part_0065 q29x2f1_part_0066
    q29x2f1_part_0067 q29x2f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0070 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0071 : Tree := (.split [o29x2545, o29x3046, o29x3047,
    o29x3048, o29x3049, o29x3050, o29x3159, o29x3051,
   o29x3052, o29x3105, o29x3129, o29x3076, o29x3160, o29x3113, o29x3053, o29x3110, o29x3079,
   o29x3082, o29x3056, o29x3065, o29x2877, o29x3058, o29x3059, o29x3161, o29x3087, o29x3162,
   o29x3108, o29x3090, o29x3163, o29x3164, o29x3092, o29x3093, o29x3060, o29x3138, o29x3139,
   o29x3165, o29x3166, o29x2543, o29x3167, o29x3168, o29x3169, o29x3170, o29x3171, o29x3099,
   o29x3141, o29x3070, o29x3064, o29x3172] q29x2f1_part_0059 q29x2f1_part_0064 q29x2f1_part_0069
    q29x2f1_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0072 : Tree := (.split [o29x2979, o29x2980, o29x2981,
    o29x2982, o29x2983, o29x2984, o29x2985,
    o29x2986, o29x2987, o29x2988, o29x2989, o29x2990, o29x2991, o29x2992, o29x2993, o29x2994,
    o29x2995, o29x2996, o29x2997, o29x2998, o29x2999, o29x3000, o29x3001, o29x3002, o29x3003,
    o29x3004, o29x3005, o29x3006, o29x3007, o29x3008, o29x3009, o29x3010, o29x3011, o29x3012,
    o29x3013, o29x3014, o29x3015, o29x3016, o29x3017, o29x3018, o29x3019, o29x3020, o29x3021,
    o29x3022, o29x3023, o29x3024, o29x3025, o29x3026, o29x3027, o29x3028, o29x3029, o29x3030,
    o29x2555, o29x3031, o29x3032, o29x3033, o29x3034, o29x3035, o29x3036, o29x3037, o29x3038,
    o29x3039, o29x3040, o29x3041, o29x3042, o29x3043] q29x2f1_part_0016 q29x2f1_part_0037
    q29x2f1_part_0058 q29x2f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0073 : Tree := (.leaf [o29x3047, o29x3053, o29x2894,
    o29x3127, o29x3239, o29x3240])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0074 : Tree := (.leaf
    [o29x2805,o29x2973,o29x3241,o29x3242,o29x2894,o29x3243,o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0075 : Tree := (.leaf
    [o29x2805,o29x3241,o29x3053,o29x2808,o29x2894,o29x3239,o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0076 : Tree := (.leaf [o29x2817,o29x3053,o29x2894,o29x3244])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0077 : Tree := (.split [o29x3128, o29x3072, o29x2982,
    o29x2983,
   o29x2986, o29x2987, o29x3233, o29x3076, o29x3110, o29x3234, o29x3079, o29x3080, o29x3082,
   o29x3084, o29x3144, o29x3235, o29x3028, o29x3236, o29x3237, o29x3030, o29x3238, o29x3035,
   o29x3036] q29x2f1_part_0073 q29x2f1_part_0074 q29x2f1_part_0075 q29x2f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0078 : Tree := (.leaf [o29x2973, o29x3076, o29x3079,
    o29x3080, o29x3082, o29x3084,
   o29x3127, o29x3235, o29x3250, o29x3030])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0079 : Tree := (.leaf [o29x3251, o29x3252, o29x3253,
    o29x2973, o29x2734, o29x3254, o29x3235, o29x3255,
   o29x3250, o29x3256])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0080 : Tree := (.leaf
    [o29x3251,o29x3252,o29x2973,o29x2734,o29x3235,o29x3255,o29x3250,o29x3256])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0081 : Tree := (.leaf
    [o29x2817,o29x3253,o29x2973,o29x2734,o29x3084,o29x3255,o29x3257])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0082 : Tree := (.split [o29x2805, o29x3128, o29x2834,
    o29x3233, o29x3245, o29x3246, o29x3234, o29x2776,
   o29x3242, o29x2754, o29x2808, o29x2894, o29x3144, o29x3243, o29x3108, o29x3247, o29x3248,
   o29x3249, o29x3036] q29x2f1_part_0078 q29x2f1_part_0079 q29x2f1_part_0080 q29x2f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0083 : Tree := (.leaf [o29x2983, o29x2986, o29x3110,
   o29x3234, o29x3028, o29x3030, o29x3035])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0084 : Tree := (.leaf
    [o29x3251,o29x2834,o29x3246,o29x3234,o29x3255,o29x3108,o29x3247])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0085 : Tree := (.leaf
    [o29x3251,o29x2983,o29x2986,o29x3255,o29x3247,o29x3261,o29x3030])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0086 : Tree := (.leaf
    [o29x2983,o29x3110,o29x3234,o29x3084,o29x3108,o29x3247,o29x3030,o29x3035])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0087 : Tree := (.split [o29x2805, o29x3128, o29x2987,
    o29x3076, o29x3241, o29x2776, o29x3079, o29x2808,
   o29x3080, o29x2894, o29x3082, o29x3127, o29x3144, o29x3235, o29x3250, o29x3013, o29x3258,
   o29x3259, o29x3238, o29x3249, o29x3260, o29x3036] q29x2f1_part_0083 q29x2f1_part_0084
    q29x2f1_part_0085 q29x2f1_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0088 : Tree := (.leaf [o29x2982,
   o29x3053, o29x3264, o29x3144])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0089 : Tree := (.leaf [o29x3144,o29x3036])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0090 : Tree := (.leaf [o29x3080,o29x3144,o29x3036])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0091 : Tree := (.leaf [o29x2982,o29x3264])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0092 : Tree := (.split [o29x2817, o29x2973, o29x3072,
    o29x2984, o29x3262, o29x3263, o29x3076, o29x3241,
   o29x3079, o29x2894, o29x3082, o29x3084, o29x3257, o29x3244, o29x3070] q29x2f1_part_0088
    q29x2f1_part_0089 q29x2f1_part_0090 q29x2f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0093 : Tree := (.split [o29x3045, o29x2980, o29x2981,
    o29x3109, o29x3207,
   o29x3208, o29x3050, o29x2989, o29x3209, o29x3210, o29x3160, o29x3116, o29x3077, o29x3078,
   o29x3118, o29x2996, o29x3211, o29x3212, o29x3213, o29x3214, o29x3215, o29x3216, o29x3217,
   o29x3218, o29x3219, o29x3220, o29x3221, o29x3090, o29x3222, o29x3223, o29x3224, o29x3147,
   o29x3093, o29x3112, o29x3225, o29x3226, o29x3227, o29x3228, o29x3229, o29x3230, o29x3231,
   o29x3132, o29x3140, o29x3232, o29x3150] q29x2f1_part_0077 q29x2f1_part_0082 q29x2f1_part_0087
    q29x2f1_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0094 : Tree := (.leaf [o29x3219, o29x3090])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0095 : Tree := (.leaf [o29x2732,o29x2825])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0096 : Tree := (.leaf [o29x3251,o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0097 : Tree := (.leaf [o29x2732,o29x2825,o29x3257])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0098 : Tree := (.split [o29x2981, o29x2973, o29x2989,
   o29x3160, o29x3246, o29x3078, o29x3217, o29x3223, o29x3092] q29x2f1_part_0094 q29x2f1_part_0095
    q29x2f1_part_0096 q29x2f1_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0099 : Tree := (.leaf [o29x3045,o29x3078])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0100 : Tree := (.leaf [o29x2659,o29x3013])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0101 : Tree := (.leaf [o29x3045,o29x2598,o29x3078])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0102 : Tree := (.leaf [o29x2981,o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0103 : Tree := (.split
    [o29x2732,o29x2825,o29x3281,o29x3282,o29x3283] q29x2f1_part_0099 q29x2f1_part_0100
    q29x2f1_part_0101 q29x2f1_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0104 : Tree := (.leaf [o29x3284,o29x3246])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0105 : Tree := (.leaf [o29x3284,o29x3246,o29x3285,o29x3283])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0107 : Tree := (.leaf
    [o29x2973,o29x3246,o29x3092,o29x3285,o29x3283])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0108 : Tree := (.split [o29x3045,o29x3251,o29x2735,o29x3013]
    q29x2f1_part_0104 q29x2f1_part_0105 q29x2f1_part_0106 q29x2f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0109 : Tree := (.leaf [o29x3257])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0110 : Tree := (.leaf [o29x3257])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0112 : Tree := (.leaf [o29x3257])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0113 : Tree := (.split
    [o29x2732,o29x2981,o29x2825,o29x3160,o29x3217,o29x3282] q29x2f1_part_0109 q29x2f1_part_0110
    q29x2f1_part_0111 q29x2f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0114 : Tree := (.split [o29x2805, o29x2837, o29x3252,
    o29x3265, o29x3253, o29x2769, o29x2834, o29x3073,
   o29x2758, o29x3266, o29x3267, o29x3050, o29x2772, o29x2895, o29x3233, o29x2775, o29x3268,
   o29x3245, o29x2734, o29x3269, o29x3077, o29x3270, o29x3118, o29x2891, o29x2894, o29x3254,
   o29x3271, o29x2819, o29x3272, o29x3255, o29x3273, o29x2952, o29x3220, o29x3274, o29x3275,
   o29x3256, o29x3108, o29x3276, o29x3277, o29x3247, o29x3249, o29x3260, o29x3229, o29x3230,
   o29x3278, o29x3149, o29x2813, o29x3279, o29x3280] q29x2f1_part_0098 q29x2f1_part_0103
    q29x2f1_part_0108 q29x2f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0115 : Tree := (.leaf [o29x2820, o29x3260, o29x3229,
    o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0116 : Tree := (.leaf
    [o29x2820,o29x3295,o29x3260,o29x3229,o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0117 : Tree := (.leaf [o29x2820,o29x3295,o29x3294])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0118 : Tree := (.leaf
    [o29x3109,o29x3262,o29x3220,o29x3243,o29x3229])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0119 : Tree := (.split [o29x3207, o29x3292,
   o29x2987, o29x2989, o29x3293, o29x2735, o29x3127, o29x3144, o29x3147, o29x3231] q29x2f1_part_0115
    q29x2f1_part_0116 q29x2f1_part_0117 q29x2f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0120 : Tree := (.leaf [o29x3253, o29x2820, o29x2989,
    o29x3293,
   o29x3144, o29x3220])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0121 : Tree := (.leaf [o29x3253,o29x3220,o29x3296])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0122 : Tree := (.leaf [o29x2820,o29x3295,o29x3293,o29x3144])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0123 : Tree := (.leaf [o29x3253,o29x2989,o29x3144,o29x3220])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0124 : Tree := (.split [o29x2769, o29x3233, o29x3268,
    o29x2735, o29x3270, o29x3254, o29x3271, o29x3243,
   o29x3276, o29x3229, o29x3278, o29x3294] q29x2f1_part_0120 q29x2f1_part_0121 q29x2f1_part_0122
    q29x2f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0125 : Tree := (.leaf [o29x2987, o29x2989, o29x3297])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0126 : Tree := (.leaf [o29x2769,o29x3268,o29x3254,o29x3271])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0127 : Tree := (.leaf [o29x2987,o29x3297])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0128 : Tree := (.leaf
    [o29x2769,o29x2987,o29x2989,o29x3260,o29x3229,o29x3231])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0129 : Tree := (.split [o29x2820, o29x3207, o29x3292,
    o29x3295, o29x3293, o29x2735, o29x3127, o29x3144,
   o29x3140, o29x3294] q29x2f1_part_0125 q29x2f1_part_0126 q29x2f1_part_0127 q29x2f1_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0130 : Tree := (.leaf [o29x3253, o29x2981, o29x3246,
   o29x3254, o29x3108])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0131 : Tree := (.leaf
    [o29x3253,o29x3284,o29x3246,o29x2735,o29x3254])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0132 : Tree := (.leaf [o29x3253,o29x3293,o29x2735,o29x3254])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0133 : Tree := (.leaf
    [o29x3253,o29x2981,o29x2973,o29x3246,o29x3254,o29x3108])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0134 : Tree := (.split [o29x3109, o29x3207, o29x3262,
    o29x3292, o29x2989, o29x3233, o29x3144, o29x3220,
   o29x3243, o29x3276, o29x3147, o29x3229, o29x3231] q29x2f1_part_0130 q29x2f1_part_0131
    q29x2f1_part_0132 q29x2f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0135 : Tree := (.split [o29x2805, o29x3045, o29x3251,
    o29x3286, o29x3128, o29x2834, o29x3287, o29x2895,
   o29x3288, o29x3245, o29x2734, o29x3077, o29x3078, o29x3118, o29x2891, o29x2800, o29x3211,
   o29x3255, o29x3274, o29x3289, o29x3250, o29x3256, o29x3013, o29x3290, o29x3247, o29x3112,
   o29x3249, o29x3230, o29x3132, o29x3291, o29x3036, o29x3150] q29x2f1_part_0119 q29x2f1_part_0124
    q29x2f1_part_0129 q29x2f1_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0136 : Tree := (.leaf [o29x3304])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0139 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0140 : Tree := (.split [o29x2732, o29x3045, o29x3072,
   o29x3207, o29x3078, o29x3079, o29x3244, o29x3303] q29x2f1_part_0136 q29x2f1_part_0137
    q29x2f1_part_0138 q29x2f1_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0141 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0142 : Tree := (.leaf [o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0143 : Tree := (.leaf [o29x3045,o29x2825])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0145 : Tree := (.split [o29x2732, o29x3267, o29x3268,
    o29x3245, o29x2734, o29x2894, o29x2955, o29x3282] q29x2f1_part_0141 q29x2f1_part_0142
    q29x2f1_part_0143 q29x2f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0146 : Tree := (.leaf [o29x3144])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0147 : Tree := (.leaf [o29x2732,o29x2825,o29x3267])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0148 : Tree := (.leaf [o29x3267])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0149 : Tree := (.leaf [o29x2732,o29x3072])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0150 : Tree := (.split [o29x3045, o29x3253, o29x3207,
    o29x3208, o29x3268, o29x2734, o29x3078, o29x2894,
   o29x3255, o29x3219, o29x3256, o29x3223] q29x2f1_part_0146 q29x2f1_part_0147 q29x2f1_part_0148
    q29x2f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0151 : Tree := (.leaf [o29x3177, o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0152 : Tree := (.leaf [o29x3177,o29x3306])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0153 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0154 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0155 : Tree := (.split [o29x2732, o29x3072, o29x3207,
    o29x3268, o29x3079, o29x3305, o29x3244, o29x3303] q29x2f1_part_0151 q29x2f1_part_0152
    q29x2f1_part_0153 q29x2f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0156 : Tree := (.split [o29x2817, o29x2805, o29x2837,
    o29x2981, o29x2973, o29x2834, o29x2809, o29x3109,
   o29x2758, o29x3262, o29x3298, o29x3050, o29x3287, o29x3160, o29x3288, o29x3110, o29x3269,
   o29x3242, o29x2996, o29x3082, o29x3272, o29x2807, o29x3257, o29x3215, o29x3217, o29x3220,
   o29x3243, o29x3274, o29x3299, o29x3108, o29x3090, o29x3092, o29x3300, o29x3231, o29x3132,
   o29x3278, o29x3070, o29x3301, o29x3302, o29x3279] q29x2f1_part_0140 q29x2f1_part_0145
    q29x2f1_part_0150 q29x2f1_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0157 : Tree := (.split [o29x3133, o29x3046, o29x3179,
    o29x3180, o29x3181, o29x3182, o29x3115, o29x3183,
   o29x3184, o29x3075, o29x3185, o29x2992, o29x3117, o29x3126, o29x3186, o29x3187, o29x2994,
   o29x3188, o29x3119, o29x3189, o29x3190, o29x3191, o29x3192, o29x3001, o29x3193, o29x3004,
   o29x3194, o29x3195, o29x3196, o29x3134, o29x3111, o29x3197, o29x3091, o29x3107, o29x3198,
   o29x3199, o29x3200, o29x3201, o29x3202, o29x3203, o29x3123, o29x3038, o29x3141, o29x3204,
   o29x3205, o29x3206, o29x3125] q29x2f1_part_0093 q29x2f1_part_0114 q29x2f1_part_0135
    q29x2f1_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0158 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0159 : Tree := (.leaf [o29x3133])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0160 : Tree := (.leaf [o29x3044,o29x3321])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0161 : Tree := (.leaf [o29x3044,o29x3133])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0162 : Tree := (.split [o29x2592, o29x2982, o29x3319,
    o29x2989, o29x2994, o29x3320, o29x3031, o29x3039] q29x2f1_part_0158 q29x2f1_part_0159
    q29x2f1_part_0160 q29x2f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0163 : Tree := (.leaf [o29x2592, o29x2982])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0164 : Tree := (.leaf [o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0165 : Tree := (.leaf [o29x2592,o29x2898,o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0166 : Tree := (.leaf [o29x3126])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0167 : Tree := (.split [o29x3133, o29x3322, o29x3319,
    o29x2826, o29x2989, o29x3075, o29x3118, o29x2808,
   o29x3028, o29x3323, o29x3324, o29x3294] q29x2f1_part_0163 q29x2f1_part_0164 q29x2f1_part_0165
    q29x2f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0169 : Tree := (.leaf [o29x3133,o29x2898])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0170 : Tree := (.leaf [o29x2885])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0171 : Tree := (.leaf [o29x3133])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0172 : Tree := (.split
    [o29x2592,o29x3326,o29x3319,o29x2826,o29x3325,o29x2808,o29x2633,o29x3327] q29x2f1_part_0168
    q29x2f1_part_0169 q29x2f1_part_0170 q29x2f1_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0173 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0176 : Tree := (.leaf [o29x3055])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0177 : Tree := (.split [o29x2592, o29x3133, o29x2982,
    o29x2989, o29x2994, o29x3118, o29x3320, o29x3039] q29x2f1_part_0173 q29x2f1_part_0174
    q29x2f1_part_0175 q29x2f1_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0178 : Tree := (.split [o29x2545, o29x2893, o29x2868,
    o29x3315, o29x2515,
   o29x2904, o29x2864, o29x2983, o29x2986, o29x3287, o29x2889, o29x2988, o29x3316, o29x3076,
   o29x3288, o29x2995, o29x2996, o29x3082, o29x3317, o29x2998, o29x2858, o29x2874, o29x3015,
   o29x3146, o29x3020, o29x3107, o29x3147, o29x3021, o29x3023, o29x3155, o29x3026, o29x3318,
   o29x3069, o29x3131, o29x3030, o29x3098, o29x3156, o29x3034, o29x3035, o29x3037] q29x2f1_part_0162
    q29x2f1_part_0167 q29x2f1_part_0172 q29x2f1_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0179 : Tree := (.leaf [o29x3322, o29x3315, o29x2515,
    o29x3332, o29x2998, o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0180 : Tree := (.leaf [o29x3322,o29x3332,o29x3190,o29x2928])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0181 : Tree := (.leaf
    [o29x3322,o29x3333,o29x3332,o29x2998,o29x2928])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0182 : Tree := (.leaf
    [o29x3322,o29x3315,o29x3332,o29x2998,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0183 : Tree := (.split [o29x2983, o29x3207,
   o29x3329, o29x2988, o29x2989, o29x3295, o29x3126, o29x3239, o29x3330, o29x3147, o29x3026,
   o29x3231, o29x3331] q29x2f1_part_0179 q29x2f1_part_0180 q29x2f1_part_0181 q29x2f1_part_0182)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0184 : Tree := (.leaf [o29x2733, o29x3207, o29x3117,
    o29x3239, o29x3330, o29x3147])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0185 : Tree := (.leaf [o29x3117,o29x3249])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0186 : Tree := (.leaf [o29x2733,o29x3319,o29x3332,o29x3334])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0187 : Tree := (.leaf [o29x3207,o29x3117,o29x3249])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0188 : Tree := (.split [o29x3292, o29x2895, o29x2989,
    o29x3295, o29x3126, o29x3186, o29x3190, o29x2928,
   o29x3256, o29x3091] q29x2f1_part_0184 q29x2f1_part_0185 q29x2f1_part_0186 q29x2f1_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0189 : Tree := (.leaf [o29x3322, o29x3207, o29x3126,
    o29x3026])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0190 : Tree := (.leaf [o29x3292,o29x2895,o29x3126,o29x3190])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0191 : Tree := (.leaf [o29x3322,o29x3336,o29x3026])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0192 : Tree := (.leaf
    [o29x3322,o29x3207,o29x2895,o29x3126,o29x3190,o29x3026])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0193 : Tree := (.split [o29x2733, o29x3329, o29x3319,
    o29x3332, o29x3334, o29x2928, o29x3335, o29x3239,
   o29x3330, o29x3256, o29x3146, o29x3331] q29x2f1_part_0189 q29x2f1_part_0190 q29x2f1_part_0191
    q29x2f1_part_0192)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0194 : Tree := (.leaf [o29x2983, o29x2988, o29x3239,
    o29x3330, o29x3026])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0195 : Tree := (.leaf [o29x3292,o29x2895,o29x3256])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0196 : Tree := (.leaf
    [o29x3292,o29x2895,o29x3239,o29x3330,o29x3256])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0197 : Tree := (.leaf [o29x2895,o29x3239,o29x3330,o29x3256])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0198 : Tree := (.split [o29x3207, o29x2989, o29x3295,
    o29x3117, o29x3126, o29x3186, o29x3190, o29x2928,
   o29x3147, o29x3231] q29x2f1_part_0194 q29x2f1_part_0195 q29x2f1_part_0196 q29x2f1_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0199 : Tree := (.split [o29x2893, o29x3133, o29x3251,
    o29x3286, o29x3179, o29x2864, o29x2820, o29x3287,
   o29x3326, o29x2826, o29x3288, o29x3077, o29x3078, o29x3118, o29x2891, o29x2800, o29x3211,
   o29x3297, o29x3250, o29x3111, o29x3197, o29x3290, o29x3107, o29x3199, o29x3318, o29x3323,
   o29x3230, o29x3328, o29x3123, o29x3294, o29x3291, o29x3141] q29x2f1_part_0183 q29x2f1_part_0188
    q29x2f1_part_0193 q29x2f1_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0200 : Tree := (.leaf [o29x3131])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0202 : Tree := (.leaf [o29x3131])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0203 : Tree := (.leaf [o29x3131])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0204 : Tree := (.split [o29x2592, o29x3315, o29x2986,
   o29x2898, o29x3098, o29x3327] q29x2f1_part_0200 q29x2f1_part_0201 q29x2f1_part_0202
    q29x2f1_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0205 : Tree := (.leaf [o29x2515, o29x2998, o29x3344,
    o29x3034,
   o29x3345])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0207 : Tree := (.leaf [o29x3333,o29x2998,o29x3344,o29x3345])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0208 : Tree := (.leaf [o29x3333,o29x2998])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0209 : Tree := (.split [o29x3133, o29x3286, o29x2928,
    o29x3141] q29x2f1_part_0205 q29x2f1_part_0206 q29x2f1_part_0207 q29x2f1_part_0208)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0210 : Tree := (.leaf [o29x3315,o29x3098])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0211 : Tree := (.leaf [o29x3133,o29x2597,o29x3118])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0212 : Tree := (.leaf [o29x2597,o29x3141])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0213 : Tree := (.leaf [o29x3133,o29x3118])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0214 : Tree := (.split
    [o29x2592,o29x2898,o29x3344,o29x3346,o29x3327] q29x2f1_part_0210 q29x2f1_part_0211
    q29x2f1_part_0212 q29x2f1_part_0213)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0215 : Tree := (.leaf [o29x2592, o29x2898, o29x3131])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0216 : Tree := (.leaf [o29x3286,o29x3141])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0217 : Tree := (.leaf [o29x2592,o29x2898])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0218 : Tree := (.leaf [o29x3028,o29x3035])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0219 : Tree := (.split [o29x3315, o29x2515, o29x3207,
    o29x2986, o29x3118, o29x2998, o29x3098, o29x3034,
   o29x3324] q29x2f1_part_0215 q29x2f1_part_0216 q29x2f1_part_0217 q29x2f1_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0220 : Tree := (.split [o29x2893, o29x3337, o29x3338,
    o29x3322, o29x2868, o29x2733, o29x2864, o29x3180,
   o29x2820, o29x3329, o29x2881, o29x3326, o29x3319, o29x2826, o29x2889, o29x3157, o29x3076,
   o29x3325, o29x2890, o29x3332, o29x3334, o29x3078, o29x2808, o29x2800, o29x3317, o29x3211,
   o29x3335, o29x2858, o29x2900, o29x3297, o29x3239, o29x3330, o29x3146, o29x3339, o29x3290,
   o29x2885, o29x3023, o29x3340, o29x3026, o29x2541, o29x3318, o29x3341, o29x3323, o29x3342,
   o29x3343, o29x3328, o29x3331, o29x3294, o29x3037] q29x2f1_part_0204 q29x2f1_part_0209
    q29x2f1_part_0214 q29x2f1_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0221 : Tree := (.leaf [o29x3072, o29x3056])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0222 : Tree := (.leaf [o29x3126,o29x3119,o29x3111])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0223 : Tree := (.leaf [o29x3126,o29x3111])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0224 : Tree := (.leaf [o29x3072,o29x3126,o29x3084,o29x3056])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0225 : Tree := (.split [o29x2545, o29x2515, o29x2982,
    o29x3050, o29x3350, o29x2988, o29x2990,
   o29x3351, o29x3053, o29x2994, o29x2808, o29x2996, o29x3015, o29x3131, o29x3039] q29x2f1_part_0221
    q29x2f1_part_0222 q29x2f1_part_0223 q29x2f1_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0226 : Tree := (.leaf [o29x3109, o29x3053, o29x2997,
    o29x2998,
   o29x3215, o29x3219, o29x3090, o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0227 : Tree := (.leaf
    [o29x3286,o29x3109,o29x3160,o29x3215,o29x3218,o29x3323,o29x3328])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0228 : Tree := (.leaf
    [o29x3286,o29x2864,o29x2997,o29x2998,o29x3323,o29x3328,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0229 : Tree := (.leaf
    [o29x3109,o29x3160,o29x3246,o29x2998,o29x3215,o29x3219,o29x3090])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0230 : Tree := (.split [o29x2805, o29x3179, o29x3050,
    o29x3350, o29x3117, o29x3126, o29x3186, o29x2866,
   o29x2994, o29x2808, o29x2996, o29x3119, o29x2894, o29x3297, o29x3330, o29x3216, o29x2924,
   o29x3111, o29x3228, o29x3352, o29x3291] q29x2f1_part_0226 q29x2f1_part_0227 q29x2f1_part_0228
    q29x2f1_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0231 : Tree := (.leaf [o29x2545, o29x3322, o29x2515,
    o29x2826, o29x3053, o29x3131,
   o29x3323])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0232 : Tree := (.leaf
    [o29x3337,o29x3286,o29x2515,o29x2826,o29x3228,o29x3323,o29x3294,o29x3291])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0233 : Tree := (.leaf [o29x3337, o29x3322, o29x3286,
    o29x2515, o29x2826, o29x3332, o29x3228, o29x3323,
   o29x3294, o29x3291])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0234 : Tree := (.leaf [o29x2515, o29x3050, o29x3053,
    o29x3186, o29x2994, o29x2996, o29x3119, o29x3215,
   o29x3228, o29x3291])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0235 : Tree := (.split [o29x2893, o29x3179, o29x2864,
    o29x3329, o29x3326, o29x3126, o29x2866, o29x2867,
   o29x2995, o29x2808, o29x2894, o29x2997, o29x2998, o29x3297, o29x3330, o29x3353, o29x3111,
   o29x3328, o29x3037] q29x2f1_part_0231 q29x2f1_part_0232 q29x2f1_part_0233 q29x2f1_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0236 : Tree := (.leaf [o29x2545,
   o29x2808, o29x3084, o29x3039])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0237 : Tree := (.leaf
    [o29x2805,o29x3186,o29x2808,o29x2894,o29x3084,o29x3297,o29x3330])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0238 : Tree := (.leaf
    [o29x2893,o29x2515,o29x3186,o29x2995,o29x2808,o29x3297,o29x3330])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0239 : Tree := (.leaf
    [o29x2979,o29x3186,o29x2808,o29x3084,o29x3355,o29x3229])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0240 : Tree := (.split [o29x3179, o29x3072, o29x2982,
    o29x3109, o29x3329, o29x3050, o29x2988, o29x3160,
   o29x3117, o29x3053, o29x3110, o29x3126, o29x2994, o29x2996, o29x3119, o29x2998, o29x3006,
   o29x3215, o29x3354, o29x3216, o29x3219, o29x3111, o29x3090, o29x3228] q29x2f1_part_0236
    q29x2f1_part_0237 q29x2f1_part_0238 q29x2f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0241 : Tree := (.split [o29x3133, o29x3046, o29x3315,
    o29x2983, o29x3207, o29x3181, o29x2985, o29x2986,
   o29x3114, o29x2989, o29x3075, o29x3076, o29x3077, o29x3078, o29x3118, o29x3082, o29x3211,
   o29x3235, o29x3239, o29x3004, o29x3347, o29x3348, o29x3195, o29x3134, o29x3197, o29x3091,
   o29x3290, o29x3107, o29x3147, o29x3261, o29x3026, o29x3028, o29x3135, o29x3200, o29x3201,
   o29x3030, o29x3238, o29x3098, o29x3033, o29x3231, o29x3203, o29x3123, o29x3035, o29x3324,
   o29x3349] q29x2f1_part_0225 q29x2f1_part_0230 q29x2f1_part_0235 q29x2f1_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0242 : Tree := (.split [o29x3045, o29x2980, o29x3128,
    o29x3073, o29x3208, o29x3074, o29x3115, o29x2987,
   o29x3209, o29x2991, o29x2992, o29x3307, o29x3308, o29x3293, o29x3067, o29x3309, o29x3079,
   o29x3080, o29x3081, o29x3083, o29x3127, o29x3144, o29x3145, o29x3085, o29x3086, o29x3310,
   o29x3212, o29x3213, o29x3289, o29x3089, o29x3013, o29x3014, o29x3311, o29x3112, o29x3312,
   o29x3095, o29x3022, o29x3225, o29x3313, o29x3227, o29x3314, o29x3132, o29x3122, o29x3140,
   o29x3036, o29x3232, o29x3150] q29x2f1_part_0178 q29x2f1_part_0199 q29x2f1_part_0220
    q29x2f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0243 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0244 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0245 : Tree := (.leaf [o29x3398,o29x2814])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0246 : Tree := (.leaf [o29x2983,o29x2987,o29x2814,o29x3118])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0247 : Tree := (.leaf [o29x2553,o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0248 : Tree := (.split [o29x3133, o29x2973, o29x2643,
    o29x3208, o29x2822, o29x2951, o29x3188, o29x2807,
   o29x3217, o29x3396, o29x3281, o29x3397, o29x3140] q29x2f1_part_0244 q29x2f1_part_0245
    q29x2f1_part_0246 q29x2f1_part_0247)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0249 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0250 : Tree := (.leaf
    [o29x3400,o29x2814,o29x3058,o29x3121,o29x2807,o29x3281,o29x3401,o29x3402,o29x3140])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0251 : Tree := (.leaf
    [o29x3400,o29x3049,o29x3058,o29x3121,o29x3281,o29x3402,o29x3140])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0252 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0253 : Tree := (.split [o29x3048, o29x2982, o29x2983,
    o29x3208, o29x2822, o29x2987, o29x3052, o29x2999,
   o29x3000, o29x3399, o29x3217] q29x2f1_part_0249 q29x2f1_part_0250 q29x2f1_part_0251
    q29x2f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0254 : Tree := (.leaf [o29x2553,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0255 : Tree := (.split [o29x2817, o29x2979, o29x2980,
    o29x3173,
   o29x3136, o29x3374, o29x3375, o29x2986, o29x3050, o29x3376, o29x3076, o29x3377, o29x3378,
   o29x3174, o29x3264, o29x2994, o29x2996, o29x3084, o29x3379, o29x3065, o29x3137, o29x2836,
   o29x3087, o29x3380, o29x3381, o29x3382, o29x3383, o29x2978, o29x3384, o29x3010, o29x3385,
   o29x3386, o29x3387, o29x3013, o29x3015, o29x3388, o29x3389, o29x3390, o29x3033, o29x3034,
   o29x3035, o29x3391, o29x3392, o29x3393, o29x3037, o29x3394, o29x3395, o29x3043] q29x2f1_part_0243
    q29x2f1_part_0248 q29x2f1_part_0253 q29x2f1_part_0254)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0256 : Tree := (.leaf [o29x2979, o29x3173, o29x3015,
    o29x3035, o29x3038])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0257 : Tree := (.leaf [o29x3177,o29x3038,o29x3410])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0258 : Tree := (.leaf [o29x2979,o29x3015,o29x3123,o29x3038])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0259 : Tree := (.leaf [o29x3177,o29x2979,o29x3173,o29x3015])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0260 : Tree := (.split [o29x2752, o29x3076, o29x3304,
    o29x3264, o29x3084, o29x3087,
   o29x3380, o29x3390, o29x3409] q29x2f1_part_0256 q29x2f1_part_0257 q29x2f1_part_0258
    q29x2f1_part_0259)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0261 : Tree := (.leaf [o29x3390])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0262 : Tree := (.leaf [o29x3266,o29x3299])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0263 : Tree := (.leaf [o29x3299])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0264 : Tree := (.leaf [o29x3266,o29x3299])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0265 : Tree := (.split
    [o29x3177,o29x2732,o29x2752,o29x3411,o29x3410] q29x2f1_part_0261 q29x2f1_part_0262
    q29x2f1_part_0263 q29x2f1_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0266 : Tree := (.leaf [o29x2752, o29x3076, o29x3264,
    o29x3107, o29x3390])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0267 : Tree := (.leaf
    [o29x3177,o29x2732,o29x2752,o29x3299,o29x3414])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0268 : Tree := (.leaf
    [o29x3184,o29x3076,o29x3264,o29x3078,o29x2899,o29x3299,o29x3107])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0269 : Tree := (.leaf
    [o29x3177,o29x2732,o29x2752,o29x3264,o29x3390,o29x3410])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0270 : Tree := (.split [o29x3304, o29x3118, o29x3188,
    o29x3084, o29x3087, o29x3412, o29x3413, o29x3123,
   o29x3038] q29x2f1_part_0266 q29x2f1_part_0267 q29x2f1_part_0268 q29x2f1_part_0269)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0271 : Tree := (.leaf [o29x2979])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0272 : Tree := (.leaf [o29x3411])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0273 : Tree := (.leaf [o29x3264,o29x3087])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0274 : Tree := (.leaf [o29x3173,o29x3264])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0275 : Tree := (.split
    [o29x3177,o29x2732,o29x2752,o29x3390,o29x3410] q29x2f1_part_0271 q29x2f1_part_0272
    q29x2f1_part_0273 q29x2f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0276 : Tree := (.split [o29x2817, o29x3133, o29x2980,
    o29x3179, o29x2973, o29x2809, o29x3136, o29x3180,
   o29x3375, o29x3050, o29x3403, o29x2822, o29x3053, o29x3404, o29x3405, o29x2994, o29x2996,
   o29x3189, o29x3191, o29x3406, o29x3001, o29x3193, o29x2807, o29x3257, o29x3217, o29x3243,
   o29x3281, o29x3197, o29x3339, o29x3388, o29x3231, o29x3132, o29x3407, o29x3408, o29x3278,
   o29x3125, o29x3043] q29x2f1_part_0260 q29x2f1_part_0265 q29x2f1_part_0270 q29x2f1_part_0275)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0277 : Tree := (.leaf [o29x2822, o29x2999, o29x3088])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0278 : Tree := (.leaf [o29x3078,o29x3191,o29x3401,o29x3198])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0279 : Tree := (.leaf [o29x2920,o29x3078,o29x3191,o29x2999])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0280 : Tree := (.leaf [o29x3191,o29x2999,o29x3401])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0281 : Tree := (.split [o29x2979, o29x2973, o29x2983,
    o29x3049, o29x3136, o29x3374, o29x2987,
   o29x3378, o29x2998, o29x3058, o29x3013, o29x3015, o29x3091, o29x3021, o29x3095, o29x3036,
   o29x3037] q29x2f1_part_0277 q29x2f1_part_0278 q29x2f1_part_0279 q29x2f1_part_0280)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0282 : Tree := (.leaf [o29x2979, o29x3116, o29x3379,
    o29x3015])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0283 : Tree := (.leaf [o29x3045,o29x3116,o29x3221])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0284 : Tree := (.leaf [o29x3045,o29x3116,o29x3221,o29x3232])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0285 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0286 : Tree := (.split [o29x3133, o29x3179, o29x2973,
    o29x3136, o29x3375, o29x3403, o29x2822, o29x3404,
   o29x3078, o29x3191, o29x2807, o29x3257, o29x3243, o29x3107, o29x3132, o29x3123] q29x2f1_part_0282
    q29x2f1_part_0283 q29x2f1_part_0284 q29x2f1_part_0285)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0287 : Tree := (.leaf [o29x2973, o29x3136])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0288 : Tree := (.leaf [o29x2973,o29x3136])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0289 : Tree := (.leaf [o29x3186,o29x3144])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0290 : Tree := (.leaf [o29x2973,o29x3136])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0291 : Tree := (.split [o29x2979, o29x2983, o29x3114,
    o29x2987, o29x3116, o29x2992, o29x3405, o29x3078,
   o29x3080, o29x2998, o29x3191, o29x3088, o29x2807, o29x3015, o29x3222, o29x3198, o29x3112,
   o29x3095, o29x3036] q29x2f1_part_0287 q29x2f1_part_0288 q29x2f1_part_0289 q29x2f1_part_0290)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0292 : Tree := (.leaf [o29x3173, o29x2983, o29x3376,
    o29x3379, o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0293 : Tree := (.leaf [o29x3243,o29x3123])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0294 : Tree := (.leaf [o29x2983,o29x3379,o29x3036,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0295 : Tree := (.leaf [o29x3173,o29x3243,o29x3037])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0296 : Tree := (.split [o29x3133, o29x2979, o29x2973,
    o29x3136, o29x3374, o29x3403, o29x2822, o29x3191,
   o29x2807, o29x3015, o29x3132] q29x2f1_part_0292 q29x2f1_part_0293 q29x2f1_part_0294
    q29x2f1_part_0295)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0297 : Tree := (.split [o29x2817, o29x3400, o29x2980,
    o29x2982, o29x3180, o29x3208, o29x3050, o29x3076,
   o29x3185, o29x3053, o29x3264, o29x2814, o29x2994, o29x3118, o29x2996, o29x3188, o29x3119,
   o29x3189, o29x3084, o29x3211, o29x3065, o29x3121, o29x3192, o29x3137, o29x3087, o29x3193,
   o29x3217, o29x3281, o29x3415, o29x3388, o29x3397, o29x3416, o29x3402, o29x3025, o29x3390,
   o29x3033, o29x3034, o29x3407, o29x3035, o29x3140, o29x3038, o29x3042, o29x3417, o29x3125,
   o29x3043] q29x2f1_part_0281 q29x2f1_part_0286 q29x2f1_part_0291 q29x2f1_part_0296)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0298 : Tree := (.leaf [o29x2553, o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0299 : Tree := (.leaf [o29x2553,o29x3087])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0300 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0301 : Tree := (.leaf [o29x2553,o29x3087])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0302 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0303 : Tree := (.split [o29x2554,o29x3191,o29x3243]
    q29x2f1_part_0299 q29x2f1_part_0300 q29x2f1_part_0301 q29x2f1_part_0302)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0304 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0305 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0306 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0307 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0308 : Tree := (.split
    [o29x3420,o29x3191,o29x3087,o29x3243,o29x3015] q29x2f1_part_0304 q29x2f1_part_0305
    q29x2f1_part_0306 q29x2f1_part_0307)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0309 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0311 : Tree := (.leaf [o29x3087])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0312 : Tree := (.leaf [o29x3087])
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0313 : Tree := (.split [o29x2553] q29x2f1_part_0309
    q29x2f1_part_0310 q29x2f1_part_0311 q29x2f1_part_0312)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0314 : Tree := (.split [o29x2817, o29x3177, o29x3133,
    o29x2979, o29x2980, o29x2973, o29x3173, o29x2752,
   o29x3136, o29x2946, o29x2822, o29x3076, o29x3378, o29x3174, o29x3418, o29x3304, o29x3264,
   o29x3084, o29x3406, o29x3137, o29x3380, o29x2807, o29x3396, o29x3281, o29x3419, o29x3390,
   o29x3043] q29x2f1_part_0298 q29x2f1_part_0303 q29x2f1_part_0308 q29x2f1_part_0313)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0315 : Tree := (.split [o29x3046, o29x3047, o29x3315,
    o29x3072, o29x3109, o29x2984, o29x3207, o29x3262,
   o29x3182, o29x3115, o29x2990, o29x3210, o29x3160, o29x3117, o29x3110, o29x3234, o29x3356,
   o29x3242, o29x3079, o29x3082, o29x3145, o29x3357, o29x3358, o29x3175, o29x3142, o29x3348,
   o29x3215, o29x3305, o29x2949, o29x3219, o29x3359, o29x3220, o29x3360, o29x3111, o29x3089,
   o29x3108, o29x3244, o29x3090, o29x3092, o29x3093, o29x3060, o29x3361, o29x3097, o29x3362,
   o29x3363, o29x3364, o29x3236, o29x3225, o29x3365, o29x3366, o29x3367, o29x3170, o29x3368,
   o29x3300, o29x3369, o29x3370, o29x3371, o29x3372, o29x3141, o29x3070, o29x3204, o29x3102,
   o29x3301, o29x3279, o29x3205, o29x3373] q29x2f1_part_0255 q29x2f1_part_0276 q29x2f1_part_0297
    q29x2f1_part_0314)
/-- Generated certificate helper. -/
noncomputable def q29x2f1_part_0316 : Tree := (.split [] q29x2f1_part_0072 q29x2f1_part_0157
    q29x2f1_part_0242 q29x2f1_part_0315)

/-- Generated certificate tree. -/
noncomputable def q29x2f1 : Tree := q29x2f1_part_0316
theorem okq29x2f1 : (covered 29 dirs29 (1, 0, 3) (-1, 0, 0) (0, 1, 1) q29x2f1 |||
  (sunMask% [
      "42z15/10223z26/246z12/2z24/8c2100000300004z163/2z45/4z465/804000000008z13/1z40",
      "/2z433/2z12/8z125/5z36/2z70/8az12/5z23/4z62/45c000017dc34100000001a8z10/f50504",
      "aa0209b8682501411c3410000020a0808000104z16/2080004z224/20a000008az12/5z23/4z70",
      "/14z36/8z279/20a000000az36/4z715/4102z18/8z33/820080001z44/2024z30/190000101z1",
      "2/1000980012000009000108z26/3001z125/8z40/4006100042z35/1002z471/2z19/20008200",
      "80001z23/8z184/2z215/40800400008z39/4001z246/800400000000020000082z14/2z16/8z5",
      "0/24200100084z15/62000404z10/46z11/6z12/800024404z35/200008z10/1000004z51/8000",
      "02z545/22z19/10200008004z15/82z87/1z204/1z12/400011z15/188z53/404z330/6002z10/",
      "4000001z12/861z12/2z11/1z14/80e2z13/4201z82/a001018z15/4c020000000004z35/801z1",
      "6/4z602/8z12/10000004c00800008z32/240900000204800000000130000004000000004z31/2",
      "0208000208z38/8z93/a08008200000001z182/az24/2z261/21z53/10000008z15/2z29/4080c",
      "8z18/24z11/2002064z27/320012z19/1202z89/8z23/2z917/2z60/4z220/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
