/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x3f0` for the tripleq23x3face0 case. -/
noncomputable def q23x3f0_part_0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0002 : Tree := (.leaf
    [o23x3049,o23x3050,o23x3051,o23x3052,o23x3053])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0003 : Tree := (.leaf [o23x3054, o23x3053, o23x3055,
    o23x3056, o23x3057, o23x3058, o23x3059, o23x3060,
   o23x3061, o23x3062])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0004 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0005 : Tree := (.split [o23x3035, o23x3036,
   o23x3037, o23x3038, o23x3039, o23x3040, o23x3041, o23x3042, o23x3043, o23x3044, o23x3045,
   o23x3046, o23x3047, o23x3048] q23x3f0_part_0001 q23x3f0_part_0002 q23x3f0_part_0003
    q23x3f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0006 : Tree := (.leaf [o23x3035, o23x3036, o23x3081,
    o23x3042, o23x3043, o23x3044])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0007 : Tree := (.leaf
    [o23x3035,o23x3082,o23x3055,o23x3043,o23x3083])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0008 : Tree := (.leaf
    [o23x3084,o23x3082,o23x3055,o23x3083,o23x3060])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0009 : Tree := (.leaf
    [o23x3035,o23x3085,o23x3042,o23x3086,o23x3044,o23x3087])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0010 : Tree := (.split [o23x3049, o23x3063, o23x3050,
    o23x3051, o23x3064, o23x3065, o23x3066, o23x3067,
   o23x3052, o23x3068, o23x3053, o23x3069, o23x3070, o23x3071, o23x3072, o23x3045, o23x3073,
   o23x3074, o23x3075, o23x3076, o23x3077, o23x3078, o23x3079, o23x3080, o23x3047] q23x3f0_part_0006
    q23x3f0_part_0007 q23x3f0_part_0008 q23x3f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0011 : Tree := (.leaf [o23x3063, o23x3038,
   o23x3095, o23x3041, o23x3058, o23x3047, o23x3048, o23x3059, o23x3096, o23x3062])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0012 : Tree := (.leaf
    [o23x3063,o23x3050,o23x3051,o23x3066,o23x3072,o23x3047])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0013 : Tree := (.leaf
    [o23x3097,o23x3098,o23x3099,o23x3095,o23x3072,o23x3058])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0014 : Tree := (.leaf
    [o23x3035,o23x3050,o23x3051,o23x3038,o23x3066,o23x3041,o23x3072,o23x3058,o23x3048])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0015 : Tree := (.split [o23x3085, o23x3037, o23x3084,
    o23x3064, o23x3088, o23x3065, o23x3053, o23x3082,
   o23x3089, o23x3090, o23x3055, o23x3042, o23x3091, o23x3045, o23x3073, o23x3074, o23x3075,
   o23x3092, o23x3078, o23x3046, o23x3060, o23x3093, o23x3094] q23x3f0_part_0011 q23x3f0_part_0012
    q23x3f0_part_0013 q23x3f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0016 : Tree := (.leaf [o23x3041, o23x3086, o23x3101])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0017 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0018 : Tree := (.leaf [o23x3066,o23x3078,o23x3102])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0019 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0020 : Tree := (.split [o23x3035, o23x3036, o23x3049,
    o23x3050, o23x3051, o23x3038, o23x3052, o23x3053,
   o23x3081, o23x3042, o23x3043, o23x3044, o23x3045, o23x3100, o23x3046, o23x3047] q23x3f0_part_0016
    q23x3f0_part_0017 q23x3f0_part_0018 q23x3f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0021 : Tree := (.split [o23x3001,
   o23x3002, o23x3003, o23x3004, o23x3005, o23x3006, o23x3007, o23x3008, o23x3009, o23x3010,
   o23x3011, o23x3012, o23x3013, o23x3014, o23x3015, o23x3016, o23x3017, o23x3018, o23x3019,
   o23x3020, o23x3021, o23x3022, o23x3023, o23x3024, o23x3025, o23x3026, o23x3027, o23x3028,
   o23x3029, o23x3030, o23x3031, o23x3032, o23x3033, o23x3034] q23x3f0_part_0005 q23x3f0_part_0010
    q23x3f0_part_0015 q23x3f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0022 : Tree := (.leaf [o23x3005, o23x3126, o23x3013,
    o23x3082, o23x3055, o23x3043])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0023 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0024 : Tree := (.leaf [o23x3084,o23x3127,o23x3082,o23x3055])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0025 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0026 : Tree := (.split [o23x3001, o23x3049, o23x3122,
    o23x3123, o23x3124, o23x3044, o23x3125, o23x3026, o23x3034] q23x3f0_part_0022 q23x3f0_part_0023
    q23x3f0_part_0024 q23x3f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0027 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0028 : Tree := (.leaf [o23x3001])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0029 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0030 : Tree := (.leaf [o23x3134,o23x3135])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0031 : Tree := (.leaf [o23x3001,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0032 : Tree := (.split [o23x3128, o23x3129, o23x3098,
    o23x3122, o23x3130, o23x3126, o23x3131, o23x3124,
   o23x3132, o23x3133] q23x3f0_part_0028 q23x3f0_part_0029 q23x3f0_part_0030 q23x3f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0033 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0034 : Tree := (.split [o23x3103, o23x3050, o23x3099,
    o23x3064, o23x3002, o23x3006, o23x3065, o23x3104,
   o23x3105, o23x3007, o23x3008, o23x3009, o23x3066, o23x3067, o23x3106, o23x3012, o23x3014,
   o23x3015, o23x3107, o23x3108, o23x3109, o23x3016, o23x3053, o23x3069, o23x3070, o23x3019,
   o23x3110, o23x3091, o23x3111, o23x3071, o23x3020, o23x3072, o23x3112, o23x3113, o23x3114,
   o23x3115, o23x3073, o23x3116, o23x3075, o23x3117, o23x3076, o23x3025, o23x3078, o23x3083,
   o23x3079, o23x3047, o23x3118, o23x3119, o23x3120, o23x3031, o23x3032, o23x3121] q23x3f0_part_0026
    q23x3f0_part_0027 q23x3f0_part_0032 q23x3f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0035 : Tree := (.leaf [o23x3097, o23x3144, o23x3044,
    o23x3145, o23x3146])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0036 : Tree := (.leaf
    [o23x3050,o23x3144,o23x3147,o23x3148,o23x3076,o23x3025,o23x3083,o23x3121])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0037 : Tree := (.leaf
    [o23x3097,o23x3144,o23x3147,o23x3148,o23x3149,o23x3083,o23x3150,o23x3151])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0038 : Tree := (.leaf
    [o23x3050,o23x3152,o23x3025,o23x3083,o23x3047])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0039 : Tree := (.split [o23x3098,
   o23x3130, o23x3009, o23x3010, o23x3014, o23x3053, o23x3026, o23x3092, o23x3060, o23x3142,
   o23x3093, o23x3031, o23x3143] q23x3f0_part_0035 q23x3f0_part_0036 q23x3f0_part_0037
    q23x3f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0040 : Tree := (.leaf [o23x3154, o23x3026, o23x3060])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0041 : Tree := (.leaf [o23x3128,o23x3129,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0042 : Tree := (.leaf [o23x3129,o23x3026,o23x3151])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0043 : Tree := (.leaf [o23x3154,o23x3116,o23x3026,o23x3060])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0044 : Tree := (.split [o23x3103, o23x3098, o23x3050,
    o23x3144, o23x3130, o23x3009, o23x3147, o23x3071,
   o23x3112, o23x3153, o23x3076, o23x3083, o23x3047, o23x3142, o23x3031, o23x3121] q23x3f0_part_0040
    q23x3f0_part_0041 q23x3f0_part_0042 q23x3f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0045 : Tree := (.leaf [o23x3157,
   o23x3009, o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0046 : Tree := (.leaf
    [o23x3129,o23x3050,o23x3009,o23x3158,o23x3047,o23x3031])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0047 : Tree := (.leaf
    [o23x3157,o23x3103,o23x3159,o23x3160,o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0048 : Tree := (.leaf
    [o23x3103,o23x3050,o23x3009,o23x3076,o23x3150,o23x3031])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0049 : Tree := (.split [o23x3098, o23x3155, o23x3144,
    o23x3147, o23x3148, o23x3153, o23x3026, o23x3092,
   o23x3083, o23x3060, o23x3142, o23x3093, o23x3121, o23x3156, o23x3151] q23x3f0_part_0045
    q23x3f0_part_0046 q23x3f0_part_0047 q23x3f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0050 : Tree := (.leaf [o23x3098, o23x3010, o23x3013,
    o23x3142])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0051 : Tree := (.leaf
    [o23x3103,o23x3098,o23x3052,o23x3116,o23x3121])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0052 : Tree := (.leaf
    [o23x3103,o23x3098,o23x3144,o23x3010,o23x3121])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0053 : Tree := (.leaf
    [o23x3103,o23x3049,o23x3010,o23x3052,o23x3013])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0054 : Tree := (.split [o23x3050, o23x3123, o23x3009,
    o23x3014, o23x3053, o23x3017, o23x3154, o23x3071,
   o23x3020, o23x3076, o23x3025, o23x3026, o23x3083, o23x3047, o23x3161, o23x3060] q23x3f0_part_0050
    q23x3f0_part_0051 q23x3f0_part_0052 q23x3f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0055 : Tree := (.split [o23x3001, o23x3099, o23x3084,
    o23x3064, o23x3002, o23x3003, o23x3122, o23x3088,
   o23x3065, o23x3105, o23x3008, o23x3066, o23x3011, o23x3012, o23x3095, o23x3015, o23x3068,
   o23x3082, o23x3089, o23x3018, o23x3019, o23x3055, o23x3091, o23x3072, o23x3021, o23x3113,
   o23x3023, o23x3045, o23x3073, o23x3074, o23x3136, o23x3024, o23x3137, o23x3138, o23x3078,
   o23x3139, o23x3140, o23x3133, o23x3080, o23x3141, o23x3032, o23x3034] q23x3f0_part_0039
    q23x3f0_part_0044 q23x3f0_part_0049 q23x3f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0056 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0057 : Tree := (.split [o23x2950, o23x2951, o23x2952,
    o23x2953, o23x2954, o23x2955, o23x2956, o23x2957,
   o23x2958, o23x2959, o23x2960, o23x2961, o23x2962, o23x2963, o23x2964, o23x2965, o23x2966,
   o23x2967, o23x2968, o23x2969, o23x2970, o23x2971, o23x2972, o23x2973, o23x2974, o23x2975,
   o23x2976, o23x2977, o23x2978, o23x2979, o23x2980, o23x2981, o23x2982, o23x2983, o23x2984,
   o23x2985, o23x2986, o23x2987, o23x2988, o23x2989, o23x2990, o23x2991, o23x2992, o23x2993,
   o23x2994, o23x2995, o23x2996, o23x2997, o23x2998, o23x2999, o23x3000] q23x3f0_part_0021
    q23x3f0_part_0034 q23x3f0_part_0055 q23x3f0_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0058 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0059 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0060 : Tree := (.leaf [o23x3219, o23x3220, o23x3221])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0061 : Tree := (.leaf [o23x3159,o23x3222,o23x3223])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0062 : Tree := (.leaf [o23x3159,o23x3222,o23x3223])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0063 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0064 : Tree := (.split [o23x3210, o23x3211, o23x3212,
    o23x3213, o23x3214, o23x3215, o23x3216, o23x3217,
   o23x3218] q23x3f0_part_0060 q23x3f0_part_0061 q23x3f0_part_0062 q23x3f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0065 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0066 : Tree := (.split [o23x3188, o23x3157, o23x3085,
    o23x3098, o23x3134, o23x3002, o23x3189,
   o23x3004, o23x2952, o23x3006, o23x3190, o23x3191, o23x3192, o23x2959, o23x3054, o23x3013,
   o23x3193, o23x3194, o23x3195, o23x3196, o23x3089, o23x3197, o23x3154, o23x3149, o23x3198,
   o23x3199, o23x3115, o23x3200, o23x3201, o23x3202, o23x3203, o23x3204, o23x3205, o23x3206,
   o23x3207, o23x3208, o23x3209, o23x2997, o23x3062] q23x3f0_part_0058 q23x3f0_part_0059
    q23x3f0_part_0064 q23x3f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0067 : Tree := (.leaf [o23x3193])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0069 : Tree := (.leaf [o23x3193])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0070 : Tree := (.leaf [o23x3193])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0071 : Tree := (.split [o23x3001, o23x3235, o23x3085,
   o23x3134, o23x3236, o23x3214, o23x3216, o23x3154, o23x3145, o23x3151] q23x3f0_part_0067
    q23x3f0_part_0068 q23x3f0_part_0069 q23x3f0_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0072 : Tree := (.leaf [o23x3160])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0073 : Tree := (.leaf [o23x3160])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0074 : Tree := (.leaf [o23x3160])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0075 : Tree := (.leaf [o23x3099])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0076 : Tree := (.split [o23x3001, o23x3235, o23x3237,
    o23x3122, o23x3238, o23x3066, o23x2962, o23x3148,
   o23x3136, o23x2972, o23x3239, o23x3240] q23x3f0_part_0072 q23x3f0_part_0073 q23x3f0_part_0074
    q23x3f0_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0077 : Tree := (.leaf [o23x2972, o23x3243, o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0078 : Tree := (.leaf [o23x2964,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0079 : Tree := (.leaf [o23x3244,o23x3243])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0080 : Tree := (.leaf [o23x3001,o23x3235])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0081 : Tree := (.split [o23x3159, o23x3160, o23x3236,
    o23x3189, o23x3004, o23x3241, o23x3196, o23x3242,
   o23x3214, o23x3216, o23x3145, o23x3151] q23x3f0_part_0077 q23x3f0_part_0078 q23x3f0_part_0079
    q23x3f0_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0082 : Tree := (.leaf [o23x3085, o23x3192, o23x3022])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0083 : Tree := (.leaf [o23x3099,o23x3113])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0084 : Tree := (.leaf [o23x3192,o23x3136])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0085 : Tree := (.leaf [o23x3009])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0086 : Tree := (.split [o23x3001, o23x3235, o23x3237,
    o23x3122, o23x3095, o23x2962, o23x3154, o23x3245,
   o23x3145, o23x2979, o23x3151] q23x3f0_part_0082 q23x3f0_part_0083 q23x3f0_part_0084
    q23x3f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0087 : Tree := (.split [o23x3157, o23x3222, o23x3224,
    o23x3098, o23x3155, o23x3144, o23x3225, o23x3002,
   o23x2953, o23x3006, o23x2957, o23x3065, o23x3147, o23x3106, o23x3012, o23x2963, o23x3226,
   o23x3131, o23x3227, o23x2967, o23x3089, o23x3018, o23x3149, o23x3021, o23x3115, o23x3045,
   o23x3228, o23x3229, o23x3230, o23x3231, o23x2986, o23x3142, o23x2991, o23x3121, o23x3232,
   o23x3233, o23x3209, o23x3234, o23x2996, o23x2997] q23x3f0_part_0071 q23x3f0_part_0076
    q23x3f0_part_0081 q23x3f0_part_0086)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0088 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0089 : Tree := (.leaf [o23x3225,o23x3045,o23x3209])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0090 : Tree := (.leaf [o23x3225,o23x3045])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0091 : Tree := (.leaf [o23x3188,o23x3045,o23x3209])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0092 : Tree := (.split [o23x3085,
   o23x3190, o23x3257, o23x3193, o23x3194, o23x3258, o23x3197, o23x3229, o23x2972, o23x3259,
   o23x3260, o23x3062, o23x3151] q23x3f0_part_0088 q23x3f0_part_0089 q23x3f0_part_0090
    q23x3f0_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0093 : Tree := (.leaf [o23x3085, o23x3190, o23x3257,
    o23x2972, o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0094 : Tree := (.leaf [o23x3257,o23x3242,o23x3244,o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0095 : Tree := (.leaf [o23x3190,o23x3257,o23x3242,o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0096 : Tree := (.leaf [o23x3085,o23x3190,o23x2972,o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0097 : Tree := (.split [o23x3160, o23x3225, o23x2953,
    o23x3194, o23x3226, o23x3045, o23x3229, o23x3145,
   o23x3261, o23x3209, o23x3151] q23x3f0_part_0093 q23x3f0_part_0094 q23x3f0_part_0095
    q23x3f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0098 : Tree := (.leaf [o23x3190, o23x3193, o23x3258,
    o23x3259, o23x3263])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0099 : Tree := (.leaf [o23x3160,o23x3244,o23x3145,o23x3261])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0100 : Tree := (.leaf [o23x3160,o23x3258,o23x3244,o23x3145])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0101 : Tree := (.leaf
    [o23x3190,o23x3193,o23x3226,o23x3258,o23x3145,o23x3209])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0102 : Tree := (.split [o23x3085, o23x3225, o23x3257,
    o23x3194, o23x3045, o23x3229, o23x3262, o23x3059,
   o23x3062, o23x3151] q23x3f0_part_0098 q23x3f0_part_0099 q23x3f0_part_0100 q23x3f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0105 : Tree := (.leaf [o23x3257])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0106 : Tree := (.leaf [o23x3001,o23x3235])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0107 : Tree := (.split [o23x3085, o23x3225, o23x2953,
    o23x3190, o23x3193, o23x3194, o23x2963, o23x3045,
   o23x3229, o23x3145, o23x2972, o23x3264, o23x3059, o23x3209, o23x3062] q23x3f0_part_0103
    q23x3f0_part_0104 q23x3f0_part_0105 q23x3f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0108 : Tree := (.split [o23x3157, o23x3159, o23x3222,
    o23x3224, o23x3098, o23x3144, o23x3134, o23x3236,
   o23x3002, o23x3189, o23x3004, o23x3211, o23x3054, o23x3012, o23x3246, o23x3196, o23x3247,
   o23x3213, o23x3214, o23x3089, o23x3216, o23x3248, o23x3149, o23x3021, o23x3044, o23x3218,
   o23x3223, o23x2976, o23x3249, o23x3206, o23x3250, o23x3251, o23x3252, o23x3243, o23x3253,
   o23x3254, o23x3240, o23x3121, o23x3232, o23x3255, o23x3256, o23x2997] q23x3f0_part_0092
    q23x3f0_part_0097 q23x3f0_part_0102 q23x3f0_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0109 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0110 : Tree := (.leaf [o23x3157, o23x3271, o23x3192,
    o23x3061])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0111 : Tree := (.leaf
    [o23x3271,o23x3009,o23x3095,o23x3075,o23x3061])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0112 : Tree := (.leaf [o23x3157,o23x3271,o23x3192])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0113 : Tree := (.leaf
    [o23x3038,o23x3009,o23x3074,o23x3272,o23x3048,o23x3061])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0114 : Tree := (.split [o23x2950, o23x3098, o23x2953,
    o23x3088, o23x2957, o23x3105, o23x2960, o23x3054,
   o23x2962, o23x2967, o23x3089, o23x3149, o23x3055, o23x3091, o23x3022, o23x3045, o23x2979,
   o23x3060, o23x3094, o23x2999] q23x3f0_part_0110 q23x3f0_part_0111 q23x3f0_part_0112
    q23x3f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0115 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0116 : Tree := (.leaf [o23x3225,o23x3105,o23x3273,o23x3232])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0117 : Tree := (.leaf [o23x3105,o23x3214,o23x3218])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0118 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0119 : Tree := (.split [o23x3157, o23x3098, o23x3134,
    o23x3271, o23x2953, o23x3088, o23x3190, o23x2957,
   o23x3192, o23x3054, o23x2967, o23x3149, o23x3045, o23x3272] q23x3f0_part_0115 q23x3f0_part_0116
    q23x3f0_part_0117 q23x3f0_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0120 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0121 : Tree := (.split [o23x3001, o23x3235, o23x3224,
    o23x3085, o23x3002, o23x3004, o23x3006, o23x2959,
   o23x3011, o23x3012, o23x3013, o23x3193, o23x2963, o23x2966, o23x3265, o23x3018, o23x3154,
   o23x3090, o23x3041, o23x3042, o23x3021, o23x3245, o23x3056, o23x3266, o23x3205, o23x2986,
   o23x3133, o23x3267, o23x3059, o23x3096, o23x3209, o23x3268, o23x3269, o23x3263, o23x2996,
   o23x2997, o23x3062, o23x3270] q23x3f0_part_0109 q23x3f0_part_0114 q23x3f0_part_0119
    q23x3f0_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0122 : Tree := (.split [o23x3097, o23x3162, o23x3163,
    o23x3084, o23x3003, o23x3164, o23x2956, o23x2958,
   o23x3165, o23x3008, o23x3166, o23x3010, o23x3015, o23x3135, o23x3167, o23x3068, o23x3040,
   o23x3019, o23x2968, o23x3168, o23x3169, o23x3023, o23x3170, o23x2970, o23x3171, o23x3172,
   o23x2971, o23x2973, o23x3153, o23x3173, o23x3174, o23x3175, o23x3176, o23x3177, o23x3178,
   o23x3179, o23x3026, o23x3092, o23x3139, o23x3028, o23x3180, o23x3046, o23x3029, o23x3030,
   o23x3181, o23x3093, o23x3182, o23x2992, o23x3183, o23x3184, o23x3185, o23x3186, o23x3034,
   o23x3187] q23x3f0_part_0066 q23x3f0_part_0087 q23x3f0_part_0108 q23x3f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0123 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0124 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0125 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0126 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0127 : Tree := (.split [o23x3035, o23x2950, o23x3063,
    o23x3038, o23x3274, o23x3009, o23x3052, o23x3275,
   o23x3276, o23x3273, o23x3277, o23x3278, o23x3017, o23x3081, o23x3020, o23x3279, o23x3280,
   o23x3281, o23x3282, o23x3044, o23x3283, o23x3284, o23x3266, o23x3285, o23x3026, o23x3101,
   o23x3286, o23x3287, o23x3180, o23x3288, o23x3047, o23x3289, o23x3290, o23x2993, o23x3291,
   o23x2995, o23x3292] q23x3f0_part_0123 q23x3f0_part_0124 q23x3f0_part_0125 q23x3f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x3f0_part_0128 : Tree := (.split [] q23x3f0_part_0000 q23x3f0_part_0057
    q23x3f0_part_0122 q23x3f0_part_0127)

/-- Generated certificate tree. -/
noncomputable def q23x3f0 : Tree := q23x3f0_part_0128
theorem okq23x3f0 : (covered 23 dirs23 (1, 2, 4) (1, 0, 0) (0, 1, 1) q23x3f0 |||
  (sunMask% [
      "1z28/1z139/1z37/10400008z19/8z33/1z314/8z106/1z97/208800001z11/8z89/2z65/40000",
      "0002z58/1z180/28000020001z26/8z30/2z28/8z149/4064z17/c8z15/488z165/20804000004",
      "02z18/4z37/2004400000422z17/44000000008z162/82012102400000402z15/9024000000000",
      "8z105/4000000001z71/20900000010000004z22/41z16/240000000001z39/1041z23/8z16/4z",
      "382/4z68/4z14/1z80/4z100/48000000026z20/48z14/81z299/48z28/8z409/4z522/2z24/40",
      "02z16/2z20/104z24/8z371/4z43/8z531/108z11/8z54/103z11/5z16/1808z379/2400400002",
      "023z29/1z21/2000100004z197/2400010024z36/80"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
