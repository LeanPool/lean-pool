/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x4f0` for the tripleq17x4face0 case. -/
noncomputable def q17x4f0_part_0000 : Tree := (.leaf [o17x3142])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0001 : Tree := (.leaf [o17x3143,o17x3144])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0002 : Tree := (.leaf [o17x3144])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0003 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0004 : Tree := (.split [o17x3137, o17x3138, o17x3139,
    o17x3140, o17x3141] q17x4f0_part_0000 q17x4f0_part_0001 q17x4f0_part_0002 q17x4f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0005 : Tree := (.leaf [o17x3143,o17x3139,o17x3141])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0006 : Tree := (.leaf [o17x3143,o17x3148])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0007 : Tree := (.leaf [o17x3139,o17x3148])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0008 : Tree := (.leaf [o17x3143,o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0009 : Tree := (.split
    [o17x3146,o17x3137,o17x3144,o17x3140,o17x3147] q17x4f0_part_0005 q17x4f0_part_0006
    q17x4f0_part_0007 q17x4f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0011 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0012 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0014 : Tree := (.split
    [o17x3146,o17x3137,o17x3144,o17x3139,o17x3140,o17x3141] q17x4f0_part_0010 q17x4f0_part_0011
    q17x4f0_part_0012 q17x4f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0015 : Tree := (.leaf [o17x3138,o17x3140,o17x3141])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0016 : Tree := (.leaf [o17x3146,o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0017 : Tree := (.leaf [o17x3146,o17x3140,o17x3141])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0018 : Tree := (.leaf [o17x3138,o17x3152])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0019 : Tree := (.split [o17x3145,o17x3139,o17x3151]
    q17x4f0_part_0015 q17x4f0_part_0016 q17x4f0_part_0017 q17x4f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0020 : Tree := (.split [o17x3103, o17x3104,
    o17x3105, o17x3106, o17x3107, o17x3108, o17x3109, o17x3110, o17x3111, o17x3112, o17x3113,
    o17x3114, o17x3115, o17x3116, o17x3117, o17x3118, o17x3119, o17x3120, o17x3121, o17x3122,
    o17x3123, o17x3124, o17x3125, o17x3126, o17x3127, o17x3128, o17x3129, o17x3130, o17x3131,
    o17x3132, o17x3133, o17x3134, o17x3135, o17x3136] q17x4f0_part_0004 q17x4f0_part_0009
    q17x4f0_part_0014 q17x4f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0021 : Tree := (.leaf [o17x3128, o17x3131])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0022 : Tree := (.leaf [o17x3186,o17x3149,o17x3187,o17x3131])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0023 : Tree := (.leaf [o17x3186,o17x3149,o17x3188])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0024 : Tree := (.leaf [o17x3128,o17x3131])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0025 : Tree := (.split [o17x3104, o17x3181, o17x3182,
    o17x3110, o17x3111, o17x3112,
   o17x3114, o17x3183, o17x3118, o17x3119, o17x3184, o17x3127, o17x3134, o17x3185] q17x4f0_part_0021
    q17x4f0_part_0022 q17x4f0_part_0023 q17x4f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0026 : Tree := (.leaf [o17x3114, o17x3183, o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0027 : Tree := (.leaf [o17x3114,o17x3194])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0028 : Tree := (.leaf [o17x3114,o17x3183,o17x3194])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0029 : Tree := (.leaf [o17x3195,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0030 : Tree := (.split [o17x3104, o17x3189, o17x3186,
    o17x3190, o17x3181, o17x3182, o17x3111, o17x3149,
   o17x3191, o17x3192, o17x3193, o17x3185] q17x4f0_part_0026 q17x4f0_part_0027 q17x4f0_part_0028
    q17x4f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0031 : Tree := (.leaf [o17x3118])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0032 : Tree := (.leaf [o17x3190,o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0033 : Tree := (.leaf [o17x3193,o17x3197])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0034 : Tree := (.leaf [o17x3190])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0035 : Tree := (.split [o17x3104, o17x3146, o17x3186,
    o17x3181, o17x3111, o17x3114, o17x3183, o17x3149,
   o17x3192, o17x3187, o17x3196, o17x3127, o17x3134, o17x3185] q17x4f0_part_0031 q17x4f0_part_0032
    q17x4f0_part_0033 q17x4f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0036 : Tree := (.leaf [o17x3104, o17x3143,
   o17x3138, o17x3181, o17x3182, o17x3111, o17x3112, o17x3183, o17x3129])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0037 : Tree := (.leaf
    [o17x3201,o17x3138,o17x3202,o17x3181,o17x3182,o17x3139,o17x3203,o17x3204,o17x3185])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0038 : Tree := (.leaf
    [o17x3104,o17x3202,o17x3181,o17x3182,o17x3111,o17x3112,o17x3114,o17x3185])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0039 : Tree := (.leaf
    [o17x3143,o17x3138,o17x3202,o17x3108,o17x3205,o17x3139,o17x3206,o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0040 : Tree := (.split [o17x3106, o17x3190, o17x3195,
    o17x3198, o17x3119, o17x3149, o17x3191, o17x3184,
   o17x3196, o17x3199, o17x3127, o17x3200, o17x3193, o17x3131] q17x4f0_part_0036 q17x4f0_part_0037
    q17x4f0_part_0038 q17x4f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0041 : Tree := (.split [o17x3153, o17x3154, o17x3155,
    o17x3137, o17x3156, o17x3113, o17x3157, o17x3158,
   o17x3159, o17x3160, o17x3121, o17x3122, o17x3161, o17x3123, o17x3162, o17x3147, o17x3163,
   o17x3164, o17x3165, o17x3166, o17x3167, o17x3168, o17x3169, o17x3170, o17x3171, o17x3126,
   o17x3172, o17x3173, o17x3174, o17x3132, o17x3175, o17x3176, o17x3177, o17x3178, o17x3179,
   o17x3135, o17x3180] q17x4f0_part_0025 q17x4f0_part_0030 q17x4f0_part_0035 q17x4f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0042 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0046 : Tree := (.split [o17x3103, o17x3150, o17x3109,
   o17x3118, o17x3119, o17x3217, o17x3125, o17x3128, o17x3129] q17x4f0_part_0042 q17x4f0_part_0043
    q17x4f0_part_0044 q17x4f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0047 : Tree := (.leaf [o17x3150,o17x3118,o17x3129])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0048 : Tree := (.leaf [o17x3219,o17x3187,o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0049 : Tree := (.leaf [o17x3219,o17x3150,o17x3118])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0050 : Tree := (.leaf [o17x3118,o17x3169])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0051 : Tree := (.split
    [o17x3157,o17x3218,o17x3119,o17x3160,o17x3170] q17x4f0_part_0047 q17x4f0_part_0048
    q17x4f0_part_0049 q17x4f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0052 : Tree := (.leaf [o17x3222,o17x3119])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0053 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0054 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0055 : Tree := (.leaf [o17x3119,o17x3170,o17x3129])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0056 : Tree := (.split
    [o17x3103,o17x3150,o17x3118,o17x3218,o17x3220,o17x3221] q17x4f0_part_0052 q17x4f0_part_0053
    q17x4f0_part_0054 q17x4f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0057 : Tree := (.leaf [o17x3109,
   o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0058 : Tree := (.leaf [o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0059 : Tree := (.leaf [o17x3109,o17x3160,o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0060 : Tree := (.leaf [o17x3143,o17x3109,o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0061 : Tree := (.split [o17x3105, o17x3144, o17x3118,
    o17x3218, o17x3119, o17x3125, o17x3129] q17x4f0_part_0057 q17x4f0_part_0058 q17x4f0_part_0059
    q17x4f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0062 : Tree := (.split [o17x3104, o17x3153, o17x3146,
    o17x3186, o17x3137, o17x3106, o17x3181, o17x3108,
   o17x3156, o17x3111, o17x3113, o17x3114, o17x3183, o17x3158, o17x3117, o17x3207, o17x3208,
   o17x3209, o17x3149, o17x3120, o17x3210, o17x3122, o17x3188, o17x3211, o17x3123, o17x3162,
   o17x3212, o17x3213, o17x3148, o17x3165, o17x3214, o17x3167, o17x3127, o17x3172, o17x3215,
   o17x3216, o17x3197, o17x3132, o17x3134, o17x3135] q17x4f0_part_0046 q17x4f0_part_0051
    q17x4f0_part_0056 q17x4f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0063 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0064 : Tree := (.leaf [o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0065 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0066 : Tree := (.leaf [o17x3151])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0067 : Tree := (.split [o17x3145, o17x3231, o17x3138,
    o17x3152,
   o17x3109, o17x3139] q17x4f0_part_0063 q17x4f0_part_0064 q17x4f0_part_0065 q17x4f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0068 : Tree := (.leaf [o17x3145, o17x3231, o17x3109])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0069 : Tree := (.leaf [o17x3153,o17x3190,o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0070 : Tree := (.leaf [o17x3153,o17x3137,o17x3112,o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0071 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0072 : Tree := (.split [o17x3155, o17x3138, o17x3113,
    o17x3139, o17x3158, o17x3232, o17x3206, o17x3147,
   o17x3233, o17x3167, o17x3234, o17x3174, o17x3235] q17x4f0_part_0068 q17x4f0_part_0069
    q17x4f0_part_0070 q17x4f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0073 : Tree := (.leaf [o17x3138, o17x3109, o17x3114])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0074 : Tree := (.leaf [o17x3138,o17x3109,o17x3114])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0075 : Tree := (.leaf [o17x3109,o17x3114])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0076 : Tree := (.leaf [o17x3145,o17x3138,o17x3109])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0077 : Tree := (.split [o17x3153, o17x3155, o17x3137,
    o17x3111, o17x3112, o17x3113, o17x3158, o17x3159,
   o17x3147, o17x3165] q17x4f0_part_0073 q17x4f0_part_0074 q17x4f0_part_0075 q17x4f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0082 : Tree := (.split
    [o17x3145,o17x3231,o17x3155,o17x3138,o17x3109,o17x3139,o17x3233] q17x4f0_part_0078
    q17x4f0_part_0079 q17x4f0_part_0080 q17x4f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0083 : Tree := (.split [o17x3104, o17x3154, o17x3143,
    o17x3105, o17x3106, o17x3223, o17x3144, o17x3116,
   o17x3117, o17x3209, o17x3119, o17x3224, o17x3121, o17x3122, o17x3225, o17x3226, o17x3161,
   o17x3123, o17x3164, o17x3124, o17x3214, o17x3184, o17x3169, o17x3171, o17x3126, o17x3199,
   o17x3127, o17x3128, o17x3172, o17x3173, o17x3227, o17x3228, o17x3129, o17x3131, o17x3229,
   o17x3132, o17x3230, o17x3135, o17x3136] q17x4f0_part_0067 q17x4f0_part_0072 q17x4f0_part_0077
    q17x4f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0084 : Tree := (.split [o17x3063, o17x3064, o17x3065,
    o17x3066, o17x3067, o17x3068, o17x3069,
    o17x3070, o17x3071, o17x3072, o17x3073, o17x3074, o17x3075, o17x3076, o17x3077, o17x3078,
    o17x3079, o17x3080, o17x3081, o17x3082, o17x3083, o17x3084, o17x3085, o17x3086, o17x3087,
    o17x3088, o17x3089, o17x3090, o17x3091, o17x3092, o17x3093, o17x3094, o17x3095, o17x3096,
    o17x3097, o17x3098, o17x3099, o17x3100, o17x3101, o17x3102] q17x4f0_part_0020 q17x4f0_part_0041
    q17x4f0_part_0062 q17x4f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0085 : Tree := (.leaf [o17x3186, o17x3087, o17x3166,
    o17x3170, o17x3096, o17x3097])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0086 : Tree := (.leaf [o17x3266,o17x3267,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0087 : Tree := (.leaf [o17x3219,o17x3267,o17x3166,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0088 : Tree := (.leaf
    [o17x3269,o17x3266,o17x3139,o17x3267,o17x3270,o17x3271])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0089 : Tree := (.split [o17x3105, o17x3113, o17x3262,
    o17x3263, o17x3264, o17x3265, o17x3098] q17x4f0_part_0085 q17x4f0_part_0086 q17x4f0_part_0087
    q17x4f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0090 : Tree := (.leaf
    [o17x3272,o17x3273,o17x3190,o17x3267,o17x3274,o17x3265,o17x3275,o17x3276])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0091 : Tree := (.leaf [o17x3280,
   o17x3208])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0092 : Tree := (.leaf [o17x3281,o17x3282])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0093 : Tree := (.leaf [o17x3281])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0094 : Tree := (.leaf [o17x3208,o17x3283,o17x3284])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0095 : Tree := (.split [o17x3219, o17x3277, o17x3278,
    o17x3267, o17x3279, o17x3085, o17x3268] q17x4f0_part_0091 q17x4f0_part_0092 q17x4f0_part_0093
    q17x4f0_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0096 : Tree := (.leaf [o17x3113, o17x3139, o17x3263])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0097 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0098 : Tree := (.leaf [o17x3263,o17x3275,o17x3289])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0099 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0100 : Tree := (.split [o17x3269, o17x3285, o17x3105,
    o17x3190, o17x3286, o17x3287, o17x3266, o17x3267,
   o17x3264, o17x3288, o17x3282] q17x4f0_part_0096 q17x4f0_part_0097 q17x4f0_part_0098
    q17x4f0_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0101 : Tree := (.split [o17x3153, o17x3258, o17x3154,
    o17x3155, o17x3137, o17x3181, o17x3067, o17x3070,
   o17x3159, o17x3149, o17x3160, o17x3078, o17x3121, o17x3259, o17x3161, o17x3123, o17x3089,
   o17x3165, o17x3167, o17x3171, o17x3196, o17x3172, o17x3260, o17x3174, o17x3261, o17x3132]
    q17x4f0_part_0089 q17x4f0_part_0090 q17x4f0_part_0095 q17x4f0_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0102 : Tree := (.leaf [o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0103 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0104 : Tree := (.leaf [o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0105 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0106 : Tree := (.split [o17x3272, o17x3273, o17x3290,
    o17x3291, o17x3285, o17x3155, o17x3292, o17x3137,
   o17x3293, o17x3294, o17x3295, o17x3287, o17x3267, o17x3274, o17x3296, o17x3275, o17x3211,
   o17x3297, o17x3298, o17x3233, o17x3299, o17x3300] q17x4f0_part_0102 q17x4f0_part_0103
    q17x4f0_part_0104 q17x4f0_part_0105)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0107 : Tree := (.leaf [o17x3146, o17x3310])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0108 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0109 : Tree := (.leaf [o17x3146,o17x3311])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0110 : Tree := (.leaf [o17x3282])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0111 : Tree := (.split [o17x3219, o17x3186, o17x3111,
    o17x3277,
   o17x3208, o17x3161, o17x3085, o17x3167, o17x3309] q17x4f0_part_0107 q17x4f0_part_0108
    q17x4f0_part_0109 q17x4f0_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0112 : Tree := (.leaf
    [o17x3272,o17x3273,o17x3291,o17x3111,o17x3277,o17x3267,o17x3297])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0113 : Tree := (.leaf
    [o17x3219,o17x3146,o17x3186,o17x3311,o17x3312,o17x3111,o17x3310])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0114 : Tree := (.leaf
    [o17x3272,o17x3273,o17x3291,o17x3267,o17x3274,o17x3296,o17x3297])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0115 : Tree := (.split [o17x3153, o17x3281, o17x3258,
    o17x3154, o17x3155, o17x3137, o17x3181, o17x3295,
   o17x3070, o17x3278, o17x3149, o17x3160, o17x3265, o17x3211, o17x3302, o17x3279, o17x3298,
   o17x3303, o17x3165, o17x3196, o17x3268, o17x3299, o17x3304, o17x3174, o17x3305, o17x3289,
   o17x3306, o17x3307, o17x3261, o17x3308] q17x4f0_part_0111 q17x4f0_part_0112 q17x4f0_part_0113
    q17x4f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0116 : Tree := (.leaf [o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0117 : Tree := (.leaf [o17x3211])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0118 : Tree := (.leaf [o17x3211])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0119 : Tree := (.leaf [o17x3211])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0121 : Tree := (.split [] q17x4f0_part_0117 q17x4f0_part_0118
    q17x4f0_part_0119 q17x4f0_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0122 : Tree := (.leaf [o17x3211])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0123 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0125 : Tree := (.leaf [o17x3211])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0126 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0127 : Tree := (.split [] q17x4f0_part_0123 q17x4f0_part_0124
    q17x4f0_part_0125 q17x4f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0128 : Tree := (.split [o17x3269, o17x3272, o17x3273,
    o17x3190, o17x3286, o17x3295, o17x3144, o17x3267,
   o17x3121, o17x3296, o17x3233, o17x3299, o17x3174, o17x3300] q17x4f0_part_0116 q17x4f0_part_0121
    q17x4f0_part_0122 q17x4f0_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0129 : Tree := (.split [o17x3236, o17x3237, o17x3189,
    o17x3238, o17x3239, o17x3202, o17x3107, o17x3108,
   o17x3240, o17x3069, o17x3241, o17x3110, o17x3242, o17x3243, o17x3244, o17x3203, o17x3245,
   o17x3206, o17x3246, o17x3247, o17x3248, o17x3249, o17x3194, o17x3192, o17x3187, o17x3250,
   o17x3251, o17x3252, o17x3253, o17x3254, o17x3193, o17x3255, o17x3177, o17x3256, o17x3257]
    q17x4f0_part_0101 q17x4f0_part_0106 q17x4f0_part_0115 q17x4f0_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0131 : Tree := (.leaf [o17x3329])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0132 : Tree := (.leaf [o17x3329])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0133 : Tree := (.leaf [o17x3329])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0134 : Tree := (.split [o17x3150, o17x3281,
   o17x3325, o17x3326, o17x3327, o17x3127, o17x3328, o17x3197, o17x3135] q17x4f0_part_0130
    q17x4f0_part_0131 q17x4f0_part_0132 q17x4f0_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0135 : Tree := (.leaf [o17x3127, o17x3102])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0136 : Tree := (.leaf [o17x3334,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0137 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0138 : Tree := (.leaf [o17x3241,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0139 : Tree := (.split [o17x3325, o17x3330, o17x3243,
    o17x3331, o17x3329, o17x3332, o17x3333, o17x3187,
   o17x3261] q17x4f0_part_0135 q17x4f0_part_0136 q17x4f0_part_0137 q17x4f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0140 : Tree := (.leaf [o17x3334,o17x3326])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0141 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0142 : Tree := (.leaf [o17x3334,o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0143 : Tree := (.leaf [o17x3334,o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0144 : Tree := (.split
    [o17x3150,o17x3281,o17x3325,o17x3331,o17x3329,o17x3327] q17x4f0_part_0140 q17x4f0_part_0141
    q17x4f0_part_0142 q17x4f0_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0145 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0146 : Tree := (.leaf [o17x3325])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0147 : Tree := (.leaf [o17x3281])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0148 : Tree := (.leaf [o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0149 : Tree := (.split [o17x3150, o17x3209, o17x3329,
    o17x3087, o17x3327, o17x3089, o17x3127, o17x3197,
   o17x3135] q17x4f0_part_0145 q17x4f0_part_0146 q17x4f0_part_0147 q17x4f0_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0150 : Tree := (.split [o17x3219, o17x3065, o17x3066,
    o17x3146, o17x3186, o17x3137,
   o17x3312, o17x3156, o17x3113, o17x3114, o17x3320, o17x3183, o17x3205, o17x3158, o17x3071,
   o17x3207, o17x3076, o17x3080, o17x3188, o17x3321, o17x3081, o17x3322, o17x3088, o17x3165,
   o17x3167, o17x3323, o17x3172, o17x3324, o17x3216, o17x3132] q17x4f0_part_0134 q17x4f0_part_0139
    q17x4f0_part_0144 q17x4f0_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0151 : Tree := (.leaf [o17x3334, o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0152 : Tree := (.leaf [o17x3334,o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0153 : Tree := (.leaf [o17x3334,o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0154 : Tree := (.leaf [o17x3334,o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0155 : Tree := (.split [o17x3320, o17x3205, o17x3158,
   o17x3340, o17x3132] q17x4f0_part_0151 q17x4f0_part_0152 q17x4f0_part_0153 q17x4f0_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0157 : Tree := (.leaf [o17x3304])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0158 : Tree := (.leaf [o17x3342])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0159 : Tree := (.leaf [o17x3304])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0160 : Tree := (.split [o17x3334,o17x3258,o17x3320,o17x3310]
    q17x4f0_part_0156 q17x4f0_part_0157 q17x4f0_part_0158 q17x4f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0161 : Tree := (.leaf
    [o17x3334,o17x3258,o17x3320,o17x3310,o17x3328])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0163 : Tree := (.leaf [o17x3304])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0165 : Tree := (.leaf [o17x3304])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0166 : Tree := (.split [o17x3258,o17x3158,o17x3278]
    q17x4f0_part_0162 q17x4f0_part_0163 q17x4f0_part_0164 q17x4f0_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0167 : Tree := (.split [o17x3219, o17x3281, o17x3154,
    o17x3146, o17x3155, o17x3186, o17x3137, o17x3238,
   o17x3311, o17x3312, o17x3241, o17x3295, o17x3330, o17x3277, o17x3335, o17x3243, o17x3160,
   o17x3245, o17x3331, o17x3188, o17x3336, o17x3337, o17x3338, o17x3194, o17x3339, o17x3187,
   o17x3299, o17x3228, o17x3193, o17x3261, o17x3257] q17x4f0_part_0155 q17x4f0_part_0160
    q17x4f0_part_0161 q17x4f0_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0172 : Tree := (.split [o17x3281] q17x4f0_part_0168
    q17x4f0_part_0169 q17x4f0_part_0170 q17x4f0_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0173 : Tree := (.leaf [o17x3281,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0175 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0178 : Tree := (.split [o17x3281] q17x4f0_part_0174
    q17x4f0_part_0175 q17x4f0_part_0176 q17x4f0_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0179 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0180 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0181 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0182 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0183 : Tree := (.split [o17x3281] q17x4f0_part_0179
    q17x4f0_part_0180 q17x4f0_part_0181 q17x4f0_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0184 : Tree := (.split [o17x3219, o17x3334, o17x3341,
    o17x3154, o17x3146, o17x3186, o17x3238, o17x3325,
   o17x3343, o17x3312, o17x3156, o17x3113, o17x3114, o17x3320, o17x3183, o17x3205, o17x3330,
   o17x3277, o17x3335, o17x3243, o17x3224, o17x3331, o17x3080, o17x3329, o17x3336, o17x3337,
   o17x3333, o17x3340, o17x3165, o17x3261] q17x4f0_part_0172 q17x4f0_part_0173 q17x4f0_part_0178
    q17x4f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0185 : Tree := (.leaf [o17x3166, o17x3127, o17x3197,
    o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0186 : Tree := (.leaf [o17x3331,o17x3194,o17x3166])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0187 : Tree := (.leaf [o17x3331,o17x3329,o17x3127,o17x3197])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0188 : Tree := (.leaf [o17x3194,o17x3166,o17x3127,o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0189 : Tree := (.split [o17x3219, o17x3065, o17x3066,
    o17x3146, o17x3067, o17x3156, o17x3183, o17x3205, o17x3157,
   o17x3087, o17x3327] q17x4f0_part_0185 q17x4f0_part_0186 q17x4f0_part_0187 q17x4f0_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0190 : Tree := (.leaf [o17x3156, o17x3114, o17x3205,
    o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0191 : Tree := (.leaf
    [o17x3240,o17x3205,o17x3278,o17x3267,o17x3121,o17x3332,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0192 : Tree := (.leaf
    [o17x3311,o17x3156,o17x3330,o17x3278,o17x3332])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0193 : Tree := (.leaf
    [o17x3240,o17x3121,o17x3259,o17x3166,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0194 : Tree := (.split [o17x3219, o17x3258, o17x3189,
    o17x3146, o17x3312, o17x3241, o17x3183, o17x3277,
   o17x3331, o17x3194, o17x3261] q17x4f0_part_0190 q17x4f0_part_0191 q17x4f0_part_0192
    q17x4f0_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0195 : Tree := (.leaf [o17x3065,
   o17x3325])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0196 : Tree := (.leaf [o17x3258,o17x3311])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0197 : Tree := (.leaf [o17x3065,o17x3325,o17x3311])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0198 : Tree := (.leaf [o17x3065,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0199 : Tree := (.split [o17x3219, o17x3066, o17x3146,
    o17x3312, o17x3156, o17x3241, o17x3114, o17x3320,
   o17x3183, o17x3205, o17x3330, o17x3331, o17x3329, o17x3332, o17x3261] q17x4f0_part_0195
    q17x4f0_part_0196 q17x4f0_part_0197 q17x4f0_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0200 : Tree := (.leaf [o17x3219, o17x3065, o17x3146,
    o17x3183, o17x3205, o17x3087])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0201 : Tree := (.leaf [o17x3219,o17x3258,o17x3183,o17x3262])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0202 : Tree := (.leaf
    [o17x3219,o17x3065,o17x3146,o17x3183,o17x3205])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0203 : Tree := (.leaf
    [o17x3345,o17x3066,o17x3182,o17x3183,o17x3087,o17x3170,o17x3096])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0204 : Tree := (.split [o17x3189, o17x3067, o17x3156,
    o17x3241, o17x3157, o17x3263, o17x3244, o17x3121,
   o17x3259, o17x3194, o17x3166, o17x3344, o17x3261, o17x3177, o17x3135, o17x3101] q17x4f0_part_0200
    q17x4f0_part_0201 q17x4f0_part_0202 q17x4f0_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0205 : Tree := (.split [o17x3154, o17x3155, o17x3186,
    o17x3137, o17x3280, o17x3113, o17x3158, o17x3071,
   o17x3243, o17x3075, o17x3160, o17x3245, o17x3188, o17x3081, o17x3088, o17x3165, o17x3167,
   o17x3192, o17x3187, o17x3196, o17x3172, o17x3252, o17x3193, o17x3132, o17x3098] q17x4f0_part_0189
    q17x4f0_part_0194 q17x4f0_part_0199 q17x4f0_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0206 : Tree := (.split [o17x3104, o17x3063, o17x3153,
    o17x3107, o17x3181, o17x3108, o17x3110, o17x3070,
   o17x3111, o17x3218, o17x3159, o17x3208, o17x3313, o17x3314, o17x3073, o17x3149, o17x3315,
   o17x3265, o17x3225, o17x3161, o17x3302, o17x3162, o17x3213, o17x3148, o17x3085, o17x3298,
   o17x3164, o17x3316, o17x3090, o17x3317, o17x3309, o17x3318, o17x3319, o17x3174, o17x3289,
   o17x3180, o17x3185] q17x4f0_part_0150 q17x4f0_part_0167 q17x4f0_part_0184 q17x4f0_part_0205)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0207 : Tree := (.leaf [o17x3103, o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0208 : Tree := (.leaf [o17x3103,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0209 : Tree := (.leaf [o17x3104,o17x3231])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0210 : Tree := (.leaf [o17x3103,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0211 : Tree := (.split [o17x3145, o17x3117, o17x3100]
    q17x4f0_part_0207 q17x4f0_part_0208 q17x4f0_part_0209 q17x4f0_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0212 : Tree := (.leaf [o17x3145,o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0213 : Tree := (.leaf [o17x3202,o17x3158])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0214 : Tree := (.leaf [o17x3202,o17x3158])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0215 : Tree := (.leaf [o17x3145,o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0216 : Tree := (.split
    [o17x3236,o17x3190,o17x3287,o17x3357,o17x3358,o17x3255] q17x4f0_part_0212 q17x4f0_part_0213
    q17x4f0_part_0214 q17x4f0_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0217 : Tree := (.leaf [o17x3145,o17x3064,o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0218 : Tree := (.leaf
    [o17x3201,o17x3202,o17x3358,o17x3360,o17x3255])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0219 : Tree := (.leaf [o17x3064,o17x3201,o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0220 : Tree := (.leaf [o17x3145,o17x3236,o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0221 : Tree := (.split [o17x3190,o17x3158,o17x3100,o17x3359]
    q17x4f0_part_0217 q17x4f0_part_0218 q17x4f0_part_0219 q17x4f0_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0222 : Tree := (.leaf [o17x3145,o17x3103,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0223 : Tree := (.split [o17x3269, o17x3063, o17x3345,
    o17x3143, o17x3138, o17x3295, o17x3070,
   o17x3205, o17x3266, o17x3139, o17x3262, o17x3263, o17x3349, o17x3072, o17x3350, o17x3074,
   o17x3077, o17x3122, o17x3225, o17x3206, o17x3351, o17x3352, o17x3353, o17x3087, o17x3164,
   o17x3354, o17x3355, o17x3356, o17x3132, o17x3136] q17x4f0_part_0211 q17x4f0_part_0216
    q17x4f0_part_0221 q17x4f0_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0224 : Tree := (.leaf [o17x3345])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0225 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0226 : Tree := (.leaf [o17x3345,o17x3267])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0227 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0228 : Tree := (.split [o17x3138, o17x3164] q17x4f0_part_0224
    q17x4f0_part_0225 q17x4f0_part_0226 q17x4f0_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0229 : Tree := (.leaf [o17x3272,o17x3273,o17x3299])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0230 : Tree := (.leaf [o17x3164])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0231 : Tree := (.leaf [o17x3299])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0232 : Tree := (.leaf [o17x3164])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0233 : Tree := (.leaf [o17x3164])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0234 : Tree := (.split [o17x3272,o17x3273] q17x4f0_part_0230
    q17x4f0_part_0231 q17x4f0_part_0232 q17x4f0_part_0233)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0235 : Tree := (.leaf [o17x3368])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0236 : Tree := (.leaf [o17x3368])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0237 : Tree := (.leaf [o17x3164])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0238 : Tree := (.leaf [o17x3368])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0239 : Tree := (.split [o17x3272,o17x3273] q17x4f0_part_0235
    q17x4f0_part_0236 q17x4f0_part_0237 q17x4f0_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0240 : Tree := (.split [o17x3269, o17x3236, o17x3063,
    o17x3189, o17x3285, o17x3202, o17x3190, o17x3295,
   o17x3287, o17x3266, o17x3357, o17x3139, o17x3361, o17x3362, o17x3349, o17x3363, o17x3264,
   o17x3225, o17x3206, o17x3351, o17x3300, o17x3307, o17x3364, o17x3365, o17x3366, o17x3367]
    q17x4f0_part_0228 q17x4f0_part_0229 q17x4f0_part_0234 q17x4f0_part_0239)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0241 : Tree := (.leaf [o17x3064, o17x3143, o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0242 : Tree := (.leaf [o17x3064,o17x3189,o17x3266,o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0243 : Tree := (.leaf [o17x3064,o17x3189,o17x3203,o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0244 : Tree := (.leaf
    [o17x3143,o17x3266,o17x3358,o17x3360,o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0245 : Tree := (.split [o17x3153, o17x3345, o17x3138,
    o17x3139, o17x3122, o17x3136] q17x4f0_part_0241 q17x4f0_part_0242 q17x4f0_part_0243
    q17x4f0_part_0244)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0246 : Tree := (.leaf [o17x3345])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0247 : Tree := (.leaf [o17x3267])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0248 : Tree := (.leaf [o17x3267])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0249 : Tree := (.leaf [o17x3267,o17x3366])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0250 : Tree := (.split [o17x3236, o17x3153, o17x3189,
    o17x3285, o17x3241, o17x3287, o17x3266, o17x3139,
   o17x3243, o17x3188] q17x4f0_part_0246 q17x4f0_part_0247 q17x4f0_part_0248 q17x4f0_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0251 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0252 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0253 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0254 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0255 : Tree := (.split [o17x3064, o17x3153, o17x3345,
    o17x3189, o17x3243, o17x3203, o17x3206, o17x3256,
   o17x3180] q17x4f0_part_0251 q17x4f0_part_0252 q17x4f0_part_0253 q17x4f0_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0256 : Tree := (.leaf [o17x3143])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0257 : Tree := (.leaf [o17x3153,o17x3366])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0258 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0259 : Tree := (.leaf [o17x3361,o17x3366])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0260 : Tree := (.split [o17x3236, o17x3345, o17x3189,
    o17x3285, o17x3138, o17x3287, o17x3266, o17x3139,
   o17x3349, o17x3206] q17x4f0_part_0256 q17x4f0_part_0257 q17x4f0_part_0258 q17x4f0_part_0259)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0261 : Tree := (.split [o17x3269, o17x3063, o17x3201,
    o17x3202, o17x3190, o17x3070, o17x3158, o17x3262,
   o17x3159, o17x3263, o17x3074, o17x3264, o17x3259, o17x3225, o17x3351, o17x3352, o17x3353,
   o17x3164, o17x3172, o17x3251, o17x3094, o17x3095, o17x3132, o17x3255, o17x3096, o17x3369,
   o17x3370, o17x3367] q17x4f0_part_0245 q17x4f0_part_0250 q17x4f0_part_0255 q17x4f0_part_0260)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0262 : Tree := (.leaf [o17x3375, o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0263 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0264 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0265 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0266 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0267 : Tree := (.split [o17x3285,o17x3202,o17x3376,o17x3225]
    q17x4f0_part_0263 q17x4f0_part_0264 q17x4f0_part_0265 q17x4f0_part_0266)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0268 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0269 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0271 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0272 : Tree := (.split [o17x3103,o17x3356] q17x4f0_part_0268
    q17x4f0_part_0269 q17x4f0_part_0270 q17x4f0_part_0271)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0273 : Tree := (.leaf [o17x3375,o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0274 : Tree := (.split [o17x3269, o17x3236, o17x3063,
    o17x3345, o17x3371, o17x3138, o17x3190, o17x3295,
   o17x3287, o17x3266, o17x3357, o17x3139, o17x3349, o17x3372, o17x3350, o17x3206, o17x3351,
   o17x3087, o17x3164, o17x3354, o17x3373, o17x3374, o17x3307, o17x3197, o17x3255, o17x3366]
    q17x4f0_part_0262 q17x4f0_part_0267 q17x4f0_part_0272 q17x4f0_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0275 : Tree := (.split [o17x3154, o17x3155, o17x3105,
    o17x3106, o17x3223, o17x3239, o17x3195, o17x3286,
   o17x3198, o17x3073, o17x3149, o17x3160, o17x3346, o17x3121, o17x3245, o17x3161, o17x3123,
   o17x3347, o17x3233, o17x3191, o17x3284, o17x3167, o17x3092, o17x3171, o17x3126, o17x3196,
   o17x3173, o17x3234, o17x3174, o17x3348, o17x3254, o17x3193, o17x3271, o17x3177, o17x3178,
   o17x3135] q17x4f0_part_0223 q17x4f0_part_0240 q17x4f0_part_0261 q17x4f0_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x4f0_part_0276 : Tree := (.split [] q17x4f0_part_0084 q17x4f0_part_0129
    q17x4f0_part_0206 q17x4f0_part_0275)

/-- Generated certificate tree. -/
noncomputable def q17x4f0 : Tree := q17x4f0_part_0276
theorem okq17x4f0 : (covered 17 dirs17 (2, 1, 4) (1, 0, 0) (0, 1, 1) q17x4f0 |||
  (sunMask% [
      "4z13/8808z51/22z22/2000022z398/1z93/8z145/8z36/24z12/4z272/20az22/200001z54/1z",
      "161/181000010204z49/4z307/8z26/2z76/80000000405z18/8000000004z200/84z26/100000",
      "000042z17/80000000008z44/420004z32/2208441z12/4z11/1z24/401004z16/c01z13/2108z",
      "10/4z24/4z27/1042000000042z10/1z28/1z33/210842000000004z17/1z114/2z45/84z10/2z",
      "199/8020004z13/84000000008z35/28z38/20000000010000008z12/2z17/81z18/2z175/42z2",
      "3/4z11/481z111/8z29/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
