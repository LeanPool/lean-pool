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


/-- Subdivision tree `q23x3f5` for the tripleq23x3face5 case. -/
noncomputable def q23x3f5Part0000 : Tree := (.leaf [o23x3085, o23x3258,
    o23x3262, o23x3062])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0001 : Tree := (.leaf [o23x2957,o23x3242,o23x3262,o23x3059])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0002 : Tree := (.leaf
    [o23x3258,o23x3242,o23x3637,o23x3262,o23x3062])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0003 : Tree := (.leaf [o23x3258,o23x3242,o23x3637])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0004 : Tree := (.split [o23x2956,
    o23x3015, o23x3247, o23x3145, o23x3206, o23x3261, o23x3185] q23x3f5Part0000 q23x3f5Part0001
    q23x3f5Part0002 q23x3f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0006 : Tree := (.leaf [o23x2953,o23x3209])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0007 : Tree := (.leaf [o23x3637])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0009 : Tree := (.split
    [o23x2956,o23x2957,o23x3015,o23x3557,o23x3242,o23x3148,o23x3261,o23x3185] q23x3f5Part0005
    q23x3f5Part0006 q23x3f5Part0007 q23x3f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0010 : Tree := (.leaf [o23x3188,
   o23x2956, o23x3639, o23x3206])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0011 : Tree := (.leaf [o23x2956,o23x3247,o23x3242])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0012 : Tree := (.leaf [o23x3188,o23x3639])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0013 : Tree := (.leaf [o23x3188,o23x3639,o23x3242])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0014 : Tree := (.split [o23x3341, o23x3258, o23x3637,
    o23x3148, o23x3200, o23x3260, o23x3062] q23x3f5Part0010 q23x3f5Part0011 q23x3f5Part0012
    q23x3f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0015 : Tree := (.leaf [o23x2957, o23x3015])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0016 : Tree := (.leaf [o23x2957,o23x3015])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0017 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0018 : Tree := (.leaf [o23x2957,o23x3015])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0019 : Tree := (.split [o23x2956, o23x3341, o23x3242,
    o23x3637, o23x2967, o23x3148, o23x3261, o23x3185] q23x3f5Part0015 q23x3f5Part0016
    q23x3f5Part0017 q23x3f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0020 : Tree := (.split [o23x3157, o23x3222, o23x3224,
    o23x3162, o23x3163, o23x3098,
    o23x3134, o23x3084, o23x3236, o23x3002, o23x3189, o23x3004, o23x2954, o23x2955, o23x2958,
    o23x3257, o23x3709, o23x3194, o23x3226, o23x3135, o23x3167, o23x3068, o23x3241, o23x3214,
    o23x3216, o23x3149, o23x3536, o23x3638, o23x3635, o23x3218, o23x2976, o23x3231, o23x3250,
    o23x3251, o23x3252, o23x3092, o23x3253, o23x3254, o23x3232, o23x2997] q23x3f5Part0004
    q23x3f5Part0009 q23x3f5Part0014 q23x3f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0021 : Tree := (.leaf [o23x2953, o23x3257])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0022 : Tree := (.leaf [o23x2953])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0023 : Tree := (.leaf [o23x2953,o23x3257])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0024 : Tree := (.leaf [o23x2953])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0025 : Tree := (.split [o23x3224, o23x3236, o23x3189,
    o23x3004, o23x3194, o23x3214, o23x3254] q23x3f5Part0021 q23x3f5Part0022 q23x3f5Part0023
    q23x3f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0026 : Tree := (.leaf [o23x3236, o23x2964, o23x3214])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0027 : Tree := (.leaf [o23x3103,o23x2962,o23x2994])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0028 : Tree := (.leaf [o23x3236,o23x2964,o23x3214,o23x3909])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0029 : Tree := (.leaf [o23x3103,o23x3338,o23x2962])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0030 : Tree := (.split [o23x3224, o23x3099, o23x2953,
    o23x3164, o23x3637, o23x2972, o23x2986, o23x2989] q23x3f5Part0026 q23x3f5Part0027
    q23x3f5Part0028 q23x3f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0031 : Tree := (.leaf [o23x3341])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0032 : Tree := (.leaf [o23x2953])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0033 : Tree := (.leaf [o23x3341])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0034 : Tree := (.leaf [o23x3336,o23x3341])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0035 : Tree := (.split [o23x3224, o23x3236, o23x3189,
    o23x3004, o23x3257, o23x3194, o23x3637, o23x3214,
   o23x3254] q23x3f5Part0031 q23x3f5Part0032 q23x3f5Part0033 q23x3f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0036 : Tree := (.leaf [o23x3224, o23x2953])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0037 : Tree := (.leaf [o23x3128,o23x3103,o23x2953,o23x3023])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0038 : Tree := (.leaf
    [o23x3128,o23x3219,o23x2953,o23x3355,o23x3910])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0039 : Tree := (.leaf
    [o23x3128,o23x3103,o23x3219,o23x2953,o23x3355])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0040 : Tree := (.split [o23x3134, o23x3338, o23x3706,
    o23x3008, o23x3194, o23x3637, o23x3214, o23x3909,
   o23x2972, o23x2977] q23x3f5Part0036 q23x3f5Part0037 q23x3f5Part0038 q23x3f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0041 : Tree := (.split [o23x3157, o23x3222, o23x3162,
    o23x3163, o23x3237, o23x3098, o23x3084, o23x3002,
   o23x3122, o23x3006, o23x2956, o23x2957, o23x3012, o23x3095, o23x3015, o23x3226, o23x3135,
   o23x3167, o23x3131, o23x3109, o23x3068, o23x3242, o23x2967, o23x3148, o23x3149, o23x3170,
   o23x2971, o23x3136, o23x3906, o23x3231, o23x3907, o23x3908, o23x3092, o23x3261, o23x3180,
   o23x3150] q23x3f5Part0025 q23x3f5Part0030 q23x3f5Part0035 q23x3f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0042 : Tree := (.leaf [o23x2958, o23x3200, o23x3634,
   o23x3596])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0043 : Tree := (.leaf [o23x3222,o23x3242])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0044 : Tree := (.leaf
    [o23x3336,o23x3605,o23x3200,o23x3634,o23x3596])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0045 : Tree := (.leaf [o23x3336,o23x3634])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0046 : Tree := (.split [o23x3002, o23x3005, o23x3258,
    o23x3218] q23x3f5Part0042 q23x3f5Part0043 q23x3f5Part0044 q23x3f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0048 : Tree := (.leaf [o23x2957])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0050 : Tree := (.leaf [o23x3237])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0051 : Tree := (.split [o23x3222,o23x3336,o23x3109,o23x3218]
    q23x3f5Part0047 q23x3f5Part0048 q23x3f5Part0049 q23x3f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0052 : Tree := (.leaf [o23x3200])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0056 : Tree := (.split
    [o23x3336,o23x3605,o23x3564,o23x3634,o23x3659,o23x3596] q23x3f5Part0052 q23x3f5Part0053
    q23x3f5Part0054 q23x3f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0057 : Tree := (.leaf [o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0058 : Tree := (.leaf [o23x3128,o23x3222,o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0059 : Tree := (.leaf [o23x3128,o23x3659])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0060 : Tree := (.leaf [o23x3128,o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0061 : Tree := (.split [o23x3336,o23x3655,o23x3605,o23x3911]
    q23x3f5Part0057 q23x3f5Part0058 q23x3f5Part0059 q23x3f5Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0062 : Tree := (.split [o23x3188, o23x3157, o23x3163,
    o23x3134, o23x3236, o23x3219, o23x3189, o23x3004,
   o23x2954, o23x2955, o23x3639, o23x3341, o23x3167, o23x3068, o23x3241, o23x3265, o23x3621,
   o23x3637, o23x3214, o23x3148, o23x3216, o23x3622, o23x3149, o23x3645, o23x3638, o23x3355,
   o23x3642, o23x3640, o23x3204, o23x3250, o23x3251, o23x3626, o23x3232, o23x2997, o23x3062]
    q23x3f5Part0046 q23x3f5Part0051 q23x3f5Part0056 q23x3f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0063 : Tree := (.leaf [o23x3224, o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0064 : Tree := (.leaf
    [o23x3128,o23x3189,o23x3706,o23x3015,o23x3180])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0065 : Tree := (.leaf [o23x3188,o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0066 : Tree := (.leaf [o23x3128,o23x3706,o23x3180,o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0067 : Tree := (.split [o23x3157, o23x3162, o23x3163,
    o23x3084, o23x3236, o23x3004, o23x3006,
   o23x2957, o23x3341, o23x3135, o23x3068, o23x3536, o23x3906, o23x3250, o23x3907, o23x3916,
   o23x3092, o23x3253, o23x3254, o23x3910, o23x2997] q23x3f5Part0063 q23x3f5Part0064
    q23x3f5Part0065 q23x3f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0069 : Tree := (.leaf [o23x3103])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0070 : Tree := (.leaf [o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0071 : Tree := (.leaf [o23x3103])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0072 : Tree := (.split [o23x3128, o23x3157, o23x3332,
    o23x3162, o23x3084, o23x3122, o23x3006, o23x3706,
   o23x3012, o23x3015, o23x3135, o23x2971, o23x3908, o23x3092, o23x3254, o23x3180, o23x3910]
    q23x3f5Part0068 q23x3f5Part0069 q23x3f5Part0070 q23x3f5Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0073 : Tree := (.leaf [o23x3412,o23x3188,o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0074 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0075 : Tree := (.leaf [o23x2955,o23x3917])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0076 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0077 : Tree := (.leaf [o23x3440])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0078 : Tree := (.split [o23x3412, o23x3128, o23x3332,
    o23x3006, o23x2957, o23x3706, o23x2977, o23x3910] q23x3f5Part0074 q23x3f5Part0075
    q23x3f5Part0076 q23x3f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0079 : Tree := (.split [o23x3222, o23x3237, o23x3098,
    o23x3134, o23x3336, o23x3219, o23x3413, o23x3338,
   o23x3639, o23x3095, o23x3226, o23x3167, o23x3109, o23x3241, o23x3637, o23x3214, o23x3148,
   o23x3149, o23x3647, o23x3912, o23x3909, o23x3911, o23x3638, o23x3355, o23x3136, o23x3913,
   o23x3231, o23x3177, o23x3373, o23x3261, o23x3453, o23x3666, o23x3730, o23x3914, o23x3718,
   o23x3915] q23x3f5Part0067 q23x3f5Part0072 q23x3f5Part0073 q23x3f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0080 : Tree := (.split [o23x3159, o23x3160, o23x3437,
    o23x3155, o23x3144, o23x3225, o23x3238,
    o23x3127, o23x3065, o23x3165, o23x3563, o23x3010, o23x3106, o23x3108, o23x3246, o23x3040,
    o23x3227, o23x3069, o23x3244, o23x3019, o23x3072, o23x3021, o23x3045, o23x2970, o23x3641,
    o23x3223, o23x3229, o23x3897, o23x3898, o23x3899, o23x3900, o23x3175, o23x3901, o23x3902,
    o23x3732, o23x3420, o23x3903, o23x3133, o23x3904, o23x3905, o23x3240, o23x3121, o23x3233,
    o23x3256, o23x3151] q23x3f5Part0020 q23x3f5Part0041 q23x3f5Part0062 q23x3f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0081 : Tree := (.leaf [o23x3001, o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0082 : Tree := (.leaf [o23x3050,o23x3009,o23x3112,o23x3047])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0083 : Tree := (.leaf [o23x3128,o23x3149,o23x3732])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0084 : Tree := (.leaf
    [o23x3128,o23x3050,o23x3112,o23x3732,o23x3047])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0085 : Tree := (.split [o23x3157, o23x3159, o23x3332,
    o23x3162, o23x3160, o23x3163, o23x3010, o23x3018,
   o23x2970, o23x2986, o23x3150, o23x2994] q23x3f5Part0081 q23x3f5Part0082 q23x3f5Part0083
    q23x3f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0086 : Tree := (.leaf [o23x3150])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0088 : Tree := (.leaf [o23x3732,o23x3150])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0090 : Tree := (.split [o23x3128, o23x2950, o23x3050,
    o23x3018, o23x3112, o23x2970, o23x2986, o23x3047] q23x3f5Part0086 q23x3f5Part0087
    q23x3f5Part0088 q23x3f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0091 : Tree := (.leaf [o23x3162, o23x2970, o23x2986])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0092 : Tree := (.leaf [o23x3793,o23x3162])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0093 : Tree := (.leaf [o23x3793,o23x3162])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0094 : Tree := (.leaf [o23x3793,o23x3219])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0095 : Tree := (.split [o23x3128, o23x3159, o23x3332,
    o23x3149, o23x3112, o23x3092, o23x3732, o23x3420,
   o23x3150] q23x3f5Part0091 q23x3f5Part0092 q23x3f5Part0093 q23x3f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0096 : Tree := (.leaf [o23x2986,
   o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0097 : Tree := (.leaf [o23x3124,o23x3018])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0098 : Tree := (.leaf [o23x3420,o23x3150])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0099 : Tree := (.leaf [o23x3124,o23x3798,o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0100 : Tree := (.split [o23x3128, o23x3793, o23x3159,
    o23x3332, o23x3112, o23x3113, o23x3047] q23x3f5Part0096 q23x3f5Part0097 q23x3f5Part0098
    q23x3f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0101 : Tree := (.split [o23x3222, o23x3155, o23x3099,
    o23x3144,
   o23x3002, o23x2953, o23x3006, o23x2955, o23x3065, o23x2959, o23x3165, o23x3126, o23x3008,
   o23x3012, o23x2962, o23x3015, o23x2964, o23x3131, o23x3082, o23x3227, o23x2967, o23x3019,
   o23x3021, o23x2969, o23x3282, o23x3625, o23x3045, o23x3228, o23x2978, o23x2979, o23x3907,
   o23x3908, o23x2981, o23x3921, o23x3158, o23x2984, o23x3917, o23x3261, o23x3083, o23x3443,
   o23x3922, o23x3717, o23x3133, o23x3119, o23x3120, o23x2992, o23x3923, o23x3151, o23x3000]
    q23x3f5Part0085 q23x3f5Part0090 q23x3f5Part0095 q23x3f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0106 : Tree := (.split [o23x2950, o23x3050, o23x2955,
    o23x3126, o23x2964, o23x2970, o23x2986, o23x3133] q23x3f5Part0102 q23x3f5Part0103
    q23x3f5Part0104 q23x3f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0107 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0108 : Tree := (.leaf [o23x2950,
   o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0109 : Tree := (.leaf [o23x2950])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0112 : Tree := (.split [o23x3793, o23x3065, o23x3413,
    o23x3417, o23x3798, o23x3045, o23x3894] q23x3f5Part0108 q23x3f5Part0109 q23x3f5Part0110
    q23x3f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0113 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0114 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0115 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0116 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0117 : Tree := (.split [o23x3412,o23x3349,o23x3076]
    q23x3f5Part0113 q23x3f5Part0114 q23x3f5Part0115 q23x3f5Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0118 : Tree := (.split [o23x3128, o23x3222, o23x3332,
    o23x3134, o23x2953, o23x3006, o23x3104, o23x3338,
   o23x2959, o23x3130, o23x3105, o23x3007, o23x3012, o23x3796, o23x2962, o23x3015, o23x3124,
   o23x3016, o23x3082, o23x3711, o23x3071, o23x3112, o23x3113, o23x2969, o23x3114, o23x3132,
   o23x3911, o23x3228, o23x3924, o23x3908, o23x2981, o23x3921, o23x2983, o23x3372, o23x3917,
   o23x3261, o23x2987, o23x3083, o23x3443, o23x2988, o23x3717, o23x3047, o23x3447] q23x3f5Part0106
    q23x3f5Part0107 q23x3f5Part0112 q23x3f5Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0119 : Tree := (.leaf [o23x3162, o23x3084, o23x3083])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0120 : Tree := (.leaf
    [o23x2953,o23x3126,o23x3092,o23x3083,o23x3922])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0121 : Tree := (.leaf [o23x3346,o23x3679])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0122 : Tree := (.leaf [o23x2953,o23x3679,o23x3083])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0123 : Tree := (.split [o23x3336, o23x3219, o23x2955,
    o23x2959, o23x3012, o23x3149, o23x3045, o23x3908, o23x3921,
   o23x3917, o23x3420, o23x3180, o23x3133] q23x3f5Part0119 q23x3f5Part0120 q23x3f5Part0121
    q23x3f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0124 : Tree := (.leaf [o23x2955, o23x3711, o23x3113,
   o23x2969, o23x3420, o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0125 : Tree := (.leaf
    [o23x2955,o23x3124,o23x3711,o23x3113,o23x3420,o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0126 : Tree := (.leaf [o23x3219,o23x3420,o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0127 : Tree := (.leaf [o23x3124,o23x3711])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0128 : Tree := (.split [o23x2953, o23x3065, o23x2959,
    o23x3012, o23x3045, o23x3679, o23x3908, o23x3921,
   o23x3917, o23x3083, o23x3927, o23x3717, o23x3047] q23x3f5Part0124 q23x3f5Part0125
    q23x3f5Part0126 q23x3f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0129 : Tree := (.leaf [o23x3241, o23x3346, o23x3908,
    o23x3917,
   o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0130 : Tree := (.leaf
    [o23x3908,o23x3921,o23x3917,o23x3420,o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0131 : Tree := (.leaf
    [o23x3241,o23x3346,o23x3928,o23x3133,o23x3910])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0132 : Tree := (.leaf [o23x3781,o23x3928,o23x3327])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0133 : Tree := (.split [o23x3412, o23x3336, o23x3065,
    o23x3373] q23x3f5Part0129 q23x3f5Part0130 q23x3f5Part0131 q23x3f5Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0134 : Tree := (.leaf [o23x3412, o23x3908, o23x3917])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0135 : Tree := (.leaf
    [o23x3390,o23x3391,o23x3124,o23x3354,o23x3908,o23x3083])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0136 : Tree := (.leaf [o23x3412,o23x3390,o23x3391,o23x3781])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0137 : Tree := (.leaf [o23x3412,o23x3390,o23x3391,o23x3781])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0138 : Tree := (.split [o23x3415, o23x3929, o23x3798,
    o23x3045, o23x3930, o23x3369, o23x3921, o23x3373,
   o23x3716] q23x3f5Part0134 q23x3f5Part0135 q23x3f5Part0136 q23x3f5Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0139 : Tree := (.split [o23x3128, o23x3793, o23x3159,
    o23x3222, o23x3332, o23x3155, o23x3144, o23x3134,
   o23x3925, o23x3006, o23x3413, o23x3338, o23x3165, o23x3417, o23x3082, o23x3685, o23x3112,
   o23x3199, o23x3911, o23x3228, o23x3924, o23x2981, o23x3158, o23x3926, o23x3666] q23x3f5Part0123
    q23x3f5Part0128 q23x3f5Part0133 q23x3f5Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0140 : Tree := (.leaf [o23x3045, o23x2983])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0141 : Tree := (.leaf [o23x3412,o23x3016,o23x2983])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0143 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0144 : Tree := (.split [o23x3222, o23x3155, o23x2953,
    o23x3006, o23x2959, o23x3082, o23x3711, o23x3113, o23x3911,
   o23x3228, o23x3908, o23x3917, o23x2988, o23x3047] q23x3f5Part0140 q23x3f5Part0141
    q23x3f5Part0142 q23x3f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0145 : Tree := (.leaf [o23x3222, o23x3016, o23x2983])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0146 : Tree := (.leaf [o23x3222,o23x3016,o23x2983])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0147 : Tree := (.leaf [o23x3222])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0148 : Tree := (.leaf [o23x2983])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0149 : Tree := (.split [o23x3412, o23x3334, o23x3006,
    o23x3390, o23x2959, o23x3349, o23x3368, o23x3369,
   o23x3047] q23x3f5Part0145 q23x3f5Part0146 q23x3f5Part0147 q23x3f5Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0150 : Tree := (.leaf [o23x3911])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0151 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0152 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0153 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0154 : Tree := (.split [o23x3222, o23x3155, o23x3723,
    o23x3006, o23x3390, o23x3391, o23x3415, o23x3781,
   o23x3082, o23x3930, o23x3369, o23x3373, o23x3443] q23x3f5Part0150 q23x3f5Part0151
    q23x3f5Part0152 q23x3f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0155 : Tree := (.leaf [o23x3222,
   o23x2959])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0156 : Tree := (.leaf [o23x3334,o23x2959])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0157 : Tree := (.leaf [o23x3222,o23x3438,o23x3418,o23x3373])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0158 : Tree := (.leaf [o23x3334,o23x3438,o23x3418,o23x3373])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0159 : Tree := (.split [o23x3412, o23x3390, o23x3391,
    o23x3781, o23x3349, o23x3933, o23x3369] q23x3f5Part0155 q23x3f5Part0156 q23x3f5Part0157
    q23x3f5Part0158)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0160 : Tree := (.split [o23x3128, o23x3793, o23x3159,
    o23x3332, o23x3134, o23x3925, o23x3705, o23x3413,
   o23x3104, o23x3338, o23x3769, o23x3165, o23x3796, o23x2962, o23x3422, o23x3644, o23x3417,
   o23x3124, o23x3798, o23x3071, o23x3112, o23x3354, o23x3924, o23x3931, o23x3465, o23x3932,
   o23x3921, o23x3729, o23x3732, o23x3083, o23x3927, o23x3716, o23x3267, o23x3447] q23x3f5Part0144
    q23x3f5Part0149 q23x3f5Part0154 q23x3f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0161 : Tree := (.split [o23x3103, o23x3129, o23x3237,
    o23x3098, o23x3064, o23x3122, o23x3238, o23x3088,
   o23x2957, o23x3706, o23x2961, o23x3066, o23x3147, o23x3067, o23x3106, o23x3095, o23x3109,
   o23x3242, o23x3637, o23x3069, o23x3070, o23x3148, o23x3244, o23x3724, o23x3091, o23x3072,
   o23x3645, o23x3918, o23x3153, o23x2977, o23x3239, o23x3231, o23x3919, o23x3467, o23x3453,
   o23x3253, o23x3264, o23x3028, o23x3715, o23x3140, o23x2989, o23x3029, o23x3142, o23x2991,
   o23x3920, o23x3904, o23x3449, o23x3121] q23x3f5Part0101 q23x3f5Part0118 q23x3f5Part0139
    q23x3f5Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0166 : Tree := (.split [o23x3157, o23x3189, o23x3004,
    o23x3581, o23x3127, o23x2954,
   o23x3564, o23x3167, o23x3246, o23x3216, o23x3659, o23x3900] q23x3f5Part0162 q23x3f5Part0163
    q23x3f5Part0164 q23x3f5Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0167 : Tree := (.leaf [o23x3157, o23x3189, o23x3659])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0168 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0169 : Tree := (.leaf [o23x3189,o23x3659,o23x3593])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0170 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0171 : Tree := (.split [o23x3236, o23x3004, o23x3127,
    o23x2954, o23x3167, o23x3246, o23x3216, o23x3911,
   o23x3900] q23x3f5Part0167 q23x3f5Part0168 q23x3f5Part0169 q23x3f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0172 : Tree := (.leaf [o23x3004, o23x3127, o23x2954,
    o23x3167, o23x3593, o23x3668, o23x3900])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0173 : Tree := (.leaf
    [o23x3004,o23x3127,o23x3167,o23x3677,o23x3593,o23x3900])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0174 : Tree := (.leaf [o23x3677,o23x3941,o23x3593])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0175 : Tree := (.leaf
    [o23x3167,o23x3309,o23x3677,o23x3941,o23x3930,o23x3900])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0176 : Tree := (.split [o23x3236, o23x3581, o23x3525,
    o23x3564, o23x3246, o23x3216, o23x3659, o23x3642] q23x3f5Part0172 q23x3f5Part0173
    q23x3f5Part0174 q23x3f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0177 : Tree := (.leaf [o23x3127, o23x3525, o23x3167,
   o23x3246, o23x3220, o23x3216, o23x3659])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0178 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0179 : Tree := (.leaf
    [o23x3525,o23x3167,o23x3216,o23x3309,o23x3941,o23x3930,o23x3659])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0180 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0181 : Tree := (.split [o23x3677, o23x3911, o23x3585,
    o23x3900, o23x3725] q23x3f5Part0177 q23x3f5Part0178 q23x3f5Part0179 q23x3f5Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0182 : Tree := (.split [o23x3188, o23x3159, o23x3134,
    o23x3655, o23x3065, o23x3591, o23x3644, o23x3040,
   o23x3531, o23x3244, o23x3149, o23x3647, o23x3534, o23x3909, o23x3132, o23x3613, o23x3640,
   o23x3204, o23x3077] q23x3f5Part0166 q23x3f5Part0171 q23x3f5Part0176 q23x3f5Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0183 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0184 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0185 : Tree := (.leaf [o23x3222,o23x3332,o23x3006,o23x3089])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0186 : Tree := (.leaf [o23x3204,o23x3380,o23x3327])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0187 : Tree := (.leaf
    [o23x3332,o23x3089,o23x3931,o23x3375,o23x3380])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0188 : Tree := (.split [o23x3098, o23x2957, o23x3065,
    o23x3422, o23x3417, o23x2977, o23x3231, o23x3177,
   o23x3133] q23x3f5Part0184 q23x3f5Part0185 q23x3f5Part0186 q23x3f5Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0189 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0190 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0191 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0192 : Tree := (.leaf [o23x3098,o23x3390,o23x3417])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0193 : Tree := (.split [o23x3505, o23x3422, o23x3204,
    o23x3368, o23x3678, o23x3177, o23x3545, o23x3690,
   o23x3628, o23x3133, o23x3380, o23x3629] q23x3f5Part0189 q23x3f5Part0190 q23x3f5Part0191
    q23x3f5Part0192)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0194 : Tree := (.leaf [o23x3678, o23x3545, o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0195 : Tree := (.leaf [o23x3390,o23x3781,o23x3231,o23x3375])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0196 : Tree := (.leaf [o23x3390,o23x3678,o23x3545])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0197 : Tree := (.leaf [o23x3390,o23x3781,o23x3545])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0198 : Tree := (.split [o23x3098, o23x2957, o23x3296,
    o23x3422, o23x3417, o23x3204, o23x2977, o23x3368,
   o23x3177, o23x3380, o23x3327] q23x3f5Part0194 q23x3f5Part0195 q23x3f5Part0196
    q23x3f5Part0197)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0199 : Tree := (.split [o23x3412, o23x3159, o23x3472,
    o23x3134, o23x3413, o23x3338, o23x3165, o23x3109,
   o23x3040, o23x3244, o23x3647, o23x3640, o23x3919, o23x3926, o23x3732, o23x3078, o23x3443,
   o23x3378, o23x3666] q23x3f5Part0183 q23x3f5Part0188 q23x3f5Part0193 q23x3f5Part0198)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0200 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0201 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0202 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0203 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0204 : Tree := (.split [o23x3188, o23x3421, o23x3525,
    o23x3065,
   o23x3564, o23x3246, o23x3040, o23x3220, o23x3216, o23x3659, o23x3319] q23x3f5Part0200
    q23x3f5Part0201 q23x3f5Part0202 q23x3f5Part0203)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0205 : Tree := (.leaf [o23x3412,o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0206 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0207 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0208 : Tree := (.split [o23x3155, o23x3472, o23x3655,
    o23x3942, o23x3925, o23x3505, o23x3656, o23x3591,
   o23x3422, o23x3743, o23x3531, o23x3244, o23x3349, o23x3677, o23x3534, o23x3400, o23x3941,
   o23x3930, o23x3906, o23x3943, o23x3944, o23x3640, o23x3204, o23x3725, o23x3726, o23x3678,
   o23x3919, o23x3545, o23x3690, o23x3602, o23x3405, o23x3932, o23x3662, o23x3628, o23x3140,
   o23x3665, o23x3380, o23x3629, o23x3141] q23x3f5Part0204 q23x3f5Part0205 q23x3f5Part0206
    q23x3f5Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0209 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0210 : Tree := (.leaf
    [o23x3159,o23x3417,o23x3628,o23x3078,o23x3443,o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0211 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0212 : Tree := (.leaf
    [o23x3159,o23x3304,o23x3344,o23x3396,o23x3417,o23x3348,o23x3375,o23x3078,o23x3443])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0213 : Tree := (.split [o23x3134, o23x3109, o23x3244,
    o23x3640, o23x3690,
   o23x3732, o23x3629] q23x3f5Part0209 q23x3f5Part0210 q23x3f5Part0211 q23x3f5Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0214 : Tree := (.leaf [o23x3165, o23x3109, o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0215 : Tree := (.leaf [o23x3335,o23x3165,o23x3344])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0216 : Tree := (.leaf [o23x3335,o23x3344])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0217 : Tree := (.leaf [o23x3723,o23x3344])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0218 : Tree := (.split [o23x3159, o23x3098, o23x3134,
    o23x3296, o23x3396, o23x3417, o23x3640, o23x3375,
   o23x3443] q23x3f5Part0214 q23x3f5Part0215 q23x3f5Part0216 q23x3f5Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0219 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0220 : Tree := (.leaf [o23x3640, o23x3078])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0221 : Tree := (.leaf [o23x3098])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0222 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0223 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0224 : Tree := (.split [o23x3159, o23x3335, o23x3389,
    o23x3296, o23x3344, o23x3396, o23x3417, o23x3348,
   o23x3365, o23x3375] q23x3f5Part0220 q23x3f5Part0221 q23x3f5Part0222 q23x3f5Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0225 : Tree := (.split [o23x3412, o23x3945, o23x3413,
    o23x3390, o23x3338, o23x3257, o23x3011, o23x3415,
   o23x3422, o23x3743, o23x3441, o23x3349, o23x3204, o23x3368, o23x3239, o23x3678, o23x3919,
   o23x3545, o23x3261, o23x3380] q23x3f5Part0213 q23x3f5Part0218 q23x3f5Part0219
    q23x3f5Part0224)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0226 : Tree := (.split [o23x3128, o23x3336, o23x3225,
    o23x3219, o23x3122, o23x3271, o23x3130, o23x3339,
   o23x3448, o23x3131, o23x3241, o23x3346, o23x3265, o23x3212, o23x3227, o23x3452, o23x3070,
   o23x3215, o23x3148, o23x3440, o23x3934, o23x3091, o23x3072, o23x3645, o23x3045, o23x3073,
   o23x3355, o23x3641, o23x3679, o23x3357, o23x3358, o23x3935, o23x3936, o23x3937, o23x3938,
   o23x3939, o23x3373, o23x3453, o23x3663, o23x3323, o23x3940, o23x3903, o23x3910, o23x3447]
    q23x3f5Part0182 q23x3f5Part0199 q23x3f5Part0208 q23x3f5Part0225)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0227 : Tree := (.leaf [o23x3222, o23x3006, o23x3346,
    o23x3133])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0228 : Tree := (.leaf [o23x3222,o23x3006,o23x3391])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0229 : Tree := (.leaf [o23x3296,o23x3951,o23x3380])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0230 : Tree := (.leaf [o23x3296,o23x3391,o23x3071,o23x3369])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0231 : Tree := (.split [o23x3332, o23x3144, o23x3781,
    o23x3241, o23x3082, o23x3089, o23x3640, o23x3323] q23x3f5Part0227 q23x3f5Part0228
    q23x3f5Part0229 q23x3f5Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0232 : Tree := (.leaf [o23x3222])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0233 : Tree := (.leaf [o23x3222])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0234 : Tree := (.leaf [o23x3215,o23x3323])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0235 : Tree := (.leaf [o23x3215])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0236 : Tree := (.split [o23x3332, o23x3390, o23x3296,
    o23x3391, o23x3781, o23x3089, o23x3071, o23x3640,
   o23x3369, o23x3152] q23x3f5Part0232 q23x3f5Part0233 q23x3f5Part0234 q23x3f5Part0235)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0237 : Tree := (.leaf [o23x3332])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0238 : Tree := (.leaf [o23x3332])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0239 : Tree := (.leaf [o23x3910])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0240 : Tree := (.leaf [o23x3332])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0241 : Tree := (.split [o23x3296, o23x3391, o23x3439,
    o23x3781, o23x3241, o23x3743, o23x3215, o23x3640,
   o23x3649, o23x3323, o23x3951] q23x3f5Part0237 q23x3f5Part0238 q23x3f5Part0239
    q23x3f5Part0240)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0242 : Tree := (.leaf [o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0243 : Tree := (.leaf [o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0244 : Tree := (.leaf [o23x3344,o23x3951])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0245 : Tree := (.leaf [o23x3344,o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0246 : Tree := (.split [o23x3332, o23x3390, o23x3296,
    o23x3391, o23x3439, o23x3781, o23x3215, o23x3369,
   o23x3729, o23x3323, o23x3029] q23x3f5Part0242 q23x3f5Part0243 q23x3f5Part0244
    q23x3f5Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0247 : Tree := (.split [o23x3128, o23x3098, o23x3155,
    o23x3134, o23x3336,
   o23x2957, o23x3165, o23x3109, o23x3212, o23x3637, o23x3452, o23x3244, o23x3248, o23x3724,
   o23x3091, o23x3072, o23x2977, o23x3231, o23x3926, o23x3453, o23x3028, o23x3327] q23x3f5Part0231
    q23x3f5Part0236 q23x3f5Part0241 q23x3f5Part0246)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0248 : Tree := (.leaf [o23x3222])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0249 : Tree := (.leaf [o23x3222,o23x3438,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0251 : Tree := (.leaf [o23x3438,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0252 : Tree := (.split [o23x3098,
   o23x3109, o23x2989, o23x3327, o23x3952] q23x3f5Part0248 q23x3f5Part0249 q23x3f5Part0250
    q23x3f5Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0253 : Tree := (.leaf [o23x3921])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0254 : Tree := (.leaf [o23x3334,o23x3105])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0255 : Tree := (.leaf [o23x3050])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0256 : Tree := (.leaf [o23x3050])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0257 : Tree := (.split
    [o23x3098,o23x3438,o23x3109,o23x3418,o23x2989] q23x3f5Part0253 q23x3f5Part0254
    q23x3f5Part0255 q23x3f5Part0256)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0258 : Tree := (.leaf [o23x3344,o23x3109,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0259 : Tree := (.leaf
    [o23x3050,o23x3438,o23x3344,o23x3109,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0260 : Tree := (.leaf
    [o23x3050,o23x3438,o23x3344,o23x3109,o23x3418,o23x3215])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0261 : Tree := (.leaf
    [o23x3050,o23x3438,o23x3344,o23x3418,o23x3370])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0262 : Tree := (.split [o23x3098,o23x2989,o23x3327,o23x3952]
    q23x3f5Part0258 q23x3f5Part0259 q23x3f5Part0260 q23x3f5Part0261)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0263 : Tree := (.leaf [o23x3098,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0264 : Tree := (.leaf [o23x3098,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0265 : Tree := (.leaf [o23x3098,o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0266 : Tree := (.leaf [o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0267 : Tree := (.split
    [o23x3050,o23x3438,o23x3416,o23x3749,o23x3109,o23x3418] q23x3f5Part0263 q23x3f5Part0264
    q23x3f5Part0265 q23x3f5Part0266)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0268 : Tree := (.split [o23x3128, o23x3332, o23x3723,
    o23x3134, o23x3064, o23x3104, o23x3390, o23x3296,
   o23x3391, o23x3165, o23x3439, o23x3781, o23x3348, o23x3069, o23x3398, o23x3724, o23x3071,
   o23x3349, o23x3369, o23x3231, o23x3453, o23x3729, o23x3028, o23x3029] q23x3f5Part0252
    q23x3f5Part0257 q23x3f5Part0262 q23x3f5Part0267)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0269 : Tree := (.leaf [o23x3109, o23x3244,
   o23x3640])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0270 : Tree := (.leaf
    [o23x3069,o23x3398,o23x3640,o23x3369,o23x3716])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0271 : Tree := (.leaf [o23x3640,o23x3369,o23x3678,o23x3545])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0272 : Tree := (.leaf
    [o23x3332,o23x3069,o23x3398,o23x3366,o23x3321])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0273 : Tree := (.split [o23x3098, o23x3134, o23x3165,
    o23x3241, o23x3637, o23x3028] q23x3f5Part0269 q23x3f5Part0270 q23x3f5Part0271
    q23x3f5Part0272)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0274 : Tree := (.leaf [o23x3241])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0275 : Tree := (.leaf [o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0276 : Tree := (.leaf [o23x3241])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0277 : Tree := (.leaf [o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0278 : Tree := (.split [o23x3332, o23x3098, o23x3134,
    o23x3165, o23x3069, o23x3398, o23x3369, o23x3231,
   o23x3321, o23x3028] q23x3f5Part0274 q23x3f5Part0275 q23x3f5Part0276 q23x3f5Part0277)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0279 : Tree := (.leaf [o23x3637, o23x3574])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0280 : Tree := (.leaf [o23x3332,o23x3069,o23x3321,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0281 : Tree := (.leaf [o23x3332,o23x3945,o23x3367,o23x3376])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0282 : Tree := (.leaf [o23x3332,o23x3367,o23x3321,o23x3376])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0283 : Tree := (.split [o23x3098, o23x3389, o23x3241,
    o23x3148, o23x3365, o23x3366, o23x3369, o23x3678] q23x3f5Part0279 q23x3f5Part0280
    q23x3f5Part0281 q23x3f5Part0282)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0284 : Tree := (.leaf [o23x3098,
   o23x3148, o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0285 : Tree := (.leaf
    [o23x3007,o23x3418,o23x3367,o23x3404,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0286 : Tree := (.leaf
    [o23x3389,o23x3148,o23x3367,o23x3404,o23x3442,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0287 : Tree := (.leaf
    [o23x3389,o23x3418,o23x3367,o23x3404,o23x3371,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0288 : Tree := (.split [o23x3332, o23x3069, o23x3398,
    o23x3365, o23x3366, o23x3321, o23x3420] q23x3f5Part0284 q23x3f5Part0285 q23x3f5Part0286
    q23x3f5Part0287)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0289 : Tree := (.split [o23x3128, o23x3334, o23x3155,
    o23x3723, o23x3336, o23x3390, o23x3296, o23x3391,
   o23x3439, o23x3344, o23x3396, o23x3212, o23x3743, o23x3452, o23x3348, o23x3215, o23x3248,
   o23x3349, o23x3072, o23x3649, o23x3450, o23x3239, o23x3453, o23x3951, o23x3779] q23x3f5Part0273
    q23x3f5Part0278 q23x3f5Part0283 q23x3f5Part0288)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0290 : Tree := (.leaf [o23x3098, o23x3452])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0291 : Tree := (.leaf [o23x3098,o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0292 : Tree := (.leaf [o23x3098,o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0293 : Tree := (.leaf [o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0294 : Tree := (.split [o23x3128, o23x3134, o23x3438,
   o23x3007, o23x3418, o23x3071, o23x3028, o23x3029] q23x3f5Part0290 q23x3f5Part0291
    q23x3f5Part0292 q23x3f5Part0293)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0295 : Tree := (.leaf [o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0296 : Tree := (.leaf [o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0297 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0298 : Tree := (.leaf [o23x3109])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0299 : Tree := (.split [o23x3128, o23x3134, o23x3438,
    o23x3007, o23x3416, o23x3418, o23x3071, o23x3404,
   o23x3028, o23x3029] q23x3f5Part0295 q23x3f5Part0296 q23x3f5Part0297 q23x3f5Part0298)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0300 : Tree := (.leaf [o23x3128, o23x3452, o23x3450])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0301 : Tree := (.leaf [o23x3071,o23x3450])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0302 : Tree := (.leaf
    [o23x3128,o23x3452,o23x3371,o23x3453,o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0303 : Tree := (.leaf [o23x3416,o23x3071,o23x3371])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0304 : Tree := (.split [o23x3438, o23x3299, o23x3395,
    o23x3343, o23x3418, o23x3215, o23x3367, o23x3404,
   o23x3442, o23x3028, o23x3444] q23x3f5Part0300 q23x3f5Part0301 q23x3f5Part0302
    q23x3f5Part0303)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0306 : Tree := (.leaf [o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0307 : Tree := (.leaf [o23x3395,o23x3371])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0308 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0309 : Tree := (.split [o23x3438, o23x3299, o23x3416,
    o23x3343, o23x3418, o23x3071, o23x3450, o23x3367,
   o23x3404, o23x3028, o23x3029, o23x3444] q23x3f5Part0305 q23x3f5Part0306 q23x3f5Part0307
    q23x3f5Part0308)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0310 : Tree := (.split [o23x3332, o23x3050, o23x3723,
    o23x3336, o23x3064, o23x3390, o23x3296, o23x3391,
   o23x2961, o23x3341, o23x3067, o23x3439, o23x3344, o23x3345, o23x3348, o23x3069, o23x3398,
   o23x3440, o23x3349, o23x3485, o23x3365, o23x3366, o23x2977, o23x3239, o23x3369, o23x3231,
   o23x3370, o23x3321, o23x3409, o23x2994, o23x3256] q23x3f5Part0294 q23x3f5Part0299
    q23x3f5Part0304 q23x3f5Part0309)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0311 : Tree := (.split [o23x3412, o23x3159, o23x3160,
    o23x3237, o23x3437, o23x3413, o23x3338, o23x3147,
   o23x3448, o23x3422, o23x3417, o23x3423, o23x3929, o23x3817, o23x3213, o23x3712, o23x3685,
   o23x3647, o23x3931, o23x3919, o23x3430, o23x3928, o23x3373, o23x3732, o23x3375, o23x3507,
   o23x3946, o23x3947, o23x3443, o23x3826, o23x3948, o23x3447, o23x3949, o23x3905, o23x3775,
   o23x3255, o23x3950, o23x3445] q23x3f5Part0247 q23x3f5Part0268 q23x3f5Part0289
    q23x3f5Part0310)
/-- Generated certificate helper. -/
noncomputable def q23x3f5Part0312 : Tree := (.split [] q23x3f5Part0080 q23x3f5Part0161
    q23x3f5Part0226 q23x3f5Part0311)

/-- Generated certificate tree. -/
noncomputable def q23x3f5 : Tree := q23x3f5Part0312
theorem okq23x3f5 : (covered 23 dirs23 (1, 2, 4) (0, 0, -1) (1, 1, 0) q23x3f5 |||
  (sunMask% [
      "88z26/8z79/4z29/4z68/42z34/8z12/41z75/1z58/a0620000001030000000018z23/2z55/400",
      "00000088z16/80000000004408z28/102z12/8z30/1208000000104z11/4z51/208z41/4z14/10",
      "0000000022z31/8z34/164z21/3200002401z75/2z90/88z13/4z35/8z98/4064z17/c8z15/488",
      "z81/10820400000020000002z18/400000002000002z1034/4z191/4z512/40000000008z27/20",
      "02000000001z20/8z23/18z12/200440800000002000000006z23/840200000201000010080000",
      "010080001z17/100000000028z15/1a1z11/2801880011z11/84100008z14/a0004z21/1z21/4c",
      "06z19/1z21/8040080000401z15/80900000000048000az19/80000018z18/120002z16/860080",
      "00000000c01z16/802z17/48ez13/8ez11/1cz12/3002z24/88000000240800878z11/fz13/401",
      "00401z374/2z24/4z234/48z42/1z23/14z137/4z732/4z187/2400000002z309/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
