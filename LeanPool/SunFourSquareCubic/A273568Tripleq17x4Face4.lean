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


/-- Subdivision tree `q17x4f4` for the tripleq17x4face4 case. -/
noncomputable def q17x4f4Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0004 : Tree := (.split [o17x3140, o17x3134] q17x4f4Part0000
    q17x4f4Part0001 q17x4f4Part0002 q17x4f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0009 : Tree := (.split [o17x3152,o17x3090] q17x4f4Part0005
    q17x4f4Part0006 q17x4f4Part0007 q17x4f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0010 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0012 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0013 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0014 : Tree := (.split [o17x3140,o17x3134] q17x4f4Part0010
    q17x4f4Part0011 q17x4f4Part0012 q17x4f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0017 : Tree := (.leaf [o17x3481])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0019 : Tree := (.split [o17x3140,o17x3775] q17x4f4Part0015
    q17x4f4Part0016 q17x4f4Part0017 q17x4f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0020 : Tree := (.split [o17x3103, o17x3104, o17x3237,
    o17x3065, o17x3138, o17x3067, o17x3108,
    o17x3080, o17x3605, o17x3151, o17x3123, o17x3087, o17x3126, o17x3199, o17x3127, o17x3135]
    q17x4f4Part0004 q17x4f4Part0009 q17x4f4Part0014 q17x4f4Part0019)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0021 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0022 : Tree := (.leaf [o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0023 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0024 : Tree := (.leaf [o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0025 : Tree := (.split [o17x3073, o17x3605, o17x3127]
    q17x4f4Part0021 q17x4f4Part0022 q17x4f4Part0023 q17x4f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0027 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0029 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0030 : Tree := (.split [o17x3103,o17x3541,o17x3161,o17x3127]
    q17x4f4Part0026 q17x4f4Part0027 q17x4f4Part0028 q17x4f4Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0031 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0033 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0035 : Tree := (.split [o17x3103,o17x3541,o17x3127]
    q17x4f4Part0031 q17x4f4Part0032 q17x4f4Part0033 q17x4f4Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0036 : Tree := (.leaf [o17x3161,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0037 : Tree := (.leaf [o17x3371,o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0038 : Tree := (.leaf [o17x3525,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0039 : Tree := (.leaf [o17x3371,o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0040 : Tree := (.split [o17x3103,o17x3541] q17x4f4Part0036
    q17x4f4Part0037 q17x4f4Part0038 q17x4f4Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0041 : Tree := (.split [o17x3104, o17x3231, o17x3237,
    o17x3065, o17x3138, o17x3106, o17x3312, o17x3152,
   o17x3072, o17x3077, o17x3544, o17x3582, o17x3206, o17x3087, o17x3640, o17x3214, o17x3169,
   o17x3126, o17x3135, o17x3136] q17x4f4Part0025 q17x4f4Part0030 q17x4f4Part0035
    q17x4f4Part0040)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0042 : Tree := (.leaf [o17x3188, o17x3547])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0043 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0044 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0045 : Tree := (.leaf [o17x3547])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0046 : Tree := (.split [o17x3436, o17x3065, o17x3140,
    o17x3087, o17x3199, o17x3134] q17x4f4Part0042 q17x4f4Part0043 q17x4f4Part0044
    q17x4f4Part0045)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0047 : Tree := (.leaf [o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0049 : Tree := (.leaf [o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0051 : Tree := (.split [o17x3237,o17x3065,o17x3775,o17x3199]
    q17x4f4Part0047 q17x4f4Part0048 q17x4f4Part0049 q17x4f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0052 : Tree := (.leaf [o17x3199,o17x3134])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0053 : Tree := (.leaf [o17x3065,o17x3775,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0054 : Tree := (.leaf [o17x3560,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0055 : Tree := (.leaf [o17x3560,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0056 : Tree := (.split
    [o17x3436,o17x3589,o17x3140,o17x3080,o17x3547,o17x3638] q17x4f4Part0052 q17x4f4Part0053
    q17x4f4Part0054 q17x4f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0057 : Tree := (.leaf [o17x3065,o17x3140,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0058 : Tree := (.leaf [o17x3237,o17x3065,o17x3438,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0059 : Tree := (.leaf [o17x3438,o17x3589,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0060 : Tree := (.leaf [o17x3438,o17x3589,o17x3626,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0061 : Tree := (.split [o17x3560,o17x3544,o17x3080]
    q17x4f4Part0057 q17x4f4Part0058 q17x4f4Part0059 q17x4f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0062 : Tree := (.split [o17x3103, o17x3104, o17x3138,
    o17x3106, o17x3540, o17x3481, o17x3312, o17x3614,
   o17x3632, o17x3120, o17x3543, o17x3604, o17x3605, o17x3151, o17x3302, o17x3776, o17x3664,
   o17x3434] q17x4f4Part0046 q17x4f4Part0051 q17x4f4Part0056 q17x4f4Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0063 : Tree := (.leaf [o17x3108, o17x3632])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0064 : Tree := (.leaf [o17x3525,o17x3169])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0065 : Tree := (.leaf [o17x3540])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0066 : Tree := (.leaf [o17x3525,o17x3438,o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0067 : Tree := (.split [o17x3104, o17x3065, o17x3481,
    o17x3312, o17x3077, o17x3582, o17x3605] q17x4f4Part0063 q17x4f4Part0064 q17x4f4Part0065
    q17x4f4Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0068 : Tree := (.leaf [o17x3169])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0069 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0070 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0071 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0072 : Tree := (.split
    [o17x3104,o17x3525,o17x3065,o17x3481,o17x3312,o17x3582,o17x3136] q17x4f4Part0068
    q17x4f4Part0069 q17x4f4Part0070 q17x4f4Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0073 : Tree := (.leaf [o17x3104, o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0074 : Tree := (.leaf [o17x3104,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0075 : Tree := (.leaf [o17x3104,o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0076 : Tree := (.leaf [o17x3104,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0077 : Tree := (.split [o17x3065, o17x3438, o17x3481,
    o17x3312, o17x3632, o17x3360, o17x3592, o17x3688,
   o17x3664, o17x3572] q17x4f4Part0073 q17x4f4Part0074 q17x4f4Part0075 q17x4f4Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0078 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0080 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0081 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0082 : Tree := (.split [o17x3525, o17x3345, o17x3438,
    o17x3481, o17x3312, o17x3357, o17x3632, o17x3360,
   o17x3592, o17x3582] q17x4f4Part0078 q17x4f4Part0079 q17x4f4Part0080 q17x4f4Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0083 : Tree := (.split [o17x3103, o17x3237, o17x3143,
    o17x3138, o17x3541, o17x3778, o17x3152, o17x3779,
   o17x3071, o17x3120, o17x3543, o17x3544, o17x3475, o17x3226, o17x3352, o17x3640, o17x3780]
    q17x4f4Part0067 q17x4f4Part0072 q17x4f4Part0077 q17x4f4Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0084 : Tree := (.split [o17x3145, o17x3154, o17x3066,
    o17x3105, o17x3223, o17x3195, o17x3109,
    o17x3115, o17x3205, o17x3266, o17x3139, o17x3117, o17x3209, o17x3603, o17x3232, o17x3074,
    o17x3119, o17x3591, o17x3578, o17x3771, o17x3709, o17x3635, o17x3772, o17x3327, o17x3699,
    o17x3124, o17x3773, o17x3184, o17x3765, o17x3692, o17x3128, o17x3774, o17x3716, o17x3132,
    o17x3728] q17x4f4Part0020 q17x4f4Part0041 q17x4f4Part0062 q17x4f4Part0083)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0085 : Tree := (.leaf [o17x3269, o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0086 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0087 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0088 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0089 : Tree := (.split [o17x3145, o17x3063, o17x3154,
    o17x3066, o17x3105, o17x3138,
   o17x3106, o17x3223, o17x3312, o17x3152, o17x3117, o17x3073, o17x3077, o17x3206, o17x3784,
   o17x3087, o17x3576, o17x3507, o17x3124, o17x3169, o17x3126, o17x3128, o17x3701] q17x4f4Part0085
    q17x4f4Part0086 q17x4f4Part0087 q17x4f4Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0090 : Tree := (.leaf
    [o17x3269,o17x3375,o17x3236,o17x3063,o17x3079,o17x3245,o17x3206,o17x3354])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0091 : Tree := (.leaf [o17x3269, o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0092 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0093 : Tree := (.leaf [o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0094 : Tree := (.leaf [o17x3566])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0095 : Tree := (.split [o17x3154, o17x3066, o17x3106,
    o17x3223, o17x3312, o17x3109] q17x4f4Part0091 q17x4f4Part0092 q17x4f4Part0093
    q17x4f4Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0096 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0097 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0098 : Tree := (.leaf [o17x3450])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0099 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0100 : Tree := (.split [o17x3236,o17x3154,o17x3233]
    q17x4f4Part0096 q17x4f4Part0097 q17x4f4Part0098 q17x4f4Part0099)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0101 : Tree := (.leaf [o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0105 : Tree := (.split
    [o17x3450,o17x3154,o17x3066,o17x3223,o17x3109,o17x3566] q17x4f4Part0101 q17x4f4Part0102
    q17x4f4Part0103 q17x4f4Part0104)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0106 : Tree := (.leaf [o17x3154])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0107 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0108 : Tree := (.leaf [o17x3702,o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0109 : Tree := (.leaf [o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0110 : Tree := (.split
    [o17x3450,o17x3415,o17x3566,o17x3576,o17x3487] q17x4f4Part0106 q17x4f4Part0107
    q17x4f4Part0108 q17x4f4Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0111 : Tree := (.split [o17x3375, o17x3237, o17x3525,
    o17x3301, o17x3438, o17x3138, o17x3280, o17x3778,
   o17x3152, o17x3779, o17x3206, o17x3784, o17x3530, o17x3447, o17x3507, o17x3124, o17x3549,
   o17x3701] q17x4f4Part0095 q17x4f4Part0100 q17x4f4Part0105 q17x4f4Part0110)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0112 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0113 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0114 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0115 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0116 : Tree := (.leaf [o17x3441,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0117 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0118 : Tree := (.split [o17x3450,o17x3487] q17x4f4Part0114
    q17x4f4Part0115 q17x4f4Part0116 q17x4f4Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0119 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0120 : Tree := (.split [o17x3375, o17x3063, o17x3525,
    o17x3301, o17x3291, o17x3438, o17x3360, o17x3466,
   o17x3444, o17x3206, o17x3785, o17x3784, o17x3530, o17x3576, o17x3507] q17x4f4Part0112
    q17x4f4Part0113 q17x4f4Part0118 q17x4f4Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0121 : Tree := (.split [o17x3103, o17x3345, o17x3143,
    o17x3371, o17x3069, o17x3266, o17x3357, o17x3116,
   o17x3139, o17x3071, o17x3616, o17x3544, o17x3634, o17x3771, o17x3781, o17x3582, o17x3326,
   o17x3782, o17x3351, o17x3588, o17x3084, o17x3163, o17x3088, o17x3640, o17x3171, o17x3783,
   o17x3765, o17x3561, o17x3569, o17x3692, o17x3344, o17x3130, o17x3133, o17x3230, o17x3639,
   o17x3179, o17x3728] q17x4f4Part0089 q17x4f4Part0090 q17x4f4Part0111 q17x4f4Part0120)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0122 : Tree := (.leaf [o17x3080])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0123 : Tree := (.leaf [o17x3080,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0124 : Tree := (.leaf [o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0125 : Tree := (.leaf [o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0126 : Tree := (.split [o17x3104, o17x3436,
   o17x3669, o17x3117, o17x3627, o17x3703] q17x4f4Part0122 q17x4f4Part0123 q17x4f4Part0124
    q17x4f4Part0125)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0127 : Tree := (.leaf [o17x3104,o17x3080])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0128 : Tree := (.leaf [o17x3104,o17x3152])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0129 : Tree := (.leaf [o17x3669,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0130 : Tree := (.leaf [o17x3778,o17x3152,o17x3627,o17x3446])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0131 : Tree := (.split
    [o17x3436,o17x3117,o17x3482,o17x3771,o17x3777,o17x3317] q17x4f4Part0127 q17x4f4Part0128
    q17x4f4Part0129 q17x4f4Part0130)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0132 : Tree := (.leaf [o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0133 : Tree := (.leaf [o17x3117,o17x3777,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0134 : Tree := (.leaf [o17x3539,o17x3320])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0135 : Tree := (.leaf [o17x3539,o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0136 : Tree := (.split
    [o17x3436,o17x3669,o17x3627,o17x3482,o17x3400] q17x4f4Part0132 q17x4f4Part0133
    q17x4f4Part0134 q17x4f4Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0137 : Tree := (.leaf [o17x3436,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0139 : Tree := (.leaf [o17x3436,o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0140 : Tree := (.leaf [o17x3669,o17x3420])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0141 : Tree := (.split
    [o17x3539,o17x3627,o17x3074,o17x3777,o17x3446,o17x3400] q17x4f4Part0137 q17x4f4Part0138
    q17x4f4Part0139 q17x4f4Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0142 : Tree := (.split [o17x3103, o17x3066,
   o17x3105, o17x3138, o17x3223, o17x3540, o17x3589, o17x3779, o17x3614, o17x3266, o17x3139,
   o17x3560, o17x3513, o17x3120, o17x3604, o17x3634, o17x3591, o17x3696, o17x3445, o17x3626,
   o17x3697, o17x3517, o17x3635, o17x3688, o17x3794, o17x3622] q17x4f4Part0126 q17x4f4Part0131
    q17x4f4Part0136 q17x4f4Part0141)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0143 : Tree := (.leaf [o17x3154, o17x3614, o17x3205,
    o17x3688, o17x3317, o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0144 : Tree := (.leaf [o17x3154,o17x3614,o17x3357,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0145 : Tree := (.leaf
    [o17x3539,o17x3420,o17x3688,o17x3446,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0146 : Tree := (.leaf [o17x3539,o17x3357,o17x3482])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0147 : Tree := (.split [o17x3066, o17x3223, o17x3540,
    o17x3139, o17x3117,
   o17x3075, o17x3604, o17x3445, o17x3697, o17x3635, o17x3124, o17x3098, o17x3796] q17x4f4Part0143
    q17x4f4Part0144 q17x4f4Part0145 q17x4f4Part0146)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0148 : Tree := (.leaf [o17x3525, o17x3345, o17x3154,
    o17x3223, o17x3117, o17x3226, o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0149 : Tree := (.leaf
    [o17x3237,o17x3525,o17x3345,o17x3117,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0150 : Tree := (.leaf
    [o17x3223,o17x3117,o17x3482,o17x3445,o17x3428])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0151 : Tree := (.leaf [o17x3525,o17x3345,o17x3542,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0152 : Tree := (.split [o17x3450, o17x3066, o17x3357,
    o17x3139, o17x3075, o17x3582, o17x3782, o17x3088,
   o17x3794] q17x4f4Part0148 q17x4f4Part0149 q17x4f4Part0150 q17x4f4Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0153 : Tree := (.leaf [o17x3223, o17x3589, o17x3627,
    o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0154 : Tree := (.leaf [o17x3223,o17x3357,o17x3542,o17x3505])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0155 : Tree := (.leaf [o17x3589,o17x3542,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0156 : Tree := (.leaf [o17x3542,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0157 : Tree := (.split [o17x3539, o17x3066, o17x3540,
    o17x3614, o17x3513, o17x3420, o17x3482, o17x3696,
   o17x3445, o17x3626, o17x3697, o17x3446] q17x4f4Part0153 q17x4f4Part0154 q17x4f4Part0155
    q17x4f4Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0158 : Tree := (.leaf [o17x3139, o17x3075, o17x3445,
    o17x3626, o17x3697])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0159 : Tree := (.leaf
    [o17x3379,o17x3345,o17x3139,o17x3782,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0160 : Tree := (.leaf
    [o17x3480,o17x3139,o17x3627,o17x3697,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0161 : Tree := (.leaf [o17x3379,o17x3480,o17x3388,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0162 : Tree := (.split [o17x3539, o17x3066, o17x3540,
    o17x3357, o17x3542, o17x3696, o17x3428, o17x3505] q17x4f4Part0158 q17x4f4Part0159
    q17x4f4Part0160 q17x4f4Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0163 : Tree := (.split [o17x3103, o17x3105, o17x3138,
    o17x3778, o17x3152, o17x3779, o17x3415, o17x3266,
   o17x3560, o17x3074, o17x3120, o17x3634, o17x3591, o17x3517, o17x3777, o17x3784, o17x3795,
   o17x3462, o17x3179, o17x3572] q17x4f4Part0147 q17x4f4Part0152 q17x4f4Part0157
    q17x4f4Part0162)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0164 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0165 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0166 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0167 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0168 : Tree := (.split [o17x3103, o17x3436, o17x3066,
    o17x3779, o17x3320, o17x3669, o17x3686, o17x3688] q17x4f4Part0164 q17x4f4Part0165
    q17x4f4Part0166 q17x4f4Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0169 : Tree := (.leaf [o17x3223, o17x3266, o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0170 : Tree := (.leaf [o17x3778,o17x3266,o17x3591,o17x3635])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0171 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0172 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0173 : Tree := (.split [o17x3103, o17x3066, o17x3779,
    o17x3669, o17x3542, o17x3232, o17x3777, o17x3686,
   o17x3688, o17x3639] q17x4f4Part0169 q17x4f4Part0170 q17x4f4Part0171 q17x4f4Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0174 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0175 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0176 : Tree := (.split [o17x3539, o17x3480, o17x3105,
    o17x3540, o17x3589, o17x3614, o17x3116, o17x3560,
   o17x3627, o17x3513, o17x3120, o17x3604, o17x3482, o17x3486, o17x3696, o17x3683, o17x3797,
   o17x3697, o17x3517, o17x3772, o17x3400, o17x3577, o17x3798, o17x3538, o17x3622] q17x4f4Part0168
    q17x4f4Part0173 q17x4f4Part0174 q17x4f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0177 : Tree := (.leaf [o17x3589, o17x3266, o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0178 : Tree := (.leaf [o17x3266,o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0179 : Tree := (.leaf [o17x3589,o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0180 : Tree := (.leaf [o17x3589,o17x3487,o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0181 : Tree := (.split [o17x3103, o17x3614, o17x3116,
   o17x3120, o17x3634, o17x3697, o17x3538] q17x4f4Part0177 q17x4f4Part0178 q17x4f4Part0179
    q17x4f4Part0180)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0182 : Tree := (.leaf [o17x3614, o17x3266,
   o17x3120, o17x3591, o17x3697])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0183 : Tree := (.leaf [o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0184 : Tree := (.leaf [o17x3614,o17x3442,o17x3697,o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0185 : Tree := (.leaf [o17x3379,o17x3451,o17x3390,o17x3467])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0186 : Tree := (.split [o17x3103, o17x3388, o17x3119,
    o17x3634, o17x3487, o17x3524] q17x4f4Part0182 q17x4f4Part0183 q17x4f4Part0184
    q17x4f4Part0185)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0187 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0188 : Tree := (.leaf [o17x3614, o17x3119])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0189 : Tree := (.leaf
    [o17x3379,o17x3362,o17x3119,o17x3390,o17x3799])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0190 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0191 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0192 : Tree := (.split [o17x3451, o17x3442, o17x3388,
    o17x3527, o17x3467, o17x3538, o17x3487, o17x3524] q17x4f4Part0188 q17x4f4Part0189
    q17x4f4Part0190 q17x4f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0193 : Tree := (.split [o17x3539, o17x3480, o17x3105,
    o17x3540, o17x3778, o17x3502, o17x3152, o17x3779,
   o17x3415, o17x3560, o17x3542, o17x3757, o17x3209, o17x3627, o17x3232, o17x3420, o17x3514,
   o17x3482, o17x3444, o17x3486, o17x3696, o17x3083, o17x3517, o17x3784, o17x3546, o17x3428,
   o17x3672, o17x3400, o17x3505, o17x3462, o17x3639] q17x4f4Part0181 q17x4f4Part0186
    q17x4f4Part0187 q17x4f4Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0194 : Tree := (.split [o17x3375, o17x3143, o17x3438,
    o17x3481, o17x3473, o17x3702, o17x3602, o17x3115,
   o17x3679, o17x3632, o17x3526, o17x3543, o17x3210, o17x3421, o17x3360, o17x3592, o17x3122,
   o17x3785, o17x3786, o17x3787, o17x3788, o17x3687, o17x3640, o17x3699, o17x3789, o17x3790,
   o17x3791, o17x3664, o17x3558, o17x3792, o17x3793, o17x3552] q17x4f4Part0142 q17x4f4Part0163
    q17x4f4Part0176 q17x4f4Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0195 : Tree := (.leaf [o17x3237, o17x3592])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0196 : Tree := (.leaf [o17x3237,o17x3576])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0197 : Tree := (.leaf [o17x3592])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0198 : Tree := (.leaf [o17x3441,o17x3576,o17x3468])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0199 : Tree := (.split [o17x3525, o17x3345, o17x3371,
    o17x3602,
   o17x3139, o17x3075, o17x3423] q17x4f4Part0195 q17x4f4Part0196 q17x4f4Part0197
    q17x4f4Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0202 : Tree := (.leaf [o17x3602])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0204 : Tree := (.split [o17x3525, o17x3345, o17x3371,
    o17x3441, o17x3139, o17x3075, o17x3423, o17x3576,
   o17x3468] q17x4f4Part0200 q17x4f4Part0201 q17x4f4Part0202 q17x4f4Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0205 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0206 : Tree := (.leaf [o17x3388,o17x3423])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0207 : Tree := (.leaf [o17x3388])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0208 : Tree := (.leaf [o17x3388,o17x3423])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0209 : Tree := (.split
    [o17x3379,o17x3345,o17x3480,o17x3481,o17x3486,o17x3696,o17x3576] q17x4f4Part0205
    q17x4f4Part0206 q17x4f4Part0207 q17x4f4Part0208)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0210 : Tree := (.leaf [o17x3525, o17x3480, o17x3371,
    o17x3602, o17x3442, o17x3388, o17x3486, o17x3423,
   o17x3576, o17x3468])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0211 : Tree := (.split [o17x3375, o17x3103, o17x3301,
    o17x3143, o17x3105, o17x3502, o17x3779, o17x3115,
   o17x3266, o17x3357, o17x3560, o17x3753, o17x3543, o17x3210, o17x3634, o17x3421, o17x3782,
   o17x3802, o17x3687, o17x3569, o17x3558] q17x4f4Part0199 q17x4f4Part0204 q17x4f4Part0209
    q17x4f4Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0212 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0213 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0214 : Tree := (.leaf [o17x3480,o17x3388])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0215 : Tree := (.leaf [o17x3381,o17x3480])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0216 : Tree := (.split [] q17x4f4Part0212 q17x4f4Part0213
    q17x4f4Part0214 q17x4f4Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0218 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0219 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0220 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0221 : Tree := (.split [o17x3381,o17x3293] q17x4f4Part0217
    q17x4f4Part0218 q17x4f4Part0219 q17x4f4Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0224 : Tree := (.leaf [o17x3696])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0225 : Tree := (.leaf [o17x3696])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0226 : Tree := (.split [o17x3480,o17x3388] q17x4f4Part0222
    q17x4f4Part0223 q17x4f4Part0224 q17x4f4Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0227 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0228 : Tree := (.split [o17x3375, o17x3103, o17x3525,
    o17x3301, o17x3285, o17x3371, o17x3779, o17x3441,
   o17x3266, o17x3357, o17x3442, o17x3560, o17x3611, o17x3753, o17x3543, o17x3634, o17x3726,
   o17x3423, o17x3576, o17x3561, o17x3569, o17x3716, o17x3468] q17x4f4Part0216 q17x4f4Part0221
    q17x4f4Part0226 q17x4f4Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0230 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0231 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0232 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0233 : Tree := (.split [o17x3231, o17x3301, o17x3105,
    o17x3789] q17x4f4Part0229 q17x4f4Part0230 q17x4f4Part0231 q17x4f4Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0234 : Tree := (.leaf
    [o17x3231,o17x3301,o17x3105,o17x3451,o17x3416])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0235 : Tree := (.leaf [o17x3105,o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0236 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0237 : Tree := (.leaf [o17x3105,o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0238 : Tree := (.leaf [o17x3231,o17x3548])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0239 : Tree := (.split
    [o17x3451,o17x3679,o17x3416,o17x3542,o17x3467,o17x3789] q17x4f4Part0235 q17x4f4Part0236
    q17x4f4Part0237 q17x4f4Part0238)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0240 : Tree := (.leaf
    [o17x3231,o17x3301,o17x3451,o17x3416,o17x3611])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0241 : Tree := (.split [o17x3375, o17x3379, o17x3480,
    o17x3143, o17x3540, o17x3481, o17x3473, o17x3502,
   o17x3779, o17x3602, o17x3115, o17x3357, o17x3442, o17x3560, o17x3362, o17x3209, o17x3388,
   o17x3419, o17x3390, o17x3543, o17x3210, o17x3766, o17x3482, o17x3506, o17x3486, o17x3696,
   o17x3527, o17x3083, o17x3517, o17x3397, o17x3576, o17x3532, o17x3558, o17x3792, o17x3551]
    q17x4f4Part0233 q17x4f4Part0234 q17x4f4Part0239 q17x4f4Part0240)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0242 : Tree := (.leaf [o17x3231, o17x3569, o17x3716])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0243 : Tree := (.leaf [o17x3488,o17x3231])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0244 : Tree := (.leaf [o17x3231,o17x3417,o17x3397,o17x3235])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0245 : Tree := (.leaf [o17x3488,o17x3575,o17x3569,o17x3585])
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0246 : Tree := (.split [o17x3145, o17x3525, o17x3301,
    o17x3381, o17x3480, o17x3285, o17x3371, o17x3451,
   o17x3473, o17x3502, o17x3357, o17x3442, o17x3416, o17x3611, o17x3390, o17x3562, o17x3264,
   o17x3766, o17x3486, o17x3576, o17x3531, o17x3561, o17x3532, o17x3229, o17x3551, o17x3553]
    q17x4f4Part0242 q17x4f4Part0243 q17x4f4Part0244 q17x4f4Part0245)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0247 : Tree := (.split [o17x3539, o17x3142, o17x3695,
    o17x3438, o17x3152, o17x3415, o17x3603, o17x3232,
   o17x3420, o17x3074, o17x3360, o17x3443, o17x3578, o17x3444, o17x3351, o17x3422, o17x3705,
   o17x3352, o17x3546, o17x3800, o17x3507, o17x3690, o17x3714, o17x3373, o17x3769, o17x3129,
   o17x3472, o17x3801, o17x3462, o17x3559, o17x3407, o17x3799, o17x3487, o17x3780, o17x3556]
    q17x4f4Part0211 q17x4f4Part0228 q17x4f4Part0241 q17x4f4Part0246)
/-- Generated certificate helper. -/
noncomputable def q17x4f4Part0248 : Tree := (.split [] q17x4f4Part0084 q17x4f4Part0121
    q17x4f4Part0194 q17x4f4Part0247)

/-- Generated certificate tree. -/
noncomputable def q17x4f4 : Tree := q17x4f4Part0248
theorem okq17x4f4 : (covered 17 dirs17 (2, 1, 4) (0, 0, 1) (1, 1, 0) q17x4f4 |||
  (sunMask% [
      "2z40/8z10/2200000080800000000240000020000000008z16/2z23/8z84/1z89/1z117/2z21/4",
      "z49/1z614/1z29/2000400008008000000001z16/4z10/2z64/8z86/2z108/20008001z79/88z2",
      "0/4z11/8z25/4z698/a0488z36/8z63/2z51/8z38/6z15/4z95/2z73/21z38/2z19/2z18/1z639",
      "/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
