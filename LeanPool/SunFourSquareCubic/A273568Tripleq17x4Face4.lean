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
noncomputable def q17x4f4_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0004 : Tree := (.split [o17x3140, o17x3134] q17x4f4_part_0000
    q17x4f4_part_0001 q17x4f4_part_0002 q17x4f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0009 : Tree := (.split [o17x3152,o17x3090] q17x4f4_part_0005
    q17x4f4_part_0006 q17x4f4_part_0007 q17x4f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0010 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0012 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0013 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0014 : Tree := (.split [o17x3140,o17x3134] q17x4f4_part_0010
    q17x4f4_part_0011 q17x4f4_part_0012 q17x4f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0017 : Tree := (.leaf [o17x3481])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0019 : Tree := (.split [o17x3140,o17x3775] q17x4f4_part_0015
    q17x4f4_part_0016 q17x4f4_part_0017 q17x4f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0020 : Tree := (.split [o17x3103, o17x3104, o17x3237,
    o17x3065, o17x3138, o17x3067, o17x3108,
    o17x3080, o17x3605, o17x3151, o17x3123, o17x3087, o17x3126, o17x3199, o17x3127, o17x3135]
    q17x4f4_part_0004 q17x4f4_part_0009 q17x4f4_part_0014 q17x4f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0021 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0022 : Tree := (.leaf [o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0023 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0024 : Tree := (.leaf [o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0025 : Tree := (.split [o17x3073, o17x3605, o17x3127]
    q17x4f4_part_0021 q17x4f4_part_0022 q17x4f4_part_0023 q17x4f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0027 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0029 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0030 : Tree := (.split [o17x3103,o17x3541,o17x3161,o17x3127]
    q17x4f4_part_0026 q17x4f4_part_0027 q17x4f4_part_0028 q17x4f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0031 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0033 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0035 : Tree := (.split [o17x3103,o17x3541,o17x3127]
    q17x4f4_part_0031 q17x4f4_part_0032 q17x4f4_part_0033 q17x4f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0036 : Tree := (.leaf [o17x3161,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0037 : Tree := (.leaf [o17x3371,o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0038 : Tree := (.leaf [o17x3525,o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0039 : Tree := (.leaf [o17x3371,o17x3161])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0040 : Tree := (.split [o17x3103,o17x3541] q17x4f4_part_0036
    q17x4f4_part_0037 q17x4f4_part_0038 q17x4f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0041 : Tree := (.split [o17x3104, o17x3231, o17x3237,
    o17x3065, o17x3138, o17x3106, o17x3312, o17x3152,
   o17x3072, o17x3077, o17x3544, o17x3582, o17x3206, o17x3087, o17x3640, o17x3214, o17x3169,
   o17x3126, o17x3135, o17x3136] q17x4f4_part_0025 q17x4f4_part_0030 q17x4f4_part_0035
    q17x4f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0042 : Tree := (.leaf [o17x3188, o17x3547])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0043 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0044 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0045 : Tree := (.leaf [o17x3547])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0046 : Tree := (.split [o17x3436, o17x3065, o17x3140,
    o17x3087, o17x3199, o17x3134] q17x4f4_part_0042 q17x4f4_part_0043 q17x4f4_part_0044
    q17x4f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0047 : Tree := (.leaf [o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0049 : Tree := (.leaf [o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0051 : Tree := (.split [o17x3237,o17x3065,o17x3775,o17x3199]
    q17x4f4_part_0047 q17x4f4_part_0048 q17x4f4_part_0049 q17x4f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0052 : Tree := (.leaf [o17x3199,o17x3134])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0053 : Tree := (.leaf [o17x3065,o17x3775,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0054 : Tree := (.leaf [o17x3560,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0055 : Tree := (.leaf [o17x3560,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0056 : Tree := (.split
    [o17x3436,o17x3589,o17x3140,o17x3080,o17x3547,o17x3638] q17x4f4_part_0052 q17x4f4_part_0053
    q17x4f4_part_0054 q17x4f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0057 : Tree := (.leaf [o17x3065,o17x3140,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0058 : Tree := (.leaf [o17x3237,o17x3065,o17x3438,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0059 : Tree := (.leaf [o17x3438,o17x3589,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0060 : Tree := (.leaf [o17x3438,o17x3589,o17x3626,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0061 : Tree := (.split [o17x3560,o17x3544,o17x3080]
    q17x4f4_part_0057 q17x4f4_part_0058 q17x4f4_part_0059 q17x4f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0062 : Tree := (.split [o17x3103, o17x3104, o17x3138,
    o17x3106, o17x3540, o17x3481, o17x3312, o17x3614,
   o17x3632, o17x3120, o17x3543, o17x3604, o17x3605, o17x3151, o17x3302, o17x3776, o17x3664,
   o17x3434] q17x4f4_part_0046 q17x4f4_part_0051 q17x4f4_part_0056 q17x4f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0063 : Tree := (.leaf [o17x3108, o17x3632])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0064 : Tree := (.leaf [o17x3525,o17x3169])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0065 : Tree := (.leaf [o17x3540])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0066 : Tree := (.leaf [o17x3525,o17x3438,o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0067 : Tree := (.split [o17x3104, o17x3065, o17x3481,
    o17x3312, o17x3077, o17x3582, o17x3605] q17x4f4_part_0063 q17x4f4_part_0064 q17x4f4_part_0065
    q17x4f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0068 : Tree := (.leaf [o17x3169])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0069 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0070 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0071 : Tree := (.leaf [o17x3438])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0072 : Tree := (.split
    [o17x3104,o17x3525,o17x3065,o17x3481,o17x3312,o17x3582,o17x3136] q17x4f4_part_0068
    q17x4f4_part_0069 q17x4f4_part_0070 q17x4f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0073 : Tree := (.leaf [o17x3104, o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0074 : Tree := (.leaf [o17x3104,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0075 : Tree := (.leaf [o17x3104,o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0076 : Tree := (.leaf [o17x3104,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0077 : Tree := (.split [o17x3065, o17x3438, o17x3481,
    o17x3312, o17x3632, o17x3360, o17x3592, o17x3688,
   o17x3664, o17x3572] q17x4f4_part_0073 q17x4f4_part_0074 q17x4f4_part_0075 q17x4f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0078 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0080 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0081 : Tree := (.leaf [o17x3664])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0082 : Tree := (.split [o17x3525, o17x3345, o17x3438,
    o17x3481, o17x3312, o17x3357, o17x3632, o17x3360,
   o17x3592, o17x3582] q17x4f4_part_0078 q17x4f4_part_0079 q17x4f4_part_0080 q17x4f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0083 : Tree := (.split [o17x3103, o17x3237, o17x3143,
    o17x3138, o17x3541, o17x3778, o17x3152, o17x3779,
   o17x3071, o17x3120, o17x3543, o17x3544, o17x3475, o17x3226, o17x3352, o17x3640, o17x3780]
    q17x4f4_part_0067 q17x4f4_part_0072 q17x4f4_part_0077 q17x4f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0084 : Tree := (.split [o17x3145, o17x3154, o17x3066,
    o17x3105, o17x3223, o17x3195, o17x3109,
    o17x3115, o17x3205, o17x3266, o17x3139, o17x3117, o17x3209, o17x3603, o17x3232, o17x3074,
    o17x3119, o17x3591, o17x3578, o17x3771, o17x3709, o17x3635, o17x3772, o17x3327, o17x3699,
    o17x3124, o17x3773, o17x3184, o17x3765, o17x3692, o17x3128, o17x3774, o17x3716, o17x3132,
    o17x3728] q17x4f4_part_0020 q17x4f4_part_0041 q17x4f4_part_0062 q17x4f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0085 : Tree := (.leaf [o17x3269, o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0086 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0087 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0088 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0089 : Tree := (.split [o17x3145, o17x3063, o17x3154,
    o17x3066, o17x3105, o17x3138,
   o17x3106, o17x3223, o17x3312, o17x3152, o17x3117, o17x3073, o17x3077, o17x3206, o17x3784,
   o17x3087, o17x3576, o17x3507, o17x3124, o17x3169, o17x3126, o17x3128, o17x3701] q17x4f4_part_0085
    q17x4f4_part_0086 q17x4f4_part_0087 q17x4f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0090 : Tree := (.leaf
    [o17x3269,o17x3375,o17x3236,o17x3063,o17x3079,o17x3245,o17x3206,o17x3354])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0091 : Tree := (.leaf [o17x3269, o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0092 : Tree := (.leaf [o17x3269,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0093 : Tree := (.leaf [o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0094 : Tree := (.leaf [o17x3566])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0095 : Tree := (.split [o17x3154, o17x3066, o17x3106,
    o17x3223, o17x3312, o17x3109] q17x4f4_part_0091 q17x4f4_part_0092 q17x4f4_part_0093
    q17x4f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0096 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0097 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0098 : Tree := (.leaf [o17x3450])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0099 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0100 : Tree := (.split [o17x3236,o17x3154,o17x3233]
    q17x4f4_part_0096 q17x4f4_part_0097 q17x4f4_part_0098 q17x4f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0101 : Tree := (.leaf [o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0105 : Tree := (.split
    [o17x3450,o17x3154,o17x3066,o17x3223,o17x3109,o17x3566] q17x4f4_part_0101 q17x4f4_part_0102
    q17x4f4_part_0103 q17x4f4_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0106 : Tree := (.leaf [o17x3154])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0107 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0108 : Tree := (.leaf [o17x3702,o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0109 : Tree := (.leaf [o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0110 : Tree := (.split
    [o17x3450,o17x3415,o17x3566,o17x3576,o17x3487] q17x4f4_part_0106 q17x4f4_part_0107
    q17x4f4_part_0108 q17x4f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0111 : Tree := (.split [o17x3375, o17x3237, o17x3525,
    o17x3301, o17x3438, o17x3138, o17x3280, o17x3778,
   o17x3152, o17x3779, o17x3206, o17x3784, o17x3530, o17x3447, o17x3507, o17x3124, o17x3549,
   o17x3701] q17x4f4_part_0095 q17x4f4_part_0100 q17x4f4_part_0105 q17x4f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0112 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0113 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0114 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0115 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0116 : Tree := (.leaf [o17x3441,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0117 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0118 : Tree := (.split [o17x3450,o17x3487] q17x4f4_part_0114
    q17x4f4_part_0115 q17x4f4_part_0116 q17x4f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0119 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0120 : Tree := (.split [o17x3375, o17x3063, o17x3525,
    o17x3301, o17x3291, o17x3438, o17x3360, o17x3466,
   o17x3444, o17x3206, o17x3785, o17x3784, o17x3530, o17x3576, o17x3507] q17x4f4_part_0112
    q17x4f4_part_0113 q17x4f4_part_0118 q17x4f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0121 : Tree := (.split [o17x3103, o17x3345, o17x3143,
    o17x3371, o17x3069, o17x3266, o17x3357, o17x3116,
   o17x3139, o17x3071, o17x3616, o17x3544, o17x3634, o17x3771, o17x3781, o17x3582, o17x3326,
   o17x3782, o17x3351, o17x3588, o17x3084, o17x3163, o17x3088, o17x3640, o17x3171, o17x3783,
   o17x3765, o17x3561, o17x3569, o17x3692, o17x3344, o17x3130, o17x3133, o17x3230, o17x3639,
   o17x3179, o17x3728] q17x4f4_part_0089 q17x4f4_part_0090 q17x4f4_part_0111 q17x4f4_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0122 : Tree := (.leaf [o17x3080])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0123 : Tree := (.leaf [o17x3080,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0124 : Tree := (.leaf [o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0125 : Tree := (.leaf [o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0126 : Tree := (.split [o17x3104, o17x3436,
   o17x3669, o17x3117, o17x3627, o17x3703] q17x4f4_part_0122 q17x4f4_part_0123 q17x4f4_part_0124
    q17x4f4_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0127 : Tree := (.leaf [o17x3104,o17x3080])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0128 : Tree := (.leaf [o17x3104,o17x3152])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0129 : Tree := (.leaf [o17x3669,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0130 : Tree := (.leaf [o17x3778,o17x3152,o17x3627,o17x3446])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0131 : Tree := (.split
    [o17x3436,o17x3117,o17x3482,o17x3771,o17x3777,o17x3317] q17x4f4_part_0127 q17x4f4_part_0128
    q17x4f4_part_0129 q17x4f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0132 : Tree := (.leaf [o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0133 : Tree := (.leaf [o17x3117,o17x3777,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0134 : Tree := (.leaf [o17x3539,o17x3320])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0135 : Tree := (.leaf [o17x3539,o17x3320,o17x3777])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0136 : Tree := (.split
    [o17x3436,o17x3669,o17x3627,o17x3482,o17x3400] q17x4f4_part_0132 q17x4f4_part_0133
    q17x4f4_part_0134 q17x4f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0137 : Tree := (.leaf [o17x3436,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0139 : Tree := (.leaf [o17x3436,o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0140 : Tree := (.leaf [o17x3669,o17x3420])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0141 : Tree := (.split
    [o17x3539,o17x3627,o17x3074,o17x3777,o17x3446,o17x3400] q17x4f4_part_0137 q17x4f4_part_0138
    q17x4f4_part_0139 q17x4f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0142 : Tree := (.split [o17x3103, o17x3066,
   o17x3105, o17x3138, o17x3223, o17x3540, o17x3589, o17x3779, o17x3614, o17x3266, o17x3139,
   o17x3560, o17x3513, o17x3120, o17x3604, o17x3634, o17x3591, o17x3696, o17x3445, o17x3626,
   o17x3697, o17x3517, o17x3635, o17x3688, o17x3794, o17x3622] q17x4f4_part_0126 q17x4f4_part_0131
    q17x4f4_part_0136 q17x4f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0143 : Tree := (.leaf [o17x3154, o17x3614, o17x3205,
    o17x3688, o17x3317, o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0144 : Tree := (.leaf [o17x3154,o17x3614,o17x3357,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0145 : Tree := (.leaf
    [o17x3539,o17x3420,o17x3688,o17x3446,o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0146 : Tree := (.leaf [o17x3539,o17x3357,o17x3482])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0147 : Tree := (.split [o17x3066, o17x3223, o17x3540,
    o17x3139, o17x3117,
   o17x3075, o17x3604, o17x3445, o17x3697, o17x3635, o17x3124, o17x3098, o17x3796] q17x4f4_part_0143
    q17x4f4_part_0144 q17x4f4_part_0145 q17x4f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0148 : Tree := (.leaf [o17x3525, o17x3345, o17x3154,
    o17x3223, o17x3117, o17x3226, o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0149 : Tree := (.leaf
    [o17x3237,o17x3525,o17x3345,o17x3117,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0150 : Tree := (.leaf
    [o17x3223,o17x3117,o17x3482,o17x3445,o17x3428])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0151 : Tree := (.leaf [o17x3525,o17x3345,o17x3542,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0152 : Tree := (.split [o17x3450, o17x3066, o17x3357,
    o17x3139, o17x3075, o17x3582, o17x3782, o17x3088,
   o17x3794] q17x4f4_part_0148 q17x4f4_part_0149 q17x4f4_part_0150 q17x4f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0153 : Tree := (.leaf [o17x3223, o17x3589, o17x3627,
    o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0154 : Tree := (.leaf [o17x3223,o17x3357,o17x3542,o17x3505])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0155 : Tree := (.leaf [o17x3589,o17x3542,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0156 : Tree := (.leaf [o17x3542,o17x3627,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0157 : Tree := (.split [o17x3539, o17x3066, o17x3540,
    o17x3614, o17x3513, o17x3420, o17x3482, o17x3696,
   o17x3445, o17x3626, o17x3697, o17x3446] q17x4f4_part_0153 q17x4f4_part_0154 q17x4f4_part_0155
    q17x4f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0158 : Tree := (.leaf [o17x3139, o17x3075, o17x3445,
    o17x3626, o17x3697])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0159 : Tree := (.leaf
    [o17x3379,o17x3345,o17x3139,o17x3782,o17x3351])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0160 : Tree := (.leaf
    [o17x3480,o17x3139,o17x3627,o17x3697,o17x3400])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0161 : Tree := (.leaf [o17x3379,o17x3480,o17x3388,o17x3626])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0162 : Tree := (.split [o17x3539, o17x3066, o17x3540,
    o17x3357, o17x3542, o17x3696, o17x3428, o17x3505] q17x4f4_part_0158 q17x4f4_part_0159
    q17x4f4_part_0160 q17x4f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0163 : Tree := (.split [o17x3103, o17x3105, o17x3138,
    o17x3778, o17x3152, o17x3779, o17x3415, o17x3266,
   o17x3560, o17x3074, o17x3120, o17x3634, o17x3591, o17x3517, o17x3777, o17x3784, o17x3795,
   o17x3462, o17x3179, o17x3572] q17x4f4_part_0147 q17x4f4_part_0152 q17x4f4_part_0157
    q17x4f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0164 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0165 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0166 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0167 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0168 : Tree := (.split [o17x3103, o17x3436, o17x3066,
    o17x3779, o17x3320, o17x3669, o17x3686, o17x3688] q17x4f4_part_0164 q17x4f4_part_0165
    q17x4f4_part_0166 q17x4f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0169 : Tree := (.leaf [o17x3223, o17x3266, o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0170 : Tree := (.leaf [o17x3778,o17x3266,o17x3591,o17x3635])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0171 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0172 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0173 : Tree := (.split [o17x3103, o17x3066, o17x3779,
    o17x3669, o17x3542, o17x3232, o17x3777, o17x3686,
   o17x3688, o17x3639] q17x4f4_part_0169 q17x4f4_part_0170 q17x4f4_part_0171 q17x4f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0174 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0175 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0176 : Tree := (.split [o17x3539, o17x3480, o17x3105,
    o17x3540, o17x3589, o17x3614, o17x3116, o17x3560,
   o17x3627, o17x3513, o17x3120, o17x3604, o17x3482, o17x3486, o17x3696, o17x3683, o17x3797,
   o17x3697, o17x3517, o17x3772, o17x3400, o17x3577, o17x3798, o17x3538, o17x3622] q17x4f4_part_0168
    q17x4f4_part_0173 q17x4f4_part_0174 q17x4f4_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0177 : Tree := (.leaf [o17x3589, o17x3266, o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0178 : Tree := (.leaf [o17x3266,o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0179 : Tree := (.leaf [o17x3589,o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0180 : Tree := (.leaf [o17x3589,o17x3487,o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0181 : Tree := (.split [o17x3103, o17x3614, o17x3116,
   o17x3120, o17x3634, o17x3697, o17x3538] q17x4f4_part_0177 q17x4f4_part_0178 q17x4f4_part_0179
    q17x4f4_part_0180)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0182 : Tree := (.leaf [o17x3614, o17x3266,
   o17x3120, o17x3591, o17x3697])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0183 : Tree := (.leaf [o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0184 : Tree := (.leaf [o17x3614,o17x3442,o17x3697,o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0185 : Tree := (.leaf [o17x3379,o17x3451,o17x3390,o17x3467])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0186 : Tree := (.split [o17x3103, o17x3388, o17x3119,
    o17x3634, o17x3487, o17x3524] q17x4f4_part_0182 q17x4f4_part_0183 q17x4f4_part_0184
    q17x4f4_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0187 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0188 : Tree := (.leaf [o17x3614, o17x3119])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0189 : Tree := (.leaf
    [o17x3379,o17x3362,o17x3119,o17x3390,o17x3799])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0190 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0191 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0192 : Tree := (.split [o17x3451, o17x3442, o17x3388,
    o17x3527, o17x3467, o17x3538, o17x3487, o17x3524] q17x4f4_part_0188 q17x4f4_part_0189
    q17x4f4_part_0190 q17x4f4_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0193 : Tree := (.split [o17x3539, o17x3480, o17x3105,
    o17x3540, o17x3778, o17x3502, o17x3152, o17x3779,
   o17x3415, o17x3560, o17x3542, o17x3757, o17x3209, o17x3627, o17x3232, o17x3420, o17x3514,
   o17x3482, o17x3444, o17x3486, o17x3696, o17x3083, o17x3517, o17x3784, o17x3546, o17x3428,
   o17x3672, o17x3400, o17x3505, o17x3462, o17x3639] q17x4f4_part_0181 q17x4f4_part_0186
    q17x4f4_part_0187 q17x4f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0194 : Tree := (.split [o17x3375, o17x3143, o17x3438,
    o17x3481, o17x3473, o17x3702, o17x3602, o17x3115,
   o17x3679, o17x3632, o17x3526, o17x3543, o17x3210, o17x3421, o17x3360, o17x3592, o17x3122,
   o17x3785, o17x3786, o17x3787, o17x3788, o17x3687, o17x3640, o17x3699, o17x3789, o17x3790,
   o17x3791, o17x3664, o17x3558, o17x3792, o17x3793, o17x3552] q17x4f4_part_0142 q17x4f4_part_0163
    q17x4f4_part_0176 q17x4f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0195 : Tree := (.leaf [o17x3237, o17x3592])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0196 : Tree := (.leaf [o17x3237,o17x3576])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0197 : Tree := (.leaf [o17x3592])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0198 : Tree := (.leaf [o17x3441,o17x3576,o17x3468])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0199 : Tree := (.split [o17x3525, o17x3345, o17x3371,
    o17x3602,
   o17x3139, o17x3075, o17x3423] q17x4f4_part_0195 q17x4f4_part_0196 q17x4f4_part_0197
    q17x4f4_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0202 : Tree := (.leaf [o17x3602])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0204 : Tree := (.split [o17x3525, o17x3345, o17x3371,
    o17x3441, o17x3139, o17x3075, o17x3423, o17x3576,
   o17x3468] q17x4f4_part_0200 q17x4f4_part_0201 q17x4f4_part_0202 q17x4f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0205 : Tree := (.leaf [o17x3139])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0206 : Tree := (.leaf [o17x3388,o17x3423])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0207 : Tree := (.leaf [o17x3388])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0208 : Tree := (.leaf [o17x3388,o17x3423])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0209 : Tree := (.split
    [o17x3379,o17x3345,o17x3480,o17x3481,o17x3486,o17x3696,o17x3576] q17x4f4_part_0205
    q17x4f4_part_0206 q17x4f4_part_0207 q17x4f4_part_0208)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0210 : Tree := (.leaf [o17x3525, o17x3480, o17x3371,
    o17x3602, o17x3442, o17x3388, o17x3486, o17x3423,
   o17x3576, o17x3468])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0211 : Tree := (.split [o17x3375, o17x3103, o17x3301,
    o17x3143, o17x3105, o17x3502, o17x3779, o17x3115,
   o17x3266, o17x3357, o17x3560, o17x3753, o17x3543, o17x3210, o17x3634, o17x3421, o17x3782,
   o17x3802, o17x3687, o17x3569, o17x3558] q17x4f4_part_0199 q17x4f4_part_0204 q17x4f4_part_0209
    q17x4f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0212 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0213 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0214 : Tree := (.leaf [o17x3480,o17x3388])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0215 : Tree := (.leaf [o17x3381,o17x3480])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0216 : Tree := (.split [] q17x4f4_part_0212 q17x4f4_part_0213
    q17x4f4_part_0214 q17x4f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0218 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0219 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0220 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0221 : Tree := (.split [o17x3381,o17x3293] q17x4f4_part_0217
    q17x4f4_part_0218 q17x4f4_part_0219 q17x4f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0224 : Tree := (.leaf [o17x3696])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0225 : Tree := (.leaf [o17x3696])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0226 : Tree := (.split [o17x3480,o17x3388] q17x4f4_part_0222
    q17x4f4_part_0223 q17x4f4_part_0224 q17x4f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0227 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0228 : Tree := (.split [o17x3375, o17x3103, o17x3525,
    o17x3301, o17x3285, o17x3371, o17x3779, o17x3441,
   o17x3266, o17x3357, o17x3442, o17x3560, o17x3611, o17x3753, o17x3543, o17x3634, o17x3726,
   o17x3423, o17x3576, o17x3561, o17x3569, o17x3716, o17x3468] q17x4f4_part_0216 q17x4f4_part_0221
    q17x4f4_part_0226 q17x4f4_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0230 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0231 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0232 : Tree := (.leaf [o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0233 : Tree := (.split [o17x3231, o17x3301, o17x3105,
    o17x3789] q17x4f4_part_0229 q17x4f4_part_0230 q17x4f4_part_0231 q17x4f4_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0234 : Tree := (.leaf
    [o17x3231,o17x3301,o17x3105,o17x3451,o17x3416])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0235 : Tree := (.leaf [o17x3105,o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0236 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0237 : Tree := (.leaf [o17x3105,o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0238 : Tree := (.leaf [o17x3231,o17x3548])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0239 : Tree := (.split
    [o17x3451,o17x3679,o17x3416,o17x3542,o17x3467,o17x3789] q17x4f4_part_0235 q17x4f4_part_0236
    q17x4f4_part_0237 q17x4f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0240 : Tree := (.leaf
    [o17x3231,o17x3301,o17x3451,o17x3416,o17x3611])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0241 : Tree := (.split [o17x3375, o17x3379, o17x3480,
    o17x3143, o17x3540, o17x3481, o17x3473, o17x3502,
   o17x3779, o17x3602, o17x3115, o17x3357, o17x3442, o17x3560, o17x3362, o17x3209, o17x3388,
   o17x3419, o17x3390, o17x3543, o17x3210, o17x3766, o17x3482, o17x3506, o17x3486, o17x3696,
   o17x3527, o17x3083, o17x3517, o17x3397, o17x3576, o17x3532, o17x3558, o17x3792, o17x3551]
    q17x4f4_part_0233 q17x4f4_part_0234 q17x4f4_part_0239 q17x4f4_part_0240)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0242 : Tree := (.leaf [o17x3231, o17x3569, o17x3716])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0243 : Tree := (.leaf [o17x3488,o17x3231])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0244 : Tree := (.leaf [o17x3231,o17x3417,o17x3397,o17x3235])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0245 : Tree := (.leaf [o17x3488,o17x3575,o17x3569,o17x3585])
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0246 : Tree := (.split [o17x3145, o17x3525, o17x3301,
    o17x3381, o17x3480, o17x3285, o17x3371, o17x3451,
   o17x3473, o17x3502, o17x3357, o17x3442, o17x3416, o17x3611, o17x3390, o17x3562, o17x3264,
   o17x3766, o17x3486, o17x3576, o17x3531, o17x3561, o17x3532, o17x3229, o17x3551, o17x3553]
    q17x4f4_part_0242 q17x4f4_part_0243 q17x4f4_part_0244 q17x4f4_part_0245)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0247 : Tree := (.split [o17x3539, o17x3142, o17x3695,
    o17x3438, o17x3152, o17x3415, o17x3603, o17x3232,
   o17x3420, o17x3074, o17x3360, o17x3443, o17x3578, o17x3444, o17x3351, o17x3422, o17x3705,
   o17x3352, o17x3546, o17x3800, o17x3507, o17x3690, o17x3714, o17x3373, o17x3769, o17x3129,
   o17x3472, o17x3801, o17x3462, o17x3559, o17x3407, o17x3799, o17x3487, o17x3780, o17x3556]
    q17x4f4_part_0211 q17x4f4_part_0228 q17x4f4_part_0241 q17x4f4_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x4f4_part_0248 : Tree := (.split [] q17x4f4_part_0084 q17x4f4_part_0121
    q17x4f4_part_0194 q17x4f4_part_0247)

/-- Generated certificate tree. -/
noncomputable def q17x4f4 : Tree := q17x4f4_part_0248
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
