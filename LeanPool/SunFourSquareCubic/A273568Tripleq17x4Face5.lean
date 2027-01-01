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


/-- Subdivision tree `q17x4f5` for the tripleq17x4face5 case. -/
noncomputable def q17x4f5_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0001 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0004 : Tree := (.split [o17x3150, o17x3153] q17x4f5_part_0000
    q17x4f5_part_0001 q17x4f5_part_0002 q17x4f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0005 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0008 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0009 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0010 : Tree := (.split [o17x3150,o17x3153] q17x4f5_part_0006
    q17x4f5_part_0007 q17x4f5_part_0008 q17x4f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0011 : Tree := (.leaf [o17x3150,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0012 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0013 : Tree := (.leaf [o17x3150,o17x3511])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0014 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0015 : Tree := (.split [o17x3258] q17x4f5_part_0011
    q17x4f5_part_0012 q17x4f5_part_0013 q17x4f5_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0016 : Tree := (.split [o17x3219, o17x3104, o17x3186,
    o17x3325,
    o17x3239, o17x3107, o17x3312, o17x3156, o17x3111, o17x3342, o17x3114, o17x3320, o17x3158,
    o17x3218, o17x3159, o17x3278, o17x3361, o17x3149, o17x3224, o17x3080, o17x3225, o17x3302,
    o17x3337, o17x3333, o17x3318, o17x3268, o17x3299, o17x3522, o17x3655, o17x3811, o17x3812]
    q17x4f5_part_0004 q17x4f5_part_0005 q17x4f5_part_0010 q17x4f5_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0017 : Tree := (.leaf [o17x3186, o17x3312, o17x3815,
    o17x3295, o17x3342,
   o17x3149, o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0018 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0019 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0021 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0022 : Tree := (.split
    [o17x3186,o17x3312,o17x3815,o17x3295,o17x3149,o17x3304] q17x4f5_part_0018 q17x4f5_part_0019
    q17x4f5_part_0020 q17x4f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0023 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0024 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0025 : Tree := (.leaf [o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0026 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0027 : Tree := (.split [o17x3312, o17x3342, o17x3140,
    o17x3149, o17x3302, o17x3337, o17x3618, o17x3655] q17x4f5_part_0023 q17x4f5_part_0024
    q17x4f5_part_0025 q17x4f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0028 : Tree := (.leaf [o17x3186, o17x3312, o17x3149,
   o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0029 : Tree := (.leaf [o17x3272,o17x3149,o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0030 : Tree := (.leaf [o17x3325,o17x3140,o17x3302,o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0031 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0032 : Tree := (.split [o17x3815, o17x3295, o17x3342,
    o17x3492, o17x3655] q17x4f5_part_0028 q17x4f5_part_0029 q17x4f5_part_0030 q17x4f5_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0033 : Tree := (.split [o17x3219, o17x3104, o17x3258,
    o17x3155, o17x3239, o17x3107, o17x3813, o17x3181,
   o17x3241, o17x3111, o17x3320, o17x3310, o17x3159, o17x3278, o17x3361, o17x3708, o17x3243,
   o17x3224, o17x3188, o17x3298, o17x3333, o17x3338, o17x3165, o17x3318, o17x3339, o17x3755,
   o17x3299, o17x3814, o17x3596] q17x4f5_part_0017 q17x4f5_part_0022 q17x4f5_part_0027
    q17x4f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0034 : Tree := (.leaf [o17x3378, o17x3217, o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0035 : Tree := (.leaf [o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0036 : Tree := (.leaf [o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0037 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0038 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0039 : Tree := (.split [o17x3189,o17x3144,o17x3136]
    q17x4f5_part_0035 q17x4f5_part_0036 q17x4f5_part_0037 q17x4f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0040 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0041 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0042 : Tree := (.split [o17x3219, o17x3150, o17x3613,
    o17x3633, o17x3325, o17x3511, o17x3112, o17x3342,
   o17x3114, o17x3320, o17x3158, o17x3615, o17x3816, o17x3817, o17x3392, o17x3818, o17x3080,
   o17x3225, o17x3819, o17x3338, o17x3268, o17x3595] q17x4f5_part_0034 q17x4f5_part_0039
    q17x4f5_part_0040 q17x4f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0043 : Tree := (.leaf [o17x3104, o17x3258, o17x3312,
   o17x3112])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0044 : Tree := (.leaf
    [o17x3104,o17x3258,o17x3292,o17x3298,o17x3339])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0045 : Tree := (.leaf [o17x3435,o17x3112])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0046 : Tree := (.leaf
    [o17x3292,o17x3078,o17x3339,o17x3829,o17x3811])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0047 : Tree := (.split [o17x3219, o17x3613,
   o17x3633, o17x3325, o17x3239, o17x3827, o17x3511, o17x3144, o17x3111, o17x3392, o17x3080,
   o17x3333, o17x3338, o17x3828, o17x3618, o17x3597] q17x4f5_part_0043 q17x4f5_part_0044
    q17x4f5_part_0045 q17x4f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0048 : Tree := (.leaf [o17x3325, o17x3295, o17x3333,
    o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0049 : Tree := (.leaf [o17x3295,o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0050 : Tree := (.leaf [o17x3325,o17x3511,o17x3333,o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0051 : Tree := (.leaf [o17x3368,o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0052 : Tree := (.split [o17x3272, o17x3219, o17x3613,
    o17x3155, o17x3292, o17x3239, o17x3815, o17x3241,
   o17x3111, o17x3830, o17x3338, o17x3339] q17x4f5_part_0048 q17x4f5_part_0049 q17x4f5_part_0050
    q17x4f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0053 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0055 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0056 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0057 : Tree := (.split [o17x3435, o17x3219, o17x3613,
    o17x3633, o17x3827, o17x3511, o17x3111, o17x3471,
   o17x3080, o17x3618] q17x4f5_part_0053 q17x4f5_part_0054 q17x4f5_part_0055 q17x4f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0058 : Tree := (.leaf [o17x3435, o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0059 : Tree := (.leaf [o17x3368,o17x3459])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0060 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0061 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0062 : Tree := (.split [o17x3272, o17x3219, o17x3292,
    o17x3624, o17x3827, o17x3511, o17x3144, o17x3111,
   o17x3830, o17x3391, o17x3831, o17x3339, o17x3829, o17x3828] q17x4f5_part_0058 q17x4f5_part_0059
    q17x4f5_part_0060 q17x4f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0063 : Tree := (.split [o17x3189, o17x3820, o17x3625,
    o17x3294, o17x3342, o17x3159, o17x3278, o17x3615,
   o17x3821, o17x3708, o17x3663, o17x3224, o17x3454, o17x3817, o17x3667, o17x3818, o17x3246,
   o17x3819, o17x3822, o17x3518, o17x3823, o17x3337, o17x3824, o17x3268, o17x3299, o17x3814,
   o17x3596, o17x3825, o17x3730, o17x3620, o17x3655, o17x3826] q17x4f5_part_0047 q17x4f5_part_0052
    q17x4f5_part_0057 q17x4f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0064 : Tree := (.split [o17x3334, o17x3222, o17x3281,
    o17x3146, o17x3437, o17x3238, o17x3343,
    o17x3653, o17x3113, o17x3682, o17x3330, o17x3277, o17x3242, o17x3335, o17x3657, o17x3493,
    o17x3331, o17x3329, o17x3658, o17x3211, o17x3508, o17x3668, o17x3336, o17x3322, o17x3803,
    o17x3804, o17x3148, o17x3805, o17x3806, o17x3249, o17x3807, o17x3662, o17x3619, o17x3261,
    o17x3808, o17x3809, o17x3810, o17x3661] q17x4f5_part_0016 q17x4f5_part_0033 q17x4f5_part_0042
    q17x4f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0065 : Tree := (.leaf [o17x3219, o17x3153, o17x3186,
    o17x3108, o17x3653, o17x3149,
   o17x3160, o17x3302, o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0066 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0067 : Tree := (.leaf [o17x3287])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0068 : Tree := (.leaf [o17x3222])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0069 : Tree := (.leaf [o17x3287])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0070 : Tree := (.split [o17x3368, o17x3273, o17x3237,
    o17x3290, o17x3291, o17x3293, o17x3108, o17x3267,
   o17x3160] q17x4f5_part_0066 q17x4f5_part_0067 q17x4f5_part_0068 q17x4f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0071 : Tree := (.leaf [o17x3186, o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0072 : Tree := (.leaf [o17x3708,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0073 : Tree := (.leaf [o17x3708])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0074 : Tree := (.leaf [o17x3708,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0075 : Tree := (.split [o17x3368, o17x3222, o17x3653,
    o17x3111, o17x3335, o17x3243, o17x3073, o17x3160,
   o17x3331, o17x3837] q17x4f5_part_0071 q17x4f5_part_0072 q17x4f5_part_0073 q17x4f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0076 : Tree := (.leaf [o17x3290, o17x3222])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0077 : Tree := (.leaf [o17x3290,o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0078 : Tree := (.leaf [o17x3222,o17x3756])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0079 : Tree := (.leaf [o17x3290])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0080 : Tree := (.split [o17x3368, o17x3293, o17x3111,
    o17x3287, o17x3335, o17x3803, o17x3837, o17x3721] q17x4f5_part_0076 q17x4f5_part_0077
    q17x4f5_part_0078 q17x4f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0081 : Tree := (.split [o17x3236, o17x3678, o17x3155,
    o17x3137, o17x3238, o17x3820,
   o17x3239, o17x3182, o17x3453, o17x3240, o17x3815, o17x3241, o17x3295, o17x3110, o17x3277,
   o17x3274, o17x3245, o17x3188, o17x3518, o17x3347, o17x3298, o17x3249, o17x3165, o17x3299,
   o17x3607, o17x3252] q17x4f5_part_0065 q17x4f5_part_0070 q17x4f5_part_0075 q17x4f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0082 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0083 : Tree := (.leaf [o17x3300])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0084 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0085 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0086 : Tree := (.split [o17x3368, o17x3237, o17x3820,
    o17x3110, o17x3318] q17x4f5_part_0082 q17x4f5_part_0083 q17x4f5_part_0084 q17x4f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0087 : Tree := (.leaf [o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0088 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0089 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0090 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0091 : Tree := (.split
    [o17x3237,o17x3301,o17x3285,o17x3239,o17x3399] q17x4f5_part_0087 q17x4f5_part_0088
    q17x4f5_part_0089 q17x4f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0092 : Tree := (.leaf [o17x3237,
   o17x3318])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0093 : Tree := (.leaf [o17x3237,o17x3318])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0094 : Tree := (.leaf [o17x3837])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0096 : Tree := (.split [o17x3368, o17x3820, o17x3239,
    o17x3182, o17x3453, o17x3265, o17x3399] q17x4f5_part_0092 q17x4f5_part_0093 q17x4f5_part_0094
    q17x4f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0097 : Tree := (.leaf [o17x3237,o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0098 : Tree := (.leaf [o17x3237,o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0099 : Tree := (.leaf [o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0101 : Tree := (.split [o17x3488,o17x3301,o17x3285,o17x3399]
    q17x4f5_part_0097 q17x4f5_part_0098 q17x4f5_part_0099 q17x4f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0102 : Tree := (.split [o17x3236, o17x3273, o17x3290,
    o17x3291, o17x3155, o17x3137, o17x3238, o17x3293,
   o17x3240, o17x3815, o17x3241, o17x3295, o17x3287, o17x3267, o17x3203, o17x3274, o17x3296,
   o17x3275, o17x3081, o17x3495, o17x3279, o17x3347, o17x3298, o17x3233, o17x3723, o17x3299,
   o17x3607] q17x4f5_part_0086 q17x4f5_part_0091 q17x4f5_part_0096 q17x4f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0103 : Tree := (.leaf [o17x3708, o17x3188, o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0104 : Tree := (.leaf [o17x3236,o17x3756,o17x3188,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0105 : Tree := (.leaf [o17x3708,o17x3829,o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0106 : Tree := (.leaf [o17x3488,o17x3756,o17x3829])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0107 : Tree := (.split [o17x3222, o17x3146, o17x3239,
    o17x3343, o17x3815,
   o17x3295, o17x3111, o17x3331, o17x3823, o17x3347, o17x3298, o17x3805, o17x3249] q17x4f5_part_0103
    q17x4f5_part_0104 q17x4f5_part_0105 q17x4f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0108 : Tree := (.leaf [o17x3236, o17x3222, o17x3146,
    o17x3239, o17x3111, o17x3331, o17x3188])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0109 : Tree := (.leaf
    [o17x3290,o17x3291,o17x3239,o17x3287,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0110 : Tree := (.leaf
    [o17x3222,o17x3146,o17x3239,o17x3829,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0111 : Tree := (.leaf
    [o17x3290,o17x3222,o17x3291,o17x3287,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0112 : Tree := (.split [o17x3488, o17x3240, o17x3815,
    o17x3295, o17x3756, o17x3279, o17x3347, o17x3298,
   o17x3460] q17x4f5_part_0108 q17x4f5_part_0109 q17x4f5_part_0110 q17x4f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0113 : Tree := (.leaf [o17x3111, o17x3342, o17x3708,
    o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0114 : Tree := (.leaf [o17x3295,o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0115 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0116 : Tree := (.leaf [o17x3469,o17x3342])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0117 : Tree := (.split [o17x3488, o17x3219, o17x3146,
    o17x3815, o17x3756, o17x3818, o17x3822, o17x3347,
   o17x3829, o17x3323, o17x3839] q17x4f5_part_0113 q17x4f5_part_0114 q17x4f5_part_0115
    q17x4f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0118 : Tree := (.leaf [o17x3295, o17x3822, o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0119 : Tree := (.leaf [o17x3290,o17x3291,o17x3295,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0120 : Tree := (.leaf [o17x3219,o17x3469,o17x3822,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0121 : Tree := (.leaf [o17x3219,o17x3469,o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0122 : Tree := (.split [o17x3488, o17x3222, o17x3815,
    o17x3384, o17x3756, o17x3347, o17x3298, o17x3748,
   o17x3829, o17x3460] q17x4f5_part_0118 q17x4f5_part_0119 q17x4f5_part_0120 q17x4f5_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0123 : Tree := (.split [o17x3368, o17x3678, o17x3155,
    o17x3820, o17x3311, o17x3182, o17x3453, o17x3653,
   o17x3500, o17x3830, o17x3821, o17x3335, o17x3274, o17x3346, o17x3391, o17x3454, o17x3667,
   o17x3515, o17x3819, o17x3803, o17x3495, o17x3837, o17x3831, o17x3824, o17x3268, o17x3459,
   o17x3838, o17x3465, o17x3733] q17x4f5_part_0107 q17x4f5_part_0112 q17x4f5_part_0117
    q17x4f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0124 : Tree := (.leaf [o17x3453,
   o17x3803, o17x3837])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0125 : Tree := (.leaf [o17x3273,o17x3453,o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0126 : Tree := (.leaf [o17x3501,o17x3453,o17x3837,o17x3742])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0127 : Tree := (.leaf [o17x3301,o17x3837,o17x3742])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0128 : Tree := (.split [o17x3678,
   o17x3820, o17x3182, o17x3295, o17x3287, o17x3756, o17x3711, o17x3840] q17x4f5_part_0124
    q17x4f5_part_0125 q17x4f5_part_0126 q17x4f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0129 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0131 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0132 : Tree := (.leaf [o17x3386])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0133 : Tree := (.split [o17x3273, o17x3301, o17x3241,
    o17x3295, o17x3203, o17x3711, o17x3233, o17x3723,
   o17x3840, o17x3521] q17x4f5_part_0129 q17x4f5_part_0130 q17x4f5_part_0131 q17x4f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0134 : Tree := (.leaf [o17x3820, o17x3453, o17x3295,
    o17x3663, o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0135 : Tree := (.leaf
    [o17x3301,o17x3451,o17x3820,o17x3295,o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0136 : Tree := (.leaf [o17x3451,o17x3820,o17x3384])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0137 : Tree := (.leaf [o17x3301,o17x3451,o17x3384,o17x3251])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0138 : Tree := (.split [o17x3678, o17x3501, o17x3287,
    o17x3756, o17x3358, o17x3837, o17x3427, o17x3742] q17x4f5_part_0134 q17x4f5_part_0135
    q17x4f5_part_0136 q17x4f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0139 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0140 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0142 : Tree := (.leaf [o17x3371,o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0143 : Tree := (.split [o17x3678, o17x3301, o17x3202,
    o17x3386, o17x3756, o17x3350, o17x3358, o17x3466,
   o17x3251, o17x3742] q17x4f5_part_0139 q17x4f5_part_0140 q17x4f5_part_0141 q17x4f5_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0144 : Tree := (.split [o17x3488, o17x3290, o17x3291,
    o17x3155, o17x3311, o17x3293, o17x3240, o17x3815,
   o17x3500, o17x3830, o17x3243, o17x3244, o17x3274, o17x3346, o17x3391, o17x3454, o17x3515,
   o17x3296, o17x3764, o17x3495, o17x3279, o17x3347, o17x3298, o17x3731, o17x3732, o17x3748,
   o17x3424, o17x3354, o17x3399, o17x3465, o17x3761, o17x3460, o17x3733] q17x4f5_part_0128
    q17x4f5_part_0133 q17x4f5_part_0138 q17x4f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0145 : Tree := (.split [o17x3272, o17x3189, o17x3292,
    o17x3294, o17x3414, o17x3159, o17x3361, o17x3314,
   o17x3315, o17x3668, o17x3510, o17x3499, o17x3832, o17x3297, o17x3833, o17x3504, o17x3303,
   o17x3834, o17x3807, o17x3677, o17x3835, o17x3339, o17x3836, o17x3304, o17x3720, o17x3730,
   o17x3355, o17x3744] q17x4f5_part_0081 q17x4f5_part_0102 q17x4f5_part_0123 q17x4f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0146 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0147 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0148 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0149 : Tree := (.leaf [o17x3243,o17x3347])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0150 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0151 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0152 : Tree := (.split [o17x3451, o17x3625, o17x3240,
    o17x3815, o17x3414, o17x3748, o17x3807, o17x3713] q17x4f5_part_0148 q17x4f5_part_0149
    q17x4f5_part_0150 q17x4f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0153 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0154 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0155 : Tree := (.split [o17x3219, o17x3678, o17x3189,
   o17x3469, o17x3437, o17x3820, o17x3294, o17x3500, o17x3821, o17x3756, o17x3707, o17x3491,
   o17x3667, o17x3822, o17x3844, o17x3660, o17x3845, o17x3828, o17x3846, o17x3730] q17x4f5_part_0147
    q17x4f5_part_0152 q17x4f5_part_0153 q17x4f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0156 : Tree := (.leaf [o17x3155, o17x3361])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0157 : Tree := (.leaf [o17x3155,o17x3361,o17x3848])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0158 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0159 : Tree := (.leaf [o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0160 : Tree := (.split [o17x3219, o17x3678, o17x3291,
    o17x3294, o17x3815, o17x3346, o17x3466, o17x3347,
   o17x3298] q17x4f5_part_0156 q17x4f5_part_0157 q17x4f5_part_0158 q17x4f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0161 : Tree := (.leaf [o17x3301, o17x3155, o17x3361])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0162 : Tree := (.leaf [o17x3273,o17x3301,o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0163 : Tree := (.leaf [o17x3219,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0164 : Tree := (.leaf [o17x3219,o17x3273,o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0165 : Tree := (.split [o17x3678, o17x3290, o17x3291,
    o17x3202, o17x3293, o17x3815, o17x3350, o17x3346,
   o17x3848, o17x3832, o17x3298] q17x4f5_part_0161 q17x4f5_part_0162 q17x4f5_part_0163
    q17x4f5_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0166 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0167 : Tree := (.leaf [o17x3678, o17x3291, o17x3294,
    o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0168 : Tree := (.leaf
    [o17x3678,o17x3290,o17x3291,o17x3371,o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0169 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0170 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0171 : Tree := (.split [o17x3219, o17x3273, o17x3202,
    o17x3383, o17x3466, o17x3725, o17x3485, o17x3397,
   o17x3497] q17x4f5_part_0167 q17x4f5_part_0168 q17x4f5_part_0169 q17x4f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0172 : Tree := (.split [o17x3189, o17x3451, o17x3240,
    o17x3414, o17x3500, o17x3739, o17x3756, o17x3587,
   o17x3243, o17x3491, o17x3764, o17x3565, o17x3494, o17x3495, o17x3731, o17x3732, o17x3748,
   o17x3399, o17x3807, o17x3847, o17x3713, o17x3845, o17x3568, o17x3498, o17x3761, o17x3730]
    q17x4f5_part_0160 q17x4f5_part_0165 q17x4f5_part_0166 q17x4f5_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0173 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0174 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0175 : Tree := (.split [o17x3272, o17x3488, o17x3501,
    o17x3292, o17x3311, o17x3452, o17x3384, o17x3656,
   o17x3244, o17x3454, o17x3515, o17x3493, o17x3296, o17x3841, o17x3833, o17x3829, o17x3742,
   o17x3842, o17x3750, o17x3843, o17x3465, o17x3460] q17x4f5_part_0155 q17x4f5_part_0172
    q17x4f5_part_0173 q17x4f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q17x4f5_part_0176 : Tree := (.split [] q17x4f5_part_0064 q17x4f5_part_0145
    q17x4f5_part_0146 q17x4f5_part_0175)

/-- Generated certificate tree. -/
noncomputable def q17x4f5 : Tree := q17x4f5_part_0176
theorem okq17x4f5 : (covered 17 dirs17 (2, 1, 4) (0, 0, -1) (1, 1, 0) q17x4f5 |||
  (sunMask% [
      "8z59/8z15/8z152/2z98/401z16/102z298/1z117/8000000009002z22/2z11/8208z80/890200",
      "000000481000000000204z49/12z14/8z61/8z669/400002z237/1z76/4z26/181004001z101/4",
      "z43/a0000021002z578/2z194/1z414/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
