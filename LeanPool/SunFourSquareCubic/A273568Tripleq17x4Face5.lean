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
noncomputable def q17x4f5Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0001 : Tree := (.leaf [o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0004 : Tree := (.split [o17x3150, o17x3153] q17x4f5Part0000
    q17x4f5Part0001 q17x4f5Part0002 q17x4f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0005 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0008 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0009 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0010 : Tree := (.split [o17x3150,o17x3153] q17x4f5Part0006
    q17x4f5Part0007 q17x4f5Part0008 q17x4f5Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0011 : Tree := (.leaf [o17x3150,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0012 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0013 : Tree := (.leaf [o17x3150,o17x3511])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0014 : Tree := (.leaf [o17x3241,o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0015 : Tree := (.split [o17x3258] q17x4f5Part0011
    q17x4f5Part0012 q17x4f5Part0013 q17x4f5Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0016 : Tree := (.split [o17x3219, o17x3104, o17x3186,
    o17x3325,
    o17x3239, o17x3107, o17x3312, o17x3156, o17x3111, o17x3342, o17x3114, o17x3320, o17x3158,
    o17x3218, o17x3159, o17x3278, o17x3361, o17x3149, o17x3224, o17x3080, o17x3225, o17x3302,
    o17x3337, o17x3333, o17x3318, o17x3268, o17x3299, o17x3522, o17x3655, o17x3811, o17x3812]
    q17x4f5Part0004 q17x4f5Part0005 q17x4f5Part0010 q17x4f5Part0015)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0017 : Tree := (.leaf [o17x3186, o17x3312, o17x3815,
    o17x3295, o17x3342,
   o17x3149, o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0018 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0019 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0021 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0022 : Tree := (.split
    [o17x3186,o17x3312,o17x3815,o17x3295,o17x3149,o17x3304] q17x4f5Part0018 q17x4f5Part0019
    q17x4f5Part0020 q17x4f5Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0023 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0024 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0025 : Tree := (.leaf [o17x3085])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0026 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0027 : Tree := (.split [o17x3312, o17x3342, o17x3140,
    o17x3149, o17x3302, o17x3337, o17x3618, o17x3655] q17x4f5Part0023 q17x4f5Part0024
    q17x4f5Part0025 q17x4f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0028 : Tree := (.leaf [o17x3186, o17x3312, o17x3149,
   o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0029 : Tree := (.leaf [o17x3272,o17x3149,o17x3302])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0030 : Tree := (.leaf [o17x3325,o17x3140,o17x3302,o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0031 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0032 : Tree := (.split [o17x3815, o17x3295, o17x3342,
    o17x3492, o17x3655] q17x4f5Part0028 q17x4f5Part0029 q17x4f5Part0030 q17x4f5Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0033 : Tree := (.split [o17x3219, o17x3104, o17x3258,
    o17x3155, o17x3239, o17x3107, o17x3813, o17x3181,
   o17x3241, o17x3111, o17x3320, o17x3310, o17x3159, o17x3278, o17x3361, o17x3708, o17x3243,
   o17x3224, o17x3188, o17x3298, o17x3333, o17x3338, o17x3165, o17x3318, o17x3339, o17x3755,
   o17x3299, o17x3814, o17x3596] q17x4f5Part0017 q17x4f5Part0022 q17x4f5Part0027
    q17x4f5Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0034 : Tree := (.leaf [o17x3378, o17x3217, o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0035 : Tree := (.leaf [o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0036 : Tree := (.leaf [o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0037 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0038 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0039 : Tree := (.split [o17x3189,o17x3144,o17x3136]
    q17x4f5Part0035 q17x4f5Part0036 q17x4f5Part0037 q17x4f5Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0040 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0041 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0042 : Tree := (.split [o17x3219, o17x3150, o17x3613,
    o17x3633, o17x3325, o17x3511, o17x3112, o17x3342,
   o17x3114, o17x3320, o17x3158, o17x3615, o17x3816, o17x3817, o17x3392, o17x3818, o17x3080,
   o17x3225, o17x3819, o17x3338, o17x3268, o17x3595] q17x4f5Part0034 q17x4f5Part0039
    q17x4f5Part0040 q17x4f5Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0043 : Tree := (.leaf [o17x3104, o17x3258, o17x3312,
   o17x3112])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0044 : Tree := (.leaf
    [o17x3104,o17x3258,o17x3292,o17x3298,o17x3339])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0045 : Tree := (.leaf [o17x3435,o17x3112])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0046 : Tree := (.leaf
    [o17x3292,o17x3078,o17x3339,o17x3829,o17x3811])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0047 : Tree := (.split [o17x3219, o17x3613,
   o17x3633, o17x3325, o17x3239, o17x3827, o17x3511, o17x3144, o17x3111, o17x3392, o17x3080,
   o17x3333, o17x3338, o17x3828, o17x3618, o17x3597] q17x4f5Part0043 q17x4f5Part0044
    q17x4f5Part0045 q17x4f5Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0048 : Tree := (.leaf [o17x3325, o17x3295, o17x3333,
    o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0049 : Tree := (.leaf [o17x3295,o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0050 : Tree := (.leaf [o17x3325,o17x3511,o17x3333,o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0051 : Tree := (.leaf [o17x3368,o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0052 : Tree := (.split [o17x3272, o17x3219, o17x3613,
    o17x3155, o17x3292, o17x3239, o17x3815, o17x3241,
   o17x3111, o17x3830, o17x3338, o17x3339] q17x4f5Part0048 q17x4f5Part0049 q17x4f5Part0050
    q17x4f5Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0053 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0055 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0056 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0057 : Tree := (.split [o17x3435, o17x3219, o17x3613,
    o17x3633, o17x3827, o17x3511, o17x3111, o17x3471,
   o17x3080, o17x3618] q17x4f5Part0053 q17x4f5Part0054 q17x4f5Part0055 q17x4f5Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0058 : Tree := (.leaf [o17x3435, o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0059 : Tree := (.leaf [o17x3368,o17x3459])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0060 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0061 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0062 : Tree := (.split [o17x3272, o17x3219, o17x3292,
    o17x3624, o17x3827, o17x3511, o17x3144, o17x3111,
   o17x3830, o17x3391, o17x3831, o17x3339, o17x3829, o17x3828] q17x4f5Part0058 q17x4f5Part0059
    q17x4f5Part0060 q17x4f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0063 : Tree := (.split [o17x3189, o17x3820, o17x3625,
    o17x3294, o17x3342, o17x3159, o17x3278, o17x3615,
   o17x3821, o17x3708, o17x3663, o17x3224, o17x3454, o17x3817, o17x3667, o17x3818, o17x3246,
   o17x3819, o17x3822, o17x3518, o17x3823, o17x3337, o17x3824, o17x3268, o17x3299, o17x3814,
   o17x3596, o17x3825, o17x3730, o17x3620, o17x3655, o17x3826] q17x4f5Part0047 q17x4f5Part0052
    q17x4f5Part0057 q17x4f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0064 : Tree := (.split [o17x3334, o17x3222, o17x3281,
    o17x3146, o17x3437, o17x3238, o17x3343,
    o17x3653, o17x3113, o17x3682, o17x3330, o17x3277, o17x3242, o17x3335, o17x3657, o17x3493,
    o17x3331, o17x3329, o17x3658, o17x3211, o17x3508, o17x3668, o17x3336, o17x3322, o17x3803,
    o17x3804, o17x3148, o17x3805, o17x3806, o17x3249, o17x3807, o17x3662, o17x3619, o17x3261,
    o17x3808, o17x3809, o17x3810, o17x3661] q17x4f5Part0016 q17x4f5Part0033 q17x4f5Part0042
    q17x4f5Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0065 : Tree := (.leaf [o17x3219, o17x3153, o17x3186,
    o17x3108, o17x3653, o17x3149,
   o17x3160, o17x3302, o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0066 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0067 : Tree := (.leaf [o17x3287])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0068 : Tree := (.leaf [o17x3222])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0069 : Tree := (.leaf [o17x3287])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0070 : Tree := (.split [o17x3368, o17x3273, o17x3237,
    o17x3290, o17x3291, o17x3293, o17x3108, o17x3267,
   o17x3160] q17x4f5Part0066 q17x4f5Part0067 q17x4f5Part0068 q17x4f5Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0071 : Tree := (.leaf [o17x3186, o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0072 : Tree := (.leaf [o17x3708,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0073 : Tree := (.leaf [o17x3708])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0074 : Tree := (.leaf [o17x3708,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0075 : Tree := (.split [o17x3368, o17x3222, o17x3653,
    o17x3111, o17x3335, o17x3243, o17x3073, o17x3160,
   o17x3331, o17x3837] q17x4f5Part0071 q17x4f5Part0072 q17x4f5Part0073 q17x4f5Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0076 : Tree := (.leaf [o17x3290, o17x3222])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0077 : Tree := (.leaf [o17x3290,o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0078 : Tree := (.leaf [o17x3222,o17x3756])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0079 : Tree := (.leaf [o17x3290])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0080 : Tree := (.split [o17x3368, o17x3293, o17x3111,
    o17x3287, o17x3335, o17x3803, o17x3837, o17x3721] q17x4f5Part0076 q17x4f5Part0077
    q17x4f5Part0078 q17x4f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0081 : Tree := (.split [o17x3236, o17x3678, o17x3155,
    o17x3137, o17x3238, o17x3820,
   o17x3239, o17x3182, o17x3453, o17x3240, o17x3815, o17x3241, o17x3295, o17x3110, o17x3277,
   o17x3274, o17x3245, o17x3188, o17x3518, o17x3347, o17x3298, o17x3249, o17x3165, o17x3299,
   o17x3607, o17x3252] q17x4f5Part0065 q17x4f5Part0070 q17x4f5Part0075 q17x4f5Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0082 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0083 : Tree := (.leaf [o17x3300])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0084 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0085 : Tree := (.leaf [o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0086 : Tree := (.split [o17x3368, o17x3237, o17x3820,
    o17x3110, o17x3318] q17x4f5Part0082 q17x4f5Part0083 q17x4f5Part0084 q17x4f5Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0087 : Tree := (.leaf [o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0088 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0089 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0090 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0091 : Tree := (.split
    [o17x3237,o17x3301,o17x3285,o17x3239,o17x3399] q17x4f5Part0087 q17x4f5Part0088
    q17x4f5Part0089 q17x4f5Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0092 : Tree := (.leaf [o17x3237,
   o17x3318])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0093 : Tree := (.leaf [o17x3237,o17x3318])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0094 : Tree := (.leaf [o17x3837])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0096 : Tree := (.split [o17x3368, o17x3820, o17x3239,
    o17x3182, o17x3453, o17x3265, o17x3399] q17x4f5Part0092 q17x4f5Part0093 q17x4f5Part0094
    q17x4f5Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0097 : Tree := (.leaf [o17x3237,o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0098 : Tree := (.leaf [o17x3237,o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0099 : Tree := (.leaf [o17x3820])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0101 : Tree := (.split [o17x3488,o17x3301,o17x3285,o17x3399]
    q17x4f5Part0097 q17x4f5Part0098 q17x4f5Part0099 q17x4f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0102 : Tree := (.split [o17x3236, o17x3273, o17x3290,
    o17x3291, o17x3155, o17x3137, o17x3238, o17x3293,
   o17x3240, o17x3815, o17x3241, o17x3295, o17x3287, o17x3267, o17x3203, o17x3274, o17x3296,
   o17x3275, o17x3081, o17x3495, o17x3279, o17x3347, o17x3298, o17x3233, o17x3723, o17x3299,
   o17x3607] q17x4f5Part0086 q17x4f5Part0091 q17x4f5Part0096 q17x4f5Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0103 : Tree := (.leaf [o17x3708, o17x3188, o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0104 : Tree := (.leaf [o17x3236,o17x3756,o17x3188,o17x3721])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0105 : Tree := (.leaf [o17x3708,o17x3829,o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0106 : Tree := (.leaf [o17x3488,o17x3756,o17x3829])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0107 : Tree := (.split [o17x3222, o17x3146, o17x3239,
    o17x3343, o17x3815,
   o17x3295, o17x3111, o17x3331, o17x3823, o17x3347, o17x3298, o17x3805, o17x3249] q17x4f5Part0103
    q17x4f5Part0104 q17x4f5Part0105 q17x4f5Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0108 : Tree := (.leaf [o17x3236, o17x3222, o17x3146,
    o17x3239, o17x3111, o17x3331, o17x3188])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0109 : Tree := (.leaf
    [o17x3290,o17x3291,o17x3239,o17x3287,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0110 : Tree := (.leaf
    [o17x3222,o17x3146,o17x3239,o17x3829,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0111 : Tree := (.leaf
    [o17x3290,o17x3222,o17x3291,o17x3287,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0112 : Tree := (.split [o17x3488, o17x3240, o17x3815,
    o17x3295, o17x3756, o17x3279, o17x3347, o17x3298,
   o17x3460] q17x4f5Part0108 q17x4f5Part0109 q17x4f5Part0110 q17x4f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0113 : Tree := (.leaf [o17x3111, o17x3342, o17x3708,
    o17x3596])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0114 : Tree := (.leaf [o17x3295,o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0115 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0116 : Tree := (.leaf [o17x3469,o17x3342])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0117 : Tree := (.split [o17x3488, o17x3219, o17x3146,
    o17x3815, o17x3756, o17x3818, o17x3822, o17x3347,
   o17x3829, o17x3323, o17x3839] q17x4f5Part0113 q17x4f5Part0114 q17x4f5Part0115
    q17x4f5Part0116)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0118 : Tree := (.leaf [o17x3295, o17x3822, o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0119 : Tree := (.leaf [o17x3290,o17x3291,o17x3295,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0120 : Tree := (.leaf [o17x3219,o17x3469,o17x3822,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0121 : Tree := (.leaf [o17x3219,o17x3469,o17x3451])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0122 : Tree := (.split [o17x3488, o17x3222, o17x3815,
    o17x3384, o17x3756, o17x3347, o17x3298, o17x3748,
   o17x3829, o17x3460] q17x4f5Part0118 q17x4f5Part0119 q17x4f5Part0120 q17x4f5Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0123 : Tree := (.split [o17x3368, o17x3678, o17x3155,
    o17x3820, o17x3311, o17x3182, o17x3453, o17x3653,
   o17x3500, o17x3830, o17x3821, o17x3335, o17x3274, o17x3346, o17x3391, o17x3454, o17x3667,
   o17x3515, o17x3819, o17x3803, o17x3495, o17x3837, o17x3831, o17x3824, o17x3268, o17x3459,
   o17x3838, o17x3465, o17x3733] q17x4f5Part0107 q17x4f5Part0112 q17x4f5Part0117
    q17x4f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0124 : Tree := (.leaf [o17x3453,
   o17x3803, o17x3837])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0125 : Tree := (.leaf [o17x3273,o17x3453,o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0126 : Tree := (.leaf [o17x3501,o17x3453,o17x3837,o17x3742])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0127 : Tree := (.leaf [o17x3301,o17x3837,o17x3742])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0128 : Tree := (.split [o17x3678,
   o17x3820, o17x3182, o17x3295, o17x3287, o17x3756, o17x3711, o17x3840] q17x4f5Part0124
    q17x4f5Part0125 q17x4f5Part0126 q17x4f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0129 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0131 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0132 : Tree := (.leaf [o17x3386])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0133 : Tree := (.split [o17x3273, o17x3301, o17x3241,
    o17x3295, o17x3203, o17x3711, o17x3233, o17x3723,
   o17x3840, o17x3521] q17x4f5Part0129 q17x4f5Part0130 q17x4f5Part0131 q17x4f5Part0132)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0134 : Tree := (.leaf [o17x3820, o17x3453, o17x3295,
    o17x3663, o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0135 : Tree := (.leaf
    [o17x3301,o17x3451,o17x3820,o17x3295,o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0136 : Tree := (.leaf [o17x3451,o17x3820,o17x3384])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0137 : Tree := (.leaf [o17x3301,o17x3451,o17x3384,o17x3251])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0138 : Tree := (.split [o17x3678, o17x3501, o17x3287,
    o17x3756, o17x3358, o17x3837, o17x3427, o17x3742] q17x4f5Part0134 q17x4f5Part0135
    q17x4f5Part0136 q17x4f5Part0137)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0139 : Tree := (.leaf [o17x3295])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0140 : Tree := (.leaf [o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0142 : Tree := (.leaf [o17x3371,o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0143 : Tree := (.split [o17x3678, o17x3301, o17x3202,
    o17x3386, o17x3756, o17x3350, o17x3358, o17x3466,
   o17x3251, o17x3742] q17x4f5Part0139 q17x4f5Part0140 q17x4f5Part0141 q17x4f5Part0142)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0144 : Tree := (.split [o17x3488, o17x3290, o17x3291,
    o17x3155, o17x3311, o17x3293, o17x3240, o17x3815,
   o17x3500, o17x3830, o17x3243, o17x3244, o17x3274, o17x3346, o17x3391, o17x3454, o17x3515,
   o17x3296, o17x3764, o17x3495, o17x3279, o17x3347, o17x3298, o17x3731, o17x3732, o17x3748,
   o17x3424, o17x3354, o17x3399, o17x3465, o17x3761, o17x3460, o17x3733] q17x4f5Part0128
    q17x4f5Part0133 q17x4f5Part0138 q17x4f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0145 : Tree := (.split [o17x3272, o17x3189, o17x3292,
    o17x3294, o17x3414, o17x3159, o17x3361, o17x3314,
   o17x3315, o17x3668, o17x3510, o17x3499, o17x3832, o17x3297, o17x3833, o17x3504, o17x3303,
   o17x3834, o17x3807, o17x3677, o17x3835, o17x3339, o17x3836, o17x3304, o17x3720, o17x3730,
   o17x3355, o17x3744] q17x4f5Part0081 q17x4f5Part0102 q17x4f5Part0123 q17x4f5Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0146 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0147 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0148 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0149 : Tree := (.leaf [o17x3243,o17x3347])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0150 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0151 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0152 : Tree := (.split [o17x3451, o17x3625, o17x3240,
    o17x3815, o17x3414, o17x3748, o17x3807, o17x3713] q17x4f5Part0148 q17x4f5Part0149
    q17x4f5Part0150 q17x4f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0153 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0154 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0155 : Tree := (.split [o17x3219, o17x3678, o17x3189,
   o17x3469, o17x3437, o17x3820, o17x3294, o17x3500, o17x3821, o17x3756, o17x3707, o17x3491,
   o17x3667, o17x3822, o17x3844, o17x3660, o17x3845, o17x3828, o17x3846, o17x3730] q17x4f5Part0147
    q17x4f5Part0152 q17x4f5Part0153 q17x4f5Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0156 : Tree := (.leaf [o17x3155, o17x3361])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0157 : Tree := (.leaf [o17x3155,o17x3361,o17x3848])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0158 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0159 : Tree := (.leaf [o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0160 : Tree := (.split [o17x3219, o17x3678, o17x3291,
    o17x3294, o17x3815, o17x3346, o17x3466, o17x3347,
   o17x3298] q17x4f5Part0156 q17x4f5Part0157 q17x4f5Part0158 q17x4f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0161 : Tree := (.leaf [o17x3301, o17x3155, o17x3361])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0162 : Tree := (.leaf [o17x3273,o17x3301,o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0163 : Tree := (.leaf [o17x3219,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0164 : Tree := (.leaf [o17x3219,o17x3273,o17x3371])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0165 : Tree := (.split [o17x3678, o17x3290, o17x3291,
    o17x3202, o17x3293, o17x3815, o17x3350, o17x3346,
   o17x3848, o17x3832, o17x3298] q17x4f5Part0161 q17x4f5Part0162 q17x4f5Part0163
    q17x4f5Part0164)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0166 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0167 : Tree := (.leaf [o17x3678, o17x3291, o17x3294,
    o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0168 : Tree := (.leaf
    [o17x3678,o17x3290,o17x3291,o17x3371,o17x3298])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0169 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0170 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0171 : Tree := (.split [o17x3219, o17x3273, o17x3202,
    o17x3383, o17x3466, o17x3725, o17x3485, o17x3397,
   o17x3497] q17x4f5Part0167 q17x4f5Part0168 q17x4f5Part0169 q17x4f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0172 : Tree := (.split [o17x3189, o17x3451, o17x3240,
    o17x3414, o17x3500, o17x3739, o17x3756, o17x3587,
   o17x3243, o17x3491, o17x3764, o17x3565, o17x3494, o17x3495, o17x3731, o17x3732, o17x3748,
   o17x3399, o17x3807, o17x3847, o17x3713, o17x3845, o17x3568, o17x3498, o17x3761, o17x3730]
    q17x4f5Part0160 q17x4f5Part0165 q17x4f5Part0166 q17x4f5Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0173 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0174 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0175 : Tree := (.split [o17x3272, o17x3488, o17x3501,
    o17x3292, o17x3311, o17x3452, o17x3384, o17x3656,
   o17x3244, o17x3454, o17x3515, o17x3493, o17x3296, o17x3841, o17x3833, o17x3829, o17x3742,
   o17x3842, o17x3750, o17x3843, o17x3465, o17x3460] q17x4f5Part0155 q17x4f5Part0172
    q17x4f5Part0173 q17x4f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q17x4f5Part0176 : Tree := (.split [] q17x4f5Part0064 q17x4f5Part0145
    q17x4f5Part0146 q17x4f5Part0175)

/-- Generated certificate tree. -/
noncomputable def q17x4f5 : Tree := q17x4f5Part0176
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
