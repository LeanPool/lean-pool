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


/-- Subdivision tree `q23x3f2` for the tripleq23x3face2 case. -/
noncomputable def q23x3f2Part0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0002 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0003 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0004 : Tree := (.leaf [o23x3219,o23x3566,o23x3567])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0005 : Tree := (.leaf
    [o23x3568,o23x3566,o23x3569,o23x3174,o23x3567,o23x3570])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0006 : Tree := (.split
    [o23x3236,o23x3563,o23x3564,o23x3565,o23x3201] q23x3f2Part0002 q23x3f2Part0003
    q23x3f2Part0004 q23x3f2Part0005)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0007 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0008 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0009 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0010 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0011 : Tree := (.split [o23x3236, o23x3571, o23x3572,
    o23x3495, o23x3568, o23x3573, o23x3566, o23x3174,
   o23x3574, o23x3567, o23x3570] q23x3f2Part0007 q23x3f2Part0008 q23x3f2Part0009
    q23x3f2Part0010)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0012 : Tree := (.split [o23x3157, o23x3499, o23x3551,
    o23x3037, o23x3038, o23x3002, o23x3189, o23x3003, o23x2952,
    o23x3552, o23x2956, o23x3553, o23x3039, o23x3554, o23x3194, o23x3195, o23x3555, o23x3496,
    o23x3556, o23x3557, o23x3558, o23x3216, o23x3559, o23x3560, o23x3217, o23x2971, o23x3561,
    o23x3061, o23x3562] q23x3f2Part0000 q23x3f2Part0001 q23x3f2Part0006 q23x3f2Part0011)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0013 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0014 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0015 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0016 : Tree := (.leaf [o23x3578,o23x3134,o23x3214])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0017 : Tree := (.leaf
    [o23x3039,o23x3273,o23x3555,o23x3214,o23x3579])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0018 : Tree := (.split [o23x3098, o23x3003, o23x3004,
    o23x3166, o23x3010, o23x3196, o23x3212, o23x3215,
   o23x3282, o23x3218, o23x3173, o23x3175, o23x3577] q23x3f2Part0014 q23x3f2Part0015
    q23x3f2Part0016 q23x3f2Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0019 : Tree := (.leaf [o23x3003, o23x3166, o23x3039,
    o23x3555, o23x3282, o23x3173])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0020 : Tree := (.leaf
    [o23x3134,o23x3166,o23x3010,o23x3282,o23x3173])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0021 : Tree := (.leaf
    [o23x3580,o23x3581,o23x3106,o23x3555,o23x3282])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0022 : Tree := (.leaf
    [o23x3003,o23x3581,o23x3555,o23x3305,o23x3216])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0023 : Tree := (.split [o23x3098, o23x3578, o23x3004,
    o23x3196, o23x3212, o23x3214, o23x3215, o23x3218,
   o23x3577] q23x3f2Part0019 q23x3f2Part0020 q23x3f2Part0021 q23x3f2Part0022)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0025 : Tree := (.leaf [o23x3098,o23x3282,o23x3218])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0026 : Tree := (.leaf [o23x3214,o23x3218])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0028 : Tree := (.split
    [o23x3499,o23x3551,o23x3039,o23x3554,o23x3555,o23x3305,o23x3216,o23x3582] q23x3f2Part0024
    q23x3f2Part0025 q23x3f2Part0026 q23x3f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0029 : Tree := (.split [o23x3157, o23x3038, o23x3236,
    o23x3002, o23x3219, o23x3189, o23x2952, o23x3552,
   o23x3006, o23x2954, o23x2956, o23x2958, o23x3575, o23x3563, o23x3054, o23x3193, o23x3194,
   o23x3564, o23x3565, o23x3068, o23x3199, o23x3576, o23x3201, o23x3560, o23x3217, o23x2971,
   o23x3221, o23x3205, o23x3177, o23x3119] q23x3f2Part0013 q23x3f2Part0018 q23x3f2Part0023
    q23x3f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0030 : Tree := (.leaf [o23x3038, o23x3566])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0031 : Tree := (.leaf [o23x3038,o23x2954,o23x3567])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0032 : Tree := (.leaf
    [o23x3590,o23x3572,o23x3395,o23x3199,o23x3567])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0033 : Tree := (.leaf [o23x3294,o23x3385,o23x3038,o23x3315])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0034 : Tree := (.split [o23x3157, o23x3499, o23x2956,
    o23x3013,
   o23x3039, o23x3554, o23x3194, o23x3555, o23x3496, o23x3557, o23x3089, o23x2971] q23x3f2Part0030
    q23x3f2Part0031 q23x3f2Part0032 q23x3f2Part0033)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0035 : Tree := (.leaf [o23x3098, o23x3038, o23x3555,
    o23x3205])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0036 : Tree := (.leaf [o23x3421,o23x3098,o23x3213])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0037 : Tree := (.leaf [o23x3421,o23x3098,o23x3213,o23x3592])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0038 : Tree := (.leaf [o23x3421])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0039 : Tree := (.split [o23x3157, o23x3578, o23x3580,
    o23x3006, o23x2954, o23x2956, o23x2958, o23x3013,
   o23x3194, o23x3591, o23x3395, o23x3246, o23x3212, o23x3089, o23x3215, o23x2971, o23x3567]
    q23x3f2Part0035 q23x3f2Part0036 q23x3f2Part0037 q23x3f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0040 : Tree := (.leaf [o23x3385, o23x2954, o23x3013,
    o23x3591, o23x3599, o23x3284, o23x3503])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0041 : Tree := (.leaf
    [o23x3157,o23x3163,o23x3098,o23x2954,o23x3591,o23x3213,o23x3600])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0042 : Tree := (.leaf
    [o23x3385,o23x3333,o23x3163,o23x2954,o23x3591,o23x3601,o23x3284,o23x3503,o23x3600])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0043 : Tree := (.leaf
    [o23x3294,o23x3385,o23x3163,o23x3601,o23x3599,o23x3315,o23x3602])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0044 : Tree := (.split [o23x3421, o23x3578, o23x3580,
    o23x3194, o23x3395, o23x3246, o23x3212, o23x3089,
   o23x3215, o23x3041, o23x3593, o23x3594, o23x3567, o23x3595, o23x3592, o23x3596, o23x3597,
   o23x3598] q23x3f2Part0040 q23x3f2Part0041 q23x3f2Part0042 q23x3f2Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0045 : Tree := (.leaf [o23x3003,
   o23x3013, o23x3039, o23x3194, o23x3555, o23x3593, o23x3604])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0046 : Tree := (.leaf
    [o23x3421,o23x3013,o23x3039,o23x3194,o23x3089,o23x3284,o23x3593])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0047 : Tree := (.leaf
    [o23x3421,o23x3605,o23x3013,o23x3194,o23x3089,o23x3606,o23x3607,o23x3604])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0048 : Tree := (.leaf
    [o23x3421,o23x3003,o23x3013,o23x3039,o23x3608,o23x3609,o23x3593,o23x3607,o23x3604])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0049 : Tree := (.split [o23x3294, o23x3385, o23x3499,
    o23x3551, o23x3590, o23x3572, o23x3554, o23x3395,
   o23x3601, o23x3599, o23x3272, o23x3315, o23x3603, o23x3596, o23x3597] q23x3f2Part0045
    q23x3f2Part0046 q23x3f2Part0047 q23x3f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0050 : Tree := (.split [o23x3037, o23x3236, o23x3002,
    o23x3219, o23x3581, o23x2952, o23x3552, o23x3191,
   o23x3563, o23x3054, o23x3556, o23x3565, o23x3214, o23x3216, o23x3583, o23x3576, o23x3201,
   o23x3579, o23x3560, o23x3218, o23x3584, o23x3585, o23x3221, o23x3586, o23x3061, o23x3577,
   o23x3587, o23x3062, o23x3588, o23x3589] q23x3f2Part0034 q23x3f2Part0039 q23x3f2Part0044
    q23x3f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0055 : Tree := (.split [o23x3294, o23x3385, o23x3097,
    o23x3038, o23x3002, o23x2956,
   o23x3495, o23x3042, o23x3283, o23x3174] q23x3f2Part0051 q23x3f2Part0052 q23x3f2Part0053
    q23x3f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0056 : Tree := (.leaf [o23x3157,
   o23x3495, o23x3568, o23x3561, o23x3174, o23x3490])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0057 : Tree := (.leaf [o23x3157,o23x3219])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0058 : Tree := (.leaf [o23x3385,o23x3590,o23x3219,o23x3315])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0059 : Tree := (.leaf [o23x3385,o23x3590,o23x3219,o23x3495])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0060 : Tree := (.split [o23x3038, o23x3002, o23x2956,
    o23x3191, o23x3555, o23x3565, o23x3557, o23x3042,
   o23x3583, o23x3616, o23x3559, o23x3560, o23x2971, o23x3585, o23x3221] q23x3f2Part0056
    q23x3f2Part0057 q23x3f2Part0058 q23x3f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0061 : Tree := (.leaf [o23x3038, o23x3002, o23x2956,
    o23x3495, o23x3555, o23x3042, o23x3583,
   o23x3283])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0062 : Tree := (.leaf
    [o23x2956,o23x3555,o23x3395,o23x3214,o23x3583,o23x2971])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0063 : Tree := (.leaf [o23x3386,o23x3002,o23x3301,o23x3214])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0064 : Tree := (.leaf [o23x3386,o23x3301,o23x3214,o23x3617])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0065 : Tree := (.split [o23x3294, o23x3385, o23x3590,
    o23x3219, o23x3191, o23x3392, o23x3585, o23x3315,
   o23x3221] q23x3f2Part0061 q23x3f2Part0062 q23x3f2Part0063 q23x3f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0066 : Tree := (.leaf [o23x3038,
   o23x2956])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0067 : Tree := (.leaf [o23x3038,o23x2956,o23x3283])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0069 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0070 : Tree := (.split [o23x3294, o23x3385, o23x3386,
    o23x3433, o23x3495, o23x3618, o23x3617] q23x3f2Part0066 q23x3f2Part0067 q23x3f2Part0068
    q23x3f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0071 : Tree := (.split [o23x3499, o23x3551, o23x3037,
    o23x3236, o23x3003, o23x3552, o23x3563, o23x3572,
   o23x3013, o23x3039, o23x3554, o23x3515, o23x3610, o23x3496, o23x3556, o23x3216, o23x3309,
   o23x3599, o23x3608, o23x3609, o23x3611, o23x3566, o23x3569, o23x3612, o23x3217, o23x3613,
   o23x3593, o23x3584, o23x3614, o23x3574, o23x3567, o23x3061, o23x3603, o23x3615, o23x3570,
   o23x3597, o23x3588] q23x3f2Part0055 q23x3f2Part0060 q23x3f2Part0065 q23x3f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0072 : Tree := (.split [o23x3188, o23x3085, o23x3084,
    o23x3210, o23x3523, o23x3524, o23x3525,
    o23x3526, o23x3300, o23x3527, o23x3528, o23x3529, o23x3530, o23x3531, o23x3532, o23x3220,
    o23x3310, o23x3090, o23x3533, o23x3534, o23x3535, o23x3536, o23x3537, o23x3169, o23x3538,
    o23x3539, o23x3172, o23x3203, o23x3540, o23x3541, o23x3542, o23x3543, o23x3544, o23x3545,
    o23x3179, o23x3546, o23x3547, o23x3548, o23x3549, o23x3550, o23x3208, o23x3094]
    q23x3f2Part0012 q23x3f2Part0029 q23x3f2Part0050 q23x3f2Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0073 : Tree := (.leaf [o23x3163, o23x3310, o23x3538])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0074 : Tree := (.leaf [o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0075 : Tree := (.leaf [o23x3163,o23x3211])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0076 : Tree := (.leaf [o23x3556,o23x3310,o23x3544])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0077 : Tree := (.split [o23x3578, o23x3038, o23x3210,
    o23x3523,
   o23x3003, o23x3552, o23x3524, o23x3166, o23x3193, o23x3220, o23x3169, o23x3217, o23x2972,
   o23x3540] q23x3f2Part0073 q23x3f2Part0074 q23x3f2Part0075 q23x3f2Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0078 : Tree := (.leaf [o23x3210, o23x3220])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0079 : Tree := (.leaf [o23x3210])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0081 : Tree := (.leaf [o23x3578,o23x3210])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0082 : Tree := (.split [o23x3159, o23x3163, o23x3003,
    o23x3190, o23x3211, o23x3166, o23x3015, o23x3216,
   o23x3169, o23x3217, o23x3202, o23x3093, o23x3182, o23x3186] q23x3f2Part0078 q23x3f2Part0079
    q23x3f2Part0080 q23x3f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0083 : Tree := (.leaf [o23x3580, o23x3210, o23x3523,
    o23x3003, o23x3166, o23x3530])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0084 : Tree := (.leaf [o23x3155,o23x3182,o23x3255])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0085 : Tree := (.leaf [o23x3155,o23x3580,o23x3182,o23x3255])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0086 : Tree := (.leaf [o23x3580,o23x3523,o23x3530])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0087 : Tree := (.split [o23x3421, o23x3163, o23x3578,
    o23x3581, o23x3065, o23x3556, o23x3216, o23x3634,
   o23x3093] q23x3f2Part0083 q23x3f2Part0084 q23x3f2Part0085 q23x3f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0088 : Tree := (.leaf [o23x3038, o23x3552, o23x3544])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0089 : Tree := (.leaf [o23x3163,o23x3038,o23x3580,o23x3216])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0090 : Tree := (.leaf [o23x3580,o23x3135,o23x3216,o23x3093])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0091 : Tree := (.leaf
    [o23x3038,o23x3580,o23x3552,o23x3216,o23x3544])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0092 : Tree := (.split [o23x3421, o23x3578, o23x3210,
    o23x3523, o23x3581, o23x3524, o23x3556, o23x3529,
   o23x3530, o23x3310, o23x3169, o23x3546] q23x3f2Part0088 q23x3f2Part0089 q23x3f2Part0090
    q23x3f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0093 : Tree := (.split [o23x3188, o23x3157, o23x3085,
    o23x3098,
   o23x3134, o23x3084, o23x3002, o23x3219, o23x3004, o23x2952, o23x3006, o23x2955, o23x2956,
   o23x3191, o23x2958, o23x3010, o23x3106, o23x3630, o23x3196, o23x3213, o23x3197, o23x3248,
   o23x3631, o23x3149, o23x3537, o23x3115, o23x3282, o23x3173, o23x3204, o23x3221, o23x3205,
   o23x3206, o23x3632, o23x3633, o23x3062] q23x3f2Part0077 q23x3f2Part0082 q23x3f2Part0087
    q23x3f2Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0094 : Tree := (.leaf [o23x3188, o23x3222, o23x3190,
    o23x3217,
   o23x2972, o23x3249])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0095 : Tree := (.leaf [o23x3222,o23x3225,o23x3045,o23x3249])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0096 : Tree := (.leaf [o23x3631,o23x3045,o23x3249,o23x3636])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0097 : Tree := (.leaf [o23x3188,o23x3631,o23x3632])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0098 : Tree := (.split [o23x3085, o23x3006, o23x3193,
    o23x3015, o23x3196, o23x3197, o23x3169, o23x3229,
   o23x3206, o23x3026, o23x3185, o23x3062] q23x3f2Part0094 q23x3f2Part0095 q23x3f2Part0096
    q23x3f2Part0097)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0099 : Tree := (.leaf [o23x3193, o23x3196])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0100 : Tree := (.leaf [o23x3160,o23x3196,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0101 : Tree := (.leaf [o23x3188,o23x3160,o23x3637,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0102 : Tree := (.leaf [o23x3160,o23x3196,o23x3244,o23x3631])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0103 : Tree := (.split [o23x3222, o23x3085, o23x3225,
    o23x3015, o23x3247, o23x3045, o23x3634, o23x3229,
   o23x3249, o23x3206, o23x3026, o23x3185, o23x3062] q23x3f2Part0099 q23x3f2Part0100
    q23x3f2Part0101 q23x3f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0104 : Tree := (.leaf [o23x3085, o23x3247, o23x3206])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0105 : Tree := (.leaf [o23x3222,o23x3247,o23x3206,o23x3185])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0106 : Tree := (.leaf [o23x3639,o23x3341,o23x3226,o23x3640])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0107 : Tree := (.leaf [o23x3639,o23x3206])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0108 : Tree := (.split [o23x3188, o23x3160, o23x3637,
    o23x3244, o23x3631, o23x3638, o23x3045, o23x3634,
   o23x3232, o23x3596, o23x3062] q23x3f2Part0104 q23x3f2Part0105 q23x3f2Part0106
    q23x3f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0109 : Tree := (.leaf [o23x3197, o23x3632])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0110 : Tree := (.leaf [o23x3244,o23x3045])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0111 : Tree := (.leaf
    [o23x3160,o23x3581,o23x3556,o23x3637,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0112 : Tree := (.leaf
    [o23x3581,o23x3556,o23x3637,o23x3244,o23x3632])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0113 : Tree := (.split [o23x3188, o23x3085, o23x3247,
    o23x3631, o23x3634, o23x3229, o23x3206, o23x3062] q23x3f2Part0109 q23x3f2Part0110
    q23x3f2Part0111 q23x3f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0114 : Tree := (.split [o23x3157, o23x3159, o23x3162,
    o23x3163, o23x3098, o23x3155, o23x3144, o23x3134,
   o23x3084, o23x3002, o23x3004, o23x2952, o23x2955, o23x3065, o23x2958, o23x3257, o23x3165,
   o23x3066, o23x3010, o23x3106, o23x3591, o23x3135, o23x3167, o23x3630, o23x3213, o23x3216,
   o23x3248, o23x3149, o23x3635, o23x3223, o23x3204, o23x3205, o23x3543, o23x3243, o23x3253,
   o23x3254, o23x3259, o23x3262, o23x3093, o23x3182, o23x3240, o23x3186, o23x3255, o23x3151]
    q23x3f2Part0098 q23x3f2Part0103 q23x3f2Part0108 q23x3f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0115 : Tree := (.leaf [o23x3085, o23x3155,
   o23x3206, o23x3182])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0116 : Tree := (.leaf [o23x3160,o23x3085,o23x3155])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0117 : Tree := (.leaf [o23x3160,o23x3155,o23x3341,o23x3640])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0118 : Tree := (.leaf [o23x3085,o23x3580])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0119 : Tree := (.split [o23x3578, o23x3005, o23x2958,
    o23x3543, o23x3632] q23x3f2Part0115 q23x3f2Part0116 q23x3f2Part0117 q23x3f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0120 : Tree := (.leaf [o23x2958])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0121 : Tree := (.leaf [o23x2958])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0122 : Tree := (.leaf [o23x3605,o23x3226])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0123 : Tree := (.leaf [o23x2958,o23x3605])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0124 : Tree := (.split
    [o23x3160,o23x3155,o23x3005,o23x3341,o23x3229,o23x3640,o23x3233] q23x3f2Part0120
    q23x3f2Part0121 q23x3f2Part0122 q23x3f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0126 : Tree := (.leaf [o23x3336])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0127 : Tree := (.leaf [o23x3336])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0128 : Tree := (.leaf [o23x3336])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0129 : Tree := (.split [o23x3160, o23x3578, o23x3341,
    o23x3605, o23x3644, o23x3070, o23x3645, o23x3640,
   o23x3233] q23x3f2Part0125 q23x3f2Part0126 q23x3f2Part0127 q23x3f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0130 : Tree := (.leaf [o23x2958, o23x3543])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0131 : Tree := (.leaf [o23x3645,o23x3543])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0132 : Tree := (.leaf [o23x3070,o23x3645,o23x3233])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0133 : Tree := (.leaf [o23x3070,o23x3645,o23x3543])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0134 : Tree := (.split [o23x3160, o23x3578, o23x3580,
    o23x3005, o23x3341, o23x3605, o23x3644, o23x3640] q23x3f2Part0130 q23x3f2Part0131
    q23x3f2Part0132 q23x3f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0135 : Tree := (.split [o23x3188, o23x3157, o23x3421,
    o23x3163, o23x3098, o23x3134, o23x3225, o23x3219,
   o23x3004, o23x3581, o23x2955, o23x3065, o23x3639, o23x3066, o23x3010, o23x3106, o23x3135,
   o23x3556, o23x3241, o23x3637, o23x3244, o23x3216, o23x3631, o23x3149, o23x3638, o23x2970,
   o23x3641, o23x3634, o23x3642, o23x3093, o23x3643, o23x3240, o23x3121, o23x3596, o23x3062]
    q23x3f2Part0119 q23x3f2Part0124 q23x3f2Part0129 q23x3f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0136 : Tree := (.leaf [o23x3210, o23x3552, o23x3544,
   o23x3546])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0137 : Tree := (.leaf [o23x3163,o23x3210,o23x3546])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0138 : Tree := (.leaf [o23x3163,o23x3650,o23x3651])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0139 : Tree := (.leaf [o23x3163,o23x3210,o23x3546])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0140 : Tree := (.split [o23x3157, o23x3523, o23x3004,
    o23x3524, o23x3191, o23x2958,
   o23x3529, o23x3530, o23x3197, o23x3537, o23x3633] q23x3f2Part0136 q23x3f2Part0137
    q23x3f2Part0138 q23x3f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0141 : Tree := (.leaf [o23x3523, o23x3524, o23x3196])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0142 : Tree := (.leaf [o23x3524,o23x3637,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0143 : Tree := (.leaf [o23x3524,o23x3637,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0144 : Tree := (.leaf
    [o23x3523,o23x3524,o23x3652,o23x3650,o23x3651])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0145 : Tree := (.split [o23x3157, o23x3163, o23x3134,
    o23x3004, o23x2958, o23x3135, o23x3537, o23x3093] q23x3f2Part0141 q23x3f2Part0142
    q23x3f2Part0143 q23x3f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0146 : Tree := (.leaf [o23x3524, o23x3529, o23x3537,
    o23x3654])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0147 : Tree := (.leaf [o23x3244,o23x3093])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0148 : Tree := (.leaf [o23x3333,o23x3644,o23x3244,o23x3640])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0149 : Tree := (.leaf [o23x3333,o23x3524,o23x3644,o23x3529])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0150 : Tree := (.split [o23x3157, o23x3163, o23x3134,
    o23x3004, o23x3135, o23x3652, o23x3653, o23x3650,
   o23x3651] q23x3f2Part0146 q23x3f2Part0147 q23x3f2Part0148 q23x3f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0151 : Tree := (.leaf [o23x3157, o23x3134, o23x2971])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0152 : Tree := (.leaf [o23x3157,o23x3134,o23x3004])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0153 : Tree := (.leaf
    [o23x3097,o23x3333,o23x3134,o23x3004,o23x3494])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0154 : Tree := (.leaf [o23x3294,o23x3385,o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0155 : Tree := (.split [o23x3163, o23x3523, o23x3655,
    o23x3524, o23x3191, o23x3639, o23x3529, o23x3530,
   o23x3537, o23x3594, o23x3544, o23x3650, o23x3651] q23x3f2Part0151 q23x3f2Part0152
    q23x3f2Part0153 q23x3f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0156 : Tree := (.split [o23x3188, o23x3421, o23x3085,
    o23x3098, o23x3578, o23x3580, o23x3084, o23x3002,
   o23x3219, o23x3581, o23x2952, o23x3563, o23x3591, o23x3556, o23x3630, o23x3213, o23x3532,
   o23x3216, o23x3248, o23x3631, o23x3646, o23x3647, o23x3560, o23x3634, o23x3284, o23x3648,
   o23x3649, o23x3221, o23x3567, o23x3543, o23x3632, o23x3600, o23x3595, o23x3592, o23x3596,
   o23x3062, o23x3589] q23x3f2Part0140 q23x3f2Part0145 q23x3f2Part0150 q23x3f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0157 : Tree := (.split [o23x3224, o23x3619, o23x3236,
    o23x3189, o23x3525, o23x2954, o23x3054, o23x3194,
   o23x3564, o23x3258, o23x3620, o23x3068, o23x3246, o23x3082, o23x3212, o23x3621, o23x3214,
   o23x3089, o23x3215, o23x3622, o23x3623, o23x3583, o23x3624, o23x3198, o23x3199, o23x3576,
   o23x3625, o23x3200, o23x3201, o23x3218, o23x3593, o23x3541, o23x3251, o23x3545, o23x3252,
   o23x3626, o23x3586, o23x3092, o23x3627, o23x3628, o23x3046, o23x3629, o23x3260, o23x3549,
   o23x3577, o23x2997, o23x3146, o23x3000] q23x3f2Part0093 q23x3f2Part0114 q23x3f2Part0135
    q23x3f2Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0158 : Tree := (.leaf [o23x3098, o23x2952, o23x2954,
    o23x3191])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0159 : Tree := (.leaf [o23x3097,o23x3098,o23x2952,o23x3284])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0160 : Tree := (.leaf [o23x3293,o23x2954,o23x3066,o23x3473])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0161 : Tree := (.leaf [o23x3473,o23x3674])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0162 : Tree := (.split [o23x3294, o23x3385, o23x3523,
    o23x3524, o23x3533, o23x3673, o23x3252, o23x3626] q23x3f2Part0158 q23x3f2Part0159
    q23x3f2Part0160 q23x3f2Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0163 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0164 : Tree := (.leaf
    [o23x3134,o23x3135,o23x3241,o23x3244,o23x3646])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0165 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0166 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0167 : Tree := (.split [o23x3097, o23x3098, o23x3236,
    o23x3189, o23x2954, o23x3341, o23x3066, o23x3563,
   o23x3644, o23x3082, o23x3346, o23x3621, o23x3213, o23x3070, o23x3248, o23x3645, o23x3171,
   o23x3640, o23x3675, o23x3252, o23x3626, o23x3676] q23x3f2Part0163 q23x3f2Part0164
    q23x3f2Part0165 q23x3f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0168 : Tree := (.leaf [o23x3385, o23x3097])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0169 : Tree := (.leaf [o23x3097,o23x3341,o23x3244])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0170 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0171 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0172 : Tree := (.split [o23x3293, o23x3066, o23x3572,
    o23x3677, o23x3675, o23x3678, o23x3543, o23x3252,
   o23x3473, o23x3676] q23x3f2Part0168 q23x3f2Part0169 q23x3f2Part0170 q23x3f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0174 : Tree := (.leaf [o23x3252])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0175 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0176 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0177 : Tree := (.split
    [o23x3293,o23x3294,o23x3385,o23x3546,o23x3473,o23x3674,o23x3676] q23x3f2Part0173
    q23x3f2Part0174 q23x3f2Part0175 q23x3f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0178 : Tree := (.split [o23x3188, o23x3333, o23x3163,
    o23x3580, o23x3210, o23x3581, o23x3192, o23x3667,
   o23x3494, o23x3054, o23x3302, o23x3565, o23x3396, o23x3068, o23x3652, o23x3622, o23x3623,
   o23x3583, o23x3560, o23x3653, o23x3593, o23x3668, o23x3648, o23x3221, o23x3669, o23x3567,
   o23x3251, o23x3670, o23x3269, o23x3671, o23x3062, o23x3672, o23x3598, o23x3589] q23x3f2Part0162
    q23x3f2Part0167 q23x3f2Part0172 q23x3f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0179 : Tree := (.leaf [o23x3157,
   o23x3135])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0180 : Tree := (.leaf [o23x3157,o23x3135])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0181 : Tree := (.leaf [o23x3683])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0182 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0183 : Tree := (.split [o23x3097, o23x3333,
   o23x3134, o23x3580, o23x3004, o23x2954, o23x3667, o23x3494, o23x3258, o23x3565, o23x3068,
   o23x3241, o23x3621, o23x3652, o23x3668, o23x3626, o23x3146, o23x3682] q23x3f2Part0179
    q23x3f2Part0180 q23x3f2Part0181 q23x3f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0184 : Tree := (.leaf [o23x3135, o23x3258,
   o23x3200])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0185 : Tree := (.leaf [o23x3135,o23x3200,o23x3355])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0186 : Tree := (.leaf [o23x3132])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0187 : Tree := (.leaf [o23x3200,o23x3355])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0188 : Tree := (.split [o23x3097, o23x3160, o23x3437,
    o23x3134, o23x3336, o23x3004, o23x3127, o23x2954,
   o23x3068, o23x3241, o23x3621, o23x3149, o23x3642, o23x3626] q23x3f2Part0184 q23x3f2Part0185
    q23x3f2Part0186 q23x3f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0189 : Tree := (.leaf [o23x3097, o23x3004, o23x2954,
    o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0190 : Tree := (.leaf [o23x3097,o23x3004,o23x2954,o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0191 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0192 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0193 : Tree := (.split [o23x3128, o23x3134, o23x3336,
    o23x3210, o23x3655, o23x3241, o23x3652, o23x3440,
   o23x3072, o23x3668] q23x3f2Part0189 q23x3f2Part0190 q23x3f2Part0191 q23x3f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0194 : Tree := (.leaf [o23x3097,
   o23x3667])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0195 : Tree := (.leaf [o23x3097,o23x2954])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0196 : Tree := (.leaf [o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0197 : Tree := (.leaf [o23x3572,o23x3685,o23x3543])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0198 : Tree := (.split [o23x3293, o23x3494, o23x3652,
    o23x3677, o23x3678, o23x3684, o23x3683] q23x3f2Part0194 q23x3f2Part0195 q23x3f2Part0196
    q23x3f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0199 : Tree := (.split [o23x3188, o23x3163, o23x3225,
    o23x3189, o23x3581, o23x3192, o23x3341, o23x3066,
   o23x3147, o23x3194, o23x3108, o23x3448, o23x3644, o23x3040, o23x3346, o23x3265, o23x3227,
   o23x3637, o23x3070, o23x3148, o23x3244, o23x3622, o23x3631, o23x3583, o23x3624, o23x3536,
   o23x3021, o23x3645, o23x3245, o23x3641, o23x3679, o23x3680, o23x3681, o23x3593, o23x3640,
   o23x3675, o23x3670, o23x3671, o23x3062, o23x3672, o23x3676] q23x3f2Part0183 q23x3f2Part0188
    q23x3f2Part0193 q23x3f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0200 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0201 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0202 : Tree := (.split [o23x3421, o23x3578, o23x3472,
    o23x3219, o23x3525, o23x3211, o23x3257, o23x3656,
   o23x3639, o23x3605, o23x3195, o23x3564, o23x3556, o23x3620, o23x3246, o23x3531, o23x3532,
   o23x3220, o23x3216, o23x3647, o23x3534, o23x3657, o23x3658, o23x3634, o23x3659, o23x3613,
   o23x3660, o23x3650, o23x3207, o23x3602, o23x3405, o23x3595, o23x3661, o23x3662, o23x3663,
   o23x3636, o23x3664, o23x3150, o23x3665, o23x3666, o23x3096, o23x3643, o23x3592, o23x3596]
    q23x3f2Part0178 q23x3f2Part0199 q23x3f2Part0200 q23x3f2Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0203 : Tree := (.leaf [o23x3293, o23x3702, o23x3703,
    o23x3436, o23x3652])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0204 : Tree := (.leaf [o23x3013])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0205 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0206 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0207 : Tree := (.split [o23x3084, o23x3532, o23x3535,
    o23x3608, o23x3203, o23x3311] q23x3f2Part0203 q23x3f2Part0204 q23x3f2Part0205
    q23x3f2Part0206)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0208 : Tree := (.leaf [o23x3188, o23x3219,
   o23x3608])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0209 : Tree := (.leaf [o23x3188,o23x3219])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0210 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0211 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0212 : Tree := (.split [o23x3084, o23x3214, o23x3532,
    o23x3535, o23x3203, o23x3322] q23x3f2Part0208 q23x3f2Part0209 q23x3f2Part0210
    q23x3f2Part0211)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0213 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0214 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0215 : Tree := (.split [o23x3386, o23x3499, o23x3037,
    o23x3590,
   o23x3552, o23x3433, o23x3524, o23x3696, o23x3392, o23x3039, o23x3554, o23x3301, o23x3527,
   o23x3395, o23x3515, o23x3610, o23x3556, o23x3601, o23x3657, o23x3609, o23x3618, o23x3697,
   o23x3540, o23x3698, o23x3315, o23x3699, o23x3662, o23x3700, o23x3701, o23x3061, o23x3549,
   o23x3603, o23x3615] q23x3f2Part0207 q23x3f2Part0212 q23x3f2Part0213 q23x3f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0216 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0217 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0218 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0219 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0220 : Tree := (.split [o23x3188, o23x3522, o23x3499,
    o23x3191, o23x3526, o23x3607, o23x3549, o23x3603, o23x3596] q23x3f2Part0216 q23x3f2Part0217
    q23x3f2Part0218 q23x3f2Part0219)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0221 : Tree := (.leaf [o23x3522, o23x3037, o23x3552,
    o23x3607])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0222 : Tree := (.leaf
    [o23x3037,o23x2952,o23x3552,o23x3041,o23x3593])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0223 : Tree := (.leaf
    [o23x3593,o23x3315,o23x3626,o23x3607,o23x3473])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0224 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0225 : Tree := (.split [o23x3188, o23x3163, o23x3525,
    o23x3658, o23x3673, o23x3203, o23x3503, o23x3596,
   o23x3598] q23x3f2Part0221 q23x3f2Part0222 q23x3f2Part0223 q23x3f2Part0224)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0226 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0227 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0228 : Tree := (.split [o23x3421, o23x3333, o23x3578,
    o23x3084, o23x3219, o23x3524, o23x3563, o23x3054,
   o23x3395, o23x3556, o23x3214, o23x3532, o23x3601, o23x3704, o23x3220, o23x3583, o23x3533,
   o23x3585, o23x3602, o23x3595, o23x3057, o23x3663, o23x3700, o23x3636, o23x3577] q23x3f2Part0220
    q23x3f2Part0225 q23x3f2Part0226 q23x3f2Part0227)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0229 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0230 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0231 : Tree := (.split [o23x3294, o23x3385, o23x3619,
    o23x3236, o23x3210, o23x3523, o23x3581, o23x3655,
   o23x3211, o23x3686, o23x3687, o23x3297, o23x3508, o23x3572, o23x3688, o23x3302, o23x3303,
   o23x3304, o23x3305, o23x3216, o23x3309, o23x3677, o23x3198, o23x3538, o23x3617, o23x3312,
   o23x3689, o23x3690, o23x3691, o23x3692, o23x3627, o23x3693, o23x3259, o23x3262, o23x3694,
   o23x3671, o23x3597, o23x3695, o23x3588] q23x3f2Part0215 q23x3f2Part0228 q23x3f2Part0229
    q23x3f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x3f2Part0232 : Tree := (.split [] q23x3f2Part0072 q23x3f2Part0157
    q23x3f2Part0202 q23x3f2Part0231)

/-- Generated certificate tree. -/
noncomputable def q23x3f2 : Tree := q23x3f2Part0232
theorem okq23x3f2 : (covered 23 dirs23 (1, 2, 4) (0, 1, 0) (1, 0, 1) q23x3f2 |||
  (sunMask% [
      "22000024z19/120108004000008z62/4z12/8z24/1004000000002z125/102000000001z50/1z3",
      "7/6000020028000804z14/408000000114z23/2800000000182z11/4z17/102c000000004z10/1",
      "z13/9z31/100840000001c2z24/80001z16/1001z23/22z13/8800000240002400018z34/52z21",
      "/3z101/4z12/82z12/208800011z11/8z87/1a28000000514008a00000014z11/1z285/2z219/4",
      "4z14/4z25/4z542/18006480000002z118/11z12/20c00008100000006000c1z31/10002000104",
      "000040000001z58/4z100/20248z17/12z46/4z19/1z68/1z254/2001z16/4504008z62/400000",
      "01z58/4004100008z1211/4z67/4z79/82z18/8z270/18z23/2z18/48z42/1z24/4z136/44z27/",
      "208z62/420001z64/300008z36/8z206/8z275/81000804002z31/8z509/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
