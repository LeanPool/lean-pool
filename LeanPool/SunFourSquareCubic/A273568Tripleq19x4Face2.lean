/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x4f2` for the tripleq19x4face2 case. -/
noncomputable def q19x4f2_part_0000 : Tree := (.leaf [o19x3441, o19x3366, o19x3442,
    o19x3385, o19x3396])
noncomputable def q19x4f2_part_0001 : Tree := (.leaf [o19x3461,o19x3366,o19x3385,o19x3396])
noncomputable def q19x4f2_part_0002 : Tree := (.leaf
    [o19x3461,o19x3813,o19x3441,o19x3971,o19x3385])
noncomputable def q19x4f2_part_0003 : Tree := (.leaf
    [o19x3461,o19x3813,o19x3441,o19x3972,o19x3971])
noncomputable def q19x4f2_part_0004 : Tree := (.split [o19x3568, o19x3819, o19x3968,
    o19x3435, o19x3375, o19x3443, o19x3969, o19x3421,
    o19x3449, o19x3426, o19x3970, o19x3439, o19x3440] q19x4f2_part_0000 q19x4f2_part_0001
    q19x4f2_part_0002 q19x4f2_part_0003)
noncomputable def q19x4f2_part_0005 : Tree := (.leaf [o19x3362, o19x3366, o19x3819,
   o19x3375, o19x3456, o19x3421, o19x3396])
noncomputable def q19x4f2_part_0006 : Tree := (.leaf
    [o19x3362,o19x3366,o19x3375,o19x3456,o19x3421,o19x3396])
noncomputable def q19x4f2_part_0007 : Tree := (.leaf [o19x3813,o19x3819,o19x3456,o19x3443])
noncomputable def q19x4f2_part_0008 : Tree := (.leaf [o19x3813,o19x3819,o19x3375,o19x3443])
noncomputable def q19x4f2_part_0009 : Tree := (.split [o19x3461, o19x3973, o19x3385,
    o19x3449, o19x3426] q19x4f2_part_0005 q19x4f2_part_0006 q19x4f2_part_0007 q19x4f2_part_0008)
noncomputable def q19x4f2_part_0010 : Tree := (.leaf [o19x3972, o19x3385, o19x3439])
noncomputable def q19x4f2_part_0011 : Tree := (.leaf [o19x3975])
noncomputable def q19x4f2_part_0012 : Tree := (.leaf [o19x3972,o19x3976,o19x3975,o19x3439])
noncomputable def q19x4f2_part_0013 : Tree := (.leaf [o19x3441,o19x3972,o19x3976,o19x3439])
noncomputable def q19x4f2_part_0014 : Tree := (.split [o19x3461, o19x3813, o19x3819,
    o19x3973, o19x3443, o19x3971, o19x3974, o19x3449,
   o19x3426] q19x4f2_part_0010 q19x4f2_part_0011 q19x4f2_part_0012 q19x4f2_part_0013)
noncomputable def q19x4f2_part_0015 : Tree := (.leaf [o19x3568, o19x3421, o19x3482])
noncomputable def q19x4f2_part_0016 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0017 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0018 : Tree := (.leaf [o19x3442,o19x3466])
noncomputable def q19x4f2_part_0019 : Tree := (.split [o19x3461, o19x3813, o19x3441,
    o19x3972, o19x3819, o19x3973, o19x3443, o19x3971,
   o19x3974, o19x3426, o19x3439] q19x4f2_part_0015 q19x4f2_part_0016 q19x4f2_part_0017
    q19x4f2_part_0018)
noncomputable def q19x4f2_part_0020 : Tree := (.split [o19x3401, o19x3364, o19x3403,
    o19x3404, o19x3365, o19x3432, o19x3405, o19x3367, o19x3368, o19x3964, o19x3407, o19x3369,
    o19x3370, o19x3412, o19x3414, o19x3416, o19x3372, o19x3378, o19x3965, o19x3934, o19x3689,
    o19x3381, o19x3966, o19x3384, o19x3437, o19x3438, o19x3428, o19x3429, o19x3967, o19x3399]
    q19x4f2_part_0004 q19x4f2_part_0009 q19x4f2_part_0014 q19x4f2_part_0019)
noncomputable def q19x4f2_part_0021 : Tree := (.leaf [o19x3362, o19x3366, o19x3432,
    o19x3375, o19x3457, o19x3460, o19x3396])
noncomputable def q19x4f2_part_0022 : Tree := (.leaf
    [o19x3362,o19x3366,o19x3682,o19x3975,o19x3457,o19x3460,o19x3396])
noncomputable def q19x4f2_part_0023 : Tree := (.leaf
    [o19x3813,o19x3432,o19x3850,o19x3975,o19x3552])
noncomputable def q19x4f2_part_0024 : Tree := (.leaf
    [o19x3813,o19x3432,o19x3819,o19x3975,o19x3974])
noncomputable def q19x4f2_part_0025 : Tree := (.split [o19x3365, o19x3964, o19x3370,
    o19x3412,
   o19x3378, o19x3934, o19x3977, o19x3437, o19x3426, o19x3428, o19x3395, o19x3978] q19x4f2_part_0021
    q19x4f2_part_0022 q19x4f2_part_0023 q19x4f2_part_0024)
noncomputable def q19x4f2_part_0026 : Tree := (.leaf [o19x3366, o19x3451, o19x3370,
    o19x3426])
noncomputable def q19x4f2_part_0027 : Tree := (.leaf [o19x3366,o19x3451])
noncomputable def q19x4f2_part_0028 : Tree := (.leaf [o19x3679,o19x3451,o19x3850])
noncomputable def q19x4f2_part_0029 : Tree := (.leaf
    [o19x3813,o19x3850,o19x3437,o19x3426,o19x3428])
noncomputable def q19x4f2_part_0030 : Tree := (.split [o19x3362, o19x3550, o19x3365,
    o19x3570, o19x3682, o19x3975, o19x3457, o19x3378,
   o19x3460, o19x3552, o19x3395] q19x4f2_part_0026 q19x4f2_part_0027 q19x4f2_part_0028
    q19x4f2_part_0029)
noncomputable def q19x4f2_part_0031 : Tree := (.leaf [o19x3365, o19x3819, o19x3934,
    o19x3977, o19x3426, o19x3428])
noncomputable def q19x4f2_part_0032 : Tree := (.leaf [o19x3395])
noncomputable def q19x4f2_part_0033 : Tree := (.leaf [o19x3980,o19x3698,o19x3819,o19x3981])
noncomputable def q19x4f2_part_0034 : Tree := (.leaf
    [o19x3365,o19x3432,o19x3980,o19x3819,o19x3977,o19x3428,o19x3981])
noncomputable def q19x4f2_part_0035 : Tree := (.split [o19x3813, o19x3550, o19x3850,
    o19x3570, o19x3976, o19x3975, o19x3552, o19x3979,
   o19x3978] q19x4f2_part_0031 q19x4f2_part_0032 q19x4f2_part_0033 q19x4f2_part_0034)
noncomputable def q19x4f2_part_0036 : Tree := (.leaf [o19x3443, o19x3429, o19x3967])
noncomputable def q19x4f2_part_0037 : Tree := (.leaf [o19x3976,o19x3426,o19x3978])
noncomputable def q19x4f2_part_0038 : Tree := (.leaf [o19x3976,o19x3443,o19x3978])
noncomputable def q19x4f2_part_0039 : Tree := (.leaf
    [o19x3982,o19x3972,o19x3976,o19x3429,o19x3967])
noncomputable def q19x4f2_part_0040 : Tree := (.split [o19x3813, o19x3365, o19x3432,
    o19x3964, o19x3819, o19x3412, o19x3975, o19x3934,
   o19x3977, o19x3974, o19x3437, o19x3428, o19x3979] q19x4f2_part_0036 q19x4f2_part_0037
    q19x4f2_part_0038 q19x4f2_part_0039)
noncomputable def q19x4f2_part_0041 : Tree := (.split [o19x3461, o19x3401, o19x3404,
    o19x3544, o19x3405, o19x3367, o19x3433, o19x3452,
   o19x3489, o19x3407, o19x3369, o19x3456, o19x3548, o19x3965, o19x3973, o19x3385, o19x3449,
   o19x3657, o19x3541, o19x3719, o19x3399] q19x4f2_part_0025 q19x4f2_part_0030 q19x4f2_part_0035
    q19x4f2_part_0040)
noncomputable def q19x4f2_part_0042 : Tree := (.leaf [o19x3365, o19x3964,
   o19x3412, o19x3414, o19x3429])
noncomputable def q19x4f2_part_0043 : Tree := (.leaf [o19x3365,o19x3456,o19x3990,o19x3991])
noncomputable def q19x4f2_part_0044 : Tree := (.leaf [o19x3933,o19x3414,o19x3990])
noncomputable def q19x4f2_part_0045 : Tree := (.leaf
    [o19x3365,o19x3933,o19x3412,o19x3414,o19x3429])
noncomputable def q19x4f2_part_0046 : Tree := (.split [o19x3401, o19x3432,
   o19x3367, o19x3433, o19x3714, o19x3972, o19x3428, o19x3399] q19x4f2_part_0042 q19x4f2_part_0043
    q19x4f2_part_0044 q19x4f2_part_0045)
noncomputable def q19x4f2_part_0047 : Tree := (.leaf [o19x3550, o19x3432, o19x3570,
    o19x3978])
noncomputable def q19x4f2_part_0048 : Tree := (.leaf
    [o19x3550,o19x3570,o19x3698,o19x3552,o19x3978])
noncomputable def q19x4f2_part_0049 : Tree := (.leaf [o19x3550,o19x3432,o19x3570,o19x3698])
noncomputable def q19x4f2_part_0050 : Tree := (.leaf [o19x3550,o19x3432,o19x3570,o19x3698])
noncomputable def q19x4f2_part_0051 : Tree := (.split [o19x3401, o19x3367, o19x3433,
    o19x3714, o19x3992, o19x3456, o19x3990, o19x3991] q19x4f2_part_0047 q19x4f2_part_0048
    q19x4f2_part_0049 q19x4f2_part_0050)
noncomputable def q19x4f2_part_0052 : Tree := (.leaf [o19x3401, o19x3456])
noncomputable def q19x4f2_part_0053 : Tree := (.leaf [o19x3401,o19x3456,o19x3996])
noncomputable def q19x4f2_part_0054 : Tree := (.leaf [o19x3997,o19x3456,o19x3996])
noncomputable def q19x4f2_part_0055 : Tree := (.leaf [o19x3997,o19x3996])
noncomputable def q19x4f2_part_0056 : Tree := (.split [o19x3432, o19x3367, o19x3433,
    o19x3714, o19x3796, o19x3698, o19x3669, o19x3992,
   o19x3933, o19x3990, o19x3993, o19x3994, o19x3888, o19x3823, o19x3995, o19x3991] q19x4f2_part_0052
    q19x4f2_part_0053 q19x4f2_part_0054 q19x4f2_part_0055)
noncomputable def q19x4f2_part_0057 : Tree := (.leaf [o19x3433, o19x3412])
noncomputable def q19x4f2_part_0058 : Tree := (.leaf [o19x3433])
noncomputable def q19x4f2_part_0059 : Tree := (.leaf [o19x3997,o19x3433,o19x3698])
noncomputable def q19x4f2_part_0060 : Tree := (.leaf [o19x3966])
noncomputable def q19x4f2_part_0061 : Tree := (.split [o19x3401, o19x3432, o19x3367,
    o19x3714, o19x3972, o19x3933, o19x3414, o19x3990,
   o19x3428, o19x3399] q19x4f2_part_0057 q19x4f2_part_0058 q19x4f2_part_0059 q19x4f2_part_0060)
noncomputable def q19x4f2_part_0062 : Tree := (.split [o19x3461, o19x3813, o19x3983,
    o19x3403, o19x3404, o19x3980, o19x3850, o19x3704,
   o19x3407, o19x3976, o19x3878, o19x3819, o19x3984, o19x3881, o19x3985, o19x3975, o19x3548,
   o19x3965, o19x3973, o19x3977, o19x3443, o19x3971, o19x3986, o19x3449, o19x3657, o19x3391,
   o19x3979, o19x3987, o19x3988, o19x3989, o19x3439, o19x3981] q19x4f2_part_0046 q19x4f2_part_0051
    q19x4f2_part_0056 q19x4f2_part_0061)
noncomputable def q19x4f2_part_0063 : Tree := (.leaf [o19x3750, o19x3965, o19x3466,
   o19x3426, o19x3967])
noncomputable def q19x4f2_part_0064 : Tree := (.leaf [o19x3965,o19x3973,o19x3426,o19x3967])
noncomputable def q19x4f2_part_0065 : Tree := (.leaf [o19x3975,o19x3965,o19x3973,o19x3990])
noncomputable def q19x4f2_part_0066 : Tree := (.leaf [o19x4003,o19x3990,o19x3466])
noncomputable def q19x4f2_part_0067 : Tree := (.split [o19x3461,
   o19x3441, o19x3442, o19x3368, o19x3381, o19x3986] q19x4f2_part_0063 q19x4f2_part_0064
    q19x4f2_part_0065 q19x4f2_part_0066)
noncomputable def q19x4f2_part_0068 : Tree := (.leaf [o19x3441, o19x3964, o19x3426,
    o19x3967])
noncomputable def q19x4f2_part_0069 : Tree := (.leaf [o19x3405,o19x3367,o19x3964,o19x3967])
noncomputable def q19x4f2_part_0070 : Tree := (.leaf [o19x3367,o19x3981])
noncomputable def q19x4f2_part_0071 : Tree := (.leaf [o19x3441,o19x3990,o19x3811])
noncomputable def q19x4f2_part_0072 : Tree := (.split [o19x3461, o19x3368, o19x3975,
    o19x3548, o19x3965, o19x3973, o19x3986, o19x3449,
   o19x3429] q19x4f2_part_0068 q19x4f2_part_0069 q19x4f2_part_0070 q19x4f2_part_0071)
noncomputable def q19x4f2_part_0073 : Tree := (.leaf [o19x4003])
noncomputable def q19x4f2_part_0074 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0075 : Tree := (.leaf [o19x4003])
noncomputable def q19x4f2_part_0076 : Tree := (.leaf [o19x3442,o19x4003])
noncomputable def q19x4f2_part_0077 : Tree := (.split [o19x3461, o19x3441, o19x3975,
    o19x3548, o19x3965, o19x3973, o19x3596, o19x3990,
   o19x3811] q19x4f2_part_0073 q19x4f2_part_0074 q19x4f2_part_0075 q19x4f2_part_0076)
noncomputable def q19x4f2_part_0078 : Tree := (.leaf [o19x3461,
   o19x3596, o19x3466])
noncomputable def q19x4f2_part_0079 : Tree := (.leaf
    [o19x3461,o19x3975,o19x3965,o19x3973,o19x3986,o19x3811])
noncomputable def q19x4f2_part_0080 : Tree := (.leaf
    [o19x3954,o19x3880,o19x3975,o19x3965,o19x3596,o19x3811])
noncomputable def q19x4f2_part_0081 : Tree := (.leaf [o19x3954,o19x3880,o19x3975,o19x3811])
noncomputable def q19x4f2_part_0082 : Tree := (.split [o19x4004, o19x3442, o19x3368,
    o19x4005, o19x3381, o19x4003, o19x3990] q19x4f2_part_0078 q19x4f2_part_0079 q19x4f2_part_0080
    q19x4f2_part_0081)
noncomputable def q19x4f2_part_0083 : Tree := (.split [o19x3401, o19x3813, o19x3403,
    o19x3365, o19x3432, o19x3982, o19x3972, o19x3407,
   o19x3976, o19x3878, o19x3819, o19x3984, o19x3933, o19x3412, o19x3414, o19x3998, o19x3968,
   o19x3999, o19x3372, o19x3706, o19x3934, o19x4000, o19x4001, o19x3971, o19x3966, o19x3974,
   o19x4002, o19x3970, o19x3428, o19x3979, o19x3485, o19x3439, o19x3399] q19x4f2_part_0067
    q19x4f2_part_0072 q19x4f2_part_0077 q19x4f2_part_0082)
noncomputable def q19x4f2_part_0084 : Tree := (.split [o19x3400, o19x3543, o19x3406,
    o19x3702, o19x3408, o19x3434, o19x3409,
    o19x3494, o19x3507, o19x3411, o19x3413, o19x3508, o19x3547, o19x3516, o19x3956, o19x3373,
    o19x3376, o19x3491, o19x3418, o19x3957, o19x3958, o19x3699, o19x3419, o19x3684, o19x3436,
    o19x3959, o19x3677, o19x3673, o19x3445, o19x3960, o19x3425, o19x3427, o19x3961, o19x3431,
    o19x3668, o19x3962, o19x3963, o19x3542, o19x3737] q19x4f2_part_0020 q19x4f2_part_0041
    q19x4f2_part_0062 q19x4f2_part_0083)
noncomputable def q19x4f2_part_0085 : Tree := (.leaf [o19x3365, o19x3409, o19x3542])
noncomputable def q19x4f2_part_0086 : Tree := (.leaf [o19x3698,o19x3683])
noncomputable def q19x4f2_part_0087 : Tree := (.leaf [o19x3850,o19x3714,o19x3698,o19x3976])
noncomputable def q19x4f2_part_0088 : Tree := (.leaf [o19x3850,o19x3976,o19x3409,o19x3542])
noncomputable def q19x4f2_part_0089 : Tree := (.split [o19x3400, o19x3545, o19x3679,
    o19x3544, o19x3451, o19x3639, o19x3975, o19x3457, o19x3376,
   o19x3692, o19x3460] q19x4f2_part_0085 q19x4f2_part_0086 q19x4f2_part_0087 q19x4f2_part_0088)
noncomputable def q19x4f2_part_0090 : Tree := (.leaf [o19x3544, o19x3690, o19x3383])
noncomputable def q19x4f2_part_0091 : Tree := (.leaf [o19x3715,o19x3383])
noncomputable def q19x4f2_part_0092 : Tree := (.leaf [o19x3850,o19x3715])
noncomputable def q19x4f2_part_0093 : Tree := (.leaf [o19x3544,o19x3980,o19x3850,o19x3715])
noncomputable def q19x4f2_part_0094 : Tree := (.split [o19x3545, o19x3676, o19x3451,
    o19x3698, o19x3678, o19x3992, o19x3692, o19x3693] q19x4f2_part_0090 q19x4f2_part_0091
    q19x4f2_part_0092 q19x4f2_part_0093)
noncomputable def q19x4f2_part_0095 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0096 : Tree := (.leaf [o19x3578,o19x3716])
noncomputable def q19x4f2_part_0097 : Tree := (.leaf [o19x3578,o19x3716,o19x3717])
noncomputable def q19x4f2_part_0098 : Tree := (.leaf [o19x3578])
noncomputable def q19x4f2_part_0099 : Tree := (.split [o19x3545, o19x3676, o19x3980,
    o19x3850, o19x3698, o19x3678, o19x3976, o19x3715,
   o19x3992, o19x4016, o19x3692] q19x4f2_part_0095 q19x4f2_part_0096 q19x4f2_part_0097
    q19x4f2_part_0098)
noncomputable def q19x4f2_part_0100 : Tree := (.leaf [o19x3545, o19x3679, o19x3451,
    o19x3409,
   o19x3692])
noncomputable def q19x4f2_part_0101 : Tree := (.leaf [o19x3545,o19x3679,o19x3715,o19x3692])
noncomputable def q19x4f2_part_0102 : Tree := (.leaf
    [o19x3545,o19x3679,o19x3715,o19x3409,o19x3692,o19x3981])
noncomputable def q19x4f2_part_0103 : Tree := (.leaf
    [o19x3878,o19x3409,o19x3979,o19x3431,o19x3962,o19x3981])
noncomputable def q19x4f2_part_0104 : Tree := (.split [o19x3400, o19x3544, o19x3980,
    o19x3850, o19x3714, o19x3698, o19x3976, o19x3992,
   o19x3413, o19x3975, o19x3376, o19x3542] q19x4f2_part_0100 q19x4f2_part_0101 q19x4f2_part_0102
    q19x4f2_part_0103)
noncomputable def q19x4f2_part_0105 : Tree := (.split [o19x3401, o19x3550, o19x3404,
   o19x3546, o19x3563, o19x3570, o19x3452, o19x3407, o19x3408, o19x3434, o19x3369, o19x3410,
   o19x3536, o19x3508, o19x3378, o19x3491, o19x4013, o19x3965, o19x3419, o19x4014, o19x3445,
   o19x3691, o19x3960, o19x3552, o19x4015, o19x3961, o19x3978, o19x3541, o19x3719] q19x4f2_part_0089
    q19x4f2_part_0094 q19x4f2_part_0099 q19x4f2_part_0104)
noncomputable def q19x4f2_part_0106 : Tree := (.leaf [o19x3665, o19x3383])
noncomputable def q19x4f2_part_0107 : Tree := (.leaf [o19x3665,o19x3578,o19x3383,o19x3716])
noncomputable def q19x4f2_part_0108 : Tree := (.leaf [o19x3665,o19x3578,o19x3716,o19x3717])
noncomputable def q19x4f2_part_0109 : Tree := (.leaf [o19x3665,o19x3578,o19x3716])
noncomputable def q19x4f2_part_0110 : Tree := (.split [o19x3691] q19x4f2_part_0106
    q19x4f2_part_0107 q19x4f2_part_0108 q19x4f2_part_0109)
noncomputable def q19x4f2_part_0111 : Tree := (.leaf [o19x3383])
noncomputable def q19x4f2_part_0112 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0113 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0114 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0115 : Tree := (.split [o19x3665,o19x3578,o19x3716,o19x3717]
    q19x4f2_part_0111 q19x4f2_part_0112 q19x4f2_part_0113 q19x4f2_part_0114)
noncomputable def q19x4f2_part_0116 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0117 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0118 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0119 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0120 : Tree := (.split
    [o19x3850,o19x3665,o19x3578,o19x3716,o19x3717] q19x4f2_part_0116 q19x4f2_part_0117
    q19x4f2_part_0118 q19x4f2_part_0119)
noncomputable def q19x4f2_part_0121 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0122 : Tree := (.leaf [o19x3665])
noncomputable def q19x4f2_part_0123 : Tree := (.leaf [o19x3665])
noncomputable def q19x4f2_part_0124 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0125 : Tree := (.split [o19x3850,o19x3578,o19x3716,o19x3717]
    q19x4f2_part_0121 q19x4f2_part_0122 q19x4f2_part_0123 q19x4f2_part_0124)
noncomputable def q19x4f2_part_0126 : Tree := (.split [o19x3545, o19x3401, o19x3676,
    o19x3513, o19x3648, o19x3404, o19x3679, o19x3714,
   o19x3452, o19x3698, o19x3571, o19x3572, o19x3678, o19x3715, o19x3992, o19x3410, o19x3670,
   o19x3639, o19x3536, o19x4013, o19x3675, o19x3693, o19x3541] q19x4f2_part_0110 q19x4f2_part_0115
    q19x4f2_part_0120 q19x4f2_part_0125)
noncomputable def q19x4f2_part_0127 : Tree := (.leaf [o19x3401, o19x3980])
noncomputable def q19x4f2_part_0128 : Tree := (.leaf [o19x3401,o19x3665])
noncomputable def q19x4f2_part_0129 : Tree := (.leaf [o19x3754,o19x4022])
noncomputable def q19x4f2_part_0130 : Tree := (.leaf [o19x3754,o19x4022,o19x3881])
noncomputable def q19x4f2_part_0131 : Tree := (.split [o19x3513, o19x3648, o19x4021,
    o19x3391] q19x4f2_part_0127 q19x4f2_part_0128 q19x4f2_part_0129 q19x4f2_part_0130)
noncomputable def q19x4f2_part_0132 : Tree := (.leaf [o19x3401])
noncomputable def q19x4f2_part_0133 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0134 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0135 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0136 : Tree := (.split
    [o19x3754,o19x3513,o19x3648,o19x4023,o19x4021,o19x4024] q19x4f2_part_0132 q19x4f2_part_0133
    q19x4f2_part_0134 q19x4f2_part_0135)
noncomputable def q19x4f2_part_0137 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0138 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0139 : Tree := (.leaf [o19x3812])
noncomputable def q19x4f2_part_0140 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0141 : Tree := (.split
    [o19x3754,o19x3513,o19x3648,o19x4023,o19x4022,o19x4021] q19x4f2_part_0137 q19x4f2_part_0138
    q19x4f2_part_0139 q19x4f2_part_0140)
noncomputable def q19x4f2_part_0142 : Tree := (.leaf [o19x3881,o19x4021])
noncomputable def q19x4f2_part_0143 : Tree := (.leaf [o19x4021])
noncomputable def q19x4f2_part_0144 : Tree := (.leaf [o19x4021])
noncomputable def q19x4f2_part_0145 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0146 : Tree := (.split
    [o19x3754,o19x4023,o19x3408,o19x4022,o19x4025] q19x4f2_part_0142 q19x4f2_part_0143
    q19x4f2_part_0144 q19x4f2_part_0145)
noncomputable def q19x4f2_part_0147 : Tree := (.split [o19x3545, o19x3983, o19x3676,
    o19x3997, o19x3830, o19x3850, o19x3714, o19x3452,
   o19x3698, o19x3571, o19x3572, o19x3976, o19x3818, o19x3715, o19x3434, o19x3410, o19x3639,
   o19x4017, o19x3706, o19x3578, o19x3661, o19x4018, o19x4019, o19x3994, o19x4020, o19x3717]
    q19x4f2_part_0131 q19x4f2_part_0136 q19x4f2_part_0141 q19x4f2_part_0146)
noncomputable def q19x4f2_part_0148 : Tree := (.leaf [o19x3400, o19x3813, o19x3563,
    o19x3978])
noncomputable def q19x4f2_part_0149 : Tree := (.leaf [o19x3400,o19x3545,o19x3678,o19x3715])
noncomputable def q19x4f2_part_0150 : Tree := (.leaf
    [o19x3400,o19x3813,o19x3678,o19x3715,o19x3414,o19x3888])
noncomputable def q19x4f2_part_0151 : Tree := (.leaf
    [o19x3400,o19x3813,o19x3414,o19x3996,o19x3888])
noncomputable def q19x4f2_part_0152 : Tree := (.split [o19x3401, o19x3550, o19x3570,
    o19x3878, o19x3409, o19x3819, o19x3369,
   o19x3536, o19x4017, o19x3690, o19x3413, o19x3508, o19x3378, o19x3491, o19x3419, o19x3960,
   o19x3552, o19x4027, o19x4015, o19x3961, o19x3962, o19x3542, o19x3991, o19x3719] q19x4f2_part_0148
    q19x4f2_part_0149 q19x4f2_part_0150 q19x4f2_part_0151)
noncomputable def q19x4f2_part_0153 : Tree := (.leaf [])
noncomputable def q19x4f2_part_0154 : Tree := (.leaf [o19x3717])
noncomputable def q19x4f2_part_0155 : Tree := (.leaf [o19x3997])
noncomputable def q19x4f2_part_0156 : Tree := (.leaf [o19x3997])
noncomputable def q19x4f2_part_0157 : Tree := (.split [o19x3545, o19x3401, o19x3676,
    o19x3570, o19x3678, o19x3818, o19x3715, o19x3639,
   o19x3536, o19x4017, o19x4013, o19x3970] q19x4f2_part_0153 q19x4f2_part_0154 q19x4f2_part_0155
    q19x4f2_part_0156)
noncomputable def q19x4f2_part_0158 : Tree := (.leaf [o19x3545, o19x3572, o19x3541])
noncomputable def q19x4f2_part_0159 : Tree := (.leaf [o19x3545,o19x3572,o19x3541])
noncomputable def q19x4f2_part_0160 : Tree := (.leaf [o19x3545,o19x3572])
noncomputable def q19x4f2_part_0161 : Tree := (.leaf [o19x3813,o19x3508,o19x3962,o19x3541])
noncomputable def q19x4f2_part_0162 : Tree := (.split [o19x3754, o19x3676, o19x3997,
    o19x3678, o19x3878, o19x3818, o19x3715, o19x3819,
   o19x4022, o19x3639, o19x3575, o19x3414, o19x3947, o19x4028, o19x3993, o19x4029, o19x3970,
   o19x3888, o19x3991, o19x3717] q19x4f2_part_0158 q19x4f2_part_0159 q19x4f2_part_0160
    q19x4f2_part_0161)
noncomputable def q19x4f2_part_0163 : Tree := (.leaf [o19x3400, o19x3401,
   o19x3436, o19x3960])
noncomputable def q19x4f2_part_0164 : Tree := (.leaf [o19x3754,o19x3550,o19x3715,o19x4030])
noncomputable def q19x4f2_part_0165 : Tree := (.leaf [o19x3754,o19x3715,o19x3933])
noncomputable def q19x4f2_part_0166 : Tree := (.leaf
    [o19x3754,o19x3432,o19x3796,o19x3933,o19x3823])
noncomputable def q19x4f2_part_0167 : Tree := (.split [o19x3813, o19x3997, o19x3406,
    o19x3407, o19x3878, o19x3409, o19x3819, o19x3536,
   o19x3690, o19x3413, o19x3508, o19x3414, o19x4013, o19x3996, o19x3950, o19x3443, o19x3419,
   o19x3993, o19x3888, o19x3962, o19x3542, o19x3541, o19x3991] q19x4f2_part_0163 q19x4f2_part_0164
    q19x4f2_part_0165 q19x4f2_part_0166)
noncomputable def q19x4f2_part_0168 : Tree := (.split [o19x3983, o19x3404, o19x3980,
    o19x3850, o19x3714, o19x3704, o19x3698, o19x3976,
   o19x3408, o19x3434, o19x3992, o19x4016, o19x3507, o19x3881, o19x3975, o19x3965, o19x3549,
   o19x3990, o19x3445, o19x3691, o19x3424, o19x3994, o19x3391, o19x4026, o19x3979, o19x3431,
   o19x3981] q19x4f2_part_0152 q19x4f2_part_0157 q19x4f2_part_0162 q19x4f2_part_0167)
noncomputable def q19x4f2_part_0169 : Tree := (.split [o19x3461, o19x3467, o19x3641,
    o19x3367, o19x3543, o19x3433, o19x3489, o19x3669,
   o19x3518, o19x4006, o19x3456, o19x3548, o19x3505, o19x4007, o19x3478, o19x3973, o19x3699,
   o19x4008, o19x4009, o19x4010, o19x3986, o19x3685, o19x3551, o19x3657, o19x3425, o19x3389,
   o19x4011, o19x3486, o19x4012, o19x3487, o19x3988] q19x4f2_part_0105 q19x4f2_part_0126
    q19x4f2_part_0147 q19x4f2_part_0168)
noncomputable def q19x4f2_part_0170 : Tree := (.leaf [o19x3432, o19x3796, o19x3413,
   o19x3937, o19x3986])
noncomputable def q19x4f2_part_0171 : Tree := (.leaf [o19x3715,o19x3986])
noncomputable def q19x4f2_part_0172 : Tree := (.leaf
    [o19x4041,o19x3793,o19x3796,o19x3818,o19x3715])
noncomputable def q19x4f2_part_0173 : Tree := (.leaf [o19x3869,o19x3793,o19x3796,o19x3937])
noncomputable def q19x4f2_part_0174 : Tree := (.split [o19x3404, o19x3543,
   o19x3406, o19x3698, o19x3408, o19x3409, o19x3984, o19x4040, o19x3456, o19x3548, o19x3950,
   o19x3549, o19x3445, o19x3961, o19x3962, o19x3823] q19x4f2_part_0170 q19x4f2_part_0171
    q19x4f2_part_0172 q19x4f2_part_0173)
noncomputable def q19x4f2_part_0175 : Tree := (.leaf [o19x3678, o19x4040, o19x3986,
   o19x3549, o19x3445])
noncomputable def q19x4f2_part_0176 : Tree := (.leaf [o19x3545,o19x3445])
noncomputable def q19x4f2_part_0177 : Tree := (.leaf [o19x3545])
noncomputable def q19x4f2_part_0178 : Tree := (.leaf
    [o19x3793,o19x3406,o19x4040,o19x3445,o19x3962])
noncomputable def q19x4f2_part_0179 : Tree := (.split [o19x3676, o19x3404, o19x3698,
    o19x3489, o19x3818, o19x3408, o19x3947, o19x3456,
   o19x4008, o19x4042, o19x4029, o19x4043, o19x3717] q19x4f2_part_0175 q19x4f2_part_0176
    q19x4f2_part_0177 q19x4f2_part_0178)
noncomputable def q19x4f2_part_0180 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0181 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0182 : Tree := (.split [o19x3813, o19x3980,
   o19x3830, o19x3433, o19x3976, o19x3992, o19x4037, o19x4016, o19x3507, o19x3414, o19x3881,
   o19x3975, o19x3973, o19x3443, o19x3990, o19x3691, o19x3424, o19x3389, o19x4038, o19x4011,
   o19x3391, o19x3995, o19x3987, o19x4039, o19x3439, o19x3542] q19x4f2_part_0174 q19x4f2_part_0179
    q19x4f2_part_0180 q19x4f2_part_0181)
noncomputable def q19x4f2_part_0183 : Tree := (.leaf [o19x3572, o19x3408])
noncomputable def q19x4f2_part_0184 : Tree := (.leaf [o19x3648,o19x3829,o19x4021])
noncomputable def q19x4f2_part_0185 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0186 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0187 : Tree := (.split [o19x4023, o19x3548, o19x3424]
    q19x4f2_part_0183 q19x4f2_part_0184 q19x4f2_part_0185 q19x4f2_part_0186)
noncomputable def q19x4f2_part_0188 : Tree := (.leaf [o19x3548])
noncomputable def q19x4f2_part_0189 : Tree := (.leaf [o19x3812])
noncomputable def q19x4f2_part_0190 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0191 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0192 : Tree := (.split [o19x3648,o19x3829,o19x4023,o19x4021]
    q19x4f2_part_0188 q19x4f2_part_0189 q19x4f2_part_0190 q19x4f2_part_0191)
noncomputable def q19x4f2_part_0193 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0194 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0195 : Tree := (.split [o19x3545, o19x3676, o19x3830,
    o19x3433, o19x3698, o19x3489, o19x3976, o19x3818,
   o19x3410, o19x3947, o19x3456, o19x3706, o19x4008, o19x4042, o19x3691, o19x4044, o19x4011,
   o19x4029, o19x3717] q19x4f2_part_0187 q19x4f2_part_0192 q19x4f2_part_0193 q19x4f2_part_0194)
noncomputable def q19x4f2_part_0196 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0197 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0198 : Tree := (.split [o19x3754, o19x3791, o19x3983,
    o19x3997, o19x3367, o19x4031, o19x3714, o19x3452,
   o19x3669, o19x3434, o19x4022, o19x4006, o19x3996, o19x3965, o19x4032, o19x3540, o19x4033,
   o19x3993, o19x4034, o19x3551, o19x4025, o19x4030, o19x4035, o19x3994, o19x3438, o19x3970,
   o19x3888, o19x3431, o19x3988, o19x4036, o19x3981, o19x3991] q19x4f2_part_0182 q19x4f2_part_0195
    q19x4f2_part_0196 q19x4f2_part_0197)
noncomputable def q19x4f2_part_0199 : Tree := (.leaf [o19x3401, o19x3372, o19x3419])
noncomputable def q19x4f2_part_0200 : Tree := (.leaf [o19x3401,o19x3372,o19x3419])
noncomputable def q19x4f2_part_0201 : Tree := (.leaf [o19x3988])
noncomputable def q19x4f2_part_0202 : Tree := (.leaf [o19x3751,o19x3401,o19x3801])
noncomputable def q19x4f2_part_0203 : Tree := (.split [o19x3983, o19x3365, o19x3442,
    o19x3412, o19x3413,
   o19x3706, o19x4003, o19x3422, o19x3440, o19x3399] q19x4f2_part_0199 q19x4f2_part_0200
    q19x4f2_part_0201 q19x4f2_part_0202)
noncomputable def q19x4f2_part_0204 : Tree := (.leaf [o19x3401, o19x3365, o19x3442,
    o19x3372, o19x3973, o19x3419, o19x4003])
noncomputable def q19x4f2_part_0205 : Tree := (.leaf
    [o19x3401,o19x3372,o19x3973,o19x3419,o19x3596])
noncomputable def q19x4f2_part_0206 : Tree := (.leaf [o19x3812,o19x3973])
noncomputable def q19x4f2_part_0207 : Tree := (.leaf [o19x3442,o19x4056])
noncomputable def q19x4f2_part_0208 : Tree := (.split [o19x3983, o19x3412, o19x3413,
    o19x3516, o19x3706, o19x3965, o19x3988, o19x3440,
   o19x3399] q19x4f2_part_0204 q19x4f2_part_0205 q19x4f2_part_0206 q19x4f2_part_0207)
noncomputable def q19x4f2_part_0209 : Tree := (.leaf [o19x3412,o19x3706,o19x3965])
noncomputable def q19x4f2_part_0210 : Tree := (.leaf [o19x3706,o19x3996,o19x3965,o19x3808])
noncomputable def q19x4f2_part_0211 : Tree := (.leaf [o19x3847,o19x3808])
noncomputable def q19x4f2_part_0212 : Tree := (.leaf [o19x3751])
noncomputable def q19x4f2_part_0213 : Tree := (.split [o19x3812,o19x3983,o19x3825,o19x4057]
    q19x4f2_part_0209 q19x4f2_part_0210 q19x4f2_part_0211 q19x4f2_part_0212)
noncomputable def q19x4f2_part_0214 : Tree := (.leaf [o19x3363, o19x3801, o19x3765])
noncomputable def q19x4f2_part_0215 : Tree := (.leaf [o19x3983])
noncomputable def q19x4f2_part_0216 : Tree := (.leaf [o19x3812,o19x3847,o19x3983])
noncomputable def q19x4f2_part_0217 : Tree := (.leaf [o19x3812,o19x3847,o19x3365])
noncomputable def q19x4f2_part_0218 : Tree := (.split [o19x3751, o19x3932, o19x3706,
    o19x4058, o19x4056, o19x3988, o19x3440, o19x3399] q19x4f2_part_0214 q19x4f2_part_0215
    q19x4f2_part_0216 q19x4f2_part_0217)
noncomputable def q19x4f2_part_0219 : Tree := (.split [o19x3400, o19x4004, o19x4050,
    o19x3432, o19x3954, o19x3982, o19x3878, o19x3408,
   o19x3434, o19x3409, o19x3880, o19x3956, o19x3998, o19x4051, o19x3374, o19x4052, o19x3975,
   o19x4053, o19x4054, o19x4055, o19x3443, o19x3684, o19x3966, o19x3990, o19x3673, o19x3445,
   o19x3484, o19x3927, o19x3431] q19x4f2_part_0203 q19x4f2_part_0208 q19x4f2_part_0213
    q19x4f2_part_0218)
noncomputable def q19x4f2_part_0220 : Tree := (.leaf [o19x3461, o19x3413, o19x3985,
    o19x3986, o19x3966, o19x4067, o19x3399])
noncomputable def q19x4f2_part_0221 : Tree := (.leaf
    [o19x3812,o19x3825,o19x3413,o19x3996,o19x3995])
noncomputable def q19x4f2_part_0222 : Tree := (.leaf [o19x3812,o19x3825,o19x3996])
noncomputable def q19x4f2_part_0223 : Tree := (.leaf
    [o19x3812,o19x4050,o19x3825,o19x3413,o19x3996])
noncomputable def q19x4f2_part_0224 : Tree := (.split [o19x3400, o19x3694, o19x3982,
   o19x3702, o19x3408, o19x3434, o19x4051, o19x3699, o19x3419, o19x3436, o19x4066, o19x3668,
   o19x3987] q19x4f2_part_0220 q19x4f2_part_0221 q19x4f2_part_0222 q19x4f2_part_0223)
noncomputable def q19x4f2_part_0225 : Tree := (.leaf [o19x3698, o19x3407, o19x3413,
    o19x3436,
   o19x3986])
noncomputable def q19x4f2_part_0226 : Tree := (.leaf
    [o19x3698,o19x3407,o19x3413,o19x3436,o19x3986,o19x4036])
noncomputable def q19x4f2_part_0227 : Tree := (.leaf [o19x3698,o19x4043,o19x4036])
noncomputable def q19x4f2_part_0228 : Tree := (.leaf [o19x3812,o19x3825])
noncomputable def q19x4f2_part_0229 : Tree := (.split [o19x3754, o19x3461, o19x3404,
    o19x3433, o19x3669, o19x3408, o19x3434, o19x3992,
   o19x3996, o19x4011, o19x3995, o19x3987] q19x4f2_part_0225 q19x4f2_part_0226 q19x4f2_part_0227
    q19x4f2_part_0228)
noncomputable def q19x4f2_part_0230 : Tree := (.leaf [o19x3408,
   o19x3995, o19x3987])
noncomputable def q19x4f2_part_0231 : Tree := (.leaf [o19x3404,o19x3408,o19x3995,o19x3987])
noncomputable def q19x4f2_part_0232 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0233 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0234 : Tree := (.split [o19x3812, o19x3754, o19x3791,
    o19x3825, o19x3869, o19x3434, o19x3996] q19x4f2_part_0230 q19x4f2_part_0231 q19x4f2_part_0232
    q19x4f2_part_0233)
noncomputable def q19x4f2_part_0235 : Tree := (.leaf [o19x3694, o19x4050, o19x3668])
noncomputable def q19x4f2_part_0236 : Tree := (.leaf [o19x3791,o19x3434,o19x4068])
noncomputable def q19x4f2_part_0237 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0238 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0239 : Tree := (.split [o19x3812, o19x3400, o19x3825,
    o19x3408, o19x3880, o19x4051, o19x3996, o19x3484] q19x4f2_part_0235 q19x4f2_part_0236
    q19x4f2_part_0237 q19x4f2_part_0238)
noncomputable def q19x4f2_part_0240 : Tree := (.split [o19x3561, o19x3983, o19x3997,
    o19x3432, o19x3367, o19x3878, o19x3409, o19x3507,
   o19x3516, o19x3956, o19x3374, o19x3975, o19x3965, o19x3973, o19x3443, o19x3684, o19x4059,
   o19x4009, o19x3990, o19x4060, o19x3445, o19x4061, o19x3389, o19x4062, o19x4063, o19x3888,
   o19x3431, o19x4064, o19x4065, o19x3988, o19x3991] q19x4f2_part_0224 q19x4f2_part_0229
    q19x4f2_part_0234 q19x4f2_part_0239)
noncomputable def q19x4f2_part_0241 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0242 : Tree := (.leaf [o19x3753])
noncomputable def q19x4f2_part_0243 : Tree := (.split [o19x3813, o19x3403, o19x3980,
    o19x3543, o19x4031, o19x3714, o19x3406, o19x3796,
   o19x3976, o19x4037, o19x3984, o19x3494, o19x3411, o19x3933, o19x4022, o19x3490, o19x3690,
   o19x3414, o19x3415, o19x3999, o19x4005, o19x3881, o19x3937, o19x4006, o19x4045, o19x3548,
   o19x3894, o19x4032, o19x4000, o19x4001, o19x4046, o19x3885, o19x3971, o19x4047, o19x3712,
   o19x3993, o19x4048, o19x3994, o19x3391, o19x3970, o19x3979, o19x3952, o19x3430, o19x3962,
   o19x3928, o19x4049, o19x3963, o19x3823, o19x4039, o19x3439, o19x3542, o19x3811, o19x3517]
    q19x4f2_part_0219 q19x4f2_part_0240 q19x4f2_part_0241 q19x4f2_part_0242)
noncomputable def q19x4f2_part_0244 : Tree := (.split [] q19x4f2_part_0084 q19x4f2_part_0169
    q19x4f2_part_0198 q19x4f2_part_0243)

noncomputable def q19x4f2 : Tree := q19x4f2_part_0244
theorem okq19x4f2 : (covered 19 dirs19 (2, 1, 4) (0, 1, 0) (1, 0, 1) q19x4f2 |||
  (sunMask% [
      "dz10/14z157/602z31/404040001z287/2108a44228001z14/1z11/1000001z91/2z242/187048",
      "00000e010009z13/304c0209000000008z208/11z17/8z57/f1669cf9be6cd02440f1b80000002",
      "346681b8d850001771cz56/2040000001908z15/84000001z100/c88z33/91220004z97/1422z2",
      "6/4120006400000012z253/8z31/3044981524001z20/8000120020000c1z190/40802000001z8",
      "4/40800000001z36/10300800000001z23/810002z242/102880000004z22/23z12/c032b00ca8",
      "004z25/2402800508z86/1000000001008z20/104z109/8z102/102z31/2040008z244/2z12/4z",
      "31/200480812z15/8z16/2z106/3z15/4z73/4100000004220c2208z13/10600000001000004z9",
      "5/8545800000200028bz13/1418008b001600019z227/1z11/58z27/1800010000000001081124",
      "0509z22/12400048009000304z142/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
