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


/-- Subdivision tree `q19x4f4` for the tripleq19x4face4 case. -/
noncomputable def q19x4f4_part_0000 : Tree := (.leaf [o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0001 : Tree := (.leaf [o19x3463,o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0003 : Tree := (.leaf [o19x3463,o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0004 : Tree := (.split [o19x3446] q19x4f4_part_0000
    q19x4f4_part_0001 q19x4f4_part_0002 q19x4f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0007 : Tree := (.leaf [o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0009 : Tree := (.split [o19x3463,o19x3385] q19x4f4_part_0005
    q19x4f4_part_0006 q19x4f4_part_0007 q19x4f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0010 : Tree := (.leaf [o19x3463,o19x3971,o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0013 : Tree := (.leaf [o19x4134])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0014 : Tree := (.leaf [o19x4134])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0015 : Tree := (.split [o19x3463,o19x3446] q19x4f4_part_0011
    q19x4f4_part_0012 q19x4f4_part_0013 q19x4f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0016 : Tree := (.split [o19x3400, o19x3401, o19x3568,
    o19x3364, o19x3402, o19x3403, o19x3915, o19x3405, o19x3368,
    o19x3964, o19x3406, o19x3434, o19x3455, o19x3369, o19x3410, o19x3411, o19x3413, o19x3435,
    o19x3372, o19x3418, o19x3443, o19x3419, o19x3436, o19x3423, o19x3431, o19x3967, o19x3737,
    o19x3399] q19x4f4_part_0004 q19x4f4_part_0009 q19x4f4_part_0010 q19x4f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0017 : Tree := (.leaf [o19x3419])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0018 : Tree := (.leaf [o19x3602,o19x3419])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0019 : Tree := (.leaf [o19x3602,o19x3443,o19x3419])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0020 : Tree := (.leaf [o19x3602,o19x4134,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0021 : Tree := (.split [o19x3410, o19x3385, o19x3423,
    o19x3399] q19x4f4_part_0017 q19x4f4_part_0018 q19x4f4_part_0019 q19x4f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0022 : Tree := (.leaf [o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0023 : Tree := (.leaf [o19x3566,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0024 : Tree := (.leaf [o19x4134,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0025 : Tree := (.leaf [o19x3566,o19x4134])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0026 : Tree := (.split
    [o19x3602,o19x3563,o19x3410,o19x3385,o19x3399] q19x4f4_part_0022 q19x4f4_part_0023
    q19x4f4_part_0024 q19x4f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0027 : Tree := (.leaf [o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0029 : Tree := (.leaf [o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0030 : Tree := (.leaf [o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0031 : Tree := (.split
    [o19x3602,o19x4134,o19x4136,o19x3443,o19x3399] q19x4f4_part_0027 q19x4f4_part_0028
    q19x4f4_part_0029 q19x4f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0032 : Tree := (.leaf [o19x3563,o19x3399])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0033 : Tree := (.leaf [o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0034 : Tree := (.leaf [o19x3891,o19x3399])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0035 : Tree := (.leaf [o19x3891,o19x3399])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0036 : Tree := (.split [o19x3602,o19x4134,o19x4136]
    q19x4f4_part_0032 q19x4f4_part_0033 q19x4f4_part_0034 q19x4f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0037 : Tree := (.split [o19x3401, o19x3561, o19x3568,
    o19x3364, o19x3402, o19x3403, o19x3366, o19x3405,
   o19x3368, o19x3406, o19x3455, o19x3984, o19x3447, o19x3555, o19x3514, o19x3413, o19x3435,
   o19x3372, o19x3375, o19x3381, o19x3463, o19x3421, o19x4135, o19x3562, o19x3493, o19x3737]
    q19x4f4_part_0021 q19x4f4_part_0026 q19x4f4_part_0031 q19x4f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0038 : Tree := (.leaf [o19x3915])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0039 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0041 : Tree := (.leaf [o19x3915])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0042 : Tree := (.split [o19x3813,
   o19x3364, o19x3405, o19x3368, o19x3413, o19x3967] q19x4f4_part_0038 q19x4f4_part_0039
    q19x4f4_part_0040 q19x4f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0043 : Tree := (.leaf
    [o19x3568,o19x3364,o19x3405,o19x3368,o19x3984])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0044 : Tree := (.leaf [o19x3596])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0045 : Tree := (.leaf [o19x3915,o19x4142])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0046 : Tree := (.leaf [o19x4142])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0047 : Tree := (.leaf [o19x3915,o19x3801])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0048 : Tree := (.split
    [o19x3813,o19x3368,o19x3984,o19x3413,o19x4005,o19x4141,o19x3928] q19x4f4_part_0044
    q19x4f4_part_0045 q19x4f4_part_0046 q19x4f4_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0049 : Tree := (.leaf [o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0050 : Tree := (.leaf [o19x3568,o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0051 : Tree := (.leaf [o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0052 : Tree := (.leaf [o19x4005,o19x3993])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0053 : Tree := (.split
    [o19x3813,o19x3915,o19x3984,o19x3801,o19x4143,o19x4141,o19x3744] q19x4f4_part_0049
    q19x4f4_part_0050 q19x4f4_part_0051 q19x4f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0054 : Tree := (.split [o19x3400, o19x3401, o19x3403,
    o19x3432, o19x3980, o19x4134, o19x3406, o19x3972,
   o19x3434, o19x3409, o19x3411, o19x3933, o19x3750, o19x3956, o19x3998, o19x3968, o19x3372,
   o19x3376, o19x4136, o19x4137, o19x4138, o19x4080, o19x3443, o19x3381, o19x3463, o19x4139,
   o19x4003, o19x3423, o19x3673, o19x3431, o19x4140, o19x3737, o19x3446] q19x4f4_part_0042
    q19x4f4_part_0043 q19x4f4_part_0048 q19x4f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0055 : Tree := (.leaf [o19x3401, o19x3364, o19x3403,
    o19x3405, o19x3368,
   o19x3933, o19x3435, o19x4105, o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0056 : Tree := (.leaf [o19x3368,o19x3933,o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0058 : Tree := (.leaf [o19x3933,o19x4015,o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0059 : Tree := (.leaf [o19x3933,o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0060 : Tree := (.split
    [o19x3401,o19x3891,o19x3364,o19x3603,o19x4105] q19x4f4_part_0056 q19x4f4_part_0057
    q19x4f4_part_0058 q19x4f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0061 : Tree := (.leaf [o19x3401, o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0062 : Tree := (.leaf [o19x3401,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0063 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0064 : Tree := (.leaf [o19x3401,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0065 : Tree := (.split [o19x3364, o19x3403, o19x3933,
    o19x3372, o19x4052, o19x4138, o19x3746, o19x4015,
   o19x3446] q19x4f4_part_0061 q19x4f4_part_0062 q19x4f4_part_0063 q19x4f4_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0066 : Tree := (.leaf [o19x3401, o19x4015])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0067 : Tree := (.leaf [o19x3825])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0068 : Tree := (.leaf [o19x3949,o19x4015])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0069 : Tree := (.leaf [o19x3825,o19x3940,o19x3949])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0070 : Tree := (.split [o19x3891, o19x3721, o19x3933,
    o19x4040, o19x4052, o19x3731, o19x3746, o19x4148] q19x4f4_part_0066 q19x4f4_part_0067
    q19x4f4_part_0068 q19x4f4_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0071 : Tree := (.split [o19x3400, o19x3568, o19x3602,
    o19x3432, o19x3915, o19x4144, o19x4134, o19x3972,
   o19x3409, o19x3984, o19x4016, o19x3801, o19x3750, o19x3633, o19x3998, o19x3937, o19x4145,
   o19x4136, o19x4137, o19x4142, o19x3381, o19x3463, o19x4139, o19x3597, o19x4146, o19x3727,
   o19x3744, o19x4147, o19x3737] q19x4f4_part_0055 q19x4f4_part_0060 q19x4f4_part_0065
    q19x4f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0072 : Tree := (.split [o19x3450, o19x3404, o19x3739,
    o19x3442, o19x3462, o19x3408, o19x3370,
    o19x3490, o19x3537, o19x3412, o19x3414, o19x3415, o19x3416, o19x3465, o19x4127, o19x3688,
    o19x3417, o19x3379, o19x4128, o19x4129, o19x3732, o19x3420, o19x3565, o19x3924, o19x4130,
    o19x3464, o19x3422, o19x4131, o19x3926, o19x3724, o19x3466, o19x3428, o19x3429, o19x4132,
    o19x4133, o19x3961, o19x3611, o19x3930, o19x4039, o19x3439, o19x3542, o19x3440]
    q19x4f4_part_0016 q19x4f4_part_0037 q19x4f4_part_0054 q19x4f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0073 : Tree := (.leaf [o19x3621, o19x3401, o19x3381])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0074 : Tree := (.leaf [o19x3621,o19x3567,o19x3612])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0075 : Tree := (.leaf [o19x3621,o19x3567,o19x3746])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0076 : Tree := (.leaf [o19x3621,o19x3567,o19x3746])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0077 : Tree := (.split [o19x3450, o19x3362, o19x3404,
   o19x3366, o19x3495, o19x3566, o19x3405, o19x3462, o19x4134, o19x3368, o19x3686, o19x3408,
   o19x3984, o19x3370, o19x3414, o19x3415, o19x3465, o19x3373, o19x3520, o19x3985, o19x4045,
   o19x3521, o19x3375, o19x4119, o19x3741, o19x3420, o19x3421, o19x3524, o19x3464, o19x3422,
   o19x3926, o19x3429, o19x3729] q19x4f4_part_0073 q19x4f4_part_0074 q19x4f4_part_0075
    q19x4f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0078 : Tree := (.leaf [o19x3621, o19x3751, o19x3567,
    o19x3362, o19x3624, o19x3468, o19x3739, o19x3495,
   o19x3566, o19x3612, o19x3369, o19x3746])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0079 : Tree := (.leaf [o19x3621, o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0080 : Tree := (.leaf [o19x3621,o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0081 : Tree := (.leaf [o19x3825,o19x3972,o19x3933])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0082 : Tree := (.leaf [o19x3825,o19x3972,o19x3933])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0083 : Tree := (.split [o19x3495, o19x3408,
   o19x3937, o19x4040, o19x3520, o19x3521, o19x3375] q19x4f4_part_0079 q19x4f4_part_0080
    q19x4f4_part_0081 q19x4f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0084 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0085 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0086 : Tree := (.leaf [o19x3825])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0087 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0088 : Tree := (.split
    [o19x3567,o19x3495,o19x3368,o19x3408,o19x4152] q19x4f4_part_0084 q19x4f4_part_0085
    q19x4f4_part_0086 q19x4f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0089 : Tree := (.leaf [o19x3520])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0090 : Tree := (.leaf [o19x3520,o19x4073])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0091 : Tree := (.leaf [o19x3949,o19x4039])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0092 : Tree := (.leaf [o19x3913])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0093 : Tree := (.split
    [o19x3825,o19x3972,o19x3940,o19x3933,o19x4146,o19x4153] q19x4f4_part_0089 q19x4f4_part_0090
    q19x4f4_part_0091 q19x4f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0094 : Tree := (.leaf
    [o19x3825,o19x3792,o19x3972,o19x3940,o19x3933,o19x4153,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0095 : Tree := (.split [o19x3751, o19x3568, o19x3891,
    o19x3658, o19x3739, o19x3815, o19x3915, o19x4134,
   o19x3916, o19x3932, o19x3984, o19x4045, o19x3417, o19x4136, o19x4077, o19x4151, o19x4142,
   o19x3746, o19x3381, o19x4139, o19x3926, o19x3728, o19x3440] q19x4f4_part_0083 q19x4f4_part_0088
    q19x4f4_part_0093 q19x4f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0096 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0097 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0098 : Tree := (.leaf
    [o19x3825,o19x4134,o19x3984,o19x4139,o19x3728])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0099 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0100 : Tree := (.split [o19x3751, o19x3362, o19x3891,
    o19x3658, o19x3634, o19x3624, o19x3792, o19x3739,
   o19x3495, o19x3566, o19x3916, o19x3938, o19x3521, o19x3579, o19x3417, o19x4077, o19x3746,
   o19x3534] q19x4f4_part_0096 q19x4f4_part_0097 q19x4f4_part_0098 q19x4f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0101 : Tree := (.split [o19x3400, o19x3721, o19x3738,
    o19x3602, o19x3442, o19x3603, o19x3917, o19x3455,
   o19x3529, o19x3633, o19x3435, o19x4118, o19x3644, o19x4149, o19x4127, o19x4105, o19x3730,
   o19x4076, o19x4092, o19x4079, o19x4080, o19x3731, o19x3444, o19x3463, o19x3626, o19x3597,
   o19x3387, o19x4067, o19x3727, o19x4150, o19x3737] q19x4f4_part_0077 q19x4f4_part_0078
    q19x4f4_part_0095 q19x4f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0102 : Tree := (.leaf [o19x3416, o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0103 : Tree := (.leaf [o19x3915,o19x3416])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0104 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0105 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0106 : Tree := (.split [o19x3401, o19x3813, o19x3750,
    o19x3880,
   o19x3706, o19x3381, o19x3673, o19x3963, o19x3542] q19x4f4_part_0102 q19x4f4_part_0103
    q19x4f4_part_0104 q19x4f4_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0107 : Tree := (.leaf [o19x3401, o19x3880, o19x3416,
    o19x3542])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0108 : Tree := (.leaf [o19x3401,o19x3880,o19x3416,o19x3542])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0109 : Tree := (.leaf [o19x4031,o19x3880,o19x3765,o19x3542])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0110 : Tree := (.leaf [o19x3880,o19x3416,o19x3765])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0111 : Tree := (.split [o19x3813, o19x3404, o19x3915,
    o19x3845, o19x3750, o19x4145, o19x3381, o19x3673,
   o19x3727, o19x3963] q19x4f4_part_0107 q19x4f4_part_0108 q19x4f4_part_0109 q19x4f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0112 : Tree := (.leaf [o19x3548, o19x4054, o19x3885,
    o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0113 : Tree := (.leaf [o19x3750,o19x4054,o19x3381,o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0114 : Tree := (.leaf [o19x3847,o19x4054])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0115 : Tree := (.leaf [o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0116 : Tree := (.split [o19x3813, o19x4031, o19x3845,
    o19x3880, o19x3374, o19x3765, o19x3706, o19x3963,
   o19x3988, o19x3542, o19x3811] q19x4f4_part_0112 q19x4f4_part_0113 q19x4f4_part_0114
    q19x4f4_part_0115)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0117 : Tree := (.leaf [o19x3813, o19x3374])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0118 : Tree := (.leaf [o19x3769])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0119 : Tree := (.leaf [o19x3813,o19x3374])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0120 : Tree := (.leaf [o19x3913,o19x3769])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0121 : Tree := (.split [o19x3847, o19x3915, o19x4031,
    o19x3845, o19x3879, o19x4160, o19x3750, o19x3765,
   o19x3988] q19x4f4_part_0117 q19x4f4_part_0118 q19x4f4_part_0119 q19x4f4_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0122 : Tree := (.split [o19x3400, o19x3739, o19x3432,
    o19x3442, o19x3543,
   o19x3972, o19x3434, o19x3411, o19x3414, o19x3956, o19x3999, o19x4005, o19x3937, o19x4052,
   o19x3376, o19x3417, o19x4032, o19x4057, o19x4000, o19x4046, o19x3443, o19x3549, o19x4143,
   o19x3990, o19x3993, o19x3422, o19x4131, o19x4141, o19x3979, o19x4159, o19x4064, o19x3611,
   o19x4039, o19x3488, o19x3439, o19x3440] q19x4f4_part_0106 q19x4f4_part_0111 q19x4f4_part_0116
    q19x4f4_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0123 : Tree := (.leaf [o19x3372, o19x4046, o19x4143,
    o19x3673, o19x3542])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0124 : Tree := (.leaf [o19x4105,o19x3730,o19x4092,o19x3511])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0125 : Tree := (.leaf
    [o19x3847,o19x3880,o19x4005,o19x3765,o19x4046])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0126 : Tree := (.leaf
    [o19x3847,o19x3765,o19x3730,o19x4143,o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0127 : Tree := (.split [o19x3408, o19x3434, o19x3797,
    o19x3411, o19x3633, o19x3937,
   o19x4145, o19x3417, o19x3479, o19x3732, o19x3463, o19x3993, o19x3422, o19x3429, o19x3727,
   o19x4039] q19x4f4_part_0123 q19x4f4_part_0124 q19x4f4_part_0125 q19x4f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0128 : Tree := (.leaf [o19x3891,
   o19x3408, o19x3937, o19x4105, o19x3429])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0129 : Tree := (.leaf [o19x3847,o19x3568,o19x3891,o19x3408])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0130 : Tree := (.leaf
    [o19x3847,o19x3408,o19x3373,o19x3769,o19x3429])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0131 : Tree := (.leaf
    [o19x3891,o19x3721,o19x3913,o19x3765,o19x3769,o19x4162,o19x4163])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0132 : Tree := (.split [o19x3825, o19x3602, o19x3920,
    o19x3633, o19x4149, o19x3854, o19x3730, o19x3417,
   o19x4092, o19x3479, o19x3463, o19x3422, o19x3511, o19x4146, o19x3727] q19x4f4_part_0128
    q19x4f4_part_0129 q19x4f4_part_0130 q19x4f4_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0133 : Tree := (.leaf [o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0135 : Tree := (.leaf [o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0136 : Tree := (.leaf [o19x3900])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0137 : Tree := (.split [o19x3847, o19x3913, o19x3434,
    o19x3797, o19x3411, o19x4160, o19x3920, o19x3956,
   o19x3373, o19x3765, o19x3854, o19x3730, o19x4053, o19x4064, o19x4039] q19x4f4_part_0133
    q19x4f4_part_0134 q19x4f4_part_0135 q19x4f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0138 : Tree := (.leaf [o19x3602, o19x3373, o19x3900,
   o19x4039])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0139 : Tree := (.leaf
    [o19x3755,o19x3721,o19x3602,o19x4092,o19x4163])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0140 : Tree := (.leaf [o19x3921,o19x3373,o19x3802,o19x3436])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0141 : Tree := (.leaf
    [o19x3602,o19x3921,o19x3802,o19x4092,o19x4163])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0142 : Tree := (.split [o19x3847, o19x3913, o19x3916,
    o19x3411, o19x4160, o19x3920, o19x3633, o19x3765,
   o19x3730, o19x3417, o19x3769, o19x4053, o19x4162] q19x4f4_part_0138 q19x4f4_part_0139
    q19x4f4_part_0140 q19x4f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0143 : Tree := (.split [o19x3400, o19x3738, o19x3739,
    o19x3432, o19x3815, o19x3915, o19x3442, o19x3972,
   o19x3750, o19x3414, o19x3999, o19x4052, o19x3949, o19x4136, o19x4161, o19x4138, o19x3746,
   o19x3381, o19x4131, o19x3901, o19x3961, o19x4159, o19x3963, o19x3611, o19x4117, o19x3488,
   o19x3439, o19x3440] q19x4f4_part_0127 q19x4f4_part_0132 q19x4f4_part_0137 q19x4f4_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0144 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0145 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0146 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0147 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0148 : Tree := (.split [o19x3400, o19x3813, o19x3434,
    o19x3374, o19x3962] q19x4f4_part_0144 q19x4f4_part_0145 q19x4f4_part_0146 q19x4f4_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0151 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0152 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0153 : Tree := (.split
    [o19x3400,o19x3913,o19x3739,o19x3750,o19x3769,o19x4169,o19x3901] q19x4f4_part_0149
    q19x4f4_part_0150 q19x4f4_part_0151 q19x4f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0154 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0155 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0156 : Tree := (.split [o19x3847, o19x3403, o19x3543,
    o19x4031, o19x3714, o19x3406, o19x3972, o19x3845,
   o19x3459, o19x3797, o19x3879, o19x3411, o19x4160, o19x3414, o19x3880, o19x3956, o19x3999,
   o19x4005, o19x4164, o19x3465, o19x3937, o19x3765, o19x4052, o19x4045, o19x4165, o19x4077,
   o19x4166, o19x4167, o19x4168, o19x3379, o19x3882, o19x4032, o19x4053, o19x4057, o19x4000,
   o19x4001, o19x3436, o19x3990, o19x3993, o19x4062, o19x3928, o19x4064, o19x4049, o19x3963,
   o19x4039, o19x3988] q19x4f4_part_0148 q19x4f4_part_0153 q19x4f4_part_0154 q19x4f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0160 : Tree := (.leaf [o19x3799])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0161 : Tree := (.split [o19x3400, o19x3739, o19x3860,
   o19x3414, o19x3956, o19x4005, o19x3937, o19x3988] q19x4f4_part_0157 q19x4f4_part_0158
    q19x4f4_part_0159 q19x4f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0162 : Tree := (.leaf [o19x4005,o19x3373])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0163 : Tree := (.leaf [o19x3564,o19x3799,o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0164 : Tree := (.leaf [o19x3799,o19x4005,o19x3937])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0165 : Tree := (.leaf [o19x3799])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0166 : Tree := (.split
    [o19x3400,o19x3739,o19x3914,o19x3860,o19x3921,o19x4117] q19x4f4_part_0162 q19x4f4_part_0163
    q19x4f4_part_0164 q19x4f4_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0167 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0168 : Tree := (.leaf [o19x4005, o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0169 : Tree := (.leaf [o19x4118,o19x4005])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0170 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0171 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0172 : Tree := (.split [o19x3869, o19x3914, o19x3860,
    o19x3734, o19x3473, o19x3880, o19x3921, o19x4070,
   o19x3937, o19x3802, o19x4171, o19x3436, o19x3562, o19x4117] q19x4f4_part_0168 q19x4f4_part_0169
    q19x4f4_part_0170 q19x4f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0173 : Tree := (.split [o19x3847, o19x3913, o19x3826,
    o19x3793, o19x3915, o19x3916, o19x3972, o19x3845,
   o19x3917, o19x3797, o19x3411, o19x4160, o19x3920, o19x3999, o19x3765, o19x3730, o19x4165,
   o19x4166, o19x3923, o19x3769, o19x4169, o19x4053, o19x4057, o19x4000, o19x4170, o19x3898,
   o19x3900, o19x4162, o19x3901, o19x4062, o19x3928] q19x4f4_part_0161 q19x4f4_part_0166
    q19x4f4_part_0167 q19x4f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0174 : Tree := (.split [o19x3751, o19x3544, o19x3980,
    o19x3954, o19x3982, o19x3462, o19x4134, o19x3932,
   o19x4037, o19x3984, o19x4016, o19x3933, o19x3801, o19x3412, o19x3415, o19x4154, o19x3998,
   o19x4051, o19x4155, o19x4156, o19x4080, o19x4055, o19x3736, o19x4142, o19x3420, o19x4139,
   o19x3837, o19x3899, o19x3691, o19x3428, o19x4015, o19x4157, o19x4132, o19x3744, o19x3930,
   o19x3931, o19x4158, o19x3398] q19x4f4_part_0122 q19x4f4_part_0143 q19x4f4_part_0156
    q19x4f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0175 : Tree := (.leaf [o19x3568, o19x3408])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0176 : Tree := (.leaf [o19x3568,o19x3728])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0177 : Tree := (.leaf [o19x3765])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0179 : Tree := (.split [o19x3891, o19x3721, o19x4178,
    o19x4016, o19x4149, o19x3977, o19x4139] q19x4f4_part_0175 q19x4f4_part_0176 q19x4f4_part_0177
    q19x4f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0180 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0181 : Tree := (.leaf [o19x3568,o19x3792])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0182 : Tree := (.leaf [o19x3802])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0183 : Tree := (.leaf [o19x3792])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0184 : Tree := (.split
    [o19x3891,o19x3721,o19x3402,o19x3914,o19x4016,o19x3804,o19x4139] q19x4f4_part_0180
    q19x4f4_part_0181 q19x4f4_part_0182 q19x4f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0185 : Tree := (.leaf
    [o19x3755,o19x3721,o19x3826,o19x3914,o19x4016,o19x3411,o19x3802,o19x3765])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0186 : Tree := (.leaf [o19x4139])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0187 : Tree := (.leaf [o19x4180])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0188 : Tree := (.leaf [o19x3411])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0189 : Tree := (.leaf [o19x3761])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0190 : Tree := (.split [o19x3891, o19x3402, o19x3826,
    o19x3914, o19x3921, o19x3802, o19x3765, o19x4179] q19x4f4_part_0186 q19x4f4_part_0187
    q19x4f4_part_0188 q19x4f4_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0191 : Tree := (.split [o19x3751, o19x3400, o19x3658,
   o19x3602, o19x3739, o19x3432, o19x3815, o19x3462, o19x4134, o19x3984, o19x3933, o19x3412,
   o19x3633, o19x3644, o19x4040, o19x4092, o19x3769, o19x4177, o19x3626, o19x4163, o19x4157,
   o19x3744] q19x4f4_part_0179 q19x4f4_part_0184 q19x4f4_part_0185 q19x4f4_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0192 : Tree := (.leaf [o19x4139])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0194 : Tree := (.leaf [o19x3802])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0195 : Tree := (.leaf [o19x3802])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0196 : Tree := (.split [o19x3721, o19x3792, o19x4127,
   o19x3731] q19x4f4_part_0192 q19x4f4_part_0193 q19x4f4_part_0194 q19x4f4_part_0195)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0198 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0199 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0200 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0201 : Tree := (.split [o19x3757,o19x3721,o19x3792,o19x4127]
    q19x4f4_part_0197 q19x4f4_part_0198 q19x4f4_part_0199 q19x4f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0202 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0203 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0206 : Tree := (.split [o19x3826,o19x3462,o19x3761,o19x3867]
    q19x4f4_part_0202 q19x4f4_part_0203 q19x4f4_part_0204 q19x4f4_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0207 : Tree := (.leaf [o19x3856,o19x3761])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0208 : Tree := (.split [o19x3751, o19x3400, o19x3891,
    o19x3658, o19x3402, o19x3602, o19x3739, o19x3914,
   o19x3815, o19x4180, o19x3938, o19x3917, o19x3799, o19x3474, o19x3804, o19x4077, o19x4092,
   o19x4151, o19x4055, o19x3626, o19x3925, o19x3936] q19x4f4_part_0196 q19x4f4_part_0201
    q19x4f4_part_0206 q19x4f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0209 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0210 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0211 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0212 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0213 : Tree := (.split [o19x3658, o19x3739, o19x3564,
   o19x3984, o19x4092, o19x3744] q19x4f4_part_0209 q19x4f4_part_0210 q19x4f4_part_0211
    q19x4f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0214 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0215 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0216 : Tree := (.leaf [o19x4180])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0217 : Tree := (.leaf [o19x4180])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0218 : Tree := (.split
    [o19x3658,o19x3402,o19x3739,o19x4092,o19x3744] q19x4f4_part_0214 q19x4f4_part_0215
    q19x4f4_part_0216 q19x4f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0219 : Tree := (.leaf [o19x3403,o19x3980,o19x4171])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0220 : Tree := (.leaf [o19x3658,o19x4092])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0221 : Tree := (.leaf [o19x3403,o19x3937,o19x4171])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0222 : Tree := (.leaf [o19x3403,o19x3815])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0223 : Tree := (.split
    [o19x3795,o19x3849,o19x3785,o19x3744,o19x3929] q19x4f4_part_0219 q19x4f4_part_0220
    q19x4f4_part_0221 q19x4f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0228 : Tree := (.split
    [o19x3658,o19x3795,o19x3761,o19x4180,o19x4092,o19x3849,o19x3785] q19x4f4_part_0224
    q19x4f4_part_0225 q19x4f4_part_0226 q19x4f4_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0229 : Tree := (.split [o19x3751, o19x3755, o19x3826,
    o19x3793, o19x3914, o19x3814, o19x3462, o19x3860,
   o19x3917, o19x3799, o19x3411, o19x3933, o19x3734, o19x3412, o19x4154, o19x3921, o19x3802,
   o19x4040, o19x3765, o19x4179, o19x4165, o19x4181, o19x4166, o19x3769, o19x4055, o19x4139,
   o19x3898, o19x3901, o19x3909, o19x3562, o19x3928] q19x4f4_part_0213 q19x4f4_part_0218
    q19x4f4_part_0223 q19x4f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0230 : Tree := (.leaf [o19x3561])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0231 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0232 : Tree := (.leaf [o19x3561])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0233 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0234 : Tree := (.split [o19x3450, o19x3891, o19x3658,
    o19x3757, o19x3402, o19x3826, o19x3432, o19x3914,
   o19x3815, o19x4182, o19x3462, o19x3564, o19x4134, o19x3761, o19x3860, o19x4180, o19x3938,
   o19x3917, o19x3447, o19x3919, o19x3734, o19x3867, o19x3802, o19x4040, o19x4183, o19x3849,
   o19x3925, o19x3785, o19x3909] q19x4f4_part_0230 q19x4f4_part_0231 q19x4f4_part_0232
    q19x4f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0235 : Tree := (.split [o19x3847, o19x3441, o19x4050,
    o19x3738, o19x3913, o19x3915, o19x3442, o19x3954,
   o19x3916, o19x3972, o19x3940, o19x3932, o19x3455, o19x3529, o19x4160, o19x4172, o19x3750,
   o19x3920, o19x4051, o19x4118, o19x4070, o19x3854, o19x3730, o19x3417, o19x4136, o19x3895,
   o19x3923, o19x3934, o19x4156, o19x4137, o19x4173, o19x3966, o19x4174, o19x4175, o19x4176,
   o19x4068, o19x3745, o19x4094, o19x3930, o19x4117] q19x4f4_part_0191 q19x4f4_part_0208
    q19x4f4_part_0229 q19x4f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x4f4_part_0236 : Tree := (.split [] q19x4f4_part_0072 q19x4f4_part_0101
    q19x4f4_part_0174 q19x4f4_part_0235)

/-- Generated certificate tree. -/
noncomputable def q19x4f4 : Tree := q19x4f4_part_0236
theorem okq19x4f4 : (covered 19 dirs19 (2, 1, 4) (0, 0, 1) (1, 1, 0) q19x4f4 |||
  (sunMask% [
      "1z45/60604z254/4080004z42/1z53/1008z16/4z18/8z14/140000000200000002z50/1z772/9",
      "0001z16/8z97/4001000008z288/6064000000048008z31/2844801020000008z17/800000002z",
      "947/8z13/4z51/80000000008z17/1z49/2aa20108z15/2z27/4z19/8z72/184z65/43z18/6z24",
      "/cz30/1z88/4z52/8z764/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
