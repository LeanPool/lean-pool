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


/-- Subdivision tree `q19x4f3` for the tripleq19x4face3 case. -/
noncomputable def q19x4f3_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0001 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0002 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0003 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0004 : Tree := (.split [o19x3751, o19x3400] q19x4f3_part_0000
    q19x4f3_part_0001 q19x4f3_part_0002 q19x4f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0005 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0006 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0007 : Tree := (.leaf [o19x3751,o19x3400,o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0008 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x3792, o19x3739, o19x3495, o19x3874, o19x3501,
    o19x3470, o19x3455, o19x3555, o19x3667, o19x3474, o19x3752, o19x3682, o19x4076, o19x4077,
    o19x3509, o19x3741, o19x4078, o19x3444, o19x3558, o19x3718] q19x4f3_part_0004 q19x4f3_part_0005
    q19x4f3_part_0006 q19x4f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0009 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0010 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0011 : Tree := (.leaf [o19x3604])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0012 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0013 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0014 : Tree := (.split [o19x3583] q19x4f3_part_0010
    q19x4f3_part_0011 q19x4f3_part_0012 q19x4f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0015 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0016 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0017 : Tree := (.split [o19x3621, o19x3622, o19x3623,
    o19x3362, o19x3679, o19x3563, o19x3752, o19x3377,
   o19x3509, o19x3444] q19x4f3_part_0009 q19x4f3_part_0014 q19x4f3_part_0015 q19x4f3_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0018 : Tree := (.leaf [o19x3362, o19x4080])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0019 : Tree := (.leaf [o19x3362,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0020 : Tree := (.leaf [o19x3362,o19x4080])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0021 : Tree := (.leaf [o19x3362,o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0022 : Tree := (.leaf [o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0023 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0024 : Tree := (.split [] q19x4f3_part_0020 q19x4f3_part_0021
    q19x4f3_part_0022 q19x4f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0025 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0026 : Tree := (.split [o19x3621, o19x3622, o19x3856,
    o19x3623, o19x3913, o19x3792, o19x3495, o19x3752,
   o19x3475, o19x4079] q19x4f3_part_0018 q19x4f3_part_0019 q19x4f3_part_0024 q19x4f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0027 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0028 : Tree := (.leaf [o19x3682,o19x4081])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0029 : Tree := (.leaf [o19x3442,o19x4078])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0030 : Tree := (.leaf [o19x3442,o19x3790])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0031 : Tree := (.split [o19x3751, o19x3856, o19x3362,
    o19x3891, o19x3647, o19x3658, o19x3792, o19x3739,
   o19x3914, o19x3917, o19x3455] q19x4f3_part_0027 q19x4f3_part_0028 q19x4f3_part_0029
    q19x4f3_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0032 : Tree := (.split [o19x3567, o19x3634, o19x3681,
    o19x3402, o19x3738, o19x3624, o19x3468,
    o19x3602, o19x3566, o19x3649, o19x4069, o19x3938, o19x3734, o19x3750, o19x3827, o19x3644,
    o19x4070, o19x3579, o19x3740, o19x3655, o19x4071, o19x3871, o19x4072, o19x3645, o19x3746,
    o19x3626, o19x3598, o19x3745, o19x3600, o19x3743, o19x4073, o19x4074, o19x4075, o19x3742]
    q19x4f3_part_0008 q19x4f3_part_0017 q19x4f3_part_0026 q19x4f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0033 : Tree := (.leaf [o19x3739, o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0034 : Tree := (.leaf [o19x3569,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0035 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0036 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0037 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0038 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0039 : Tree := (.split [o19x3856] q19x4f3_part_0035
    q19x4f3_part_0036 q19x4f3_part_0037 q19x4f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0040 : Tree := (.leaf [o19x3856,o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0041 : Tree := (.split [o19x3567, o19x3568,
   o19x3681, o19x3602, o19x3679, o19x3644, o19x4070, o19x3578, o19x3579, o19x3377, o19x4086,
   o19x3509] q19x4f3_part_0033 q19x4f3_part_0034 q19x4f3_part_0039 q19x4f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0042 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0043 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0044 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0045 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0046 : Tree := (.split [o19x3567, o19x3648, o19x3366,
    o19x3569, o19x3572, o19x3469, o19x3625, o19x4023,
   o19x3575, o19x4087, o19x3659, o19x3375, o19x3578, o19x3579, o19x3654, o19x4072, o19x3509,
   o19x4088] q19x4f3_part_0042 q19x4f3_part_0043 q19x4f3_part_0044 q19x4f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0047 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0048 : Tree := (.leaf [o19x3571])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0049 : Tree := (.leaf [o19x3767])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0050 : Tree := (.leaf [o19x3828])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0051 : Tree := (.split [o19x3567, o19x3366,
   o19x3572, o19x3575] q19x4f3_part_0047 q19x4f3_part_0048 q19x4f3_part_0049 q19x4f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0052 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0053 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0056 : Tree := (.split [o19x3366,o19x3572,o19x3575,o19x3767]
    q19x4f3_part_0052 q19x4f3_part_0053 q19x4f3_part_0054 q19x4f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0057 : Tree := (.leaf [o19x3828,o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0058 : Tree := (.leaf [o19x3572,o19x4091])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0059 : Tree := (.leaf [o19x3828,o19x3759,o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0060 : Tree := (.leaf [o19x3828,o19x3759,o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0061 : Tree := (.split [o19x3575,o19x3803,o19x3767,o19x4090]
    q19x4f3_part_0057 q19x4f3_part_0058 q19x4f3_part_0059 q19x4f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0062 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0064 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0065 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0066 : Tree := (.split [o19x3828,o19x3759,o19x4092]
    q19x4f3_part_0062 q19x4f3_part_0063 q19x4f3_part_0064 q19x4f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0067 : Tree := (.split [o19x3856, o19x3648, o19x3914,
    o19x3566, o19x3569, o19x4087, o19x3500, o19x3764,
   o19x3867, o19x3766, o19x3659, o19x3631, o19x4089, o19x3512] q19x4f3_part_0051 q19x4f3_part_0056
    q19x4f3_part_0061 q19x4f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0068 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0069 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0070 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0071 : Tree := (.leaf [o19x3362,o19x3792])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0072 : Tree := (.split [o19x3567, o19x3602] q19x4f3_part_0068
    q19x4f3_part_0069 q19x4f3_part_0070 q19x4f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0073 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0074 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0075 : Tree := (.leaf [o19x3375])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0076 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0077 : Tree := (.split [o19x3602,o19x3569,o19x3861]
    q19x4f3_part_0073 q19x4f3_part_0074 q19x4f3_part_0075 q19x4f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0078 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0079 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0080 : Tree := (.leaf [o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0081 : Tree := (.leaf [o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0082 : Tree := (.split [o19x3648,o19x3569,o19x3921]
    q19x4f3_part_0078 q19x4f3_part_0079 q19x4f3_part_0080 q19x4f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0083 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0084 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0085 : Tree := (.leaf [o19x3556])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0086 : Tree := (.leaf [o19x4095])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0087 : Tree := (.split
    [o19x3792,o19x3569,o19x3720,o19x3872,o19x4094] q19x4f3_part_0083 q19x4f3_part_0084
    q19x4f3_part_0085 q19x4f3_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0088 : Tree := (.split [o19x3856, o19x3681, o19x3914,
    o19x3495, o19x3566, o19x4087, o19x3500, o19x4070,
   o19x3867, o19x3766, o19x3735, o19x4089] q19x4f3_part_0072 q19x4f3_part_0077 q19x4f3_part_0082
    q19x4f3_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0089 : Tree := (.split [o19x3621, o19x3622, o19x3623,
    o19x3624, o19x3635, o19x3649, o19x3650, o19x3651,
   o19x3663, o19x3501, o19x3918, o19x3752, o19x3475, o19x3655, o19x4082, o19x3844, o19x4078,
   o19x4083, o19x4084, o19x3873, o19x3584, o19x4085, o19x3743] q19x4f3_part_0041 q19x4f3_part_0046
    q19x4f3_part_0067 q19x4f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0094 : Tree := (.split [o19x3622, o19x3738, o19x3650,
    o19x4095, o19x3642, o19x3584] q19x4f3_part_0090 q19x4f3_part_0091 q19x4f3_part_0092
    q19x4f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0099 : Tree := (.split [o19x3624, o19x3759, o19x3650,
    o19x3651, o19x3859, o19x3763, o19x3500, o19x3638,
   o19x3929] q19x4f3_part_0095 q19x4f3_part_0096 q19x4f3_part_0097 q19x4f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0100 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0104 : Tree := (.split [o19x3648, o19x3829, o19x3859,
    o19x3613, o19x3763, o19x3853, o19x4091, o19x4107] q19x4f3_part_0100 q19x4f3_part_0101
    q19x4f3_part_0102 q19x4f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0105 : Tree := (.leaf [o19x3891,o19x3642,o19x3912])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0106 : Tree := (.leaf [o19x3648,o19x4107,o19x3638])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0107 : Tree := (.leaf [o19x3817,o19x4107,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0108 : Tree := (.leaf [o19x3891,o19x3815,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0109 : Tree := (.split
    [o19x3757,o19x3829,o19x3859,o19x4108,o19x3853] q19x4f3_part_0105 q19x4f3_part_0106
    q19x4f3_part_0107 q19x4f3_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0110 : Tree := (.split [o19x3856, o19x3681, o19x3913,
    o19x3826, o19x3569, o19x3501,
   o19x3941, o19x3841, o19x3576, o19x4087, o19x3475, o19x3504, o19x3854, o19x4105, o19x3872,
   o19x4106, o19x3907] q19x4f3_part_0094 q19x4f3_part_0099 q19x4f3_part_0104 q19x4f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0115 : Tree := (.split [o19x3650, o19x3651] q19x4f3_part_0111
    q19x4f3_part_0112 q19x4f3_part_0113 q19x4f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0118 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0120 : Tree := (.split [o19x3622,o19x3650] q19x4f3_part_0116
    q19x4f3_part_0117 q19x4f3_part_0118 q19x4f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0122 : Tree := (.leaf [o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0123 : Tree := (.leaf [o19x4029])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0125 : Tree := (.split [o19x3622,o19x3650] q19x4f3_part_0121
    q19x4f3_part_0122 q19x4f3_part_0123 q19x4f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0126 : Tree := (.leaf [o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0127 : Tree := (.leaf [o19x3622,o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0128 : Tree := (.leaf [o19x3622,o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0130 : Tree := (.split [] q19x4f3_part_0126 q19x4f3_part_0127
    q19x4f3_part_0128 q19x4f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0131 : Tree := (.split [o19x3856, o19x3648, o19x3624,
    o19x3826, o19x3759, o19x3635, o19x3569, o19x3501,
   o19x3859, o19x3613, o19x3841, o19x3576, o19x4109, o19x3763, o19x4087, o19x4091, o19x4110,
   o19x4111, o19x4089, o19x4112, o19x4113, o19x3929] q19x4f3_part_0115 q19x4f3_part_0120
    q19x4f3_part_0125 q19x4f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0134 : Tree := (.leaf [o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0135 : Tree := (.leaf [o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0136 : Tree := (.split [o19x3869, o19x4087, o19x4107]
    q19x4f3_part_0132 q19x4f3_part_0133 q19x4f3_part_0134 q19x4f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0137 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0138 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0139 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0140 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0141 : Tree := (.split [o19x3622,o19x4109,o19x4087,o19x4071]
    q19x4f3_part_0137 q19x4f3_part_0138 q19x4f3_part_0139 q19x4f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0142 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0143 : Tree := (.leaf [o19x3754,o19x3755,o19x3869,o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0144 : Tree := (.split [o19x3856, o19x3757, o19x3648,
    o19x3829, o19x3826, o19x3569, o19x3859, o19x3613,
   o19x3841, o19x3824, o19x3862, o19x4110, o19x3771, o19x3851, o19x3774, o19x3839, o19x3783,
   o19x4112] q19x4f3_part_0136 q19x4f3_part_0141 q19x4f3_part_0142 q19x4f3_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0145 : Tree := (.leaf [o19x3882])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0147 : Tree := (.leaf [o19x3814])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0148 : Tree := (.leaf [o19x3814])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0149 : Tree := (.split [o19x3856, o19x3891, o19x3794,
    o19x3815, o19x3817, o19x4108] q19x4f3_part_0145 q19x4f3_part_0146 q19x4f3_part_0147
    q19x4f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0150 : Tree := (.leaf [o19x3755,
   o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0151 : Tree := (.leaf [o19x3648,o19x3504])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0152 : Tree := (.leaf [o19x3755,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0153 : Tree := (.leaf [o19x3755,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0154 : Tree := (.split [o19x3856, o19x3569, o19x3613,
    o19x4087, o19x4110, o19x4107, o19x3839] q19x4f3_part_0150 q19x4f3_part_0151 q19x4f3_part_0152
    q19x4f3_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0156 : Tree := (.leaf [o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0157 : Tree := (.leaf [o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0158 : Tree := (.leaf [o19x3801])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0159 : Tree := (.split [o19x3754,o19x3755,o19x3794,o19x3815]
    q19x4f3_part_0155 q19x4f3_part_0156 q19x4f3_part_0157 q19x4f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0160 : Tree := (.leaf
    [o19x3856,o19x3891,o19x3814,o19x3794,o19x3815,o19x3817,o19x3613])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0161 : Tree := (.split [o19x3747, o19x3757, o19x3829,
    o19x3869, o19x3826, o19x3792, o19x3859, o19x3860,
   o19x3942, o19x3763, o19x3853, o19x3854, o19x3824, o19x3842, o19x3771, o19x4114, o19x3630,
   o19x4115] q19x4f3_part_0149 q19x4f3_part_0154 q19x4f3_part_0159 q19x4f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0162 : Tree := (.split [o19x3621, o19x3623, o19x3868,
    o19x3594, o19x3828, o19x3857, o19x3914, o19x3758,
   o19x3566, o19x4093, o19x3663, o19x3870, o19x3918, o19x3503, o19x3752, o19x3921, o19x3867,
   o19x4096, o19x3861, o19x3844, o19x3616, o19x4097, o19x4098, o19x4099, o19x4100, o19x3865,
   o19x4101, o19x3780, o19x3725, o19x3589, o19x3632, o19x4102, o19x3618, o19x3911, o19x4103,
   o19x3742, o19x4104] q19x4f3_part_0110 q19x4f3_part_0131 q19x4f3_part_0144 q19x4f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0163 : Tree := (.leaf [o19x3602, o19x4120])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0164 : Tree := (.leaf [o19x3528])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0165 : Tree := (.leaf [o19x3621,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0166 : Tree := (.leaf [o19x3602,o19x3941,o19x4051])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0167 : Tree := (.split [o19x3751, o19x3891, o19x3647,
    o19x3634, o19x3624,
   o19x3914, o19x3495, o19x3916, o19x3761, o19x3917, o19x3455, o19x4118, o19x4119, o19x3562]
    q19x4f3_part_0163 q19x4f3_part_0164 q19x4f3_part_0165 q19x4f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0168 : Tree := (.leaf [o19x3751, o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0169 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0170 : Tree := (.leaf [o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0171 : Tree := (.leaf [o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0172 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0173 : Tree := (.split
    [o19x3622,o19x3738,o19x3649,o19x4069,o19x3644] q19x4f3_part_0169 q19x4f3_part_0170
    q19x4f3_part_0171 q19x4f3_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0174 : Tree := (.leaf [o19x3915])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0176 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0177 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0178 : Tree := (.split
    [o19x3891,o19x3569,o19x3817,o19x3859,o19x3870,o19x3642] q19x4f3_part_0174 q19x4f3_part_0175
    q19x4f3_part_0176 q19x4f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0179 : Tree := (.leaf [o19x3847,o19x3891,o19x3859,o19x4118])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0180 : Tree := (.split [o19x3621, o19x3623, o19x3914,
    o19x3495, o19x3650, o19x3760, o19x3663, o19x3501,
   o19x3761, o19x3941, o19x3503, o19x3475, o19x3854, o19x3844, o19x3872, o19x4078, o19x4121,
   o19x3745, o19x3780, o19x4122, o19x3725, o19x3589, o19x4123, o19x4124, o19x4125] q19x4f3_part_0168
    q19x4f3_part_0173 q19x4f3_part_0178 q19x4f3_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0181 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0182 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0183 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0184 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0185 : Tree := (.split [o19x3621, o19x3623, o19x3891,
    o19x3828, o19x3869, o19x3794, o19x3815, o19x3663,
   o19x3817, o19x4126, o19x3870, o19x3761, o19x3860, o19x3802, o19x3854, o19x3834, o19x3835,
   o19x3824, o19x3844, o19x3872, o19x3865, o19x3589, o19x3910] q19x4f3_part_0181 q19x4f3_part_0182
    q19x4f3_part_0183 q19x4f3_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0186 : Tree := (.leaf [o19x3621, o19x3450, o19x3847,
    o19x3891, o19x3914, o19x3815, o19x3860, o19x3455,
   o19x3895, o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0187 : Tree := (.split [o19x3856, o19x3658, o19x3757,
    o19x3681, o19x3913, o19x3826, o19x3792, o19x3857,
   o19x4095, o19x3646, o19x3938, o19x3734, o19x4108, o19x3514, o19x3827, o19x3504, o19x3867,
   o19x3853, o19x4105, o19x3836, o19x4114, o19x3851, o19x3645, o19x3774, o19x3925, o19x3906,
   o19x4116, o19x4117, o19x3790] q19x4f3_part_0167 q19x4f3_part_0180 q19x4f3_part_0185
    q19x4f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x4f3_part_0188 : Tree := (.split [] q19x4f3_part_0032 q19x4f3_part_0089
    q19x4f3_part_0162 q19x4f3_part_0187)

/-- Generated certificate tree. -/
noncomputable def q19x4f3 : Tree := q19x4f3_part_0188
theorem okq19x4f3 : (covered 19 dirs19 (2, 1, 4) (0, -1, 0) (1, 0, 1) q19x4f3 |||
  (sunMask% [
      "2z11/8z65/208z26/8z12/2001z19/1z39/4z18/8z288/1z2219/8z400/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
