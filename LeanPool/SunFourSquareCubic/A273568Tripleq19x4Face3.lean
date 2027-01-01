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
noncomputable def q19x4f3Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0001 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0002 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0003 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0004 : Tree := (.split [o19x3751, o19x3400] q19x4f3Part0000
    q19x4f3Part0001 q19x4f3Part0002 q19x4f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0005 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0006 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0007 : Tree := (.leaf [o19x3751,o19x3400,o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0008 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x3792, o19x3739, o19x3495, o19x3874, o19x3501,
    o19x3470, o19x3455, o19x3555, o19x3667, o19x3474, o19x3752, o19x3682, o19x4076, o19x4077,
    o19x3509, o19x3741, o19x4078, o19x3444, o19x3558, o19x3718] q19x4f3Part0004 q19x4f3Part0005
    q19x4f3Part0006 q19x4f3Part0007)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0009 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0010 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0011 : Tree := (.leaf [o19x3604])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0012 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0013 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0014 : Tree := (.split [o19x3583] q19x4f3Part0010
    q19x4f3Part0011 q19x4f3Part0012 q19x4f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0015 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0016 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0017 : Tree := (.split [o19x3621, o19x3622, o19x3623,
    o19x3362, o19x3679, o19x3563, o19x3752, o19x3377,
   o19x3509, o19x3444] q19x4f3Part0009 q19x4f3Part0014 q19x4f3Part0015 q19x4f3Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0018 : Tree := (.leaf [o19x3362, o19x4080])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0019 : Tree := (.leaf [o19x3362,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0020 : Tree := (.leaf [o19x3362,o19x4080])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0021 : Tree := (.leaf [o19x3362,o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0022 : Tree := (.leaf [o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0023 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0024 : Tree := (.split [] q19x4f3Part0020 q19x4f3Part0021
    q19x4f3Part0022 q19x4f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0025 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0026 : Tree := (.split [o19x3621, o19x3622, o19x3856,
    o19x3623, o19x3913, o19x3792, o19x3495, o19x3752,
   o19x3475, o19x4079] q19x4f3Part0018 q19x4f3Part0019 q19x4f3Part0024 q19x4f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0027 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0028 : Tree := (.leaf [o19x3682,o19x4081])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0029 : Tree := (.leaf [o19x3442,o19x4078])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0030 : Tree := (.leaf [o19x3442,o19x3790])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0031 : Tree := (.split [o19x3751, o19x3856, o19x3362,
    o19x3891, o19x3647, o19x3658, o19x3792, o19x3739,
   o19x3914, o19x3917, o19x3455] q19x4f3Part0027 q19x4f3Part0028 q19x4f3Part0029
    q19x4f3Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0032 : Tree := (.split [o19x3567, o19x3634, o19x3681,
    o19x3402, o19x3738, o19x3624, o19x3468,
    o19x3602, o19x3566, o19x3649, o19x4069, o19x3938, o19x3734, o19x3750, o19x3827, o19x3644,
    o19x4070, o19x3579, o19x3740, o19x3655, o19x4071, o19x3871, o19x4072, o19x3645, o19x3746,
    o19x3626, o19x3598, o19x3745, o19x3600, o19x3743, o19x4073, o19x4074, o19x4075, o19x3742]
    q19x4f3Part0008 q19x4f3Part0017 q19x4f3Part0026 q19x4f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0033 : Tree := (.leaf [o19x3739, o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0034 : Tree := (.leaf [o19x3569,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0035 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0036 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0037 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0038 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0039 : Tree := (.split [o19x3856] q19x4f3Part0035
    q19x4f3Part0036 q19x4f3Part0037 q19x4f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0040 : Tree := (.leaf [o19x3856,o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0041 : Tree := (.split [o19x3567, o19x3568,
   o19x3681, o19x3602, o19x3679, o19x3644, o19x4070, o19x3578, o19x3579, o19x3377, o19x4086,
   o19x3509] q19x4f3Part0033 q19x4f3Part0034 q19x4f3Part0039 q19x4f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0042 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0043 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0044 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0045 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0046 : Tree := (.split [o19x3567, o19x3648, o19x3366,
    o19x3569, o19x3572, o19x3469, o19x3625, o19x4023,
   o19x3575, o19x4087, o19x3659, o19x3375, o19x3578, o19x3579, o19x3654, o19x4072, o19x3509,
   o19x4088] q19x4f3Part0042 q19x4f3Part0043 q19x4f3Part0044 q19x4f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0047 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0048 : Tree := (.leaf [o19x3571])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0049 : Tree := (.leaf [o19x3767])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0050 : Tree := (.leaf [o19x3828])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0051 : Tree := (.split [o19x3567, o19x3366,
   o19x3572, o19x3575] q19x4f3Part0047 q19x4f3Part0048 q19x4f3Part0049 q19x4f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0052 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0053 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0056 : Tree := (.split [o19x3366,o19x3572,o19x3575,o19x3767]
    q19x4f3Part0052 q19x4f3Part0053 q19x4f3Part0054 q19x4f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0057 : Tree := (.leaf [o19x3828,o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0058 : Tree := (.leaf [o19x3572,o19x4091])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0059 : Tree := (.leaf [o19x3828,o19x3759,o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0060 : Tree := (.leaf [o19x3828,o19x3759,o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0061 : Tree := (.split [o19x3575,o19x3803,o19x3767,o19x4090]
    q19x4f3Part0057 q19x4f3Part0058 q19x4f3Part0059 q19x4f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0062 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0064 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0065 : Tree := (.leaf [o19x4093])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0066 : Tree := (.split [o19x3828,o19x3759,o19x4092]
    q19x4f3Part0062 q19x4f3Part0063 q19x4f3Part0064 q19x4f3Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0067 : Tree := (.split [o19x3856, o19x3648, o19x3914,
    o19x3566, o19x3569, o19x4087, o19x3500, o19x3764,
   o19x3867, o19x3766, o19x3659, o19x3631, o19x4089, o19x3512] q19x4f3Part0051 q19x4f3Part0056
    q19x4f3Part0061 q19x4f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0068 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0069 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0070 : Tree := (.leaf [o19x3679])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0071 : Tree := (.leaf [o19x3362,o19x3792])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0072 : Tree := (.split [o19x3567, o19x3602] q19x4f3Part0068
    q19x4f3Part0069 q19x4f3Part0070 q19x4f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0073 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0074 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0075 : Tree := (.leaf [o19x3375])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0076 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0077 : Tree := (.split [o19x3602,o19x3569,o19x3861]
    q19x4f3Part0073 q19x4f3Part0074 q19x4f3Part0075 q19x4f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0078 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0079 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0080 : Tree := (.leaf [o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0081 : Tree := (.leaf [o19x3759])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0082 : Tree := (.split [o19x3648,o19x3569,o19x3921]
    q19x4f3Part0078 q19x4f3Part0079 q19x4f3Part0080 q19x4f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0083 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0084 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0085 : Tree := (.leaf [o19x3556])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0086 : Tree := (.leaf [o19x4095])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0087 : Tree := (.split
    [o19x3792,o19x3569,o19x3720,o19x3872,o19x4094] q19x4f3Part0083 q19x4f3Part0084
    q19x4f3Part0085 q19x4f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0088 : Tree := (.split [o19x3856, o19x3681, o19x3914,
    o19x3495, o19x3566, o19x4087, o19x3500, o19x4070,
   o19x3867, o19x3766, o19x3735, o19x4089] q19x4f3Part0072 q19x4f3Part0077 q19x4f3Part0082
    q19x4f3Part0087)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0089 : Tree := (.split [o19x3621, o19x3622, o19x3623,
    o19x3624, o19x3635, o19x3649, o19x3650, o19x3651,
   o19x3663, o19x3501, o19x3918, o19x3752, o19x3475, o19x3655, o19x4082, o19x3844, o19x4078,
   o19x4083, o19x4084, o19x3873, o19x3584, o19x4085, o19x3743] q19x4f3Part0041 q19x4f3Part0046
    q19x4f3Part0067 q19x4f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0094 : Tree := (.split [o19x3622, o19x3738, o19x3650,
    o19x4095, o19x3642, o19x3584] q19x4f3Part0090 q19x4f3Part0091 q19x4f3Part0092
    q19x4f3Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0099 : Tree := (.split [o19x3624, o19x3759, o19x3650,
    o19x3651, o19x3859, o19x3763, o19x3500, o19x3638,
   o19x3929] q19x4f3Part0095 q19x4f3Part0096 q19x4f3Part0097 q19x4f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0100 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0104 : Tree := (.split [o19x3648, o19x3829, o19x3859,
    o19x3613, o19x3763, o19x3853, o19x4091, o19x4107] q19x4f3Part0100 q19x4f3Part0101
    q19x4f3Part0102 q19x4f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0105 : Tree := (.leaf [o19x3891,o19x3642,o19x3912])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0106 : Tree := (.leaf [o19x3648,o19x4107,o19x3638])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0107 : Tree := (.leaf [o19x3817,o19x4107,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0108 : Tree := (.leaf [o19x3891,o19x3815,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0109 : Tree := (.split
    [o19x3757,o19x3829,o19x3859,o19x4108,o19x3853] q19x4f3Part0105 q19x4f3Part0106
    q19x4f3Part0107 q19x4f3Part0108)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0110 : Tree := (.split [o19x3856, o19x3681, o19x3913,
    o19x3826, o19x3569, o19x3501,
   o19x3941, o19x3841, o19x3576, o19x4087, o19x3475, o19x3504, o19x3854, o19x4105, o19x3872,
   o19x4106, o19x3907] q19x4f3Part0094 q19x4f3Part0099 q19x4f3Part0104 q19x4f3Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0115 : Tree := (.split [o19x3650, o19x3651] q19x4f3Part0111
    q19x4f3Part0112 q19x4f3Part0113 q19x4f3Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0118 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0120 : Tree := (.split [o19x3622,o19x3650] q19x4f3Part0116
    q19x4f3Part0117 q19x4f3Part0118 q19x4f3Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0122 : Tree := (.leaf [o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0123 : Tree := (.leaf [o19x4029])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0125 : Tree := (.split [o19x3622,o19x3650] q19x4f3Part0121
    q19x4f3Part0122 q19x4f3Part0123 q19x4f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0126 : Tree := (.leaf [o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0127 : Tree := (.leaf [o19x3622,o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0128 : Tree := (.leaf [o19x3622,o19x3650])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0130 : Tree := (.split [] q19x4f3Part0126 q19x4f3Part0127
    q19x4f3Part0128 q19x4f3Part0129)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0131 : Tree := (.split [o19x3856, o19x3648, o19x3624,
    o19x3826, o19x3759, o19x3635, o19x3569, o19x3501,
   o19x3859, o19x3613, o19x3841, o19x3576, o19x4109, o19x3763, o19x4087, o19x4091, o19x4110,
   o19x4111, o19x4089, o19x4112, o19x4113, o19x3929] q19x4f3Part0115 q19x4f3Part0120
    q19x4f3Part0125 q19x4f3Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0134 : Tree := (.leaf [o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0135 : Tree := (.leaf [o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0136 : Tree := (.split [o19x3869, o19x4087, o19x4107]
    q19x4f3Part0132 q19x4f3Part0133 q19x4f3Part0134 q19x4f3Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0137 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0138 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0139 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0140 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0141 : Tree := (.split [o19x3622,o19x4109,o19x4087,o19x4071]
    q19x4f3Part0137 q19x4f3Part0138 q19x4f3Part0139 q19x4f3Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0142 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0143 : Tree := (.leaf [o19x3754,o19x3755,o19x3869,o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0144 : Tree := (.split [o19x3856, o19x3757, o19x3648,
    o19x3829, o19x3826, o19x3569, o19x3859, o19x3613,
   o19x3841, o19x3824, o19x3862, o19x4110, o19x3771, o19x3851, o19x3774, o19x3839, o19x3783,
   o19x4112] q19x4f3Part0136 q19x4f3Part0141 q19x4f3Part0142 q19x4f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0145 : Tree := (.leaf [o19x3882])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0147 : Tree := (.leaf [o19x3814])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0148 : Tree := (.leaf [o19x3814])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0149 : Tree := (.split [o19x3856, o19x3891, o19x3794,
    o19x3815, o19x3817, o19x4108] q19x4f3Part0145 q19x4f3Part0146 q19x4f3Part0147
    q19x4f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0150 : Tree := (.leaf [o19x3755,
   o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0151 : Tree := (.leaf [o19x3648,o19x3504])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0152 : Tree := (.leaf [o19x3755,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0153 : Tree := (.leaf [o19x3755,o19x3817])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0154 : Tree := (.split [o19x3856, o19x3569, o19x3613,
    o19x4087, o19x4110, o19x4107, o19x3839] q19x4f3Part0150 q19x4f3Part0151 q19x4f3Part0152
    q19x4f3Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0156 : Tree := (.leaf [o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0157 : Tree := (.leaf [o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0158 : Tree := (.leaf [o19x3801])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0159 : Tree := (.split [o19x3754,o19x3755,o19x3794,o19x3815]
    q19x4f3Part0155 q19x4f3Part0156 q19x4f3Part0157 q19x4f3Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0160 : Tree := (.leaf
    [o19x3856,o19x3891,o19x3814,o19x3794,o19x3815,o19x3817,o19x3613])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0161 : Tree := (.split [o19x3747, o19x3757, o19x3829,
    o19x3869, o19x3826, o19x3792, o19x3859, o19x3860,
   o19x3942, o19x3763, o19x3853, o19x3854, o19x3824, o19x3842, o19x3771, o19x4114, o19x3630,
   o19x4115] q19x4f3Part0149 q19x4f3Part0154 q19x4f3Part0159 q19x4f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0162 : Tree := (.split [o19x3621, o19x3623, o19x3868,
    o19x3594, o19x3828, o19x3857, o19x3914, o19x3758,
   o19x3566, o19x4093, o19x3663, o19x3870, o19x3918, o19x3503, o19x3752, o19x3921, o19x3867,
   o19x4096, o19x3861, o19x3844, o19x3616, o19x4097, o19x4098, o19x4099, o19x4100, o19x3865,
   o19x4101, o19x3780, o19x3725, o19x3589, o19x3632, o19x4102, o19x3618, o19x3911, o19x4103,
   o19x3742, o19x4104] q19x4f3Part0110 q19x4f3Part0131 q19x4f3Part0144 q19x4f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0163 : Tree := (.leaf [o19x3602, o19x4120])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0164 : Tree := (.leaf [o19x3528])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0165 : Tree := (.leaf [o19x3621,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0166 : Tree := (.leaf [o19x3602,o19x3941,o19x4051])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0167 : Tree := (.split [o19x3751, o19x3891, o19x3647,
    o19x3634, o19x3624,
   o19x3914, o19x3495, o19x3916, o19x3761, o19x3917, o19x3455, o19x4118, o19x4119, o19x3562]
    q19x4f3Part0163 q19x4f3Part0164 q19x4f3Part0165 q19x4f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0168 : Tree := (.leaf [o19x3751, o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0169 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0170 : Tree := (.leaf [o19x3584])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0171 : Tree := (.leaf [o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0172 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0173 : Tree := (.split
    [o19x3622,o19x3738,o19x3649,o19x4069,o19x3644] q19x4f3Part0169 q19x4f3Part0170
    q19x4f3Part0171 q19x4f3Part0172)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0174 : Tree := (.leaf [o19x3915])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0176 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0177 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0178 : Tree := (.split
    [o19x3891,o19x3569,o19x3817,o19x3859,o19x3870,o19x3642] q19x4f3Part0174 q19x4f3Part0175
    q19x4f3Part0176 q19x4f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0179 : Tree := (.leaf [o19x3847,o19x3891,o19x3859,o19x4118])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0180 : Tree := (.split [o19x3621, o19x3623, o19x3914,
    o19x3495, o19x3650, o19x3760, o19x3663, o19x3501,
   o19x3761, o19x3941, o19x3503, o19x3475, o19x3854, o19x3844, o19x3872, o19x4078, o19x4121,
   o19x3745, o19x3780, o19x4122, o19x3725, o19x3589, o19x4123, o19x4124, o19x4125] q19x4f3Part0168
    q19x4f3Part0173 q19x4f3Part0178 q19x4f3Part0179)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0181 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0182 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0183 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0184 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0185 : Tree := (.split [o19x3621, o19x3623, o19x3891,
    o19x3828, o19x3869, o19x3794, o19x3815, o19x3663,
   o19x3817, o19x4126, o19x3870, o19x3761, o19x3860, o19x3802, o19x3854, o19x3834, o19x3835,
   o19x3824, o19x3844, o19x3872, o19x3865, o19x3589, o19x3910] q19x4f3Part0181 q19x4f3Part0182
    q19x4f3Part0183 q19x4f3Part0184)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0186 : Tree := (.leaf [o19x3621, o19x3450, o19x3847,
    o19x3891, o19x3914, o19x3815, o19x3860, o19x3455,
   o19x3895, o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0187 : Tree := (.split [o19x3856, o19x3658, o19x3757,
    o19x3681, o19x3913, o19x3826, o19x3792, o19x3857,
   o19x4095, o19x3646, o19x3938, o19x3734, o19x4108, o19x3514, o19x3827, o19x3504, o19x3867,
   o19x3853, o19x4105, o19x3836, o19x4114, o19x3851, o19x3645, o19x3774, o19x3925, o19x3906,
   o19x4116, o19x4117, o19x3790] q19x4f3Part0167 q19x4f3Part0180 q19x4f3Part0185
    q19x4f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x4f3Part0188 : Tree := (.split [] q19x4f3Part0032 q19x4f3Part0089
    q19x4f3Part0162 q19x4f3Part0187)

/-- Generated certificate tree. -/
noncomputable def q19x4f3 : Tree := q19x4f3Part0188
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
