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


/-- Subdivision tree `q19x4f5` for the tripleq19x4face5 case. -/
noncomputable def q19x4f5Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0001 : Tree := (.leaf [o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0004 : Tree := (.split [o19x3461, o19x3467, o19x3830,
    o19x3541] q19x4f5Part0000 q19x4f5Part0001 q19x4f5Part0002 q19x4f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0005 : Tree := (.leaf [o19x3364, o19x3714, o19x3689,
   o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0006 : Tree := (.leaf [o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0007 : Tree := (.leaf
    [o19x3364,o19x3830,o19x3714,o19x3689,o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0008 : Tree := (.leaf [o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0009 : Tree := (.split [o19x3694, o19x3594, o19x3451,
    o19x3489, o19x3555] q19x4f5Part0005 q19x4f5Part0006 q19x4f5Part0007 q19x4f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0010 : Tree := (.leaf [o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0011 : Tree := (.leaf [o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0012 : Tree := (.leaf [o19x3850])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0013 : Tree := (.leaf [o19x3997,o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0014 : Tree := (.split [o19x3461,o19x3467,o19x3830]
    q19x4f5Part0010 q19x4f5Part0011 q19x4f5Part0012 q19x4f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0015 : Tree := (.leaf [o19x3461, o19x3451, o19x3830])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0016 : Tree := (.leaf [o19x3694,o19x3451,o19x3555])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0017 : Tree := (.leaf [o19x3461,o19x3830,o19x3382])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0018 : Tree := (.leaf [o19x3830,o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0019 : Tree := (.split [o19x3594, o19x3635, o19x3489,
    o19x3680, o19x3509, o19x3636, o19x3632, o19x3618] q19x4f5Part0015 q19x4f5Part0016
    q19x4f5Part0017 q19x4f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0020 : Tree := (.split [o19x3545, o19x3401, o19x3513,
    o19x3679, o19x3669, o19x3715, o19x3666, o19x3992, o19x3410,
    o19x3639, o19x3620, o19x3687, o19x3518, o19x3497, o19x3538, o19x3706, o19x3491, o19x4013,
    o19x3640, o19x3703, o19x3677, o19x3673, o19x3587, o19x3716, o19x3657, o19x4027, o19x3512,
    o19x3610, o19x3717] q19x4f5Part0004 q19x4f5Part0009 q19x4f5Part0014 q19x4f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0021 : Tree := (.leaf [o19x3694])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0022 : Tree := (.leaf [o19x3467,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0023 : Tree := (.leaf [o19x3687,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0024 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0025 : Tree := (.split [o19x3451, o19x3472, o19x3518,
    o19x3555, o19x3706, o19x4059, o19x3673, o19x3599] q19x4f5Part0021 q19x4f5Part0022
    q19x4f5Part0023 q19x4f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0026 : Tree := (.leaf [o19x3467, o19x3569, o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0027 : Tree := (.leaf [o19x3467,o19x3569,o19x3664,o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0028 : Tree := (.leaf [o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0029 : Tree := (.leaf [o19x3622,o19x3467,o19x3569,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0030 : Tree := (.split [o19x3451, o19x3625, o19x3471,
    o19x3555, o19x3642, o19x3654, o19x4059, o19x3673] q19x4f5Part0026 q19x4f5Part0027
    q19x4f5Part0028 q19x4f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0031 : Tree := (.leaf [o19x3451,
   o19x3687, o19x3555, o19x3956, o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0032 : Tree := (.leaf [o19x3451,o19x3625,o19x3555,o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0033 : Tree := (.leaf [o19x3687,o19x3956])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0034 : Tree := (.leaf [o19x3451,o19x3625,o19x4194])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0035 : Tree := (.split [o19x3489, o19x3518, o19x3642,
    o19x4013, o19x4059, o19x3673, o19x3716] q19x4f5Part0031 q19x4f5Part0032 q19x4f5Part0033
    q19x4f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0036 : Tree := (.leaf [o19x3451,
   o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0037 : Tree := (.leaf
    [o19x3622,o19x3569,o19x3451,o19x3651,o19x3654,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0038 : Tree := (.leaf [o19x3451,o19x3651,o19x4194,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0039 : Tree := (.leaf
    [o19x3622,o19x3569,o19x3816,o19x3654,o19x4195,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0040 : Tree := (.split [o19x3625, o19x3555, o19x3642,
    o19x3557, o19x3628, o19x3590, o19x4027] q19x4f5Part0036 q19x4f5Part0037 q19x4f5Part0038
    q19x4f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0041 : Tree := (.split [o19x3545, o19x3401, o19x3594,
    o19x3513, o19x3366, o19x3635, o19x3669, o19x3469,
   o19x3666, o19x3507, o19x3639, o19x3620, o19x3667, o19x3497, o19x3538, o19x3457, o19x3640,
   o19x3509, o19x3677, o19x3657, o19x3636, o19x3632, o19x3512, o19x3618, o19x3610] q19x4f5Part0025
    q19x4f5Part0030 q19x4f5Part0035 q19x4f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0043 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0044 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0045 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0046 : Tree := (.split [o19x3754, o19x3679,
   o19x3714, o19x3548, o19x3994] q19x4f5Part0042 q19x4f5Part0043 q19x4f5Part0044
    q19x4f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0047 : Tree := (.leaf [o19x3467,o19x3548,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0048 : Tree := (.leaf [o19x3594,o19x3491,o19x3632])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0049 : Tree := (.leaf [o19x3812,o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0050 : Tree := (.leaf [o19x3812,o19x4167,o19x3632])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0051 : Tree := (.split
    [o19x3679,o19x3635,o19x3858,o19x3714,o19x3512] q19x4f5Part0047 q19x4f5Part0048
    q19x4f5Part0049 q19x4f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0052 : Tree := (.leaf [o19x3812,o19x3754,o19x3994])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0057 : Tree := (.split [o19x3812,o19x4167] q19x4f5Part0053
    q19x4f5Part0054 q19x4f5Part0055 q19x4f5Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0058 : Tree := (.split [o19x3545, o19x3461, o19x3983,
    o19x3997, o19x3513, o19x3830, o19x3433, o19x3698,
   o19x3489, o19x3715, o19x3992, o19x3410, o19x3639, o19x3518, o19x4006, o19x3706, o19x4008,
   o19x3673, o19x3716, o19x4085, o19x4011, o19x3487, o19x3717] q19x4f5Part0046 q19x4f5Part0051
    q19x4f5Part0052 q19x4f5Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0059 : Tree := (.leaf [o19x3401, o19x3594, o19x3830,
    o19x3518,
   o19x3956, o19x3491])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0060 : Tree := (.leaf
    [o19x3401,o19x3594,o19x3625,o19x3798,o19x3518,o19x3491])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0061 : Tree := (.leaf [o19x3812,o19x3816])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0062 : Tree := (.leaf
    [o19x3828,o19x3759,o19x3830,o19x3651,o19x3816,o19x3469,o19x3625,o19x3875])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0063 : Tree := (.split [o19x3545, o19x3983, o19x3997,
    o19x3679, o19x3858,
   o19x3698, o19x3715, o19x3410, o19x3667, o19x4013, o19x3525, o19x3673, o19x3693, o19x3657,
   o19x3749, o19x3632, o19x3487, o19x3717] q19x4f5Part0059 q19x4f5Part0060 q19x4f5Part0061
    q19x4f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0064 : Tree := (.leaf [o19x3525, o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0065 : Tree := (.leaf
    [o19x3499,o19x3654,o19x3557,o19x3627,o19x3525])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0066 : Tree := (.leaf [o19x3627,o19x3525])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0067 : Tree := (.leaf [o19x3747,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0068 : Tree := (.split [o19x3622, o19x3545, o19x3983,
    o19x3828, o19x3366, o19x3651, o19x3816, o19x3469,
   o19x3625, o19x3507, o19x3798, o19x4201, o19x3657, o19x3749] q19x4f5Part0064 q19x4f5Part0065
    q19x4f5Part0066 q19x4f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0069 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0070 : Tree := (.leaf [o19x3625,o19x3657])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0071 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0072 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0073 : Tree := (.split [o19x3812, o19x3545, o19x3983,
    o19x3997, o19x3816, o19x3669, o19x3410, o19x3693,
   o19x3717] q19x4f5Part0069 q19x4f5Part0070 q19x4f5Part0071 q19x4f5Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0074 : Tree := (.leaf [o19x3812, o19x3983, o19x3469])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0075 : Tree := (.leaf [o19x3747,o19x3366,o19x3657,o19x3749])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0076 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0077 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0078 : Tree := (.split [o19x3622, o19x3545, o19x3828,
    o19x3858, o19x3651, o19x3816, o19x3625, o19x3798,
   o19x3947, o19x3803, o19x4202, o19x4201, o19x4203, o19x4204, o19x3748, o19x3627] q19x4f5Part0074
    q19x4f5Part0075 q19x4f5Part0076 q19x4f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0079 : Tree := (.split [o19x3513, o19x3635, o19x3489,
    o19x3666, o19x3992, o19x3639, o19x4196, o19x4028,
   o19x3680, o19x4197, o19x4194, o19x3640, o19x4198, o19x3677, o19x4199, o19x3716, o19x3449,
   o19x4107, o19x4200, o19x4101, o19x3636, o19x3839, o19x4085, o19x4011, o19x3783, o19x4027,
   o19x3512, o19x4043, o19x3866] q19x4f5Part0063 q19x4f5Part0068 q19x4f5Part0073
    q19x4f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0080 : Tree := (.split [o19x3676, o19x3550, o19x3641,
    o19x3648, o19x3665, o19x3704, o19x3571,
    o19x3572, o19x3678, o19x3818, o19x4023, o19x3670, o19x3671, o19x3695, o19x3708, o19x3577,
    o19x3516, o19x4184, o19x4021, o19x4185, o19x3578, o19x3661, o19x4018, o19x3697, o19x3973,
    o19x4186, o19x4187, o19x3581, o19x3711, o19x4188, o19x4189, o19x3510, o19x4190, o19x3674,
    o19x4024, o19x3675, o19x3553, o19x3629, o19x4191, o19x4192, o19x3552, o19x3643, o19x3631,
    o19x4019, o19x4193, o19x4026, o19x3458, o19x3609, o19x3705, o19x3707, o19x4012]
    q19x4f5Part0020 q19x4f5Part0041 q19x4f5Part0058 q19x4f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0081 : Tree := (.leaf [o19x3451, o19x3472, o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0082 : Tree := (.leaf [o19x3747,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0083 : Tree := (.leaf [o19x3704,o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0084 : Tree := (.leaf [o19x3747,o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0085 : Tree := (.split [o19x3545, o19x3467, o19x3513,
    o19x3664, o19x3571, o19x3678, o19x3555, o19x3496] q19x4f5Part0081 q19x4f5Part0082
    q19x4f5Part0083 q19x4f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0086 : Tree := (.leaf
    [o19x3623,o19x3568,o19x3647,o19x3634,o19x3513,o19x3624,o19x3571,o19x3650,o19x4210])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0087 : Tree := (.leaf [o19x3545, o19x3664, o19x3704,
    o19x4211])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0088 : Tree := (.leaf [o19x3664,o19x3816,o19x3672])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0089 : Tree := (.leaf [o19x3664,o19x3704,o19x3816,o19x4027])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0090 : Tree := (.leaf [o19x3624,o19x3672,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0091 : Tree := (.split [o19x3747, o19x3550, o19x3513,
    o19x3678, o19x3708, o19x3555, o19x3516, o19x4018,
   o19x3677] q19x4f5Part0087 q19x4f5Part0088 q19x4f5Part0089 q19x4f5Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0092 : Tree := (.leaf [o19x3647, o19x3550, o19x3634])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0093 : Tree := (.leaf [o19x3568,o19x3647,o19x3634,o19x4210])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0094 : Tree := (.leaf [o19x3550,o19x3678])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0095 : Tree := (.leaf [o19x3647,o19x3634])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0096 : Tree := (.split [o19x3747, o19x3624, o19x3649,
    o19x3650, o19x3672, o19x4087, o19x3659, o19x4081] q19x4f5Part0092 q19x4f5Part0093
    q19x4f5Part0094 q19x4f5Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0097 : Tree := (.split [o19x3567, o19x4041, o19x3366,
    o19x3546, o19x3569, o19x3665, o19x3669, o19x3670,
   o19x3471, o19x3575, o19x3652, o19x3577, o19x3497, o19x4184, o19x3499, o19x3661, o19x4209,
   o19x3509, o19x3986, o19x3557, o19x3629, o19x3657, o19x3643, o19x3636, o19x3590] q19x4f5Part0085
    q19x4f5Part0086 q19x4f5Part0091 q19x4f5Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0098 : Tree := (.leaf [o19x3524])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0099 : Tree := (.leaf [o19x3524])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0100 : Tree := (.leaf [o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0101 : Tree := (.leaf [o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0102 : Tree := (.split [o19x3747, o19x3568, o19x3571,
    o19x3670, o19x3657] q19x4f5Part0098 q19x4f5Part0099 q19x4f5Part0100 q19x4f5Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0103 : Tree := (.leaf [o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0104 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0105 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0106 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0107 : Tree := (.split [o19x3568,o19x3658,o19x3581,o19x3657]
    q19x4f5Part0103 q19x4f5Part0104 q19x4f5Part0105 q19x4f5Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0108 : Tree := (.leaf [o19x3568,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0109 : Tree := (.leaf [o19x3856,o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0110 : Tree := (.leaf [o19x3856,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0111 : Tree := (.leaf [o19x3856,o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0112 : Tree := (.split [o19x3747,o19x3657] q19x4f5Part0108
    q19x4f5Part0109 q19x4f5Part0110 q19x4f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0113 : Tree := (.leaf [o19x3856,o19x3658,o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0114 : Tree := (.split [o19x3567, o19x3623, o19x3647,
    o19x3634, o19x3624, o19x3366, o19x3569, o19x3665,
   o19x3649, o19x3650, o19x3575, o19x3841, o19x3576, o19x4109, o19x3652, o19x3577, o19x3497,
   o19x3659, o19x3375, o19x3767, o19x3499, o19x3579, o19x3661, o19x3655, o19x4082, o19x3509,
   o19x3584, o19x4195, o19x3656, o19x3557, o19x3530, o19x3629, o19x3598, o19x3600, o19x3636]
    q19x4f5Part0102 q19x4f5Part0107 q19x4f5Part0112 q19x4f5Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0115 : Tree := (.leaf [o19x3567, o19x3557])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0116 : Tree := (.leaf
    [o19x3567,o19x3624,o19x3650,o19x3659,o19x3557])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0117 : Tree := (.leaf [o19x3828,o19x3539,o19x3677,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0118 : Tree := (.leaf [o19x3856,o19x3624,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0119 : Tree := (.split [o19x3550, o19x3366, o19x3569,
    o19x3704, o19x3669, o19x3708,
   o19x3652, o19x4184, o19x4021, o19x3499, o19x4216, o19x4189, o19x3657, o19x3643, o19x4019,
   o19x3749, o19x4027] q19x4f5Part0115 q19x4f5Part0116 q19x4f5Part0117 q19x4f5Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0120 : Tree := (.leaf [o19x3567, o19x3550,
   o19x3672, o19x3708, o19x4184])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0121 : Tree := (.leaf
    [o19x3567,o19x3647,o19x3634,o19x3831,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0122 : Tree := (.leaf
    [o19x3550,o19x3708,o19x4184,o19x4216,o19x4217,o19x4218,o19x4027])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0123 : Tree := (.leaf
    [o19x3647,o19x3550,o19x3634,o19x3831,o19x3672,o19x4216,o19x3557,o19x4219])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0124 : Tree := (.split [o19x3856, o19x3624, o19x3366,
    o19x3569, o19x3649, o19x3650, o19x3669, o19x3575,
   o19x3652, o19x3659, o19x3499, o19x3643, o19x4019, o19x3749] q19x4f5Part0120 q19x4f5Part0121
    q19x4f5Part0122 q19x4f5Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0125 : Tree := (.leaf [o19x3366, o19x4184, o19x3677,
    o19x3749])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0126 : Tree := (.leaf
    [o19x3366,o19x3569,o19x4184,o19x3659,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0127 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0128 : Tree := (.leaf
    [o19x3857,o19x3569,o19x3795,o19x4220,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0129 : Tree := (.split [o19x3856, o19x3545, o19x3828,
    o19x3704, o19x3708, o19x4198, o19x4191, o19x4019,
   o19x4027] q19x4f5Part0125 q19x4f5Part0126 q19x4f5Part0127 q19x4f5Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0130 : Tree := (.leaf [o19x3366, o19x3669,
   o19x4198, o19x3643, o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0131 : Tree := (.leaf
    [o19x3647,o19x3366,o19x3669,o19x3859,o19x3643,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0132 : Tree := (.leaf
    [o19x3828,o19x3859,o19x4091,o19x4198,o19x4191,o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0133 : Tree := (.leaf
    [o19x3828,o19x3919,o19x4091,o19x3844,o19x4198,o19x3904,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0134 : Tree := (.split [o19x3856, o19x3550, o19x3624,
    o19x3857, o19x3569, o19x3939, o19x3650, o19x3708,
   o19x3652, o19x3659, o19x4216, o19x4217, o19x4218, o19x4027] q19x4f5Part0130 q19x4f5Part0131
    q19x4f5Part0132 q19x4f5Part0133)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0135 : Tree := (.split [o19x3747, o19x4041, o19x3546,
    o19x3665, o19x3816, o19x3678, o19x4109, o19x4087,
   o19x3803, o19x4028, o19x4018, o19x3943, o19x4197, o19x3711, o19x4194, o19x4110, o19x3748,
   o19x4195, o19x4034, o19x4212, o19x4213, o19x3553, o19x3692, o19x3552, o19x4214, o19x3636,
   o19x4215, o19x4011] q19x4f5Part0119 q19x4f5Part0124 q19x4f5Part0129 q19x4f5Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0136 : Tree := (.leaf [o19x3567, o19x4197, o19x3530,
    o19x3600])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0137 : Tree := (.leaf [o19x3567,o19x3623,o19x3752,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0138 : Tree := (.leaf
    [o19x3857,o19x4197,o19x4216,o19x4209,o19x4034,o19x3557,o19x3530,o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0139 : Tree := (.leaf
    [o19x3658,o19x3857,o19x3752,o19x4216,o19x4209,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0140 : Tree := (.split [o19x4041, o19x3366, o19x3546,
    o19x3577, o19x4082, o19x4221, o19x4213] q19x4f5Part0136 q19x4f5Part0137 q19x4f5Part0138
    q19x4f5Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0141 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0142 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0143 : Tree := (.leaf [o19x3857,o19x4221,o19x4222])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0144 : Tree := (.leaf [o19x3468,o19x3857,o19x3939,o19x4222])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0145 : Tree := (.split
    [o19x3623,o19x3658,o19x3366,o19x3752,o19x3530] q19x4f5Part0141 q19x4f5Part0142
    q19x4f5Part0143 q19x4f5Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0146 : Tree := (.leaf [o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0147 : Tree := (.leaf [o19x3658,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0148 : Tree := (.leaf [o19x3859,o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0149 : Tree := (.leaf [o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0150 : Tree := (.split [o19x4041, o19x3857, o19x3939,
    o19x3678, o19x3752, o19x4220, o19x4216, o19x4209,
   o19x4221, o19x4091, o19x3863, o19x4034, o19x4212, o19x4214] q19x4f5Part0146 q19x4f5Part0147
    q19x4f5Part0148 q19x4f5Part0149)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0151 : Tree := (.leaf [o19x4212, o19x3530, o19x4214])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0152 : Tree := (.leaf [o19x3623,o19x3914,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0153 : Tree := (.leaf [o19x3859,o19x4212])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0154 : Tree := (.leaf [o19x3914,o19x3859,o19x4212])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0155 : Tree := (.split [o19x4041, o19x3658, o19x3857,
    o19x3939, o19x3752, o19x4216, o19x4221, o19x4091,
   o19x4222] q19x4f5Part0151 q19x4f5Part0152 q19x4f5Part0153 q19x4f5Part0154)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0156 : Tree := (.split [o19x3856, o19x3647, o19x3634,
    o19x3624, o19x3569, o19x3858, o19x3665, o19x3649,
   o19x3650, o19x3831, o19x3575, o19x3576, o19x4109, o19x3652, o19x3867, o19x3803, o19x4028,
   o19x3659, o19x3767, o19x4018, o19x3842, o19x3844, o19x3584, o19x4219, o19x4116, o19x4044]
    q19x4f5Part0140 q19x4f5Part0145 q19x4f5Part0150 q19x4f5Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0157 : Tree := (.split [o19x3622, o19x3648, o19x3635,
    o19x3651, o19x3572, o19x3469, o19x3625, o19x4023,
   o19x3639, o19x3620, o19x4017, o19x3671, o19x3695, o19x3613, o19x3667, o19x3653, o19x4202,
   o19x4205, o19x3642, o19x4185, o19x3578, o19x3680, o19x3654, o19x3709, o19x4204, o19x4206,
   o19x3683, o19x4207, o19x3627, o19x3674, o19x3838, o19x3628, o19x3660, o19x4208, o19x3631]
    q19x4f5Part0097 q19x4f5Part0114 q19x4f5Part0135 q19x4f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0158 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0159 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0160 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0161 : Tree := (.leaf [o19x3624,o19x3844,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0162 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0163 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0164 : Tree := (.split [o19x3857, o19x3569, o19x3469,
    o19x4023, o19x3919, o19x3708, o19x3578, o19x4091,
   o19x3748] q19x4f5Part0160 q19x4f5Part0161 q19x4f5Part0162 q19x4f5Part0163)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0165 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0166 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0167 : Tree := (.split [o19x3545, o19x4041, o19x3513,
    o19x3648, o19x3828, o19x3635, o19x3795,
   o19x3859, o19x4028, o19x4202, o19x3697, o19x4228, o19x4229, o19x4110, o19x4198, o19x4230,
   o19x3553, o19x3904, o19x4214, o19x4011, o19x4027] q19x4f5Part0159 q19x4f5Part0164
    q19x4f5Part0165 q19x4f5Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0168 : Tree := (.leaf [o19x3647, o19x3828])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0169 : Tree := (.leaf [o19x3647])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0170 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0171 : Tree := (.leaf [o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0172 : Tree := (.split [o19x3545, o19x3634, o19x3513,
   o19x3624, o19x3635, o19x3496, o19x4028, o19x3904, o19x4214] q19x4f5Part0168 q19x4f5Part0169
    q19x4f5Part0170 q19x4f5Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0173 : Tree := (.leaf [o19x3649, o19x3575,
   o19x4028, o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0174 : Tree := (.leaf [o19x3828,o19x3649,o19x3575,o19x4028])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0175 : Tree := (.leaf [o19x3545,o19x3828,o19x4028,o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0176 : Tree := (.leaf [o19x3545,o19x3828,o19x4093,o19x3725])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0177 : Tree := (.split [o19x4041, o19x3647, o19x3634,
    o19x3624, o19x3914, o19x3635] q19x4f5Part0173 q19x4f5Part0174 q19x4f5Part0175
    q19x4f5Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0178 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0179 : Tree := (.leaf [o19x3634, o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0180 : Tree := (.leaf [o19x3647,o19x3634,o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0181 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0182 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0183 : Tree := (.split [o19x3545, o19x3623, o19x3513,
    o19x3828, o19x3624, o19x3914, o19x4093, o19x3774,
   o19x3852, o19x4106] q19x4f5Part0179 q19x4f5Part0180 q19x4f5Part0181 q19x4f5Part0182)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0184 : Tree := (.split [o19x3648, o19x3857, o19x3569,
    o19x3795, o19x3665, o19x3650, o19x3469, o19x3859,
   o19x4023, o19x3919, o19x4017, o19x3667, o19x3653, o19x3763, o19x3752, o19x3867, o19x3767,
   o19x3835, o19x3836, o19x4231, o19x4197, o19x4091, o19x3748, o19x3844, o19x3887, o19x3584,
   o19x4212, o19x3777, o19x4219, o19x4116, o19x4089] q19x4f5Part0172 q19x4f5Part0177
    q19x4f5Part0178 q19x4f5Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0185 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0186 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0187 : Tree := (.split [o19x3622, o19x3856, o19x3829,
    o19x3858, o19x3939, o19x3651, o19x3816, o19x3678,
   o19x3625, o19x3620, o19x3671, o19x3613, o19x3841, o19x4109, o19x4087, o19x4223, o19x3659,
   o19x4096, o19x4224, o19x4018, o19x3943, o19x4204, o19x3944, o19x3862, o19x4216, o19x4221,
   o19x3640, o19x4078, o19x4111, o19x4225, o19x3606, o19x3863, o19x3627, o19x4222, o19x4226,
   o19x4227] q19x4f5Part0167 q19x4f5Part0184 q19x4f5Part0185 q19x4f5Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x4f5Part0188 : Tree := (.split [] q19x4f5Part0080 q19x4f5Part0157
    q19x4f5Part0158 q19x4f5Part0187)

/-- Generated certificate tree. -/
noncomputable def q19x4f5 : Tree := q19x4f5Part0188
theorem okq19x4f5 : (covered 19 dirs19 (2, 1, 4) (0, 0, -1) (1, 1, 0) q19x4f5 |||
  (sunMask% [
      "2c1000040800104z72/1408000024400002200000008z173/2a08000504000820001z40/28z12/",
      "2z69/2028z10/az10/2z95/4806e000010004z10/2z19/411cz203/1z14/1z13/1z123/8z45/80",
      "0002z40/1z11/8z84/24z46/1z71/2001z19/1z241/240000001z582/8z53/1z40/8z11/1z81/8",
      "001z91/1cz22/4z13/2z40/28000000000100000002z66/4z20/2z47/8z50/2018z18/10000000",
      "001z10/40000004z28/44z10/2z173/2080000002z537/1z165/1z487/4z66/2z33/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
