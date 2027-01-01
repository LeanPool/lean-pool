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
noncomputable def q19x4f5_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0001 : Tree := (.leaf [o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0004 : Tree := (.split [o19x3461, o19x3467, o19x3830,
    o19x3541] q19x4f5_part_0000 q19x4f5_part_0001 q19x4f5_part_0002 q19x4f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0005 : Tree := (.leaf [o19x3364, o19x3714, o19x3689,
   o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0006 : Tree := (.leaf [o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0007 : Tree := (.leaf
    [o19x3364,o19x3830,o19x3714,o19x3689,o19x3383])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0008 : Tree := (.leaf [o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0009 : Tree := (.split [o19x3694, o19x3594, o19x3451,
    o19x3489, o19x3555] q19x4f5_part_0005 q19x4f5_part_0006 q19x4f5_part_0007 q19x4f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0010 : Tree := (.leaf [o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0011 : Tree := (.leaf [o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0012 : Tree := (.leaf [o19x3850])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0013 : Tree := (.leaf [o19x3997,o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0014 : Tree := (.split [o19x3461,o19x3467,o19x3830]
    q19x4f5_part_0010 q19x4f5_part_0011 q19x4f5_part_0012 q19x4f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0015 : Tree := (.leaf [o19x3461, o19x3451, o19x3830])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0016 : Tree := (.leaf [o19x3694,o19x3451,o19x3555])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0017 : Tree := (.leaf [o19x3461,o19x3830,o19x3382])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0018 : Tree := (.leaf [o19x3830,o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0019 : Tree := (.split [o19x3594, o19x3635, o19x3489,
    o19x3680, o19x3509, o19x3636, o19x3632, o19x3618] q19x4f5_part_0015 q19x4f5_part_0016
    q19x4f5_part_0017 q19x4f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0020 : Tree := (.split [o19x3545, o19x3401, o19x3513,
    o19x3679, o19x3669, o19x3715, o19x3666, o19x3992, o19x3410,
    o19x3639, o19x3620, o19x3687, o19x3518, o19x3497, o19x3538, o19x3706, o19x3491, o19x4013,
    o19x3640, o19x3703, o19x3677, o19x3673, o19x3587, o19x3716, o19x3657, o19x4027, o19x3512,
    o19x3610, o19x3717] q19x4f5_part_0004 q19x4f5_part_0009 q19x4f5_part_0014 q19x4f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0021 : Tree := (.leaf [o19x3694])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0022 : Tree := (.leaf [o19x3467,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0023 : Tree := (.leaf [o19x3687,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0024 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0025 : Tree := (.split [o19x3451, o19x3472, o19x3518,
    o19x3555, o19x3706, o19x4059, o19x3673, o19x3599] q19x4f5_part_0021 q19x4f5_part_0022
    q19x4f5_part_0023 q19x4f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0026 : Tree := (.leaf [o19x3467, o19x3569, o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0027 : Tree := (.leaf [o19x3467,o19x3569,o19x3664,o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0028 : Tree := (.leaf [o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0029 : Tree := (.leaf [o19x3622,o19x3467,o19x3569,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0030 : Tree := (.split [o19x3451, o19x3625, o19x3471,
    o19x3555, o19x3642, o19x3654, o19x4059, o19x3673] q19x4f5_part_0026 q19x4f5_part_0027
    q19x4f5_part_0028 q19x4f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0031 : Tree := (.leaf [o19x3451,
   o19x3687, o19x3555, o19x3956, o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0032 : Tree := (.leaf [o19x3451,o19x3625,o19x3555,o19x3599])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0033 : Tree := (.leaf [o19x3687,o19x3956])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0034 : Tree := (.leaf [o19x3451,o19x3625,o19x4194])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0035 : Tree := (.split [o19x3489, o19x3518, o19x3642,
    o19x4013, o19x4059, o19x3673, o19x3716] q19x4f5_part_0031 q19x4f5_part_0032 q19x4f5_part_0033
    q19x4f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0036 : Tree := (.leaf [o19x3451,
   o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0037 : Tree := (.leaf
    [o19x3622,o19x3569,o19x3451,o19x3651,o19x3654,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0038 : Tree := (.leaf [o19x3451,o19x3651,o19x4194,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0039 : Tree := (.leaf
    [o19x3622,o19x3569,o19x3816,o19x3654,o19x4195,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0040 : Tree := (.split [o19x3625, o19x3555, o19x3642,
    o19x3557, o19x3628, o19x3590, o19x4027] q19x4f5_part_0036 q19x4f5_part_0037 q19x4f5_part_0038
    q19x4f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0041 : Tree := (.split [o19x3545, o19x3401, o19x3594,
    o19x3513, o19x3366, o19x3635, o19x3669, o19x3469,
   o19x3666, o19x3507, o19x3639, o19x3620, o19x3667, o19x3497, o19x3538, o19x3457, o19x3640,
   o19x3509, o19x3677, o19x3657, o19x3636, o19x3632, o19x3512, o19x3618, o19x3610] q19x4f5_part_0025
    q19x4f5_part_0030 q19x4f5_part_0035 q19x4f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0043 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0044 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0045 : Tree := (.leaf [o19x3812])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0046 : Tree := (.split [o19x3754, o19x3679,
   o19x3714, o19x3548, o19x3994] q19x4f5_part_0042 q19x4f5_part_0043 q19x4f5_part_0044
    q19x4f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0047 : Tree := (.leaf [o19x3467,o19x3548,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0048 : Tree := (.leaf [o19x3594,o19x3491,o19x3632])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0049 : Tree := (.leaf [o19x3812,o19x3754])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0050 : Tree := (.leaf [o19x3812,o19x4167,o19x3632])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0051 : Tree := (.split
    [o19x3679,o19x3635,o19x3858,o19x3714,o19x3512] q19x4f5_part_0047 q19x4f5_part_0048
    q19x4f5_part_0049 q19x4f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0052 : Tree := (.leaf [o19x3812,o19x3754,o19x3994])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0057 : Tree := (.split [o19x3812,o19x4167] q19x4f5_part_0053
    q19x4f5_part_0054 q19x4f5_part_0055 q19x4f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0058 : Tree := (.split [o19x3545, o19x3461, o19x3983,
    o19x3997, o19x3513, o19x3830, o19x3433, o19x3698,
   o19x3489, o19x3715, o19x3992, o19x3410, o19x3639, o19x3518, o19x4006, o19x3706, o19x4008,
   o19x3673, o19x3716, o19x4085, o19x4011, o19x3487, o19x3717] q19x4f5_part_0046 q19x4f5_part_0051
    q19x4f5_part_0052 q19x4f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0059 : Tree := (.leaf [o19x3401, o19x3594, o19x3830,
    o19x3518,
   o19x3956, o19x3491])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0060 : Tree := (.leaf
    [o19x3401,o19x3594,o19x3625,o19x3798,o19x3518,o19x3491])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0061 : Tree := (.leaf [o19x3812,o19x3816])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0062 : Tree := (.leaf
    [o19x3828,o19x3759,o19x3830,o19x3651,o19x3816,o19x3469,o19x3625,o19x3875])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0063 : Tree := (.split [o19x3545, o19x3983, o19x3997,
    o19x3679, o19x3858,
   o19x3698, o19x3715, o19x3410, o19x3667, o19x4013, o19x3525, o19x3673, o19x3693, o19x3657,
   o19x3749, o19x3632, o19x3487, o19x3717] q19x4f5_part_0059 q19x4f5_part_0060 q19x4f5_part_0061
    q19x4f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0064 : Tree := (.leaf [o19x3525, o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0065 : Tree := (.leaf
    [o19x3499,o19x3654,o19x3557,o19x3627,o19x3525])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0066 : Tree := (.leaf [o19x3627,o19x3525])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0067 : Tree := (.leaf [o19x3747,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0068 : Tree := (.split [o19x3622, o19x3545, o19x3983,
    o19x3828, o19x3366, o19x3651, o19x3816, o19x3469,
   o19x3625, o19x3507, o19x3798, o19x4201, o19x3657, o19x3749] q19x4f5_part_0064 q19x4f5_part_0065
    q19x4f5_part_0066 q19x4f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0069 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0070 : Tree := (.leaf [o19x3625,o19x3657])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0071 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0072 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0073 : Tree := (.split [o19x3812, o19x3545, o19x3983,
    o19x3997, o19x3816, o19x3669, o19x3410, o19x3693,
   o19x3717] q19x4f5_part_0069 q19x4f5_part_0070 q19x4f5_part_0071 q19x4f5_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0074 : Tree := (.leaf [o19x3812, o19x3983, o19x3469])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0075 : Tree := (.leaf [o19x3747,o19x3366,o19x3657,o19x3749])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0076 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0077 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0078 : Tree := (.split [o19x3622, o19x3545, o19x3828,
    o19x3858, o19x3651, o19x3816, o19x3625, o19x3798,
   o19x3947, o19x3803, o19x4202, o19x4201, o19x4203, o19x4204, o19x3748, o19x3627] q19x4f5_part_0074
    q19x4f5_part_0075 q19x4f5_part_0076 q19x4f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0079 : Tree := (.split [o19x3513, o19x3635, o19x3489,
    o19x3666, o19x3992, o19x3639, o19x4196, o19x4028,
   o19x3680, o19x4197, o19x4194, o19x3640, o19x4198, o19x3677, o19x4199, o19x3716, o19x3449,
   o19x4107, o19x4200, o19x4101, o19x3636, o19x3839, o19x4085, o19x4011, o19x3783, o19x4027,
   o19x3512, o19x4043, o19x3866] q19x4f5_part_0063 q19x4f5_part_0068 q19x4f5_part_0073
    q19x4f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0080 : Tree := (.split [o19x3676, o19x3550, o19x3641,
    o19x3648, o19x3665, o19x3704, o19x3571,
    o19x3572, o19x3678, o19x3818, o19x4023, o19x3670, o19x3671, o19x3695, o19x3708, o19x3577,
    o19x3516, o19x4184, o19x4021, o19x4185, o19x3578, o19x3661, o19x4018, o19x3697, o19x3973,
    o19x4186, o19x4187, o19x3581, o19x3711, o19x4188, o19x4189, o19x3510, o19x4190, o19x3674,
    o19x4024, o19x3675, o19x3553, o19x3629, o19x4191, o19x4192, o19x3552, o19x3643, o19x3631,
    o19x4019, o19x4193, o19x4026, o19x3458, o19x3609, o19x3705, o19x3707, o19x4012]
    q19x4f5_part_0020 q19x4f5_part_0041 q19x4f5_part_0058 q19x4f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0081 : Tree := (.leaf [o19x3451, o19x3472, o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0082 : Tree := (.leaf [o19x3747,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0083 : Tree := (.leaf [o19x3704,o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0084 : Tree := (.leaf [o19x3747,o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0085 : Tree := (.split [o19x3545, o19x3467, o19x3513,
    o19x3664, o19x3571, o19x3678, o19x3555, o19x3496] q19x4f5_part_0081 q19x4f5_part_0082
    q19x4f5_part_0083 q19x4f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0086 : Tree := (.leaf
    [o19x3623,o19x3568,o19x3647,o19x3634,o19x3513,o19x3624,o19x3571,o19x3650,o19x4210])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0087 : Tree := (.leaf [o19x3545, o19x3664, o19x3704,
    o19x4211])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0088 : Tree := (.leaf [o19x3664,o19x3816,o19x3672])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0089 : Tree := (.leaf [o19x3664,o19x3704,o19x3816,o19x4027])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0090 : Tree := (.leaf [o19x3624,o19x3672,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0091 : Tree := (.split [o19x3747, o19x3550, o19x3513,
    o19x3678, o19x3708, o19x3555, o19x3516, o19x4018,
   o19x3677] q19x4f5_part_0087 q19x4f5_part_0088 q19x4f5_part_0089 q19x4f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0092 : Tree := (.leaf [o19x3647, o19x3550, o19x3634])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0093 : Tree := (.leaf [o19x3568,o19x3647,o19x3634,o19x4210])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0094 : Tree := (.leaf [o19x3550,o19x3678])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0095 : Tree := (.leaf [o19x3647,o19x3634])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0096 : Tree := (.split [o19x3747, o19x3624, o19x3649,
    o19x3650, o19x3672, o19x4087, o19x3659, o19x4081] q19x4f5_part_0092 q19x4f5_part_0093
    q19x4f5_part_0094 q19x4f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0097 : Tree := (.split [o19x3567, o19x4041, o19x3366,
    o19x3546, o19x3569, o19x3665, o19x3669, o19x3670,
   o19x3471, o19x3575, o19x3652, o19x3577, o19x3497, o19x4184, o19x3499, o19x3661, o19x4209,
   o19x3509, o19x3986, o19x3557, o19x3629, o19x3657, o19x3643, o19x3636, o19x3590] q19x4f5_part_0085
    q19x4f5_part_0086 q19x4f5_part_0091 q19x4f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0098 : Tree := (.leaf [o19x3524])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0099 : Tree := (.leaf [o19x3524])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0100 : Tree := (.leaf [o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0101 : Tree := (.leaf [o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0102 : Tree := (.split [o19x3747, o19x3568, o19x3571,
    o19x3670, o19x3657] q19x4f5_part_0098 q19x4f5_part_0099 q19x4f5_part_0100 q19x4f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0103 : Tree := (.leaf [o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0104 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0105 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0106 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0107 : Tree := (.split [o19x3568,o19x3658,o19x3581,o19x3657]
    q19x4f5_part_0103 q19x4f5_part_0104 q19x4f5_part_0105 q19x4f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0108 : Tree := (.leaf [o19x3568,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0109 : Tree := (.leaf [o19x3856,o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0110 : Tree := (.leaf [o19x3856,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0111 : Tree := (.leaf [o19x3856,o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0112 : Tree := (.split [o19x3747,o19x3657] q19x4f5_part_0108
    q19x4f5_part_0109 q19x4f5_part_0110 q19x4f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0113 : Tree := (.leaf [o19x3856,o19x3658,o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0114 : Tree := (.split [o19x3567, o19x3623, o19x3647,
    o19x3634, o19x3624, o19x3366, o19x3569, o19x3665,
   o19x3649, o19x3650, o19x3575, o19x3841, o19x3576, o19x4109, o19x3652, o19x3577, o19x3497,
   o19x3659, o19x3375, o19x3767, o19x3499, o19x3579, o19x3661, o19x3655, o19x4082, o19x3509,
   o19x3584, o19x4195, o19x3656, o19x3557, o19x3530, o19x3629, o19x3598, o19x3600, o19x3636]
    q19x4f5_part_0102 q19x4f5_part_0107 q19x4f5_part_0112 q19x4f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0115 : Tree := (.leaf [o19x3567, o19x3557])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0116 : Tree := (.leaf
    [o19x3567,o19x3624,o19x3650,o19x3659,o19x3557])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0117 : Tree := (.leaf [o19x3828,o19x3539,o19x3677,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0118 : Tree := (.leaf [o19x3856,o19x3624,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0119 : Tree := (.split [o19x3550, o19x3366, o19x3569,
    o19x3704, o19x3669, o19x3708,
   o19x3652, o19x4184, o19x4021, o19x3499, o19x4216, o19x4189, o19x3657, o19x3643, o19x4019,
   o19x3749, o19x4027] q19x4f5_part_0115 q19x4f5_part_0116 q19x4f5_part_0117 q19x4f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0120 : Tree := (.leaf [o19x3567, o19x3550,
   o19x3672, o19x3708, o19x4184])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0121 : Tree := (.leaf
    [o19x3567,o19x3647,o19x3634,o19x3831,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0122 : Tree := (.leaf
    [o19x3550,o19x3708,o19x4184,o19x4216,o19x4217,o19x4218,o19x4027])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0123 : Tree := (.leaf
    [o19x3647,o19x3550,o19x3634,o19x3831,o19x3672,o19x4216,o19x3557,o19x4219])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0124 : Tree := (.split [o19x3856, o19x3624, o19x3366,
    o19x3569, o19x3649, o19x3650, o19x3669, o19x3575,
   o19x3652, o19x3659, o19x3499, o19x3643, o19x4019, o19x3749] q19x4f5_part_0120 q19x4f5_part_0121
    q19x4f5_part_0122 q19x4f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0125 : Tree := (.leaf [o19x3366, o19x4184, o19x3677,
    o19x3749])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0126 : Tree := (.leaf
    [o19x3366,o19x3569,o19x4184,o19x3659,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0127 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0128 : Tree := (.leaf
    [o19x3857,o19x3569,o19x3795,o19x4220,o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0129 : Tree := (.split [o19x3856, o19x3545, o19x3828,
    o19x3704, o19x3708, o19x4198, o19x4191, o19x4019,
   o19x4027] q19x4f5_part_0125 q19x4f5_part_0126 q19x4f5_part_0127 q19x4f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0130 : Tree := (.leaf [o19x3366, o19x3669,
   o19x4198, o19x3643, o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0131 : Tree := (.leaf
    [o19x3647,o19x3366,o19x3669,o19x3859,o19x3643,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0132 : Tree := (.leaf
    [o19x3828,o19x3859,o19x4091,o19x4198,o19x4191,o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0133 : Tree := (.leaf
    [o19x3828,o19x3919,o19x4091,o19x3844,o19x4198,o19x3904,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0134 : Tree := (.split [o19x3856, o19x3550, o19x3624,
    o19x3857, o19x3569, o19x3939, o19x3650, o19x3708,
   o19x3652, o19x3659, o19x4216, o19x4217, o19x4218, o19x4027] q19x4f5_part_0130 q19x4f5_part_0131
    q19x4f5_part_0132 q19x4f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0135 : Tree := (.split [o19x3747, o19x4041, o19x3546,
    o19x3665, o19x3816, o19x3678, o19x4109, o19x4087,
   o19x3803, o19x4028, o19x4018, o19x3943, o19x4197, o19x3711, o19x4194, o19x4110, o19x3748,
   o19x4195, o19x4034, o19x4212, o19x4213, o19x3553, o19x3692, o19x3552, o19x4214, o19x3636,
   o19x4215, o19x4011] q19x4f5_part_0119 q19x4f5_part_0124 q19x4f5_part_0129 q19x4f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0136 : Tree := (.leaf [o19x3567, o19x4197, o19x3530,
    o19x3600])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0137 : Tree := (.leaf [o19x3567,o19x3623,o19x3752,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0138 : Tree := (.leaf
    [o19x3857,o19x4197,o19x4216,o19x4209,o19x4034,o19x3557,o19x3530,o19x4019])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0139 : Tree := (.leaf
    [o19x3658,o19x3857,o19x3752,o19x4216,o19x4209,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0140 : Tree := (.split [o19x4041, o19x3366, o19x3546,
    o19x3577, o19x4082, o19x4221, o19x4213] q19x4f5_part_0136 q19x4f5_part_0137 q19x4f5_part_0138
    q19x4f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0141 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0142 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0143 : Tree := (.leaf [o19x3857,o19x4221,o19x4222])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0144 : Tree := (.leaf [o19x3468,o19x3857,o19x3939,o19x4222])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0145 : Tree := (.split
    [o19x3623,o19x3658,o19x3366,o19x3752,o19x3530] q19x4f5_part_0141 q19x4f5_part_0142
    q19x4f5_part_0143 q19x4f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0146 : Tree := (.leaf [o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0147 : Tree := (.leaf [o19x3658,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0148 : Tree := (.leaf [o19x3859,o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0149 : Tree := (.leaf [o19x3859])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0150 : Tree := (.split [o19x4041, o19x3857, o19x3939,
    o19x3678, o19x3752, o19x4220, o19x4216, o19x4209,
   o19x4221, o19x4091, o19x3863, o19x4034, o19x4212, o19x4214] q19x4f5_part_0146 q19x4f5_part_0147
    q19x4f5_part_0148 q19x4f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0151 : Tree := (.leaf [o19x4212, o19x3530, o19x4214])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0152 : Tree := (.leaf [o19x3623,o19x3914,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0153 : Tree := (.leaf [o19x3859,o19x4212])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0154 : Tree := (.leaf [o19x3914,o19x3859,o19x4212])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0155 : Tree := (.split [o19x4041, o19x3658, o19x3857,
    o19x3939, o19x3752, o19x4216, o19x4221, o19x4091,
   o19x4222] q19x4f5_part_0151 q19x4f5_part_0152 q19x4f5_part_0153 q19x4f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0156 : Tree := (.split [o19x3856, o19x3647, o19x3634,
    o19x3624, o19x3569, o19x3858, o19x3665, o19x3649,
   o19x3650, o19x3831, o19x3575, o19x3576, o19x4109, o19x3652, o19x3867, o19x3803, o19x4028,
   o19x3659, o19x3767, o19x4018, o19x3842, o19x3844, o19x3584, o19x4219, o19x4116, o19x4044]
    q19x4f5_part_0140 q19x4f5_part_0145 q19x4f5_part_0150 q19x4f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0157 : Tree := (.split [o19x3622, o19x3648, o19x3635,
    o19x3651, o19x3572, o19x3469, o19x3625, o19x4023,
   o19x3639, o19x3620, o19x4017, o19x3671, o19x3695, o19x3613, o19x3667, o19x3653, o19x4202,
   o19x4205, o19x3642, o19x4185, o19x3578, o19x3680, o19x3654, o19x3709, o19x4204, o19x4206,
   o19x3683, o19x4207, o19x3627, o19x3674, o19x3838, o19x3628, o19x3660, o19x4208, o19x3631]
    q19x4f5_part_0097 q19x4f5_part_0114 q19x4f5_part_0135 q19x4f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0158 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0159 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0160 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0161 : Tree := (.leaf [o19x3624,o19x3844,o19x4219,o19x4116])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0162 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0163 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0164 : Tree := (.split [o19x3857, o19x3569, o19x3469,
    o19x4023, o19x3919, o19x3708, o19x3578, o19x4091,
   o19x3748] q19x4f5_part_0160 q19x4f5_part_0161 q19x4f5_part_0162 q19x4f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0165 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0166 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0167 : Tree := (.split [o19x3545, o19x4041, o19x3513,
    o19x3648, o19x3828, o19x3635, o19x3795,
   o19x3859, o19x4028, o19x4202, o19x3697, o19x4228, o19x4229, o19x4110, o19x4198, o19x4230,
   o19x3553, o19x3904, o19x4214, o19x4011, o19x4027] q19x4f5_part_0159 q19x4f5_part_0164
    q19x4f5_part_0165 q19x4f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0168 : Tree := (.leaf [o19x3647, o19x3828])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0169 : Tree := (.leaf [o19x3647])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0170 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0171 : Tree := (.leaf [o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0172 : Tree := (.split [o19x3545, o19x3634, o19x3513,
   o19x3624, o19x3635, o19x3496, o19x4028, o19x3904, o19x4214] q19x4f5_part_0168 q19x4f5_part_0169
    q19x4f5_part_0170 q19x4f5_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0173 : Tree := (.leaf [o19x3649, o19x3575,
   o19x4028, o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0174 : Tree := (.leaf [o19x3828,o19x3649,o19x3575,o19x4028])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0175 : Tree := (.leaf [o19x3545,o19x3828,o19x4028,o19x3904])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0176 : Tree := (.leaf [o19x3545,o19x3828,o19x4093,o19x3725])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0177 : Tree := (.split [o19x4041, o19x3647, o19x3634,
    o19x3624, o19x3914, o19x3635] q19x4f5_part_0173 q19x4f5_part_0174 q19x4f5_part_0175
    q19x4f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0178 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0179 : Tree := (.leaf [o19x3634, o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0180 : Tree := (.leaf [o19x3647,o19x3634,o19x3635])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0181 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0182 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0183 : Tree := (.split [o19x3545, o19x3623, o19x3513,
    o19x3828, o19x3624, o19x3914, o19x4093, o19x3774,
   o19x3852, o19x4106] q19x4f5_part_0179 q19x4f5_part_0180 q19x4f5_part_0181 q19x4f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0184 : Tree := (.split [o19x3648, o19x3857, o19x3569,
    o19x3795, o19x3665, o19x3650, o19x3469, o19x3859,
   o19x4023, o19x3919, o19x4017, o19x3667, o19x3653, o19x3763, o19x3752, o19x3867, o19x3767,
   o19x3835, o19x3836, o19x4231, o19x4197, o19x4091, o19x3748, o19x3844, o19x3887, o19x3584,
   o19x4212, o19x3777, o19x4219, o19x4116, o19x4089] q19x4f5_part_0172 q19x4f5_part_0177
    q19x4f5_part_0178 q19x4f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0185 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0186 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0187 : Tree := (.split [o19x3622, o19x3856, o19x3829,
    o19x3858, o19x3939, o19x3651, o19x3816, o19x3678,
   o19x3625, o19x3620, o19x3671, o19x3613, o19x3841, o19x4109, o19x4087, o19x4223, o19x3659,
   o19x4096, o19x4224, o19x4018, o19x3943, o19x4204, o19x3944, o19x3862, o19x4216, o19x4221,
   o19x3640, o19x4078, o19x4111, o19x4225, o19x3606, o19x3863, o19x3627, o19x4222, o19x4226,
   o19x4227] q19x4f5_part_0167 q19x4f5_part_0184 q19x4f5_part_0185 q19x4f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x4f5_part_0188 : Tree := (.split [] q19x4f5_part_0080 q19x4f5_part_0157
    q19x4f5_part_0158 q19x4f5_part_0187)

/-- Generated certificate tree. -/
noncomputable def q19x4f5 : Tree := q19x4f5_part_0188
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
