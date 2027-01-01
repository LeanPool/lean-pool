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


/-- Subdivision tree `q23x3f4` for the tripleq23x3face4 case. -/
noncomputable def q23x3f4_part_0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0002 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0003 : Tree := (.leaf [o23x3293,o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0004 : Tree := (.leaf [o23x3293,o23x3385])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0005 : Tree := (.leaf [o23x3293])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0006 : Tree := (.split [o23x3188, o23x3294, o23x3476,
   o23x3097, o23x3038, o23x3084, o23x3523, o23x2956, o23x3583, o23x3283, o23x3548] q23x3f4_part_0002
    q23x3f4_part_0003 q23x3f4_part_0004 q23x3f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0007 : Tree := (.leaf [o23x3188, o23x3531])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0008 : Tree := (.leaf [o23x3501,o23x3855,o23x3856])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0009 : Tree := (.leaf [o23x3293,o23x3295,o23x3857,o23x3858])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0010 : Tree := (.leaf [o23x3293,o23x3855,o23x3795])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0011 : Tree := (.split [o23x3035, o23x3063, o23x3038,
    o23x3523, o23x3853, o23x3005, o23x3123, o23x3436,
   o23x3583, o23x3616, o23x3168, o23x3283, o23x3854, o23x3791, o23x2995, o23x3033] q23x3f4_part_0007
    q23x3f4_part_0008 q23x3f4_part_0009 q23x3f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0012 : Tree := (.leaf [o23x3293, o23x3294, o23x3385,
    o23x3619, o23x3295, o23x3084, o23x3236, o23x3703,
   o23x3392, o23x3436])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0013 : Tree := (.leaf [o23x3294, o23x3097, o23x2956,
    o23x3686,
   o23x3858])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0014 : Tree := (.leaf [o23x3035,o23x3855])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0015 : Tree := (.leaf [o23x3294,o23x3385,o23x3297])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0016 : Tree := (.leaf
    [o23x3386,o23x3224,o23x3686,o23x3855,o23x3301,o23x3856])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0017 : Tree := (.split [o23x3293, o23x3295, o23x3590,
    o23x3772, o23x3703, o23x3392, o23x3436, o23x3795,
   o23x3530, o23x3594, o23x3806, o23x3791] q23x3f4_part_0013 q23x3f4_part_0014 q23x3f4_part_0015
    q23x3f4_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0018 : Tree := (.split [o23x3702, o23x3551, o23x3210,
    o23x3003, o23x3552, o23x3433, o23x3192, o23x3667,
   o23x3656, o23x3571, o23x3526, o23x3794, o23x3572, o23x3039, o23x3527, o23x2965, o23x3556,
   o23x3797, o23x3557, o23x3529, o23x3308, o23x3532, o23x3216, o23x3309, o23x3310, o23x3090,
   o23x3599, o23x3823, o23x3825, o23x3802, o23x3697, o23x3539, o23x3843, o23x3202, o23x3593,
   o23x3668, o23x3844, o23x3540, o23x3541, o23x3500, o23x3845, o23x3230, o23x3846, o23x3319,
   o23x3847, o23x3848, o23x3699, o23x3662, o23x3849, o23x3628, o23x3326, o23x3850, o23x3851,
   o23x3852, o23x3061, o23x3549, o23x3208, o23x3094] q23x3f4_part_0006 q23x3f4_part_0011
    q23x3f4_part_0012 q23x3f4_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0019 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0020 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0021 : Tree := (.leaf [o23x3293,o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0022 : Tree := (.leaf [o23x3001,o23x3295,o23x3686])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0023 : Tree := (.split [o23x3035, o23x3702, o23x3551,
    o23x3523, o23x3003,
   o23x3656, o23x3868, o23x3527, o23x3529, o23x3631, o23x3041, o23x3616, o23x3168, o23x3202,
   o23x3821, o23x3283, o23x3648, o23x3854, o23x3061, o23x3093, o23x3549, o23x3208, o23x3869,
   o23x3094] q23x3f4_part_0019 q23x3f4_part_0020 q23x3f4_part_0021 q23x3f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0024 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0025 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0026 : Tree := (.leaf [o23x3551,o23x3093])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0027 : Tree := (.leaf [o23x3477])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0028 : Tree := (.split [o23x3035, o23x3733, o23x3001,
    o23x2950, o23x3702, o23x3527, o23x3168, o23x3821] q23x3f4_part_0024 q23x3f4_part_0025
    q23x3f4_part_0026 q23x3f4_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0029 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0030 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0031 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0032 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0033 : Tree := (.split [o23x3293, o23x3295, o23x3551,
    o23x3667, o23x3656, o23x3686, o23x3526, o23x3392,
   o23x3527, o23x2963, o23x3258, o23x3557, o23x3532, o23x3825, o23x3624, o23x3540, o23x3315,
   o23x3870, o23x3871] q23x3f4_part_0029 q23x3f4_part_0030 q23x3f4_part_0031 q23x3f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0034 : Tree := (.leaf [o23x3293, o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0035 : Tree := (.leaf [o23x3702,o23x3041])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0036 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0037 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0038 : Tree := (.split [o23x3733, o23x3001, o23x2950,
    o23x3426, o23x3477, o23x3533, o23x3616, o23x3813,
   o23x3872, o23x3319] q23x3f4_part_0034 q23x3f4_part_0035 q23x3f4_part_0036 q23x3f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0039 : Tree := (.split [o23x3063, o23x3580, o23x3772,
    o23x3853, o23x3123, o23x3859, o23x3571, o23x3436,
   o23x3855, o23x3795, o23x3052, o23x3276, o23x3039, o23x2965, o23x3278, o23x3196, o23x3601,
   o23x3599, o23x3823, o23x3583, o23x3802, o23x3428, o23x3860, o23x3697, o23x3861, o23x3612,
   o23x3862, o23x3863, o23x3510, o23x3500, o23x3845, o23x3230, o23x3846, o23x3864, o23x3865,
   o23x3806, o23x3848, o23x3699, o23x3849, o23x3856, o23x3850, o23x3866, o23x3852, o23x3867,
   o23x3791, o23x2995, o23x3033] q23x3f4_part_0023 q23x3f4_part_0028 q23x3f4_part_0033
    q23x3f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0040 : Tree := (.split [o23x3499, o23x3036, o23x3493,
    o23x3037, o23x3524, o23x3831, o23x3696,
    o23x3832, o23x3815, o23x3495, o23x3275, o23x3555, o23x3610, o23x3496, o23x3568, o23x3630,
    o23x3573, o23x3558, o23x3646, o23x3042, o23x3535, o23x3833, o23x3608, o23x3509, o23x3559,
    o23x3566, o23x3834, o23x3203, o23x3272, o23x3835, o23x3836, o23x3174, o23x3567, o23x3243,
    o23x3837, o23x3058, o23x3838, o23x3839, o23x3059, o23x3840, o23x3603, o23x3810, o23x3550,
    o23x3841, o23x3671, o23x3570, o23x3842] q23x3f4_part_0000 q23x3f4_part_0001 q23x3f4_part_0018
    q23x3f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0041 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0042 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0043 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0044 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0045 : Tree := (.leaf [o23x3702,
   o23x3191, o23x3652, o23x3646, o23x3041, o23x3872, o23x3836, o23x3034, o23x2999, o23x3292])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0046 : Tree := (.leaf
    [o23x3702,o23x3191,o23x3513,o23x3418,o23x3821,o23x3878,o23x3763,o23x3671,o23x2999])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0047 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0048 : Tree := (.leaf [o23x3702, o23x3389, o23x3191,
    o23x3513, o23x3652, o23x3418, o23x3821, o23x3872,
   o23x3878, o23x3547, o23x3763, o23x2999])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0049 : Tree := (.split [o23x3477, o23x3571, o23x3436,
    o23x3708, o23x2963, o23x3630, o23x3533, o23x3833,
   o23x3829, o23x3203, o23x3272, o23x3845, o23x3877, o23x3792, o23x3033] q23x3f4_part_0045
    q23x3f4_part_0046 q23x3f4_part_0047 q23x3f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0050 : Tree := (.leaf [o23x3833, o23x3203, o23x3272])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0051 : Tree := (.leaf [o23x3833,o23x3879,o23x3521,o23x3824])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0052 : Tree := (.leaf [o23x3512,o23x3879])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0053 : Tree := (.leaf [o23x3879,o23x3785,o23x3521])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0054 : Tree := (.split [o23x3049, o23x3780, o23x3477,
    o23x3513, o23x3438, o23x3436, o23x3708, o23x3492,
   o23x3829, o23x3821, o23x3845, o23x3792, o23x2999] q23x3f4_part_0050 q23x3f4_part_0051
    q23x3f4_part_0052 q23x3f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0055 : Tree := (.split [o23x3036, o23x3493, o23x3772,
    o23x3853, o23x3759, o23x3278, o23x3601, o23x3197,
   o23x3042, o23x3823, o23x3535, o23x3509, o23x3876, o23x3846, o23x3777, o23x3842] q23x3f4_part_0043
    q23x3f4_part_0044 q23x3f4_part_0049 q23x3f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0056 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0057 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0058 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0059 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0060 : Tree := (.leaf [o23x3493,o23x3785,o23x3846,o23x3883])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0061 : Tree := (.leaf
    [o23x3723,o23x3509,o23x3785,o23x3846,o23x3766])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0062 : Tree := (.split
    [o23x3853,o23x3879,o23x3829,o23x3845,o23x3842] q23x3f4_part_0058 q23x3f4_part_0059
    q23x3f4_part_0060 q23x3f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0063 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0064 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0065 : Tree := (.leaf [o23x3344])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0066 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0067 : Tree := (.split
    [o23x3723,o23x3759,o23x3879,o23x3829,o23x3785,o23x3786,o23x3766] q23x3f4_part_0063
    q23x3f4_part_0064 q23x3f4_part_0065 q23x3f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0068 : Tree := (.split [o23x3049, o23x3702, o23x3038,
    o23x3772, o23x3780, o23x3477, o23x3104, o23x3438,
   o23x3571, o23x3166, o23x3796, o23x3708, o23x3710, o23x3750, o23x3017, o23x3197, o23x3018,
   o23x3042, o23x3799, o23x3833, o23x3821, o23x3880, o23x3881, o23x3878, o23x3521, o23x2978,
   o23x3824, o23x3777, o23x3811, o23x3882, o23x3792, o23x3034, o23x2999] q23x3f4_part_0056
    q23x3f4_part_0057 q23x3f4_part_0062 q23x3f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0069 : Tree := (.split [o23x3733, o23x3001, o23x2950,
    o23x3063, o23x3590, o23x3469, o23x3426, o23x3552,
   o23x3511, o23x3514, o23x3275, o23x3276, o23x3273, o23x3014, o23x3277, o23x2966, o23x3053,
   o23x3616, o23x3813, o23x3608, o23x3861, o23x3566, o23x3862, o23x3178, o23x3873, o23x3874,
   o23x3773, o23x3290, o23x3875, o23x3570] q23x3f4_part_0041 q23x3f4_part_0042 q23x3f4_part_0055
    q23x3f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0070 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0071 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0072 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0073 : Tree := (.leaf
    [o23x3036,o23x3780,o23x3344,o23x3535,o23x3521,o23x3873,o23x2999])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0074 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0075 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0076 : Tree := (.split [o23x3001, o23x2950, o23x3049,
    o23x3772, o23x3708, o23x3418, o23x3197, o23x3042,
   o23x3879, o23x3821, o23x3785, o23x3786, o23x3878, o23x3404, o23x3874, o23x3773, o23x3291,
   o23x3792, o23x3842] q23x3f4_part_0072 q23x3f4_part_0073 q23x3f4_part_0074 q23x3f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0077 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0078 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0079 : Tree := (.split [o23x3063, o23x3590, o23x3512,
    o23x3553,
   o23x3389, o23x3438, o23x3436, o23x3514, o23x3275, o23x3555, o23x3302, o23x3306, o23x3480,
   o23x3601, o23x3823, o23x3889, o23x3890, o23x3876, o23x3510, o23x3500, o23x3735, o23x3846,
   o23x3864, o23x3883, o23x3654, o23x3603, o23x3290, o23x3891, o23x3882, o23x3875] q23x3f4_part_0071
    q23x3f4_part_0076 q23x3f4_part_0077 q23x3f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0080 : Tree := (.leaf [o23x3512, o23x3197, o23x3042,
    o23x3873, o23x3034, o23x2999])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0081 : Tree := (.leaf
    [o23x3051,o23x3723,o23x3017,o23x3197,o23x3042,o23x3824,o23x3766,o23x3034])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0082 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0083 : Tree := (.leaf
    [o23x3468,o23x3051,o23x3512,o23x3751,o23x3370])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0084 : Tree := (.split [o23x3001, o23x2950, o23x3780,
    o23x3553, o23x3571,
   o23x3796, o23x3014, o23x3481, o23x3813, o23x3846, o23x3874, o23x3883, o23x3291, o23x3842]
    q23x3f4_part_0080 q23x3f4_part_0081 q23x3f4_part_0082 q23x3f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0085 : Tree := (.leaf [o23x3166, o23x3759,
   o23x3053, o23x3042, o23x3846, o23x3874, o23x3034])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0086 : Tree := (.leaf [o23x3035,o23x3759,o23x3075])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0087 : Tree := (.leaf [o23x3468,o23x3818,o23x3370])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0088 : Tree := (.leaf [o23x3468,o23x3759])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0089 : Tree := (.split [o23x3001, o23x2950, o23x3051,
    o23x3723, o23x3780, o23x3571, o23x3796, o23x3014,
   o23x3017, o23x3751, o23x3833, o23x3813, o23x3824, o23x3766] q23x3f4_part_0085 q23x3f4_part_0086
    q23x3f4_part_0087 q23x3f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0090 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0091 : Tree := (.leaf [o23x3813])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0092 : Tree := (.leaf [o23x3814])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0093 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0094 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0095 : Tree := (.split [o23x3001, o23x2950, o23x3468,
    o23x3295, o23x3051, o23x3780, o23x3818, o23x3433,
   o23x3512, o23x3796, o23x3111, o23x3481, o23x3370] q23x3f4_part_0091 q23x3f4_part_0092
    q23x3f4_part_0093 q23x3f4_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0096 : Tree := (.split [o23x3049, o23x3063, o23x3702,
    o23x3590, o23x3892, o23x3513, o23x3438, o23x3758,
   o23x3514, o23x3708, o23x3492, o23x3277, o23x3344, o23x3710, o23x3306, o23x3418, o23x3799,
   o23x3879, o23x3893, o23x3890, o23x3894, o23x3821, o23x3895, o23x3785, o23x3786, o23x3862,
   o23x3878, o23x3521, o23x3735, o23x3864, o23x3805, o23x3404, o23x3847, o23x3790, o23x3812,
   o23x3791, o23x3792, o23x3896] q23x3f4_part_0084 q23x3f4_part_0089 q23x3f4_part_0090
    q23x3f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0097 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0098 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0099 : Tree := (.split [o23x3733, o23x3522, o23x3469,
    o23x3426, o23x3337, o23x3853, o23x3477, o23x3511,
   o23x3276, o23x3554, o23x3478, o23x3515, o23x3457, o23x3496, o23x3278, o23x3750, o23x3884,
   o23x3081, o23x3825, o23x3800, o23x3616, o23x3461, o23x3885, o23x3509, o23x3843, o23x3829,
   o23x3886, o23x3314, o23x3845, o23x3516, o23x3887, o23x3455, o23x3777, o23x3763, o23x3435,
   o23x3811, o23x3410, o23x3888, o23x3757] q23x3f4_part_0079 q23x3f4_part_0096 q23x3f4_part_0097
    q23x3f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x3f4_part_0100 : Tree := (.split [] q23x3f4_part_0040 q23x3f4_part_0069
    q23x3f4_part_0070 q23x3f4_part_0099)

/-- Generated certificate tree. -/
noncomputable def q23x3f4 : Tree := q23x3f4_part_0100
theorem okq23x3f4 : (covered 23 dirs23 (1, 2, 4) (0, 0, 1) (1, 1, 0) q23x3f4 |||
  (sunMask% [
      "208z14/1z17/40040000002z94/8z14/1z27/200000008z32/1z396/248008000004900009801z",
      "10/4z10/1002z23/6400000000048000088z188/24z15/98z12/6z10/1z386/2z277/101az23/3",
      "4z17/142z22/1az42/142z14/10012z13/9z34/4z23/1az42/142z67/4z68/4z44/az14/2z204/",
      "8z231/8z283/48z16/2z93/280002z84/40000004z1170/4z18/6z92/2z60/2902480024z24/40",
      "00800000100200000002z16/8z138/8z305/88z199/402z256/1z68/1z620/142z141/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
