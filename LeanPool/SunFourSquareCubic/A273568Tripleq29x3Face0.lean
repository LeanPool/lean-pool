/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x3f0` for the tripleq29x3face0 case. -/
noncomputable def q29x3f0_part_0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0002 : Tree := (.leaf
    [o29x3828,o29x3829,o29x3830,o29x3831,o29x3832,o29x3833,o29x3834])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0003 : Tree := (.leaf
    [o29x3835,o29x3829,o29x3830,o29x3831,o29x3836,o29x3837,o29x3838,o29x3839,o29x3834])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0004 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0005 : Tree := (.split [o29x3811, o29x3812, o29x3813,
   o29x3814, o29x3815, o29x3816, o29x3817, o29x3818, o29x3819, o29x3820, o29x3821, o29x3822,
   o29x3823, o29x3824, o29x3825, o29x3826, o29x3827] q29x3f0_part_0001 q29x3f0_part_0002
    q29x3f0_part_0003 q29x3f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0006 : Tree := (.leaf [o29x3811,
   o29x3812, o29x3814, o29x3831])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0007 : Tree := (.leaf
    [o29x3811,o29x3852,o29x3853,o29x3854,o29x3855,o29x3856,o29x3857])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0008 : Tree := (.leaf [o29x3853, o29x3858, o29x3831,
    o29x3854, o29x3821, o29x3859, o29x3860, o29x3861,
   o29x3862, o29x3863, o29x3857])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0009 : Tree := (.leaf
    [o29x3811,o29x3864,o29x3855,o29x3856,o29x3865])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0010 : Tree := (.split [o29x3828, o29x3835, o29x3829,
    o29x3813, o29x3830, o29x3840, o29x3815, o29x3841,
   o29x3842, o29x3843, o29x3832, o29x3844, o29x3836, o29x3817, o29x3818, o29x3845, o29x3846,
   o29x3834, o29x3847, o29x3848, o29x3849, o29x3850, o29x3851, o29x3825] q29x3f0_part_0006
    q29x3f0_part_0007 q29x3f0_part_0008 q29x3f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0011 : Tree := (.leaf [o29x3872, o29x3813, o29x3873,
    o29x3820, o29x3839, o29x3874, o29x3863])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0012 : Tree := (.leaf [o29x3853, o29x3841, o29x3875,
    o29x3832, o29x3846, o29x3859, o29x3861, o29x3848,
   o29x3876, o29x3863, o29x3826])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0013 : Tree := (.leaf
    [o29x3872,o29x3873,o29x3846,o29x3839,o29x3874,o29x3877,o29x3863])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0014 : Tree := (.leaf
    [o29x3811,o29x3813,o29x3832,o29x3876,o29x3826])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0015 : Tree := (.split [o29x3864, o29x3835, o29x3829,
    o29x3830, o29x3840, o29x3814, o29x3815, o29x3843,
   o29x3831, o29x3816, o29x3836, o29x3866, o29x3818, o29x3867, o29x3845, o29x3821, o29x3822,
   o29x3824, o29x3868, o29x3834, o29x3869, o29x3870, o29x3847, o29x3850, o29x3871, o29x3827]
    q29x3f0_part_0011 q29x3f0_part_0012 q29x3f0_part_0013 q29x3f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0016 : Tree := (.leaf [o29x3884, o29x3814, o29x3885,
    o29x3886])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0017 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0018 : Tree := (.leaf [o29x3830,o29x3814,o29x3815,o29x3845])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0019 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0020 : Tree := (.split [o29x3811, o29x3812, o29x3828,
    o29x3813, o29x3878, o29x3832, o29x3833, o29x3817,
   o29x3879, o29x3880, o29x3881, o29x3849, o29x3882, o29x3883, o29x3825, o29x3865, o29x3827]
    q29x3f0_part_0016 q29x3f0_part_0017 q29x3f0_part_0018 q29x3f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0021 : Tree := (.split [o29x3760,
   o29x3761, o29x3762, o29x3763, o29x3764, o29x3765, o29x3766, o29x3767, o29x3768, o29x3769,
   o29x3770, o29x3771, o29x3772, o29x3773, o29x3774, o29x3775, o29x3776, o29x3777, o29x3778,
   o29x3779, o29x3780, o29x3781, o29x3782, o29x3783, o29x3784, o29x3785, o29x3786, o29x3787,
   o29x3788, o29x3789, o29x3790, o29x3791, o29x3792, o29x3793, o29x3794, o29x3795, o29x3796,
   o29x3797, o29x3798, o29x3799, o29x3800, o29x3801, o29x3802, o29x3803, o29x3804, o29x3805,
   o29x3806, o29x3807, o29x3808, o29x3809, o29x3810] q29x3f0_part_0005 q29x3f0_part_0010
    q29x3f0_part_0015 q29x3f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0022 : Tree := (.leaf [o29x3852, o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0023 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0024 : Tree := (.leaf
    [o29x3852,o29x3912,o29x3913,o29x3797,o29x3862,o29x3914])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0025 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0026 : Tree := (.split [o29x3760, o29x3828, o29x3813,
   o29x3815, o29x3909, o29x3776, o29x3777, o29x3782, o29x3846, o29x3880, o29x3839, o29x3910,
   o29x3860, o29x3825, o29x3911] q29x3f0_part_0022 q29x3f0_part_0023 q29x3f0_part_0024
    q29x3f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0027 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0028 : Tree := (.leaf [o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0030 : Tree := (.leaf [o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0031 : Tree := (.leaf [o29x3909,o29x3825])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0032 : Tree := (.split [o29x3915, o29x3916, o29x3852,
    o29x3815, o29x3777, o29x3912, o29x3846, o29x3917,
   o29x3913] q29x3f0_part_0028 q29x3f0_part_0029 q29x3f0_part_0030 q29x3f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0033 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0034 : Tree := (.split [o29x3887, o29x3888, o29x3835,
    o29x3829, o29x3830, o29x3853, o29x3884, o29x3762,
   o29x3763, o29x3764, o29x3840, o29x3767, o29x3841, o29x3889, o29x3875, o29x3890, o29x3769,
   o29x3832, o29x3844, o29x3770, o29x3836, o29x3771, o29x3854, o29x3778, o29x3891, o29x3892,
   o29x3779, o29x3845, o29x3893, o29x3859, o29x3894, o29x3895, o29x3896, o29x3791, o29x3834,
   o29x3897, o29x3792, o29x3898, o29x3795, o29x3798, o29x3847, o29x3861, o29x3848, o29x3801,
   o29x3899, o29x3850, o29x3900, o29x3901, o29x3902, o29x3903, o29x3851, o29x3904, o29x3857,
   o29x3905, o29x3807, o29x3906, o29x3907, o29x3908] q29x3f0_part_0026 q29x3f0_part_0027
    q29x3f0_part_0032 q29x3f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0035 : Tree := (.leaf [o29x3872, o29x3873,
   o29x3931, o29x3773, o29x3784, o29x3932, o29x3794])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0036 : Tree := (.leaf
    [o29x3873,o29x3875,o29x3784,o29x3794,o29x3876,o29x3933,o29x3934])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0037 : Tree := (.leaf
    [o29x3872,o29x3873,o29x3935,o29x3931,o29x3823,o29x3933])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0038 : Tree := (.leaf
    [o29x3873,o29x3875,o29x3832,o29x3773,o29x3784,o29x3932,o29x3794,o29x3876,o29x3807])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0039 : Tree := (.split [o29x3852,
   o29x3853, o29x3762, o29x3924, o29x3925, o29x3831, o29x3867, o29x3912, o29x3783, o29x3787,
   o29x3824, o29x3926, o29x3791, o29x3795, o29x3927, o29x3870, o29x3798, o29x3799, o29x3800,
   o29x3801, o29x3877, o29x3863, o29x3928, o29x3929, o29x3930] q29x3f0_part_0035 q29x3f0_part_0036
    q29x3f0_part_0037 q29x3f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0040 : Tree := (.leaf [o29x3935, o29x3870])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0041 : Tree := (.leaf [o29x3915,o29x3916])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0042 : Tree := (.leaf
    [o29x3916,o29x3873,o29x3937,o29x3938,o29x3939,o29x3929])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0043 : Tree := (.leaf [o29x3940,o29x3807])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0044 : Tree := (.split [o29x3887, o29x3852, o29x3853,
    o29x3762, o29x3875, o29x3925, o29x3832, o29x3771,
   o29x3867, o29x3912, o29x3854, o29x3787, o29x3894, o29x3936, o29x3795, o29x3913, o29x3798,
   o29x3849, o29x3863, o29x3904, o29x3933, o29x3914, o29x3934] q29x3f0_part_0040 q29x3f0_part_0041
    q29x3f0_part_0042 q29x3f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0045 : Tree := (.leaf [o29x3945, o29x3946])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0046 : Tree := (.leaf
    [o29x3887,o29x3916,o29x3938,o29x3875,o29x3771,o29x3854,o29x3798])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0047 : Tree := (.leaf
    [o29x3945,o29x3887,o29x3947,o29x3938,o29x3946])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0048 : Tree := (.leaf
    [o29x3887,o29x3875,o29x3771,o29x3854,o29x3894,o29x3795,o29x3798])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0049 : Tree := (.split [o29x3941, o29x3888, o29x3852,
    o29x3853, o29x3873, o29x3942, o29x3935, o29x3925,
   o29x3831, o29x3943, o29x3867, o29x3912, o29x3787, o29x3824, o29x3939, o29x3926, o29x3927,
   o29x3913, o29x3870, o29x3877, o29x3876, o29x3944, o29x3863, o29x3928, o29x3933, o29x3929]
    q29x3f0_part_0045 q29x3f0_part_0046 q29x3f0_part_0047 q29x3f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0050 : Tree := (.leaf [o29x3925, o29x3831, o29x3817,
    o29x3867, o29x3912, o29x3948,
   o29x3926, o29x3789, o29x3870, o29x3799, o29x3800, o29x3908])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0051 : Tree := (.leaf [o29x3887, o29x3909, o29x3842,
    o29x3925, o29x3787, o29x3936, o29x3913, o29x3856,
   o29x3933, o29x3914])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0052 : Tree := (.leaf
    [o29x3887,o29x3924,o29x3925,o29x3913,o29x3870,o29x3799,o29x3933])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0053 : Tree := (.leaf
    [o29x3887,o29x3828,o29x3813,o29x3909,o29x3842,o29x3800,o29x3825,o29x3907])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0054 : Tree := (.split [o29x3852, o29x3853, o29x3762,
    o29x3875, o29x3832, o29x3854, o29x3783, o29x3784,
   o29x3894, o29x3791, o29x3795, o29x3798, o29x3848, o29x3801, o29x3849, o29x3863, o29x3904,
   o29x3934, o29x3807] q29x3f0_part_0050 q29x3f0_part_0051 q29x3f0_part_0052 q29x3f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0055 : Tree := (.split [o29x3760, o29x3835, o29x3829,
    o29x3830, o29x3918, o29x3840, o29x3765, o29x3815,
   o29x3767, o29x3858, o29x3889, o29x3843, o29x3769, o29x3844, o29x3770, o29x3836, o29x3818,
   o29x3774, o29x3776, o29x3777, o29x3778, o29x3779, o29x3780, o29x3845, o29x3919, o29x3782,
   o29x3785, o29x3846, o29x3920, o29x3822, o29x3859, o29x3921, o29x3839, o29x3868, o29x3922,
   o29x3834, o29x3792, o29x3898, o29x3793, o29x3797, o29x3847, o29x3861, o29x3899, o29x3862,
   o29x3923, o29x3850, o29x3901, o29x3805, o29x3851, o29x3857, o29x3809] q29x3f0_part_0039
    q29x3f0_part_0044 q29x3f0_part_0049 q29x3f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0056 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0057 : Tree := (.split [o29x3709, o29x3710, o29x3711,
    o29x3712, o29x3713, o29x3714, o29x3715, o29x3716,
   o29x3717, o29x3718, o29x3719, o29x3720, o29x3721, o29x3722, o29x3723, o29x3724, o29x3725,
   o29x3726, o29x3727, o29x3728, o29x3729, o29x3730, o29x3731, o29x3732, o29x3733, o29x3734,
   o29x3735, o29x3736, o29x3737, o29x3738, o29x3739, o29x3740, o29x3741, o29x3742, o29x3743,
   o29x3744, o29x3745, o29x3746, o29x3747, o29x3748, o29x3749, o29x3750, o29x3751, o29x3752,
   o29x3753, o29x3754, o29x3755, o29x3756, o29x3757, o29x3758, o29x3759] q29x3f0_part_0021
    q29x3f0_part_0034 q29x3f0_part_0055 q29x3f0_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0058 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0059 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0060 : Tree := (.leaf [o29x4016])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0061 : Tree := (.leaf [o29x3947,o29x3843])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0062 : Tree := (.leaf [o29x3947,o29x3843])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0063 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0064 : Tree := (.split [o29x3830, o29x4003, o29x4004,
    o29x3935, o29x4005, o29x4006, o29x4007, o29x4008,
   o29x4009, o29x4010, o29x4011, o29x4012, o29x3797, o29x4013, o29x3740, o29x4014, o29x4015]
    q29x3f0_part_0060 q29x3f0_part_0061 q29x3f0_part_0062 q29x3f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0065 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0066 : Tree := (.split [o29x3977, o29x3945, o29x3864,
    o29x3978, o29x3763,
   o29x3814, o29x3942, o29x3979, o29x3980, o29x3981, o29x3982, o29x3889, o29x3983, o29x3866,
   o29x3984, o29x3985, o29x3986, o29x3987, o29x3988, o29x3989, o29x3990, o29x3991, o29x3992,
   o29x3821, o29x3993, o29x3994, o29x3995, o29x3868, o29x3996, o29x3737, o29x3997, o29x3998,
   o29x3999, o29x4000, o29x4001, o29x3800, o29x3801, o29x4002] q29x3f0_part_0058 q29x3f0_part_0059
    q29x3f0_part_0064 q29x3f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0067 : Tree := (.leaf [o29x4011])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0069 : Tree := (.leaf [o29x4011])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0071 : Tree := (.split [o29x4030, o29x3864,
   o29x3888, o29x3814, o29x4031, o29x3997, o29x3800, o29x3801, o29x4032, o29x3745] q29x3f0_part_0067
    q29x3f0_part_0068 q29x3f0_part_0069 q29x3f0_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0072 : Tree := (.leaf [o29x3947, o29x3931])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0073 : Tree := (.leaf [o29x3947,o29x3938])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0074 : Tree := (.leaf [o29x3947,o29x3938,o29x3931])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0075 : Tree := (.leaf [o29x3938,o29x3931,o29x3800])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0076 : Tree := (.split [o29x3760, o29x4030, o29x4033,
    o29x3888, o29x3852, o29x3836, o29x3725, o29x3933,
   o29x3946] q29x3f0_part_0072 q29x3f0_part_0073 q29x3f0_part_0074 q29x3f0_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0077 : Tree := (.leaf [o29x3814, o29x4005])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0078 : Tree := (.leaf [o29x4033,o29x4038])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0079 : Tree := (.leaf [o29x4005,o29x4038])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0080 : Tree := (.leaf [o29x3760,o29x4030,o29x3931,o29x4032])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0081 : Tree := (.split [o29x3947, o29x4034, o29x3888,
    o29x3852, o29x3836, o29x4035, o29x4036, o29x3997,
   o29x4013, o29x4037, o29x3946] q29x3f0_part_0077 q29x3f0_part_0078 q29x3f0_part_0079
    q29x3f0_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0082 : Tree := (.leaf [o29x3864, o29x3821])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0083 : Tree := (.leaf [o29x3852,o29x3933])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0084 : Tree := (.leaf [o29x3852,o29x3933])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0085 : Tree := (.leaf [o29x3864,o29x3821])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0086 : Tree := (.split [o29x3760, o29x4030, o29x4033,
    o29x3931, o29x3836, o29x3774, o29x3725, o29x3800,
   o29x3801, o29x3745, o29x3946] q29x3f0_part_0082 q29x3f0_part_0083 q29x3f0_part_0084
    q29x3f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0087 : Tree := (.split [o29x3945, o29x4017, o29x4018,
    o29x3978, o29x3835, o29x3830, o29x3918, o29x3873,
   o29x3712, o29x3942, o29x3767, o29x3714, o29x3935, o29x3843, o29x3769, o29x3925, o29x3717,
   o29x3770, o29x3776, o29x3777, o29x3984, o29x3718, o29x3912, o29x3778, o29x3891, o29x3779,
   o29x3780, o29x3723, o29x4019, o29x3782, o29x4020, o29x3988, o29x4010, o29x3785, o29x3991,
   o29x3994, o29x4021, o29x3868, o29x4022, o29x3788, o29x3926, o29x3737, o29x4023, o29x3738,
   o29x3793, o29x3913, o29x3797, o29x4024, o29x3740, o29x4025, o29x4026, o29x3877, o29x3850,
   o29x4027, o29x3863, o29x3901, o29x4028, o29x4029, o29x4002] q29x3f0_part_0071 q29x3f0_part_0076
    q29x3f0_part_0081 q29x3f0_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0088 : Tree := (.leaf [o29x4052, o29x3982])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0089 : Tree := (.leaf [o29x4052,o29x4053])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0090 : Tree := (.leaf [o29x4052,o29x4053])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0091 : Tree := (.leaf [o29x4052])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0092 : Tree := (.split [o29x3864, o29x3888, o29x3814,
    o29x3979, o29x4050, o29x4051, o29x3821, o29x3996,
   o29x3998] q29x3f0_part_0088 q29x3f0_part_0089 q29x3f0_part_0090 q29x3f0_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0093 : Tree := (.leaf [o29x3864, o29x3990])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0094 : Tree := (.leaf [o29x3714,o29x3836,o29x3723,o29x4036])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0095 : Tree := (.leaf [o29x3836,o29x4036,o29x4054,o29x4055])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0096 : Tree := (.leaf [o29x3864,o29x4036])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0097 : Tree := (.split [o29x4034, o29x3888, o29x3814,
    o29x4020, o29x4038, o29x3788, o29x4025, o29x4026,
   o29x3747, o29x4029] q29x3f0_part_0093 q29x3f0_part_0094 q29x3f0_part_0095 q29x3f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0099 : Tree := (.leaf [o29x3788])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0101 : Tree := (.leaf [o29x3788])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0102 : Tree := (.split [o29x3864, o29x3888, o29x4052,
    o29x3814, o29x4050, o29x4051, o29x4053, o29x3998,
   o29x4029, o29x4055] q29x3f0_part_0098 q29x3f0_part_0099 q29x3f0_part_0100 q29x3f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0103 : Tree := (.leaf [o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0104 : Tree := (.leaf [o29x4025])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0105 : Tree := (.leaf [o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0106 : Tree := (.leaf [o29x4030])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0107 : Tree := (.split [o29x3864, o29x3888, o29x3814,
    o29x4050, o29x4053, o29x4020, o29x3990, o29x3821,
   o29x3788] q29x3f0_part_0103 q29x3f0_part_0104 q29x3f0_part_0105 q29x3f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0108 : Tree := (.split [o29x3945, o29x3947, o29x4017,
    o29x4018, o29x3978, o29x4039, o29x4040, o29x3830,
   o29x3763, o29x3873, o29x4003, o29x3712, o29x3942, o29x3767, o29x3935, o29x4005, o29x3843,
   o29x4006, o29x3769, o29x4041, o29x4042, o29x3717, o29x3866, o29x4043, o29x3776, o29x3777,
   o29x3912, o29x3891, o29x3986, o29x3779, o29x3782, o29x3988, o29x4010, o29x4011, o29x4012,
   o29x3868, o29x4044, o29x4022, o29x4045, o29x3797, o29x3997, o29x4046, o29x4013, o29x4000,
   o29x3740, o29x3745, o29x4047, o29x4027, o29x3863, o29x4048, o29x3901, o29x4049, o29x4002]
    q29x3f0_part_0092 q29x3f0_part_0097 q29x3f0_part_0102 q29x3f0_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0109 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0110 : Tree := (.leaf [o29x3945, o29x4048, o29x4002])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0111 : Tree := (.leaf
    [o29x3761,o29x3836,o29x3774,o29x3725,o29x4048])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0112 : Tree := (.leaf [o29x3945,o29x3774,o29x3725,o29x4048])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0113 : Tree := (.leaf
    [o29x3761,o29x3836,o29x3774,o29x3725,o29x3794])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0114 : Tree := (.split [o29x3709, o29x3835, o29x3873,
    o29x3712, o29x3767, o29x3770, o29x3773, o29x3984,
   o29x3778, o29x3991, o29x3791, o29x4023, o29x3877, o29x3850, o29x3863, o29x4028, o29x3755,
   o29x3810] q29x3f0_part_0110 q29x3f0_part_0111 q29x3f0_part_0112 q29x3f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0115 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0116 : Tree := (.leaf [o29x3712,o29x3773,o29x4064,o29x3997])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0117 : Tree := (.leaf
    [o29x3888,o29x3712,o29x3935,o29x3997,o29x4029])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0118 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0119 : Tree := (.split [o29x3945, o29x3835, o29x3873,
    o29x3942, o29x3843, o29x4041, o29x4050, o29x3984,
   o29x4063, o29x4023, o29x3863, o29x4048, o29x4002] q29x3f0_part_0115 q29x3f0_part_0116
    q29x3f0_part_0117 q29x3f0_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0120 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0121 : Tree := (.split [o29x3760, o29x4030, o29x4018,
    o29x3864, o29x3978, o29x3830, o29x3763, o29x3764,
   o29x3814, o29x4031, o29x3714, o29x3931, o29x3769, o29x3717, o29x3866, o29x3776, o29x3777,
   o29x3782, o29x3987, o29x3988, o29x4056, o29x3785, o29x3821, o29x3726, o29x3823, o29x3868,
   o29x4022, o29x3788, o29x3932, o29x3874, o29x4057, o29x3737, o29x3793, o29x4058, o29x3797,
   o29x4059, o29x3740, o29x3800, o29x3801, o29x3745, o29x3746, o29x3804, o29x4060, o29x4061,
   o29x3753, o29x4062] q29x3f0_part_0109 q29x3f0_part_0114 q29x3f0_part_0119 q29x3f0_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0122 : Tree := (.split [o29x3872, o29x3949, o29x3950,
    o29x3829, o29x3840, o29x3924, o29x3765, o29x3766,
   o29x3815, o29x3951, o29x3715, o29x3831, o29x3716, o29x3952, o29x3818, o29x3943, o29x3867,
   o29x3953, o29x3954, o29x3819, o29x3955, o29x3956, o29x3957, o29x3822, o29x3787, o29x3824,
   o29x3729, o29x3958, o29x3959, o29x3960, o29x3961, o29x3962, o29x3963, o29x3896, o29x3733,
   o29x3734, o29x3839, o29x3964, o29x3965, o29x3966, o29x3967, o29x3968, o29x3969, o29x3922,
   o29x3792, o29x3970, o29x3795, o29x3927, o29x3971, o29x3870, o29x3799, o29x3972, o29x3741,
   o29x3973, o29x3742, o29x3944, o29x3871, o29x3974, o29x3805, o29x3751, o29x3929, o29x3975,
   o29x3976, o29x3754, o29x3809] q29x3f0_part_0066 q29x3f0_part_0087 q29x3f0_part_0108
    q29x3f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0123 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0124 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0125 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0126 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0127 : Tree := (.split [o29x3811, o29x3709, o29x3761,
    o29x3884, o29x3762, o29x3763, o29x3712, o29x3885,
   o29x3951, o29x3771, o29x3837, o29x3773, o29x3954, o29x3722, o29x3820, o29x3723, o29x3955,
   o29x3783, o29x4065, o29x3784, o29x3886, o29x3821, o29x3787, o29x3921, o29x4066, o29x4067,
   o29x4068, o29x4069, o29x4070, o29x4071, o29x4072, o29x3748, o29x4073, o29x4074, o29x4075,
   o29x4076, o29x4077, o29x4078, o29x4079, o29x3865, o29x4080, o29x4081, o29x3807, o29x3826,
   o29x3808, o29x4082, o29x3930, o29x3827] q29x3f0_part_0123 q29x3f0_part_0124 q29x3f0_part_0125
    q29x3f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x3f0_part_0128 : Tree := (.split [] q29x3f0_part_0000 q29x3f0_part_0057
    q29x3f0_part_0122 q29x3f0_part_0127)

/-- Generated certificate tree. -/
noncomputable def q29x3f0 : Tree := q29x3f0_part_0128
theorem okq29x3f0 : (covered 29 dirs29 (1, 2, 4) (1, 0, 0) (0, 1, 1) q29x3f0 |||
  (sunMask% [
      "200000018z99/8z42/824z62/14z732/48z106/1z136/2z367/402z216/41z64/2z93/28000001",
      "z297/2z293/114z37/68z19/8z88/2z16/8z261/48z44/8z179/104z71/6z102/8z40/41z174/2",
      "z533/1z87/3086z13/4008002z13/8z89/4z262/6z57/40020004z166/4z981/21z26/88z108/8",
      "028z274/1z227/2z10/20az59/200000001z34/8z89/800900880240ez11/6z43/100800000000",
      "8z44/1z62/2z580/31004000000018801z22/440181006z15/8z52/2z40/200200000004z33/10",
      "000008z441/20202z213/80010000008z148/2z615/84004z22/6002z13/8000002z94/8400000",
      "108002z259/az57/c0008z29/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
