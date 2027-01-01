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


/-- Subdivision tree `q19x4f1` for the tripleq19x4face1 case. -/
noncomputable def q19x4f1_part_0000 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0001 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0002 : Tree := (.leaf [o19x3676,o19x3824])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0003 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0004 : Tree := (.leaf [o19x3825,o19x3826,o19x3827,o19x3824])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0005 : Tree := (.split [o19x3812, o19x3813, o19x3814,
    o19x3815, o19x3816, o19x3817, o19x3818, o19x3819, o19x3820,
   o19x3821, o19x3822, o19x3823] q19x4f1_part_0001 q19x4f1_part_0002 q19x4f1_part_0003
    q19x4f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0006 : Tree := (.leaf [o19x3812, o19x3813, o19x3821])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0007 : Tree := (.leaf [o19x3812,o19x3841,o19x3654])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0008 : Tree := (.leaf [o19x3812,o19x3651,o19x3841])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0009 : Tree := (.leaf
    [o19x3826,o19x3698,o19x3663,o19x3842,o19x3843,o19x3844])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0010 : Tree := (.split [o19x3676, o19x3828, o19x3829,
    o19x3830, o19x3678, o19x3817, o19x3818, o19x3831,
   o19x3832, o19x3833, o19x3827, o19x3834, o19x3835, o19x3836, o19x3824, o19x3837, o19x3838,
   o19x3820, o19x3839, o19x3840] q19x4f1_part_0006 q19x4f1_part_0007 q19x4f1_part_0008
    q19x4f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0011 : Tree := (.leaf [o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0012 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0013 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0014 : Tree := (.leaf [o19x3817,o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0015 : Tree := (.split [o19x3812, o19x3813, o19x3676,
    o19x3816, o19x3678, o19x3818, o19x3845, o19x3824,
   o19x3820, o19x3821, o19x3846] q19x4f1_part_0011 q19x4f1_part_0012 q19x4f1_part_0013
    q19x4f1_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0016 : Tree := (.leaf [o19x3813, o19x3825, o19x3826,
    o19x3850,
   o19x3821])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0017 : Tree := (.leaf
    [o19x3826,o19x3835,o19x3851,o19x3852,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0018 : Tree := (.leaf [o19x3812,o19x3813,o19x3839,o19x3821])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0019 : Tree := (.leaf [o19x3826,o19x3853,o19x3854,o19x3855])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0020 : Tree := (.split [o19x3828, o19x3829, o19x3814,
    o19x3815, o19x3663, o19x3817, o19x3831, o19x3832,
   o19x3833, o19x3827, o19x3834, o19x3824, o19x3848, o19x3843, o19x3844, o19x3849, o19x3837,
   o19x3838, o19x3820, o19x3846, o19x3823] q19x4f1_part_0016 q19x4f1_part_0017 q19x4f1_part_0018
    q19x4f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0021 : Tree := (.split [o19x3791, o19x3792, o19x3793,
    o19x3794,
   o19x3795, o19x3796, o19x3797, o19x3798, o19x3799, o19x3800, o19x3801, o19x3802, o19x3803,
   o19x3804, o19x3805, o19x3806, o19x3807, o19x3808, o19x3809, o19x3810, o19x3811] q19x4f1_part_0005
    q19x4f1_part_0010 q19x4f1_part_0015 q19x4f1_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0023 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0024 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0025 : Tree := (.leaf [o19x3663])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0026 : Tree := (.split [o19x3791, o19x3676, o19x3792,
    o19x3867,
   o19x3802, o19x3806] q19x4f1_part_0022 q19x4f1_part_0023 q19x4f1_part_0024 q19x4f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0027 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0028 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0029 : Tree := (.leaf
    [o19x3621,o19x3868,o19x3569,o19x3867,o19x3806])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0030 : Tree := (.split [o19x3856, o19x3594, o19x3828,
    o19x3829, o19x3826, o19x3857, o19x3858, o19x3795,
   o19x3678, o19x3625, o19x3859, o19x3860, o19x3832, o19x3841, o19x3827, o19x3835, o19x3836,
   o19x3861, o19x3824, o19x3862, o19x3844, o19x3863, o19x3656, o19x3864, o19x3852, o19x3865,
   o19x3839, o19x3809, o19x3705, o19x3866] q19x4f1_part_0026 q19x4f1_part_0027 q19x4f1_part_0028
    q19x4f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0031 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0032 : Tree := (.leaf [o19x3810, o19x3855,
   o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0033 : Tree := (.leaf [o19x3621,o19x3747,o19x3839,o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0034 : Tree := (.leaf [o19x3836,o19x3839,o19x3809,o19x3810])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0035 : Tree := (.leaf [o19x3621,o19x3874,o19x3595,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0036 : Tree := (.split [o19x3853, o19x3854, o19x3849]
    q19x4f1_part_0032 q19x4f1_part_0033 q19x4f1_part_0034 q19x4f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0037 : Tree := (.leaf
    [o19x3621,o19x3747,o19x3594,o19x3854,o19x3839,o19x3809])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0038 : Tree := (.leaf [o19x3818, o19x3853,
   o19x3876, o19x3617, o19x3810])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0039 : Tree := (.leaf
    [o19x3747,o19x3594,o19x3678,o19x3841,o19x3853])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0040 : Tree := (.leaf
    [o19x3747,o19x3676,o19x3830,o19x3698,o19x3678,o19x3841,o19x3656,o19x3810])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0041 : Tree := (.leaf [o19x3621,o19x3747,o19x3854])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0042 : Tree := (.split [o19x3836, o19x3654, o19x3630,
    o19x3839, o19x3809, o19x3875] q19x4f1_part_0038 q19x4f1_part_0039 q19x4f1_part_0040
    q19x4f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0043 : Tree := (.leaf [o19x3874])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0044 : Tree := (.leaf [o19x3874])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0045 : Tree := (.leaf [o19x3594])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0046 : Tree := (.leaf [o19x3874])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0047 : Tree := (.split
    [o19x3621,o19x3747,o19x3854,o19x3839,o19x3534] q19x4f1_part_0043 q19x4f1_part_0044
    q19x4f1_part_0045 q19x4f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0048 : Tree := (.split [o19x3791, o19x3828, o19x3829,
    o19x3869, o19x3826, o19x3792, o19x3794, o19x3815,
   o19x3795, o19x3663, o19x3817, o19x3831, o19x3870, o19x3860, o19x3832, o19x3797, o19x3801,
   o19x3827, o19x3867, o19x3802, o19x3834, o19x3835, o19x3824, o19x3740, o19x3806, o19x3871,
   o19x3844, o19x3851, o19x3872, o19x3873, o19x3837, o19x3863, o19x3838, o19x3852, o19x3820,
   o19x3865, o19x3846] q19x4f1_part_0036 q19x4f1_part_0037 q19x4f1_part_0042 q19x4f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0049 : Tree := (.split [o19x3754, o19x3755, o19x3756,
    o19x3757, o19x3681, o19x3758, o19x3759, o19x3760,
   o19x3761, o19x3662, o19x3762, o19x3763, o19x3764, o19x3765, o19x3766, o19x3767, o19x3768,
   o19x3769, o19x3770, o19x3771, o19x3772, o19x3773, o19x3774, o19x3775, o19x3776, o19x3777,
   o19x3778, o19x3779, o19x3780, o19x3781, o19x3782, o19x3783, o19x3784, o19x3785, o19x3786,
   o19x3787, o19x3788, o19x3789, o19x3790] q19x4f1_part_0021 q19x4f1_part_0030 q19x4f1_part_0031
    q19x4f1_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0050 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0051 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0052 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0053 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0054 : Tree := (.split [o19x3812, o19x3754, o19x3755,
    o19x3793, o19x3814, o19x3877, o19x3816, o19x3878,
   o19x3715, o19x3845, o19x3833, o19x3798, o19x3879, o19x3799, o19x3880, o19x3881, o19x3802,
   o19x3835, o19x3806, o19x3770, o19x3882, o19x3883, o19x3884, o19x3885, o19x3773, o19x3886,
   o19x3887, o19x3781, o19x3821, o19x3809, o19x3810, o19x3888, o19x3889, o19x3786, o19x3787,
   o19x3840, o19x3890] q19x4f1_part_0050 q19x4f1_part_0051 q19x4f1_part_0052 q19x4f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0055 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0056 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0057 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0058 : Tree := (.leaf [o19x3937])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0059 : Tree := (.leaf [o19x3813,o19x3658,o19x3938])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0060 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0061 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0062 : Tree := (.split [o19x3403, o19x3792, o19x3761,
    o19x3932, o19x3933, o19x3934, o19x3935, o19x3936] q19x4f1_part_0058 q19x4f1_part_0059
    q19x4f1_part_0060 q19x4f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0063 : Tree := (.split [o19x3751, o19x3847, o19x3913,
    o19x3857, o19x3914, o19x3915, o19x3462,
   o19x3916, o19x3845, o19x3917, o19x3918, o19x3833, o19x3919, o19x3734, o19x3920, o19x3921,
   o19x3417, o19x3922, o19x3923, o19x3565, o19x3924, o19x3925, o19x3926, o19x3927, o19x3562,
   o19x3928, o19x3929, o19x3930, o19x3931] q19x4f1_part_0055 q19x4f1_part_0056 q19x4f1_part_0057
    q19x4f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0064 : Tree := (.leaf [o19x3791, o19x3847, o19x3945,
    o19x3914, o19x3917, o19x3662, o19x3879])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0065 : Tree := (.leaf [o19x3621,o19x3623,o19x3828,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0066 : Tree := (.leaf [o19x3915])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0067 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0068 : Tree := (.leaf [o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0069 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0070 : Tree := (.split [o19x3791, o19x3623, o19x3945,
    o19x3662, o19x3773, o19x3775, o19x3776, o19x3784,
   o19x3534] q19x4f1_part_0066 q19x4f1_part_0067 q19x4f1_part_0068 q19x4f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0071 : Tree := (.leaf [o19x3621,o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0072 : Tree := (.split [o19x3450, o19x3757, o19x3681,
    o19x3829, o19x3792, o19x3857, o19x3939, o19x3940,
   o19x3870, o19x3761, o19x3938, o19x3941, o19x3942, o19x3763, o19x3853, o19x3854, o19x3834,
   o19x3836, o19x3824, o19x3740, o19x3943, o19x3944, o19x3771, o19x3844, o19x3645, o19x3463,
   o19x3440] q19x4f1_part_0064 q19x4f1_part_0065 q19x4f1_part_0070 q19x4f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0073 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0074 : Tree := (.leaf [o19x3813, o19x3913, o19x3916,
   o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0075 : Tree := (.leaf
    [o19x3828,o19x3870,o19x3854,o19x3463,o19x3776])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0076 : Tree := (.leaf [o19x3813,o19x3850,o19x3916])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0077 : Tree := (.leaf
    [o19x3915,o19x3939,o19x3916,o19x3940,o19x3870,o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0078 : Tree := (.split [o19x3754, o19x3757, o19x3681,
    o19x3829, o19x3832, o19x3662, o19x3824, o19x3843,
   o19x3771, o19x3844, o19x3773, o19x3953, o19x3775] q19x4f1_part_0074 q19x4f1_part_0075
    q19x4f1_part_0076 q19x4f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0079 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0080 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0081 : Tree := (.leaf [o19x3939])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0082 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0083 : Tree := (.leaf [o19x3939])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0084 : Tree := (.split [o19x3847, o19x3757, o19x3681,
    o19x3913, o19x3857, o19x3915, o19x3462, o19x3916,
   o19x3938, o19x3917, o19x3662, o19x3927] q19x4f1_part_0080 q19x4f1_part_0081 q19x4f1_part_0082
    q19x4f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0085 : Tree := (.split [o19x3450, o19x3791, o19x3945,
    o19x3825, o19x3792, o19x3796, o19x3761, o19x3819,
   o19x3833, o19x3763, o19x3946, o19x3947, o19x3803, o19x3834, o19x3948, o19x3949, o19x3944,
   o19x3950, o19x3951, o19x3952, o19x3810] q19x4f1_part_0073 q19x4f1_part_0078 q19x4f1_part_0079
    q19x4f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0086 : Tree := (.leaf [o19x3447])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0087 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0088 : Tree := (.leaf [o19x3447])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0089 : Tree := (.leaf [o19x3447])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0090 : Tree := (.split [o19x3923, o19x3931] q19x4f1_part_0086
    q19x4f1_part_0087 q19x4f1_part_0088 q19x4f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0091 : Tree := (.leaf [o19x3621,o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0092 : Tree := (.leaf [o19x3856,o19x3939])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0093 : Tree := (.leaf [o19x3621,o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0094 : Tree := (.split [o19x3450, o19x3847, o19x3658,
    o19x3757, o19x3913, o19x3792, o19x3857, o19x3914,
   o19x3915, o19x3954, o19x3462, o19x3916, o19x3761, o19x3938, o19x3917, o19x3918, o19x3833,
   o19x3919, o19x3867, o19x3853, o19x3417, o19x3565, o19x3955, o19x3925, o19x3927, o19x3562,
   o19x3928] q19x4f1_part_0090 q19x4f1_part_0091 q19x4f1_part_0092 q19x4f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0095 : Tree := (.split [o19x3891, o19x3869, o19x3826,
    o19x3793, o19x3814, o19x3794, o19x3815, o19x3795,
   o19x3817, o19x3860, o19x3801, o19x3892, o19x3802, o19x3893, o19x3894, o19x3895, o19x3806,
   o19x3882, o19x3896, o19x3897, o19x3849, o19x3837, o19x3898, o19x3899, o19x3900, o19x3901,
   o19x3466, o19x3777, o19x3902, o19x3903, o19x3865, o19x3904, o19x3905, o19x3906, o19x3907,
   o19x3822, o19x3908, o19x3785, o19x3846, o19x3909, o19x3910, o19x3911, o19x3912, o19x3823,
   o19x3855] q19x4f1_part_0063 q19x4f1_part_0072 q19x4f1_part_0085 q19x4f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x4f1_part_0096 : Tree := (.split [] q19x4f1_part_0000 q19x4f1_part_0049
    q19x4f1_part_0054 q19x4f1_part_0095)

/-- Generated certificate tree. -/
noncomputable def q19x4f1 : Tree := q19x4f1_part_0096
theorem okq19x4f1 : (covered 19 dirs19 (2, 1, 4) (-1, 0, 0) (0, 1, 1) q19x4f1 |||
  (sunMask% [
      "1z65/4z76/440000001z248/1002z53/42z16/1z237/600000008z122/80400000000110000000",
      "4z323/4z329/4z50/4z555/12102100000004z81/12102100000004z47/1z256/3218z11/68608",
      "4000000180000002z13/8z141/2z184/2z22/880000002z38/20100000004z52/4z94/4z141/1z",
      "174/2z189/2000000002z47/1z451/2z32/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
