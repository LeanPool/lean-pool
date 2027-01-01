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


/-- Subdivision tree `q29x3f5` for the tripleq29x3face5 case. -/
noncomputable def q29x3f5_part_0000 : Tree := (.leaf [o29x3864,
    o29x3852, o29x3814, o29x3951, o29x4051])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0001 : Tree := (.leaf
    [o29x3852,o29x3814,o29x3951,o29x4036,o29x4534,o29x4152,o29x4022,o29x4026])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0002 : Tree := (.leaf
    [o29x4051,o29x4534,o29x4152,o29x4388,o29x4532])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0003 : Tree := (.leaf
    [o29x3852,o29x4036,o29x4534,o29x4152,o29x4388,o29x4026])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0004 : Tree := (.split [o29x4528, o29x4430, o29x3785,
    o29x4055] q29x3f5_part_0000 q29x3f5_part_0001 q29x3f5_part_0002 q29x3f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0005 : Tree := (.leaf [o29x3951, o29x3747, o29x4055])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0006 : Tree := (.leaf [o29x3951,o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0007 : Tree := (.leaf [o29x3951,o29x4055])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0008 : Tree := (.leaf [o29x3951,o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0009 : Tree := (.split [o29x3852, o29x3836, o29x4036,
    o29x4534, o29x4152, o29x3785, o29x3846, o29x4022,
   o29x3968] q29x3f5_part_0005 q29x3f5_part_0006 q29x3f5_part_0007 q29x3f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0010 : Tree := (.leaf [o29x3977,
   o29x4363, o29x3999])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0011 : Tree := (.leaf [o29x3852,o29x3785])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0012 : Tree := (.leaf [o29x3977,o29x4363,o29x4036])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0013 : Tree := (.leaf
    [o29x3977,o29x3941,o29x3852,o29x4142,o29x4248])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0014 : Tree := (.split [o29x4528, o29x4430, o29x4534,
    o29x4152, o29x4388, o29x4518, o29x4055] q29x3f5_part_0010 q29x3f5_part_0011 q29x3f5_part_0012
    q29x3f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0016 : Tree := (.leaf [o29x3836])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0017 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0019 : Tree := (.split [o29x3941, o29x3852, o29x4142,
    o29x4528, o29x4036, o29x4534, o29x4152, o29x4645,
   o29x4026, o29x3906] q29x3f5_part_0015 q29x3f5_part_0016 q29x3f5_part_0017 q29x3f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0020 : Tree := (.split [o29x3945, o29x4017, o29x4018,
    o29x3949, o29x3950, o29x3978, o29x4052,
    o29x3829, o29x4040, o29x3830, o29x3763, o29x3840, o29x3924, o29x4005, o29x3843, o29x4006,
    o29x3831, o29x4042, o29x3717, o29x3818, o29x3943, o29x3867, o29x3779, o29x4465, o29x4009,
    o29x3782, o29x4437, o29x3988, o29x4010, o29x3822, o29x4880, o29x3868, o29x4044, o29x4881,
    o29x4559, o29x3797, o29x4013, o29x4000, o29x3973, o29x3944, o29x4882, o29x3871, o29x4049,
    o29x4029, o29x4401] q29x3f5_part_0004 q29x3f5_part_0009 q29x3f5_part_0014 q29x3f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0023 : Tree := (.leaf [o29x4633])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0024 : Tree := (.leaf [o29x4633])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0025 : Tree := (.split [o29x4018,
   o29x3951, o29x4005, o29x4465, o29x3956, o29x3991, o29x3968, o29x3927, o29x4046, o29x3747]
    q29x3f5_part_0021 q29x3f5_part_0022 q29x3f5_part_0023 q29x3f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0026 : Tree := (.leaf [o29x3795,
   o29x3927])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0027 : Tree := (.leaf [o29x3887,o29x3927])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0028 : Tree := (.leaf [o29x4633,o29x3927])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0029 : Tree := (.leaf [o29x3887,o29x4633])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0030 : Tree := (.split [o29x4018, o29x3853, o29x3938,
    o29x3956, o29x4886, o29x3968, o29x3747] q29x3f5_part_0026 q29x3f5_part_0027 q29x3f5_part_0028
    q29x3f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0031 : Tree := (.leaf [o29x4042, o29x4645, o29x3968,
    o29x4401])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0032 : Tree := (.leaf [o29x3951,o29x3938,o29x3968,o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0033 : Tree := (.leaf [o29x4042,o29x4528,o29x4645,o29x4401])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0034 : Tree := (.leaf [o29x4645,o29x4887,o29x3914,o29x4401])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0035 : Tree := (.split [o29x4018, o29x4052, o29x4142,
    o29x4420, o29x3956, o29x3991, o29x4046, o29x4013] q29x3f5_part_0031 q29x3f5_part_0032
    q29x3f5_part_0033 q29x3f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0036 : Tree := (.leaf [o29x4018,
   o29x4052, o29x3956, o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0037 : Tree := (.leaf [o29x3915,o29x3887,o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0038 : Tree := (.leaf [o29x3915,o29x4137,o29x4052])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0039 : Tree := (.leaf [o29x3915,o29x3887,o29x4052,o29x3747])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0040 : Tree := (.split [o29x3853, o29x4142, o29x3938,
    o29x4886, o29x4887, o29x4888, o29x3914] q29x3f5_part_0036 q29x3f5_part_0037 q29x3f5_part_0038
    q29x3f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0041 : Tree := (.split [o29x3945, o29x4017, o29x3949,
    o29x3950, o29x4033, o29x3978, o29x3941, o29x3852,
   o29x3829, o29x3830, o29x3840, o29x3815, o29x3843, o29x4006, o29x3925, o29x4612, o29x3831,
   o29x4883, o29x3770, o29x3836, o29x3818, o29x3943, o29x3867, o29x3912, o29x4019, o29x3782,
   o29x3988, o29x4010, o29x4534, o29x3846, o29x3822, o29x4884, o29x3839, o29x4885, o29x4022,
   o29x4541, o29x3870, o29x3797, o29x3973, o29x3944, o29x4640, o29x3901] q29x3f5_part_0025
    q29x3f5_part_0030 q29x3f5_part_0035 q29x3f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0042 : Tree := (.leaf [o29x3840,
   o29x3782, o29x4526, o29x3868, o29x3968])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0043 : Tree := (.leaf
    [o29x4017,o29x3941,o29x3852,o29x3840,o29x3782,o29x3868,o29x3739,o29x4889])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0044 : Tree := (.leaf
    [o29x3941,o29x4141,o29x4526,o29x4587,o29x4241,o29x4536,o29x3739,o29x4548])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0045 : Tree := (.leaf
    [o29x3941,o29x4141,o29x4526,o29x3868,o29x3739,o29x3906])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0046 : Tree := (.split [o29x3830, o29x4430, o29x4550,
    o29x4551, o29x3973, o29x4518] q29x3f5_part_0042 q29x3f5_part_0043 q29x3f5_part_0044
    q29x3f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0047 : Tree := (.leaf [o29x3840])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0048 : Tree := (.leaf [o29x3840,o29x3846])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0049 : Tree := (.leaf [o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0050 : Tree := (.leaf [o29x3840,o29x4342,o29x4026])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0051 : Tree := (.split [o29x4017, o29x3941, o29x3852,
    o29x3830, o29x3782, o29x4645, o29x3868, o29x4551,
   o29x3797, o29x3739, o29x3973, o29x4889, o29x3906] q29x3f5_part_0047 q29x3f5_part_0048
    q29x3f5_part_0049 q29x3f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0052 : Tree := (.leaf [o29x4363, o29x4430, o29x4544])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0053 : Tree := (.leaf [o29x4342,o29x3973])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0054 : Tree := (.leaf [o29x4087,o29x4430,o29x3893,o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0055 : Tree := (.leaf
    [o29x4087,o29x3893,o29x4342,o29x4590,o29x4544])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0056 : Tree := (.split [o29x3941, o29x4141, o29x4549,
    o29x4215, o29x4645, o29x4526, o29x4587, o29x4550,
   o29x4551, o29x4241, o29x3739, o29x4890] q29x3f5_part_0052 q29x3f5_part_0053 q29x3f5_part_0054
    q29x3f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0057 : Tree := (.leaf [o29x4241, o29x3973])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0058 : Tree := (.leaf [o29x4017])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0059 : Tree := (.leaf [o29x4527,o29x4544])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0060 : Tree := (.leaf [o29x4527,o29x4891])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0061 : Tree := (.split [o29x3941, o29x3852, o29x4141,
    o29x4549, o29x4215, o29x4587, o29x4342, o29x4590,
   o29x4550, o29x4551, o29x3739, o29x4889, o29x4890] q29x3f5_part_0057 q29x3f5_part_0058
    q29x3f5_part_0059 q29x3f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0062 : Tree := (.split [o29x3977, o29x3945, o29x3950,
    o29x3978, o29x4273, o29x4052, o29x3829, o29x4040,
   o29x4142, o29x3924, o29x4006, o29x3818, o29x4248, o29x3943, o29x4407, o29x4486, o29x3779,
   o29x4528, o29x4009, o29x4019, o29x3988, o29x4036, o29x4010, o29x4438, o29x4534, o29x4152,
   o29x4880, o29x4044, o29x4541, o29x4224, o29x4384, o29x4013, o29x4388, o29x4447, o29x4054]
    q29x3f5_part_0046 q29x3f5_part_0051 q29x3f5_part_0056 q29x3f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0063 : Tree := (.leaf [o29x4018,
   o29x3815, o29x4042, o29x3770, o29x3836, o29x3944])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0064 : Tree := (.leaf
    [o29x3915,o29x3829,o29x3815,o29x3770,o29x3944])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0065 : Tree := (.leaf [o29x3977,o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0066 : Tree := (.leaf
    [o29x3915,o29x4141,o29x3815,o29x3770,o29x4342,o29x4551])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0067 : Tree := (.split [o29x3945, o29x3949, o29x3950,
    o29x3978, o29x4040, o29x3830, o29x3840,
   o29x4006, o29x3831, o29x3818, o29x4528, o29x4009, o29x4019, o29x3956, o29x3846, o29x4896,
   o29x4880, o29x3868, o29x3797, o29x3973, o29x4640, o29x4888, o29x4401] q29x3f5_part_0063
    q29x3f5_part_0064 q29x3f5_part_0065 q29x3f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0068 : Tree := (.leaf [o29x3831,
   o29x4009, o29x3944, o29x4888])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0069 : Tree := (.leaf
    [o29x3887,o29x3711,o29x3831,o29x3876,o29x4888])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0070 : Tree := (.leaf [o29x3831,o29x4009,o29x4342,o29x4888])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0071 : Tree := (.leaf [o29x3887,o29x4527,o29x4009,o29x3876])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0072 : Tree := (.split [o29x3915, o29x3945, o29x4137,
    o29x3949, o29x3829, o29x3830, o29x3853, o29x3840,
   o29x3815, o29x4006, o29x3770, o29x4019, o29x3846, o29x3797, o29x3900] q29x3f5_part_0068
    q29x3f5_part_0069 q29x3f5_part_0070 q29x3f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0073 : Tree := (.leaf [o29x4230,o29x3977,o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0074 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0075 : Tree := (.leaf [o29x3830,o29x3840,o29x4019])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0076 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0077 : Tree := (.leaf [o29x3830])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0078 : Tree := (.split
    [o29x4230,o29x3915,o29x4137,o29x4273,o29x4141,o29x4009,o29x4897] q29x3f5_part_0074
    q29x3f5_part_0075 q29x3f5_part_0076 q29x3f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0079 : Tree := (.split [o29x4017, o29x4033, o29x3941,
    o29x3852, o29x4052, o29x4142, o29x3925, o29x4612,
   o29x4420, o29x3772, o29x3943, o29x4676, o29x3867, o29x3912, o29x4405, o29x4892, o29x4486,
   o29x3782, o29x4893, o29x3988, o29x4656, o29x4010, o29x4534, o29x4152, o29x4645, o29x4587,
   o29x4011, o29x3917, o29x3839, o29x4894, o29x4559, o29x3739, o29x4013, o29x4447, o29x4887,
   o29x3861, o29x4026, o29x4889, o29x4481, o29x4072, o29x4895, o29x3901, o29x4600, o29x3806,
   o29x3906] q29x3f5_part_0067 q29x3f5_part_0072 q29x3f5_part_0073 q29x3f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0080 : Tree := (.split [o29x3947, o29x4034, o29x4246,
    o29x3888, o29x4039, o29x3918, o29x3873,
    o29x3765, o29x3712, o29x3942, o29x3767, o29x3935, o29x3889, o29x4642, o29x4041, o29x4531,
    o29x4864, o29x4547, o29x4865, o29x3879, o29x4053, o29x3891, o29x4370, o29x3721, o29x3845,
    o29x4035, o29x3957, o29x4866, o29x4038, o29x3786, o29x4867, o29x3881, o29x3939, o29x4868,
    o29x4539, o29x4869, o29x4870, o29x4250, o29x3913, o29x3997, o29x3998, o29x4871, o29x4025,
    o29x4252, o29x4512, o29x3850, o29x4872, o29x4037, o29x4873, o29x4529, o29x3863, o29x4028,
    o29x3851, o29x4874, o29x4875, o29x4876, o29x4877, o29x4878, o29x4572, o29x4424, o29x4879,
    o29x4002] q29x3f5_part_0020 q29x3f5_part_0041 q29x3f5_part_0062 q29x3f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0081 : Tree := (.leaf [o29x3760, o29x3919, o29x3927])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0082 : Tree := (.leaf [o29x3831,o29x3919,o29x3735,o29x3798])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0083 : Tree := (.leaf [o29x3915,o29x3831,o29x4887])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0084 : Tree := (.leaf [o29x3915,o29x3919])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0085 : Tree := (.split [o29x3945, o29x3947,
   o29x4137, o29x3949, o29x4034, o29x3950, o29x3711, o29x3873, o29x3818, o29x4436, o29x4038,
   o29x3797, o29x3741] q29x3f5_part_0081 q29x3f5_part_0082 q29x3f5_part_0083 q29x3f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0086 : Tree := (.leaf [o29x3873, o29x3735])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0087 : Tree := (.leaf [o29x3884,o29x3735])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0088 : Tree := (.leaf [o29x3947,o29x4038])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0089 : Tree := (.leaf [o29x3884,o29x4038,o29x4696])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0090 : Tree := (.split [o29x3915, o29x3709, o29x3711,
    o29x3762, o29x4633, o29x3875, o29x3920, o29x4910,
   o29x3797, o29x3899, o29x3862, o29x3745, o29x3904] q29x3f5_part_0086 q29x3f5_part_0087
    q29x3f5_part_0088 q29x3f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0091 : Tree := (.leaf [o29x3949, o29x3831, o29x4436])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0092 : Tree := (.leaf [o29x4709,o29x3949,o29x3919])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0093 : Tree := (.leaf [o29x4709,o29x3949])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0094 : Tree := (.leaf [o29x4709,o29x3919,o29x4733])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0095 : Tree := (.split [o29x3915, o29x3945, o29x3947,
    o29x4137, o29x3711, o29x4035, o29x3988, o29x4038,
   o29x3797, o29x4887] q29x3f5_part_0091 q29x3f5_part_0092 q29x3f5_part_0093 q29x3f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0096 : Tree := (.leaf [o29x3711, o29x3832])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0097 : Tree := (.leaf [o29x3711,o29x3832])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0098 : Tree := (.leaf [o29x3711,o29x3832,o29x4887])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0099 : Tree := (.leaf [o29x4739,o29x3832,o29x4153,o29x4073])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0100 : Tree := (.split [o29x3915, o29x4709, o29x3947,
    o29x4137, o29x3884, o29x3722, o29x3919, o29x4038,
   o29x3899, o29x4704, o29x4733, o29x3904] q29x3f5_part_0096 q29x3f5_part_0097 q29x3f5_part_0098
    q29x3f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0101 : Tree := (.split [o29x4017, o29x3888,
   o29x3852, o29x3835, o29x3918, o29x3937, o29x3712, o29x3815, o29x3767, o29x3889, o29x3938,
   o29x3925, o29x4883, o29x3770, o29x3943, o29x3867, o29x3776, o29x3777, o29x3718, o29x3953,
   o29x3891, o29x4905, o29x3845, o29x3723, o29x3724, o29x4893, o29x4020, o29x4886, o29x3822,
   o29x3939, o29x3921, o29x3732, o29x3917, o29x4906, o29x4022, o29x4622, o29x3913, o29x3998,
   o29x3847, o29x3973, o29x3801, o29x3877, o29x3747, o29x3748, o29x4907, o29x3863, o29x4028,
   o29x4908, o29x3928, o29x3752, o29x4909, o29x3754, o29x3755] q29x3f5_part_0085 q29x3f5_part_0090
    q29x3f5_part_0095 q29x3f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0102 : Tree := (.leaf [o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0106 : Tree := (.split [o29x3709, o29x3711, o29x3763,
   o29x3815, o29x3938, o29x3867] q29x3f5_part_0102 q29x3f5_part_0103 q29x3f5_part_0104
    q29x3f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0107 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0108 : Tree := (.leaf [o29x3709,o29x3947,o29x3763])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0109 : Tree := (.leaf [o29x3709,o29x3763,o29x3875,o29x4911])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0110 : Tree := (.leaf [o29x3947,o29x4739,o29x3724,o29x4733])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0111 : Tree := (.leaf [o29x3947,o29x3763,o29x4739])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0112 : Tree := (.split [o29x4709,o29x3938,o29x3867,o29x4038]
    q29x3f5_part_0108 q29x3f5_part_0109 q29x3f5_part_0110 q29x3f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0113 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0114 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0115 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0116 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0117 : Tree := (.split
    [o29x4230,o29x3763,o29x3938,o29x4149,o29x3795] q29x3f5_part_0113 q29x3f5_part_0114
    q29x3f5_part_0115 q29x3f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0118 : Tree := (.split [o29x3915, o29x4017, o29x4137,
    o29x3888, o29x3884, o29x3762, o29x3918, o29x4633,
   o29x3937, o29x3712, o29x3767, o29x3841, o29x3889, o29x3832, o29x3770, o29x3718, o29x4053,
   o29x3953, o29x3891, o29x4905, o29x3845, o29x3722, o29x4893, o29x4619, o29x4696, o29x3732,
   o29x3917, o29x4754, o29x4622, o29x3913, o29x3847, o29x3801, o29x3899, o29x4704, o29x3745,
   o29x4073, o29x4907, o29x4076, o29x3863, o29x3904] q29x3f5_part_0106 q29x3f5_part_0107
    q29x3f5_part_0112 q29x3f5_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0119 : Tree := (.leaf [o29x3945, o29x3949, o29x3711,
   o29x4052])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0120 : Tree := (.leaf [o29x3945,o29x4739,o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0121 : Tree := (.leaf [o29x4052,o29x4739,o29x4041])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0122 : Tree := (.leaf [o29x4052,o29x4739,o29x4704])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0123 : Tree := (.split [o29x4428, o29x3712, o29x3815,
    o29x3889, o29x4019, o29x3988, o29x4886, o29x4887,
   o29x3973, o29x4907, o29x4908, o29x4874, o29x3928] q29x3f5_part_0119 q29x3f5_part_0120
    q29x3f5_part_0121 q29x3f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0124 : Tree := (.leaf [o29x3884, o29x3724,
   o29x4887, o29x4073])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0125 : Tree := (.leaf [o29x3884,o29x3832,o29x4153,o29x4073])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0126 : Tree := (.leaf [o29x3988,o29x4153,o29x4342,o29x4874])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0127 : Tree := (.leaf
    [o29x3884,o29x3832,o29x4153,o29x4342,o29x4073])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0128 : Tree := (.split [o29x4739, o29x3712, o29x3889,
    o29x3919, o29x4886, o29x4619, o29x4749, o29x4754,
   o29x3899, o29x4704, o29x4907, o29x4028, o29x3904, o29x3928] q29x3f5_part_0124 q29x3f5_part_0125
    q29x3f5_part_0126 q29x3f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0131 : Tree := (.leaf [o29x4273])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0132 : Tree := (.leaf [o29x4153])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0133 : Tree := (.split [o29x4230, o29x4052, o29x4144,
    o29x4041, o29x3845, o29x4342, o29x3997, o29x4259,
   o29x4704, o29x4874] q29x3f5_part_0129 q29x3f5_part_0130 q29x3f5_part_0131 q29x3f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0134 : Tree := (.leaf [o29x4230, o29x3889, o29x4028,
   o29x4874, o29x3928])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0135 : Tree := (.leaf
    [o29x3712,o29x3889,o29x3820,o29x4619,o29x3899,o29x4028])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0136 : Tree := (.leaf
    [o29x4230,o29x4555,o29x4260,o29x4874,o29x3928])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0137 : Tree := (.leaf [o29x4230,o29x3845,o29x3820])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0138 : Tree := (.split [o29x4739, o29x4144, o29x4886,
    o29x4281, o29x4153, o29x4342, o29x4749, o29x4754,
   o29x4259, o29x4704, o29x4172, o29x4907, o29x3904] q29x3f5_part_0134 q29x3f5_part_0135
    q29x3f5_part_0136 q29x3f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0139 : Tree := (.split [o29x3915, o29x4709, o29x3947,
    o29x4017, o29x4137, o29x3888, o29x3918, o29x4142,
   o29x3937, o29x3942, o29x3938, o29x3925, o29x3867, o29x4654, o29x4035, o29x4893, o29x4587,
   o29x4038, o29x4687, o29x3939, o29x3921, o29x3847, o29x4912, o29x4733, o29x3877, o29x4569]
    q29x3f5_part_0123 q29x3f5_part_0128 q29x3f5_part_0133 q29x3f5_part_0138)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0141 : Tree := (.leaf [o29x3763])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0142 : Tree := (.leaf [o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0143 : Tree := (.leaf [o29x3763,o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0144 : Tree := (.split [o29x4017, o29x3884, o29x3918,
    o29x3925, o29x3832,
   o29x3867, o29x4893, o29x3899, o29x4073, o29x4907] q29x3f5_part_0140 q29x3f5_part_0141
    q29x3f5_part_0142 q29x3f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0147 : Tree := (.leaf [o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0149 : Tree := (.split [o29x4230, o29x3884, o29x3763,
    o29x4614, o29x3832, o29x4639, o29x4279, o29x3795,
   o29x3913, o29x3899] q29x3f5_part_0145 q29x3f5_part_0146 q29x3f5_part_0147 q29x3f5_part_0148)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0150 : Tree := (.leaf [o29x3884, o29x3918, o29x4893,
    o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0151 : Tree := (.leaf
    [o29x4230,o29x3884,o29x4614,o29x3832,o29x3899,o29x4073])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0152 : Tree := (.leaf [o29x4230,o29x4249,o29x3848])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0153 : Tree := (.leaf
    [o29x4230,o29x3884,o29x4614,o29x3832,o29x4249])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0154 : Tree := (.split [o29x4017, o29x3925, o29x3867,
    o29x3820, o29x4342, o29x4763, o29x4172, o29x4907] q29x3f5_part_0150 q29x3f5_part_0151
    q29x3f5_part_0152 q29x3f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0155 : Tree := (.leaf [o29x4017, o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0156 : Tree := (.leaf [o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0157 : Tree := (.leaf [o29x4017])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0158 : Tree := (.leaf [o29x4638])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0159 : Tree := (.split [o29x4230, o29x3884, o29x4145,
    o29x4614, o29x3832, o29x4279, o29x4342, o29x4249,
   o29x4179, o29x4180] q29x3f5_part_0155 q29x3f5_part_0156 q29x3f5_part_0157 q29x3f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0160 : Tree := (.split [o29x3915, o29x4709, o29x3947,
    o29x4137, o29x3888, o29x3835, o29x4633, o29x3937,
   o29x4739, o29x3841, o29x3938, o29x4149, o29x3770, o29x4654, o29x4686, o29x3845, o29x3919,
   o29x4886, o29x4153, o29x4038, o29x4687, o29x4619, o29x3939, o29x4159, o29x3964, o29x4749,
   o29x4754, o29x4250, o29x4913, o29x4025, o29x4259, o29x4912, o29x4704, o29x4177, o29x4295,
   o29x4037, o29x4569, o29x3904] q29x3f5_part_0144 q29x3f5_part_0149 q29x3f5_part_0154
    q29x3f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0161 : Tree := (.split [o29x3887, o29x3916, o29x4033,
    o29x3941, o29x3829, o29x3830, o29x3853, o29x3840,
   o29x4898, o29x4642, o29x3844, o29x3836, o29x4232, o29x4899, o29x3912, o29x4892, o29x4537,
   o29x3782, o29x4534, o29x4617, o29x3893, o29x3785, o29x3846, o29x3859, o29x3727, o29x4539,
   o29x3936, o29x4245, o29x3839, o29x4900, o29x4881, o29x4750, o29x3860, o29x3792, o29x4058,
   o29x3861, o29x4641, o29x4901, o29x3876, o29x3850, o29x3900, o29x4902, o29x4640, o29x4895,
   o29x3901, o29x3974, o29x4897, o29x3851, o29x4876, o29x4903, o29x3857, o29x3933, o29x4191,
   o29x4442, o29x4878, o29x4904, o29x3914, o29x4517, o29x4557] q29x3f5_part_0101 q29x3f5_part_0118
    q29x3f5_part_0139 q29x3f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0162 : Tree := (.leaf [o29x4430, o29x4010, o29x4384,
    o29x4536])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0163 : Tree := (.leaf [o29x4010,o29x4536])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0164 : Tree := (.leaf [o29x4140,o29x4430,o29x4536])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0165 : Tree := (.leaf [o29x4140,o29x4213])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0166 : Tree := (.split [o29x3945, o29x3978, o29x3888,
    o29x3829, o29x4087, o29x3767,
   o29x3935, o29x4509] q29x3f5_part_0162 q29x3f5_part_0163 q29x3f5_part_0164 q29x3f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0167 : Tree := (.leaf [o29x3945, o29x3941, o29x3765,
    o29x4010])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0168 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0169 : Tree := (.leaf [o29x4140,o29x4213,o29x4272])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0170 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0171 : Tree := (.split [o29x3978, o29x3888, o29x4087,
    o29x3767, o29x3935, o29x3939, o29x4896, o29x4871,
   o29x4026] q29x3f5_part_0167 q29x3f5_part_0168 q29x3f5_part_0169 q29x3f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0172 : Tree := (.leaf [o29x3935, o29x4430])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0173 : Tree := (.leaf [o29x3935,o29x4509,o29x4272,o29x3923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0174 : Tree := (.leaf [o29x3935,o29x4430,o29x4272])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0175 : Tree := (.leaf [o29x4459,o29x4889,o29x4272,o29x3923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0176 : Tree := (.split [o29x3978, o29x3829, o29x4140,
    o29x4087, o29x4003, o29x3767, o29x4213, o29x4104,
   o29x4116] q29x3f5_part_0172 q29x3f5_part_0173 q29x3f5_part_0174 q29x3f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0177 : Tree := (.leaf [o29x3978, o29x3767, o29x4871])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0178 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0179 : Tree := (.leaf [o29x3978,o29x4922])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0180 : Tree := (.leaf [o29x4230])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0181 : Tree := (.split [o29x4140, o29x4087, o29x3858,
    o29x4213, o29x4920, o29x3962, o29x4166, o29x4921,
   o29x4026, o29x4889, o29x4272, o29x3923] q29x3f5_part_0177 q29x3f5_part_0178 q29x3f5_part_0179
    q29x3f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0182 : Tree := (.split [o29x3977, o29x3947, o29x4039,
   o29x3918, o29x3873, o29x3938, o29x4006, o29x4405, o29x3845, o29x4528, o29x4573, o29x4038,
   o29x3786, o29x4505, o29x3961, o29x4550, o29x4919, o29x4540, o29x4541, o29x4250, o29x3913,
   o29x4485, o29x4389] q29x3f5_part_0166 q29x3f5_part_0171 q29x3f5_part_0176 q29x3f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0183 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0184 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0185 : Tree := (.leaf [o29x4137,o29x3873,o29x3851])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0186 : Tree := (.leaf [o29x4140,o29x3873,o29x4267,o29x4600])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0187 : Tree := (.leaf [o29x4137,o29x4504,o29x4249])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0188 : Tree := (.split
    [o29x3937,o29x4892,o29x4370,o29x3721,o29x4671,o29x4912,o29x4258] q29x3f5_part_0184
    q29x3f5_part_0185 q29x3f5_part_0186 q29x3f5_part_0187)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0189 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0190 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0191 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0192 : Tree := (.leaf [o29x4249,o29x4923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0193 : Tree := (.split [o29x4140, o29x4087, o29x4006,
    o29x4267, o29x4502, o29x4504, o29x3940, o29x4258] q29x3f5_part_0189 q29x3f5_part_0190
    q29x3f5_part_0191 q29x3f5_part_0192)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0194 : Tree := (.leaf [o29x4087, o29x4502])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0195 : Tree := (.leaf [o29x3721,o29x4925])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0196 : Tree := (.leaf [o29x4145,o29x4923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0197 : Tree := (.leaf [o29x4145,o29x4923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0198 : Tree := (.split [o29x4140, o29x4006, o29x4267,
    o29x4504, o29x4249, o29x4671, o29x4258, o29x4924] q29x3f5_part_0194 q29x3f5_part_0195
    q29x3f5_part_0196 q29x3f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0199 : Tree := (.split [o29x4230, o29x3947, o29x3852,
    o29x4039, o29x3918, o29x3858, o29x3938, o29x4762,
   o29x4146, o29x3925, o29x4531, o29x4405, o29x4213, o29x3845, o29x4528, o29x4038, o29x4506,
   o29x3739, o29x3998, o29x4026, o29x4889, o29x4272, o29x3923, o29x4037, o29x4876, o29x3806]
    q29x3f5_part_0183 q29x3f5_part_0188 q29x3f5_part_0193 q29x3f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0200 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0201 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0202 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0203 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0204 : Tree := (.split [o29x3977, o29x4239, o29x4039,
    o29x3873, o29x4428, o29x4301, o29x4038, o29x4540,
   o29x4510, o29x4677, o29x4250, o29x4459] q29x3f5_part_0200 q29x3f5_part_0201 q29x3f5_part_0202
    q29x3f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0205 : Tree := (.leaf [o29x4230,o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0206 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0207 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0208 : Tree := (.split [o29x4040, o29x4140, o29x3918,
    o29x4087, o29x4759, o29x3938, o29x4006, o29x4094,
   o29x4267, o29x4206, o29x3925, o29x4531, o29x4502, o29x4365, o29x4366, o29x4899, o29x4097,
   o29x4405, o29x4314, o29x4213, o29x3986, o29x4528, o29x4504, o29x4920, o29x4573, o29x4505,
   o29x4592, o29x4539, o29x4012, o29x3936, o29x4063, o29x4221, o29x4926, o29x4870, o29x4550,
   o29x4919, o29x4333, o29x4541, o29x4166, o29x4927, o29x3860, o29x4112, o29x4921, o29x4520,
   o29x4385, o29x4922, o29x3913, o29x4026, o29x4495, o29x4272, o29x4253, o29x4389, o29x4595,
   o29x4928, o29x4929, o29x4258, o29x4930, o29x4923, o29x4931, o29x4123, o29x4932, o29x4903]
    q29x3f5_part_0204 q29x3f5_part_0205 q29x3f5_part_0206 q29x3f5_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0209 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0210 : Tree := (.leaf [o29x3947])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0211 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0212 : Tree := (.leaf [o29x3947,o29x4147])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0213 : Tree := (.split [o29x3852, o29x3918, o29x3858,
    o29x4385, o29x3739,
   o29x3998, o29x4889, o29x3923] q29x3f5_part_0209 q29x3f5_part_0210 q29x3f5_part_0211
    q29x3f5_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0214 : Tree := (.leaf [o29x3918, o29x3858,
   o29x4038, o29x3923, o29x4037])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0215 : Tree := (.leaf
    [o29x3858,o29x4147,o29x4153,o29x3923,o29x4037])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0216 : Tree := (.leaf [o29x3858,o29x4147,o29x4153,o29x3923])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0217 : Tree := (.leaf [o29x4201,o29x4147,o29x4153])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0218 : Tree := (.split [o29x4139, o29x3780, o29x4102,
    o29x3739, o29x4671, o29x4935] q29x3f5_part_0214 q29x3f5_part_0215 q29x3f5_part_0216
    q29x3f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0219 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0220 : Tree := (.leaf [o29x4385])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0221 : Tree := (.leaf [o29x4671,o29x4182])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0222 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0223 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0224 : Tree := (.split
    [o29x4201,o29x4139,o29x4147,o29x4102,o29x4153,o29x3739,o29x4935] q29x3f5_part_0220
    q29x3f5_part_0221 q29x3f5_part_0222 q29x3f5_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0225 : Tree := (.split [o29x4230, o29x4039, o29x4140,
    o29x4087, o29x3938, o29x4006, o29x4762, o29x4146,
   o29x4267, o29x3925, o29x4531, o29x4502, o29x4213, o29x4528, o29x4504, o29x4249, o29x4506,
   o29x3940, o29x4023, o29x4933, o29x4240, o29x4934, o29x4026, o29x4272, o29x4253, o29x4172,
   o29x4901, o29x4258, o29x4923] q29x3f5_part_0213 q29x3f5_part_0218 q29x3f5_part_0219
    q29x3f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0226 : Tree := (.split [o29x3915, o29x4273, o29x4052,
    o29x4141, o29x4142, o29x4144, o29x4549, o29x4041,
   o29x3867, o29x4655, o29x3985, o29x4233, o29x4634, o29x4527, o29x4486, o29x4537, o29x4235,
   o29x4009, o29x3988, o29x4438, o29x4152, o29x4645, o29x4587, o29x3893, o29x4342, o29x3992,
   o29x4106, o29x4581, o29x4635, o29x4867, o29x3963, o29x4869, o29x4590, o29x4044, o29x4580,
   o29x4551, o29x3834, o29x4057, o29x3898, o29x4637, o29x4260, o29x4013, o29x4914, o29x4447,
   o29x4542, o29x4546, o29x4025, o29x4259, o29x4252, o29x4481, o29x4513, o29x4915, o29x4916,
   o29x4895, o29x4255, o29x4028, o29x4917, o29x4918] q29x3f5_part_0182 q29x3f5_part_0199
    q29x3f5_part_0208 q29x3f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0227 : Tree := (.leaf [o29x4017, o29x4273, o29x3845,
    o29x3861, o29x4704, o29x3851])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0228 : Tree := (.leaf
    [o29x4017,o29x3845,o29x4153,o29x4249,o29x3861,o29x4925,o29x4704,o29x4924])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0229 : Tree := (.leaf
    [o29x4273,o29x4213,o29x3845,o29x4528,o29x4153,o29x4249,o29x4925,o29x4924])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0230 : Tree := (.leaf
    [o29x4273,o29x4153,o29x4249,o29x4925,o29x4704,o29x4028,o29x4924,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0231 : Tree := (.split [o29x4137,
   o29x4052, o29x3918, o29x4041, o29x3891, o29x4527, o29x4892, o29x4260, o29x3847, o29x4481,
   o29x4874] q29x3f5_part_0227 q29x3f5_part_0228 q29x3f5_part_0229 q29x3f5_part_0230)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0232 : Tree := (.leaf [o29x4017, o29x3918, o29x4260,
    o29x3861])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0233 : Tree := (.leaf [o29x4017,o29x3840,o29x3820,o29x3861])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0234 : Tree := (.leaf [o29x4041,o29x3891,o29x4260,o29x4924])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0235 : Tree := (.leaf [o29x4260])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0236 : Tree := (.split [o29x4137, o29x4555, o29x3770,
    o29x4892, o29x4153, o29x4249, o29x3847, o29x4925,
   o29x4704, o29x4307, o29x3904, o29x4876] q29x3f5_part_0232 q29x3f5_part_0233 q29x3f5_part_0234
    q29x3f5_part_0235)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0237 : Tree := (.leaf [o29x4137, o29x3918, o29x4267,
    o29x4892, o29x4528, o29x4504])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0238 : Tree := (.leaf [o29x4137,o29x4892,o29x4704,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0239 : Tree := (.leaf
    [o29x4145,o29x4267,o29x4528,o29x4504,o29x4542,o29x4923,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0240 : Tree := (.leaf
    [o29x4137,o29x4145,o29x4267,o29x4892,o29x4923,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0241 : Tree := (.split [o29x4273, o29x4140, o29x4555,
    o29x4006, o29x4041, o29x4527, o29x4213, o29x3988,
   o29x4153, o29x4249, o29x4260, o29x3998, o29x4025, o29x4925, o29x4272, o29x4028, o29x4924]
    q29x3f5_part_0237 q29x3f5_part_0238 q29x3f5_part_0239 q29x3f5_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0242 : Tree := (.leaf [o29x4041, o29x3891,
   o29x3847])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0244 : Tree := (.leaf [o29x4041,o29x3891,o29x4213,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0245 : Tree := (.leaf [o29x4205,o29x3891,o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0246 : Tree := (.split [o29x4137, o29x4555, o29x4092,
    o29x4145, o29x3770, o29x4892, o29x4153, o29x4154,
   o29x4249, o29x4260, o29x4272, o29x4307, o29x4924, o29x3904] q29x3f5_part_0242 q29x3f5_part_0243
    q29x3f5_part_0244 q29x3f5_part_0245)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0247 : Tree := (.split [o29x3915, o29x3888, o29x3937,
    o29x4150, o29x4587, o29x3992, o29x3939,
   o29x4240, o29x4913, o29x4046, o29x4037, o29x4902, o29x4895, o29x4569] q29x3f5_part_0231
    q29x3f5_part_0236 q29x3f5_part_0241 q29x3f5_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0248 : Tree := (.leaf [o29x4017, o29x3992,
   o29x3847, o29x3861])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0249 : Tree := (.leaf
    [o29x4017,o29x4277,o29x3845,o29x4619,o29x3847,o29x3861])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0250 : Tree := (.leaf [o29x3992])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0251 : Tree := (.leaf
    [o29x4277,o29x4279,o29x3992,o29x4251,o29x3861,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0252 : Tree := (.split [o29x4261, o29x3820, o29x4046,
    o29x4307, o29x4569] q29x3f5_part_0248 q29x3f5_part_0249 q29x3f5_part_0250 q29x3f5_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0253 : Tree := (.leaf [o29x3884, o29x4614, o29x3844,
    o29x3845, o29x4569])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0254 : Tree := (.leaf
    [o29x3884,o29x4614,o29x3844,o29x3845,o29x4262,o29x4638,o29x4569])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0255 : Tree := (.leaf [o29x4205,o29x3992,o29x4569])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0256 : Tree := (.leaf [o29x3884,o29x4205,o29x3845,o29x4262])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0257 : Tree := (.split [o29x3840, o29x4277, o29x4279,
    o29x3820, o29x4619, o29x4251, o29x3861, o29x4179,
   o29x4766, o29x4263] q29x3f5_part_0253 q29x3f5_part_0254 q29x3f5_part_0255 q29x3f5_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0258 : Tree := (.leaf [o29x4555, o29x4205,
   o29x4261])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0259 : Tree := (.leaf
    [o29x4205,o29x4261,o29x4279,o29x3820,o29x4251,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0260 : Tree := (.leaf [o29x4205,o29x4251])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0261 : Tree := (.leaf
    [o29x4205,o29x4261,o29x4279,o29x3820,o29x4251,o29x4242,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0262 : Tree := (.split [o29x4092, o29x4145, o29x3992,
    o29x4851, o29x4307, o29x4569] q29x3f5_part_0258 q29x3f5_part_0259 q29x3f5_part_0260
    q29x3f5_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0263 : Tree := (.leaf [o29x4307, o29x4569])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0264 : Tree := (.leaf [o29x4619,o29x4262])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0265 : Tree := (.leaf [o29x4262,o29x4307,o29x4569])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0266 : Tree := (.leaf [o29x4262,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0267 : Tree := (.split [o29x4205, o29x4092, o29x4145,
    o29x4261, o29x4279, o29x3820, o29x4251, o29x4242,
   o29x4171, o29x4179, o29x4263] q29x3f5_part_0263 q29x3f5_part_0264 q29x3f5_part_0265
    q29x3f5_part_0266)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0268 : Tree := (.split [o29x3915, o29x4137, o29x3888,
    o29x3937, o29x3770, o29x4150, o29x4892, o29x4153,
   o29x4154, o29x4249, o29x3939, o29x4240, o29x4913, o29x4704, o29x4037, o29x3904, o29x4688]
    q29x3f5_part_0252 q29x3f5_part_0257 q29x3f5_part_0262 q29x3f5_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0269 : Tree := (.leaf [o29x4052,
   o29x4087, o29x4504, o29x4037])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0270 : Tree := (.leaf [o29x4555,o29x4268,o29x4037,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0271 : Tree := (.leaf [o29x4052,o29x4087,o29x4504])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0272 : Tree := (.leaf
    [o29x4137,o29x4268,o29x4037,o29x4274,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0273 : Tree := (.split [o29x4273, o29x4267,
   o29x4041, o29x3988, o29x4102, o29x3739, o29x4923, o29x4895, o29x4028] q29x3f5_part_0269
    q29x3f5_part_0270 q29x3f5_part_0271 q29x3f5_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0274 : Tree := (.leaf [o29x3888, o29x4267,
   o29x3939, o29x4179, o29x4028])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0275 : Tree := (.leaf [o29x3888,o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0276 : Tree := (.leaf [o29x4273,o29x4267,o29x4268,o29x4028])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0277 : Tree := (.leaf [o29x4267,o29x4251,o29x4179])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0278 : Tree := (.split [o29x4137, o29x3909, o29x4205,
    o29x4041, o29x4037, o29x4569] q29x3f5_part_0274 q29x3f5_part_0275 q29x3f5_part_0276
    q29x3f5_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0279 : Tree := (.leaf [o29x4201, o29x4542])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0280 : Tree := (.leaf [o29x4137,o29x4201,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0281 : Tree := (.leaf [o29x4137,o29x4201,o29x4148])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0282 : Tree := (.leaf [o29x4137,o29x4201,o29x4148])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0283 : Tree := (.split [o29x4273, o29x4267, o29x4041,
    o29x4102, o29x4526, o29x4268, o29x4274, o29x4923,
   o29x4938, o29x4895, o29x4028] q29x3f5_part_0279 q29x3f5_part_0280 q29x3f5_part_0281
    q29x3f5_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0284 : Tree := (.leaf [o29x4273,
   o29x3909, o29x4041, o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0285 : Tree := (.leaf [o29x3909,o29x4251,o29x4569,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0286 : Tree := (.leaf [o29x4201,o29x4273,o29x4148,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0287 : Tree := (.leaf [o29x3909,o29x4251,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0288 : Tree := (.split [o29x4137, o29x4205, o29x4267,
    o29x4268, o29x4179, o29x4028, o29x3904] q29x3f5_part_0284 q29x3f5_part_0285 q29x3f5_part_0286
    q29x3f5_part_0287)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0289 : Tree := (.split [o29x3915, o29x4140, o29x4145,
    o29x4006, o29x4147, o29x3891, o29x4150, o29x4213,
   o29x4466, o29x4151, o29x4153, o29x3992, o29x4236, o29x4217, o29x4249, o29x3940, o29x4240,
   o29x4260, o29x4925, o29x4272, o29x4227, o29x4182, o29x4189] q29x3f5_part_0273 q29x3f5_part_0278
    q29x3f5_part_0283 q29x3f5_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0290 : Tree := (.leaf [o29x3888, o29x3939, o29x4260,
    o29x4263, o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0291 : Tree := (.leaf
    [o29x3888,o29x4261,o29x4279,o29x3939,o29x4242,o29x4256,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0292 : Tree := (.leaf
    [o29x4260,o29x4179,o29x4227,o29x4256,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0293 : Tree := (.leaf
    [o29x4212,o29x4242,o29x4179,o29x4256,o29x4263,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0294 : Tree := (.split [o29x3915, o29x4037, o29x4569]
    q29x3f5_part_0290 q29x3f5_part_0291 q29x3f5_part_0292 q29x3f5_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0295 : Tree := (.leaf [o29x3820])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0296 : Tree := (.leaf [o29x3820])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0297 : Tree := (.leaf [o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0298 : Tree := (.leaf [o29x3820])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0299 : Tree := (.split [o29x3915, o29x3888, o29x4261,
    o29x4279, o29x3939, o29x4262, o29x4242, o29x4037,
   o29x4179, o29x4256, o29x4263] q29x3f5_part_0295 q29x3f5_part_0296 q29x3f5_part_0297
    q29x3f5_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0300 : Tree := (.leaf [o29x3915, o29x4267, o29x3891,
    o29x4037])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0301 : Tree := (.leaf [o29x4262,o29x4242,o29x4037,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0302 : Tree := (.leaf [o29x4267,o29x3891,o29x4268])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0303 : Tree := (.leaf [o29x4262,o29x4242,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0304 : Tree := (.split [o29x4140, o29x4206, o29x4212,
    o29x4260, o29x4179, o29x4227, o29x4569, o29x4184,
   o29x4256, o29x4189, o29x4193, o29x4194] q29x3f5_part_0300 q29x3f5_part_0301 q29x3f5_part_0302
    q29x3f5_part_0303)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0306 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0307 : Tree := (.leaf [o29x4206])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0308 : Tree := (.leaf [o29x4206])
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0309 : Tree := (.split [o29x4261, o29x4277, o29x4299,
    o29x4279, o29x4213, o29x4262, o29x4242, o29x4179,
   o29x4184, o29x4256, o29x4263, o29x4189, o29x4193, o29x4194] q29x3f5_part_0305 q29x3f5_part_0306
    q29x3f5_part_0307 q29x3f5_part_0308)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0310 : Tree := (.split [o29x4137, o29x3941, o29x4633,
    o29x3909, o29x4205, o29x4092, o29x4145, o29x3890,
   o29x4006, o29x4147, o29x4149, o29x3770, o29x3836, o29x4150, o29x4153, o29x4154, o29x4236,
   o29x4249, o29x4240, o29x4169, o29x4251, o29x4237, o29x4171, o29x4851, o29x4177, o29x4310,
   o29x4939, o29x4665, o29x3934, o29x4135] q29x3f5_part_0294 q29x3f5_part_0299 q29x3f5_part_0304
    q29x3f5_part_0309)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0311 : Tree := (.split [o29x4230, o29x3947, o29x4034,
    o29x4033, o29x4246, o29x3852, o29x4039, o29x3830,
   o29x3853, o29x4141, o29x3938, o29x4144, o29x3769, o29x4146, o29x3925, o29x4883, o29x4248,
   o29x4232, o29x4936, o29x4234, o29x3780, o29x4235, o29x4281, o29x4342, o29x4038, o29x3859,
   o29x4250, o29x4637, o29x4671, o29x4937, o29x4871, o29x4259, o29x4026, o29x4912, o29x3900,
   o29x4258, o29x4662, o29x4897, o29x3806, o29x4629, o29x4191, o29x4257, o29x4734, o29x4666,
   o29x4545] q29x3f5_part_0247 q29x3f5_part_0268 q29x3f5_part_0289 q29x3f5_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x3f5_part_0312 : Tree := (.split [] q29x3f5_part_0080 q29x3f5_part_0161
    q29x3f5_part_0226 q29x3f5_part_0311)

/-- Generated certificate tree. -/
noncomputable def q29x3f5 : Tree := q29x3f5_part_0312
theorem okq29x3f5 : (covered 29 dirs29 (1, 2, 4) (0, 0, -1) (1, 1, 0) q29x3f5 |||
  (sunMask% [
      "4z86/2z372/804z19/2100000000022z19/2z105/8z16/208z70/1088z14/38z13/1a04z72/118",
      "z18/18z10/2z133/2z51/d11z26/401004002z59/8040000000008z54/104z58/4100000002000",
      "000000200000008z90/4z107/58000000003000008z110/4z144/1z352/106z25/2z191/az45/8",
      "z180/8z95/20040000000008z1542/2z76/1400000000084z27/8000008z1009/4020884000000",
      "018442z14/1z25/884021z12/400000008z21/4z78/8z23/140000002000200000000041z17/4z",
      "24/201z17/8z22/2042110041004z28/8000080211z16/4011z13/2z115/48101001089z27/a34",
      "e8z13/92a000000081z15/940800000028100000280014800020871811z15/38d028z23/31a150",
      "1a4501022z13/502842a000005z11/8010000002002z74/1z46/2z91/100880000000800240010",
      "09z27/902z21/200800000000022z612/8z412/4z100/42000400010081z26/4001z29/4z130/4",
      "04z18/1z907/1001z21/2z486/8z508/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
