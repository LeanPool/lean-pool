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


/-- Subdivision tree `q29x3f3` for the tripleq29x3face3 case. -/
noncomputable def q29x3f3_part_0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0002 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0003 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0004 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0005 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0006 : Tree := (.leaf [o29x3938,o29x3912,o29x3782,o29x4641])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0007 : Tree := (.leaf [o29x3938,o29x4038,o29x4249])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0008 : Tree := (.split [o29x3941, o29x4139, o29x4639,
    o29x3846, o29x3792, o29x3899, o29x3850, o29x4295,
   o29x4640] q29x3f3_part_0004 q29x3f3_part_0005 q29x3f3_part_0006 q29x3f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0009 : Tree := (.leaf [o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0010 : Tree := (.leaf [o29x3947,o29x3782])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0011 : Tree := (.leaf [o29x3947,o29x3782])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0012 : Tree := (.leaf [o29x3947])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0013 : Tree := (.split [o29x3941, o29x4139, o29x3938,
    o29x4038, o29x3846, o29x4249, o29x4262, o29x4253,
   o29x3850, o29x4295] q29x3f3_part_0009 q29x3f3_part_0010 q29x3f3_part_0011 q29x3f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0014 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0015 : Tree := (.leaf [o29x3792])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0017 : Tree := (.leaf [o29x4643])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0018 : Tree := (.split [o29x3941, o29x4642, o29x3846,
    o29x4249, o29x4262, o29x4285, o29x3899, o29x4253,
   o29x3850, o29x4295] q29x3f3_part_0014 q29x3f3_part_0015 q29x3f3_part_0016 q29x3f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0019 : Tree := (.split [o29x3915, o29x4137, o29x4231,
    o29x3830, o29x3853, o29x4633, o29x3937, o29x4053,
   o29x4634, o29x4352, o29x3893, o29x4294, o29x4581, o29x4635, o29x4240, o29x4636, o29x4637,
   o29x3801, o29x4638, o29x4179, o29x4529] q29x3f3_part_0003 q29x3f3_part_0008 q29x3f3_part_0013
    q29x3f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0020 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0021 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0022 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0023 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0024 : Tree := (.split [o29x4643, o29x4288, o29x4231,
    o29x3937, o29x3816, o29x4053, o29x4338, o29x4644,
   o29x4645, o29x4646, o29x4153, o29x4294, o29x4635, o29x4647, o29x4648, o29x4240, o29x4317,
   o29x4649, o29x4650, o29x4287, o29x4651, o29x4652] q29x3f3_part_0020 q29x3f3_part_0021
    q29x3f3_part_0022 q29x3f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0025 : Tree := (.split [o29x4230, o29x3888, o29x3835,
    o29x3884, o29x3762, o29x4145, o29x4261, o29x4613,
   o29x4149, o29x4614, o29x3832, o29x3844, o29x3770, o29x4351, o29x3718, o29x4279, o29x4615,
   o29x4234, o29x4616, o29x3820, o29x4036, o29x4617, o29x3855, o29x4618, o29x4236, o29x3822,
   o29x4619, o29x3880, o29x4620, o29x4621, o29x4622, o29x4356, o29x4623, o29x3861, o29x3848,
   o29x4624, o29x4073, o29x4625, o29x4626, o29x4627, o29x4076, o29x3804, o29x4187, o29x3904,
   o29x4628, o29x3857, o29x4060, o29x3905, o29x4629, o29x4630, o29x4631, o29x4632, o29x3907,
   o29x3755, o29x3911, o29x3810] q29x3f3_part_0001 q29x3f3_part_0002 q29x3f3_part_0019
    q29x3f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0026 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0027 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0028 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0029 : Tree := (.leaf
    [o29x4137,o29x4205,o29x4676,o29x4155,o29x4677,o29x4250,o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0030 : Tree := (.split [o29x4643, o29x4292, o29x4269,
    o29x4053, o29x4216, o29x4108, o29x4060,
   o29x3905, o29x4673, o29x4190, o29x4674, o29x4652, o29x4675] q29x3f3_part_0026 q29x3f3_part_0027
    q29x3f3_part_0028 q29x3f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0031 : Tree := (.leaf [o29x4643,o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0032 : Tree := (.leaf [o29x3888, o29x3884, o29x4349,
    o29x4680, o29x4243,
   o29x4638, o29x3804])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0033 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0034 : Tree := (.leaf
    [o29x4034,o29x4248,o29x4177,o29x4264,o29x4257])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0035 : Tree := (.leaf [o29x4207,o29x4349,o29x4243,o29x4177])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0036 : Tree := (.split [o29x4137, o29x4246, o29x4202,
    o29x4141, o29x4144, o29x4091, o29x4278, o29x4053,
   o29x4233, o29x4314, o29x4038, o29x4677, o29x4250, o29x4172, o29x4624, o29x3900, o29x4678,
   o29x4256, o29x4679, o29x4674] q29x3f3_part_0032 q29x3f3_part_0033 q29x3f3_part_0034
    q29x3f3_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0037 : Tree := (.leaf [o29x4328, o29x4683, o29x4250,
    o29x4176,
   o29x4684, o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0038 : Tree := (.leaf
    [o29x4246,o29x4053,o29x4638,o29x4679,o29x4684])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0039 : Tree := (.leaf
    [o29x4246,o29x4141,o29x4091,o29x4176,o29x4238])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0040 : Tree := (.leaf [o29x4328,o29x4246,o29x4679,o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0041 : Tree := (.split [o29x4137, o29x4681, o29x4292,
    o29x4202, o29x4269, o29x4144, o29x4205, o29x4349,
   o29x4676, o29x4243, o29x4278, o29x4233, o29x4314, o29x4244, o29x4302, o29x4216, o29x4155,
   o29x4677, o29x4172, o29x3905, o29x4682] q29x3f3_part_0037 q29x3f3_part_0038 q29x3f3_part_0039
    q29x3f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0042 : Tree := (.split [o29x4288, o29x3852, o29x3835,
   o29x4293, o29x3762, o29x3858, o29x4668, o29x3842, o29x4145, o29x4613, o29x4149, o29x4614,
   o29x3832, o29x3770, o29x4208, o29x4324, o29x4213, o29x4615, o29x4352, o29x4616, o29x4235,
   o29x4669, o29x4670, o29x4645, o29x4617, o29x3784, o29x4619, o29x4647, o29x4271, o29x4317,
   o29x4671, o29x4672, o29x4171, o29x3849, o29x4321, o29x4187, o29x4632, o29x4287, o29x4322,
   o29x3911] q29x3f3_part_0030 q29x3f3_part_0031 q29x3f3_part_0036 q29x3f3_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0043 : Tree := (.leaf [o29x4288, o29x3844, o29x4324,
    o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0044 : Tree := (.leaf [o29x3947,o29x3844,o29x4180])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0045 : Tree := (.leaf
    [o29x3947,o29x4141,o29x4150,o29x4242,o29x4258,o29x4180])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0046 : Tree := (.leaf [o29x4288,o29x4324,o29x4150,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0047 : Tree := (.split [o29x4293, o29x3884, o29x3832,
    o29x3845, o29x4616, o29x4624, o29x4638, o29x3804] q29x3f3_part_0043 q29x3f3_part_0044
    q29x3f3_part_0045 q29x3f3_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0048 : Tree := (.leaf [o29x3938, o29x3844, o29x3855])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0049 : Tree := (.leaf [o29x3938,o29x3844,o29x3855])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0050 : Tree := (.leaf [o29x3938,o29x4150])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0051 : Tree := (.leaf [o29x4150,o29x4624])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0052 : Tree := (.split [o29x3947, o29x3884, o29x3845,
    o29x4616, o29x3782, o29x4638, o29x4258, o29x4180,
   o29x3804] q29x3f3_part_0048 q29x3f3_part_0049 q29x3f3_part_0050 q29x3f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0053 : Tree := (.leaf [o29x3884])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0054 : Tree := (.leaf [o29x3884,o29x3938,o29x4171])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0055 : Tree := (.leaf [o29x3938,o29x4147,o29x4171])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0056 : Tree := (.leaf [o29x4293,o29x4171,o29x4252])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0057 : Tree := (.split [o29x3947, o29x4141, o29x4150,
    o29x4242, o29x4258, o29x4180, o29x3804, o29x4256] q29x3f3_part_0053 q29x3f3_part_0054
    q29x3f3_part_0055 q29x3f3_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0058 : Tree := (.leaf [o29x4288, o29x4171])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0059 : Tree := (.leaf [o29x4638,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0060 : Tree := (.leaf [o29x4171,o29x4252,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0061 : Tree := (.leaf [o29x4171,o29x4252])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0062 : Tree := (.split [o29x4293, o29x4141, o29x3842,
    o29x3832, o29x3776, o29x4324, o29x4150, o29x4616,
   o29x4242, o29x4172, o29x4238, o29x4180, o29x3804] q29x3f3_part_0058 q29x3f3_part_0059
    q29x3f3_part_0060 q29x3f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0063 : Tree := (.split [o29x3915, o29x4137, o29x3941,
    o29x3888, o29x3762, o29x4144, o29x4205, o29x4613,
   o29x4685, o29x3770, o29x4278, o29x4053, o29x4233, o29x4686, o29x3820, o29x4235, o29x4153,
   o29x4687, o29x4619, o29x3859, o29x3939, o29x4250, o29x4259, o29x3876, o29x4295, o29x4037]
    q29x3f3_part_0047 q29x3f3_part_0052 q29x3f3_part_0057 q29x3f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0064 : Tree := (.leaf [o29x4619, o29x4264])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0065 : Tree := (.leaf [o29x3915,o29x3776,o29x4619,o29x4224])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0066 : Tree := (.leaf
    [o29x4232,o29x3776,o29x4224,o29x4258,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0067 : Tree := (.leaf [o29x4269,o29x4264,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0068 : Tree := (.split [o29x3762,
   o29x3858, o29x4324, o29x4616, o29x3820, o29x4317, o29x4672, o29x3923, o29x4184] q29x3f3_part_0064
    q29x3f3_part_0065 q29x3f3_part_0066 q29x3f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0069 : Tree := (.leaf [o29x3915, o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0070 : Tree := (.leaf [o29x3915,o29x3938,o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0071 : Tree := (.leaf [o29x3915,o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0072 : Tree := (.leaf [o29x4616,o29x3923,o29x4189])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0073 : Tree := (.split [o29x3947, o29x3858, o29x4092,
    o29x4232, o29x3820, o29x4224, o29x4037, o29x4258] q29x3f3_part_0069 q29x3f3_part_0070
    q29x3f3_part_0071 q29x3f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0074 : Tree := (.leaf [o29x3820,
   o29x4184])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0075 : Tree := (.leaf [o29x3820])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0076 : Tree := (.leaf [o29x4206])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0077 : Tree := (.leaf [o29x4206,o29x3820,o29x4156,o29x4266])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0078 : Tree := (.split [o29x3947, o29x4092, o29x4232,
    o29x4224, o29x4258, o29x4189, o29x4193] q29x3f3_part_0074 q29x3f3_part_0075 q29x3f3_part_0076
    q29x3f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0079 : Tree := (.leaf [o29x3858, o29x4156])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0080 : Tree := (.leaf
    [o29x3858,o29x4092,o29x4232,o29x4156,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0081 : Tree := (.leaf [o29x4140,o29x4232,o29x4156,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0082 : Tree := (.leaf [o29x4207,o29x4156])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0083 : Tree := (.split [o29x4269, o29x4680, o29x3820,
    o29x4291, o29x4266, o29x4264, o29x4184, o29x4189] q29x3f3_part_0079 q29x3f3_part_0080
    q29x3f3_part_0081 q29x3f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0084 : Tree := (.split [o29x4137, o29x4034, o29x4033,
    o29x4246, o29x3941, o29x4139, o29x3835, o29x4202,
   o29x4141, o29x4144, o29x4205, o29x4091, o29x4145, o29x4613, o29x4147, o29x4149, o29x3770,
   o29x4248, o29x4299, o29x3774, o29x4278, o29x4313, o29x4233, o29x4150, o29x4213, o29x3780,
   o29x4235, o29x4153, o29x4038, o29x3859, o29x3898, o29x4169, o29x4250, o29x4242, o29x4259,
   o29x4171, o29x4252, o29x4172, o29x4176, o29x3876, o29x4238, o29x4177, o29x4295, o29x4180,
   o29x4321, o29x4256, o29x4688, o29x4257, o29x4195, o29x4196, o29x4135] q29x3f3_part_0068
    q29x3f3_part_0073 q29x3f3_part_0078 q29x3f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0085 : Tree := (.leaf [o29x4328, o29x3828, o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0086 : Tree := (.leaf [o29x3858,o29x3842])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0087 : Tree := (.leaf [o29x4034,o29x3828,o29x3858,o29x4177])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0088 : Tree := (.leaf [o29x4328,o29x3828,o29x4693])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0089 : Tree := (.split [o29x4681, o29x4246, o29x4292,
    o29x3762, o29x4324, o29x4244, o29x4302, o29x3784, o29x4320,
   o29x4692, o29x4682] q29x3f3_part_0085 q29x3f3_part_0086 q29x3f3_part_0087 q29x3f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0090 : Tree := (.leaf [o29x4320, o29x4692])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0091 : Tree := (.leaf [o29x4248,o29x4257])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0092 : Tree := (.leaf [o29x4033,o29x4248,o29x4257])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0093 : Tree := (.leaf [o29x4102,o29x4320])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0094 : Tree := (.split [o29x4034, o29x4246, o29x3762,
    o29x3858, o29x4619, o29x3898, o29x4177, o29x4674] q29x3f3_part_0090 q29x3f3_part_0091
    q29x3f3_part_0092 q29x3f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0095 : Tree := (.leaf [o29x4199, o29x4122, o29x4290])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0096 : Tree := (.leaf [o29x3858])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0097 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0098 : Tree := (.leaf [o29x4199,o29x4122,o29x4290,o29x4286])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0099 : Tree := (.split [o29x4275, o29x4138, o29x4246,
    o29x4207, o29x3774, o29x4156, o29x4177, o29x4189] q29x3f3_part_0095 q29x3f3_part_0096
    q29x3f3_part_0097 q29x3f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0100 : Tree := (.leaf [o29x4328,
   o29x4203])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0101 : Tree := (.leaf [o29x4177])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0102 : Tree := (.leaf [o29x4203,o29x4177])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0103 : Tree := (.leaf [o29x4328,o29x4203,o29x4177])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0104 : Tree := (.split [o29x4199, o29x4275, o29x4138,
    o29x3828, o29x4292, o29x4122, o29x4290] q29x3f3_part_0100 q29x3f3_part_0101 q29x3f3_part_0102
    q29x3f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0105 : Tree := (.split [o29x4288, o29x4137, o29x3941,
    o29x4139, o29x4293, o29x4202, o29x4141, o29x4143,
   o29x4269, o29x4144, o29x4205, o29x4091, o29x4145, o29x4146, o29x4149, o29x3770, o29x4208,
   o29x4680, o29x4299, o29x4243, o29x4278, o29x4313, o29x4233, o29x4314, o29x4213, o29x4235,
   o29x4670, o29x4291, o29x4155, o29x4266, o29x4317, o29x4677, o29x4171, o29x4172, o29x3849,
   o29x4238, o29x3900, o29x4180, o29x4689, o29x4264, o29x4182, o29x4184, o29x4321, o29x4187,
   o29x4678, o29x4256, o29x4688, o29x3905, o29x4287, o29x4690, o29x4196, o29x4691] q29x3f3_part_0089
    q29x3f3_part_0094 q29x3f3_part_0099 q29x3f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0106 : Tree := (.split [o29x4230, o29x4231, o29x4633,
    o29x3937, o29x4653, o29x4261, o29x4095, o29x4247,
   o29x4277, o29x3816, o29x3833, o29x4209, o29x4654, o29x4655, o29x4338, o29x4279, o29x4339,
   o29x4656, o29x4282, o29x4587, o29x4294, o29x3846, o29x4154, o29x4249, o29x4657, o29x4620,
   o29x4648, o29x4262, o29x4658, o29x4240, o29x4168, o29x4251, o29x4170, o29x4285, o29x4659,
   o29x4253, o29x4660, o29x4179, o29x4661, o29x4662, o29x4663, o29x4664, o29x4263, o29x4665,
   o29x4666, o29x4194, o29x4667, o29x3934, o29x4651] q29x3f3_part_0042 q29x3f3_part_0063
    q29x3f3_part_0084 q29x3f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0109 : Tree := (.leaf [o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0110 : Tree := (.leaf [o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0111 : Tree := (.split [o29x3811, o29x4643, o29x3709,
    o29x4402, o29x4337, o29x3838, o29x4605, o29x3728, o29x4078,
   o29x4079, o29x4731, o29x4682, o29x3755] q29x3f3_part_0107 q29x3f3_part_0108 q29x3f3_part_0109
    q29x3f3_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0112 : Tree := (.leaf [o29x4643, o29x3709, o29x4085,
    o29x4337, o29x4736, o29x4079, o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0113 : Tree := (.leaf
    [o29x4643,o29x4736,o29x4282,o29x4737,o29x4738,o29x4079])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0114 : Tree := (.leaf [o29x4085, o29x3762, o29x3937,
    o29x4739, o29x4276, o29x4613, o29x4337, o29x4740,
   o29x4282, o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0115 : Tree := (.leaf
    [o29x4643,o29x3709,o29x4085,o29x4337,o29x4079,o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0116 : Tree := (.split [o29x3811, o29x4614, o29x3816,
    o29x3838, o29x4411, o29x4281, o29x3728, o29x4732,
   o29x3791, o29x4733, o29x4175, o29x3882, o29x4183, o29x4734, o29x4682, o29x4735, o29x3755]
    q29x3f3_part_0112 q29x3f3_part_0113 q29x3f3_part_0114 q29x3f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0117 : Tree := (.leaf [o29x3811, o29x4643, o29x3709,
    o29x3838])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0118 : Tree := (.leaf
    [o29x3811,o29x4095,o29x3838,o29x4654,o29x4282])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0119 : Tree := (.leaf
    [o29x3887,o29x4402,o29x4203,o29x4095,o29x4277,o29x4244,o29x4282,o29x4693,o29x4746])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0120 : Tree := (.leaf
    [o29x4643,o29x4402,o29x4203,o29x4088,o29x3838,o29x4582,o29x4158,o29x4747])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0121 : Tree := (.split [o29x4085, o29x3762, o29x3937,
    o29x4276, o29x4613, o29x3816, o29x4337, o29x4411,
   o29x4281, o29x4107, o29x4647, o29x4741, o29x4742, o29x4743, o29x4266, o29x4225, o29x4357,
   o29x4358, o29x4173, o29x4733, o29x4175, o29x4744, o29x4745, o29x4183, o29x4731, o29x4734,
   o29x4287] q29x3f3_part_0117 q29x3f3_part_0118 q29x3f3_part_0119 q29x3f3_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0122 : Tree := (.leaf [o29x3811, o29x4605])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0123 : Tree := (.leaf [o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0124 : Tree := (.leaf [o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0125 : Tree := (.leaf [o29x4203,o29x4276,o29x4582,o29x4748])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0126 : Tree := (.split [o29x4643, o29x3709, o29x3710,
    o29x4085, o29x4402, o29x4088, o29x4337, o29x3838,
   o29x4158, o29x4742, o29x4484, o29x4731] q29x3f3_part_0122 q29x3f3_part_0123 q29x3f3_part_0124
    q29x3f3_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0127 : Tree := (.split [o29x4709, o29x3878, o29x4710,
    o29x4297, o29x4347, o29x4143, o29x3909,
   o29x4348, o29x3890, o29x4711, o29x4683, o29x3832, o29x4349, o29x4208, o29x3837, o29x4712,
   o29x3773, o29x4243, o29x4492, o29x4713, o29x3919, o29x4714, o29x4064, o29x4065, o29x3784,
   o29x4294, o29x3725, o29x3880, o29x4262, o29x4108, o29x4161, o29x4715, o29x4427, o29x4716,
   o29x4717, o29x4718, o29x4719, o29x4720, o29x4721, o29x4722, o29x4723, o29x4171, o29x4724,
   o29x4725, o29x4319, o29x4726, o29x4075, o29x4120, o29x4692, o29x4181, o29x4663, o29x4727,
   o29x4290, o29x4081, o29x4630, o29x4728, o29x3907, o29x4729, o29x4730, o29x3758] q29x3f3_part_0111
    q29x3f3_part_0116 q29x3f3_part_0121 q29x3f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0128 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0129 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0130 : Tree := (.leaf [o29x4643,o29x4276,o29x4249,o29x4715])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0131 : Tree := (.leaf
    [o29x4085,o29x4276,o29x4095,o29x4247,o29x4075])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0132 : Tree := (.split [o29x3811, o29x4711, o29x4683,
    o29x4243,
   o29x4740, o29x3820, o29x4736, o29x4064, o29x4161, o29x4754, o29x4716, o29x4720, o29x4319,
   o29x4692, o29x4755, o29x4682, o29x4756, o29x4730, o29x3755] q29x3f3_part_0128 q29x3f3_part_0129
    q29x3f3_part_0130 q29x3f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0133 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0134 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0135 : Tree := (.leaf
    [o29x3858,o29x4243,o29x4244,o29x4155,o29x4620,o29x4271,o29x4677,o29x4357,o29x3752])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0136 : Tree := (.leaf [o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0137 : Tree := (.split
    [o29x4230,o29x4643,o29x3835,o29x4209,o29x4249,o29x4240] q29x3f3_part_0133 q29x3f3_part_0134
    q29x3f3_part_0135 q29x3f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0138 : Tree := (.leaf [o29x3835, o29x4683, o29x4721,
    o29x4757])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0139 : Tree := (.leaf
    [o29x4137,o29x4144,o29x4683,o29x4676,o29x4620])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0140 : Tree := (.leaf
    [o29x4137,o29x4141,o29x4144,o29x4620,o29x4172,o29x4238,o29x4692,o29x4691])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0141 : Tree := (.leaf
    [o29x4199,o29x4143,o29x4144,o29x4683,o29x4172,o29x4238,o29x4075,o29x4692])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0142 : Tree := (.split [o29x4230, o29x4633, o29x4348,
    o29x4095, o29x4247, o29x4277, o29x4243, o29x4278,
   o29x4209, o29x4233, o29x4244, o29x4617, o29x4249, o29x4155, o29x4240, o29x4677, o29x4357,
   o29x4638, o29x4682, o29x4666, o29x4194] q29x3f3_part_0138 q29x3f3_part_0139 q29x3f3_part_0140
    q29x3f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0143 : Tree := (.leaf [o29x3811, o29x4337])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0144 : Tree := (.leaf
    [o29x4633,o29x4209,o29x4716,o29x4719,o29x4240,o29x4638])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0145 : Tree := (.leaf
    [o29x4199,o29x3887,o29x4144,o29x4209,o29x4314,o29x4238])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0146 : Tree := (.leaf
    [o29x4199,o29x3887,o29x4337,o29x4209,o29x4238,o29x4693,o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0147 : Tree := (.split [o29x4085, o29x4231, o29x4276,
    o29x4297, o29x4143, o29x4348, o29x4711, o29x4683,
   o29x4095, o29x4247, o29x4277, o29x4243, o29x4278, o29x4492, o29x4244, o29x4249, o29x4161,
   o29x4720, o29x4721, o29x4357, o29x4758, o29x4117, o29x4319, o29x4075, o29x4692, o29x4290,
   o29x4194] q29x3f3_part_0143 q29x3f3_part_0144 q29x3f3_part_0145 q29x3f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0148 : Tree := (.split [o29x4709, o29x4293, o29x3762,
    o29x3937, o29x4739, o29x3878, o29x4710, o29x3909,
   o29x4145, o29x4613, o29x3832, o29x4349, o29x3816, o29x4208, o29x4712, o29x4654, o29x4352,
   o29x4281, o29x4282, o29x3784, o29x4294, o29x3725, o29x4647, o29x4262, o29x4108, o29x4737,
   o29x4749, o29x4750, o29x4717, o29x4718, o29x4751, o29x4723, o29x4266, o29x4752, o29x4671,
   o29x4753, o29x4358, o29x4171, o29x4659, o29x4733, o29x4175, o29x4226, o29x4068, o29x4660,
   o29x4662, o29x4626, o29x4734, o29x4287] q29x3f3_part_0132 q29x3f3_part_0137 q29x3f3_part_0142
    q29x3f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0149 : Tree := (.leaf [o29x4683, o29x4337, o29x4498,
    o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0150 : Tree := (.leaf [o29x4144,o29x4337,o29x4654,o29x4235])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0151 : Tree := (.leaf
    [o29x4141,o29x4144,o29x4337,o29x4233,o29x4235,o29x4731])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0152 : Tree := (.leaf
    [o29x4144,o29x4337,o29x4235,o29x4731,o29x4756])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0153 : Tree := (.split [o29x4709, o29x4203, o29x4347,
    o29x4349, o29x3816, o29x4715, o29x4717, o29x4718,
   o29x4721, o29x4660, o29x4693] q29x3f3_part_0149 q29x3f3_part_0150 q29x3f3_part_0151
    q29x3f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0154 : Tree := (.leaf [o29x4203, o29x4349, o29x4716,
   o29x4717, o29x4240, o29x4693, o29x4690])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0155 : Tree := (.leaf
    [o29x4230,o29x4349,o29x4712,o29x4617,o29x4240])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0156 : Tree := (.leaf
    [o29x4230,o29x4203,o29x4091,o29x4693,o29x4690])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0157 : Tree := (.leaf [o29x4203,o29x4091,o29x4151,o29x4693])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0158 : Tree := (.split [o29x4709, o29x4137, o29x4141,
    o29x4762, o29x3816, o29x4654, o29x4233, o29x4235,
   o29x4315, o29x4750, o29x4718, o29x4251, o29x4660] q29x3f3_part_0154 q29x3f3_part_0155
    q29x3f3_part_0156 q29x3f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0159 : Tree := (.leaf [o29x4301, o29x4718,
   o29x4306, o29x4660])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0160 : Tree := (.leaf [o29x4230,o29x4275,o29x4660])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0161 : Tree := (.leaf [o29x4084,o29x4198])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0162 : Tree := (.leaf [o29x4084,o29x4296,o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0163 : Tree := (.split [o29x4709, o29x4137, o29x4203,
    o29x4141, o29x4091, o29x4762, o29x3816, o29x4233,
   o29x4235, o29x4151, o29x4315, o29x4182, o29x4693, o29x4309] q29x3f3_part_0159 q29x3f3_part_0160
    q29x3f3_part_0161 q29x3f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0164 : Tree := (.leaf [o29x4709, o29x4721])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0165 : Tree := (.leaf
    [o29x4709,o29x4137,o29x4141,o29x4091,o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0166 : Tree := (.leaf
    [o29x4137,o29x4275,o29x4091,o29x4233,o29x4221])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0167 : Tree := (.leaf
    [o29x4275,o29x4091,o29x4233,o29x4221,o29x4721,o29x4309])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0168 : Tree := (.split [o29x4084, o29x4296, o29x4203,
    o29x4347, o29x4144, o29x4349, o29x4298, o29x4301,
   o29x4283, o29x4306, o29x4693] q29x3f3_part_0164 q29x3f3_part_0165 q29x3f3_part_0166
    q29x3f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0169 : Tree := (.split [o29x4199, o29x3887, o29x4231,
    o29x3937, o29x4739, o29x4276, o29x3878, o29x4759,
   o29x4710, o29x4143, o29x4145, o29x4348, o29x4095, o29x4146, o29x4247, o29x4277, o29x4208,
   o29x4299, o29x4243, o29x4278, o29x4209, o29x4097, o29x4313, o29x4211, o29x4314, o29x4213,
   o29x4244, o29x4352, o29x4760, o29x4281, o29x4282, o29x4161, o29x4284, o29x4749, o29x4266,
   o29x4671, o29x4357, o29x4358, o29x4172, o29x4733, o29x4238, o29x4319, o29x4226, o29x4662,
   o29x4689, o29x4692, o29x4664, o29x4290, o29x4666, o29x4757, o29x4194, o29x4287, o29x4761]
    q29x3f3_part_0153 q29x3f3_part_0158 q29x3f3_part_0163 q29x3f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0170 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0171 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0172 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0173 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0174 : Tree := (.split [o29x4643, o29x4327, o29x4402,
    o29x3878, o29x4088, o29x3909, o29x3837, o29x3838, o29x4411,
   o29x4158, o29x4354, o29x4716, o29x4719, o29x4722, o29x4747] q29x3f3_part_0170 q29x3f3_part_0171
    q29x3f3_part_0172 q29x3f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0175 : Tree := (.leaf [o29x4327, o29x4683, o29x3837,
    o29x3838, o29x4411, o29x4158, o29x4716, o29x4722, o29x4747])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0176 : Tree := (.leaf
    [o29x4709,o29x4683,o29x4209,o29x4314,o29x4282,o29x4723,o29x4498])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0177 : Tree := (.leaf
    [o29x4084,o29x4709,o29x4296,o29x4209,o29x4314,o29x4282])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0178 : Tree := (.leaf
    [o29x4084,o29x4327,o29x4296,o29x4683,o29x4463,o29x4314,o29x4677])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0179 : Tree := (.split [o29x3887, o29x4402, o29x4739,
    o29x3878, o29x4613, o29x4299, o29x4213, o29x4760,
   o29x4737, o29x4732, o29x4765, o29x4660, o29x4766, o29x4075, o29x4330, o29x4756] q29x3f3_part_0175
    q29x3f3_part_0176 q29x3f3_part_0177 q29x3f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0180 : Tree := (.leaf [o29x4327, o29x4767,
   o29x4756])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0181 : Tree := (.leaf [o29x4144,o29x4282,o29x4284])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0182 : Tree := (.leaf
    [o29x4275,o29x4144,o29x4282,o29x4221,o29x4284,o29x4309])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0183 : Tree := (.leaf [o29x4327,o29x4275,o29x4282,o29x4309])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0184 : Tree := (.split [o29x4084, o29x4296, o29x3887,
    o29x4323, o29x4092, o29x4146, o29x4299, o29x4096,
   o29x4209, o29x4313, o29x4301, o29x4314, o29x4283, o29x4330] q29x3f3_part_0180 q29x3f3_part_0181
    q29x3f3_part_0182 q29x3f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0185 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0186 : Tree := (.split [o29x4199, o29x4203, o29x3937,
    o29x4276, o29x4710, o29x4297, o29x4347, o29x4143,
   o29x4205, o29x4348, o29x4711, o29x4095, o29x4247, o29x3832, o29x4277, o29x4349, o29x4337,
   o29x4243, o29x4278, o29x4097, o29x4492, o29x4244, o29x4352, o29x4714, o29x3784, o29x4160,
   o29x4161, o29x4325, o29x4715, o29x4427, o29x4717, o29x4763, o29x4741, o29x4718, o29x4355,
   o29x4742, o29x4165, o29x4721, o29x4266, o29x4357, o29x4358, o29x4237, o29x4733, o29x4238,
   o29x4319, o29x4226, o29x4744, o29x4662, o29x4120, o29x4692, o29x4693, o29x4125, o29x4310,
   o29x4290, o29x4630, o29x4665, o29x4731, o29x4734, o29x4764, o29x4287, o29x4132] q29x3f3_part_0174
    q29x3f3_part_0179 q29x3f3_part_0184 q29x3f3_part_0185)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0187 : Tree := (.split [o29x4288, o29x4328, o29x4681,
    o29x3828, o29x4139, o29x4292, o29x4202, o29x4269,
   o29x4261, o29x4694, o29x3833, o29x4350, o29x4351, o29x4324, o29x4279, o29x3892, o29x4669,
   o29x4670, o29x4302, o29x4646, o29x3855, o29x4353, o29x4291, o29x4619, o29x4218, o29x4695,
   o29x4696, o29x4697, o29x4698, o29x4162, o29x4699, o29x4658, o29x4167, o29x4700, o29x4701,
   o29x4702, o29x4317, o29x4703, o29x4318, o29x4704, o29x4705, o29x3849, o29x4071, o29x4320,
   o29x4180, o29x4706, o29x4264, o29x3905, o29x4673, o29x4190, o29x4326, o29x4632, o29x4707,
   o29x4708] q29x3f3_part_0127 q29x3f3_part_0148 q29x3f3_part_0169 q29x3f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x3f3_part_0188 : Tree := (.split [] q29x3f3_part_0000 q29x3f3_part_0025
    q29x3f3_part_0106 q29x3f3_part_0187)

/-- Generated certificate tree. -/
noncomputable def q29x3f3 : Tree := q29x3f3_part_0188
theorem okq29x3f3 : (covered 29 dirs29 (1, 2, 4) (0, -1, 0) (1, 0, 1) q29x3f3 |||
  (sunMask% [
      "1408z184/1z217/904z11/4100000004z1331/40008z1436/2z78/302501z13/204000009404z3",
      "0/az10/80800001z29/206a004z19/1a801z29/1400a8010001002000004z155/10600120c0024",
      "z28/20012z28/1z450/1025z23/94z32/az10/8z131/604z30/81000002z221/8z222/50000180",
      "0cz12/3z31/4z37/68004z12/2001z14/8z162/400000100002z11/3z126/1001z100/2z17/2z1",
      "3/108z14/1z85/cz26/1z17/1000000024012z28/4z67/2z36/500001z12/1z182/904c8z15/2z",
      "12/1z21/200000004z61/28001080410000020048002z267/80004000001z87/401z64/1004z13",
      "/1z143/14z18/8210c00000001086z43/2z138/44z18/89z20/24z16/1z445/201001z467/80c8",
      "z16/19z38/90002z209/2z37/220004z28/8001z21/4z63/8044208z15/84z42/8z11/208z233/",
      "8044z35/208z23/221z16/10000200000100008z23/1048z72/4z82/88z28/4z155/1z67/1z38/",
      "4022z17/1z11/44z28/2z156/8z288/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
