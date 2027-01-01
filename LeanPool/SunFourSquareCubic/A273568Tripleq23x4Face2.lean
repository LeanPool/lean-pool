/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x4f2` for the tripleq23x4face2 case. -/
noncomputable def q23x4f2_part_0000 : Tree := (.leaf [o23x4066, o23x4058, o23x3993,
    o23x4068, o23x4069])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0001 : Tree := (.leaf [o23x4082,o23x4081,o23x3993,o23x4051])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0002 : Tree := (.leaf [o23x4082,o23x4502])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0003 : Tree := (.leaf [o23x4082,o23x4502,o23x4069])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0004 : Tree := (.split [o23x4218, o23x4057, o23x3962,
    o23x4060, o23x4205,
    o23x3983, o23x4319, o23x4062, o23x3995, o23x3999, o23x4070, o23x4072, o23x4006]
    q23x4f2_part_0000 q23x4f2_part_0001 q23x4f2_part_0002 q23x4f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0005 : Tree := (.leaf [o23x3953, o23x4060, o23x4051,
    o23x4070])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0006 : Tree := (.leaf [o23x3953,o23x4186])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0007 : Tree := (.leaf [o23x4502,o23x4051,o23x4070])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0008 : Tree := (.leaf [o23x4502,o23x4060])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0009 : Tree := (.split [o23x4082, o23x4078, o23x4081,
    o23x3962, o23x4686, o23x3983, o23x3993, o23x4062,
   o23x3995, o23x4080] q23x4f2_part_0005 q23x4f2_part_0006 q23x4f2_part_0007 q23x4f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0010 : Tree := (.leaf [o23x4580, o23x4060])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0011 : Tree := (.leaf [o23x3962,o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0012 : Tree := (.leaf [o23x4580,o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0013 : Tree := (.leaf [o23x4066,o23x4060,o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0014 : Tree := (.split [o23x4082, o23x4502, o23x4081,
    o23x4687, o23x3983, o23x4062, o23x3995, o23x4070,
   o23x4072] q23x4f2_part_0010 q23x4f2_part_0011 q23x4f2_part_0012 q23x4f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0015 : Tree := (.leaf [o23x4218,
   o23x4069])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0016 : Tree := (.leaf [o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0017 : Tree := (.leaf [o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0018 : Tree := (.leaf [o23x4214,o23x4069])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0019 : Tree := (.split [o23x4082, o23x4502, o23x4066,
    o23x4687, o23x4060, o23x4067, o23x4062] q23x4f2_part_0015 q23x4f2_part_0016 q23x4f2_part_0017
    q23x4f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0020 : Tree := (.split [o23x4016, o23x3955, o23x4018,
    o23x4020, o23x4021, o23x4679, o23x4128,
    o23x4316, o23x3959, o23x3960, o23x4680, o23x4025, o23x4059, o23x3963, o23x3964, o23x3965,
    o23x3966, o23x3968, o23x4027, o23x3971, o23x4029, o23x4030, o23x3972, o23x4681, o23x4032,
    o23x4033, o23x4152, o23x4035, o23x3975, o23x4168, o23x4227, o23x4682, o23x4683, o23x4628,
    o23x4684, o23x4044, o23x4061, o23x4685, o23x4046, o23x3994, o23x4001, o23x4588, o23x4065,
    o23x4053, o23x4055, o23x4012] q23x4f2_part_0004 q23x4f2_part_0009 q23x4f2_part_0014
    q23x4f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0021 : Tree := (.leaf [o23x3953, o23x4052])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0022 : Tree := (.leaf [o23x3953,o23x4174])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0023 : Tree := (.leaf [o23x4502,o23x4174,o23x4690])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0024 : Tree := (.leaf [o23x4502,o23x4065,o23x4051])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0025 : Tree := (.split [o23x4679, o23x4059,
   o23x3962, o23x3964, o23x3965, o23x3967, o23x4317, o23x3972, o23x3975, o23x4683, o23x3981,
   o23x3983, o23x4044, o23x3993, o23x4172] q23x4f2_part_0021 q23x4f2_part_0022 q23x4f2_part_0023
    q23x4f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0026 : Tree := (.leaf [o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0027 : Tree := (.leaf [o23x4188,o23x3967,o23x4328])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0028 : Tree := (.leaf [o23x4504,o23x4188,o23x4328])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0029 : Tree := (.leaf [o23x4502,o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0030 : Tree := (.split [o23x3953, o23x4184, o23x4182,
    o23x4327, o23x4124, o23x3962, o23x4174, o23x3964,
   o23x3965, o23x4535, o23x3975, o23x4329, o23x4690, o23x4240] q23x4f2_part_0026 q23x4f2_part_0027
    q23x4f2_part_0028 q23x4f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0031 : Tree := (.leaf [o23x3962, o23x3965])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0032 : Tree := (.leaf [o23x3962,o23x3965,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0033 : Tree := (.leaf [o23x4683,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0034 : Tree := (.leaf [o23x4693,o23x4683])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0035 : Tree := (.split [o23x4502, o23x4184, o23x4679,
    o23x4327, o23x4504, o23x4188, o23x4691, o23x4174,
   o23x4328, o23x4681, o23x4121, o23x4690, o23x4692] q23x4f2_part_0031 q23x4f2_part_0032
    q23x4f2_part_0033 q23x4f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0036 : Tree := (.leaf [o23x4687, o23x3962, o23x3965,
    o23x3983, o23x4070])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0037 : Tree := (.leaf [o23x4154,o23x3962,o23x3965,o23x4694])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0038 : Tree := (.leaf [o23x4154,o23x4687,o23x4505,o23x4694])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0039 : Tree := (.leaf
    [o23x4687,o23x4505,o23x3983,o23x4070,o23x4694])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0040 : Tree := (.split [o23x4502, o23x4679, o23x4691,
    o23x3964, o23x3972, o23x4681, o23x4584, o23x3975,
   o23x4683, o23x4692] q23x4f2_part_0036 q23x4f2_part_0037 q23x4f2_part_0038 q23x4f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0041 : Tree := (.split [o23x4082, o23x4016, o23x4018,
    o23x4078, o23x4081, o23x4020, o23x4021, o23x3958,
   o23x4086, o23x4316, o23x3959, o23x4688, o23x3960, o23x4025, o23x3963, o23x3968, o23x3971,
   o23x4029, o23x4152, o23x4035, o23x4168, o23x4186, o23x4682, o23x4061, o23x4360, o23x4230,
   o23x3995, o23x4177, o23x4326, o23x4689, o23x4080, o23x4012] q23x4f2_part_0025 q23x4f2_part_0030
    q23x4f2_part_0035 q23x4f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0042 : Tree := (.leaf [o23x3964, o23x4689])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0043 : Tree := (.leaf [o23x4154,o23x4689])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0044 : Tree := (.leaf [o23x4154,o23x4693,o23x4689])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0046 : Tree := (.split [o23x4016, o23x4680, o23x3963,
    o23x4682,
   o23x4707, o23x3995, o23x4070] q23x4f2_part_0042 q23x4f2_part_0043 q23x4f2_part_0044
    q23x4f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0047 : Tree := (.leaf [o23x4184, o23x4121])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0048 : Tree := (.leaf [o23x4184,o23x4328,o23x4121])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0049 : Tree := (.leaf [o23x4184,o23x4328])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0050 : Tree := (.leaf [o23x4184])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0051 : Tree := (.split [o23x4016, o23x4154, o23x3963,
    o23x4029, o23x4693, o23x4682, o23x3995, o23x4689,
   o23x4012] q23x4f2_part_0047 q23x4f2_part_0048 q23x4f2_part_0049 q23x4f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0052 : Tree := (.leaf [o23x4016, o23x4680, o23x4709])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0053 : Tree := (.leaf [o23x4016,o23x4328,o23x4029])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0054 : Tree := (.leaf [o23x4710,o23x4709,o23x4328])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0055 : Tree := (.leaf [o23x4710,o23x4711,o23x4709,o23x4712])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0056 : Tree := (.split [o23x4154, o23x4174, o23x4317,
    o23x4506, o23x4708, o23x4583, o23x4693, o23x4633,
   o23x3995, o23x4012] q23x4f2_part_0052 q23x4f2_part_0053 q23x4f2_part_0054 q23x4f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0057 : Tree := (.leaf [o23x3995])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0058 : Tree := (.leaf [o23x4154,o23x3995])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0059 : Tree := (.leaf [o23x4710,o23x4154,o23x4620,o23x4714])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0060 : Tree := (.leaf [o23x4620,o23x4714])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0061 : Tree := (.split
    [o23x4016,o23x4580,o23x4711,o23x4680,o23x4709,o23x4713] q23x4f2_part_0057 q23x4f2_part_0058
    q23x4f2_part_0059 q23x4f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0062 : Tree := (.split [o23x4082, o23x4502, o23x4695,
    o23x4018, o23x4696, o23x4078, o23x4081, o23x4020,
   o23x4021, o23x4679, o23x4316, o23x4691, o23x4688, o23x4025, o23x3968, o23x4505, o23x4535,
   o23x4697, o23x4698, o23x4681, o23x4584, o23x4699, o23x4152, o23x4035, o23x4168, o23x4700,
   o23x4683, o23x4701, o23x4349, o23x4061, o23x4360, o23x4685, o23x4702, o23x4703, o23x4704,
   o23x4705, o23x4706, o23x4692, o23x4694] q23x4f2_part_0046 q23x4f2_part_0051 q23x4f2_part_0056
    q23x4f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0063 : Tree := (.leaf [o23x3964])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0064 : Tree := (.leaf [o23x3964,o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0065 : Tree := (.leaf [o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0066 : Tree := (.leaf [o23x3964,o23x4584,o23x4718])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0067 : Tree := (.split [o23x4082,
   o23x4066, o23x4711, o23x4316, o23x4214, o23x4069, o23x4062] q23x4f2_part_0063 q23x4f2_part_0064
    q23x4f2_part_0065 q23x4f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0068 : Tree := (.leaf [o23x4066, o23x4711, o23x3964])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0069 : Tree := (.leaf [o23x3964,o23x3995])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0070 : Tree := (.leaf [o23x4711,o23x3995])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0071 : Tree := (.leaf [o23x4066,o23x4711])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0072 : Tree := (.split [o23x4082, o23x4081, o23x4316,
    o23x3968, o23x3971, o23x4584, o23x4152, o23x4062] q23x4f2_part_0068 q23x4f2_part_0069
    q23x4f2_part_0070 q23x4f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0073 : Tree := (.leaf [o23x4062])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0074 : Tree := (.leaf [o23x4535])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0075 : Tree := (.leaf [o23x4535,o23x4077])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0076 : Tree := (.leaf [o23x4077,o23x4062])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0077 : Tree := (.split
    [o23x4082,o23x4066,o23x4081,o23x4711,o23x4316,o23x4584] q23x4f2_part_0073 q23x4f2_part_0074
    q23x4f2_part_0075 q23x4f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0078 : Tree := (.leaf [o23x4082, o23x4519, o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0079 : Tree := (.leaf [o23x4082,o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0080 : Tree := (.leaf
    [o23x4519,o23x4081,o23x4316,o23x4620,o23x4723])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0081 : Tree := (.leaf [o23x4519,o23x4724,o23x4620,o23x4625])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0082 : Tree := (.split [o23x4719, o23x4711, o23x4584,
    o23x4214, o23x4077, o23x4383, o23x4720, o23x4721,
   o23x4062, o23x4722, o23x4004, o23x4388] q23x4f2_part_0078 q23x4f2_part_0079 q23x4f2_part_0080
    q23x4f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0083 : Tree := (.split [o23x4016, o23x4502, o23x4580,
    o23x4126, o23x4018, o23x4020, o23x4021, o23x4679,
   o23x4128, o23x4687, o23x4715, o23x4691, o23x4688, o23x3960, o23x4680, o23x4025, o23x4379,
   o23x4542, o23x3972, o23x4681, o23x4205, o23x3975, o23x4067, o23x4683, o23x4684, o23x4707,
   o23x4716, o23x4360, o23x4046, o23x4047, o23x4369, o23x3994, o23x4717, o23x4588, o23x4070,
   o23x4692, o23x4116, o23x4072, o23x4055, o23x4713, o23x4376, o23x4012] q23x4f2_part_0067
    q23x4f2_part_0072 q23x4f2_part_0077 q23x4f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0084 : Tree := (.split [o23x4015, o23x4017, o23x4019,
    o23x4056, o23x4022, o23x4026, o23x3974,
    o23x4669, o23x4670, o23x4158, o23x4036, o23x4037, o23x4038, o23x4039, o23x4041, o23x4043,
    o23x4045, o23x3985, o23x3991, o23x4671, o23x4048, o23x4063, o23x4171, o23x4672, o23x4064,
    o23x4673, o23x4000, o23x4372, o23x4674, o23x4675, o23x4676, o23x4010, o23x4677, o23x4678,
    o23x4014] q23x4f2_part_0020 q23x4f2_part_0041 q23x4f2_part_0062 q23x4f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0085 : Tree := (.leaf [o23x3967, o23x4075, o23x4179])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0086 : Tree := (.leaf [o23x4075,o23x4179])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0087 : Tree := (.leaf [o23x4504,o23x4179])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0088 : Tree := (.leaf [o23x4504,o23x4038])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0089 : Tree := (.split [o23x4015, o23x4178,
   o23x4219, o23x3959, o23x4289, o23x3965, o23x4736] q23x4f2_part_0085 q23x4f2_part_0086
    q23x4f2_part_0087 q23x4f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0090 : Tree := (.leaf [o23x4504,
   o23x3959, o23x4736])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0091 : Tree := (.leaf [o23x4350,o23x4504,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0092 : Tree := (.leaf [o23x4350,o23x4504,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0093 : Tree := (.leaf [o23x4350,o23x4504])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0094 : Tree := (.split [o23x4178, o23x4313, o23x4219,
    o23x4124, o23x4289, o23x3965, o23x4098] q23x4f2_part_0090 q23x4f2_part_0091 q23x4f2_part_0092
    q23x4f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0095 : Tree := (.leaf [o23x4098])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0096 : Tree := (.leaf [o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0097 : Tree := (.leaf [o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0099 : Tree := (.split
    [o23x4178,o23x4313,o23x4350,o23x4219,o23x4504,o23x4187,o23x4737] q23x4f2_part_0095
    q23x4f2_part_0096 q23x4f2_part_0097 q23x4f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0100 : Tree := (.leaf [o23x3959,
   o23x4289, o23x3965, o23x4736])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0101 : Tree := (.leaf [o23x3959,o23x4289,o23x3965])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0102 : Tree := (.leaf [o23x4178,o23x4505,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0103 : Tree := (.leaf
    [o23x3959,o23x4505,o23x4683,o23x4692,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0104 : Tree := (.split [o23x4015, o23x4350, o23x4020,
    o23x4504, o23x4038, o23x4682, o23x4738] q23x4f2_part_0100 q23x4f2_part_0101 q23x4f2_part_0102
    q23x4f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0105 : Tree := (.split [o23x4016, o23x4184, o23x4017,
   o23x4081, o23x4019, o23x3957, o23x3958, o23x4086, o23x4288, o23x4316, o23x4025, o23x3963,
   o23x4026, o23x4029, o23x4037, o23x4735, o23x4043, o23x4121, o23x4045, o23x4266, o23x4048,
   o23x3993, o23x3995, o23x4705, o23x4690, o23x4689, o23x4240] q23x4f2_part_0089 q23x4f2_part_0094
    q23x4f2_part_0099 q23x4f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0106 : Tree := (.leaf [o23x4098])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0107 : Tree := (.leaf [o23x4223])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0109 : Tree := (.leaf [o23x4098])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0110 : Tree := (.split [o23x4504] q23x4f2_part_0106
    q23x4f2_part_0107 q23x4f2_part_0108 q23x4f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0115 : Tree := (.split [o23x4504,o23x3967] q23x4f2_part_0111
    q23x4f2_part_0112 q23x4f2_part_0113 q23x4f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0120 : Tree := (.split [o23x4504,o23x3967] q23x4f2_part_0116
    q23x4f2_part_0117 q23x4f2_part_0118 q23x4f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0123 : Tree := (.leaf [o23x4483])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0125 : Tree := (.split [o23x4504] q23x4f2_part_0121
    q23x4f2_part_0122 q23x4f2_part_0123 q23x4f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0126 : Tree := (.split [o23x4178, o23x4016, o23x4313,
    o23x4350, o23x4019, o23x4219, o23x3956, o23x4739,
   o23x3958, o23x4288, o23x4316, o23x4087, o23x4334, o23x4125, o23x4187, o23x4737, o23x4226,
   o23x4740, o23x4121, o23x4266, o23x4153, o23x4374] q23x4f2_part_0110 q23x4f2_part_0115
    q23x4f2_part_0120 q23x4f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0127 : Tree := (.leaf [o23x4016, o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0128 : Tree := (.leaf [o23x4016,o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0129 : Tree := (.leaf [o23x4415,o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0130 : Tree := (.leaf [o23x4415,o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0131 : Tree := (.split [o23x4219, o23x3958, o23x4316,
    o23x4022, o23x4087, o23x4187,
   o23x4742, o23x4405, o23x4226] q23x4f2_part_0127 q23x4f2_part_0128 q23x4f2_part_0129
    q23x4f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0132 : Tree := (.leaf [o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0133 : Tree := (.leaf [o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0134 : Tree := (.leaf [o23x4526,o23x3984])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0135 : Tree := (.leaf [o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0136 : Tree := (.split [o23x4415, o23x4351, o23x4503,
    o23x4022, o23x4087, o23x4187, o23x4405, o23x4743,
   o23x4374] q23x4f2_part_0132 q23x4f2_part_0133 q23x4f2_part_0134 q23x4f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0137 : Tree := (.leaf [o23x4022, o23x4087,
   o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0138 : Tree := (.leaf [o23x4022,o23x4087,o23x4187,o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0139 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0140 : Tree := (.leaf [o23x4526])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0141 : Tree := (.split [o23x4415, o23x4351, o23x4503,
    o23x4405, o23x4661, o23x4744] q23x4f2_part_0137 q23x4f2_part_0138 q23x4f2_part_0139
    q23x4f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0142 : Tree := (.leaf [o23x4316,o23x3963,o23x4038])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0143 : Tree := (.leaf [o23x4022,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0144 : Tree := (.leaf [o23x4038,o23x4661])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0145 : Tree := (.leaf [o23x4038,o23x4251])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0146 : Tree := (.split
    [o23x4415,o23x4688,o23x4026,o23x4745,o23x4746] q23x4f2_part_0142 q23x4f2_part_0143
    q23x4f2_part_0144 q23x4f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0147 : Tree := (.split [o23x4178, o23x4695, o23x4313,
    o23x4710, o23x4017, o23x4343, o23x4350, o23x4724,
   o23x4504, o23x4288, o23x4334, o23x4737, o23x4536, o23x4483, o23x4168, o23x4740, o23x4266,
   o23x4677, o23x4741] q23x4f2_part_0131 q23x4f2_part_0136 q23x4f2_part_0141 q23x4f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0148 : Tree := (.leaf [o23x4015, o23x4502, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0149 : Tree := (.leaf [o23x4015,o23x4020,o23x4187,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0150 : Tree := (.leaf [o23x4015,o23x4502])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0151 : Tree := (.leaf [o23x4015,o23x4502,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0152 : Tree := (.split [o23x4016, o23x4184, o23x4696,
    o23x4019, o23x3957, o23x4086, o23x4026,
   o23x4505, o23x4029, o23x4681, o23x4693, o23x4121, o23x4045, o23x4048, o23x3995, o23x4705,
   o23x4692] q23x4f2_part_0148 q23x4f2_part_0149 q23x4f2_part_0150 q23x4f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0153 : Tree := (.leaf [o23x4219, o23x4187, o23x4098])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0154 : Tree := (.leaf [o23x4219,o23x4334,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0155 : Tree := (.leaf [o23x4415,o23x4710,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0156 : Tree := (.leaf [o23x4710,o23x4696,o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0157 : Tree := (.split [o23x4178, o23x4016, o23x4313,
    o23x3958, o23x4737, o23x4043, o23x4121, o23x4153] q23x4f2_part_0153 q23x4f2_part_0154
    q23x4f2_part_0155 q23x4f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0158 : Tree := (.leaf [o23x4178, o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0159 : Tree := (.leaf [o23x4178,o23x4745])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0160 : Tree := (.leaf [o23x4178,o23x4745])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0161 : Tree := (.leaf [o23x4502,o23x4709,o23x4037,o23x4745])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0162 : Tree := (.split [o23x4415, o23x4313, o23x4710,
    o23x4343, o23x4696, o23x4334, o23x4026, o23x4505,
   o23x4737, o23x4029, o23x4708, o23x4483, o23x4693, o23x4749] q23x4f2_part_0158 q23x4f2_part_0159
    q23x4f2_part_0160 q23x4f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0163 : Tree := (.leaf [o23x4015, o23x4016, o23x4681])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0164 : Tree := (.leaf [o23x4415,o23x4184])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0165 : Tree := (.leaf [o23x4415,o23x4709])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0166 : Tree := (.leaf [o23x4415,o23x4709,o23x4681])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0167 : Tree := (.split [o23x4502, o23x4710, o23x4343,
    o23x4696, o23x4019, o23x4506, o23x4708, o23x4693,
   o23x4037, o23x4168, o23x4487, o23x4048, o23x4705, o23x4692, o23x4750, o23x4713, o23x4677]
    q23x4f2_part_0163 q23x4f2_part_0164 q23x4f2_part_0165 q23x4f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0168 : Tree := (.split [o23x4695, o23x4017, o23x4350,
    o23x4081, o23x4504, o23x4288, o23x4316, o23x4688,
   o23x4698, o23x4584, o23x4536, o23x4742, o23x4747, o23x4038, o23x4740, o23x4683, o23x4586,
   o23x4360, o23x3991, o23x4538, o23x4738, o23x4498, o23x4373, o23x4325, o23x4251, o23x4748,
   o23x4013] q23x4f2_part_0152 q23x4f2_part_0157 q23x4f2_part_0162 q23x4f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0169 : Tree := (.split [o23x4082, o23x4083, o23x4283,
    o23x4154, o23x4078, o23x4056, o23x4182, o23x4327,
   o23x4336, o23x4188, o23x4204, o23x4725, o23x4174, o23x4324, o23x4328, o23x4726, o23x3968,
   o23x4189, o23x4535, o23x4317, o23x4697, o23x4669, o23x4727, o23x4699, o23x4036, o23x4332,
   o23x4728, o23x4729, o23x4329, o23x4248, o23x4181, o23x4061, o23x4255, o23x4319, o23x4730,
   o23x4170, o23x4704, o23x4731, o23x4673, o23x4177, o23x4147, o23x4123, o23x4732, o23x4005,
   o23x4054, o23x4733, o23x4694, o23x4010, o23x4734] q23x4f2_part_0105 q23x4f2_part_0126
    q23x4f2_part_0147 q23x4f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0170 : Tree := (.leaf [o23x4019, o23x4715,
   o23x4288, o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0171 : Tree := (.leaf [o23x4288,o23x4316,o23x4204,o23x4745])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0172 : Tree := (.leaf [o23x4768,o23x4288,o23x4745])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0173 : Tree := (.leaf
    [o23x4711,o23x4715,o23x4681,o23x4048,o23x4769])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0174 : Tree := (.split [o23x4056, o23x4679, o23x4709,
    o23x4725, o23x4174, o23x3968, o23x4718, o23x4061,
   o23x4767, o23x4704, o23x4673, o23x4674, o23x4325, o23x4013] q23x4f2_part_0170 q23x4f2_part_0171
    q23x4f2_part_0172 q23x4f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0175 : Tree := (.leaf [o23x4316, o23x4204, o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0176 : Tree := (.leaf [o23x4178,o23x4204])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0177 : Tree := (.leaf [o23x4178,o23x4422])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0178 : Tree := (.leaf [o23x4718,o23x4767,o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0179 : Tree := (.split [o23x4313, o23x4056, o23x4288,
    o23x4725, o23x4174, o23x4770, o23x3968, o23x4029,
   o23x4546, o23x4745, o23x4061, o23x4704, o23x4771, o23x4673, o23x4177, o23x4251] q23x4f2_part_0175
    q23x4f2_part_0176 q23x4f2_part_0177 q23x4f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0180 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0181 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0182 : Tree := (.split [o23x4502, o23x4696, o23x4078,
    o23x4688, o23x4079,
   o23x4505, o23x4317, o23x4708, o23x4727, o23x4762, o23x4483, o23x4693, o23x4038, o23x4763,
   o23x4764, o23x4701, o23x4487, o23x4360, o23x4765, o23x4730, o23x4492, o23x4766, o23x4713]
    q23x4f2_part_0174 q23x4f2_part_0179 q23x4f2_part_0180 q23x4f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0183 : Tree := (.leaf [o23x4204, o23x4688, o23x4492,
    o23x4251])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0184 : Tree := (.leaf
    [o23x4204,o23x4688,o23x4526,o23x4661,o23x4741])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0185 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0186 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0187 : Tree := (.split [o23x4056,
   o23x4168, o23x4038, o23x4704] q23x4f2_part_0183 q23x4f2_part_0184 q23x4f2_part_0185
    q23x4f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0188 : Tree := (.leaf [o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0189 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0190 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0191 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0192 : Tree := (.split [o23x4273, o23x4503, o23x4056,
    o23x3968, o23x4526, o23x4168, o23x4061, o23x4661,
   o23x4741] q23x4f2_part_0188 q23x4f2_part_0189 q23x4f2_part_0190 q23x4f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0193 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0194 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0195 : Tree := (.split [o23x4178, o23x4313, o23x4580,
    o23x4696, o23x4078, o23x4288, o23x4770, o23x4737,
   o23x4317, o23x4727, o23x4483, o23x4693, o23x4745, o23x4730, o23x4744] q23x4f2_part_0187
    q23x4f2_part_0192 q23x4f2_part_0193 q23x4f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0196 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0197 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0198 : Tree := (.split [o23x4415, o23x4466, o23x4695,
    o23x4710, o23x4154, o23x4017, o23x4343, o23x4350,
   o23x4155, o23x4751, o23x4428, o23x4026, o23x4582, o23x4698, o23x4506, o23x4507, o23x4583,
   o23x4536, o23x4699, o23x4747, o23x4332, o23x4752, o23x4753, o23x4754, o23x4586, o23x4114,
   o23x4181, o23x4714, o23x4755, o23x4756, o23x4757, o23x4758, o23x4750, o23x4759, o23x4677,
   o23x4678, o23x4760, o23x4761] q23x4f2_part_0182 q23x4f2_part_0195 q23x4f2_part_0196
    q23x4f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0199 : Tree := (.leaf [o23x4016, o23x4625, o23x4216,
    o23x4205, o23x4602, o23x3991, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0200 : Tree := (.leaf
    [o23x4016,o23x4696,o23x4081,o23x4156,o23x4602,o23x3991,o23x4047,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0201 : Tree := (.leaf
    [o23x4696,o23x4336,o23x4625,o23x3991,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0202 : Tree := (.leaf [o23x4409,o23x4016,o23x4625,o23x4602])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0203 : Tree := (.split [o23x4695, o23x4519,
   o23x4019, o23x4379, o23x4038, o23x4792, o23x4383, o23x4793, o23x4794, o23x4677] q23x4f2_part_0199
    q23x4f2_part_0200 q23x4f2_part_0201 q23x4f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0204 : Tree := (.leaf [o23x4016, o23x3960, o23x4473,
    o23x4152,
   o23x4796, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0205 : Tree := (.leaf
    [o23x4016,o23x4506,o23x4152,o23x4796,o23x4714,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0206 : Tree := (.leaf [o23x4501,o23x4473])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0207 : Tree := (.leaf [o23x4473,o23x4506,o23x4714])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0208 : Tree := (.split [o23x4695, o23x4696, o23x4081,
    o23x4019, o23x4795, o23x4038, o23x4383, o23x4045,
   o23x3991, o23x4723, o23x4341, o23x4677] q23x4f2_part_0204 q23x4f2_part_0205 q23x4f2_part_0206
    q23x4f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0209 : Tree := (.leaf [o23x4379])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0210 : Tree := (.leaf [o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0212 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0213 : Tree := (.split [o23x4501, o23x4695, o23x4518,
    o23x4696, o23x4336, o23x4795, o23x4797, o23x4723] q23x4f2_part_0209 q23x4f2_part_0210
    q23x4f2_part_0211 q23x4f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0214 : Tree := (.leaf [o23x3954, o23x4019, o23x4379,
    o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0215 : Tree := (.leaf
    [o23x4695,o23x4019,o23x4336,o23x4379,o23x4677])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0216 : Tree := (.leaf [o23x4501,o23x4540,o23x4695])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0217 : Tree := (.leaf [o23x4501,o23x4540,o23x4637])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0218 : Tree := (.split [o23x4409, o23x4519, o23x4696,
    o23x4506, o23x4625, o23x4597, o23x4216, o23x4038,
   o23x4045, o23x4794, o23x4750] q23x4f2_part_0214 q23x4f2_part_0215 q23x4f2_part_0216
    q23x4f2_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0219 : Tree := (.split [o23x4015, o23x4719, o23x4784,
    o23x4580, o23x4126, o23x4724, o23x4021,
   o23x4785, o23x4128, o23x4786, o23x4658, o23x4022, o23x4680, o23x4545, o23x4620, o23x4026,
   o23x4475, o23x4262, o23x4681, o23x4091, o23x3974, o23x4094, o23x4670, o23x4158, o23x4787,
   o23x4382, o23x4036, o23x3975, o23x4067, o23x4214, o23x4077, o23x4788, o23x4039, o23x4720,
   o23x4684, o23x4716, o23x4721, o23x4685, o23x4046, o23x4789, o23x4671, o23x4048, o23x4790,
   o23x4064, o23x4102, o23x4676, o23x4160, o23x4791, o23x4663] q23x4f2_part_0203 q23x4f2_part_0208
    q23x4f2_part_0213 q23x4f2_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0220 : Tree := (.leaf [o23x4082, o23x4018,
   o23x4152])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0221 : Tree := (.leaf [o23x4501,o23x4518])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0222 : Tree := (.leaf [o23x4501,o23x4518])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0223 : Tree := (.leaf [o23x4501,o23x4784])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0224 : Tree := (.split [o23x4015, o23x4330, o23x4580,
    o23x4017, o23x4081, o23x4724, o23x4019, o23x4020, o23x4022,
   o23x4680, o23x4025, o23x4156, o23x4620, o23x4697, o23x4262, o23x4032, o23x3975, o23x4168,
   o23x4788, o23x4041, o23x4045, o23x4721, o23x4685, o23x4790] q23x4f2_part_0220 q23x4f2_part_0221
    q23x4f2_part_0222 q23x4f2_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0225 : Tree := (.leaf [o23x4018, o23x4316, o23x4620,
    o23x4045])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0226 : Tree := (.leaf [o23x4018,o23x4316,o23x4705])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0227 : Tree := (.leaf [o23x4620])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0228 : Tree := (.leaf [o23x4501,o23x4518])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0229 : Tree := (.split [o23x4415, o23x4082, o23x4154,
    o23x4017, o23x4350, o23x4078, o23x4081, o23x4019,
   o23x4725, o23x3968, o23x4317, o23x4697, o23x4727, o23x4037, o23x4673, o23x4759] q23x4f2_part_0225
    q23x4f2_part_0226 q23x4f2_part_0227 q23x4f2_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0230 : Tree := (.leaf [o23x3968])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0231 : Tree := (.leaf [o23x3968])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0232 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0233 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0234 : Tree := (.split [o23x4501, o23x4415, o23x4466,
    o23x4518, o23x4343, o23x4350, o23x4081, o23x4620,
   o23x4475] q23x4f2_part_0230 q23x4f2_part_0231 q23x4f2_part_0232 q23x4f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0235 : Tree := (.leaf [o23x4330, o23x4784, o23x4025])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0236 : Tree := (.leaf [o23x4466,o23x4350,o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0237 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0238 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0239 : Tree := (.split [o23x4501, o23x4015, o23x4518,
    o23x4019, o23x4024, o23x4803, o23x4620, o23x4091,
   o23x4788, o23x4041, o23x4790] q23x4f2_part_0235 q23x4f2_part_0236 q23x4f2_part_0237
    q23x4f2_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0240 : Tree := (.split [o23x4201, o23x4695, o23x4710,
    o23x4696, o23x4261, o23x4785, o23x4336, o23x4786,
   o23x4712, o23x4795, o23x4026, o23x4621, o23x3970, o23x4623, o23x4506, o23x4681, o23x4583,
   o23x4093, o23x4670, o23x4158, o23x4747, o23x4787, o23x4718, o23x4038, o23x4039, o23x4684,
   o23x4701, o23x4716, o23x4798, o23x4799, o23x4796, o23x4703, o23x4800, o23x4671, o23x4633,
   o23x4048, o23x4714, o23x4731, o23x4797, o23x4723, o23x4102, o23x4674, o23x4801, o23x4325,
   o23x4769, o23x4758, o23x4802, o23x4009, o23x4676, o23x4750, o23x4677, o23x4678] q23x4f2_part_0224
    q23x4f2_part_0229 q23x4f2_part_0234 q23x4f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0241 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0242 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0243 : Tree := (.split [o23x4502, o23x4711, o23x4056,
    o23x4679, o23x4715, o23x4691, o23x4688, o23x4532,
   o23x4709, o23x4726, o23x4125, o23x4772, o23x4698, o23x4584, o23x4119, o23x4763, o23x4683,
   o23x4352, o23x4773, o23x4774, o23x4754, o23x4114, o23x4181, o23x4775, o23x4767, o23x4607,
   o23x4702, o23x4704, o23x4100, o23x4776, o23x4777, o23x4778, o23x4722, o23x4588, o23x4779,
   o23x4692, o23x4116, o23x4072, o23x4780, o23x4781, o23x4614, o23x4766, o23x4713, o23x4782,
   o23x4783] q23x4f2_part_0219 q23x4f2_part_0240 q23x4f2_part_0241 q23x4f2_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x4f2_part_0244 : Tree := (.split [] q23x4f2_part_0084 q23x4f2_part_0169
    q23x4f2_part_0198 q23x4f2_part_0243)

/-- Generated certificate tree. -/
noncomputable def q23x4f2 : Tree := q23x4f2_part_0244
theorem okq23x4f2 : (covered 23 dirs23 (2, 1, 4) (0, 1, 0) (1, 0, 1) q23x4f2 |||
  (sunMask% [
      "8z29/8z120/71031022008z131/2z330/cz15/2z124/1z513/122z35/220000000004z330/4z13",
      "7/15z136/8z15/22z410/60000000008z460/8z313/8z18/3002000008210002z105/4z16/1052",
      "z10/52z15/190802z41/9090212000000002z11/2z289/8z28/4z58/10022z10/22z24/4000008",
      "z30/8010002z102/4z102/162z19/22z114/1z34/4404z12/4040101z11/1z21/8z32/1z49/48z",
      "14/84z14/200080000006z334/1z192/1440200000000040000008z11/1z16/41z31/4z68/4z17",
      "/8z82/2z32/18z22/8z181/918024000000000e0000001008z333/400000002z69/1z32/8z13/1",
      "8z22/8z215/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
