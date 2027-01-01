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


/-- Subdivision tree `q23x4f4` for the tripleq23x4face4 case. -/
noncomputable def q23x4f4_part_0000 : Tree := (.leaf [o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0001 : Tree := (.leaf [o23x3977,o23x4074,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0003 : Tree := (.leaf [o23x4074,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0004 : Tree := (.split [o23x4681, o23x4043, o23x4068,
    o23x4006] q23x4f4_part_0000 q23x4f4_part_0001 q23x4f4_part_0002 q23x4f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0005 : Tree := (.leaf [o23x3967,o23x3977])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0006 : Tree := (.leaf [o23x3967,o23x3977])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0007 : Tree := (.leaf [o23x4681])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0008 : Tree := (.leaf [o23x3977])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0009 : Tree := (.split
    [o23x4214,o23x4074,o23x4686,o23x4206,o23x3993] q23x4f4_part_0005 q23x4f4_part_0006
    q23x4f4_part_0007 q23x4f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0010 : Tree := (.leaf [o23x4502,o23x4679])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0011 : Tree := (.leaf [o23x4006])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0012 : Tree := (.leaf [o23x4502,o23x4679])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0013 : Tree := (.leaf [o23x4502])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0014 : Tree := (.split [o23x4681,o23x4214,o23x4043]
    q23x4f4_part_0010 q23x4f4_part_0011 q23x4f4_part_0012 q23x4f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0015 : Tree := (.leaf [o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0016 : Tree := (.leaf [o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0018 : Tree := (.leaf [o23x4354,o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0019 : Tree := (.split [o23x4681,o23x4214,o23x4206]
    q23x4f4_part_0015 q23x4f4_part_0016 q23x4f4_part_0017 q23x4f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0020 : Tree := (.split [o23x4015, o23x4016, o23x4218,
    o23x3955, o23x4018, o23x4019, o23x4021,
    o23x4058, o23x4022, o23x4023, o23x3964, o23x3965, o23x4026, o23x3972, o23x4038, o23x4227,
    o23x4039, o23x3983, o23x3984, o23x4793, o23x3985, o23x4716, o23x3991, o23x4048, o23x4004,
    o23x4055, o23x4012] q23x4f4_part_0004 q23x4f4_part_0009 q23x4f4_part_0014 q23x4f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0021 : Tree := (.leaf [o23x3967, o23x3968, o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0022 : Tree := (.leaf [o23x3968,o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0023 : Tree := (.leaf [o23x3968,o23x4033,o23x4215])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0024 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0025 : Tree := (.split [o23x4021,
   o23x4022, o23x4204, o23x3977, o23x4043, o23x4793, o23x3991, o23x3993, o23x4004] q23x4f4_part_0021
    q23x4f4_part_0022 q23x4f4_part_0023 q23x4f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0027 : Tree := (.leaf [o23x4212])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0028 : Tree := (.leaf [o23x4716])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0030 : Tree := (.split [o23x4015, o23x4378, o23x4021,
    o23x4075, o23x4216, o23x3991, o23x4076, o23x3993,
   o23x4004] q23x4f4_part_0026 q23x4f4_part_0027 q23x4f4_part_0028 q23x4f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0031 : Tree := (.leaf [o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0032 : Tree := (.leaf [o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0033 : Tree := (.leaf [o23x4767])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0034 : Tree := (.leaf [o23x4519,o23x4520,o23x4664])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0035 : Tree := (.split [o23x4015, o23x4021, o23x4022,
    o23x4216, o23x4793, o23x4716, o23x3991, o23x4004] q23x4f4_part_0031 q23x4f4_part_0032
    q23x4f4_part_0033 q23x4f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0036 : Tree := (.leaf [o23x4021,
   o23x4043, o23x3991, o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0037 : Tree := (.leaf [o23x4596,o23x4075,o23x3991,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0038 : Tree := (.leaf [o23x4596,o23x3991])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0039 : Tree := (.leaf [o23x4596,o23x4043,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0040 : Tree := (.split [o23x4015, o23x4520, o23x4664,
    o23x4216, o23x4716, o23x4076, o23x4004] q23x4f4_part_0036 q23x4f4_part_0037 q23x4f4_part_0038
    q23x4f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0041 : Tree := (.split [o23x4016, o23x4201, o23x4218,
    o23x3955, o23x4018, o23x4020, o23x3958, o23x4058,
   o23x4354, o23x4715, o23x4203, o23x4023, o23x3964, o23x3965, o23x4639, o23x3972, o23x4192,
   o23x4214, o23x4037, o23x4074, o23x4311, o23x3983, o23x3988, o23x4206, o23x4209, o23x4005,
   o23x4007, o23x4198, o23x4199, o23x4009, o23x4012, o23x4013, o23x4323] q23x4f4_part_0025
    q23x4f4_part_0030 q23x4f4_part_0035 q23x4f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0042 : Tree := (.leaf [o23x4029, o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0043 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0044 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0046 : Tree := (.split [o23x4502, o23x3955, o23x4580,
    o23x4019, o23x4679,
   o23x3964, o23x3991, o23x4048] q23x4f4_part_0042 q23x4f4_part_0043 q23x4f4_part_0044
    q23x4f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0047 : Tree := (.leaf [o23x4502, o23x3965, o23x4026,
    o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0048 : Tree := (.leaf
    [o23x4354,o23x3965,o23x4026,o23x4639,o23x4216,o23x3983])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0049 : Tree := (.leaf [o23x4502,o23x4580,o23x4048])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0050 : Tree := (.leaf [o23x4502,o23x4520,o23x3965,o23x4639])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0051 : Tree := (.split [o23x4218, o23x3955, o23x4519,
    o23x4019, o23x4058, o23x4227, o23x3991, o23x4206] q23x4f4_part_0047 q23x4f4_part_0048
    q23x4f4_part_0049 q23x4f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0052 : Tree := (.leaf [o23x4584])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0053 : Tree := (.leaf [o23x3955,o23x4638])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0054 : Tree := (.leaf [o23x4724,o23x4620])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0055 : Tree := (.leaf [o23x4638,o23x4620])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0056 : Tree := (.split [o23x4502, o23x4580, o23x4519,
    o23x4019, o23x4026, o23x4625, o23x3991, o23x4607,
   o23x4048, o23x4072] q23x4f4_part_0052 q23x4f4_part_0053 q23x4f4_part_0054 q23x4f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0057 : Tree := (.leaf [o23x3955, o23x4019, o23x3991])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0058 : Tree := (.leaf [o23x4218,o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0059 : Tree := (.leaf [o23x4620,o23x4475,o23x4871])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0060 : Tree := (.leaf [o23x4520,o23x4620,o23x4475])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0061 : Tree := (.split [o23x4502, o23x4580, o23x4519,
    o23x4638, o23x4625, o23x4216, o23x4792, o23x4789,
   o23x4048, o23x4885, o23x4783] q23x4f4_part_0057 q23x4f4_part_0058 q23x4f4_part_0059
    q23x4f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0062 : Tree := (.split [o23x4015, o23x4016, o23x4018,
    o23x4711, o23x4056, o23x4021, o23x4085, o23x4691,
   o23x4022, o23x4688, o23x4542, o23x3972, o23x4681, o23x4094, o23x4036, o23x4214, o23x4718,
   o23x4038, o23x4643, o23x4039, o23x4793, o23x4716, o23x4721, o23x4005, o23x4676, o23x4615,
   o23x4055, o23x4376, o23x4012] q23x4f4_part_0046 q23x4f4_part_0051 q23x4f4_part_0056
    q23x4f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0063 : Tree := (.leaf [o23x4022, o23x3965, o23x3991])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0064 : Tree := (.leaf [o23x4596,o23x4022,o23x3965,o23x3991])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0065 : Tree := (.leaf [o23x4022,o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0066 : Tree := (.leaf [o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0067 : Tree := (.split [o23x4016, o23x3955, o23x4058,
    o23x4354, o23x4023, o23x4037, o23x4039, o23x4311,
   o23x4716, o23x4767, o23x4005, o23x4012, o23x4013] q23x4f4_part_0063 q23x4f4_part_0064
    q23x4f4_part_0065 q23x4f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0068 : Tree := (.leaf [o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0069 : Tree := (.leaf [o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0072 : Tree := (.split [o23x4016, o23x4596, o23x3955,
    o23x4354, o23x4664, o23x4394, o23x4816, o23x4311,
   o23x4716, o23x4889] q23x4f4_part_0068 q23x4f4_part_0069 q23x4f4_part_0070 q23x4f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0073 : Tree := (.leaf [o23x4016, o23x4502, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0074 : Tree := (.leaf [o23x4016,o23x4596,o23x4311,o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0075 : Tree := (.leaf [o23x4016,o23x4502,o23x4580,o23x4591])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0076 : Tree := (.leaf [o23x4016,o23x4596,o23x4580,o23x4591])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0077 : Tree := (.split [o23x3955, o23x4619, o23x4394,
    o23x4036, o23x4039, o23x4716, o23x4767, o23x4685,
   o23x4789, o23x3992, o23x4048, o23x4713] q23x4f4_part_0073 q23x4f4_part_0074 q23x4f4_part_0075
    q23x4f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0078 : Tree := (.leaf [o23x4016, o23x4354, o23x4311,
    o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0079 : Tree := (.leaf
    [o23x4518,o23x4354,o23x4823,o23x4826,o23x4311,o23x4161])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0080 : Tree := (.leaf [o23x4806,o23x4713,o23x4591])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0081 : Tree := (.leaf
    [o23x4518,o23x4624,o23x4823,o23x4826,o23x4806,o23x4713])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0082 : Tree := (.split [o23x4596, o23x4361, o23x4058,
    o23x4691, o23x4664, o23x4394, o23x4036, o23x4816,
   o23x4037, o23x4716, o23x4646, o23x4637] q23x4f4_part_0078 q23x4f4_part_0079 q23x4f4_part_0080
    q23x4f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0083 : Tree := (.split [o23x4015, o23x4218, o23x4519,
    o23x4018, o23x4020, o23x4520, o23x4715, o23x3959,
   o23x4638, o23x4688, o23x4639, o23x4216, o23x4886, o23x4762, o23x4214, o23x4718, o23x4038,
   o23x4818, o23x4643, o23x4602, o23x4793, o23x4887, o23x4888, o23x4206, o23x4615, o23x4663]
    q23x4f4_part_0067 q23x4f4_part_0072 q23x4f4_part_0077 q23x4f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0084 : Tree := (.split [o23x4073, o23x4202, o23x4126,
    o23x4057, o23x4128, o23x4149, o23x3966,
    o23x4060, o23x4380, o23x4028, o23x3969, o23x4391, o23x3971, o23x4091, o23x4205, o23x4381,
    o23x4157, o23x4742, o23x3975, o23x4067, o23x4626, o23x4683, o23x4628, o23x4684, o23x4359,
    o23x4879, o23x4042, o23x4044, o23x4707, o23x4208, o23x4115, o23x4632, o23x4047, o23x4369,
    o23x4069, o23x4062, o23x4880, o23x4116, o23x4881, o23x4882, o23x4634, o23x4883, o23x4388,
    o23x4884] q23x4f4_part_0020 q23x4f4_part_0041 q23x4f4_part_0062 q23x4f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0085 : Tree := (.leaf [o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0089 : Tree := (.split [o23x4268, o23x4016, o23x4005,
    o23x4323] q23x4f4_part_0085 q23x4f4_part_0086 q23x4f4_part_0087 q23x4f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0090 : Tree := (.leaf [o23x4323])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0091 : Tree := (.leaf [o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0092 : Tree := (.leaf [o23x4323])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0094 : Tree := (.split [o23x4268,o23x4217,o23x4394]
    q23x4f4_part_0090 q23x4f4_part_0091 q23x4f4_part_0092 q23x4f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0095 : Tree := (.leaf [o23x4202])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0097 : Tree := (.leaf [o23x4202])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0099 : Tree := (.split [o23x4268,o23x4217,o23x4394,o23x4667]
    q23x4f4_part_0095 q23x4f4_part_0096 q23x4f4_part_0097 q23x4f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0101 : Tree := (.leaf [o23x4787])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0102 : Tree := (.leaf [o23x4787])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0103 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0104 : Tree := (.split [o23x4268,o23x4217,o23x4394,o23x4667]
    q23x4f4_part_0100 q23x4f4_part_0101 q23x4f4_part_0102 q23x4f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0105 : Tree := (.split [o23x4073,
   o23x3953, o23x4126, o23x4018, o23x4378, o23x4057, o23x4128, o23x4354, o23x4023, o23x3964,
   o23x3965, o23x4060, o23x4385, o23x3971, o23x4192, o23x4742, o23x3975, o23x4037, o23x4193,
   o23x4134, o23x3977, o23x4074, o23x4838, o23x4311, o23x4043, o23x3983, o23x4208, o23x4794,
   o23x4632, o23x4047, o23x3993, o23x4209, o23x4161, o23x4636, o23x4388, o23x4013] q23x4f4_part_0089
    q23x4f4_part_0094 q23x4f4_part_0099 q23x4f4_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0106 : Tree := (.leaf [o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0107 : Tree := (.leaf [o23x4410,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0108 : Tree := (.leaf [o23x4410,o23x4787])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0109 : Tree := (.leaf [o23x4410,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0110 : Tree := (.split [o23x4057] q23x4f4_part_0106
    q23x4f4_part_0107 q23x4f4_part_0108 q23x4f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0111 : Tree := (.leaf [o23x4057,o23x4410,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0112 : Tree := (.leaf [o23x4057,o23x4410,o23x4787])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0113 : Tree := (.leaf [o23x4410,o23x4539,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0114 : Tree := (.split [o23x4268, o23x4409, o23x4217,
    o23x3953, o23x4126, o23x4354, o23x3964, o23x4060,
   o23x4212, o23x4132, o23x4385, o23x4394, o23x4296, o23x3975, o23x4134, o23x4413] q23x4f4_part_0110
    q23x4f4_part_0111 q23x4f4_part_0112 q23x4f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0115 : Tree := (.leaf [o23x4016])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0116 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0117 : Tree := (.leaf [o23x4518])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0118 : Tree := (.leaf [o23x4518,o23x4296])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0119 : Tree := (.split [o23x4202, o23x4519, o23x4378,
   o23x4057, o23x4354, o23x4688, o23x4023, o23x4060, o23x4742, o23x4244, o23x4311, o23x4044,
   o23x4161, o23x4663, o23x4013] q23x4f4_part_0115 q23x4f4_part_0116 q23x4f4_part_0117
    q23x4f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0120 : Tree := (.leaf
    [o23x4217,o23x4057,o23x4304,o23x4354,o23x4060,o23x4296,o23x4787,o23x4193,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0121 : Tree := (.leaf [o23x4311, o23x4161])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0122 : Tree := (.leaf [o23x4296,o23x4311,o23x4161])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0123 : Tree := (.leaf [o23x4620])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0124 : Tree := (.leaf [o23x4620,o23x4296])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0125 : Tree := (.split [o23x4518, o23x4202, o23x4519,
    o23x4057, o23x4354, o23x4691, o23x4688, o23x4742,
   o23x4806, o23x4663] q23x4f4_part_0121 q23x4f4_part_0122 q23x4f4_part_0123 q23x4f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0126 : Tree := (.leaf [o23x4202, o23x4057, o23x4688,
    o23x4311, o23x4161])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0127 : Tree := (.leaf [o23x4217,o23x4286])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0128 : Tree := (.leaf [o23x4540,o23x4202,o23x4691,o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0129 : Tree := (.leaf [o23x4540,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0130 : Tree := (.split [o23x4518, o23x4378, o23x4129,
    o23x4354, o23x4296, o23x4867, o23x4742, o23x4521,
   o23x4522] q23x4f4_part_0126 q23x4f4_part_0127 q23x4f4_part_0128 q23x4f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0131 : Tree := (.split [o23x4409, o23x4218, o23x4596,
    o23x4295, o23x4126, o23x4018, o23x4520, o23x4385,
   o23x4394, o23x4028, o23x4892, o23x4037, o23x4818, o23x4667, o23x4893, o23x4367, o23x4602,
   o23x4208, o23x4632, o23x4209, o23x4637, o23x4388] q23x4f4_part_0119 q23x4f4_part_0120
    q23x4f4_part_0125 q23x4f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0132 : Tree := (.leaf [o23x4217, o23x4060, o23x4212])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0133 : Tree := (.leaf [o23x4217,o23x4060,o23x4212])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0134 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0135 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0136 : Tree := (.leaf [o23x3982])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0137 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0138 : Tree := (.split [o23x4518,o23x4028,o23x4522,o23x4632]
    q23x4f4_part_0134 q23x4f4_part_0135 q23x4f4_part_0136 q23x4f4_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0139 : Tree := (.leaf [o23x4217,o23x4060,o23x4212])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0140 : Tree := (.split [o23x4409, o23x3953, o23x4596,
    o23x4295, o23x4286, o23x4378, o23x4520, o23x4304,
   o23x4129, o23x4354, o23x4132, o23x4385, o23x4394, o23x4296, o23x4867, o23x4521, o23x4787,
   o23x4035, o23x4892, o23x4390, o23x4134, o23x4667, o23x4838, o23x4539, o23x4413, o23x4637]
    q23x4f4_part_0132 q23x4f4_part_0133 q23x4f4_part_0138 q23x4f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0141 : Tree := (.split [o23x4015, o23x4361, o23x4020,
    o23x4058, o23x4715, o23x4211, o23x3959, o23x4203,
   o23x4680, o23x4140, o23x4379, o23x4664, o23x4639, o23x4823, o23x4815, o23x4216, o23x4381,
   o23x4157, o23x4826, o23x4816, o23x4067, o23x4214, o23x4077, o23x4682, o23x4364, o23x4721,
   o23x4887, o23x3990, o23x4870, o23x4076, o23x4206, o23x4578, o23x4166, o23x4195, o23x4790,
   o23x4890, o23x4384, o23x4891, o23x4210, o23x4172, o23x4646, o23x4011] q23x4f4_part_0105
    q23x4f4_part_0114 q23x4f4_part_0131 q23x4f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0142 : Tree := (.leaf [o23x3991, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0143 : Tree := (.leaf [o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0144 : Tree := (.leaf [o23x4026])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0145 : Tree := (.leaf [o23x4546])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0146 : Tree := (.split [o23x4016, o23x4502, o23x4724,
    o23x4021, o23x4085,
   o23x4022, o23x3966, o23x4039, o23x4720, o23x4607, o23x4005] q23x4f4_part_0142 q23x4f4_part_0143
    q23x4f4_part_0144 q23x4f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0147 : Tree := (.leaf [o23x4016, o23x4018, o23x4022,
    o23x4720, o23x4005,
   o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0148 : Tree := (.leaf [o23x4016,o23x4018,o23x4022,o23x4005])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0149 : Tree := (.leaf
    [o23x4724,o23x4022,o23x4481,o23x4720,o23x4510,o23x4754,o23x4607,o23x4005])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0150 : Tree := (.leaf
    [o23x4018,o23x4481,o23x4720,o23x4754,o23x4882,o23x4464])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0151 : Tree := (.split [o23x4502, o23x4085, o23x3966,
    o23x4597, o23x4205, o23x4038, o23x4039, o23x4546,
   o23x4871, o23x4047, o23x4885] q23x4f4_part_0147 q23x4f4_part_0148 q23x4f4_part_0149
    q23x4f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0152 : Tree := (.leaf [o23x4021, o23x4085, o23x4022,
    o23x4026, o23x4379, o23x4671])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0153 : Tree := (.leaf
    [o23x4021,o23x3966,o23x4546,o23x4671,o23x4005,o23x4464])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0154 : Tree := (.leaf
    [o23x4540,o23x4379,o23x4581,o23x4506,o23x4750])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0155 : Tree := (.leaf
    [o23x4540,o23x4581,o23x4506,o23x4631,o23x4750])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0156 : Tree := (.split [o23x4502, o23x4724, o23x4597,
    o23x4039, o23x4720, o23x4510, o23x4754, o23x4607,
   o23x4448, o23x4637] q23x4f4_part_0152 q23x4f4_part_0153 q23x4f4_part_0154 q23x4f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0157 : Tree := (.leaf [o23x4502, o23x4724, o23x3966,
    o23x4039, o23x4607])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0158 : Tree := (.leaf
    [o23x4018,o23x4520,o23x3966,o23x4631,o23x4632])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0159 : Tree := (.leaf
    [o23x4502,o23x4724,o23x4607,o23x4631,o23x4489,o23x4750])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0160 : Tree := (.leaf
    [o23x4018,o23x4724,o23x4520,o23x3966,o23x4631,o23x4632,o23x4489])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0161 : Tree := (.split [o23x4540, o23x4581, o23x4597,
    o23x4205, o23x4481, o23x4720, o23x4510, o23x4871] q23x4f4_part_0157 q23x4f4_part_0158
    q23x4f4_part_0159 q23x4f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0162 : Tree := (.split [o23x4015, o23x4580, o23x4202,
    o23x4711, o23x4056,
   o23x4128, o23x4475, o23x4380, o23x4262, o23x4698, o23x4681, o23x4091, o23x3974, o23x4158,
   o23x4036, o23x3975, o23x4067, o23x4898, o23x4683, o23x4788, o23x4684, o23x4366, o23x4114,
   o23x4602, o23x4181, o23x4793, o23x4716, o23x4685, o23x4116, o23x4072, o23x4899, o23x4676,
   o23x4783, o23x4900, o23x4761] q23x4f4_part_0146 q23x4f4_part_0151 q23x4f4_part_0156
    q23x4f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0163 : Tree := (.leaf [o23x4085, o23x4475, o23x4394,
    o23x4698, o23x4681, o23x4818, o23x4039,
   o23x4783, o23x4884])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0164 : Tree := (.leaf [o23x4639, o23x4394, o23x4698,
    o23x4481, o23x4806, o23x4818, o23x4901, o23x4039,
   o23x3990, o23x4653, o23x4646, o23x4884])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0165 : Tree := (.leaf
    [o23x4540,o23x4475,o23x4698,o23x4681,o23x4481,o23x4039,o23x4181,o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0166 : Tree := (.leaf [o23x4540, o23x4639, o23x4394,
    o23x4681, o23x4481, o23x4818, o23x4365, o23x4181,
   o23x4653, o23x4631, o23x4783, o23x4646, o23x4594])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0167 : Tree := (.split [o23x4580, o23x4020, o23x4056,
    o23x3971,
   o23x4038, o23x4683, o23x4406, o23x4546, o23x4208, o23x4716, o23x4767, o23x4116, o23x4676,
   o23x4882] q23x4f4_part_0163 q23x4f4_part_0164 q23x4f4_part_0165 q23x4f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0168 : Tree := (.leaf [o23x4596, o23x4361, o23x4580,
    o23x4037, o23x4038,
   o23x4683, o23x4901, o23x4716, o23x4887, o23x4767])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0169 : Tree := (.leaf
    [o23x4540,o23x4218,o23x4596,o23x4361,o23x4157,o23x4826,o23x4662,o23x4594])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0170 : Tree := (.leaf
    [o23x4540,o23x4580,o23x4581,o23x4716,o23x4631,o23x4594])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0171 : Tree := (.leaf
    [o23x4540,o23x4596,o23x4361,o23x4581,o23x4157,o23x4565])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0172 : Tree := (.split [o23x4518, o23x4020, o23x4057,
    o23x4533, o23x4639, o23x4394, o23x3971, o23x4481,
   o23x4508, o23x4806, o23x4818, o23x4362, o23x4364, o23x4365, o23x4406, o23x4546, o23x4208,
   o23x3990, o23x4882, o23x4646] q23x4f4_part_0168 q23x4f4_part_0169 q23x4f4_part_0170
    q23x4f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0173 : Tree := (.leaf [o23x4380, o23x4698,
   o23x4683, o23x4720, o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0174 : Tree := (.leaf
    [o23x4020,o23x4365,o23x4406,o23x4653,o23x4575,o23x4882,o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0175 : Tree := (.leaf [o23x4720,o23x4489,o23x4072,o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0176 : Tree := (.leaf
    [o23x4020,o23x4365,o23x4406,o23x4489,o23x4575,o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0177 : Tree := (.split [o23x4540, o23x4580, o23x4056,
    o23x4475, o23x4533, o23x4581, o23x4681, o23x4091,
   o23x4431, o23x4481, o23x4181, o23x4716, o23x4631, o23x4676] q23x4f4_part_0173 q23x4f4_part_0174
    q23x4f4_part_0175 q23x4f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0178 : Tree := (.leaf [o23x4580, o23x4056, o23x4394,
    o23x4818,
   o23x4181, o23x4882])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0179 : Tree := (.leaf
    [o23x4416,o23x4361,o23x4394,o23x4157,o23x4818,o23x4882])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0180 : Tree := (.leaf
    [o23x4580,o23x4056,o23x4157,o23x4181,o23x4489])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0181 : Tree := (.leaf
    [o23x4416,o23x4474,o23x4394,o23x4157,o23x4818,o23x4882])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0182 : Tree := (.split [o23x4540, o23x4020, o23x4533,
    o23x4639, o23x4581, o23x4624, o23x4481, o23x4508,
   o23x4362, o23x4364, o23x4365, o23x4406, o23x4685, o23x4653, o23x4631, o23x4413, o23x4575,
   o23x4644, o23x4902, o23x4646, o23x4594] q23x4f4_part_0178 q23x4f4_part_0179 q23x4f4_part_0180
    q23x4f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0183 : Tree := (.split [o23x4015, o23x4202, o23x4018,
    o23x4711, o23x4520, o23x3966, o23x4028, o23x4815,
   o23x4597, o23x3974, o23x4205, o23x4742, o23x4036, o23x3975, o23x4067, o23x3976, o23x4898,
   o23x4788, o23x4684, o23x4893, o23x4366, o23x4602, o23x4793, o23x4659, o23x4888, o23x4632,
   o23x4047, o23x4885, o23x4637, o23x4388] q23x4f4_part_0167 q23x4f4_part_0172 q23x4f4_part_0177
    q23x4f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0184 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0185 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0186 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0187 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0188 : Tree := (.split [o23x4015, o23x4502, o23x4724,
    o23x4128, o23x4726, o23x4262,
   o23x4698, o23x4683, o23x4793, o23x4607, o23x4072] q23x4f4_part_0184 q23x4f4_part_0185
    q23x4f4_part_0186 q23x4f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0189 : Tree := (.leaf [o23x4786, o23x4726, o23x4698,
    o23x4435, o23x4683, o23x4607,
   o23x4072])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0190 : Tree := (.leaf [o23x4018,o23x4520,o23x4683,o23x4072])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0191 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0192 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0193 : Tree := (.split [o23x4015, o23x4724, o23x4262,
    o23x3976, o23x4893, o23x4366, o23x4602, o23x4793,
   o23x4871, o23x4632] q23x4f4_part_0189 q23x4f4_part_0190 q23x4f4_part_0191 q23x4f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0194 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0195 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0196 : Tree := (.split [o23x4540, o23x4580, o23x4202,
    o23x4711, o23x4056, o23x4475, o23x4581, o23x4649,
   o23x4903, o23x4506, o23x4681, o23x4431, o23x4597, o23x3974, o23x4158, o23x4481, o23x4898,
   o23x4904, o23x4869, o23x4788, o23x4720, o23x4510, o23x4181, o23x4905, o23x4685, o23x4631,
   o23x4489, o23x4116, o23x4899, o23x4906, o23x4215, o23x4781, o23x4676, o23x4750, o23x4907,
   o23x4783, o23x4637] q23x4f4_part_0188 q23x4f4_part_0193 q23x4f4_part_0194 q23x4f4_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0197 : Tree := (.leaf [o23x4507, o23x4091, o23x4510,
    o23x4676, o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0198 : Tree := (.leaf [o23x4091,o23x4413,o23x4575])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0199 : Tree := (.leaf
    [o23x4724,o23x4506,o23x4507,o23x4091,o23x4435,o23x4510,o23x4413,o23x4783])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0200 : Tree := (.leaf
    [o23x4474,o23x4506,o23x4507,o23x4435,o23x4600,o23x4510,o23x4603,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0201 : Tree := (.split [o23x4015, o23x4580, o23x4681,
    o23x3974, o23x4720, o23x4366,
   o23x4181, o23x4793, o23x4750] q23x4f4_part_0197 q23x4f4_part_0198 q23x4f4_part_0199
    q23x4f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0202 : Tree := (.leaf [o23x4580, o23x3966, o23x3974,
    o23x4684, o23x4181,
   o23x4653, o23x4644])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0203 : Tree := (.leaf
    [o23x4416,o23x3966,o23x4639,o23x4510,o23x4577,o23x4644,o23x4646])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0204 : Tree := (.leaf
    [o23x4580,o23x4681,o23x3974,o23x4435,o23x4720,o23x4510,o23x4181,o23x4577,o23x4750])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0205 : Tree := (.leaf [o23x4416, o23x4617, o23x4505,
    o23x4639, o23x4435, o23x4510, o23x4653, o23x4577,
   o23x4644, o23x4750])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0206 : Tree := (.split [o23x4015, o23x4020, o23x4474,
    o23x4479, o23x4815, o23x4157, o23x4362, o23x4600,
   o23x4365, o23x4793, o23x4572] q23x4f4_part_0202 q23x4f4_part_0203 q23x4f4_part_0204
    q23x4f4_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0207 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0208 : Tree := (.leaf [o23x4580, o23x4649, o23x4507,
    o23x4681, o23x4788, o23x4720, o23x4181,
   o23x4814])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0209 : Tree := (.leaf
    [o23x4416,o23x4617,o23x4020,o23x4362,o23x4645,o23x4653,o23x4644])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0210 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0211 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0212 : Tree := (.split [o23x4474, o23x4475, o23x4505,
    o23x4640, o23x4506, o23x4479, o23x4157, o23x4435,
   o23x4908, o23x4600, o23x4510, o23x4603, o23x4577, o23x4413, o23x4513, o23x4906, o23x4198,
   o23x4750] q23x4f4_part_0208 q23x4f4_part_0209 q23x4f4_part_0210 q23x4f4_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0213 : Tree := (.split [o23x4540, o23x4202, o23x4018,
    o23x4467, o23x4056, o23x4520, o23x4533, o23x4581,
   o23x4903, o23x4624, o23x4431, o23x4597, o23x4205, o23x4158, o23x4481, o23x4898, o23x4627,
   o23x4893, o23x4602, o23x4605, o23x4685, o23x4631, o23x4632, o23x4489, o23x4899, o23x4902,
   o23x4594, o23x4637] q23x4f4_part_0201 q23x4f4_part_0206 q23x4f4_part_0207 q23x4f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0214 : Tree := (.split [o23x4409, o23x4126, o23x4519,
    o23x4715, o23x4691, o23x4638, o23x4688, o23x4620,
   o23x4668, o23x4894, o23x4625, o23x4216, o23x4094, o23x4381, o23x4886, o23x4382, o23x4214,
   o23x4718, o23x4643, o23x4895, o23x4792, o23x4896, o23x4522, o23x4115, o23x4897, o23x3988,
   o23x4721, o23x4046, o23x4608, o23x4789, o23x4794, o23x4746, o23x4048, o23x4055, o23x4713,
   o23x4591, o23x4883, o23x4663] q23x4f4_part_0162 q23x4f4_part_0183 q23x4f4_part_0196
    q23x4f4_part_0213)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0215 : Tree := (.leaf [o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0216 : Tree := (.leaf [o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0217 : Tree := (.leaf [o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0219 : Tree := (.split [o23x4596, o23x4361, o23x4304,
    o23x4058, o23x4688, o23x4294, o23x4823, o23x4742] q23x4f4_part_0215 q23x4f4_part_0216
    q23x4f4_part_0217 q23x4f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0220 : Tree := (.leaf [o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0221 : Tree := (.leaf [o23x4354])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0222 : Tree := (.leaf [o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0224 : Tree := (.split
    [o23x4596,o23x4361,o23x4617,o23x4378,o23x4474,o23x4823,o23x4521] q23x4f4_part_0220
    q23x4f4_part_0221 q23x4f4_part_0222 q23x4f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0229 : Tree := (.split
    [o23x4416,o23x4361,o23x4617,o23x4688,o23x4474,o23x4055,o23x4663] q23x4f4_part_0225
    q23x4f4_part_0226 q23x4f4_part_0227 q23x4f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0230 : Tree := (.leaf [o23x4361,o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0231 : Tree := (.leaf [o23x4361,o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0232 : Tree := (.leaf [o23x4361,o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0233 : Tree := (.leaf [o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0234 : Tree := (.split
    [o23x4596,o23x4617,o23x4378,o23x4474,o23x4823,o23x4521] q23x4f4_part_0230 q23x4f4_part_0231
    q23x4f4_part_0232 q23x4f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0235 : Tree := (.split [o23x4409, o23x4015, o23x4295,
    o23x4202,
   o23x4519, o23x4018, o23x4020, o23x4715, o23x4691, o23x3966, o23x4027, o23x4394, o23x4028,
   o23x4815, o23x4625, o23x4216, o23x4205, o23x4481, o23x4826, o23x4508, o23x4818, o23x4792,
   o23x4365, o23x4439, o23x4893, o23x4793, o23x4882, o23x4646, o23x4565, o23x4637] q23x4f4_part_0219
    q23x4f4_part_0224 q23x4f4_part_0229 q23x4f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0236 : Tree := (.leaf [o23x3953, o23x4354, o23x4027])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0237 : Tree := (.leaf [o23x3953,o23x4354])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0238 : Tree := (.leaf [o23x4619,o23x4027,o23x4439])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0239 : Tree := (.leaf [o23x4618,o23x4579])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0240 : Tree := (.split [o23x4361, o23x4020, o23x4129,
    o23x4715, o23x4473,
   o23x4296, o23x4539] q23x4f4_part_0236 q23x4f4_part_0237 q23x4f4_part_0238 q23x4f4_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0241 : Tree := (.leaf [o23x4715])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0242 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0243 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0244 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0245 : Tree := (.split
    [o23x4418,o23x4361,o23x4129,o23x4296,o23x4539] q23x4f4_part_0241 q23x4f4_part_0242
    q23x4f4_part_0243 q23x4f4_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0246 : Tree := (.leaf [o23x4361, o23x4202, o23x4715])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0247 : Tree := (.leaf [o23x4361,o23x4715,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0248 : Tree := (.leaf [o23x4202,o23x4715,o23x4216,o23x4864])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0249 : Tree := (.leaf [o23x4424,o23x4666,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0250 : Tree := (.split [o23x4020, o23x4618, o23x4619,
    o23x4473, o23x4579, o23x4027, o23x4205, o23x4481,
   o23x4508, o23x4561] q23x4f4_part_0246 q23x4f4_part_0247 q23x4f4_part_0248 q23x4f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0251 : Tree := (.leaf [o23x4547,o23x4418,o23x4508,o23x4401])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0252 : Tree := (.split [o23x4409, o23x4015, o23x4596,
    o23x4295, o23x4018, o23x4617, o23x4378, o23x4058,
   o23x4211, o23x4425, o23x4474, o23x3966, o23x4394, o23x4380, o23x4028, o23x4823, o23x4815,
   o23x4625, o23x4867, o23x4521, o23x4826, o23x4792, o23x4367, o23x4882, o23x4172, o23x4662,
   o23x4646, o23x4565, o23x4637] q23x4f4_part_0240 q23x4f4_part_0245 q23x4f4_part_0250
    q23x4f4_part_0251)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0253 : Tree := (.leaf [o23x4015, o23x4818, o23x4882])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0254 : Tree := (.leaf [o23x4015,o23x4294,o23x4164,o23x4818])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0255 : Tree := (.leaf [o23x4015,o23x4505])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0256 : Tree := (.leaf [o23x4505,o23x4294,o23x4818,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0257 : Tree := (.split [o23x4201, o23x4295, o23x4126,
    o23x4020, o23x3966, o23x4394, o23x4815, o23x4793,
   o23x4645, o23x4631, o23x4608, o23x4055, o23x4646] q23x4f4_part_0253 q23x4f4_part_0254
    q23x4f4_part_0255 q23x4f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0258 : Tree := (.leaf [o23x4015,
   o23x4688])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0259 : Tree := (.leaf [o23x4015,o23x4688,o23x4579])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0260 : Tree := (.leaf [o23x4688,o23x4579,o23x4475,o23x4631])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0261 : Tree := (.leaf [o23x4579,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0262 : Tree := (.split [o23x4201, o23x4295, o23x4020,
    o23x3966, o23x4027, o23x4394, o23x4294, o23x4815,
   o23x4164, o23x4818, o23x4793, o23x4645, o23x4863, o23x4882, o23x4646] q23x4f4_part_0258
    q23x4f4_part_0259 q23x4f4_part_0260 q23x4f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0263 : Tree := (.leaf [o23x4201,
   o23x4815, o23x4645, o23x4899, o23x4906])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0264 : Tree := (.leaf
    [o23x4201,o23x4295,o23x4294,o23x4645,o23x4899,o23x4883])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0265 : Tree := (.leaf [o23x4908,o23x4599,o23x4906,o23x4883])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0266 : Tree := (.leaf
    [o23x4201,o23x4579,o23x4294,o23x4521,o23x4645,o23x4906])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0267 : Tree := (.split [o23x4126, o23x4020, o23x4688,
    o23x4470, o23x4475, o23x4505, o23x4431, o23x4486,
   o23x4721, o23x4631, o23x4608, o23x4489, o23x4513, o23x4750, o23x4055] q23x4f4_part_0263
    q23x4f4_part_0264 q23x4f4_part_0265 q23x4f4_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0268 : Tree := (.leaf [o23x4126, o23x4020, o23x4542,
   o23x4608, o23x4055, o23x4635])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0269 : Tree := (.leaf [o23x4380,o23x4650,o23x4534])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0270 : Tree := (.leaf
    [o23x4126,o23x4542,o23x4534,o23x4608,o23x4055,o23x4635])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0271 : Tree := (.leaf
    [o23x4126,o23x4469,o23x4534,o23x4608,o23x4635])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0272 : Tree := (.split [o23x4201, o23x4295, o23x4470,
    o23x4579, o23x4475, o23x4394, o23x4294, o23x4164,
   o23x4645, o23x4539, o23x4513, o23x4750, o23x4646] q23x4f4_part_0268 q23x4f4_part_0269
    q23x4f4_part_0270 q23x4f4_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0273 : Tree := (.split [o23x4409, o23x4416, o23x4202,
    o23x4519, o23x4018, o23x4617, o23x4618, o23x4619,
   o23x4425, o23x4474, o23x4429, o23x4028, o23x4621, o23x4623, o23x4552, o23x4625, o23x4216,
   o23x4205, o23x4381, o23x4481, o23x4543, o23x4508, o23x4627, o23x4792, o23x4628, o23x4510,
   o23x4914, o23x4572, o23x4609, o23x4577, o23x4375, o23x4591, o23x4636, o23x4565, o23x4637]
    q23x4f4_part_0257 q23x4f4_part_0262 q23x4f4_part_0267 q23x4f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0274 : Tree := (.leaf [o23x3966, o23x4815, o23x4381])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0275 : Tree := (.leaf [o23x4285,o23x4815,o23x4534])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0276 : Tree := (.leaf [o23x4381,o23x4543,o23x4534,o23x4513])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0277 : Tree := (.leaf [o23x4543,o23x4534])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0278 : Tree := (.split [o23x4201, o23x4202, o23x4619,
    o23x4027, o23x4481, o23x4864] q23x4f4_part_0274 q23x4f4_part_0275 q23x4f4_part_0276
    q23x4f4_part_0277)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0279 : Tree := (.leaf [o23x4285,o23x4433])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0280 : Tree := (.leaf [o23x4285,o23x4433])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0281 : Tree := (.leaf [o23x4543])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0282 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0283 : Tree := (.split [o23x4547,o23x4201,o23x4650]
    q23x4f4_part_0279 q23x4f4_part_0280 q23x4f4_part_0281 q23x4f4_part_0282)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0284 : Tree := (.leaf [o23x4381])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0285 : Tree := (.leaf [o23x4652])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0286 : Tree := (.leaf [o23x4381,o23x4652])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0287 : Tree := (.leaf [o23x4652])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0288 : Tree := (.split [o23x4201, o23x4202, o23x4619,
    o23x4650, o23x4481, o23x4543, o23x4534, o23x4608,
   o23x4513] q23x4f4_part_0284 q23x4f4_part_0285 q23x4f4_part_0286 q23x4f4_part_0287)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0289 : Tree := (.leaf [o23x4201])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0290 : Tree := (.leaf [o23x4268,o23x4201])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0291 : Tree := (.leaf [o23x4268,o23x4201])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0292 : Tree := (.leaf [o23x4268,o23x4287,o23x4622,o23x4461])
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0293 : Tree := (.split
    [o23x4547,o23x4619,o23x4650,o23x4481,o23x4543] q23x4f4_part_0289 q23x4f4_part_0290
    q23x4f4_part_0291 q23x4f4_part_0292)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0294 : Tree := (.split [o23x4073, o23x4596, o23x4295,
    o23x4418, o23x4519, o23x4617, o23x4378, o23x4265,
   o23x4618, o23x4211, o23x4421, o23x4425, o23x4579, o23x4474, o23x4429, o23x4394, o23x4380,
   o23x4411, o23x4621, o23x4625, o23x4205, o23x4521, o23x4164, o23x4508, o23x4485, o23x4627,
   o23x4863, o23x4666, o23x4609, o23x4448, o23x4539, o23x4459, o23x4655, o23x4375, o23x4646,
   o23x4637] q23x4f4_part_0278 q23x4f4_part_0283 q23x4f4_part_0288 q23x4f4_part_0293)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0295 : Tree := (.split [o23x4540, o23x4066, o23x4784,
    o23x4467, o23x4520, o23x4203, o23x4620, o23x4533,
   o23x4639, o23x4668, o23x4821, o23x4640, o23x4391, o23x4624, o23x4032, o23x4157, o23x4642,
   o23x4643, o23x4600, o23x4364, o23x4383, o23x4522, o23x4602, o23x4629, o23x4653, o23x4789,
   o23x4909, o23x4632, o23x4197, o23x4537, o23x4910, o23x4911, o23x4413, o23x4575, o23x4198,
   o23x4644, o23x4634, o23x4912, o23x4913] q23x4f4_part_0235 q23x4f4_part_0252 q23x4f4_part_0273
    q23x4f4_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x4f4_part_0296 : Tree := (.split [] q23x4f4_part_0084 q23x4f4_part_0141
    q23x4f4_part_0214 q23x4f4_part_0295)

/-- Generated certificate tree. -/
noncomputable def q23x4f4 : Tree := q23x4f4_part_0296
theorem okq23x4f4 : (covered 23 dirs23 (2, 1, 4) (0, 0, 1) (1, 1, 0) q23x4f4 |||
  (sunMask% [
      "2z49/1z15/5846010006004z25/1e2001z18/71031036018z29/1z10/1z26/14000006004z26/c",
      "z25/2z50/141z17/40000240000000008z244/c40380000000030022008z51/2d6000000002800",
      "004090006004z42/106z11/18z10/4z29/105z11/4z14/1z35/8cz12/8z12/2z58/846z16/3000",
      "0004z1081/22z11/8z20/8z37/3a1000040408z39/5z21/34000000e000a18z15/418120181000",
      "000004z13/113809f000000000640001e4z16/4004z33/144z11/8z35/1z25/2z67/8z43/404z1",
      "0/2z132/3104000000200a411z52/6400000491z15/2z43/1z55/104z11/48z16/4000008z41/4",
      "z11/2140280000000008z44/4cz16/6000018z1057/1z36/1z11/4001014z34/11z12/40400000",
      "042004z28/10100000080c0058z16/2800c00200002015z12/1002000001004000004008004800",
      "4z19/100002z37/204z27/808400021z22/1z11/1z11/1z46/8z15/1z20/400001z65/4z104/35",
      "0000000038034z46/900400002400000000081z18/1142z34/1z14/8z15/5z24/1040000080000",
      "240000000008z57/14z32/2z35/44z16/2z1045/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
