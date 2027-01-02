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


/-- Subdivision tree `q23x4f5` for the tripleq23x4face5 case. -/
noncomputable def q23x4f5Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0004 : Tree := (.split [o23x4082, o23x4083, o23x4023,
    o23x4353] q23x4f5Part0000 q23x4f5Part0001 q23x4f5Part0002 q23x4f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0005 : Tree := (.leaf [o23x4083,o23x4306])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0006 : Tree := (.leaf [o23x4083,o23x4306])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0007 : Tree := (.leaf [o23x4353])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0008 : Tree := (.leaf [o23x4306])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0009 : Tree := (.split
    [o23x4330,o23x4243,o23x4086,o23x4023,o23x4289] q23x4f5Part0005 q23x4f5Part0006
    q23x4f5Part0007 q23x4f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0014 : Tree := (.split [o23x4082,o23x4083,o23x4056,o23x4353]
    q23x4f5Part0010 q23x4f5Part0011 q23x4f5Part0012 q23x4f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0015 : Tree := (.leaf [o23x4082,o23x4023,o23x4353])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0016 : Tree := (.leaf [o23x4330,o23x4023,o23x4222])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0017 : Tree := (.leaf
    [o23x4082,o23x4023,o23x4353,o23x4745,o23x4493])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0018 : Tree := (.leaf [o23x4696,o23x4023,o23x4222,o23x4493])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0019 : Tree := (.split
    [o23x4243,o23x4503,o23x4141,o23x4926,o23x4854] q23x4f5Part0015 q23x4f5Part0016
    q23x4f5Part0017 q23x4f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0020 : Tree := (.split [o23x4178, o23x4016, o23x4154,
    o23x4350, o23x4163, o23x4019, o23x4219, o23x3956, o23x4182,
    o23x3958, o23x4188, o23x4305, o23x4288, o23x4022, o23x3963, o23x4328, o23x4284, o23x4075,
    o23x4125, o23x4187, o23x4317, o23x4924, o23x4318, o23x4119, o23x4092, o23x4337, o23x4352,
    o23x3984, o23x3985, o23x3987, o23x4925, o23x4307, o23x4309, o23x4266, o23x4153, o23x3998,
    o23x3999, o23x4147, o23x4123, o23x4374, o23x4322] q23x4f5Part0004 q23x4f5Part0009
    q23x4f5Part0014 q23x4f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0021 : Tree := (.leaf [o23x4083, o23x4023])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0022 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0023 : Tree := (.leaf [o23x4023])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0024 : Tree := (.leaf [o23x4023,o23x4847])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0025 : Tree := (.split [o23x4084, o23x4350, o23x4188,
   o23x4338, o23x4928, o23x4231] q23x4f5Part0021 q23x4f5Part0022 q23x4f5Part0023
    q23x4f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0026 : Tree := (.leaf [o23x4083,
   o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0027 : Tree := (.leaf [o23x4083,o23x4287,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0028 : Tree := (.leaf [o23x4350,o23x4525,o23x4338])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0029 : Tree := (.leaf [o23x4083,o23x4287,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0030 : Tree := (.split [o23x4084, o23x4929, o23x4301,
    o23x4925, o23x4928, o23x4231, o23x4847] q23x4f5Part0026 q23x4f5Part0027 q23x4f5Part0028
    q23x4f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0031 : Tree := (.leaf [o23x4023, o23x4352])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0032 : Tree := (.leaf [o23x4696,o23x4929,o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0033 : Tree := (.leaf [o23x4696,o23x4269,o23x4352,o23x4562])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0034 : Tree := (.leaf [o23x4696,o23x4929,o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0035 : Tree := (.split [o23x4350, o23x4182, o23x4188,
    o23x4515, o23x4525, o23x4928, o23x4493, o23x4926] q23x4f5Part0031 q23x4f5Part0032
    q23x4f5Part0033 q23x4f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0036 : Tree := (.leaf [o23x4696])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0037 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0038 : Tree := (.leaf [o23x4696])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0039 : Tree := (.leaf [o23x4696])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0040 : Tree := (.split [o23x4524, o23x4350, o23x4929,
    o23x4142, o23x4525, o23x4269, o23x4301, o23x4231,
   o23x4926, o23x4854] q23x4f5Part0036 q23x4f5Part0037 q23x4f5Part0038 q23x4f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0041 : Tree := (.split [o23x4178, o23x4016, o23x4243,
    o23x4154, o23x4078, o23x4019, o23x4219, o23x4141,
   o23x3956, o23x3958, o23x4305, o23x4288, o23x4022, o23x3963, o23x4174, o23x3965, o23x4284,
   o23x4075, o23x4187, o23x4222, o23x4317, o23x4924, o23x4331, o23x4092, o23x4034, o23x4136,
   o23x4306, o23x3984, o23x3985, o23x3987, o23x4309, o23x4266, o23x4153, o23x3998, o23x3999,
   o23x4147, o23x4123, o23x4374, o23x4252, o23x4927] q23x4f5Part0025 q23x4f5Part0030
    q23x4f5Part0035 q23x4f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0042 : Tree := (.leaf [o23x4017])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0043 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0044 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0045 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0046 : Tree := (.split [o23x4415,
   o23x4078, o23x4056, o23x4727, o23x4536, o23x4699, o23x3984, o23x4743, o23x4374, o23x4323]
    q23x4f5Part0042 q23x4f5Part0043 q23x4f5Part0044 q23x4f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0047 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0048 : Tree := (.leaf [o23x4243,o23x4125,o23x4222])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0049 : Tree := (.leaf [o23x4501,o23x4415])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0050 : Tree := (.leaf [o23x4501,o23x4222])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0051 : Tree := (.split [o23x4696, o23x4163, o23x4141,
    o23x4284, o23x4075, o23x4337, o23x3984, o23x3987,
   o23x4307, o23x4493, o23x4104, o23x4743, o23x4374] q23x4f5Part0047 q23x4f5Part0048
    q23x4f5Part0049 q23x4f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0052 : Tree := (.leaf
    [o23x4501,o23x4415,o23x4273,o23x4355,o23x4699])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0053 : Tree := (.leaf [o23x4415])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0054 : Tree := (.leaf [o23x4075,o23x4222,o23x4493])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0055 : Tree := (.leaf [o23x4415])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0056 : Tree := (.leaf [o23x4222,o23x4772,o23x4226])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0057 : Tree := (.split
    [o23x4501,o23x4273,o23x4696,o23x4355,o23x4526] q23x4f5Part0053 q23x4f5Part0054
    q23x4f5Part0055 q23x4f5Part0056)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0058 : Tree := (.split [o23x4178, o23x4082, o23x4695,
    o23x4710, o23x4350, o23x4503, o23x4019, o23x4219,
   o23x4785, o23x4188, o23x4786, o23x4288, o23x4022, o23x4930, o23x4187, o23x4924, o23x4318,
   o23x4669, o23x4095, o23x4353, o23x4194, o23x4444, o23x4745, o23x4925, o23x4703, o23x4800,
   o23x4671, o23x4744, o23x4266, o23x4931, o23x4757, o23x4147, o23x4123] q23x4f5Part0046
    q23x4f5Part0051 q23x4f5Part0052 q23x4f5Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0059 : Tree := (.leaf [o23x4243, o23x4163, o23x4125,
   o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0060 : Tree := (.leaf [o23x4243,o23x4156,o23x4269,o23x4136])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0061 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0062 : Tree := (.leaf [o23x4427,o23x4269,o23x4934])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0063 : Tree := (.split [o23x4178, o23x4695, o23x4710,
    o23x4154, o23x4019, o23x4219, o23x3956,
   o23x4188, o23x4786, o23x4305, o23x4022, o23x3963, o23x4328, o23x4075, o23x4187, o23x4089,
   o23x4092, o23x4034, o23x3977, o23x3984, o23x3987, o23x4307, o23x4928, o23x4671, o23x4266,
   o23x3994, o23x4159, o23x4757, o23x4147, o23x4123] q23x4f5Part0059 q23x4f5Part0060
    q23x4f5Part0061 q23x4f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0064 : Tree := (.leaf [o23x4217, o23x4786, o23x4022,
    o23x4156,
   o23x4092, o23x4136, o23x4231, o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0065 : Tree := (.leaf
    [o23x4289,o23x3963,o23x4173,o23x4231,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0066 : Tree := (.leaf
    [o23x4786,o23x4022,o23x4935,o23x4147,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0067 : Tree := (.leaf
    [o23x4403,o23x4173,o23x4231,o23x4936,o23x4935])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0068 : Tree := (.split [o23x4271, o23x4178, o23x4695,
    o23x4154, o23x4524, o23x4019, o23x3956, o23x4305,
   o23x4075, o23x4269, o23x4301, o23x4839, o23x4089, o23x4034, o23x4404, o23x3977, o23x3984,
   o23x4809, o23x3987, o23x4934, o23x4671] q23x4f5Part0064 q23x4f5Part0065 q23x4f5Part0066
    q23x4f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0069 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0070 : Tree := (.leaf [o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0071 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0072 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0073 : Tree := (.split [o23x4501, o23x4178, o23x4695,
    o23x4710, o23x4273, o23x4019, o23x4182, o23x4188,
   o23x4786, o23x4427, o23x4075, o23x4554, o23x4556, o23x4935] q23x4f5Part0069 q23x4f5Part0070
    q23x4f5Part0071 q23x4f5Part0072)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0074 : Tree := (.leaf [o23x4501, o23x4695, o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0075 : Tree := (.leaf [o23x4403,o23x4809,o23x4939,o23x4231])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0076 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0077 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0078 : Tree := (.split [o23x4271, o23x4178, o23x4273,
    o23x4524, o23x4019, o23x4188, o23x4786, o23x4305,
   o23x4075, o23x4930, o23x4269, o23x4301, o23x4839, o23x4089, o23x4034, o23x4404, o23x4556,
   o23x4937, o23x4934, o23x4938, o23x4935] q23x4f5Part0074 q23x4f5Part0075 q23x4f5Part0076
    q23x4f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0079 : Tree := (.split [o23x4696, o23x4350, o23x4503,
    o23x4141, o23x4468, o23x4929, o23x4288, o23x4515,
   o23x4284, o23x4222, o23x4402, o23x4924, o23x4133, o23x4477, o23x4090, o23x4555, o23x4095,
   o23x4337, o23x4752, o23x4194, o23x4280, o23x4932, o23x4444, o23x4925, o23x4447, o23x4452,
   o23x4493, o23x4856, o23x4931, o23x3999, o23x4743, o23x4562, o23x4374, o23x4933, o23x4694,
   o23x4927] q23x4f5Part0063 q23x4f5Part0068 q23x4f5Part0073 q23x4f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0080 : Tree := (.split [o23x4313, o23x4184, o23x4283,
    o23x4343, o23x4351, o23x4081, o23x4155,
    o23x4334, o23x3967, o23x4346, o23x4179, o23x4111, o23x4029, o23x4915, o23x4344, o23x4120,
    o23x4916, o23x4405, o23x4917, o23x4152, o23x4168, o23x4246, o23x4918, o23x4919, o23x4920,
    o23x4921, o23x4529, o23x4755, o23x4922, o23x4731, o23x4771, o23x4855, o23x4758, o23x4341,
    o23x4054, o23x4242, o23x4923, o23x4759, o23x4741, o23x4080, o23x4345, o23x4760]
    q23x4f5Part0020 q23x4f5Part0041 q23x4f5Part0058 q23x4f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0082 : Tree := (.leaf [o23x4225])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0084 : Tree := (.leaf [o23x4225])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0085 : Tree := (.split [o23x4178, o23x4083, o23x4081,
    o23x4155,
   o23x4019, o23x3956, o23x3958, o23x4022, o23x3963, o23x4331, o23x4249, o23x4123] q23x4f5Part0081
    q23x4f5Part0082 q23x4f5Part0083 q23x4f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0086 : Tree := (.leaf [o23x4178, o23x4204])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0087 : Tree := (.leaf [o23x4204])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0088 : Tree := (.leaf [o23x4184,o23x4204])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0089 : Tree := (.leaf [o23x4204,o23x4811])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0090 : Tree := (.split [o23x4403, o23x4272, o23x4218,
    o23x4285, o23x4286, o23x4155, o23x3963, o23x3972,
   o23x4331, o23x4303] q23x4f5Part0086 q23x4f5Part0087 q23x4f5Part0088 q23x4f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0091 : Tree := (.leaf [o23x4178,
   o23x4350, o23x4249, o23x4925])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0092 : Tree := (.leaf [o23x3972,o23x4249,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0093 : Tree := (.leaf [o23x4178,o23x4350,o23x4925])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0094 : Tree := (.leaf [o23x4350])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0095 : Tree := (.split [o23x4403, o23x4184, o23x4081,
    o23x4155, o23x4019, o23x3956, o23x4327, o23x3958,
   o23x4142, o23x4525, o23x3963, o23x4269, o23x4918, o23x4147, o23x4732] q23x4f5Part0091
    q23x4f5Part0092 q23x4f5Part0093 q23x4f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0096 : Tree := (.leaf [o23x4285, o23x4184, o23x4286,
    o23x4155, o23x4204, o23x3963,
   o23x4331, o23x4731])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0097 : Tree := (.leaf
    [o23x4272,o23x4218,o23x4285,o23x4286,o23x4155,o23x4317,o23x4296,o23x4331,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0098 : Tree := (.leaf
    [o23x4184,o23x4155,o23x4331,o23x4918,o23x4944,o23x4408,o23x4731,o23x4293])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0099 : Tree := (.leaf
    [o23x4285,o23x4286,o23x4296,o23x4254,o23x4298])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0100 : Tree := (.split [o23x4403, o23x4327, o23x4468,
    o23x4142, o23x4269, o23x4432, o23x4225, o23x4811,
   o23x4943, o23x4303] q23x4f5Part0096 q23x4f5Part0097 q23x4f5Part0098 q23x4f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0101 : Tree := (.split [o23x4217, o23x4768, o23x4154,
    o23x4078, o23x4351,
   o23x4219, o23x4117, o23x4221, o23x4289, o23x4075, o23x4189, o23x3973, o23x4192, o23x4120,
   o23x4034, o23x4173, o23x4276, o23x4280, o23x3984, o23x3987, o23x4257, o23x4567, o23x4309,
   o23x4153, o23x4282, o23x4267, o23x4146] q23x4f5Part0085 q23x4f5Part0090 q23x4f5Part0095
    q23x4f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0102 : Tree := (.leaf [o23x4331])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0103 : Tree := (.leaf [o23x4331])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0104 : Tree := (.leaf [o23x4768,o23x4331])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0106 : Tree := (.split [o23x4403, o23x4218, o23x4050]
    q23x4f5Part0102 q23x4f5Part0103 q23x4f5Part0104 q23x4f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0107 : Tree := (.leaf [o23x4075,o23x4189])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0108 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0109 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0110 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0111 : Tree := (.split
    [o23x4218,o23x3957,o23x4117,o23x4244,o23x4050,o23x4299] q23x4f5Part0107 q23x4f5Part0108
    q23x4f5Part0109 q23x4f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0112 : Tree := (.leaf [o23x4218,o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0113 : Tree := (.leaf [o23x4547,o23x4218,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0114 : Tree := (.leaf [o23x4547,o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0115 : Tree := (.leaf [o23x4547,o23x4768,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0116 : Tree := (.split [o23x4403,o23x4117,o23x4878]
    q23x4f5Part0112 q23x4f5Part0113 q23x4f5Part0114 q23x4f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0117 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0118 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0119 : Tree := (.leaf [o23x4117])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0120 : Tree := (.leaf [o23x4550])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0121 : Tree := (.split
    [o23x4547,o23x4295,o23x4878,o23x4392,o23x4050] q23x4f5Part0117 q23x4f5Part0118
    q23x4f5Part0119 q23x4f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0122 : Tree := (.split [o23x4217, o23x4272, o23x4285,
    o23x4286, o23x4163, o23x4351, o23x4219, o23x4220,
   o23x4221, o23x4289, o23x4191, o23x4269, o23x4088, o23x4296, o23x4302, o23x3973, o23x4192,
   o23x4120, o23x4034, o23x4173, o23x4945, o23x4135, o23x4074, o23x4946, o23x4249, o23x4298,
   o23x4257, o23x4267, o23x4303, o23x4146, o23x4947] q23x4f5Part0106 q23x4f5Part0111
    q23x4f5Part0116 q23x4f5Part0121)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0123 : Tree := (.leaf [o23x4217, o23x4019, o23x3956,
    o23x3963, o23x3984, o23x3987, o23x4925,
   o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0124 : Tree := (.leaf
    [o23x4217,o23x4019,o23x4192,o23x4878,o23x4276,o23x3984,o23x4943,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0125 : Tree := (.leaf
    [o23x4019,o23x4878,o23x3984,o23x3987,o23x4925,o23x4812,o23x4935,o23x4931])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0126 : Tree := (.leaf
    [o23x4547,o23x4878,o23x4812,o23x4938,o23x4953,o23x4943,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0127 : Tree := (.split [o23x4184, o23x4154, o23x4343,
    o23x4350, o23x4081, o23x4503, o23x4155,
   o23x4110, o23x4289, o23x4034, o23x4173, o23x4280, o23x4951, o23x4731, o23x4267, o23x4952,
   o23x4732] q23x4f5Part0123 q23x4f5Part0124 q23x4f5Part0125 q23x4f5Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0128 : Tree := (.leaf [o23x4217, o23x4184, o23x4350,
    o23x4155, o23x4525,
   o23x4192, o23x4731])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0129 : Tree := (.leaf
    [o23x4217,o23x4285,o23x4286,o23x4117,o23x4192,o23x4805,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0130 : Tree := (.leaf [o23x4184, o23x4343, o23x4350,
    o23x4503, o23x4117, o23x4175, o23x4526, o23x4951,
   o23x4731, o23x4952])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0131 : Tree := (.leaf
    [o23x4285,o23x4184,o23x4286,o23x4350,o23x4192,o23x4175,o23x4805,o23x4526,o23x4873])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0132 : Tree := (.split [o23x4547, o23x4548, o23x4110,
    o23x4221, o23x4289, o23x4090, o23x4034, o23x4173,
   o23x4878, o23x4276, o23x4363, o23x4280, o23x4560, o23x4812, o23x4953, o23x4943, o23x4267,
   o23x4830, o23x4146, o23x4954] q23x4f5Part0128 q23x4f5Part0129 q23x4f5Part0130
    q23x4f5Part0131)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0133 : Tree := (.leaf [o23x4155, o23x4173, o23x4925,
    o23x4952, o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0134 : Tree := (.leaf
    [o23x4155,o23x4650,o23x4173,o23x4953,o23x4146,o23x4952,o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0135 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0136 : Tree := (.leaf [o23x4514,o23x4173,o23x4955,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0137 : Tree := (.split [o23x4547, o23x4178, o23x4548,
    o23x4343, o23x4350, o23x4081, o23x4503, o23x4175,
   o23x4034, o23x4556, o23x4878, o23x4168, o23x4280, o23x4812, o23x4938, o23x4935, o23x4743]
    q23x4f5Part0133 q23x4f5Part0134 q23x4f5Part0135 q23x4f5Part0136)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0138 : Tree := (.leaf [o23x4343, o23x4289, o23x4280,
    o23x4951, o23x4395])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0139 : Tree := (.leaf
    [o23x4285,o23x4286,o23x4163,o23x4221,o23x4289,o23x4805,o23x4280,o23x4873])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0140 : Tree := (.leaf
    [o23x4178,o23x4343,o23x4514,o23x4276,o23x4280])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0141 : Tree := (.leaf
    [o23x4178,o23x4514,o23x4550,o23x4554,o23x4805,o23x4276,o23x4865,o23x4395])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0142 : Tree := (.split [o23x4547, o23x4184, o23x4548,
    o23x4350, o23x4541, o23x4525, o23x4650, o23x4175,
   o23x4034, o23x4526, o23x4556, o23x4173, o23x4878, o23x4956, o23x4666, o23x4953, o23x4935,
   o23x4943, o23x4267, o23x4146] q23x4f5Part0138 q23x4f5Part0139 q23x4f5Part0140
    q23x4f5Part0141)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0143 : Tree := (.split [o23x4403, o23x4768, o23x4351,
    o23x4327, o23x4468, o23x4142, o23x4269, o23x4839,
   o23x4133, o23x4477, o23x4120, o23x4432, o23x4555, o23x4405, o23x4917, o23x4948, o23x4949,
   o23x4944, o23x4811, o23x4257, o23x4939, o23x4950, o23x4936, o23x4282, o23x4303, o23x4398,
   o23x4137] q23x4f5Part0127 q23x4f5Part0132 q23x4f5Part0137 q23x4f5Part0142)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0144 : Tree := (.leaf [o23x4217,
   o23x4117, o23x4280, o23x4665])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0145 : Tree := (.leaf [o23x4217,o23x4272,o23x4294])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0146 : Tree := (.leaf [o23x4350,o23x4175,o23x4665])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0147 : Tree := (.leaf [o23x4295,o23x4175,o23x4841])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0148 : Tree := (.split [o23x4768, o23x4548,
   o23x4351, o23x4221, o23x3973, o23x4192, o23x4120, o23x4074, o23x4257] q23x4f5Part0144
    q23x4f5Part0145 q23x4f5Part0146 q23x4f5Part0147)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0149 : Tree := (.leaf [o23x4217, o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0150 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0151 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0152 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0153 : Tree := (.split [o23x4272, o23x4295, o23x4617,
    o23x4221, o23x4550, o23x4192, o23x4034, o23x4826,
   o23x4135, o23x4074] q23x4f5Part0149 q23x4f5Part0150 q23x4f5Part0151 q23x4f5Part0152)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0154 : Tree := (.leaf [o23x4221, o23x3973, o23x4120])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0155 : Tree := (.leaf [o23x4295,o23x4617,o23x4554,o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0156 : Tree := (.leaf [o23x4120,o23x4554,o23x4561])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0157 : Tree := (.leaf [o23x4295,o23x4617,o23x4554])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0158 : Tree := (.split [o23x4768, o23x4548, o23x4350,
    o23x4550, o23x4551, o23x4175, o23x4665, o23x4445,
   o23x4257, o23x4841] q23x4f5Part0154 q23x4f5Part0155 q23x4f5Part0156 q23x4f5Part0157)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0159 : Tree := (.leaf [o23x4826, o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0160 : Tree := (.leaf [o23x4221,o23x4074,o23x4837])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0161 : Tree := (.leaf [o23x4350,o23x4837])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0162 : Tree := (.leaf [o23x4840,o23x4837])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0163 : Tree := (.split [o23x4768, o23x4295, o23x4548,
    o23x4617, o23x4550, o23x4554, o23x4958, o23x4841] q23x4f5Part0159 q23x4f5Part0160
    q23x4f5Part0161 q23x4f5Part0162)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0164 : Tree := (.split [o23x4547, o23x4285, o23x4286,
    o23x4163, o23x4219, o23x4468, o23x4130, o23x4142,
   o23x4289, o23x4839, o23x4302, o23x4805, o23x4526, o23x4405, o23x4825, o23x4556, o23x4173,
   o23x4878, o23x4412, o23x4254, o23x4833, o23x4957, o23x4560, o23x4277, o23x4873, o23x4943,
   o23x4267, o23x4303, o23x4830, o23x4146, o23x4954, o23x4299] q23x4f5Part0148 q23x4f5Part0153
    q23x4f5Part0158 q23x4f5Part0163)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0165 : Tree := (.split [o23x4271, o23x4273, o23x4524,
    o23x4141, o23x4287, o23x4305, o23x4549, o23x4288,
   o23x4151, o23x4407, o23x4118, o23x4222, o23x4301, o23x4213, o23x4089, o23x4553, o23x4275,
   o23x4404, o23x4820, o23x4940, o23x4834, o23x4932, o23x4559, o23x4941, o23x4836, o23x3981,
   o23x4859, o23x4136, o23x4306, o23x4809, o23x4942, o23x4934, o23x4308, o23x4290, o23x4231,
   o23x4771, o23x4278, o23x4180] q23x4f5Part0101 q23x4f5Part0122 q23x4f5Part0143
    q23x4f5Part0164)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0166 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0167 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0168 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0169 : Tree := (.leaf [o23x4351,o23x4173,o23x4412])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0170 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0171 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0172 : Tree := (.split [o23x4219, o23x4288, o23x4550,
    o23x4962, o23x4089, o23x4554, o23x4404, o23x4526,
   o23x4276, o23x4836, o23x4231, o23x4561, o23x4865, o23x4841, o23x4137] q23x4f5Part0168
    q23x4f5Part0169 q23x4f5Part0170 q23x4f5Part0171)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0173 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0174 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0175 : Tree := (.split [o23x4178, o23x4768, o23x4350,
    o23x4503, o23x4514, o23x4141,
   o23x4739, o23x4468, o23x4305, o23x4142, o23x4472, o23x4407, o23x4133, o23x4432, o23x4175,
   o23x4948, o23x4834, o23x4960, o23x4281, o23x4934, o23x4666, o23x4938, o23x4961, o23x4935,
   o23x4146, o23x4180] q23x4f5Part0167 q23x4f5Part0172 q23x4f5Part0173 q23x4f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0176 : Tree := (.leaf [o23x4285, o23x4163, o23x4525,
    o23x4175, o23x4965])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0177 : Tree := (.leaf [o23x4285,o23x4163,o23x4617,o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0178 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0179 : Tree := (.leaf
    [o23x4272,o23x4163,o23x4617,o23x4420,o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0180 : Tree := (.split [o23x4178, o23x4768, o23x4286,
    o23x4350, o23x4739, o23x4288, o23x4089,
   o23x4805, o23x4948, o23x4836] q23x4f5Part0176 q23x4f5Part0177 q23x4f5Part0178
    q23x4f5Part0179)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0181 : Tree := (.leaf [o23x4295, o23x4350, o23x4836])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0182 : Tree := (.leaf
    [o23x4272,o23x4295,o23x4840,o23x4438,o23x4836])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0183 : Tree := (.leaf [o23x4178,o23x4272,o23x4350,o23x4420])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0184 : Tree := (.leaf [o23x4178,o23x4272,o23x4420])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0185 : Tree := (.split [o23x4768, o23x4285, o23x4286,
    o23x4163, o23x4617, o23x4622, o23x4552, o23x4805,
   o23x4941, o23x4837] q23x4f5Part0181 q23x4f5Part0182 q23x4f5Part0183 q23x4f5Part0184)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0186 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0187 : Tree := (.leaf [o23x4286, o23x4350])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0188 : Tree := (.leaf [o23x4768,o23x4285,o23x4286])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0189 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0190 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0191 : Tree := (.split [o23x4178, o23x4272, o23x4617,
    o23x4420, o23x4525, o23x4622, o23x4805, o23x4433,
   o23x4840, o23x4390, o23x4225, o23x4853, o23x4965, o23x4440, o23x4571, o23x4837] q23x4f5Part0187
    q23x4f5Part0188 q23x4f5Part0189 q23x4f5Part0190)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0192 : Tree := (.split [o23x4514, o23x4219, o23x4141,
    o23x4287, o23x4468, o23x4305, o23x4142, o23x4407,
   o23x4550, o23x4144, o23x4553, o23x4554, o23x4404, o23x4526, o23x4527, o23x4276, o23x4412,
   o23x4820, o23x4557, o23x4834, o23x4559, o23x4443, o23x4934, o23x4963, o23x4666, o23x4964,
   o23x4231, o23x4561, o23x4865, o23x4841, o23x4267, o23x4771, o23x4830, o23x4146, o23x4299,
   o23x4137] q23x4f5Part0180 q23x4f5Part0185 q23x4f5Part0186 q23x4f5Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0193 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0194 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0195 : Tree := (.split [o23x4271, o23x4547, o23x4548,
    o23x4273, o23x4524, o23x4549, o23x4470, o23x4839,
   o23x4302, o23x4551, o23x4275, o23x4555, o23x4556, o23x4878, o23x4959, o23x4560, o23x4944,
   o23x4956, o23x4445, o23x4340, o23x4958, o23x4857, o23x4846, o23x4943, o23x4612, o23x4303,
   o23x4954, o23x4574] q23x4f5Part0175 q23x4f5Part0192 q23x4f5Part0193 q23x4f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x4f5Part0196 : Tree := (.split [] q23x4f5Part0080 q23x4f5Part0165
    q23x4f5Part0166 q23x4f5Part0195)

/-- Generated certificate tree. -/
noncomputable def q23x4f5 : Tree := q23x4f5Part0196
theorem okq23x4f5 : (covered 23 dirs23 (2, 1, 4) (0, 0, -1) (1, 1, 0) q23x4f5 |||
  (sunMask% [
      "8z380/1z50/2z68/8z99/192z40/1z61/1z106/508z20/4z14/4z176/401100188z27/1z83/1z2",
      "3/10000004z148/8z30/244z24/22000000000520000000048z25/4801z10/1z24/12z28/408z3",
      "0/8z95/a0000000001z20/28z18/4z59/2z86/20608004z10/c1z19/4040000408z28/1z48/1z1",
      "147/3800000004000000000c0000010082z52/10000008z28/2008z25/4011z13/3z61/88z13/8",
      "z14/20088z14/1000000000440010000008z13/8z94/1z16/16000000000400000000806004z53",
      "/1c01000000000184z16/448z18/200000240000000040000000002z95/4108z28/148z11/9008",
      "z87/14z22/4003z20/4z15/2808z19/80004040000008z17/2z44/40000088z16/8z934/2z45/2",
      "z22/8z1068/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
