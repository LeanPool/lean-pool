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


/-- Subdivision tree `q23x4f3` for the tripleq23x4face3 case. -/
noncomputable def q23x4f3Part0000 : Tree := (.leaf [o23x4409, o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0001 : Tree := (.leaf [o23x4409,o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0002 : Tree := (.leaf [o23x4409,o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0003 : Tree := (.leaf [o23x4409,o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0004 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x4378, o23x4265, o23x4354,
    o23x3962, o23x4140, o23x4143, o23x3964, o23x4379, o23x4060, o23x4269, o23x4380, o23x4411,
    o23x4213, o23x4144, o23x4815, o23x4816, o23x4134, o23x3977, o23x4393, o23x4279, o23x4386,
    o23x4277, o23x4578, o23x4166, o23x4196, o23x4387, o23x4293, o23x4053, o23x4539, o23x4200,
    o23x4388, o23x4148, o23x4400, o23x4817] q23x4f3Part0000 q23x4f3Part0001 q23x4f3Part0002
    q23x4f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0005 : Tree := (.leaf [o23x4403, o23x3957,
   o23x4386, o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0006 : Tree := (.leaf [o23x4403,o23x4314])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0007 : Tree := (.leaf [o23x4314,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0008 : Tree := (.leaf [o23x4403,o23x4314])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0009 : Tree := (.leaf [o23x4403,o23x4386])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0010 : Tree := (.split
    [o23x3957,o23x4075,o23x4088,o23x4402,o23x4135,o23x4050] q23x4f3Part0006 q23x4f3Part0007
    q23x4f3Part0008 q23x4f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0011 : Tree := (.leaf [o23x4403,o23x3957,o23x4819,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0012 : Tree := (.leaf [o23x4403,o23x4819,o23x4386,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0013 : Tree := (.split [o23x4268, o23x4271, o23x4272,
    o23x3953, o23x4110, o23x4354, o23x4221, o23x4269,
   o23x4244, o23x4134, o23x4818, o23x4279, o23x4228, o23x4278] q23x4f3Part0005 q23x4f3Part0010
    q23x4f3Part0011 q23x4f3Part0012)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0014 : Tree := (.leaf [o23x3953, o23x4815, o23x4625,
   o23x4386])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0015 : Tree := (.leaf [o23x4625,o23x4386])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0016 : Tree := (.leaf [o23x3957,o23x4550])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0017 : Tree := (.leaf [o23x4550])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0018 : Tree := (.leaf [o23x4550,o23x4625])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0019 : Tree := (.split [o23x3953,o23x4278] q23x4f3Part0015
    q23x4f3Part0016 q23x4f3Part0017 q23x4f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0020 : Tree := (.leaf [o23x3953])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0021 : Tree := (.leaf [o23x3953])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0022 : Tree := (.leaf [o23x4469])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0023 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0024 : Tree := (.split [o23x4550, o23x4552, o23x4625,
    o23x4433, o23x4600, o23x4557, o23x4571, o23x4267] q23x4f3Part0020 q23x4f3Part0021
    q23x4f3Part0022 q23x4f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0025 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0026 : Tree := (.split [o23x4268, o23x4271, o23x4547,
    o23x4272, o23x4617, o23x4287, o23x4221, o23x4144,
   o23x4244, o23x4820, o23x4819, o23x4686, o23x4569] q23x4f3Part0014 q23x4f3Part0019
    q23x4f3Part0024 q23x4f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0027 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0028 : Tree := (.leaf [o23x3964])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0029 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0030 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0031 : Tree := (.leaf [o23x4287,o23x4821])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0032 : Tree := (.split [o23x4265,o23x4354] q23x4f3Part0028
    q23x4f3Part0029 q23x4f3Part0030 q23x4f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0033 : Tree := (.leaf [o23x4354])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0034 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0035 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0036 : Tree := (.leaf [o23x4527])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0037 : Tree := (.split [o23x4265,o23x4287,o23x4821]
    q23x4f3Part0033 q23x4f3Part0034 q23x4f3Part0035 q23x4f3Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0038 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0039 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0040 : Tree := (.leaf [o23x4265,o23x4287,o23x4527])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0041 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0042 : Tree := (.split [o23x4821] q23x4f3Part0038
    q23x4f3Part0039 q23x4f3Part0040 q23x4f3Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0043 : Tree := (.split [o23x4409, o23x4547, o23x3953,
    o23x4596, o23x4285, o23x4295, o23x4060, o23x4411,
   o23x4816, o23x4134, o23x4627, o23x4215, o23x4388] q23x4f3Part0027 q23x4f3Part0032
    q23x4f3Part0037 q23x4f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0044 : Tree := (.split [o23x4217, o23x4286, o23x4084,
    o23x4129, o23x4058, o23x4131, o23x4274,
    o23x4664, o23x4212, o23x4132, o23x4385, o23x4410, o23x4648, o23x4640, o23x4804, o23x4805,
    o23x4390, o23x4806, o23x4193, o23x4412, o23x4807, o23x4665, o23x4808, o23x4809, o23x4165,
    o23x4810, o23x4629, o23x4811, o23x4291, o23x4122, o23x4812, o23x4315, o23x4384, o23x4813,
    o23x4395, o23x4397, o23x4398, o23x4049, o23x4299, o23x4127, o23x4413, o23x4236, o23x4150,
    o23x4814, o23x4401] q23x4f3Part0004 q23x4f3Part0013 q23x4f3Part0026 q23x4f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0046 : Tree := (.leaf [o23x4246,o23x4002])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0047 : Tree := (.leaf [o23x4246,o23x4002])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0049 : Tree := (.split [o23x4117, o23x4131] q23x4f3Part0045
    q23x4f3Part0046 q23x4f3Part0047 q23x4f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0050 : Tree := (.leaf [o23x4117,o23x4131,o23x4246,o23x4002])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0051 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0052 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0053 : Tree := (.split [o23x4217,
   o23x4218, o23x4273, o23x4084, o23x4163, o23x4514, o23x4141, o23x3957, o23x4088, o23x4244,
   o23x4806, o23x4193, o23x4134, o23x4818, o23x4686, o23x4278, o23x4146, o23x4050] q23x4f3Part0049
    q23x4f3Part0050 q23x4f3Part0051 q23x4f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0054 : Tree := (.leaf [o23x4193])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0055 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0056 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0057 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0058 : Tree := (.split [o23x4218, o23x3957, o23x4117,
    o23x4131, o23x4806] q23x4f3Part0054 q23x4f3Part0055 q23x4f3Part0056 q23x4f3Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0059 : Tree := (.leaf [o23x4806])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0060 : Tree := (.leaf [o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0062 : Tree := (.leaf [o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0063 : Tree := (.split [o23x4547,o23x4218,o23x3957]
    q23x4f3Part0059 q23x4f3Part0060 q23x4f3Part0061 q23x4f3Part0062)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0064 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0065 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0068 : Tree := (.split
    [o23x4547,o23x4305,o23x4550,o23x4570,o23x4834] q23x4f3Part0064 q23x4f3Part0065
    q23x4f3Part0066 q23x4f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0069 : Tree := (.leaf [o23x4547,o23x4218,o23x3957,o23x4550])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0070 : Tree := (.split [o23x4217, o23x4273, o23x4163,
    o23x4219, o23x4389, o23x4289, o23x4191, o23x4088,
   o23x4192, o23x4173, o23x4244, o23x4527, o23x4225, o23x4434, o23x4246, o23x4833, o23x4278,
   o23x4146, o23x4002, o23x4050] q23x4f3Part0058 q23x4f3Part0063 q23x4f3Part0068
    q23x4f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0071 : Tree := (.leaf [o23x4218,
   o23x4806])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0072 : Tree := (.leaf [o23x4305,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0073 : Tree := (.leaf [o23x4305])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0074 : Tree := (.leaf [o23x4305,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0075 : Tree := (.split [o23x4217, o23x4192, o23x4833,
    o23x4835] q23x4f3Part0071 q23x4f3Part0072 q23x4f3Part0073 q23x4f3Part0074)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0076 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0077 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0078 : Tree := (.leaf [o23x4468])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0079 : Tree := (.leaf [o23x4265])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0080 : Tree := (.split
    [o23x4305,o23x4192,o23x4833,o23x4836,o23x4002] q23x4f3Part0076 q23x4f3Part0077
    q23x4f3Part0078 q23x4f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0083 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0085 : Tree := (.split
    [o23x4468,o23x4305,o23x4833,o23x4835,o23x4836,o23x4837] q23x4f3Part0081 q23x4f3Part0082
    q23x4f3Part0083 q23x4f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0086 : Tree := (.leaf [o23x4084,o23x4833,o23x4836,o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0087 : Tree := (.leaf [o23x4833,o23x4836,o23x4837])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0088 : Tree := (.leaf
    [o23x4378,o23x4833,o23x4438,o23x4836,o23x4837])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0089 : Tree := (.leaf [o23x4084,o23x4378,o23x4438,o23x4523])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0090 : Tree := (.split [o23x4265,o23x4305,o23x4835]
    q23x4f3Part0086 q23x4f3Part0087 q23x4f3Part0088 q23x4f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0091 : Tree := (.split [o23x4547, o23x4273, o23x4524,
    o23x4163, o23x4219, o23x4389, o23x4550, o23x4289,
   o23x4552, o23x4404, o23x4556, o23x4173, o23x4527, o23x4225, o23x4834, o23x4559, o23x4560,
   o23x4571, o23x4278] q23x4f3Part0075 q23x4f3Part0080 q23x4f3Part0085 q23x4f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0092 : Tree := (.leaf [o23x3953, o23x3957])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0093 : Tree := (.leaf [o23x4218,o23x3957])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0094 : Tree := (.leaf [o23x4219])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0095 : Tree := (.leaf [o23x3953])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0096 : Tree := (.split [o23x4217, o23x4163,
   o23x4314, o23x4523, o23x4686, o23x4813] q23x4f3Part0092 q23x4f3Part0093 q23x4f3Part0094
    q23x4f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0097 : Tree := (.leaf [o23x4218,o23x3957])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0098 : Tree := (.leaf [o23x4218,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0099 : Tree := (.leaf [o23x4833,o23x4834])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0100 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0101 : Tree := (.split
    [o23x4217,o23x4273,o23x4163,o23x4219,o23x4527] q23x4f3Part0097 q23x4f3Part0098
    q23x4f3Part0099 q23x4f3Part0100)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0102 : Tree := (.leaf [o23x4217, o23x4438])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0103 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0104 : Tree := (.leaf [o23x4438,o23x4278])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0105 : Tree := (.leaf [o23x4438])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0106 : Tree := (.split [o23x4273, o23x4163, o23x4219,
    o23x4515, o23x4527, o23x4834, o23x4559, o23x4560,
   o23x4523, o23x4146] q23x4f3Part0102 q23x4f3Part0103 q23x4f3Part0104 q23x4f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0107 : Tree := (.leaf [o23x4217,
   o23x4163])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0108 : Tree := (.leaf [o23x4217,o23x4163,o23x4314])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0109 : Tree := (.leaf [o23x4314,o23x4515,o23x4834,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0110 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0111 : Tree := (.split [o23x4378, o23x4469, o23x4244,
    o23x4438, o23x4838, o23x4523, o23x4686] q23x4f3Part0107 q23x4f3Part0108 q23x4f3Part0109
    q23x4f3Part0110)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0112 : Tree := (.split [o23x4547, o23x4084, o23x4514,
    o23x4265, o23x4389, o23x4550, o23x4556, o23x4193,
   o23x4225, o23x4557, o23x4570, o23x4819, o23x4571, o23x4300] q23x4f3Part0096 q23x4f3Part0101
    q23x4f3Part0106 q23x4f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0113 : Tree := (.split [o23x4268, o23x4271, o23x4272,
    o23x4287, o23x4304, o23x4221, o23x4407, o23x4822,
   o23x4269, o23x4402, o23x4410, o23x4302, o23x4294, o23x4823, o23x4805, o23x4824, o23x4825,
   o23x4826, o23x4276, o23x4820, o23x4135, o23x4827, o23x4828, o23x4829, o23x4392, o23x4267,
   o23x4101, o23x4830, o23x4831, o23x4071, o23x4832, o23x4105, o23x4299] q23x4f3Part0053
    q23x4f3Part0070 q23x4f3Part0091 q23x4f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0114 : Tree := (.leaf [o23x4625, o23x4838])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0115 : Tree := (.leaf [o23x4838,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0117 : Tree := (.leaf [o23x4625,o23x4838,o23x4576])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0118 : Tree := (.split [o23x4271, o23x4129, o23x4624,
    o23x4556, o23x4105, o23x4299] q23x4f3Part0114 q23x4f3Part0115 q23x4f3Part0116
    q23x4f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0119 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0120 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0121 : Tree := (.leaf [o23x4273,o23x4429])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0122 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0123 : Tree := (.split [o23x4407, o23x4553, o23x4556,
    o23x4820, o23x4146, o23x4105, o23x4299, o23x4241,
   o23x4264] q23x4f3Part0119 q23x4f3Part0120 q23x4f3Part0121 q23x4f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0124 : Tree := (.leaf [o23x4418, o23x4624,
   o23x4850])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0125 : Tree := (.leaf [o23x4820,o23x4850,o23x4264])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0126 : Tree := (.leaf [o23x4418,o23x4851,o23x4440,o23x4455])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0127 : Tree := (.leaf
    [o23x4418,o23x4624,o23x4440,o23x4455,o23x4852,o23x4850])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0128 : Tree := (.split [o23x4407, o23x4429, o23x4480,
    o23x4553, o23x4146, o23x4299] q23x4f3Part0124 q23x4f3Part0125 q23x4f3Part0126
    q23x4f3Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0129 : Tree := (.leaf [o23x4596,o23x4407])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0130 : Tree := (.leaf [o23x4407,o23x4647,o23x4299])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0131 : Tree := (.leaf [o23x4407,o23x4647,o23x4852,o23x4299])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0132 : Tree := (.leaf [o23x4596,o23x4647])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0133 : Tree := (.split
    [o23x4418,o23x4429,o23x4624,o23x4480,o23x4576,o23x4850] q23x4f3Part0129 q23x4f3Part0130
    q23x4f3Part0131 q23x4f3Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0134 : Tree := (.split [o23x4547, o23x4617,
   o23x4378, o23x4514, o23x4265, o23x4287, o23x4221, o23x4426, o23x4550, o23x4143, o23x4302,
   o23x4585, o23x4824, o23x4276, o23x4135, o23x4845, o23x4846, o23x4847, o23x4848, o23x4832,
   o23x4849, o23x4644] q23x4f3Part0118 q23x4f3Part0123 q23x4f3Part0128 q23x4f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0135 : Tree := (.leaf [o23x4271,
   o23x4305])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0136 : Tree := (.leaf [o23x4271,o23x4163,o23x4305])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0137 : Tree := (.leaf [o23x4271,o23x4548,o23x4305])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0138 : Tree := (.leaf [o23x4429,o23x4585])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0139 : Tree := (.split [o23x4265, o23x4219, o23x4287,
   o23x4221, o23x4820, o23x4135, o23x4105, o23x4644, o23x4241, o23x4264] q23x4f3Part0135
    q23x4f3Part0136 q23x4f3Part0137 q23x4f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0140 : Tree := (.leaf [o23x4163, o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0141 : Tree := (.leaf [o23x4163,o23x4836])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0143 : Tree := (.leaf [o23x4221])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0144 : Tree := (.split [o23x4271, o23x4548, o23x4287,
    o23x4305, o23x4551, o23x4820, o23x4135, o23x4277] q23x4f3Part0140 q23x4f3Part0141
    q23x4f3Part0142 q23x4f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0146 : Tree := (.leaf [o23x4178])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0147 : Tree := (.leaf [o23x4494])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0148 : Tree := (.leaf [o23x4494])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0149 : Tree := (.split
    [o23x4271,o23x4548,o23x4287,o23x4305,o23x4551,o23x4853,o23x4440] q23x4f3Part0145
    q23x4f3Part0146 q23x4f3Part0147 q23x4f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0150 : Tree := (.leaf [o23x4135, o23x4264])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0151 : Tree := (.leaf [o23x4271,o23x4305,o23x4135])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0152 : Tree := (.leaf [o23x4271,o23x4455,o23x4855])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0153 : Tree := (.leaf [o23x4418,o23x4135,o23x4455,o23x4855])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0154 : Tree := (.split [o23x4548, o23x4265, o23x4287,
    o23x4429, o23x4551, o23x4585, o23x4853, o23x4440,
   o23x4494, o23x4854] q23x4f3Part0150 q23x4f3Part0151 q23x4f3Part0152 q23x4f3Part0153)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0155 : Tree := (.split [o23x4547, o23x4273, o23x4617,
    o23x4514, o23x4468, o23x4407, o23x4525, o23x4550,
   o23x4143, o23x4223, o23x4302, o23x4553, o23x4805, o23x4555, o23x4556, o23x4276, o23x4443,
   o23x4846, o23x4146, o23x4832, o23x4299, o23x4849] q23x4f3Part0139 q23x4f3Part0144
    q23x4f3Part0149 q23x4f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0160 : Tree := (.split [o23x4407, o23x4302, o23x4832]
    q23x4f3Part0156 q23x4f3Part0157 q23x4f3Part0158 q23x4f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0161 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0162 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0163 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0164 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0165 : Tree := (.split [o23x4271,o23x4407,o23x4302]
    q23x4f3Part0161 q23x4f3Part0162 q23x4f3Part0163 q23x4f3Part0164)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0166 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0167 : Tree := (.leaf [o23x4415,o23x4416,o23x4509])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0168 : Tree := (.split [o23x4547, o23x4418, o23x4548,
    o23x4617, o23x4514, o23x4468, o23x4426, o23x4525,
   o23x4550, o23x4274, o23x4647, o23x4429, o23x4551, o23x4480, o23x4553, o23x4555, o23x4276,
   o23x4853, o23x4440, o23x4856, o23x4857, o23x4846, o23x4494, o23x4455, o23x4146, o23x4852,
   o23x4299, o23x4512, o23x4563] q23x4f3Part0160 q23x4f3Part0165 q23x4f3Part0166
    q23x4f3Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0169 : Tree := (.leaf [o23x4624, o23x4850])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0170 : Tree := (.leaf [o23x4624,o23x4455])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0171 : Tree := (.leaf [o23x4455])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0172 : Tree := (.leaf [o23x4455,o23x4850])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0173 : Tree := (.split [o23x4547,
   o23x4596, o23x4519] q23x4f3Part0169 q23x4f3Part0170 q23x4f3Part0171 q23x4f3Part0172)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0174 : Tree := (.leaf [o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0176 : Tree := (.leaf [o23x4416,o23x4551])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0177 : Tree := (.leaf [o23x4416])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0178 : Tree := (.split
    [o23x4547,o23x4440,o23x4856,o23x4455,o23x4299] q23x4f3Part0174 q23x4f3Part0175
    q23x4f3Part0176 q23x4f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0179 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0180 : Tree := (.leaf [o23x4551])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0181 : Tree := (.leaf [o23x4428,o23x4551])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0183 : Tree := (.split [o23x4415,o23x4416,o23x4455,o23x4459]
    q23x4f3Part0179 q23x4f3Part0180 q23x4f3Part0181 q23x4f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0188 : Tree := (.split [o23x4547,o23x4596,o23x4519,o23x4455]
    q23x4f3Part0184 q23x4f3Part0185 q23x4f3Part0186 q23x4f3Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0189 : Tree := (.split [o23x4403, o23x4418, o23x4378,
    o23x4514, o23x4265, o23x4618, o23x4287, o23x4471,
   o23x4426, o23x4647, o23x4429, o23x4648, o23x4858, o23x4566, o23x4480, o23x4431, o23x4804,
   o23x4432, o23x4555, o23x4509, o23x4859, o23x4860, o23x4456, o23x4848, o23x4852, o23x4576,
   o23x4574, o23x4539, o23x4861, o23x4575, o23x4517, o23x4563, o23x4564] q23x4f3Part0173
    q23x4f3Part0178 q23x4f3Part0183 q23x4f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0190 : Tree := (.split [o23x4268, o23x4272, o23x4568,
    o23x4243, o23x4524, o23x4389, o23x4314, o23x4304,
   o23x4469, o23x4579, o23x4385, o23x4301, o23x4839, o23x4622, o23x4144, o23x4552, o23x4433,
   o23x4840, o23x4390, o23x4527, o23x4225, o23x4534, o23x4557, o23x4438, o23x4834, o23x4279,
   o23x4386, o23x4558, o23x4559, o23x4571, o23x4573, o23x4841, o23x4842, o23x4267, o23x4837,
   o23x4397, o23x4613, o23x4300, o23x4458, o23x4843, o23x4844] q23x4f3Part0134 q23x4f3Part0155
    q23x4f3Part0168 q23x4f3Part0189)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0191 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0192 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0193 : Tree := (.leaf [o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0194 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0195 : Tree := (.split [o23x4540, o23x4421, o23x4815,
   o23x4646] q23x4f3Part0191 q23x4f3Part0192 q23x4f3Part0193 q23x4f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0196 : Tree := (.leaf [o23x4162,o23x4084,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0197 : Tree := (.leaf [o23x4646])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0198 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0199 : Tree := (.leaf [o23x4461])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0200 : Tree := (.leaf [o23x4646])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0201 : Tree := (.split [o23x4268,o23x4540] q23x4f3Part0197
    q23x4f3Part0198 q23x4f3Part0199 q23x4f3Part0200)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0202 : Tree := (.leaf [o23x4015,o23x4815])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0203 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0204 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0206 : Tree := (.split [o23x4540,o23x4421,o23x4646]
    q23x4f3Part0202 q23x4f3Part0203 q23x4f3Part0204 q23x4f3Part0205)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0207 : Tree := (.split [o23x4409, o23x4596, o23x4285,
    o23x4286, o23x4617, o23x4618, o23x4129, o23x4058, o23x4211,
   o23x4425, o23x4474, o23x4821, o23x4391, o23x4867, o23x4868, o23x4651, o23x4067, o23x4134,
   o23x4412, o23x4807, o23x4869, o23x4627, o23x4601, o23x4838, o23x4441, o23x4870, o23x4871,
   o23x4375, o23x4872, o23x4264, o23x4401, o23x4011] q23x4f3Part0195 q23x4f3Part0196
    q23x4f3Part0201 q23x4f3Part0206)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0208 : Tree := (.leaf [o23x4409, o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0209 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0210 : Tree := (.leaf [o23x4524,o23x4216,o23x4244,o23x4600])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0211 : Tree := (.leaf [o23x4596,o23x4524])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0212 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0213 : Tree := (.split [o23x4271, o23x4389, o23x4618,
    o23x4314, o23x4129, o23x4469, o23x4550, o23x4557,
   o23x4838, o23x4267, o23x4875] q23x4f3Part0209 q23x4f3Part0210 q23x4f3Part0211
    q23x4f3Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0214 : Tree := (.leaf [o23x4876, o23x4129])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0215 : Tree := (.leaf
    [o23x4243,o23x4129,o23x4559,o23x4838,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0216 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0217 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0218 : Tree := (.split [o23x4596, o23x4568, o23x4519,
    o23x4524, o23x4389, o23x4469, o23x4550, o23x4480,
   o23x4557, o23x4842, o23x4875, o23x4832, o23x4563, o23x4544] q23x4f3Part0214 q23x4f3Part0215
    q23x4f3Part0216 q23x4f3Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0219 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0220 : Tree := (.leaf [o23x4877])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0221 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0222 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0223 : Tree := (.split [o23x4540, o23x4596, o23x4876,
    o23x4524, o23x4858, o23x4875, o23x4198, o23x4375,
   o23x4563] q23x4f3Part0219 q23x4f3Part0220 q23x4f3Part0221 q23x4f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0224 : Tree := (.split [o23x4268, o23x4272, o23x4617,
    o23x4514, o23x4391, o23x4641, o23x4624, o23x4144,
   o23x4302, o23x4585, o23x4433, o23x4824, o23x4651, o23x4225, o23x4819, o23x4571, o23x4277,
   o23x4845, o23x4873, o23x4494, o23x4847, o23x4576, o23x4850, o23x4874, o23x4574, o23x4458,
   o23x4849, o23x4264, o23x4253, o23x4656, o23x4148] q23x4f3Part0208 q23x4f3Part0213
    q23x4f3Part0218 q23x4f3Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0225 : Tree := (.leaf [o23x4073, o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0226 : Tree := (.leaf [o23x4073,o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0227 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0228 : Tree := (.leaf [o23x4568])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0229 : Tree := (.leaf [o23x4568])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0230 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0231 : Tree := (.split [o23x4073,o23x4647] q23x4f3Part0227
    q23x4f3Part0228 q23x4f3Part0229 q23x4f3Part0230)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0232 : Tree := (.leaf [o23x4073,o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0233 : Tree := (.split [o23x4268, o23x4272, o23x4596,
    o23x4519, o23x4524, o23x4514, o23x4618, o23x4469,
   o23x4877, o23x4429, o23x4858, o23x4391, o23x4478, o23x4566, o23x4480, o23x4804, o23x4433,
   o23x4481, o23x4651, o23x4878, o23x4225, o23x4509, o23x4571, o23x4443, o23x4860, o23x4873,
   o23x4612, o23x4392, o23x4576, o23x4497, o23x4574, o23x4563, o23x4461, o23x4656, o23x4499,
   o23x4544] q23x4f3Part0225 q23x4f3Part0226 q23x4f3Part0231 q23x4f3Part0232)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0236 : Tree := (.leaf [o23x4461])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0238 : Tree := (.split [o23x4129, o23x4668, o23x4375,
    o23x4646, o23x4637] q23x4f3Part0234 q23x4f3Part0235 q23x4f3Part0236 q23x4f3Part0237)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0239 : Tree := (.leaf [o23x4646])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0241 : Tree := (.leaf [o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0243 : Tree := (.split
    [o23x4129,o23x4469,o23x4668,o23x4868,o23x4461] q23x4f3Part0239 q23x4f3Part0240
    q23x4f3Part0241 q23x4f3Part0242)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0244 : Tree := (.leaf [o23x4668])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0245 : Tree := (.leaf [o23x4668,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0246 : Tree := (.leaf [o23x4647,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0247 : Tree := (.leaf [o23x4668,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0248 : Tree := (.split [o23x4469,o23x4622,o23x4599,o23x4461]
    q23x4f3Part0244 q23x4f3Part0245 q23x4f3Part0246 q23x4f3Part0247)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0251 : Tree := (.leaf [o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0252 : Tree := (.leaf [o23x4622,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0253 : Tree := (.split
    [o23x4469,o23x4668,o23x4599,o23x4461,o23x4646] q23x4f3Part0249 q23x4f3Part0250
    q23x4f3Part0251 q23x4f3Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0254 : Tree := (.split [o23x4268, o23x4073, o23x4540,
    o23x4596, o23x4519, o23x4467, o23x4618, o23x4520,
   o23x4429, o23x4391, o23x4627] q23x4f3Part0238 q23x4f3Part0243 q23x4f3Part0248
    q23x4f3Part0253)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0255 : Tree := (.split [o23x4547, o23x4295, o23x4418,
    o23x4378, o23x4265, o23x4287, o23x4304, o23x4426,
   o23x4579, o23x4411, o23x4648, o23x4552, o23x4625, o23x4164, o23x4390, o23x4527, o23x4393,
   o23x4438, o23x4808, o23x4386, o23x4862, o23x4863, o23x4666, o23x4653, o23x4864, o23x4292,
   o23x4865, o23x4206, o23x4456, o23x4848, o23x4516, o23x4655, o23x4636, o23x4866] q23x4f3Part0207
    q23x4f3Part0224 q23x4f3Part0233 q23x4f3Part0254)
/-- Generated certificate helper. -/
noncomputable def q23x4f3Part0256 : Tree := (.split [] q23x4f3Part0044 q23x4f3Part0113
    q23x4f3Part0190 q23x4f3Part0255)

/-- Generated certificate tree. -/
noncomputable def q23x4f3 : Tree := q23x4f3Part0256
theorem okq23x4f3 : (covered 23 dirs23 (2, 1, 4) (0, -1, 0) (1, 0, 1) q23x4f3 |||
  (sunMask% [
      "5z56/1z420/400021z53/1000020100400005z64/402z13/8z46/e0408501021008108081z27/1",
      "08z14/1z10/211z18/4z14/1z14/1z18/3z34/1z515/2002z16/1088z10/88z14/8z46/1z37/80",
      "0002z2269/4z390/1z182/402z28/2z25/1z15/48z127/801z27/1z20/80400001z269/44z28/2",
      "z106/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
