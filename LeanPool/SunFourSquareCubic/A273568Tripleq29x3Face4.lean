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


/-- Subdivision tree `q29x3f4` for the tripleq29x3face4 case. -/
noncomputable def q29x3f4_part_0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0002 : Tree := (.leaf [o29x3811, o29x3764, o29x4498])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0003 : Tree := (.leaf [o29x4083,o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0004 : Tree := (.leaf [o29x4083,o29x4198])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0005 : Tree := (.leaf [o29x4083])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0006 : Tree := (.split [o29x3977, o29x4084, o29x4296,
    o29x3872, o29x3924,
   o29x4366, o29x3886, o29x4388, o29x4391, o29x4014, o29x4799, o29x4399, o29x4062] q29x3f4_part_0002
    q29x3f4_part_0003 q29x3f4_part_0004 q29x3f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0007 : Tree := (.leaf [o29x3977, o29x3764, o29x3924,
    o29x3726,
   o29x4810])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0008 : Tree := (.leaf
    [o29x4328,o29x3764,o29x3713,o29x3781,o29x4010,o29x3726,o29x4811,o29x3753,o29x3930])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0009 : Tree := (.leaf [o29x4083,o29x4085,o29x3764])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0010 : Tree := (.leaf [o29x4083,o29x4085,o29x3764])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0011 : Tree := (.split [o29x3811, o29x4361, o29x4602,
    o29x4800, o29x3777, o29x4408, o29x4736, o29x4801,
   o29x3948, o29x3886, o29x4353, o29x4431, o29x4375, o29x4415, o29x4378, o29x4427, o29x4802,
   o29x4803, o29x4804, o29x4805, o29x4806, o29x4807, o29x4392, o29x4498, o29x4014, o29x4808,
   o29x4799, o29x4809, o29x4062, o29x4082] q29x3f4_part_0007 q29x3f4_part_0008 q29x3f4_part_0009
    q29x3f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0012 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0013 : Tree := (.leaf [o29x3886,o29x4353,o29x4803,o29x4799])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0014 : Tree := (.leaf [o29x4273,o29x4365,o29x4812])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0015 : Tree := (.leaf [o29x4812,o29x4799])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0016 : Tree := (.split [o29x4083, o29x4084, o29x4198,
    o29x4501, o29x4085, o29x4201, o29x4040, o29x4005,
   o29x4329, o29x4474, o29x4806] q29x3f4_part_0012 q29x3f4_part_0013 q29x3f4_part_0014
    q29x3f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0017 : Tree := (.leaf [o29x4084, o29x3872, o29x4201,
    o29x4040, o29x4451, o29x4474, o29x4803,
   o29x4817, o29x4804, o29x4392, o29x4014])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0018 : Tree := (.leaf
    [o29x3811,o29x4800,o29x3777,o29x4804,o29x4818,o29x4498])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0019 : Tree := (.leaf
    [o29x4084,o29x4198,o29x4199,o29x4201,o29x4040,o29x4350,o29x4818])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0020 : Tree := (.leaf [o29x4199, o29x4018, o29x4201,
    o29x4350, o29x4451, o29x4473, o29x4817, o29x4804,
   o29x4818, o29x4133])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0021 : Tree := (.split [o29x4083, o29x4085, o29x4361,
    o29x4086, o29x4602, o29x4298, o29x4329, o29x4353,
   o29x4813, o29x4385, o29x4814, o29x4815, o29x4816, o29x4319, o29x4805, o29x4806, o29x4807,
   o29x4799] q29x3f4_part_0017 q29x3f4_part_0018 q29x3f4_part_0019 q29x3f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0022 : Tree := (.split [o29x4402, o29x4003, o29x3885,
    o29x3981, o29x4362, o29x4363, o29x4347, o29x4364,
   o29x4093, o29x4489, o29x4604, o29x4042, o29x3771, o29x4337, o29x4605, o29x4404, o29x4475,
   o29x4606, o29x4464, o29x4492, o29x4100, o29x4368, o29x4503, o29x4369, o29x4407, o29x4101,
   o29x3989, o29x4103, o29x4372, o29x4787, o29x4104, o29x4373, o29x4483, o29x3959, o29x4376,
   o29x4421, o29x4715, o29x4379, o29x4045, o29x4067, o29x4788, o29x3922, o29x4558, o29x4478,
   o29x4109, o29x4110, o29x4382, o29x4384, o29x4115, o29x4417, o29x4789, o29x4544, o29x4790,
   o29x4791, o29x4387, o29x4457, o29x4000, o29x4001, o29x4423, o29x4495, o29x4792, o29x4793,
   o29x4794, o29x4795, o29x4608, o29x4796, o29x4048, o29x4530, o29x4797, o29x4798, o29x4330,
   o29x4393, o29x4127, o29x3976] q29x3f4_part_0006 q29x3f4_part_0011 q29x3f4_part_0016
    q29x3f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0023 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0024 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0025 : Tree := (.leaf
    [o29x4083,o29x4085,o29x4042,o29x4368,o29x4372,o29x4792,o29x4818,o29x4530,o29x4127])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0026 : Tree := (.leaf [o29x3760, o29x4085, o29x4289,
    o29x4475, o29x4611, o29x4670, o29x4828, o29x4468,
   o29x4719, o29x4792, o29x4319, o29x4829, o29x4598, o29x4530, o29x4830, o29x4133])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0027 : Tree := (.split [o29x3811, o29x4402, o29x3979,
   o29x3713, o29x4363, o29x4604, o29x3771, o29x4408, o29x4101, o29x3781, o29x4801, o29x4644,
   o29x3989, o29x3886, o29x3726, o29x3959, o29x4376, o29x4507, o29x3922, o29x4558, o29x4803,
   o29x4794, o29x4075, o29x4797, o29x3751, o29x4808, o29x4393, o29x4810] q29x3f4_part_0023
    q29x3f4_part_0024 q29x3f4_part_0025 q29x3f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0028 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0029 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0031 : Tree := (.leaf [o29x3766,o29x3821,o29x4355,o29x4831])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0032 : Tree := (.split [o29x3811, o29x4643, o29x3760,
    o29x3709, o29x3979, o29x3713, o29x3771, o29x3726,
   o29x3959, o29x3968, o29x3922, o29x4830] q29x3f4_part_0028 q29x3f4_part_0029 q29x3f4_part_0030
    q29x3f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0033 : Tree := (.leaf [o29x3811, o29x4042, o29x4368,
    o29x4393])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0034 : Tree := (.leaf [o29x3811,o29x3760])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0035 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0036 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0037 : Tree := (.split [o29x4083, o29x4085, o29x4289,
    o29x4086, o29x4402, o29x4604, o29x3771, o29x4475,
   o29x4611, o29x4210, o29x4407, o29x4101, o29x3989, o29x4813, o29x4156, o29x4483, o29x4109,
   o29x4384, o29x4115, o29x4832, o29x4001, o29x4792, o29x4319, o29x4818, o29x4693, o29x4598,
   o29x4530, o29x4797, o29x4228, o29x4133] q29x3f4_part_0033 q29x3f4_part_0034 q29x3f4_part_0035
    q29x3f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0038 : Tree := (.leaf [o29x4083,
   o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0039 : Tree := (.leaf
    [o29x3713,o29x4088,o29x3771,o29x3837,o29x3821,o29x3922,o29x4831,o29x4724,o29x4830])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0040 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0041 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0042 : Tree := (.split [o29x4643, o29x3760, o29x3709,
    o29x3979, o29x4450, o29x4331, o29x4611, o29x3781,
   o29x4373, o29x4695, o29x4355, o29x4722, o29x3794, o29x4832, o29x4833] q29x3f4_part_0038
    q29x3f4_part_0039 q29x3f4_part_0040 q29x3f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0043 : Tree := (.split [o29x4361, o29x4344, o29x4347,
    o29x4093, o29x4489, o29x4683, o29x4602, o29x4800,
   o29x4337, o29x4819, o29x4605, o29x4404, o29x4492, o29x4100, o29x4369, o29x4429, o29x4410,
   o29x4740, o29x4736, o29x3948, o29x4103, o29x4353, o29x4431, o29x4576, o29x4820, o29x4715,
   o29x4378, o29x4427, o29x4802, o29x4067, o29x4821, o29x4478, o29x4822, o29x4823, o29x4814,
   o29x4824, o29x4457, o29x4423, o29x4748, o29x4817, o29x4804, o29x4805, o29x4608, o29x4706,
   o29x4796, o29x4048, o29x4806, o29x4825, o29x4811, o29x4807, o29x4330, o29x4498, o29x4799,
   o29x4809, o29x4533, o29x4082, o29x4826, o29x4827] q29x3f4_part_0027 q29x3f4_part_0032
    q29x3f4_part_0037 q29x3f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0044 : Tree := (.split [o29x4335, o29x3812, o29x3814,
    o29x4343, o29x4403, o29x4426, o29x4051,
    o29x3866, o29x4346, o29x4406, o29x4409, o29x4713, o29x3819, o29x4768, o29x3783, o29x4769,
    o29x4411, o29x4770, o29x4412, o29x4374, o29x4066, o29x4021, o29x4574, o29x4698, o29x4771,
    o29x4575, o29x3788, o29x3996, o29x3790, o29x4772, o29x4773, o29x4774, o29x4775, o29x4383,
    o29x4521, o29x4776, o29x4777, o29x4778, o29x4779, o29x4532, o29x4074, o29x4780, o29x4781,
    o29x4782, o29x4609, o29x4079, o29x3865, o29x4783, o29x4418, o29x4784, o29x4785, o29x4786,
    o29x4395, o29x4756, o29x4556, o29x4130, o29x3826, o29x4460, o29x4497, o29x3827]
    q29x3f4_part_0000 q29x3f4_part_0001 q29x3f4_part_0022 q29x3f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0045 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0046 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0047 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0048 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0049 : Tree := (.leaf [o29x3766, o29x3842, o29x3922,
    o29x3740, o29x4079, o29x4497])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0050 : Tree := (.leaf [o29x3766, o29x3842, o29x3726,
    o29x4720, o29x3740, o29x4848, o29x3899, o29x4725,
   o29x4497, o29x3911])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0051 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0052 : Tree := (.leaf
    [o29x3766,o29x3842,o29x4720,o29x4849,o29x4721,o29x4237,o29x4725,o29x4125])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0053 : Tree := (.split [o29x4361, o29x3813, o29x3713,
    o29x4710, o29x4088, o29x4450, o29x4331, o29x4489,
   o29x4404, o29x4492, o29x4429, o29x4105, o29x4374, o29x4695, o29x4444, o29x4355, o29x3796,
   o29x4443] q29x3f4_part_0049 q29x3f4_part_0050 q29x3f4_part_0051 q29x3f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0054 : Tree := (.leaf [o29x3813, o29x4450, o29x4489,
    o29x4429, o29x4105,
   o29x3726, o29x3740, o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0055 : Tree := (.leaf
    [o29x3813,o29x3761,o29x4261,o29x4208,o29x4429,o29x3969,o29x3897,o29x4242,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0056 : Tree := (.leaf
    [o29x3813,o29x4450,o29x4205,o29x4489,o29x4591,o29x4429,o29x4285,o29x3899])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0057 : Tree := (.leaf
    [o29x3761,o29x4205,o29x4489,o29x4261,o29x4619,o29x3897,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0058 : Tree := (.split [o29x3828, o29x4361, o29x3766,
    o29x3713, o29x4710, o29x4297, o29x4088, o29x4331,
   o29x3842, o29x4680, o29x4404, o29x4492, o29x4262, o29x4355, o29x4742, o29x4720, o29x4721,
   o29x4237, o29x4725, o29x3907] q29x3f4_part_0054 q29x3f4_part_0055 q29x3f4_part_0056
    q29x3f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0059 : Tree := (.split [o29x3812, o29x4293, o29x4344,
    o29x4403, o29x4348, o29x4844, o29x4337, o29x3837,
   o29x4243, o29x4410, o29x4616, o29x4736, o29x4714, o29x4103, o29x4431, o29x4576, o29x4715,
   o29x4378, o29x3996, o29x4067, o29x4719, o29x4593, o29x4831, o29x4478, o29x4845, o29x4775,
   o29x4814, o29x4790, o29x4318, o29x4833, o29x4724, o29x4846, o29x4082, o29x4847] q29x3f4_part_0047
    q29x3f4_part_0048 q29x3f4_part_0053 q29x3f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0060 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0061 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0062 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0063 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0064 : Tree := (.leaf [o29x3842,o29x4740,o29x4354,o29x4853])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0065 : Tree := (.leaf [o29x3728,o29x3755])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0066 : Tree := (.split [o29x3766, o29x4088, o29x4143,
    o29x4261, o29x4404, o29x4324, o29x4492, o29x4410,
   o29x3722, o29x4736, o29x4107, o29x4715, o29x4697, o29x4742, o29x4593, o29x4814, o29x3740]
    q29x3f4_part_0062 q29x3f4_part_0063 q29x3f4_part_0064 q29x3f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0067 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0068 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0069 : Tree := (.leaf
    [o29x3878,o29x4088,o29x4205,o29x4404,o29x4814])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0070 : Tree := (.leaf [o29x3811,o29x3878])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0071 : Tree := (.split [o29x3766, o29x4143, o29x4261,
    o29x4324, o29x4492, o29x3722, o29x3728, o29x4715,
   o29x4697, o29x4742, o29x4623, o29x3755] q29x3f4_part_0067 q29x3f4_part_0068 q29x3f4_part_0069
    q29x3f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0072 : Tree := (.split [o29x3828, o29x4293, o29x3761,
    o29x4402, o29x4202, o29x3982, o29x4710, o29x4297,
   o29x4348, o29x4208, o29x3837, o29x4712, o29x4243, o29x3919, o29x4714, o29x4294, o29x3725,
   o29x4345, o29x4262, o29x4355, o29x3969, o29x4719, o29x4720, o29x4721, o29x4850, o29x4845,
   o29x3897, o29x4743, o29x4790, o29x4242, o29x4851, o29x4833, o29x4724, o29x4725, o29x4630,
   o29x4731, o29x4852, o29x3907] q29x3f4_part_0060 q29x3f4_part_0061 q29x3f4_part_0066
    q29x3f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0073 : Tree := (.split [o29x4643, o29x3760, o29x3709,
    o29x3979, o29x4340, o29x4269, o29x3838, o29x4819,
   o29x4605, o29x4834, o29x3781, o29x3987, o29x3948, o29x4353, o29x4770, o29x3821, o29x4647,
   o29x4483, o29x4453, o29x4698, o29x4835, o29x4836, o29x4837, o29x4484, o29x3791, o29x4722,
   o29x4822, o29x4723, o29x3794, o29x4748, o29x4746, o29x4078, o29x4838, o29x4839, o29x4498,
   o29x4830, o29x4840, o29x4841, o29x4729, o29x4842, o29x4843, o29x4827, o29x3908] q29x3f4_part_0045
    q29x3f4_part_0046 q29x3f4_part_0059 q29x3f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0074 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0075 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0076 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0077 : Tree := (.leaf
    [o29x3812,o29x3761,o29x4261,o29x4619,o29x4863,o29x3800,o29x4847])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0078 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0079 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0080 : Tree := (.split [o29x3760, o29x3709, o29x3828,
    o29x3979, o29x4710, o29x4143, o29x4269, o29x4205,
   o29x4489, o29x4680, o29x4712, o29x4324, o29x4834, o29x3781, o29x3987, o29x4216, o29x4483,
   o29x4698, o29x4862, o29x4722, o29x4822, o29x4237, o29x4285, o29x4830, o29x4630, o29x4729]
    q29x3f4_part_0076 q29x3f4_part_0077 q29x3f4_part_0078 q29x3f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0081 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0082 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0083 : Tree := (.split [o29x4362, o29x4403, o29x4450,
    o29x4591, o29x4819,
   o29x4605, o29x4404, o29x4346, o29x4409, o29x4410, o29x4616, o29x4670, o29x4065, o29x4860,
   o29x4414, o29x4828, o29x4861, o29x4444, o29x4355, o29x4719, o29x4593, o29x4720, o29x4849,
   o29x4845, o29x4775, o29x4814, o29x4499, o29x4458, o29x4443, o29x4330, o29x4078, o29x4684,
   o29x4395, o29x4133, o29x4652, o29x4827] q29x3f4_part_0075 q29x3f4_part_0080 q29x3f4_part_0081
    q29x3f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0084 : Tree := (.leaf [o29x4736, o29x4775])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0085 : Tree := (.leaf [o29x3722,o29x3969,o29x4743,o29x4682])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0086 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0087 : Tree := (.leaf
    [o29x4288,o29x4108,o29x4849,o29x4775,o29x4682])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0088 : Tree := (.split [o29x3760, o29x3709, o29x3979,
    o29x4404, o29x4834, o29x4410, o29x3987, o29x4647,
   o29x4354, o29x4593, o29x4723, o29x4814, o29x4830] q29x3f4_part_0084 q29x3f4_part_0085
    q29x3f4_part_0086 q29x3f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0089 : Tree := (.leaf [o29x3979, o29x3722, o29x3987,
    o29x3728, o29x3969, o29x4593,
   o29x4658, o29x4814, o29x3755])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0090 : Tree := (.leaf [o29x3811,o29x3979,o29x3728,o29x4079])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0091 : Tree := (.leaf
    [o29x4288,o29x3979,o29x4354,o29x4593,o29x4658])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0092 : Tree := (.leaf
    [o29x4288,o29x4139,o29x3909,o29x3728,o29x3969,o29x4658,o29x3755])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0093 : Tree := (.split [o29x3760, o29x3709, o29x3878,
    o29x3773, o29x4834, o29x4647, o29x4108, o29x4161,
   o29x4723, o29x4682] q29x3f4_part_0089 q29x3f4_part_0090 q29x3f4_part_0091 q29x3f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0094 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0095 : Tree := (.leaf [o29x4849])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0097 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0098 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0099 : Tree := (.split [o29x3760, o29x3709, o29x4288,
    o29x4085, o29x4139, o29x4203, o29x4582, o29x4108,
   o29x4161, o29x4593, o29x4658, o29x4723, o29x4171] q29x3f4_part_0095 q29x3f4_part_0096
    q29x3f4_part_0097 q29x3f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0100 : Tree := (.split [o29x3828, o29x4292, o29x4202,
    o29x4710, o29x4143, o29x4269, o29x4205, o29x4261,
   o29x4712, o29x4819, o29x4605, o29x4351, o29x4324, o29x4279, o29x3892, o29x4409, o29x3781,
   o29x4670, o29x4302, o29x4065, o29x4353, o29x4619, o29x4483, o29x4218, o29x4414, o29x4453,
   o29x4697, o29x4698, o29x4828, o29x4861, o29x4162, o29x4716, o29x4355, o29x4863, o29x4862,
   o29x4484, o29x4719, o29x4720, o29x4722, o29x4845, o29x4822, o29x4623, o29x4242, o29x4237,
   o29x4748, o29x4078, o29x4326, o29x4630, o29x4764, o29x4707, o29x4133, o29x3907, o29x4729]
    q29x3f4_part_0088 q29x3f4_part_0093 q29x3f4_part_0094 q29x3f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0101 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0102 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0103 : Tree := (.split [o29x4643, o29x4327, o29x4289,
    o29x4402, o29x4297, o29x4088, o29x4347, o29x4331,
   o29x4348, o29x4844, o29x4337, o29x3837, o29x4463, o29x4350, o29x4243, o29x4492, o29x4714,
   o29x4411, o29x4787, o29x4345, o29x4262, o29x4715, o29x4427, o29x4742, o29x4854, o29x4721,
   o29x4317, o29x4649, o29x4790, o29x4855, o29x4358, o29x4318, o29x4833, o29x4724, o29x4725,
   o29x4125, o29x4856, o29x4857, o29x4228, o29x4731, o29x4858, o29x4859, o29x4747, o29x4809,
   o29x4134, o29x4082, o29x4730] q29x3f4_part_0083 q29x3f4_part_0100 q29x3f4_part_0101
    q29x3f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x3f4_part_0104 : Tree := (.split [] q29x3f4_part_0044 q29x3f4_part_0073
    q29x3f4_part_0074 q29x3f4_part_0103)

/-- Generated certificate tree. -/
noncomputable def q29x3f4 : Tree := q29x3f4_part_0104
theorem okq29x3f4 : (covered 29 dirs29 (1, 2, 4) (0, 0, 1) (1, 1, 0) q29x3f4 |||
  (sunMask% [
      "14z11/1810208010208z59/8z134/4800000000040100a00000az31/1z34/80000000001303840",
      "e6020014z12/40e103808005z30/10240050004z12/2000000003z558/30000080000002000010",
      "00001z84/30004z18/8z302/1004z16/1z337/1502z21/a0400000408000001z94/2z75/9502z1",
      "2/28z12/281000001020000004z156/4z272/8z33/40001z19/4z160/5z17/4z13/100001z19/4",
      "z98/1004z46/2z43/4040008z14/15022z37/5022000020440000088z14/1z61/800az12/28z30",
      "/2z24/400014z11/az64/1z46/1z74/80000080000000400004z102/18080az13/8080a000028z",
      "53/8z11/280002a000000070101100000008480a200011024z26/2z28/14z138/8z108/2z107/1",
      "z302/1z127/1000008z94/4z95/90080ez15/8z81/c200000061z70/840008z139/144z69/1100",
      "000008z353/10402z68/1z20/1z1291/2z32/20082z23/208z45/4z136/104z81/4z518/4z310/",
      "4z35/1z46/10211z26/c22z24/110044z13/8z140/900c4z19/4031z13/31z30/4402z33/108cz",
      "25/6118z22/108c023z13/60000008z220/1000088z18/44z71/2z10/210711z16/81088z25/71",
      "1z23/1888222011z10/4z62/4z382/4000224z17/112z71/90000004z11/10400cz48/8018z22/",
      "cz18/2z109/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
