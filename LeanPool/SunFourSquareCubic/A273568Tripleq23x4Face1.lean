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


/-- Subdivision tree `q23x4f1` for the tripleq23x4face1 case. -/
noncomputable def q23x4f1Part0000 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0001 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0002 : Tree := (.leaf
    [o23x4313,o23x4514,o23x4515,o23x4516,o23x4517])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0003 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0004 : Tree := (.leaf
    [o23x4518,o23x4519,o23x4520,o23x4521,o23x4522,o23x4523,o23x4517])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0005 : Tree := (.split [o23x4501, o23x4502, o23x4503,
    o23x4504, o23x4505, o23x4506, o23x4507, o23x4508,
   o23x4509, o23x4510, o23x4511, o23x4070, o23x4512, o23x4513] q23x4f1Part0001 q23x4f1Part0002
    q23x4f1Part0003 q23x4f1Part0004)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0006 : Tree := (.leaf [o23x4501, o23x4502, o23x4532])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0007 : Tree := (.leaf [o23x4501,o23x4503,o23x4533,o23x4534])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0008 : Tree := (.leaf
    [o23x4501,o23x4503,o23x4504,o23x4532,o23x4535,o23x4536,o23x4537])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0009 : Tree := (.leaf
    [o23x4533,o23x4534,o23x4538,o23x4537,o23x4299,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0010 : Tree := (.split [o23x4313, o23x4524, o23x4351,
    o23x4514, o23x4314, o23x4525, o23x4334, o23x4346,
   o23x4526, o23x4527, o23x4509, o23x4528, o23x4529, o23x4512, o23x4516, o23x4530, o23x4517,
   o23x4531] q23x4f1Part0006 q23x4f1Part0007 q23x4f1Part0008 q23x4f1Part0009)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0011 : Tree := (.leaf [o23x4540, o23x4343, o23x4509])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0012 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0013 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0014 : Tree := (.leaf [o23x4509,o23x4516,o23x4517])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0015 : Tree := (.split [o23x4501, o23x4502, o23x4313,
    o23x4351, o23x4503, o23x4514, o23x4532, o23x4515,
   o23x4334, o23x4535, o23x4512] q23x4f1Part0011 q23x4f1Part0012 q23x4f1Part0013
    q23x4f1Part0014)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0016 : Tree := (.leaf [o23x4502, o23x4518,
   o23x4504, o23x4545, o23x4507, o23x4522, o23x4546, o23x4070])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0017 : Tree := (.leaf [o23x4512])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0018 : Tree := (.leaf [o23x4501,o23x4502,o23x4504])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0019 : Tree := (.leaf [o23x4545,o23x4522])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0020 : Tree := (.split [o23x4519, o23x4524, o23x4514,
    o23x4541, o23x4525, o23x4533, o23x4394, o23x4542,
   o23x4506, o23x4543, o23x4390, o23x4527, o23x4534, o23x4509, o23x4510, o23x4538, o23x4537,
   o23x4516, o23x4530, o23x4539, o23x4517, o23x4531, o23x4544] q23x4f1Part0016 q23x4f1Part0017
    q23x4f1Part0018 q23x4f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0021 : Tree := (.split [o23x4466, o23x4467, o23x4468,
    o23x4469, o23x4470, o23x4471, o23x4472, o23x4473, o23x4474,
   o23x4475, o23x4476, o23x4477, o23x4478, o23x4479, o23x4480, o23x4481, o23x4482, o23x4483,
   o23x4484, o23x4485, o23x4486, o23x4487, o23x4488, o23x4489, o23x4490, o23x4491, o23x4492,
   o23x4493, o23x4494, o23x4303, o23x4495, o23x4496, o23x4497, o23x4498, o23x4499, o23x4500]
    q23x4f1Part0005 q23x4f1Part0010 q23x4f1Part0015 q23x4f1Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0023 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0024 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0025 : Tree := (.leaf [o23x4519])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0026 : Tree := (.split [o23x4466, o23x4313, o23x4469,
    o23x4472, o23x4566, o23x4567,
   o23x4488, o23x4498] q23x4f1Part0022 q23x4f1Part0023 q23x4f1Part0024 q23x4f1Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0027 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0028 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0029 : Tree := (.leaf
    [o23x4268,o23x4568,o23x4469,o23x4472,o23x4144,o23x4509,o23x4569])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0030 : Tree := (.split [o23x4547, o23x4243, o23x4548,
    o23x4524, o23x4514, o23x4314, o23x4468, o23x4549,
   o23x4525, o23x4550, o23x4478, o23x4551, o23x4552, o23x4480, o23x4553, o23x4554, o23x4555,
   o23x4481, o23x4556, o23x4337, o23x4390, o23x4483, o23x4527, o23x4276, o23x4557, o23x4558,
   o23x4559, o23x4560, o23x4561, o23x4490, o23x4494, o23x4299, o23x4562, o23x4512, o23x4563,
   o23x4564, o23x4565] q23x4f1Part0026 q23x4f1Part0027 q23x4f1Part0028 q23x4f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0031 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0032 : Tree := (.leaf [o23x4378, o23x4287, o23x4543,
    o23x4522, o23x4510, o23x4537])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0033 : Tree := (.leaf
    [o23x4268,o23x4403,o23x4287,o23x4304,o23x4512])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0034 : Tree := (.leaf
    [o23x4276,o23x4577,o23x4537,o23x4498,o23x4512])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0035 : Tree := (.leaf
    [o23x4268,o23x4378,o23x4287,o23x4304,o23x4522,o23x4578,o23x4537])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0036 : Tree := (.split [o23x4467,
   o23x4470, o23x4274, o23x4476, o23x4394, o23x4479, o23x4482, o23x4297, o23x4486, o23x4492,
   o23x4493, o23x4576] q23x4f1Part0032 q23x4f1Part0033 q23x4f1Part0034 q23x4f1Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0038 : Tree := (.leaf [o23x4568,o23x4551])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0039 : Tree := (.leaf [o23x4351,o23x4498])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0040 : Tree := (.leaf [o23x4568])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0041 : Tree := (.split
    [o23x4268,o23x4403,o23x4243,o23x4389,o23x4304,o23x4579,o23x4144,o23x4557] q23x4f1Part0037
    q23x4f1Part0038 q23x4f1Part0039 q23x4f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0042 : Tree := (.leaf [o23x4467, o23x4274,
   o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0043 : Tree := (.leaf
    [o23x4403,o23x4243,o23x4548,o23x4274,o23x4334,o23x4144,o23x4556,o23x4560,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0044 : Tree := (.leaf
    [o23x4403,o23x4313,o23x4243,o23x4334,o23x4560])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0045 : Tree := (.leaf [o23x4268,o23x4403,o23x4243,o23x4144])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0046 : Tree := (.split [o23x4351, o23x4470, o23x4476,
    o23x4479, o23x4526, o23x4482, o23x4276, o23x4486,
   o23x4561, o23x4493, o23x4498, o23x4299, o23x4562, o23x4512] q23x4f1Part0042 q23x4f1Part0043
    q23x4f1Part0044 q23x4f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0047 : Tree := (.leaf [o23x4482,o23x4522])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0048 : Tree := (.leaf [o23x4568,o23x4243,o23x4557])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0049 : Tree := (.leaf [o23x4243,o23x4389,o23x4557])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0050 : Tree := (.leaf [o23x4568,o23x4243,o23x4557,o23x4522])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0051 : Tree := (.split
    [o23x4268,o23x4403,o23x4287,o23x4304,o23x4579,o23x4144] q23x4f1Part0047 q23x4f1Part0048
    q23x4f1Part0049 q23x4f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0052 : Tree := (.split [o23x4466, o23x4519, o23x4524,
    o23x4514, o23x4468, o23x4469, o23x4471, o23x4472,
   o23x4525, o23x4475, o23x4533, o23x4477, o23x4478, o23x4566, o23x4480, o23x4481, o23x4390,
   o23x4483, o23x4527, o23x4484, o23x4534, o23x4485, o23x4509, o23x4570, o23x4571, o23x4572,
   o23x4488, o23x4490, o23x4491, o23x4573, o23x4494, o23x4497, o23x4574, o23x4516, o23x4530,
   o23x4539, o23x4575, o23x4517, o23x4499, o23x4531, o23x4500, o23x4544] q23x4f1Part0036
    q23x4f1Part0041 q23x4f1Part0046 q23x4f1Part0051)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0053 : Tree := (.split [o23x4415, o23x4416, o23x4417,
    o23x4418, o23x4419, o23x4420, o23x4421, o23x4422,
   o23x4423, o23x4424, o23x4425, o23x4426, o23x4427, o23x4428, o23x4429, o23x4430, o23x4431,
   o23x4432, o23x4433, o23x4434, o23x4435, o23x4436, o23x4437, o23x4438, o23x4439, o23x4440,
   o23x4441, o23x4442, o23x4443, o23x4444, o23x4298, o23x4445, o23x4446, o23x4447, o23x4448,
   o23x4449, o23x4450, o23x4451, o23x4452, o23x4453, o23x4454, o23x4455, o23x4456, o23x4457,
   o23x4458, o23x4459, o23x4460, o23x4461, o23x4462, o23x4463, o23x4464, o23x4465] q23x4f1Part0021
    q23x4f1Part0030 q23x4f1Part0031 q23x4f1Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0054 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0055 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0056 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0057 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0058 : Tree := (.split [o23x4501, o23x4415, o23x4416,
    o23x4580, o23x4503, o23x4504, o23x4419, o23x4581,
   o23x4535, o23x4477, o23x4582, o23x4507, o23x4583, o23x4584, o23x4585, o23x4353, o23x4435,
   o23x4436, o23x4586, o23x4587, o23x4588, o23x4589, o23x4457, o23x4512, o23x4513, o23x4590,
   o23x4591, o23x4592, o23x4593, o23x4594, o23x4595] q23x4f1Part0054 q23x4f1Part0055
    q23x4f1Part0056 q23x4f1Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0059 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0060 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0061 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0062 : Tree := (.leaf [o23x4201, o23x4645,
   o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0063 : Tree := (.leaf [o23x4502,o23x4201,o23x4295,o23x4418])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0064 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0065 : Tree := (.leaf [o23x4201,o23x4295,o23x4645,o23x4646])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0066 : Tree := (.split [o23x4638, o23x4579, o23x4639,
    o23x4640, o23x4391, o23x4641, o23x4294, o23x4216,
   o23x4521, o23x4642, o23x4534, o23x4643, o23x4198, o23x4644] q23x4f1Part0062 q23x4f1Part0063
    q23x4f1Part0064 q23x4f1Part0065)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0067 : Tree := (.split [o23x4409, o23x4540, o23x4202,
    o23x4617, o23x4618,
   o23x4520, o23x4420, o23x4421, o23x4619, o23x4620, o23x4474, o23x4505, o23x4533, o23x4542,
   o23x4621, o23x4622, o23x4623, o23x4624, o23x4625, o23x4381, o23x4481, o23x4543, o23x4508,
   o23x4626, o23x4485, o23x4627, o23x4628, o23x4629, o23x4630, o23x4631, o23x4632, o23x4633,
   o23x4489, o23x4413, o23x4513, o23x4634, o23x4635, o23x4564, o23x4636, o23x4637] q23x4f1Part0059
    q23x4f1Part0060 q23x4f1Part0061 q23x4f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0068 : Tree := (.leaf [o23x4621])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0069 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0071 : Tree := (.leaf [o23x4287,o23x4621])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0072 : Tree := (.split [o23x4466, o23x4540, o23x4657,
    o23x4617,
   o23x4658, o23x4639, o23x4391, o23x4434, o23x4642, o23x4627, o23x4659] q23x4f1Part0068
    q23x4f1Part0069 q23x4f1Part0070 q23x4f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0073 : Tree := (.leaf
    [o23x4268,o23x4272,o23x4514,o23x4287,o23x4428])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0074 : Tree := (.leaf [o23x4518, o23x4658])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0075 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0076 : Tree := (.leaf [o23x4518])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0077 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0078 : Tree := (.split [o23x4466, o23x4272, o23x4657,
    o23x4514, o23x4287, o23x4428, o23x4482, o23x4297,
   o23x4444, o23x4298, o23x4445] q23x4f1Part0074 q23x4f1Part0075 q23x4f1Part0076
    q23x4f1Part0077)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0080 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0081 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0082 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0083 : Tree := (.split [o23x4268,o23x4547,o23x4540,o23x4287]
    q23x4f1Part0079 q23x4f1Part0080 q23x4f1Part0081 q23x4f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0084 : Tree := (.split [o23x4073, o23x4418, o23x4378,
    o23x4265, o23x4618, o23x4520, o23x4304, o23x4421,
   o23x4422, o23x4423, o23x4425, o23x4647, o23x4579, o23x4533, o23x4411, o23x4648, o23x4649,
   o23x4622, o23x4641, o23x4480, o23x4431, o23x4585, o23x4650, o23x4481, o23x4521, o23x4543,
   o23x4651, o23x4390, o23x4527, o23x4534, o23x4436, o23x4485, o23x4393, o23x4438, o23x4440,
   o23x4441, o23x4443, o23x4652, o23x4653, o23x4449, o23x4206, o23x4654, o23x4517, o23x4655,
   o23x4563, o23x4461, o23x4656, o23x4465] q23x4f1Part0072 q23x4f1Part0073 q23x4f1Part0078
    q23x4f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0085 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0086 : Tree := (.leaf [o23x4502, o23x4507,
   o23x4489, o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0087 : Tree := (.leaf [o23x4514,o23x4468,o23x4664,o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0088 : Tree := (.leaf [o23x4502,o23x4504,o23x4468,o23x4507])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0089 : Tree := (.leaf [o23x4664,o23x4507,o23x4626,o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0090 : Tree := (.split [o23x4415, o23x4418, o23x4202,
    o23x4520, o23x4419, o23x4422, o23x4423, o23x4541,
   o23x4579, o23x4533, o23x4527, o23x4523, o23x4445, o23x4460] q23x4f1Part0086 q23x4f1Part0087
    q23x4f1Part0088 q23x4f1Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0091 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0092 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0093 : Tree := (.leaf [o23x4507,o23x4642])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0094 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0095 : Tree := (.leaf [o23x4502])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0096 : Tree := (.split [o23x4540, o23x4418, o23x4202,
    o23x4617, o23x4520, o23x4423, o23x4620, o23x4579,
   o23x4664, o23x4533, o23x4621, o23x4626, o23x4665, o23x4489, o23x4460, o23x4461] q23x4f1Part0092
    q23x4f1Part0093 q23x4f1Part0094 q23x4f1Part0095)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0097 : Tree := (.split [o23x4073, o23x4466, o23x4657,
    o23x4518, o23x4618, o23x4420, o23x4421, o23x4425,
   o23x4427, o23x4428, o23x4474, o23x4505, o23x4542, o23x4649, o23x4623, o23x4480, o23x4481,
   o23x4543, o23x4508, o23x4434, o23x4534, o23x4436, o23x4485, o23x4660, o23x4441, o23x4443,
   o23x4546, o23x4661, o23x4633, o23x4513, o23x4662, o23x4663] q23x4f1Part0085 q23x4f1Part0090
    q23x4f1Part0091 q23x4f1Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0098 : Tree := (.leaf [o23x4201, o23x4638, o23x4381])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0099 : Tree := (.leaf [o23x4268,o23x4461])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0100 : Tree := (.leaf [o23x4268,o23x4381])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0101 : Tree := (.leaf [o23x4268,o23x4461])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0102 : Tree := (.split [o23x4202, o23x4619, o23x4621,
   o23x4481, o23x4667, o23x4633, o23x4635, o23x4646] q23x4f1Part0098 q23x4f1Part0099
    q23x4f1Part0100 q23x4f1Part0101)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0103 : Tree := (.leaf [o23x4621])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0105 : Tree := (.leaf [o23x4621])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0106 : Tree := (.leaf [o23x4621])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0107 : Tree := (.split
    [o23x4268,o23x4547,o23x4287,o23x4647,o23x4481,o23x4461] q23x4f1Part0103 q23x4f1Part0104
    q23x4f1Part0105 q23x4f1Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0108 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0109 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0110 : Tree := (.leaf [o23x4466,o23x4657])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0111 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0112 : Tree := (.split
    [o23x4547,o23x4202,o23x4621,o23x4481,o23x4633,o23x4635,o23x4461] q23x4f1Part0108
    q23x4f1Part0109 q23x4f1Part0110 q23x4f1Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0114 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0116 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0117 : Tree := (.split
    [o23x4268,o23x4547,o23x4668,o23x4621,o23x4481,o23x4461] q23x4f1Part0113 q23x4f1Part0114
    q23x4f1Part0115 q23x4f1Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0118 : Tree := (.split [o23x4073, o23x4540, o23x4295,
    o23x4418, o23x4617, o23x4378, o23x4265, o23x4618,
   o23x4520, o23x4658, o23x4421, o23x4425, o23x4620, o23x4579, o23x4474, o23x4533, o23x4639,
   o23x4411, o23x4622, o23x4623, o23x4391, o23x4641, o23x4625, o23x4650, o23x4521, o23x4164,
   o23x4543, o23x4508, o23x4642, o23x4534, o23x4627, o23x4393, o23x4652, o23x4666, o23x4653,
   o23x4448, o23x4413, o23x4513, o23x4198, o23x4563] q23x4f1Part0102 q23x4f1Part0107
    q23x4f1Part0112 q23x4f1Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0119 : Tree := (.split [o23x4596, o23x4519, o23x4467,
    o23x4469, o23x4470, o23x4471, o23x4475, o23x4429,
   o23x4394, o23x4478, o23x4479, o23x4597, o23x4598, o23x4599, o23x4600, o23x4486, o23x4509,
   o23x4522, o23x4601, o23x4510, o23x4571, o23x4602, o23x4603, o23x4604, o23x4605, o23x4606,
   o23x4607, o23x4608, o23x4609, o23x4488, o23x4577, o23x4610, o23x4611, o23x4491, o23x4612,
   o23x4537, o23x4497, o23x4613, o23x4457, o23x4539, o23x4459, o23x4614, o23x4615, o23x4616,
   o23x4463, o23x4464, o23x4544] q23x4f1Part0067 q23x4f1Part0084 q23x4f1Part0097
    q23x4f1Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x4f1Part0120 : Tree := (.split [] q23x4f1Part0000 q23x4f1Part0053
    q23x4f1Part0058 q23x4f1Part0119)

/-- Generated certificate tree. -/
noncomputable def q23x4f1 : Tree := q23x4f1Part0120
theorem okq23x4f1 : (covered 23 dirs23 (2, 1, 4) (-1, 0, 0) (0, 1, 1) q23x4f1 |||
  (sunMask% [
      "58z31/10418000042000002z87/2482z23/2z10/8200000008z58/10200013000002z364/48z35",
      "/84z66/1008000040000240008z147/80cz39/42z88/68z42/5001z203/5001z364/401z112/5z",
      "344/1z138/8008z251/500008z222/1z259/1z155/10400002z199/104z373/2z70/404z35/4z3",
      "39/1z237/24z45/1z83/4z344/1z175/2z236/200002z13/114z43/9402z18/4014z29/14z15/2",
      "z641/14z46/2"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
