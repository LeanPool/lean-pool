/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x6f3` for the tripleq23x6face3 case. -/
noncomputable def q23x6f3_part_0000 : Tree := (.leaf [o23x4218, o23x5910])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0001 : Tree := (.leaf [o23x4284,o23x4090,o23x5911])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0002 : Tree := (.leaf [o23x4284,o23x4949,o23x5911])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0003 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0004 : Tree := (.split [o23x4409, o23x5613,
    o23x4596, o23x5588, o23x4128, o23x4086, o23x5555, o23x4203, o23x4091, o23x4094, o23x5730,
    o23x4115, o23x5590, o23x4172, o23x4662, o23x5735] q23x6f3_part_0000 q23x6f3_part_0001
    q23x6f3_part_0002 q23x6f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0005 : Tree := (.leaf [o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0006 : Tree := (.leaf [o23x5753])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0008 : Tree := (.leaf [o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0009 : Tree := (.split [o23x4409, o23x4271, o23x5613,
    o23x4110, o23x4086, o23x4142, o23x4203, o23x5766] q23x6f3_part_0005 q23x6f3_part_0006
    q23x6f3_part_0007 q23x6f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0010 : Tree := (.leaf
    [o23x4409,o23x4271,o23x5613,o23x4596,o23x5912,o23x5730])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0011 : Tree := (.leaf [o23x4295, o23x5913, o23x4020,
    o23x4128])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0012 : Tree := (.leaf [o23x5613,o23x4094])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0013 : Tree := (.leaf [o23x4295,o23x5913,o23x5914])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0014 : Tree := (.leaf [o23x4295,o23x5913,o23x4020])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0015 : Tree := (.split [o23x4409, o23x4596, o23x4126,
    o23x5588, o23x4086, o23x5555, o23x4203, o23x5559,
   o23x4624, o23x5812, o23x4667, o23x5645, o23x4869, o23x5911, o23x5842, o23x5590, o23x4172,
   o23x4662] q23x6f3_part_0011 q23x6f3_part_0012 q23x6f3_part_0013 q23x6f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0016 : Tree := (.split [o23x5620, o23x5624, o23x5647,
    o23x4378, o23x5737, o23x5601, o23x5726, o23x5654, o23x4680, o23x5533, o23x5557, o23x5729,
    o23x5656, o23x4060, o23x5756, o23x4213, o23x5763, o23x5744, o23x5619, o23x5768, o23x5685,
    o23x4815, o23x5585, o23x4381, o23x4404, o23x5604, o23x5757, o23x5909, o23x4626, o23x5739,
    o23x5617, o23x4828, o23x5745, o23x5767, o23x4367, o23x5731, o23x4659, o23x4939, o23x5673,
    o23x4578, o23x4196, o23x5689, o23x4387, o23x5762, o23x5759] q23x6f3_part_0004 q23x6f3_part_0009
    q23x6f3_part_0010 q23x6f3_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0017 : Tree := (.leaf [o23x4141, o23x4680, o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0018 : Tree := (.leaf [o23x4218,o23x4135,o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0019 : Tree := (.leaf [o23x5918,o23x4141,o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0020 : Tree := (.leaf [o23x4141,o23x4680])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0021 : Tree := (.split [o23x4378,
   o23x5651, o23x4117, o23x5640, o23x4089, o23x4090, o23x5682, o23x5733, o23x5671, o23x4871,
   o23x4832, o23x5663] q23x6f3_part_0017 q23x6f3_part_0018 q23x6f3_part_0019 q23x6f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0022 : Tree := (.leaf [o23x4378])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0023 : Tree := (.leaf [o23x4822,o23x4831])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0024 : Tree := (.leaf [o23x4822,o23x4871])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0025 : Tree := (.leaf [o23x5918])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0026 : Tree := (.split [o23x4218, o23x4295, o23x4163,
    o23x5614, o23x5651, o23x4117, o23x5603, o23x4227,
   o23x5682, o23x4135, o23x4832, o23x5663, o23x5700] q23x6f3_part_0022 q23x6f3_part_0023
    q23x6f3_part_0024 q23x6f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0027 : Tree := (.leaf [o23x4163, o23x4378,
   o23x5614, o23x5651, o23x5663])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0028 : Tree := (.leaf [o23x4218,o23x4163,o23x5614,o23x5663])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0029 : Tree := (.leaf [o23x4163,o23x5614])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0030 : Tree := (.leaf [o23x4378,o23x5919,o23x4381])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0031 : Tree := (.split [o23x4295, o23x5918, o23x5602,
    o23x4822, o23x4871, o23x5700] q23x6f3_part_0027 q23x6f3_part_0028 q23x6f3_part_0029
    q23x6f3_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0032 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0033 : Tree := (.leaf
    [o23x4295,o23x5651,o23x5889,o23x5663,o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0034 : Tree := (.leaf [o23x4295,o23x5919,o23x4839,o23x4601])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0035 : Tree := (.leaf [o23x4409,o23x5920,o23x4211])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0036 : Tree := (.split
    [o23x5918,o23x4378,o23x4075,o23x4624,o23x4381] q23x6f3_part_0032 q23x6f3_part_0033
    q23x6f3_part_0034 q23x6f3_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0037 : Tree := (.split [o23x4271, o23x5620, o23x4272,
    o23x5624, o23x5647, o23x4110, o23x5737, o23x5601,
   o23x4220, o23x4142, o23x5726, o23x5915, o23x5556, o23x5532, o23x5533, o23x4140, o23x5756,
   o23x4213, o23x5744, o23x5685, o23x4404, o23x5757, o23x4820, o23x5766, o23x4828, o23x5912,
   o23x4367, o23x5730, o23x5622, o23x5680, o23x5916, o23x5587, o23x5673, o23x4630, o23x5629,
   o23x5660, o23x5689, o23x4387, o23x4494, o23x4234, o23x4278, o23x5917] q23x6f3_part_0021
    q23x6f3_part_0026 q23x6f3_part_0031 q23x6f3_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0038 : Tree := (.leaf [o23x4409,
   o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0039 : Tree := (.leaf [o23x4075,o23x5767,o23x5622,o23x5660])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0040 : Tree := (.leaf [o23x4409,o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0041 : Tree := (.leaf [o23x4409,o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0042 : Tree := (.split [o23x5620, o23x4378, o23x5601,
    o23x5919,
   o23x5533, o23x4381, o23x4404, o23x4601, o23x4367, o23x4605, o23x5673] q23x6f3_part_0038
    q23x6f3_part_0039 q23x6f3_part_0040 q23x6f3_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0043 : Tree := (.leaf [o23x4367])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0044 : Tree := (.leaf [o23x4550])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0045 : Tree := (.leaf [o23x4550,o23x5773,o23x5774])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0046 : Tree := (.leaf [o23x4550,o23x4438,o23x4367,o23x5925])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0047 : Tree := (.split [o23x5620, o23x4110, o23x4423,
    o23x5653, o23x5533, o23x5602, o23x4822, o23x4402,
   o23x4404, o23x4605, o23x5673, o23x4234] q23x6f3_part_0043 q23x6f3_part_0044 q23x6f3_part_0045
    q23x6f3_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0048 : Tree := (.leaf [o23x5620, o23x4404, o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0049 : Tree := (.leaf [o23x5620,o23x5931,o23x5774,o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0050 : Tree := (.leaf
    [o23x5932,o23x5933,o23x5931,o23x5934,o23x5673,o23x4309,o23x5935])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0051 : Tree := (.leaf
    [o23x4409,o23x4596,o23x5931,o23x4211,o23x4651])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0052 : Tree := (.split [o23x4378, o23x4423, o23x5653,
    o23x4550, o23x5602, o23x4402, o23x5926, o23x5773,
   o23x5927, o23x5928, o23x4486, o23x4438, o23x5929, o23x4605, o23x5930, o23x5925] q23x6f3_part_0048
    q23x6f3_part_0049 q23x6f3_part_0050 q23x6f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0053 : Tree := (.leaf [o23x4409,o23x5620,o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0054 : Tree := (.split [o23x4271, o23x4272, o23x5624,
    o23x4295, o23x5918, o23x5647, o23x4617, o23x5920,
   o23x5737, o23x4220, o23x5915, o23x5756, o23x4301, o23x4839, o23x5744, o23x5772, o23x5776,
   o23x5757, o23x5921, o23x5922, o23x4828, o23x5912, o23x4871, o23x4577, o23x4845, o23x4233,
   o23x4387, o23x4494, o23x5923, o23x5924] q23x6f3_part_0042 q23x6f3_part_0047 q23x6f3_part_0052
    q23x6f3_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0055 : Tree := (.leaf [o23x4020, o23x5812,
   o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0056 : Tree := (.leaf [o23x4213,o23x4404,o23x5812,o23x5728])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0057 : Tree := (.leaf [o23x4425,o23x4213])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0058 : Tree := (.leaf [o23x4020,o23x5812])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0059 : Tree := (.split [o23x5624, o23x5913, o23x4086,
   o23x4203, o23x5744, o23x5938, o23x5767, o23x4172, o23x5735] q23x6f3_part_0055 q23x6f3_part_0056
    q23x6f3_part_0057 q23x6f3_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0060 : Tree := (.leaf [o23x5913, o23x4086, o23x4203])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0061 : Tree := (.leaf [o23x4271,o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0062 : Tree := (.leaf [o23x4271,o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0063 : Tree := (.leaf [o23x5913,o23x4203])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0064 : Tree := (.split [o23x5624, o23x4213, o23x5744,
    o23x4404, o23x4828, o23x5767, o23x4666, o23x4172,
   o23x5735] q23x6f3_part_0060 q23x6f3_part_0061 q23x6f3_part_0062 q23x6f3_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0065 : Tree := (.leaf [o23x4203, o23x5938, o23x5735])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0066 : Tree := (.leaf [o23x4271,o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0067 : Tree := (.leaf [o23x4271,o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0068 : Tree := (.leaf
    [o23x5915,o23x5938,o23x5939,o23x5820,o23x4634,o23x5735])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0069 : Tree := (.split [o23x5913, o23x5920, o23x4425,
    o23x4639, o23x5926, o23x5744, o23x4486, o23x4438] q23x6f3_part_0065 q23x6f3_part_0066
    q23x6f3_part_0067 q23x6f3_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0070 : Tree := (.leaf [o23x5744])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0071 : Tree := (.leaf [o23x5744])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0072 : Tree := (.leaf [o23x4486,o23x5939,o23x5940,o23x5941])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0073 : Tree := (.leaf
    [o23x5690,o23x5840,o23x4486,o23x5939,o23x5941])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0074 : Tree := (.split [o23x5913, o23x4020, o23x4203,
    o23x5938, o23x4438, o23x5767, o23x4634, o23x5735] q23x6f3_part_0070 q23x6f3_part_0071
    q23x6f3_part_0072 q23x6f3_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0075 : Tree := (.split [o23x4409, o23x5620, o23x4596,
    o23x4295, o23x5647, o23x4617, o23x4378, o23x5588,
   o23x5737, o23x5601, o23x4211, o23x5936, o23x4060, o23x5559, o23x5763, o23x5619, o23x4624,
   o23x4815, o23x4381, o23x5604, o23x5742, o23x4626, o23x4667, o23x5645, o23x5739, o23x5914,
   o23x4869, o23x4601, o23x5912, o23x4367, o23x5842, o23x4871, o23x4630, o23x5664, o23x5845,
   o23x4215, o23x4662, o23x5762, o23x4264, o23x5937] q23x6f3_part_0059 q23x6f3_part_0064
    q23x6f3_part_0069 q23x6f3_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0076 : Tree := (.split [o23x5900, o23x4129, o23x4058,
    o23x5531, o23x4131, o23x5655, o23x4664,
    o23x4132, o23x5765, o23x5643, o23x4648, o23x4640, o23x5746, o23x4804, o23x5698, o23x5741,
    o23x4840, o23x4521, o23x5901, o23x5902, o23x4806, o23x5903, o23x4193, o23x5904, o23x5764,
    o23x5905, o23x5540, o23x4165, o23x5599, o23x4810, o23x4811, o23x5769, o23x5650, o23x5659,
    o23x5906, o23x5907, o23x4395, o23x4397, o23x4049, o23x4127, o23x4413, o23x5908, o23x4655,
    o23x4814, o23x5592, o23x5743, o23x4872, o23x5760] q23x6f3_part_0016 q23x6f3_part_0037
    q23x6f3_part_0054 q23x6f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0077 : Tree := (.leaf [o23x5695, o23x5682, o23x4367])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0078 : Tree := (.leaf [o23x5695,o23x5682])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0079 : Tree := (.leaf [o23x5695,o23x5947])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0080 : Tree := (.leaf [o23x5741,o23x5682,o23x4367])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0081 : Tree := (.split [o23x5647, o23x5651, o23x4117,
    o23x5601, o23x5726, o23x5654, o23x4227, o23x5663] q23x6f3_part_0077 q23x6f3_part_0078
    q23x6f3_part_0079 q23x6f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0082 : Tree := (.leaf [o23x5601])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0086 : Tree := (.split
    [o23x5683,o23x4117,o23x5594,o23x5654,o23x5586] q23x6f3_part_0082 q23x6f3_part_0083
    q23x6f3_part_0084 q23x6f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0087 : Tree := (.leaf [o23x5654,o23x5586])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0088 : Tree := (.leaf [o23x5654,o23x5586])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0089 : Tree := (.leaf [o23x5586])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0091 : Tree := (.split [o23x5683,o23x5947,o23x5925]
    q23x6f3_part_0087 q23x6f3_part_0088 q23x6f3_part_0089 q23x6f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0092 : Tree := (.leaf [o23x5651, o23x4117, o23x5601,
    o23x5726,
   o23x5654, o23x5663])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0093 : Tree := (.leaf
    [o23x5651,o23x4117,o23x5654,o23x4559,o23x5663])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0094 : Tree := (.leaf [o23x5690,o23x4559])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0096 : Tree := (.split [o23x5647, o23x5947, o23x5741,
    o23x4387] q23x6f3_part_0092 q23x6f3_part_0093 q23x6f3_part_0094 q23x6f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0097 : Tree := (.split [o23x5620, o23x4218, o23x4163,
    o23x5614, o23x4265, o23x4141, o23x3957, o23x5737,
   o23x4129, o23x4142, o23x5531, o23x5556, o23x5532, o23x5533, o23x5643, o23x4213, o23x4640,
   o23x5603, o23x4404, o23x5698, o23x4840, o23x5912, o23x4810, o23x5660, o23x5917] q23x6f3_part_0081
    q23x6f3_part_0086 q23x6f3_part_0091 q23x6f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0098 : Tree := (.leaf [o23x5531])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0099 : Tree := (.leaf [o23x5531,o23x5677])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0100 : Tree := (.leaf [o23x5677])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0101 : Tree := (.leaf [o23x5531])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0102 : Tree := (.split [o23x4218, o23x3957, o23x5737,
    o23x5654, o23x5643, o23x4034, o23x4855] q23x6f3_part_0098 q23x6f3_part_0099 q23x6f3_part_0100
    q23x6f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0103 : Tree := (.leaf [o23x4227,o23x5625])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0105 : Tree := (.leaf [o23x4351,o23x5643])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0106 : Tree := (.leaf [o23x5643])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0107 : Tree := (.split
    [o23x4218,o23x3957,o23x4034,o23x4275,o23x5677] q23x6f3_part_0103 q23x6f3_part_0104
    q23x6f3_part_0105 q23x6f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0108 : Tree := (.leaf [o23x4218, o23x3957,
   o23x5737])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0109 : Tree := (.leaf [o23x4218,o23x4351,o23x3957])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0110 : Tree := (.leaf [o23x4351,o23x5774])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0111 : Tree := (.leaf [o23x4351,o23x5774])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0112 : Tree := (.split [o23x5948, o23x4131, o23x5643,
    o23x4034, o23x4275, o23x4303] q23x6f3_part_0108 q23x6f3_part_0109 q23x6f3_part_0110
    q23x6f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0113 : Tree := (.leaf [o23x5654,o23x5917])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0115 : Tree := (.leaf [o23x5917])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0116 : Tree := (.leaf [o23x5917])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0117 : Tree := (.split
    [o23x4218,o23x3957,o23x5737,o23x5643,o23x5912] q23x6f3_part_0113 q23x6f3_part_0114
    q23x6f3_part_0115 q23x6f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0118 : Tree := (.split [o23x5620, o23x5683, o23x4524,
    o23x4163, o23x5614, o23x4129, o23x5532, o23x4088,
   o23x5684, o23x4179, o23x4318, o23x5678, o23x5775, o23x5603, o23x5695, o23x4404, o23x5586,
   o23x4810, o23x4942, o23x5687, o23x5925, o23x4943, o23x4234, o23x5704, o23x4002] q23x6f3_part_0102
    q23x6f3_part_0107 q23x6f3_part_0112 q23x6f3_part_0117)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0119 : Tree := (.leaf [o23x5620,
   o23x5586])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0120 : Tree := (.leaf [o23x5620,o23x5948,o23x5586])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0121 : Tree := (.leaf [o23x5932,o23x4288,o23x5948])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0122 : Tree := (.leaf [o23x5932,o23x5933,o23x5948])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0123 : Tree := (.split [o23x4129,
   o23x5773, o23x5678, o23x5695, o23x5912, o23x5704, o23x5917, o23x4458] q23x6f3_part_0119
    q23x6f3_part_0120 q23x6f3_part_0121 q23x6f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0124 : Tree := (.leaf [o23x4129, o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0125 : Tree := (.leaf [o23x4129,o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0126 : Tree := (.leaf [o23x4034,o23x4840])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0127 : Tree := (.leaf [o23x4129])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0128 : Tree := (.split [o23x5932, o23x5618, o23x4288,
    o23x5948, o23x5678, o23x4275, o23x5704, o23x4002] q23x6f3_part_0124 q23x6f3_part_0125
    q23x6f3_part_0126 q23x6f3_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0130 : Tree := (.leaf [o23x5606])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0133 : Tree := (.split [o23x5932, o23x4288, o23x5948,
    o23x5773, o23x5678, o23x4275, o23x4840, o23x5954,
   o23x5788, o23x4458] q23x6f3_part_0129 q23x6f3_part_0130 q23x6f3_part_0131 q23x6f3_part_0132)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0134 : Tree := (.leaf [o23x5678, o23x5912])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0135 : Tree := (.leaf [o23x4288,o23x5678])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0136 : Tree := (.leaf [o23x4378,o23x4288,o23x5678])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0137 : Tree := (.leaf [o23x4378])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0138 : Tree := (.split [o23x5932, o23x5933, o23x5948,
    o23x5773, o23x4840, o23x5954, o23x5917, o23x4458] q23x6f3_part_0134 q23x6f3_part_0135
    q23x6f3_part_0136 q23x6f3_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0139 : Tree := (.split [o23x5683, o23x5690, o23x4524,
    o23x4163, o23x4617, o23x5737, o23x4142, o23x5949,
   o23x4550, o23x5950, o23x4118, o23x5684, o23x4179, o23x5643, o23x4213, o23x5774, o23x4552,
   o23x5775, o23x5603, o23x4404, o23x4173, o23x4559, o23x5951, o23x4810, o23x4942, o23x5687,
   o23x5952, o23x5906, o23x5925, o23x4943, o23x4234, o23x4303, o23x5953] q23x6f3_part_0123
    q23x6f3_part_0128 q23x6f3_part_0133 q23x6f3_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0140 : Tree := (.leaf [o23x5918, o23x4404, o23x4387])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0141 : Tree := (.leaf
    [o23x4218,o23x5690,o23x5647,o23x4404,o23x4559,o23x5660,o23x5925,o23x5697])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0142 : Tree := (.leaf
    [o23x5918,o23x5690,o23x5773,o23x4559,o23x5687,o23x5925,o23x5697])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0143 : Tree := (.leaf
    [o23x5918,o23x4839,o23x5773,o23x4404,o23x4387])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0144 : Tree := (.split [o23x5620, o23x4163, o23x5920,
    o23x5531, o23x5556, o23x5533, o23x4213, o23x5603, o23x4810,
   o23x4577, o23x4234] q23x6f3_part_0140 q23x6f3_part_0141 q23x6f3_part_0142 q23x6f3_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0145 : Tree := (.leaf [o23x4218, o23x3957, o23x5531])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0146 : Tree := (.leaf [o23x4218,o23x5556,o23x5695])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0147 : Tree := (.leaf [o23x5932,o23x5704])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0148 : Tree := (.leaf [o23x4218,o23x4533,o23x4577])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0149 : Tree := (.split [o23x5620, o23x5683, o23x4163,
    o23x5949, o23x5773, o23x5678, o23x5775, o23x5603,
   o23x4810, o23x5687, o23x5925, o23x4943, o23x4234] q23x6f3_part_0145 q23x6f3_part_0146
    q23x6f3_part_0147 q23x6f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0150 : Tree := (.leaf [o23x5918, o23x5603])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0151 : Tree := (.leaf [o23x5678,o23x5603,o23x4806,o23x5954])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0152 : Tree := (.leaf [o23x5918,o23x5603])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0153 : Tree := (.leaf [o23x5918,o23x5603])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0154 : Tree := (.split [o23x5932, o23x5933, o23x5683,
    o23x4163, o23x5920, o23x5773, o23x4173, o23x4486,
   o23x4559, o23x5934, o23x5687, o23x4577, o23x5906, o23x5953] q23x6f3_part_0150 q23x6f3_part_0151
    q23x6f3_part_0152 q23x6f3_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0155 : Tree := (.leaf [o23x5620, o23x5531, o23x4356])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0156 : Tree := (.leaf
    [o23x5932,o23x5531,o23x4515,o23x4526,o23x5687])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0157 : Tree := (.leaf
    [o23x5932,o23x5933,o23x4515,o23x4526,o23x5687])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0158 : Tree := (.leaf [o23x5932,o23x5933,o23x5531,o23x5901])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0159 : Tree := (.split [o23x5918, o23x4378, o23x5920,
    o23x5931, o23x4533, o23x4839, o23x5926, o23x5773,
   o23x5957, o23x5698, o23x4438, o23x5929, o23x4559, o23x5934, o23x4810, o23x5906, o23x5925,
   o23x4233, o23x4387, o23x5924] q23x6f3_part_0155 q23x6f3_part_0156 q23x6f3_part_0157
    q23x6f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0160 : Tree := (.split [o23x4617, o23x4265, o23x5737,
    o23x4129, o23x4423, o23x4550, o23x4301, o23x5643,
   o23x4640, o23x5774, o23x5947, o23x5741, o23x4840, o23x4193, o23x4667, o23x4570, o23x5912,
   o23x5951, o23x5955, o23x5935, o23x4845, o23x5956, o23x5785, o23x5917, o23x5787] q23x6f3_part_0144
    q23x6f3_part_0149 q23x6f3_part_0154 q23x6f3_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0161 : Tree := (.split [o23x4271, o23x4272, o23x5624,
    o23x4295, o23x5652, o23x5942, o23x4304, o23x4220,
   o23x5915, o23x5653, o23x5602, o23x4822, o23x5943, o23x4402, o23x4302, o23x5776, o23x5669,
   o23x4805, o23x4826, o23x5777, o23x5903, o23x5928, o23x5921, o23x4820, o23x5904, o23x5944,
   o23x4135, o23x4828, o23x5754, o23x4277, o23x4368, o23x5673, o23x4309, o23x5650, o23x5945,
   o23x4282, o23x4494, o23x5946, o23x4831, o23x4071, o23x4832, o23x4105, o23x5700, o23x4299]
    q23x6f3_part_0097 q23x6f3_part_0118 q23x6f3_part_0139 q23x6f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0162 : Tree := (.leaf [o23x5669,
   o23x5698, o23x5901, o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0163 : Tree := (.leaf [o23x5669,o23x5698,o23x5700,o23x5959])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0164 : Tree := (.leaf [o23x4420,o23x5669,o23x5700,o23x5959])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0165 : Tree := (.leaf [o23x5698,o23x4651,o23x5700,o23x5959])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0166 : Tree := (.split [o23x4271,
   o23x4129, o23x5653, o23x4826, o23x4193, o23x4828, o23x5912, o23x4299] q23x6f3_part_0162
    q23x6f3_part_0163 q23x6f3_part_0164 q23x6f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0167 : Tree := (.leaf [o23x4271,
   o23x5912, o23x5687, o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0168 : Tree := (.leaf [o23x4271,o23x5687,o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0169 : Tree := (.leaf [o23x4420,o23x4555,o23x5687,o23x5722])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0170 : Tree := (.leaf [o23x4271,o23x4420,o23x4555])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0171 : Tree := (.split [o23x5683, o23x5653, o23x5694,
    o23x5685, o23x5669, o23x4826, o23x4241] q23x6f3_part_0167 q23x6f3_part_0168 q23x6f3_part_0169
    q23x6f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0172 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0173 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0174 : Tree := (.split [o23x4295, o23x5918, o23x4617,
    o23x4378, o23x5931, o23x5737, o23x4220, o23x5915, o23x4550,
   o23x4143, o23x5936, o23x4302, o23x5957, o23x4585, o23x5741, o23x5927, o23x5902, o23x5928,
   o23x4486, o23x4135, o23x4277, o23x4309, o23x4938, o23x5935, o23x5924] q23x6f3_part_0166
    q23x6f3_part_0171 q23x6f3_part_0172 q23x6f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0175 : Tree := (.leaf [o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0176 : Tree := (.leaf [o23x4163,o23x4404,o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0177 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0178 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0179 : Tree := (.split [o23x4378, o23x5737, o23x4142,
    o23x4486, o23x4277, o23x5687, o23x5945, o23x4071, o23x5762] q23x6f3_part_0175 q23x6f3_part_0176
    q23x6f3_part_0177 q23x6f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0180 : Tree := (.leaf [o23x4163, o23x5678, o23x5603,
    o23x4234])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0181 : Tree := (.leaf [o23x4163,o23x5678,o23x5603])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0182 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0183 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0184 : Tree := (.split [o23x4271, o23x5737, o23x4142,
    o23x4275, o23x4404, o23x4277, o23x5687, o23x5673] q23x6f3_part_0180 q23x6f3_part_0181
    q23x6f3_part_0182 q23x6f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0185 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0186 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0187 : Tree := (.split [o23x4295, o23x5683, o23x5690,
    o23x4617, o23x4220, o23x5948, o23x5653, o23x5960,
   o23x4525, o23x4550, o23x4143, o23x5961, o23x5694, o23x5962, o23x5957, o23x5685, o23x5963,
   o23x5669, o23x4555, o23x4526, o23x5928, o23x5904, o23x4443, o23x4368, o23x4309, o23x5964,
   o23x5749, o23x4832, o23x5917, o23x4299, o23x5959, o23x5953, o23x5722, o23x5965] q23x6f3_part_0179
    q23x6f3_part_0184 q23x6f3_part_0185 q23x6f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0188 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0189 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0190 : Tree := (.split [o23x5932, o23x5933, o23x4568,
    o23x4243, o23x4524, o23x5652, o23x5900, o23x4314,
   o23x4304, o23x4423, o23x5949, o23x5772, o23x5773, o23x5774, o23x4552, o23x5775, o23x4840,
   o23x4527, o23x4225, o23x5954, o23x4386, o23x4559, o23x5951, o23x4572, o23x4963, o23x5958,
   o23x5906, o23x4267, o23x5785, o23x4837, o23x4397, o23x5787, o23x5750, o23x4458] q23x6f3_part_0174
    q23x6f3_part_0187 q23x6f3_part_0188 q23x6f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0191 : Tree := (.leaf [o23x5620, o23x5840, o23x5576])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0192 : Tree := (.leaf [o23x5620,o23x5920,o23x5840,o23x4215])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0193 : Tree := (.leaf
    [o23x5920,o23x4533,o23x5926,o23x4641,o23x5840,o23x4193,o23x4225])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0194 : Tree := (.leaf
    [o23x5578,o23x5620,o23x5920,o23x4533,o23x4641,o23x5840,o23x5576])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0195 : Tree := (.split [o23x5899,
   o23x5897, o23x5643, o23x5741, o23x4840, o23x5739, o23x5696, o23x5659, o23x5906, o23x5664,
   o23x4260, o23x5937] q23x6f3_part_0191 q23x6f3_part_0192 q23x6f3_part_0193 q23x6f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0196 : Tree := (.leaf [o23x5620,
   o23x5601, o23x5739])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0197 : Tree := (.leaf
    [o23x5620,o23x4272,o23x4301,o23x4641,o23x5940,o23x5980])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0198 : Tree := (.leaf [o23x5770,o23x4520])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0199 : Tree := (.leaf
    [o23x4520,o23x4301,o23x4641,o23x5739,o23x5980])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0200 : Tree := (.split [o23x5920, o23x5915, o23x4060,
    o23x5926, o23x5643, o23x5698, o23x5741, o23x4840,
   o23x4193, o23x4225, o23x5659, o23x5906, o23x5664, o23x5592, o23x5937] q23x6f3_part_0196
    q23x6f3_part_0197 q23x6f3_part_0198 q23x6f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0201 : Tree := (.leaf [o23x5698])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0202 : Tree := (.leaf [o23x5698])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0203 : Tree := (.leaf [o23x5698])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0204 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0205 : Tree := (.split
    [o23x5770,o23x5920,o23x4520,o23x5915,o23x4533,o23x4301,o23x5926] q23x6f3_part_0201
    q23x6f3_part_0202 q23x6f3_part_0203 q23x6f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0206 : Tree := (.leaf [o23x4840, o23x5576, o23x4260])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0207 : Tree := (.leaf [o23x5915,o23x4840,o23x5906])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0208 : Tree := (.leaf [o23x5770])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0209 : Tree := (.leaf [o23x5770])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0210 : Tree := (.split [o23x5578, o23x5920, o23x4473,
    o23x4533, o23x4641, o23x5741, o23x5840, o23x4225,
   o23x5664, o23x5937] q23x6f3_part_0206 q23x6f3_part_0207 q23x6f3_part_0208 q23x6f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0211 : Tree := (.split [o23x4409, o23x4596, o23x5690,
    o23x4617, o23x5588, o23x5554, o23x4058, o23x5970, o23x4425,
   o23x5655, o23x4474, o23x5558, o23x4132, o23x5559, o23x5971, o23x4821, o23x5619, o23x5561,
   o23x4302, o23x4597, o23x5627, o23x5938, o23x5604, o23x5742, o23x4892, o23x5972, o23x5901,
   o23x5902, o23x4667, o23x4869, o23x4601, o23x5912, o23x4367, o23x4441, o23x5905, o23x5973,
   o23x5974, o23x5820, o23x4871, o23x5975, o23x4630, o23x4610, o23x5976, o23x5977, o23x5978,
   o23x4413, o23x5941, o23x5979, o23x4634, o23x5762, o23x4264, o23x5760] q23x6f3_part_0195
    q23x6f3_part_0200 q23x6f3_part_0205 q23x6f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0212 : Tree := (.leaf [o23x5559])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0213 : Tree := (.leaf [o23x5932])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0214 : Tree := (.leaf [o23x5932])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0215 : Tree := (.leaf [o23x5559])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0216 : Tree := (.split [o23x4409,
   o23x4271, o23x4596, o23x5647, o23x5554, o23x4211, o23x4425, o23x4132, o23x5756, o23x5698,
   o23x4601] q23x6f3_part_0212 q23x6f3_part_0213 q23x6f3_part_0214 q23x6f3_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0217 : Tree := (.leaf [o23x4409, o23x4596,
   o23x4211])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0218 : Tree := (.leaf
    [o23x5647,o23x4524,o23x5531,o23x5922,o23x4828,o23x5935])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0219 : Tree := (.leaf
    [o23x4596,o23x5690,o23x4524,o23x5970,o23x4828])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0220 : Tree := (.leaf [o23x4409,o23x4596,o23x5970])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0221 : Tree := (.split [o23x4271, o23x5932, o23x5933,
    o23x5942, o23x5737, o23x4129, o23x5653, o23x5698,
   o23x4193, o23x5928, o23x5904, o23x5934, o23x4309, o23x4299] q23x6f3_part_0217 q23x6f3_part_0218
    q23x6f3_part_0219 q23x6f3_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0222 : Tree := (.leaf [o23x4876, o23x4129, o23x5928,
    o23x4299])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0223 : Tree := (.leaf [o23x5774,o23x5928,o23x4299])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0224 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0225 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0226 : Tree := (.split [o23x5770, o23x5932, o23x5933,
    o23x4596, o23x5690, o23x4519, o23x4524, o23x5737,
   o23x5970, o23x4425, o23x4478, o23x5700] q23x6f3_part_0222 q23x6f3_part_0223 q23x6f3_part_0224
    q23x6f3_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0227 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0228 : Tree := (.leaf [o23x5932,o23x5618])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0229 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0230 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0231 : Tree := (.split [o23x5770, o23x4596, o23x4876,
    o23x5690, o23x4519, o23x4524, o23x5554, o23x5753,
   o23x5970, o23x4425, o23x4132, o23x5698, o23x4441, o23x5973] q23x6f3_part_0227 q23x6f3_part_0228
    q23x6f3_part_0229 q23x6f3_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0232 : Tree := (.split [o23x4272, o23x4617, o23x5920,
    o23x5931, o23x4058, o23x4220, o23x5915, o23x5960,
   o23x5981, o23x4533, o23x4301, o23x4839, o23x5926, o23x5643, o23x4641, o23x5773, o23x4302,
   o23x5776, o23x4585, o23x4597, o23x5741, o23x4826, o23x4651, o23x5901, o23x5902, o23x4225,
   o23x5681, o23x5982, o23x4819, o23x5983, o23x5912, o23x5905, o23x4810, o23x4605, o23x4871,
   o23x5906, o23x5907, o23x5984, o23x4845, o23x5985, o23x4874, o23x4574, o23x4458, o23x4236,
   o23x4517, o23x5762, o23x4264, o23x5980, o23x4656, o23x5760, o23x5986] q23x6f3_part_0216
    q23x6f3_part_0221 q23x6f3_part_0226 q23x6f3_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0233 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0234 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0235 : Tree := (.split [o23x4295, o23x5918, o23x5913,
    o23x4378, o23x4265, o23x4304, o23x5936, o23x4639,
   o23x5765, o23x4648, o23x5772, o23x5746, o23x4552, o23x4527, o23x5914, o23x4393, o23x4486,
   o23x4438, o23x5625, o23x4386, o23x4603, o23x5939, o23x5966, o23x5958, o23x4206, o23x5967,
   o23x5925, o23x5750, o23x4516, o23x4655, o23x5968, o23x5969, o23x4662, o23x4636] q23x6f3_part_0211
    q23x6f3_part_0232 q23x6f3_part_0233 q23x6f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x6f3_part_0236 : Tree := (.split [] q23x6f3_part_0076 q23x6f3_part_0161
    q23x6f3_part_0190 q23x6f3_part_0235)

/-- Generated certificate tree. -/
noncomputable def q23x6f3 : Tree := q23x6f3_part_0236
theorem okq23x6f3 : (covered 23 dirs23 (3, 0, 1) (0, -1, 0) (1, 0, 1) q23x6f3 |||
  (sunMask% [
      "10408z22/81z15/2z147/8z41/2z277/8z105/184z46/1084z151/1000380003800000000cz23/",
      "200006000000034z11/1000az13/1z50/10002z13/1z115/40a1z29/684z14/14242001z15/120",
      "8080000000001040082000000048z16/42z11/8684z29/414000001a1z11/14240001z364/2z18",
      "/8z24/8z17/1a1000018z40/142400010004z77/12z48/4z16/211z18/44z46/24z106/3z35/88",
      "028z17/az14/8z17/1z82/1z29/18004z56/4z68/2z147/2z19/28z940/8z16/4z12/2z36/cz34",
      "6/4z118/2e0003800000008z64/40830000000004z18/200001z131/1600019z45/48z21/8z56/",
      "1z144/600001z192/4z81/2z137/2az10/4z1162/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
