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


/-- Subdivision tree `q23x6f2` for the tripleq23x6face2 case. -/
noncomputable def q23x6f2_part_0000 : Tree := (.leaf [o23x5580, o23x4796])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0001 : Tree := (.leaf [o23x5594,o23x5535,o23x4796])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0002 : Tree := (.leaf [o23x5594,o23x4796,o23x5821])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0003 : Tree := (.leaf [o23x5580])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0004 : Tree := (.split [o23x5578, o23x5579,
    o23x4083, o23x4126, o23x5556, o23x5557, o23x5581, o23x4060, o23x5558, o23x5561, o23x5820,
    o23x5733, o23x5583, o23x4062, o23x4107, o23x4007, o23x5576] q23x6f2_part_0000 q23x6f2_part_0001
    q23x6f2_part_0002 q23x6f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0005 : Tree := (.leaf [o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0006 : Tree := (.leaf [o23x4024])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0008 : Tree := (.leaf [o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0009 : Tree := (.split [o23x5578, o23x5597, o23x4083,
    o23x5556, o23x5640, o23x5581, o23x5593, o23x4408] q23x6f2_part_0005 q23x6f2_part_0006
    q23x6f2_part_0007 q23x6f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0010 : Tree := (.leaf
    [o23x5578,o23x5597,o23x5579,o23x4083,o23x4325,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0011 : Tree := (.leaf [o23x5710, o23x5647, o23x4711,
    o23x5557])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0012 : Tree := (.leaf [o23x4083,o23x5558])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0013 : Tree := (.leaf [o23x5710,o23x4711,o23x4777])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0014 : Tree := (.leaf [o23x5710,o23x5647,o23x4711])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0015 : Tree := (.split [o23x5578, o23x5579, o23x4126,
    o23x5588, o23x5556, o23x5581, o23x4060, o23x5822,
   o23x4815, o23x5820, o23x5733, o23x5583, o23x5600, o23x5823, o23x5824, o23x4049, o23x4692,
   o23x4007, o23x4215] q23x6f2_part_0011 q23x6f2_part_0012 q23x6f2_part_0013 q23x6f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0016 : Tree := (.split [o23x4016, o23x3955, o23x5552,
    o23x4020, o23x3957, o23x4128, o23x5554, o23x4316, o23x5555, o23x4023, o23x3960, o23x4025,
    o23x3965, o23x3966, o23x5559, o23x4028, o23x4111, o23x3969, o23x4894, o23x5560, o23x4029,
    o23x4681, o23x4032, o23x4035, o23x3975, o23x5565, o23x5566, o23x4096, o23x5569, o23x5570,
    o23x5817, o23x4716, o23x4880, o23x3994, o23x5574, o23x5818, o23x4001, o23x4065, o23x5548,
    o23x4053, o23x5549, o23x5637, o23x4054, o23x5577, o23x5819] q23x6f2_part_0004 q23x6f2_part_0009
    q23x6f2_part_0010 q23x6f2_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0017 : Tree := (.leaf [o23x5598, o23x5554, o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0018 : Tree := (.leaf [o23x5580,o23x4329,o23x5591])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0019 : Tree := (.leaf [o23x4502,o23x5598,o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0020 : Tree := (.leaf [o23x5598,o23x5554])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0021 : Tree := (.split [o23x5552,
   o23x4110, o23x5584, o23x4289, o23x5534, o23x5535, o23x5632, o23x3981, o23x3996, o23x5827,
   o23x5638] q23x6f2_part_0017 q23x6f2_part_0018 q23x6f2_part_0019 q23x6f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0022 : Tree := (.leaf [o23x5552])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0023 : Tree := (.leaf [o23x5828,o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0024 : Tree := (.leaf [o23x5828,o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0025 : Tree := (.leaf [o23x4502])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0026 : Tree := (.split [o23x5580, o23x5710, o23x4163,
    o23x5614, o23x5584, o23x4289, o23x4088, o23x5632,
   o23x4329, o23x3981, o23x5591, o23x3996, o23x5703] q23x6f2_part_0022 q23x6f2_part_0023
    q23x6f2_part_0024 q23x6f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0027 : Tree := (.leaf [o23x4163, o23x5552,
   o23x5614, o23x4289, o23x3981])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0028 : Tree := (.leaf [o23x5580,o23x4163,o23x5614,o23x3981])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0029 : Tree := (.leaf [o23x4163,o23x5614])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0030 : Tree := (.leaf [o23x5552,o23x4687,o23x5565])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0031 : Tree := (.split [o23x4502, o23x5710, o23x4092,
    o23x5828, o23x4329, o23x5827] q23x6f2_part_0027 q23x6f2_part_0028 q23x6f2_part_0029
    q23x6f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0032 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0033 : Tree := (.leaf
    [o23x5710,o23x4289,o23x4329,o23x3981,o23x4260])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0034 : Tree := (.leaf [o23x5710,o23x4687,o23x5829,o23x5830])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0035 : Tree := (.leaf [o23x5578,o23x4696,o23x5738])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0036 : Tree := (.split
    [o23x4502,o23x5552,o23x5822,o23x5536,o23x5565] q23x6f2_part_0032 q23x6f2_part_0033
    q23x6f2_part_0034 q23x6f2_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0037 : Tree := (.split [o23x5597, o23x4016, o23x4083,
    o23x3955, o23x4020, o23x3957, o23x5529, o23x3958,
   o23x4086, o23x3960, o23x4025, o23x5640, o23x4795, o23x3966, o23x5626, o23x5593, o23x4111,
   o23x5560, o23x4029, o23x4032, o23x4035, o23x5566, o23x4186, o23x5633, o23x4096, o23x5569,
   o23x5641, o23x5634, o23x4040, o23x4408, o23x5825, o23x4325, o23x4107, o23x5548, o23x5549,
   o23x5826, o23x4006, o23x4054, o23x4108, o23x4766, o23x4689, o23x4080] q23x6f2_part_0021
    q23x6f2_part_0026 q23x6f2_part_0031 q23x6f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0038 : Tree := (.leaf [o23x5578,
   o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0039 : Tree := (.leaf [o23x5536,o23x5634,o23x4065,o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0040 : Tree := (.leaf [o23x5578,o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0041 : Tree := (.leaf [o23x5578,o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0042 : Tree := (.split [o23x4016, o23x5552, o23x3957,
    o23x4687,
   o23x3960, o23x5565, o23x5566, o23x5548, o23x5830, o23x4054, o23x5834] q23x6f2_part_0038
    q23x6f2_part_0039 q23x6f2_part_0040 q23x6f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0043 : Tree := (.leaf [o23x5548])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0044 : Tree := (.leaf [o23x5835])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0045 : Tree := (.leaf [o23x5835,o23x4507,o23x4583])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0046 : Tree := (.leaf [o23x5835,o23x4352,o23x5799,o23x5548])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0047 : Tree := (.split [o23x4016, o23x3957, o23x5640,
    o23x4174, o23x5792, o23x5679, o23x4092, o23x5828,
   o23x5566, o23x5634, o23x4054, o23x5834] q23x6f2_part_0043 q23x6f2_part_0044 q23x6f2_part_0045
    q23x6f2_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0048 : Tree := (.leaf [o23x4016, o23x5566, o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0049 : Tree := (.leaf [o23x4016,o23x4712,o23x4507,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0050 : Tree := (.leaf
    [o23x4415,o23x4466,o23x4712,o23x4757,o23x4054,o23x5839,o23x4748])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0051 : Tree := (.leaf
    [o23x5578,o23x5579,o23x4712,o23x5738,o23x5840])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0052 : Tree := (.split [o23x5552, o23x5835, o23x4174,
    o23x5792, o23x4623, o23x4583, o23x5679, o23x4092,
   o23x4727, o23x4693, o23x4352, o23x5836, o23x5837, o23x5799, o23x5838, o23x5834] q23x6f2_part_0048
    q23x6f2_part_0049 q23x6f2_part_0050 q23x6f2_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0053 : Tree := (.leaf [o23x5578,o23x4016,o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0054 : Tree := (.split [o23x5597, o23x4502, o23x4083,
    o23x5710, o23x3955, o23x4696, o23x5831, o23x4020,
   o23x4025, o23x4795, o23x5626, o23x4535, o23x4111, o23x5829, o23x4584, o23x4032, o23x5832,
   o23x4699, o23x4035, o23x5569, o23x5702, o23x5648, o23x4700, o23x5641, o23x4773, o23x4705,
   o23x4325, o23x5549, o23x5827, o23x5833] q23x6f2_part_0042 q23x6f2_part_0047 q23x6f2_part_0052
    q23x6f2_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0055 : Tree := (.leaf [o23x5647, o23x5560,
   o23x3983, o23x4049])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0056 : Tree := (.leaf [o23x5560,o23x5566,o23x3983,o23x4049])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0057 : Tree := (.leaf [o23x5791,o23x5560])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0058 : Tree := (.leaf [o23x5647,o23x4049])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0059 : Tree := (.split [o23x3955, o23x4711, o23x5556,
   o23x5581, o23x4111, o23x4214, o23x5733, o23x4062, o23x4065] q23x6f2_part_0055 q23x6f2_part_0056
    q23x6f2_part_0057 q23x6f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0060 : Tree := (.leaf [o23x4711, o23x5556, o23x5581])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0061 : Tree := (.leaf [o23x5597,o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0062 : Tree := (.leaf [o23x5597,o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0063 : Tree := (.leaf [o23x4711,o23x5581])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0064 : Tree := (.split [o23x3955, o23x4111, o23x5560,
    o23x5566, o23x5733, o23x4062, o23x4065, o23x5549,
   o23x5843] q23x6f2_part_0060 q23x6f2_part_0061 q23x6f2_part_0062 q23x6f2_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0065 : Tree := (.leaf [o23x5581, o23x4214, o23x4062])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0066 : Tree := (.leaf [o23x5597,o23x5844])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0067 : Tree := (.leaf [o23x5597,o23x5844])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0068 : Tree := (.leaf
    [o23x4795,o23x4214,o23x5761,o23x4062,o23x5845,o23x4782])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0069 : Tree := (.split [o23x4696, o23x4711, o23x5791,
    o23x4111, o23x4623, o23x5644, o23x5799, o23x5838] q23x6f2_part_0065 q23x6f2_part_0066
    q23x6f2_part_0067 q23x6f2_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0070 : Tree := (.leaf [o23x4111])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0071 : Tree := (.leaf [o23x4111])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0072 : Tree := (.leaf [o23x4789,o23x5838,o23x5846,o23x4782])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0073 : Tree := (.leaf
    [o23x4724,o23x4651,o23x4789,o23x5838,o23x4782])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0074 : Tree := (.split [o23x5647, o23x4711, o23x5581,
    o23x4214, o23x5733, o23x5761, o23x4062, o23x4065] q23x6f2_part_0070 q23x6f2_part_0071
    q23x6f2_part_0072 q23x6f2_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0075 : Tree := (.split [o23x5578, o23x4016, o23x5579,
    o23x5710, o23x4126, o23x5552, o23x5831, o23x4020,
   o23x5555, o23x4688, o23x3960, o23x4025, o23x5738, o23x5559, o23x3969, o23x4894, o23x5822,
   o23x4815, o23x3975, o23x4067, o23x5565, o23x5841, o23x4716, o23x5842, o23x5820, o23x5583,
   o23x3992, o23x4348, o23x5600, o23x5574, o23x5823, o23x4777, o23x5824, o23x5818, o23x4325,
   o23x5548, o23x5830, o23x5826, o23x5827, o23x4215] q23x6f2_part_0059 q23x6f2_part_0064
    q23x6f2_part_0069 q23x6f2_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0076 : Tree := (.split [o23x4017, o23x5553, o23x4085,
    o23x5810, o23x4022, o23x5642, o23x5631,
    o23x5595, o23x5711, o23x3970, o23x5582, o23x4772, o23x4031, o23x5537, o23x4669, o23x5538,
    o23x4670, o23x5811, o23x4158, o23x5563, o23x5564, o23x4037, o23x4038, o23x5567, o23x5812,
    o23x5568, o23x4039, o23x5813, o23x5571, o23x4208, o23x5572, o23x5573, o23x4897, o23x3991,
    o23x5814, o23x4048, o23x4064, o23x4673, o23x4372, o23x4674, o23x4005, o23x4009, o23x5709,
    o23x4676, o23x5815, o23x5816, o23x4677, o23x4014] q23x6f2_part_0016 q23x6f2_part_0037
    q23x6f2_part_0054 q23x6f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0077 : Tree := (.leaf [o23x4179,
   o23x3996, o23x5548])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0078 : Tree := (.leaf [o23x4179,o23x3996])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0079 : Tree := (.leaf [o23x5853,o23x4179])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0080 : Tree := (.leaf [o23x4038,o23x3996,o23x5548])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0081 : Tree := (.split [o23x4020,
   o23x5584, o23x3960, o23x4289, o23x3965, o23x3966, o23x3981, o23x5703] q23x6f2_part_0077
    q23x6f2_part_0078 q23x6f2_part_0079 q23x6f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0082 : Tree := (.leaf [o23x3960])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0086 : Tree := (.split
    [o23x4313,o23x5584,o23x3965,o23x4284,o23x5703] q23x6f2_part_0082 q23x6f2_part_0083
    q23x6f2_part_0084 q23x6f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0087 : Tree := (.leaf [o23x3965,o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0088 : Tree := (.leaf [o23x3965,o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0089 : Tree := (.leaf [o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0091 : Tree := (.split [o23x4313,o23x5853,o23x4352]
    q23x6f2_part_0087 q23x6f2_part_0088 q23x6f2_part_0089 q23x6f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0092 : Tree := (.leaf [o23x5584, o23x3960, o23x4289,
    o23x3965,
   o23x3966, o23x3981])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0093 : Tree := (.leaf
    [o23x5584,o23x4289,o23x3965,o23x3981,o23x5724])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0094 : Tree := (.leaf [o23x4724,o23x5724])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0096 : Tree := (.split [o23x4020, o23x5853, o23x4038,
    o23x5569] q23x6f2_part_0092 q23x6f2_part_0093 q23x6f2_part_0094 q23x6f2_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0097 : Tree := (.split [o23x4016, o23x5580, o23x5551,
    o23x5598, o23x4163, o23x5614, o23x3957, o23x3958,
   o23x4085, o23x4086, o23x5631, o23x4025, o23x5593, o23x4088, o23x5711, o23x5560, o23x3970,
   o23x5564, o23x4037, o23x5566, o23x4186, o23x4040, o23x4325, o23x5709] q23x6f2_part_0081
    q23x6f2_part_0086 q23x6f2_part_0091 q23x6f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0098 : Tree := (.leaf [o23x4085])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0099 : Tree := (.leaf [o23x4085,o23x4358])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0100 : Tree := (.leaf [o23x4358])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0101 : Tree := (.leaf [o23x4085])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0102 : Tree := (.split [o23x5580,
   o23x4086, o23x4025, o23x3965, o23x5616, o23x3970, o23x5716] q23x6f2_part_0098 q23x6f2_part_0099
    q23x6f2_part_0100 q23x6f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0103 : Tree := (.leaf [o23x4100,o23x5703])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0105 : Tree := (.leaf [o23x5691,o23x3970])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0106 : Tree := (.leaf [o23x3970])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0107 : Tree := (.split
    [o23x5580,o23x4086,o23x5616,o23x5676,o23x4358] q23x6f2_part_0103 q23x6f2_part_0104
    q23x6f2_part_0105 q23x6f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0108 : Tree := (.leaf [o23x5580, o23x4086,
   o23x4025])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0109 : Tree := (.leaf [o23x5580,o23x5691,o23x5533])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0110 : Tree := (.leaf [o23x5691,o23x4507])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0111 : Tree := (.leaf [o23x5691,o23x4507])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0112 : Tree := (.split [o23x5553, o23x4770, o23x5616,
    o23x5676, o23x3970, o23x5855] q23x6f2_part_0108 q23x6f2_part_0109 q23x6f2_part_0110
    q23x6f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0113 : Tree := (.leaf [o23x3965,o23x4186])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0115 : Tree := (.leaf [o23x4186])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0116 : Tree := (.leaf [o23x4186])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0117 : Tree := (.split
    [o23x5580,o23x4025,o23x5533,o23x3970,o23x4325] q23x6f2_part_0113 q23x6f2_part_0114
    q23x6f2_part_0115 q23x6f2_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0118 : Tree := (.split [o23x4016, o23x4313, o23x4163,
    o23x5614, o23x5714, o23x3958, o23x5631, o23x4088,
   o23x4179, o23x5657, o23x4582, o23x4915, o23x5603, o23x4344, o23x5695, o23x5566, o23x4226,
   o23x5854, o23x5634, o23x4352, o23x4103, o23x4933, o23x5717, o23x5709] q23x6f2_part_0102
    q23x6f2_part_0107 q23x6f2_part_0112 q23x6f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0119 : Tree := (.leaf [o23x4016, o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0120 : Tree := (.leaf [o23x4016,o23x4770,o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0121 : Tree := (.leaf [o23x4415,o23x4466,o23x4770])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0122 : Tree := (.leaf [o23x4415,o23x4466,o23x4770])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0123 : Tree := (.split [o23x5631, o23x4179,
   o23x4583, o23x4915, o23x4226, o23x4186, o23x5798, o23x4325] q23x6f2_part_0119 q23x6f2_part_0120
    q23x6f2_part_0121 q23x6f2_part_0122)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0124 : Tree := (.leaf [o23x5631, o23x5616])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0125 : Tree := (.leaf [o23x5631,o23x5616])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0126 : Tree := (.leaf [o23x5616,o23x5564])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0127 : Tree := (.leaf [o23x5631])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0128 : Tree := (.split [o23x4466, o23x3954, o23x4770,
    o23x5694, o23x5676, o23x4915, o23x4226, o23x5854] q23x6f2_part_0124 q23x6f2_part_0125
    q23x6f2_part_0126 q23x6f2_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0130 : Tree := (.leaf [o23x4743])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0133 : Tree := (.split [o23x4466, o23x4770, o23x5694,
    o23x5676, o23x4583, o23x4915, o23x5564, o23x5798,
   o23x4937, o23x4756] q23x6f2_part_0129 q23x6f2_part_0130 q23x6f2_part_0131 q23x6f2_part_0132)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0134 : Tree := (.leaf [o23x4915, o23x4325])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0135 : Tree := (.leaf [o23x5694,o23x4915])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0136 : Tree := (.leaf [o23x5552,o23x5694,o23x4915])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0137 : Tree := (.leaf [o23x5552])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0138 : Tree := (.split [o23x4415, o23x4466, o23x4770,
    o23x4583, o23x5564, o23x4186, o23x5798, o23x4756] q23x6f2_part_0134 q23x6f2_part_0135
    q23x6f2_part_0136 q23x6f2_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0139 : Tree := (.split [o23x4313, o23x5831, o23x5614,
    o23x4724, o23x5714, o23x5835, o23x4025, o23x4751,
   o23x5593, o23x4088, o23x5560, o23x3970, o23x5856, o23x4582, o23x4507, o23x4344, o23x5695,
   o23x5562, o23x5605, o23x5566, o23x5723, o23x5855, o23x5634, o23x4352, o23x4921, o23x5857,
   o23x5724, o23x4933, o23x5717, o23x5709, o23x4677, o23x4741] q23x6f2_part_0123 q23x6f2_part_0128
    q23x6f2_part_0133 q23x6f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0140 : Tree := (.leaf [o23x4502, o23x5566, o23x5569])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0141 : Tree := (.leaf
    [o23x5580,o23x4724,o23x4020,o23x5566,o23x4357,o23x4352,o23x4040,o23x5724])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0142 : Tree := (.leaf
    [o23x4502,o23x4724,o23x4583,o23x4357,o23x4352,o23x5724,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0143 : Tree := (.leaf
    [o23x4502,o23x5829,o23x4583,o23x5566,o23x5569])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0144 : Tree := (.split [o23x4016, o23x4696, o23x5614,
    o23x3957, o23x4085, o23x4086, o23x4088, o23x5560, o23x5634,
   o23x5709, o23x5833] q23x6f2_part_0140 q23x6f2_part_0141 q23x6f2_part_0142 q23x6f2_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0145 : Tree := (.leaf [o23x5580, o23x4085, o23x4086])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0146 : Tree := (.leaf [o23x5580,o23x4086,o23x4179])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0147 : Tree := (.leaf [o23x4466,o23x4226])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0148 : Tree := (.leaf [o23x5580,o23x5860,o23x5833])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0149 : Tree := (.split [o23x4016, o23x4313, o23x5614,
    o23x4751, o23x4088, o23x4582, o23x4583, o23x4915,
   o23x5723, o23x5634, o23x4352, o23x4933, o23x5709] q23x6f2_part_0145 q23x6f2_part_0146
    q23x6f2_part_0147 q23x6f2_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0150 : Tree := (.leaf [o23x4502, o23x4088])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0151 : Tree := (.leaf [o23x4088,o23x4915,o23x5811,o23x4756])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0152 : Tree := (.leaf [o23x4502,o23x4088])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0153 : Tree := (.leaf [o23x4502,o23x4088])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0154 : Tree := (.split [o23x4415, o23x4466, o23x4313,
    o23x4696, o23x5614, o23x4583, o23x5605, o23x5634,
   o23x4921, o23x4757, o23x5724, o23x4933, o23x4677, o23x5833] q23x6f2_part_0150 q23x6f2_part_0151
    q23x6f2_part_0152 q23x6f2_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0155 : Tree := (.leaf [o23x4016, o23x4085, o23x5861])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0156 : Tree := (.leaf
    [o23x4466,o23x4085,o23x5862,o23x5605,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0157 : Tree := (.leaf
    [o23x4415,o23x4466,o23x5862,o23x5605,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0158 : Tree := (.leaf [o23x4415,o23x4466,o23x4085,o23x4158])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0159 : Tree := (.split [o23x4502, o23x4696, o23x5552,
    o23x4712, o23x5829, o23x4623, o23x4708, o23x4583,
   o23x5860, o23x4037, o23x5569, o23x5702, o23x4352, o23x4773, o23x5837, o23x5799, o23x4757,
   o23x5724, o23x5709, o23x4677] q23x6f2_part_0155 q23x6f2_part_0156 q23x6f2_part_0157
    q23x6f2_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0160 : Tree := (.split [o23x5551, o23x5831, o23x5835,
    o23x5631, o23x4025, o23x5792, o23x5853, o23x5711,
   o23x3970, o23x4507, o23x5832, o23x5538, o23x5564, o23x4038, o23x4186, o23x4753, o23x5648,
   o23x4764, o23x4586, o23x5858, o23x5824, o23x5857, o23x4325, o23x5859, o23x4748] q23x6f2_part_0144
    q23x6f2_part_0149 q23x6f2_part_0154 q23x6f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0161 : Tree := (.split [o23x5597, o23x4083, o23x5710,
    o23x3955, o23x4154, o23x5715, o23x4725, o23x4174,
   o23x4795, o23x5626, o23x5847, o23x4189, o23x4535, o23x5848, o23x4119, o23x5679, o23x4092,
   o23x5828, o23x4669, o23x4727, o23x4699, o23x5708, o23x4353, o23x5632, o23x5539, o23x5713,
   o23x4951, o23x5641, o23x5718, o23x5849, o23x4329, o23x5850, o23x5591, o23x4731, o23x5825,
   o23x5547, o23x5851, o23x5549, o23x4123, o23x4005, o23x4054, o23x5839, o23x5852, o23x4734]
    q23x6f2_part_0097 q23x6f2_part_0118 q23x6f2_part_0139 q23x6f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0162 : Tree := (.leaf [o23x4189, o23x4158, o23x4037,
    o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0163 : Tree := (.leaf [o23x4189,o23x4037,o23x5871,o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0164 : Tree := (.leaf [o23x5793,o23x4189,o23x5871,o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0165 : Tree := (.leaf [o23x5840,o23x4037,o23x5871,o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0166 : Tree := (.split [o23x5597, o23x5631, o23x4174,
    o23x5538, o23x5708, o23x5849, o23x4325, o23x5549] q23x6f2_part_0162 q23x6f2_part_0163
    q23x6f2_part_0164 q23x6f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0167 : Tree := (.leaf [o23x5597,
   o23x4325, o23x4933, o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0168 : Tree := (.leaf [o23x5597,o23x4933,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0169 : Tree := (.leaf [o23x5793,o23x5872,o23x4775,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0170 : Tree := (.leaf [o23x5597,o23x5793,o23x5872])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0171 : Tree := (.split [o23x4313, o23x4288, o23x4174,
    o23x4189, o23x4029, o23x5708, o23x5658] q23x6f2_part_0167 q23x6f2_part_0168 q23x6f2_part_0169
    q23x6f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0172 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0173 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0174 : Tree := (.split [o23x4502, o23x5710, o23x5552,
    o23x5831, o23x5835, o23x5530, o23x4688, o23x4025, o23x4712,
   o23x4795, o23x5626, o23x5771, o23x5848, o23x4708, o23x4727, o23x4670, o23x4693, o23x4038,
   o23x5641, o23x4773, o23x5591, o23x5838, o23x5851, o23x5839, o23x4748, o23x5870] q23x6f2_part_0166
    q23x6f2_part_0171 q23x6f2_part_0172 q23x6f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0175 : Tree := (.leaf [o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0176 : Tree := (.leaf [o23x5614,o23x5566,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0177 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0178 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0179 : Tree := (.split [o23x5552, o23x4025, o23x5593,
    o23x5539, o23x4716, o23x5838, o23x5851, o23x4933] q23x6f2_part_0175 q23x6f2_part_0176
    q23x6f2_part_0177 q23x6f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0180 : Tree := (.leaf [o23x5614, o23x4088, o23x4915,
    o23x5634])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0181 : Tree := (.leaf [o23x5614,o23x4088,o23x4915])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0182 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0183 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0184 : Tree := (.split [o23x5597, o23x4025, o23x5593,
    o23x5676, o23x5566, o23x5539, o23x5851, o23x4933,
   o23x4054] q23x6f2_part_0180 q23x6f2_part_0181 q23x6f2_part_0182 q23x6f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0185 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0186 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0187 : Tree := (.split [o23x4313, o23x5710, o23x5831,
    o23x4724, o23x5835, o23x5873, o23x4786, o23x4549,
   o23x4288, o23x5530, o23x4174, o23x4770, o23x5626, o23x4189, o23x4737, o23x4029, o23x4551,
   o23x4708, o23x4727, o23x5725, o23x5872, o23x5632, o23x4186, o23x5849, o23x5871, o23x4921,
   o23x5874, o23x4567, o23x4673, o23x5547, o23x5801, o23x5839, o23x5612, o23x5875] q23x6f2_part_0179
    q23x6f2_part_0184 q23x6f2_part_0185 q23x6f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0188 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0189 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0190 : Tree := (.split [o23x4415, o23x4466, o23x5692,
    o23x5863, o23x4154, o23x4017, o23x5714, o23x5715,
   o23x5707, o23x4751, o23x5792, o23x5856, o23x4582, o23x4507, o23x4583, o23x4584, o23x5864,
   o23x5865, o23x5564, o23x5567, o23x5866, o23x4753, o23x5718, o23x5798, o23x4586, o23x4114,
   o23x5867, o23x4756, o23x5857, o23x5724, o23x4072, o23x5868, o23x5869, o23x4677] q23x6f2_part_0174
    q23x6f2_part_0187 q23x6f2_part_0188 q23x6f2_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0191 : Tree := (.leaf [o23x4016, o23x4651, o23x4115])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0192 : Tree := (.leaf [o23x4016,o23x4696,o23x4651,o23x5842])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0193 : Tree := (.leaf
    [o23x4696,o23x5890,o23x4623,o23x5860,o23x5538,o23x5865,o23x4651])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0194 : Tree := (.leaf
    [o23x4409,o23x4016,o23x4696,o23x5890,o23x5860,o23x4651,o23x4115])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0195 : Tree := (.split [o23x4876,
   o23x4519, o23x3970, o23x5564, o23x4038, o23x5889, o23x3992, o23x4348, o23x5574, o23x4677,
   o23x4884, o23x4014] q23x6f2_part_0191 q23x6f2_part_0192 q23x6f2_part_0193 q23x6f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0196 : Tree := (.leaf [o23x4016, o23x3960,
   o23x5574])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0197 : Tree := (.leaf
    [o23x4016,o23x5844,o23x5890,o23x5832,o23x4714,o23x5846])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0198 : Tree := (.leaf [o23x4501,o23x5649])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0199 : Tree := (.leaf
    [o23x5649,o23x5890,o23x5832,o23x4714,o23x5574])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0200 : Tree := (.split [o23x4696, o23x5555, o23x4795,
    o23x3970, o23x4623, o23x5538, o23x5865, o23x5564,
   o23x4037, o23x4038, o23x3991, o23x3992, o23x4348, o23x4014] q23x6f2_part_0196 q23x6f2_part_0197
    q23x6f2_part_0198 q23x6f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0201 : Tree := (.leaf [o23x4037])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0202 : Tree := (.leaf [o23x4037])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0203 : Tree := (.leaf [o23x4037])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0204 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0205 : Tree := (.split
    [o23x4501,o23x4696,o23x5649,o23x4795,o23x4623,o23x5832,o23x5860] q23x6f2_part_0201
    q23x6f2_part_0202 q23x6f2_part_0203 q23x6f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0206 : Tree := (.leaf [o23x5564, o23x5889, o23x4115])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0207 : Tree := (.leaf [o23x4795,o23x5564,o23x4677])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0208 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0209 : Tree := (.leaf [o23x4501])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0210 : Tree := (.split [o23x4409, o23x4696, o23x5891,
    o23x5890, o23x5860, o23x5865, o23x4651, o23x4038,
   o23x3992, o23x4348] q23x6f2_part_0206 q23x6f2_part_0207 q23x6f2_part_0208 q23x6f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0211 : Tree := (.split [o23x5578, o23x5579, o23x4126,
    o23x5831, o23x4724, o23x5882, o23x4022, o23x5642, o23x4680,
   o23x5791, o23x4475, o23x5883, o23x3969, o23x4649, o23x5884, o23x5848, o23x4091, o23x4815,
   o23x5537, o23x4094, o23x4670, o23x4158, o23x4543, o23x5885, o23x3975, o23x4067, o23x4214,
   o23x4077, o23x5841, o23x5571, o23x4716, o23x5761, o23x4721, o23x5814, o23x4789, o23x4048,
   o23x5823, o23x5824, o23x5886, o23x4674, o23x5802, o23x4325, o23x5548, o23x5830, o23x5826,
   o23x5827, o23x5845, o23x4881, o23x4160, o23x5887, o23x4791, o23x5888] q23x6f2_part_0195
    q23x6f2_part_0200 q23x6f2_part_0205 q23x6f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0212 : Tree := (.leaf [o23x4815])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0213 : Tree := (.leaf [o23x4466])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0214 : Tree := (.leaf [o23x4466])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0215 : Tree := (.leaf [o23x4815])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0216 : Tree := (.split [o23x5578,
   o23x5597, o23x5579, o23x4020, o23x4680, o23x5791, o23x5738, o23x4032, o23x5537, o23x4037,
   o23x5830] q23x6f2_part_0212 q23x6f2_part_0213 q23x6f2_part_0214 q23x6f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0217 : Tree := (.leaf [o23x5578, o23x5579,
   o23x5738])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0218 : Tree := (.leaf
    [o23x4020,o23x5714,o23x4085,o23x4705,o23x5549,o23x4748])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0219 : Tree := (.leaf
    [o23x5579,o23x4724,o23x5714,o23x4475,o23x5549])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0220 : Tree := (.leaf [o23x5578,o23x5579,o23x4475])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0221 : Tree := (.split [o23x5597, o23x4415, o23x4466,
    o23x5631, o23x4025, o23x4725, o23x4174, o23x4727,
   o23x5538, o23x4037, o23x5718, o23x5849, o23x4757, o23x5839] q23x6f2_part_0217 q23x6f2_part_0218
    q23x6f2_part_0219 q23x6f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0222 : Tree := (.leaf [o23x5899, o23x5631, o23x4727,
    o23x5849])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0223 : Tree := (.leaf [o23x4507,o23x4727,o23x5849])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0224 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0225 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0226 : Tree := (.split [o23x4501, o23x4415, o23x4466,
    o23x5579, o23x4724, o23x5897, o23x5714, o23x4025,
   o23x5791, o23x4475, o23x5898, o23x4329] q23x6f2_part_0222 q23x6f2_part_0223 q23x6f2_part_0224
    q23x6f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0227 : Tree := (.leaf [o23x5578])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0228 : Tree := (.leaf [o23x4466,o23x3954])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0229 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0230 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0231 : Tree := (.split [o23x4501, o23x5899, o23x5579,
    o23x4724, o23x5897, o23x5714, o23x4024, o23x4680,
   o23x5791, o23x4475, o23x5537, o23x4037, o23x5886, o23x5802] q23x6f2_part_0227 q23x6f2_part_0228
    q23x6f2_part_0229 q23x6f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0232 : Tree := (.split [o23x5844, o23x4696, o23x5831,
    o23x4261, o23x4786, o23x5642, o23x4712, o23x4795,
   o23x5626, o23x5883, o23x5771, o23x4535, o23x5890, o23x3970, o23x5829, o23x4623, o23x5848,
   o23x4583, o23x5832, o23x5860, o23x5865, o23x4670, o23x4158, o23x5840, o23x5708, o23x4038,
   o23x4919, o23x4908, o23x5648, o23x4039, o23x5798, o23x5635, o23x5892, o23x5841, o23x4716,
   o23x5893, o23x5894, o23x4703, o23x4048, o23x5895, o23x4714, o23x5896, o23x4797, o23x4102,
   o23x4674, o23x4325, o23x4758, o23x5827, o23x5834, o23x5709, o23x4677] q23x6f2_part_0216
    q23x6f2_part_0221 q23x6f2_part_0226 q23x6f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0233 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0234 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0235 : Tree := (.split [o23x4502, o23x5710, o23x5551,
    o23x5552, o23x4711, o23x4688, o23x5715, o23x5582,
   o23x4772, o23x5856, o23x4584, o23x4031, o23x5644, o23x5864, o23x4352, o23x5876, o23x5877,
   o23x4114, o23x5572, o23x4775, o23x5583, o23x4767, o23x5878, o23x4100, o23x5867, o23x5879,
   o23x4777, o23x5799, o23x5838, o23x4072, o23x4614, o23x5880, o23x4782, o23x5881] q23x6f2_part_0211
    q23x6f2_part_0232 q23x6f2_part_0233 q23x6f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x6f2_part_0236 : Tree := (.split [] q23x6f2_part_0076 q23x6f2_part_0161
    q23x6f2_part_0190 q23x6f2_part_0235)

/-- Generated certificate tree. -/
noncomputable def q23x6f2 : Tree := q23x6f2_part_0236
theorem okq23x6f2 : (covered 23 dirs23 (3, 0, 1) (0, 1, 0) (1, 0, 1) q23x6f2 |||
  (sunMask% [
      "2022z40/28z31/101z11/106400032000000002z52/22000000008810000000021z46/2z295/26",
      "9z31/348000000005201000001z83/261z18/80080000000001090000000042002z88/27084z29",
      "/18400000000610a10021z69/10000001z41/800008z284/1z251/100004z33/1z403/601c0000",
      "0000034z383/1z53/4z12/8z101/141z92/2002200000111z21/10000004z165/8z94/188001z8",
      "6/18z22/1z65/8z47/38z18/60001z66/1z61/300004z117/104008z18/100010001z16/8z310/",
      "2z73/1z68/4100008z174/24002z12/8004z12/1z124/4000000003z36/2z23/2a81c200600000",
      "1038z27/2z106/2820000000020800001z116/8z314/1z50/2z44/3z36/200"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
