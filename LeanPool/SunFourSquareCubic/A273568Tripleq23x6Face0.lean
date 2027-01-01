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


/-- Subdivision tree `q23x6f0` for the tripleq23x6face0 case. -/
noncomputable def q23x6f0_part_0000 : Tree := (.leaf [o23x4772, o23x4681, o23x5583,
    o23x4676])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0001 : Tree := (.leaf [o23x5583,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0002 : Tree := (.leaf [o23x4772,o23x4681,o23x5583,o23x4676])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0003 : Tree := (.leaf [o23x5583,o23x4634])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0004 : Tree := (.split [o23x5578, o23x5579, o23x4083,
    o23x5580, o23x4126, o23x5581, o23x4060, o23x4111, o23x5582, o23x4716, o23x4065]
    q23x6f0_part_0000 q23x6f0_part_0001 q23x6f0_part_0002 q23x6f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0005 : Tree := (.leaf [o23x5578, o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0006 : Tree := (.leaf
    [o23x5588,o23x5589,o23x5590,o23x5591,o23x5592])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0007 : Tree := (.leaf [o23x5593,o23x5592])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0008 : Tree := (.leaf
    [o23x5579,o23x5588,o23x5589,o23x5590,o23x5592])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0009 : Tree := (.split [o23x4083, o23x5580, o23x4126,
    o23x4110, o23x4058, o23x5584, o23x5581, o23x4060,
   o23x4075, o23x4111, o23x5582, o23x5585, o23x5586, o23x5587, o23x4076, o23x4071] q23x6f0_part_0005
    q23x6f0_part_0006 q23x6f0_part_0007 q23x6f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0010 : Tree := (.leaf [o23x5578, o23x5597,
   o23x5579])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0011 : Tree := (.leaf [o23x5578,o23x5597,o23x5580])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0012 : Tree := (.leaf [o23x5578,o23x5597,o23x5598,o23x4408])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0013 : Tree := (.leaf
    [o23x5578,o23x5579,o23x5580,o23x4126,o23x4060,o23x4772,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0014 : Tree := (.split [o23x4083, o23x4110, o23x5594,
    o23x5584, o23x5581, o23x5595, o23x4111, o23x4894,
   o23x5582, o23x5596, o23x5587, o23x4076, o23x4062, o23x4064] q23x6f0_part_0010 q23x6f0_part_0011
    q23x6f0_part_0012 q23x6f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0015 : Tree := (.leaf [o23x4716, o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0016 : Tree := (.leaf [o23x5589,o23x5590,o23x5592])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0018 : Tree := (.leaf [o23x5589,o23x4716,o23x5590])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0019 : Tree := (.split [o23x5578, o23x5579, o23x5580,
    o23x4126, o23x5584, o23x5581, o23x4060, o23x5582,
   o23x5585, o23x5599, o23x5600, o23x4071] q23x6f0_part_0015 q23x6f0_part_0016 q23x6f0_part_0017
    q23x6f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0020 : Tree := (.split [o23x4016,
    o23x4218, o23x5551, o23x5552, o23x4020, o23x5553, o23x5554, o23x4085, o23x5555, o23x4023,
    o23x4024, o23x5556, o23x4025, o23x5557, o23x5558, o23x5559, o23x4028, o23x5560, o23x5561,
    o23x4029, o23x4031, o23x4032, o23x5562, o23x5563, o23x4035, o23x5564, o23x5565, o23x4037,
    o23x5566, o23x4038, o23x5567, o23x5568, o23x5569, o23x5570, o23x4247, o23x4040, o23x5571,
    o23x4208, o23x5572, o23x5573, o23x4048, o23x4880, o23x4196, o23x5574, o23x4107, o23x4053,
    o23x5575, o23x4054, o23x5576, o23x5577, o23x4172] q23x6f0_part_0004 q23x6f0_part_0009
    q23x6f0_part_0014 q23x6f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0021 : Tree := (.leaf [o23x4060, o23x5593, o23x5611,
    o23x4172, o23x5612])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0022 : Tree := (.leaf
    [o23x5613,o23x5614,o23x5593,o23x4132,o23x5615])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0023 : Tree := (.leaf
    [o23x5613,o23x5614,o23x5593,o23x5616,o23x5611])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0024 : Tree := (.leaf
    [o23x4126,o23x4060,o23x5616,o23x5617,o23x4231,o23x4172])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0025 : Tree := (.split [o23x4016, o23x5551, o23x5598,
    o23x5552, o23x4020, o23x4110, o23x5554, o23x4058,
   o23x4024, o23x5557, o23x5559, o23x4111, o23x5560, o23x4037, o23x5567, o23x4114, o23x5590,
   o23x4054, o23x5576, o23x5577] q23x6f0_part_0021 q23x6f0_part_0022 q23x6f0_part_0023
    q23x6f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0026 : Tree := (.leaf [o23x5551, o23x4020, o23x4058,
    o23x5567, o23x4190, o23x4054, o23x5577])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0027 : Tree := (.leaf
    [o23x5620,o23x5621,o23x5611,o23x5622,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0028 : Tree := (.leaf
    [o23x5620,o23x5551,o23x5611,o23x5623,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0029 : Tree := (.leaf
    [o23x5624,o23x4143,o23x4077,o23x5625,o23x5622])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0030 : Tree := (.split [o23x4016, o23x5613, o23x5618,
    o23x5598, o23x4163, o23x5614, o23x4129, o23x5557,
   o23x5593, o23x4132, o23x5619, o23x4136, o23x5599, o23x4115, o23x5576, o23x4139] q23x6f0_part_0026
    q23x6f0_part_0027 q23x6f0_part_0028 q23x6f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0031 : Tree := (.leaf [o23x4020, o23x4024, o23x5557,
    o23x4114, o23x4153, o23x5577])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0032 : Tree := (.leaf [o23x5557,o23x5559,o23x4153])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0033 : Tree := (.leaf [o23x4020,o23x5559,o23x4114,o23x4153])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0034 : Tree := (.leaf
    [o23x4020,o23x4024,o23x5557,o23x4114,o23x5577])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0035 : Tree := (.split [o23x4016, o23x5613, o23x5551,
    o23x5598, o23x4163, o23x5552, o23x5614, o23x4129,
   o23x5626, o23x5593, o23x5616, o23x4111, o23x5560, o23x4037, o23x5567, o23x5611, o23x5615,
   o23x4054, o23x5576] q23x6f0_part_0031 q23x6f0_part_0032 q23x6f0_part_0033 q23x6f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0036 : Tree := (.leaf [o23x4016,
   o23x5624, o23x5551, o23x5598, o23x5552, o23x5554, o23x4172])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0037 : Tree := (.leaf [o23x5624, o23x5618, o23x5598,
    o23x4129, o23x4355, o23x5625, o23x5622, o23x5629,
   o23x5630, o23x4139])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0038 : Tree := (.leaf
    [o23x4016,o23x5551,o23x5598,o23x5552,o23x5554,o23x4355,o23x5567,o23x5622,o23x4139])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0039 : Tree := (.leaf
    [o23x5624,o23x5618,o23x5552,o23x4129,o23x5622,o23x4172])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0040 : Tree := (.split [o23x5613, o23x4020, o23x5555,
    o23x4024, o23x5557, o23x4143, o23x4060, o23x4132,
   o23x4118, o23x5559, o23x5560, o23x5619, o23x5627, o23x5628, o23x4077, o23x4037, o23x5617,
   o23x5599, o23x5573, o23x5590, o23x4231, o23x4054, o23x5576, o23x5577] q23x6f0_part_0036
    q23x6f0_part_0037 q23x6f0_part_0038 q23x6f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0041 : Tree := (.split [o23x4218, o23x4083, o23x5580,
    o23x5553, o23x4085, o23x4086, o23x5601, o23x4023,
   o23x5584, o23x5556, o23x4075, o23x5602, o23x5558, o23x4088, o23x4028, o23x4089, o23x5561,
   o23x4090, o23x5589, o23x4091, o23x5603, o23x5585, o23x5562, o23x4092, o23x5604, o23x5605,
   o23x4405, o23x4173, o23x5566, o23x5586, o23x5568, o23x4096, o23x5569, o23x4040, o23x5606,
   o23x5596, o23x5587, o23x4076, o23x5607, o23x4100, o23x5591, o23x4102, o23x4071, o23x4103,
   o23x4107, o23x5608, o23x5575, o23x4108, o23x5609, o23x5592, o23x5610, o23x4080, o23x4109]
    q23x6f0_part_0025 q23x6f0_part_0030 q23x6f0_part_0035 q23x6f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0042 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0043 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0044 : Tree := (.leaf [o23x4154])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0045 : Tree := (.leaf [o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0046 : Tree := (.split [o23x5597, o23x5640, o23x4172]
    q23x6f0_part_0042 q23x6f0_part_0043 q23x6f0_part_0044 q23x6f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0048 : Tree := (.leaf [o23x5613])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0051 : Tree := (.split [o23x5597,o23x4218,o23x5614]
    q23x6f0_part_0047 q23x6f0_part_0048 q23x6f0_part_0049 q23x6f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0052 : Tree := (.leaf [o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0053 : Tree := (.leaf [o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0054 : Tree := (.leaf [o23x4329])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0056 : Tree := (.split [o23x5597,o23x4154,o23x5614,o23x5641]
    q23x6f0_part_0052 q23x6f0_part_0053 q23x6f0_part_0054 q23x6f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0057 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0058 : Tree := (.leaf [o23x5614,o23x5602,o23x5589])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0059 : Tree := (.leaf [o23x5597,o23x5614])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0060 : Tree := (.leaf [o23x5602,o23x5589])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0061 : Tree := (.split [o23x4218, o23x5554, o23x5556,
    o23x5557, o23x4075, o23x5595, o23x5559, o23x5582,
   o23x5565, o23x5596, o23x5572, o23x5576, o23x5577, o23x4172, o23x4109] q23x6f0_part_0057
    q23x6f0_part_0058 q23x6f0_part_0059 q23x6f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0062 : Tree := (.split [o23x4016, o23x4083, o23x5580,
    o23x5551, o23x5598, o23x5552, o23x4020, o23x5553,
   o23x4110, o23x4085, o23x4086, o23x5594, o23x4316, o23x5555, o23x4023, o23x5584, o23x5631,
   o23x4025, o23x5593, o23x4088, o23x4111, o23x5560, o23x4029, o23x4031, o23x5603, o23x5585,
   o23x4152, o23x4037, o23x5566, o23x5567, o23x5632, o23x5586, o23x5568, o23x5633, o23x4096,
   o23x5634, o23x4040, o23x5635, o23x4114, o23x5571, o23x5611, o23x5573, o23x5587, o23x4170,
   o23x4076, o23x5591, o23x4071, o23x5636, o23x5637, o23x4054, o23x4108, o23x5638, o23x4080,
   o23x5612, o23x5639] q23x6f0_part_0046 q23x6f0_part_0051 q23x6f0_part_0056 q23x6f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0063 : Tree := (.leaf [o23x5578, o23x5649, o23x5582,
    o23x5566])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0064 : Tree := (.leaf [o23x5566,o23x5617,o23x5606,o23x5587])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0065 : Tree := (.leaf [o23x5563,o23x5566,o23x5587])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0066 : Tree := (.leaf [o23x5566,o23x5617,o23x5587])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0067 : Tree := (.split [o23x5624, o23x4066, o23x5551,
   o23x5647, o23x5553, o23x4025, o23x5560, o23x4038, o23x5648, o23x5574, o23x4053, o23x5575]
    q23x6f0_part_0063 q23x6f0_part_0064 q23x6f0_part_0065 q23x6f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0068 : Tree := (.leaf [o23x5551, o23x5566, o23x4038,
   o23x5568, o23x5606, o23x5574])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0069 : Tree := (.leaf [o23x4083,o23x5618,o23x5651])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0070 : Tree := (.leaf
    [o23x4083,o23x5551,o23x5651,o23x5566,o23x5568])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0071 : Tree := (.leaf
    [o23x5618,o23x4378,o23x5651,o23x4211,o23x5574])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0072 : Tree := (.split [o23x5624, o23x5647, o23x5553,
    o23x5602, o23x5560, o23x5619, o23x5569, o23x5617,
   o23x4040, o23x5587, o23x5650, o23x4231, o23x5575] q23x6f0_part_0068 q23x6f0_part_0069
    q23x6f0_part_0070 q23x6f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0073 : Tree := (.leaf [o23x5579, o23x5647, o23x4111,
   o23x4053])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0074 : Tree := (.leaf
    [o23x5624,o23x5647,o23x5602,o23x5617,o23x4231])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0075 : Tree := (.leaf [o23x4110,o23x5602,o23x5591])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0076 : Tree := (.leaf [o23x5624,o23x5647,o23x5602,o23x5617])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0077 : Tree := (.split [o23x4083, o23x5551, o23x4025,
    o23x5560, o23x5566, o23x4038, o23x5568, o23x4040,
   o23x5606, o23x4208, o23x5587, o23x4076, o23x4054] q23x6f0_part_0073 q23x6f0_part_0074
    q23x6f0_part_0075 q23x6f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0078 : Tree := (.leaf [o23x4066, o23x5551, o23x4378,
    o23x4067, o23x4038])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0079 : Tree := (.leaf [o23x5620,o23x5560])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0080 : Tree := (.leaf
    [o23x4066,o23x5551,o23x5560,o23x5566,o23x4038])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0081 : Tree := (.leaf [o23x5620,o23x4066])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0082 : Tree := (.split [o23x5624, o23x5647, o23x4211,
    o23x4025, o23x5602, o23x5648, o23x5617, o23x5587,
   o23x4845, o23x5574] q23x6f0_part_0078 q23x6f0_part_0079 q23x6f0_part_0080 q23x6f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0083 : Tree := (.split [o23x4016, o23x4218, o23x5580,
    o23x4126, o23x5552, o23x5588, o23x4020, o23x5554,
   o23x4058, o23x4085, o23x4086, o23x5555, o23x4023, o23x5584, o23x5642, o23x5556, o23x5557,
   o23x5581, o23x4060, o23x4075, o23x5558, o23x5559, o23x4028, o23x5643, o23x5561, o23x5589,
   o23x5585, o23x5644, o23x4173, o23x5565, o23x4193, o23x5586, o23x5645, o23x4194, o23x5599,
   o23x5573, o23x4115, o23x5590, o23x4047, o23x4062, o23x5600, o23x4071, o23x4107, o23x5576,
   o23x4198, o23x5577, o23x5592, o23x4172, o23x5646] q23x6f0_part_0067 q23x6f0_part_0072
    q23x6f0_part_0077 q23x6f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0084 : Tree := (.split [o23x3954, o23x3955, o23x3957,
    o23x5529, o23x3958, o23x5530, o23x5531,
    o23x3960, o23x5532, o23x4289, o23x5533, o23x3965, o23x3966, o23x3969, o23x3970, o23x5534,
    o23x3972, o23x5535, o23x5536, o23x5537, o23x5538, o23x3975, o23x5539, o23x3980, o23x3981,
    o23x5540, o23x3983, o23x3984, o23x5541, o23x3987, o23x4319, o23x3991, o23x5542, o23x3992,
    o23x5543, o23x5544, o23x3994, o23x3996, o23x5545, o23x5546, o23x5547, o23x5548, o23x5549,
    o23x4005, o23x4006, o23x4007, o23x4009, o23x4011, o23x5550, o23x4014] q23x6f0_part_0020
    q23x6f0_part_0041 q23x6f0_part_0062 q23x6f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0086 : Tree := (.leaf [o23x5624,o23x4265,o23x4213,o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0087 : Tree := (.leaf [o23x5674,o23x5675])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0088 : Tree := (.leaf [o23x5624,o23x4265,o23x4213,o23x5673])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0089 : Tree := (.split [o23x5598, o23x5584, o23x4174,
    o23x4028, o23x5561, o23x5541, o23x5623, o23x4335, o23x4259,
   o23x4376, o23x4321] q23x6f0_part_0085 q23x6f0_part_0086 q23x6f0_part_0087 q23x6f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0090 : Tree := (.leaf [o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0091 : Tree := (.leaf [o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0092 : Tree := (.leaf [o23x5677])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0093 : Tree := (.leaf [o23x5624])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0094 : Tree := (.split [o23x4271,o23x4314,o23x5584,o23x5676]
    q23x6f0_part_0090 q23x6f0_part_0091 q23x6f0_part_0092 q23x6f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0095 : Tree := (.leaf [o23x5541, o23x4335, o23x5638,
    o23x4376])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0096 : Tree := (.leaf [o23x4213,o23x5678,o23x5679,o23x5680])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0097 : Tree := (.leaf [o23x4213,o23x5560,o23x5679,o23x5638])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0098 : Tree := (.leaf
    [o23x5541,o23x5680,o23x4335,o23x5638,o23x4376])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0099 : Tree := (.split [o23x5598, o23x5584, o23x5631,
    o23x4174, o23x5676, o23x4402, o23x4281, o23x5674,
   o23x5623, o23x5677, o23x4358] q23x6f0_part_0095 q23x6f0_part_0096 q23x6f0_part_0097
    q23x6f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0100 : Tree := (.leaf [o23x5631, o23x4174, o23x5561,
    o23x5674])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0101 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0102 : Tree := (.leaf [o23x5631,o23x4174,o23x5674,o23x5623])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0103 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0104 : Tree := (.split [o23x5624, o23x4265, o23x4075,
    o23x4213, o23x5681, o23x5682, o23x5587, o23x5673,
   o23x4335, o23x4259, o23x4376] q23x6f0_part_0100 q23x6f0_part_0101 q23x6f0_part_0102
    q23x6f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0105 : Tree := (.split [o23x4016, o23x4083, o23x5580,
    o23x4085, o23x5601, o23x5668, o23x4316, o23x5531, o23x3960,
   o23x3965, o23x5619, o23x5669, o23x4034, o23x5670, o23x5671, o23x5672, o23x4252] q23x6f0_part_0089
    q23x6f0_part_0094 q23x6f0_part_0099 q23x6f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0106 : Tree := (.leaf [o23x4016, o23x5624, o23x4316,
   o23x5688, o23x5689])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0110 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0111 : Tree := (.split
    [o23x5624,o23x4295,o23x5690,o23x4526,o23x5625,o23x5677] q23x6f0_part_0107 q23x6f0_part_0108
    q23x6f0_part_0109 q23x6f0_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0112 : Tree := (.leaf [o23x4016])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0113 : Tree := (.leaf [o23x5692])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0114 : Tree := (.leaf [o23x4016])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0115 : Tree := (.leaf [o23x4016])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0116 : Tree := (.split
    [o23x4083,o23x5691,o23x4189,o23x5679,o23x3984,o23x5623,o23x5677] q23x6f0_part_0112
    q23x6f0_part_0113 q23x6f0_part_0114 q23x6f0_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0117 : Tree := (.leaf [o23x4304,o23x5601,o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0118 : Tree := (.leaf [o23x4304,o23x5677])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0119 : Tree := (.leaf [o23x4316,o23x5677])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0120 : Tree := (.leaf [o23x4304,o23x4316])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0121 : Tree := (.split
    [o23x5624,o23x4295,o23x5625,o23x4828,o23x5587] q23x6f0_part_0117 q23x6f0_part_0118
    q23x6f0_part_0119 q23x6f0_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0122 : Tree := (.split [o23x4271, o23x5683, o23x4524,
    o23x4314, o23x3957, o23x4288, o23x4142, o23x5584,
   o23x4274, o23x5684, o23x4402, o23x5685, o23x5669, o23x5686, o23x4034, o23x4559, o23x4810,
   o23x4942, o23x5680, o23x5671, o23x5687, o23x4855] q23x6f0_part_0106 q23x6f0_part_0111
    q23x6f0_part_0116 q23x6f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0123 : Tree := (.leaf [o23x4085])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0124 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0125 : Tree := (.leaf [o23x4351,o23x5694])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0126 : Tree := (.leaf [o23x4085,o23x5684])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0127 : Tree := (.split [o23x5580, o23x4567] q23x6f0_part_0123
    q23x6f0_part_0124 q23x6f0_part_0125 q23x6f0_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0128 : Tree := (.leaf [o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0129 : Tree := (.leaf [o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0131 : Tree := (.leaf [o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0132 : Tree := (.split [o23x4271,o23x5691,o23x4567]
    q23x6f0_part_0128 q23x6f0_part_0129 q23x6f0_part_0130 q23x6f0_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0134 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0135 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0136 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0137 : Tree := (.split
    [o23x5691,o23x4316,o23x5694,o23x4567,o23x5638] q23x6f0_part_0133 q23x6f0_part_0134
    q23x6f0_part_0135 q23x6f0_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0138 : Tree := (.leaf [o23x4271,o23x5688,o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0139 : Tree := (.split [o23x4016, o23x4083, o23x5598,
    o23x4288, o23x5594, o23x5584, o23x4174, o23x3965,
   o23x4189, o23x5676, o23x4402, o23x4213, o23x5560, o23x5678, o23x5685, o23x5679, o23x5669,
   o23x4034, o23x4275, o23x3984, o23x3987, o23x5670, o23x5671, o23x5623, o23x5677, o23x4267,
   o23x4358, o23x5693, o23x4252, o23x4321] q23x6f0_part_0127 q23x6f0_part_0132 q23x6f0_part_0137
    q23x6f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0140 : Tree := (.leaf [o23x4083, o23x5585])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0141 : Tree := (.leaf [o23x4016,o23x4295])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0142 : Tree := (.leaf [o23x4016,o23x4295])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0143 : Tree := (.leaf [o23x4295,o23x5699])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0144 : Tree := (.split [o23x3960, o23x5698, o23x5605,
    o23x5682, o23x4367] q23x6f0_part_0140 q23x6f0_part_0141 q23x6f0_part_0142 q23x6f0_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0145 : Tree := (.leaf [o23x4016])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0146 : Tree := (.leaf [o23x5683])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0147 : Tree := (.leaf [o23x5683])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0148 : Tree := (.leaf [o23x5683])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0149 : Tree := (.split
    [o23x4295,o23x4524,o23x4304,o23x4942,o23x4855,o23x5700] q23x6f0_part_0145 q23x6f0_part_0146
    q23x6f0_part_0147 q23x6f0_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0150 : Tree := (.leaf [o23x4016,o23x4524,o23x5584,o23x3960])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0151 : Tree := (.leaf [o23x4831])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0152 : Tree := (.leaf [o23x4831])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0153 : Tree := (.leaf [o23x4831])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0154 : Tree := (.leaf [o23x4831])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0155 : Tree := (.split
    [o23x4295,o23x4640,o23x5698,o23x5682,o23x5699,o23x4367,o23x5701] q23x6f0_part_0151
    q23x6f0_part_0152 q23x6f0_part_0153 q23x6f0_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0156 : Tree := (.split [o23x4271, o23x5624, o23x4265,
    o23x4314, o23x3957, o23x5601, o23x4142, o23x4316,
   o23x5531, o23x5556, o23x5533, o23x5685, o23x5695, o23x5669, o23x4826, o23x5539, o23x5625,
   o23x4828, o23x4879, o23x4810, o23x5671, o23x5587, o23x5696, o23x5697, o23x5689, o23x4103]
    q23x6f0_part_0144 q23x6f0_part_0149 q23x6f0_part_0150 q23x6f0_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0157 : Tree := (.split [o23x5620, o23x5613, o23x4218,
    o23x4163, o23x5614, o23x5652, o23x4141, o23x5651,
   o23x4129, o23x4117, o23x4220, o23x5653, o23x5654, o23x5532, o23x4131, o23x5655, o23x5656,
   o23x5602, o23x4132, o23x4088, o23x5657, o23x5589, o23x5603, o23x5536, o23x4404, o23x4226,
   o23x5586, o23x4227, o23x4135, o23x4136, o23x5621, o23x4229, o23x5611, o23x5658, o23x4230,
   o23x5659, o23x5660, o23x5661, o23x4233, o23x5662, o23x4234, o23x4832, o23x5663, o23x5664,
   o23x4237, o23x4006, o23x4238, o23x5610, o23x4241, o23x5665, o23x5666, o23x5667] q23x6f0_part_0105
    q23x6f0_part_0122 q23x6f0_part_0139 q23x6f0_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0158 : Tree := (.leaf [o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0159 : Tree := (.leaf [o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0160 : Tree := (.leaf [o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0161 : Tree := (.leaf [o23x5713])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0162 : Tree := (.split [o23x5710, o23x5711, o23x4037,
    o23x4329, o23x5712, o23x3996, o23x5548] q23x6f0_part_0158 q23x6f0_part_0159 q23x6f0_part_0160
    q23x6f0_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0163 : Tree := (.leaf [o23x5620,o23x5714,o23x4117,o23x5601])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0164 : Tree := (.leaf [o23x4313])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0165 : Tree := (.leaf [o23x4313])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0166 : Tree := (.leaf [o23x4313])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0167 : Tree := (.leaf [o23x5620])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0168 : Tree := (.split
    [o23x5710,o23x5714,o23x5715,o23x5716,o23x4329,o23x5717] q23x6f0_part_0164 q23x6f0_part_0165
    q23x6f0_part_0166 q23x6f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0169 : Tree := (.leaf [o23x5710,o23x5712])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0170 : Tree := (.leaf [o23x5620,o23x5613])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0171 : Tree := (.leaf [o23x5620,o23x5710])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0172 : Tree := (.leaf [o23x5613,o23x4028])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0173 : Tree := (.split
    [o23x5601,o23x4173,o23x4037,o23x3996,o23x5548] q23x6f0_part_0169 q23x6f0_part_0170
    q23x6f0_part_0171 q23x6f0_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0174 : Tree := (.split [o23x5597, o23x3955, o23x5551,
    o23x3957, o23x4085, o23x4086, o23x3960, o23x5533, o23x5707,
   o23x5656, o23x5593, o23x4189, o23x4179, o23x4029, o23x5708, o23x5586, o23x5633, o23x4096,
   o23x4357, o23x4100, o23x4071, o23x5636, o23x5549, o23x4006, o23x5709, o23x5638, o23x4884]
    q23x6f0_part_0162 q23x6f0_part_0163 q23x6f0_part_0168 q23x6f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0175 : Tree := (.leaf [o23x5597, o23x5721, o23x4739])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0176 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0177 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0178 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0180 : Tree := (.split [o23x4351,o23x4129,o23x4288,o23x5671]
    q23x6f0_part_0176 q23x6f0_part_0177 q23x6f0_part_0178 q23x6f0_part_0179)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0181 : Tree := (.leaf [o23x5721])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0183 : Tree := (.leaf [o23x5721])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0184 : Tree := (.leaf [o23x5721])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0185 : Tree := (.split [o23x5597,o23x4351,o23x5722]
    q23x6f0_part_0181 q23x6f0_part_0182 q23x6f0_part_0183 q23x6f0_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0186 : Tree := (.leaf [o23x4085,o23x4344])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0187 : Tree := (.leaf [o23x5691,o23x4288])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0188 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0189 : Tree := (.leaf [o23x4085])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0190 : Tree := (.split [o23x4218,o23x5722] q23x6f0_part_0186
    q23x6f0_part_0187 q23x6f0_part_0188 q23x6f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0191 : Tree := (.split [o23x5620, o23x5613, o23x4141,
    o23x4117, o23x5653, o23x5654, o23x5694, o23x4284,
   o23x4189, o23x5616, o23x5676, o23x4402, o23x4213, o23x5560, o23x4029, o23x4915, o23x5679,
   o23x5669, o23x4275, o23x5718, o23x5621, o23x5611, o23x4281, o23x5677, o23x4237, o23x4358,
   o23x4150, o23x5719, o23x5638, o23x5720] q23x6f0_part_0175 q23x6f0_part_0180 q23x6f0_part_0185
    q23x6f0_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0192 : Tree := (.leaf [o23x5715, o23x5656])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0193 : Tree := (.leaf [o23x5656,o23x4358])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0194 : Tree := (.leaf [o23x5715,o23x4358])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0195 : Tree := (.leaf [o23x3960,o23x5715,o23x5656])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0196 : Tree := (.split [o23x5710, o23x3955, o23x4100,
   o23x5549, o23x4006] q23x6f0_part_0192 q23x6f0_part_0193 q23x6f0_part_0194 q23x6f0_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0197 : Tree := (.leaf [o23x5620])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0198 : Tree := (.leaf [o23x5620])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0199 : Tree := (.leaf [o23x4243])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0200 : Tree := (.leaf [o23x5620])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0201 : Tree := (.split
    [o23x5613,o23x4351,o23x4402,o23x5669,o23x4237,o23x4358,o23x5720] q23x6f0_part_0197
    q23x6f0_part_0198 q23x6f0_part_0199 q23x6f0_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0202 : Tree := (.leaf [o23x5715])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0206 : Tree := (.split
    [o23x5710,o23x3955,o23x4724,o23x5725,o23x4100,o23x4358] q23x6f0_part_0202 q23x6f0_part_0203
    q23x6f0_part_0204 q23x6f0_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0207 : Tree := (.leaf
    [o23x5620,o23x3955,o23x4739,o23x5656,o23x4096])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0208 : Tree := (.split [o23x5597, o23x4313, o23x5714,
    o23x5721, o23x4117, o23x4086, o23x5533, o23x5707,
   o23x5593, o23x4125, o23x4189, o23x5616, o23x4029, o23x5679, o23x4344, o23x5716, o23x5723,
   o23x5724, o23x4933, o23x5717, o23x5709, o23x5638] q23x6f0_part_0196 q23x6f0_part_0201
    q23x6f0_part_0206 q23x6f0_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0209 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0210 : Tree := (.leaf [o23x5653,o23x5621,o23x4237,o23x5675])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0211 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0212 : Tree := (.leaf [o23x4129,o23x5653,o23x4091,o23x5675])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0213 : Tree := (.split [o23x3955, o23x5551, o23x5560,
    o23x5536, o23x5541, o23x5615, o23x5542, o23x4100,
   o23x3996, o23x4006, o23x4054] q23x6f0_part_0209 q23x6f0_part_0210 q23x6f0_part_0211
    q23x6f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0214 : Tree := (.leaf [o23x5541, o23x5671, o23x5542,
    o23x4766, o23x4376])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0215 : Tree := (.leaf [o23x4402,o23x4213,o23x5560,o23x5671])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0216 : Tree := (.leaf [o23x4402,o23x5560,o23x4915,o23x4766])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0217 : Tree := (.leaf [o23x5541,o23x5671,o23x5542,o23x4376])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0218 : Tree := (.split [o23x4141, o23x4117, o23x5653,
    o23x5676, o23x5679, o23x5621, o23x5677, o23x4237,
   o23x4358, o23x5675, o23x5693] q23x6f0_part_0214 q23x6f0_part_0215 q23x6f0_part_0216
    q23x6f0_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0219 : Tree := (.leaf [o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0220 : Tree := (.leaf [o23x4358])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0221 : Tree := (.leaf [o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0222 : Tree := (.leaf [o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0223 : Tree := (.split [o23x5597,o23x4117,o23x5707,o23x5676]
    q23x6f0_part_0219 q23x6f0_part_0220 q23x6f0_part_0221 q23x6f0_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0224 : Tree := (.leaf [o23x3955, o23x5551, o23x5560,
    o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0225 : Tree := (.leaf [o23x5674,o23x5675])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0226 : Tree := (.leaf [o23x3955,o23x5551,o23x5560,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0228 : Tree := (.split [o23x4141, o23x4117, o23x5653,
    o23x4028, o23x4091, o23x5621, o23x5541, o23x5615,
   o23x5542, o23x4832, o23x4237, o23x4376] q23x6f0_part_0224 q23x6f0_part_0225 q23x6f0_part_0226
    q23x6f0_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0229 : Tree := (.split [o23x5620, o23x5613, o23x4218,
    o23x4085, o23x5601, o23x5654, o23x5531, o23x3960,
   o23x5656, o23x5593, o23x4189, o23x5616, o23x3969, o23x5611, o23x4238, o23x4150, o23x5638]
    q23x6f0_part_0213 q23x6f0_part_0218 q23x6f0_part_0223 q23x6f0_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0230 : Tree := (.split [o23x4016, o23x4083, o23x5580,
    o23x4154, o23x5598, o23x4163, o23x5614, o23x5553,
   o23x3958, o23x4316, o23x4022, o23x5584, o23x5631, o23x4289, o23x4174, o23x3965, o23x5626,
   o23x4075, o23x4088, o23x4318, o23x3972, o23x5603, o23x4092, o23x5537, o23x5566, o23x5632,
   o23x5702, o23x4901, o23x5634, o23x4312, o23x4040, o23x3981, o23x4136, o23x4121, o23x5658,
   o23x4319, o23x5587, o23x5672, o23x5623, o23x3992, o23x4153, o23x5591, o23x5703, o23x4103,
   o23x5704, o23x5705, o23x4241, o23x4252, o23x5706, o23x4321, o23x5665, o23x4014] q23x6f0_part_0174
    q23x6f0_part_0191 q23x6f0_part_0208 q23x6f0_part_0229)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0231 : Tree := (.leaf [o23x4016, o23x5740])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0232 : Tree := (.leaf
    [o23x5740,o23x4265,o23x4213,o23x4404,o23x5741])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0233 : Tree := (.leaf [o23x4016,o23x4213])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0234 : Tree := (.leaf
    [o23x5740,o23x5552,o23x4265,o23x5741,o23x5742])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0235 : Tree := (.split [o23x3955, o23x4020, o23x5737,
    o23x5738, o23x4092, o23x5739,
   o23x5648, o23x3994, o23x4845, o23x4006] q23x6f0_part_0231 q23x6f0_part_0232 q23x6f0_part_0233
    q23x6f0_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0236 : Tree := (.leaf [o23x3955, o23x4020,
   o23x4092, o23x3994])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0237 : Tree := (.leaf [o23x5640,o23x4092,o23x4135])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0238 : Tree := (.leaf
    [o23x3955,o23x4020,o23x5744,o23x3994,o23x5575])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0239 : Tree := (.leaf [o23x4596,o23x4020,o23x5744,o23x5745])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0240 : Tree := (.split [o23x5613, o23x4265, o23x5737,
    o23x4213, o23x4404, o23x5741, o23x5673, o23x4231,
   o23x5660, o23x4395, o23x4743, o23x4006, o23x5743, o23x5550] q23x6f0_part_0236 q23x6f0_part_0237
    q23x6f0_part_0238 q23x6f0_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0241 : Tree := (.leaf [o23x3954, o23x5552, o23x4289,
   o23x5738, o23x5739])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0242 : Tree := (.leaf
    [o23x5613,o23x4265,o23x4289,o23x4404,o23x4135])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0243 : Tree := (.leaf [o23x5613,o23x3954,o23x4289])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0244 : Tree := (.leaf
    [o23x4265,o23x4404,o23x5741,o23x5739,o23x4395,o23x4743])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0245 : Tree := (.split [o23x3955, o23x4020, o23x4131,
    o23x3969, o23x4213, o23x4092, o23x5681, o23x4231,
   o23x5660, o23x3994, o23x4387, o23x5575, o23x4006] q23x6f0_part_0241 q23x6f0_part_0242
    q23x6f0_part_0243 q23x6f0_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0246 : Tree := (.leaf [o23x4404, o23x3994, o23x4006])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0247 : Tree := (.leaf [o23x4404,o23x4521,o23x4006])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0248 : Tree := (.leaf [o23x4404,o23x3994,o23x4743,o23x4006])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0249 : Tree := (.leaf [o23x4409,o23x4520,o23x4648,o23x4404])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0250 : Tree := (.split [o23x5740, o23x3955, o23x4265,
    o23x4020, o23x5737, o23x4213, o23x5741, o23x5739,
   o23x5745, o23x4231, o23x4845] q23x6f0_part_0246 q23x6f0_part_0247 q23x6f0_part_0248
    q23x6f0_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0251 : Tree := (.split [o23x5620, o23x4218,
   o23x5580, o23x4126, o23x5647, o23x4378, o23x5588, o23x4128, o23x4058, o23x4117, o23x4086,
   o23x5555, o23x4203, o23x5642, o23x5531, o23x5556, o23x4680, o23x5729, o23x4060, o23x4639,
   o23x4028, o23x3970, o23x3972, o23x4091, o23x4815, o23x5585, o23x5536, o23x4094, o23x4381,
   o23x5538, o23x5605, o23x5539, o23x5645, o23x5730, o23x5731, o23x4115, o23x5732, o23x5733,
   o23x3991, o23x4909, o23x5734, o23x5600, o23x4103, o23x4007, o23x5576, o23x4009, o23x4814,
   o23x5735, o23x5736] q23x6f0_part_0235 q23x6f0_part_0240 q23x6f0_part_0245 q23x6f0_part_0250)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0252 : Tree := (.leaf [o23x3972, o23x4092])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0253 : Tree := (.leaf [o23x4271,o23x4163])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0254 : Tree := (.leaf [o23x4163,o23x3972,o23x4092])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0255 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0256 : Tree := (.split [o23x5580, o23x4128, o23x4086,
    o23x4680, o23x4648, o23x4815,
   o23x4804, o23x5536, o23x4381, o23x5731, o23x4115, o23x5733, o23x5752, o23x4655, o23x4270]
    q23x6f0_part_0252 q23x6f0_part_0253 q23x6f0_part_0254 q23x6f0_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0257 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0258 : Tree := (.leaf [o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0259 : Tree := (.leaf [o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0260 : Tree := (.leaf [o23x5700])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0261 : Tree := (.split [o23x4271,o23x4163,o23x5652,o23x4494]
    q23x6f0_part_0257 q23x6f0_part_0258 q23x6f0_part_0259 q23x6f0_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0263 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0264 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0266 : Tree := (.split [o23x4271,o23x5580,o23x4163]
    q23x6f0_part_0262 q23x6f0_part_0263 q23x6f0_part_0264 q23x6f0_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0267 : Tree := (.leaf [o23x5580])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0268 : Tree := (.leaf [o23x5652])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0269 : Tree := (.leaf [o23x5580])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0270 : Tree := (.leaf [o23x5580])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0271 : Tree := (.split [o23x4271,o23x4110,o23x5733]
    q23x6f0_part_0267 q23x6f0_part_0268 q23x6f0_part_0269 q23x6f0_part_0270)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0272 : Tree := (.split [o23x5620, o23x5613, o23x4218,
    o23x5647, o23x4378, o23x4265, o23x4141, o23x5737,
   o23x4129, o23x4117, o23x4142, o23x5531, o23x5556, o23x4131, o23x5640, o23x5729, o23x5656,
   o23x4060, o23x4284, o23x4088, o23x4028, o23x4213, o23x5744, o23x5746, o23x5685, o23x5603,
   o23x4404, o23x5698, o23x5747, o23x5539, o23x4135, o23x4879, o23x5622, o23x5671, o23x4939,
   o23x5673, o23x5748, o23x5701, o23x5629, o23x5749, o23x5660, o23x5689, o23x4234, o23x4278,
   o23x4395, o23x4103, o23x4397, o23x4832, o23x5750, o23x4006, o23x4814, o23x4252, o23x4872,
   o23x5751, o23x5550] q23x6f0_part_0256 q23x6f0_part_0261 q23x6f0_part_0266 q23x6f0_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0273 : Tree := (.leaf [o23x3954, o23x3955, o23x4378,
    o23x5631, o23x5733, o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0274 : Tree := (.leaf
    [o23x5620,o23x4378,o23x4265,o23x4141,o23x5668,o23x4680,o23x5630,o23x4397,o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0275 : Tree := (.leaf [o23x3954, o23x3955, o23x4141,
    o23x5668, o23x5631, o23x5630, o23x4100, o23x4108,
   o23x4080, o23x4139])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0276 : Tree := (.leaf
    [o23x5620,o23x3955,o23x4378,o23x4265,o23x4141,o23x4680,o23x5733])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0277 : Tree := (.split [o23x4083, o23x5647, o23x4128,
    o23x5753, o23x5555, o23x5530, o23x4060, o23x3969,
   o23x4213, o23x4815, o23x5562, o23x4034, o23x5627, o23x5698, o23x4405, o23x4077, o23x5754,
   o23x5731, o23x4115, o23x5673, o23x3994, o23x5575, o23x4007, o23x4009, o23x4814] q23x6f0_part_0273
    q23x6f0_part_0274 q23x6f0_part_0275 q23x6f0_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0278 : Tree := (.leaf [o23x5647, o23x4128, o23x5753,
    o23x5731, o23x5750])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0279 : Tree := (.leaf [o23x5647,o23x4815,o23x5750,o23x5667])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0280 : Tree := (.leaf [o23x4128,o23x4815,o23x5667])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0281 : Tree := (.leaf
    [o23x5647,o23x4128,o23x5753,o23x5731,o23x5750,o23x5667])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0282 : Tree := (.split [o23x5620, o23x4083, o23x4163,
    o23x4378, o23x5614, o23x4265, o23x4141, o23x4220,
   o23x5668, o23x5631, o23x4213, o23x5744, o23x4034, o23x5698, o23x4115, o23x5673, o23x4397,
   o23x4259, o23x4252] q23x6f0_part_0278 q23x6f0_part_0279 q23x6f0_part_0280 q23x6f0_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0283 : Tree := (.leaf [o23x3955, o23x5530, o23x5627,
    o23x4100, o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0284 : Tree := (.leaf
    [o23x4016,o23x4265,o23x5673,o23x4237,o23x4252])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0285 : Tree := (.leaf
    [o23x4016,o23x5623,o23x4237,o23x4108,o23x4252,o23x4321])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0286 : Tree := (.leaf
    [o23x5647,o23x4265,o23x5642,o23x5731,o23x5673,o23x4397,o23x5755])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0287 : Tree := (.split [o23x5620, o23x3954, o23x4083,
    o23x4163, o23x5614, o23x4141, o23x4128, o23x5668,
   o23x5631, o23x3969, o23x4034, o23x4115, o23x5630, o23x5576, o23x4009, o23x5665] q23x6f0_part_0283
    q23x6f0_part_0284 q23x6f0_part_0285 q23x6f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0288 : Tree := (.leaf [o23x5588, o23x5555, o23x4034,
    o23x5754, o23x5733,
   o23x3994, o23x5575])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0289 : Tree := (.leaf
    [o23x4083,o23x4163,o23x4142,o23x4034,o23x4252])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0290 : Tree := (.leaf
    [o23x4083,o23x4163,o23x4142,o23x4034,o23x4259])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0291 : Tree := (.leaf
    [o23x4142,o23x5555,o23x5733,o23x5749,o23x4252])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0292 : Tree := (.split [o23x5620, o23x5647, o23x4378,
    o23x4265, o23x4141, o23x4128, o23x5753, o23x5642,
   o23x4680, o23x5640, o23x4213, o23x5744, o23x4815, o23x5698, o23x5731, o23x4115, o23x5673,
   o23x4397, o23x5750, o23x4007] q23x6f0_part_0288 q23x6f0_part_0289 q23x6f0_part_0290
    q23x6f0_part_0291)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0293 : Tree := (.split [o23x5613, o23x4218, o23x5580,
    o23x4117, o23x4086, o23x5531, o23x3960, o23x5556,
   o23x4131, o23x5729, o23x5602, o23x4118, o23x4088, o23x4028, o23x5534, o23x5561, o23x3972,
   o23x5535, o23x4091, o23x5603, o23x5585, o23x4092, o23x5536, o23x4094, o23x4404, o23x5605,
   o23x4173, o23x3975, o23x5628, o23x5586, o23x5539, o23x5681, o23x4135, o23x5625, o23x5730,
   o23x5622, o23x4255, o23x4319, o23x3991, o23x4231, o23x4258, o23x5752, o23x5629, o23x5660,
   o23x5689, o23x4387, o23x4395, o23x4103, o23x4743, o23x4006, o23x4270, o23x4011, o23x5550]
    q23x6f0_part_0277 q23x6f0_part_0282 q23x6f0_part_0287 q23x6f0_part_0292)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0294 : Tree := (.leaf [o23x3972, o23x5761, o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0296 : Tree := (.leaf [o23x3972,o23x3991,o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0297 : Tree := (.leaf [o23x5761,o23x5762])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0298 : Tree := (.split [o23x4409, o23x4218, o23x4596,
    o23x5588, o23x4117, o23x5555, o23x4203, o23x4028, o23x4648,
   o23x5539, o23x5645, o23x4009] q23x6f0_part_0294 q23x6f0_part_0295 q23x6f0_part_0296
    q23x6f0_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0299 : Tree := (.leaf [o23x4409, o23x4218,
   o23x4596, o23x5588, o23x5555, o23x5765, o23x5539])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0300 : Tree := (.leaf [o23x4409,o23x4271,o23x4141,o23x5766])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0301 : Tree := (.leaf [o23x4409,o23x4271,o23x4218])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0302 : Tree := (.leaf [o23x4409,o23x4271,o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0303 : Tree := (.split [o23x5613, o23x4117, o23x4203,
    o23x5640, o23x4284, o23x4648, o23x5763, o23x5744,
   o23x4804, o23x5764, o23x4413, o23x4006, o23x5735, o23x5550] q23x6f0_part_0299 q23x6f0_part_0300
    q23x6f0_part_0301 q23x6f0_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0304 : Tree := (.leaf [o23x4596, o23x4126, o23x3972,
    o23x3991, o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0305 : Tree := (.leaf [o23x4142,o23x3991])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0306 : Tree := (.leaf
    [o23x4126,o23x3972,o23x4135,o23x3991,o23x4007])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0307 : Tree := (.leaf [o23x4409,o23x4596])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0308 : Tree := (.split [o23x5613, o23x4218, o23x5588,
    o23x4117, o23x5555, o23x4203, o23x5642, o23x5640,
   o23x4028, o23x4648, o23x5744, o23x5536, o23x5539, o23x4630, o23x4006, o23x5550] q23x6f0_part_0304
    q23x6f0_part_0305 q23x6f0_part_0306 q23x6f0_part_0307)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0309 : Tree := (.leaf [o23x5761, o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0310 : Tree := (.leaf [o23x5765,o23x5768,o23x5769,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0311 : Tree := (.leaf [o23x5539,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0312 : Tree := (.leaf [o23x5765,o23x5768,o23x5769,o23x4662])
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0313 : Tree := (.split [o23x4409, o23x5613, o23x4218,
    o23x4596, o23x5588, o23x5555, o23x4203, o23x4648,
   o23x5744, o23x5767, o23x5762] q23x6f0_part_0309 q23x6f0_part_0310 q23x6f0_part_0311
    q23x6f0_part_0312)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0314 : Tree := (.split [o23x5620, o23x5580, o23x5647,
    o23x4378, o23x4265, o23x4128, o23x5737, o23x5753,
   o23x4086, o23x5531, o23x4680, o23x4131, o23x5729, o23x4060, o23x4118, o23x5756, o23x4213,
   o23x5746, o23x5685, o23x4091, o23x4815, o23x5585, o23x4094, o23x4381, o23x4404, o23x5698,
   o23x5741, o23x4840, o23x4521, o23x5757, o23x4626, o23x5739, o23x5570, o23x5745, o23x5730,
   o23x5731, o23x4115, o23x5733, o23x5673, o23x4231, o23x5752, o23x5660, o23x4196, o23x5758,
   o23x5689, o23x4387, o23x4395, o23x4655, o23x4814, o23x5743, o23x5759, o23x5760] q23x6f0_part_0298
    q23x6f0_part_0303 q23x6f0_part_0308 q23x6f0_part_0313)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0315 : Tree := (.split [o23x5624, o23x5618, o23x5651,
    o23x3957, o23x3958, o23x4085, o23x5601, o23x5726,
   o23x5654, o23x5532, o23x5533, o23x4140, o23x4143, o23x4075, o23x4132, o23x5643, o23x4089,
   o23x5619, o23x4090, o23x5589, o23x5604, o23x4193, o23x4362, o23x4363, o23x5682, o23x5617,
   o23x4365, o23x4828, o23x4367, o23x4368, o23x5599, o23x5590, o23x5587, o23x5650, o23x5659,
   o23x4076, o23x5607, o23x5727, o23x4071, o23x5663, o23x4372, o23x4335, o23x5664, o23x5719,
   o23x5592, o23x5610, o23x4376, o23x5720, o23x5728, o23x4377] q23x6f0_part_0251 q23x6f0_part_0272
    q23x6f0_part_0293 q23x6f0_part_0314)
/-- Generated certificate helper. -/
noncomputable def q23x6f0_part_0316 : Tree := (.split [] q23x6f0_part_0084 q23x6f0_part_0157
    q23x6f0_part_0230 q23x6f0_part_0315)

/-- Generated certificate tree. -/
noncomputable def q23x6f0 : Tree := q23x6f0_part_0316
theorem okq23x6f0 : (covered 23 dirs23 (3, 0, 1) (1, 0, 0) (0, 1, 1) q23x6f0 |||
  (sunMask% [
      "4z178/2004008z186/5z359/8100000004z22/6004z35/48z237/4z88/21z274/4z87/1z339/8z",
      "11/2z92/4z23/8z11/4z134/4z32/8z28/18004z35/4004z32/200c01z229/40100000c0000008",
      "01z28/1z13/1z231/1000000002000000001z334/1z125/14z31/8z116/210000008z58/100104",
      "094000004z14/4z317/210420000001z14/1z62/180001001z100/5z19/800000001102z20/320",
      "0080000110000040448002400100000000408800000004z12/4z165/402z40/480000000002120",
      "500000004084z16/40a000000008000000000c0108z22/21z19/8020000011z18/240000000004",
      "8z35/840000001z23/48z35/940000005z22/82z13/80080889000000004020000000548000000",
      "120200844807200000090064z14/40190000000081c8000024z12/2248z11/1821450210000004",
      "14a20a51z17/1288000000008804z49/2z19/8z70/4202200000084904z14/1251z15/84400000",
      "5100000804z183/4z56/21000000001008z12/1z33/9z26/8z279/100002z247/42z10/1z163/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
