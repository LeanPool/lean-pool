/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x5f4` for the tripleq29x5face4 case. -/
noncomputable def q29x5f4_part_0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0003 : Tree := (.leaf [o29x6808])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0004 : Tree := (.leaf [o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0005 : Tree := (.leaf [o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0006 : Tree := (.split [o29x3977, o29x6590, o29x6592,
   o29x6593, o29x6258, o29x6807, o29x6600, o29x4399, o29x4401] q29x5f4_part_0002 q29x5f4_part_0003
    q29x5f4_part_0004 q29x5f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0007 : Tree := (.leaf [o29x3977, o29x6590, o29x3726,
    o29x6808, o29x6600, o29x6667, o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0008 : Tree := (.leaf [o29x6256, o29x4010, o29x6755,
    o29x3726, o29x6808, o29x6811, o29x6325, o29x3747,
   o29x6588, o29x6812])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0009 : Tree := (.leaf [o29x6590, o29x4085, o29x6676,
    o29x6426, o29x4010, o29x6509, o29x6600, o29x6325,
   o29x4888, o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0010 : Tree := (.leaf [o29x4085, o29x6560, o29x6256,
    o29x6426, o29x4010, o29x6736, o29x6509, o29x6808,
   o29x6811, o29x6600, o29x6325, o29x6813, o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0011 : Tree := (.split [o29x3813, o29x6626, o29x6285,
    o29x6592, o29x4602, o29x6340, o29x6258, o29x3886,
   o29x4353, o29x4431, o29x6621, o29x6809, o29x6350, o29x4802, o29x6555, o29x4803, o29x4027,
   o29x6388, o29x6810, o29x6295, o29x4806, o29x3871, o29x6241, o29x6587, o29x4827] q29x5f4_part_0007
    q29x5f4_part_0008 q29x5f4_part_0009 q29x5f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0012 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0013 : Tree := (.leaf [o29x4010,o29x4802,o29x4803])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0014 : Tree := (.leaf [o29x4273,o29x4010,o29x6644,o29x4325])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0015 : Tree := (.leaf
    [o29x6334,o29x4010,o29x6644,o29x4325,o29x4802])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0016 : Tree := (.split [o29x6332, o29x4018, o29x4501,
    o29x6590, o29x4085, o29x4201, o29x6691, o29x6593,
   o29x4370, o29x4896] q29x5f4_part_0012 q29x5f4_part_0013 q29x5f4_part_0014 q29x5f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0017 : Tree := (.leaf [o29x4018, o29x6592, o29x4010,
    o29x4803, o29x6295, o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0018 : Tree := (.leaf
    [o29x6536,o29x3813,o29x6285,o29x6592,o29x6304,o29x6295,o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0019 : Tree := (.leaf [o29x6332,o29x4199,o29x4018,o29x4325])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0020 : Tree := (.leaf [o29x6332,o29x4199,o29x4018,o29x4325])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0021 : Tree := (.split [o29x6590, o29x4085, o29x6560,
    o29x6340, o29x6691, o29x6807, o29x6426, o29x4353,
   o29x6509, o29x4802, o29x6572, o29x6555, o29x6600, o29x6325, o29x6388, o29x4806, o29x6587]
    q29x5f4_part_0017 q29x5f4_part_0018 q29x5f4_part_0019 q29x5f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0022 : Tree := (.split [o29x4402, o29x6335, o29x6775,
    o29x6591, o29x3981, o29x4362, o29x3771, o29x4605,
   o29x6307, o29x6615, o29x6540, o29x6308, o29x4368, o29x4503, o29x4369, o29x4101, o29x6594,
   o29x6758, o29x3989, o29x4787, o29x4483, o29x6660, o29x4715, o29x6506, o29x4379, o29x6663,
   o29x6599, o29x6805, o29x6630, o29x6623, o29x6664, o29x4558, o29x4478, o29x4792, o29x4793,
   o29x6564, o29x4563, o29x4564, o29x6324, o29x4795, o29x4608, o29x6806, o29x6698, o29x6699,
   o29x6790, o29x6385, o29x6548, o29x4798, o29x6425] q29x5f4_part_0006 q29x5f4_part_0011
    q29x5f4_part_0016 q29x5f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0023 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0024 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0025 : Tree := (.leaf [o29x4085, o29x6560, o29x3981,
    o29x6258, o29x6426, o29x6509, o29x6809, o29x6600,
   o29x4563, o29x6325, o29x4798, o29x6813])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0026 : Tree := (.leaf [o29x3760, o29x4085, o29x6560,
    o29x4289, o29x6755, o29x6809, o29x6600, o29x4830,
   o29x4707, o29x6813])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0027 : Tree := (.split [o29x3813, o29x4402, o29x6335,
    o29x6591, o29x6626,
   o29x3979, o29x6592, o29x6256, o29x3771, o29x6308, o29x4101, o29x6594, o29x6272, o29x3886,
   o29x3726, o29x4647, o29x6621, o29x6215, o29x4507, o29x6808, o29x6811, o29x4558, o29x4803,
   o29x4564, o29x6806, o29x6698, o29x6385, o29x6295, o29x3751] q29x5f4_part_0023 q29x5f4_part_0024
    q29x5f4_part_0025 q29x5f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0028 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0029 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0030 : Tree := (.leaf
    [o29x6560,o29x6592,o29x4844,o29x6811,o29x4076])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0031 : Tree := (.leaf [o29x6560,o29x4844,o29x6769,o29x4076])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0032 : Tree := (.split [o29x3760, o29x3709, o29x4289,
    o29x6252, o29x3813, o29x6626, o29x6234, o29x3713,
   o29x6256, o29x3771, o29x6308, o29x6526, o29x6755, o29x3726, o29x4647, o29x6600, o29x4564,
   o29x6814, o29x6806, o29x4830, o29x6815, o29x6766] q29x5f4_part_0028 q29x5f4_part_0029
    q29x5f4_part_0030 q29x5f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0033 : Tree := (.leaf [o29x3813, o29x6626, o29x6256,
    o29x6307, o29x4368, o29x6808,
   o29x4558, o29x4563, o29x4798])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0034 : Tree := (.leaf [o29x3760,o29x6626,o29x6256,o29x6742])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0035 : Tree := (.leaf
    [o29x6307,o29x4325,o29x4697,o29x6532,o29x4488,o29x4563,o29x6479])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0036 : Tree := (.leaf
    [o29x3760,o29x4275,o29x6626,o29x6300,o29x6256,o29x6532,o29x6327,o29x6742])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0037 : Tree := (.split [o29x4085, o29x6560, o29x4289,
    o29x6335, o29x6304, o29x6691, o29x3771, o29x6308,
   o29x6807, o29x4101, o29x6426, o29x6594, o29x3989, o29x6660, o29x6509, o29x4507, o29x4355,
   o29x6600, o29x6664, o29x4849, o29x4564, o29x6806, o29x6698, o29x6385, o29x6295, o29x4228,
   o29x4684, o29x6813] q29x5f4_part_0033 q29x5f4_part_0034 q29x5f4_part_0035 q29x5f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0038 : Tree := (.leaf [o29x4837, o29x6664, o29x6806,
    o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0039 : Tree := (.leaf
    [o29x6283,o29x6234,o29x6752,o29x6755,o29x6814,o29x6806])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0040 : Tree := (.leaf
    [o29x4085,o29x6459,o29x6752,o29x6664,o29x6327,o29x6806,o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0041 : Tree := (.leaf
    [o29x6283,o29x6234,o29x6459,o29x6752,o29x6327,o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0042 : Tree := (.split [o29x3760, o29x3709, o29x6560,
    o29x4289, o29x3813, o29x6335, o29x6248, o29x3979,
   o29x6304, o29x6256, o29x4844, o29x6615, o29x6308, o29x4647, o29x4355, o29x6600, o29x4564,
   o29x6742, o29x6816, o29x6766] q29x5f4_part_0038 q29x5f4_part_0039 q29x5f4_part_0040
    q29x5f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0043 : Tree := (.split [o29x6775, o29x6544, o29x6285,
    o29x4344, o29x6391, o29x4602, o29x6340, o29x4819,
   o29x4605, o29x6776, o29x6540, o29x4503, o29x4369, o29x4740, o29x4714, o29x6758, o29x6736,
   o29x3948, o29x4787, o29x4353, o29x4431, o29x4715, o29x6506, o29x6350, o29x6663, o29x4802,
   o29x6805, o29x6630, o29x6555, o29x4478, o29x4608, o29x6388, o29x4806, o29x4330, o29x6587,
   o29x6425, o29x4533, o29x4827] q29x5f4_part_0027 q29x5f4_part_0032 q29x5f4_part_0037
    q29x5f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0044 : Tree := (.split [o29x6551, o29x3812, o29x3814,
    o29x4343, o29x6337, o29x4403, o29x4426,
    o29x6793, o29x6286, o29x6342, o29x6616, o29x4346, o29x6659, o29x6561, o29x6777, o29x4713,
    o29x6656, o29x4768, o29x3783, o29x6313, o29x6794, o29x4770, o29x6795, o29x6796, o29x4374,
    o29x6214, o29x6647, o29x4574, o29x6797, o29x4575, o29x6798, o29x3996, o29x3790, o29x6799,
    o29x6602, o29x6800, o29x6345, o29x6702, o29x4779, o29x6801, o29x4780, o29x4745, o29x6387,
    o29x4782, o29x4609, o29x6781, o29x6802, o29x6803, o29x3865, o29x4784, o29x4785, o29x4786,
    o29x4395, o29x4556, o29x6534, o29x4846, o29x6804, o29x6651, o29x6652, o29x4847]
    q29x5f4_part_0000 q29x5f4_part_0001 q29x5f4_part_0022 q29x5f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0045 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0046 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0047 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0048 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0049 : Tree := (.leaf [o29x3766, o29x6208,
   o29x6755, o29x6800, o29x4564, o29x6806, o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0050 : Tree := (.leaf [o29x3766, o29x4297, o29x6208,
    o29x4639, o29x6755, o29x3726, o29x4720, o29x6800,
   o29x6806, o29x4256])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0051 : Tree := (.leaf
    [o29x4297,o29x6459,o29x6532,o29x4720,o29x6800,o29x4849,o29x4256,o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0052 : Tree := (.leaf
    [o29x3766,o29x4297,o29x6459,o29x4211,o29x6755,o29x4720,o29x4849,o29x4256,o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0053 : Tree := (.split [o29x6283, o29x3813, o29x6337,
    o29x3713, o29x6340, o29x6570, o29x6342, o29x6752,
   o29x3783, o29x4345, o29x4695, o29x6327, o29x6801, o29x6651] q29x5f4_part_0049 q29x5f4_part_0050
    q29x5f4_part_0051 q29x5f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0054 : Tree := (.leaf [o29x3813, o29x4639,
   o29x3783, o29x3726, o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0055 : Tree := (.leaf [o29x3813,o29x4639,o29x6356,o29x3726])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0056 : Tree := (.leaf [o29x3813,o29x4277,o29x6395,o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0057 : Tree := (.leaf [o29x4639,o29x4211,o29x6395,o29x6499])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0058 : Tree := (.split [o29x6283, o29x3828, o29x3766,
    o29x3713, o29x4297, o29x6208, o29x6340, o29x6540,
   o29x6752, o29x6755, o29x4345, o29x6290, o29x6823, o29x4256] q29x5f4_part_0054 q29x5f4_part_0055
    q29x5f4_part_0056 q29x5f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0059 : Tree := (.split [o29x6551, o29x3812, o29x6536,
    o29x6560, o29x4289, o29x6252, o29x6248, o29x6775,
   o29x6234, o29x4344, o29x4602, o29x4614, o29x4844, o29x6659, o29x6343, o29x4431, o29x6805,
   o29x3996, o29x6600, o29x6821, o29x4478, o29x4745, o29x4264, o29x6781, o29x4807, o29x4652,
   o29x6822] q29x5f4_part_0047 q29x5f4_part_0048 q29x5f4_part_0053 q29x5f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0060 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0061 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0062 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0063 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0064 : Tree := (.leaf [o29x4211,o29x6361,o29x6822])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0065 : Tree := (.leaf [o29x4211,o29x6361,o29x4185])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0066 : Tree := (.split [o29x3766, o29x4602, o29x6356,
    o29x6570, o29x4697, o29x6805, o29x6600, o29x6821,
   o29x4745, o29x6499, o29x4807] q29x5f4_part_0062 q29x5f4_part_0063 q29x5f4_part_0064
    q29x5f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0067 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0068 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0069 : Tree := (.leaf [o29x6372,o29x4211,o29x6805,o29x6600])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0070 : Tree := (.leaf [o29x6566,o29x6372,o29x4211,o29x6600])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0071 : Tree := (.split [o29x6299, o29x3766, o29x6356,
    o29x4697, o29x6361, o29x6821, o29x6429, o29x4745,
   o29x4185, o29x6499, o29x6824] q29x5f4_part_0067 q29x5f4_part_0068 q29x5f4_part_0069
    q29x5f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0072 : Tree := (.split [o29x6551, o29x6283, o29x3828,
    o29x6536, o29x6560, o29x6379, o29x3761, o29x4402,
   o29x6248, o29x6775, o29x6234, o29x3713, o29x4297, o29x6208, o29x4614, o29x4639, o29x6433,
   o29x4844, o29x6752, o29x6343, o29x4714, o29x6755, o29x4345, o29x6290, o29x4355, o29x3996,
   o29x4720] q29x5f4_part_0060 q29x5f4_part_0061 q29x5f4_part_0066 q29x5f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0073 : Tree := (.split [o29x3760, o29x3709, o29x6658,
    o29x6285, o29x3979, o29x6391, o29x6400, o29x6817,
   o29x6701, o29x6256, o29x3838, o29x6286, o29x4819, o29x4605, o29x6776, o29x6615, o29x6526,
   o29x3781, o29x3948, o29x6528, o29x4353, o29x4770, o29x6542, o29x4647, o29x4483, o29x6628,
   o29x4414, o29x4453, o29x4837, o29x4484, o29x6555, o29x4722, o29x4822, o29x6738, o29x6818,
   o29x6702, o29x6589, o29x3856, o29x6769, o29x6810, o29x6742, o29x6819, o29x4830, o29x4729,
   o29x6652, o29x4842, o29x6820, o29x4827, o29x6766] q29x5f4_part_0045 q29x5f4_part_0046
    q29x5f4_part_0059 q29x5f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0075 : Tree := (.leaf [o29x4410])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0076 : Tree := (.leaf [o29x6484,o29x4410])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0077 : Tree := (.leaf [o29x6297,o29x4410])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0078 : Tree := (.split [o29x4018,
   o29x6590, o29x6591, o29x3814, o29x4042, o29x6615, o29x4368, o29x6660, o29x4384, o29x6702]
    q29x5f4_part_0074 q29x5f4_part_0075 q29x5f4_part_0076 q29x5f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0079 : Tree := (.leaf [o29x6551, o29x6660, o29x4802])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0080 : Tree := (.leaf [o29x6551,o29x6379,o29x6660,o29x4802])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0081 : Tree := (.leaf [o29x6297,o29x6379,o29x4368])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0082 : Tree := (.leaf [o29x6551,o29x6297,o29x6333,o29x4802])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0083 : Tree := (.split [o29x4018, o29x6590, o29x6775,
    o29x3814, o29x6615, o29x4410, o29x4384, o29x6702] q29x5f4_part_0079 q29x5f4_part_0080
    q29x5f4_part_0081 q29x5f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0084 : Tree := (.leaf [o29x4384,o29x6702])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0085 : Tree := (.leaf [o29x4098,o29x4384,o29x6702])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0086 : Tree := (.leaf [o29x4098])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0087 : Tree := (.leaf [o29x6333])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0088 : Tree := (.split
    [o29x6297,o29x4327,o29x4018,o29x6590,o29x6615,o29x4368] q29x5f4_part_0084 q29x5f4_part_0085
    q29x5f4_part_0086 q29x5f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0089 : Tree := (.leaf [o29x4018,
   o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0090 : Tree := (.leaf [o29x4275,o29x6833])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0091 : Tree := (.leaf [o29x4018,o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0092 : Tree := (.leaf [o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0093 : Tree := (.split [o29x6297, o29x4327, o29x6333,
    o29x6379, o29x6775, o29x6659, o29x4119] q29x5f4_part_0089 q29x5f4_part_0090 q29x5f4_part_0091
    q29x5f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0094 : Tree := (.split [o29x6332, o29x4199, o29x3812,
    o29x6334,
   o29x6335, o29x3981, o29x6338, o29x4348, o29x6701, o29x6303, o29x6341, o29x6307, o29x4366,
   o29x6342, o29x6394, o29x6616, o29x6540, o29x4503, o29x6488, o29x4101, o29x6641, o29x4451,
   o29x3989, o29x4490, o29x6644, o29x6791, o29x6647, o29x4715, o29x6506, o29x6663, o29x6572,
   o29x6830, o29x4921, o29x6344, o29x4417, o29x4789, o29x6345, o29x4563, o29x6479, o29x4929,
   o29x4608, o29x6831, o29x4780, o29x4745, o29x6832, o29x6694, o29x4394] q29x5f4_part_0078
    q29x5f4_part_0083 q29x5f4_part_0088 q29x5f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0095 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0096 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0097 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0098 : Tree := (.leaf [o29x6332])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0099 : Tree := (.split [o29x6551, o29x4199, o29x6297,
    o29x6793,
   o29x6663, o29x6798, o29x4469, o29x4563, o29x6702, o29x4846] q29x5f4_part_0095 q29x5f4_part_0096
    q29x5f4_part_0097 q29x5f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0100 : Tree := (.leaf [o29x6297, o29x4085, o29x6656])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0101 : Tree := (.leaf
    [o29x3709,o29x3813,o29x6256,o29x6570,o29x6793,o29x3781,o29x4345,o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0102 : Tree := (.leaf [o29x6332,o29x4199,o29x6297])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0103 : Tree := (.leaf [o29x4199,o29x4490,o29x6518])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0104 : Tree := (.split [o29x6551, o29x6283, o29x6285,
    o29x3979, o29x4844, o29x3838, o29x6286, o29x4819,
   o29x6647, o29x6663, o29x6798, o29x4469, o29x4773, o29x6835, o29x6836, o29x4395, o29x4827]
    q29x5f4_part_0100 q29x5f4_part_0101 q29x5f4_part_0102 q29x5f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0105 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0106 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0107 : Tree := (.leaf [o29x6460,o29x6833,o29x4563])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0108 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0109 : Tree := (.split [o29x6332, o29x4199, o29x6297,
    o29x6353, o29x4553, o29x4503, o29x6488, o29x4101,
   o29x6345, o29x6479, o29x4929] q29x5f4_part_0105 q29x5f4_part_0106 q29x5f4_part_0107
    q29x5f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0110 : Tree := (.leaf [o29x6551,o29x6332,o29x4199,o29x6297])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0111 : Tree := (.split [o29x4327, o29x4275, o29x6333,
    o29x3812, o29x6536, o29x4289, o29x6775, o29x6471,
   o29x4331, o29x6459, o29x6342, o29x6394, o29x6540, o29x6752, o29x6659, o29x4410, o29x6343,
   o29x6313, o29x6794, o29x4715, o29x4697, o29x6506, o29x6555, o29x6664, o29x4478, o29x6624,
   o29x6317, o29x6834, o29x6344, o29x4748, o29x6327, o29x4745, o29x6781, o29x4330, o29x4857,
   o29x4756, o29x6652, o29x6820, o29x6751] q29x5f4_part_0099 q29x5f4_part_0104 q29x5f4_part_0109
    q29x5f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0112 : Tree := (.leaf [o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0113 : Tree := (.leaf [o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0114 : Tree := (.leaf [o29x4138])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0115 : Tree := (.leaf [o29x4275])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0116 : Tree := (.split [o29x4018, o29x3812, o29x4348,
    o29x6310, o29x4563] q29x5f4_part_0112 q29x5f4_part_0113 q29x5f4_part_0114 q29x5f4_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0117 : Tree := (.leaf [o29x4018])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0121 : Tree := (.split [o29x4275, o29x3812, o29x6353,
    o29x4348, o29x4503, o29x6460, o29x4563, o29x4929,
   o29x4745] q29x5f4_part_0117 q29x5f4_part_0118 q29x5f4_part_0119 q29x5f4_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0122 : Tree := (.leaf [o29x4018, o29x3812, o29x4348])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0123 : Tree := (.leaf [o29x4018,o29x3812,o29x4348])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0124 : Tree := (.leaf [o29x6347,o29x4052,o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0125 : Tree := (.leaf
    [o29x4091,o29x6339,o29x6305,o29x6362,o29x4520,o29x6331])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0126 : Tree := (.split [o29x4275, o29x4138, o29x6379,
    o29x4211, o29x6460, o29x6450, o29x4451, o29x4563] q29x5f4_part_0122 q29x5f4_part_0123
    q29x5f4_part_0124 q29x5f4_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0127 : Tree := (.leaf [o29x3812, o29x4091, o29x4348,
    o29x6305, o29x4929])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0128 : Tree := (.leaf [o29x3812,o29x4091,o29x4348,o29x6305])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0129 : Tree := (.leaf
    [o29x4138,o29x4091,o29x6339,o29x6305,o29x4451,o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0130 : Tree := (.leaf
    [o29x4138,o29x4091,o29x4348,o29x6305,o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0131 : Tree := (.split [o29x4275, o29x6379, o29x6353,
    o29x4207, o29x6394, o29x6460, o29x6450, o29x6362,
   o29x6331] q29x5f4_part_0127 q29x5f4_part_0128 q29x5f4_part_0129 q29x5f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0132 : Tree := (.split [o29x6332, o29x4199, o29x6297,
    o29x4327, o29x6333, o29x6334, o29x6335, o29x4140,
   o29x6336, o29x6299, o29x4087, o29x6338, o29x6303, o29x6341, o29x6307, o29x6342, o29x6616,
   o29x4098, o29x4368, o29x6488, o29x4101, o29x4371, o29x4410, o29x6312, o29x6343, o29x6641,
   o29x6313, o29x4280, o29x4102, o29x6647, o29x4715, o29x6317, o29x4815, o29x6345, o29x4119,
   o29x6327, o29x6330, o29x4556] q29x5f4_part_0116 q29x5f4_part_0121 q29x5f4_part_0126
    q29x5f4_part_0131)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0133 : Tree := (.leaf [o29x6345, o29x4563])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0135 : Tree := (.leaf [o29x6345])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0136 : Tree := (.leaf [o29x6305])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0137 : Tree := (.split [o29x3812, o29x4929, o29x4745]
    q29x5f4_part_0133 q29x5f4_part_0134 q29x5f4_part_0135 q29x5f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0138 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0139 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0140 : Tree := (.leaf [o29x6305])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0141 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0142 : Tree := (.split [o29x3812,o29x6837] q29x5f4_part_0138
    q29x5f4_part_0139 q29x5f4_part_0140 q29x5f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0143 : Tree := (.leaf [o29x3812,o29x6345])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0144 : Tree := (.leaf [o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0145 : Tree := (.leaf [o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0146 : Tree := (.leaf [o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0147 : Tree := (.split
    [o29x4091,o29x6305,o29x4215,o29x4715,o29x6397,o29x6331] q29x5f4_part_0143 q29x5f4_part_0144
    q29x5f4_part_0145 q29x5f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0148 : Tree := (.leaf [o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0149 : Tree := (.leaf [o29x4705])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0150 : Tree := (.leaf [o29x4215,o29x6364])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0151 : Tree := (.leaf [o29x4215,o29x4705])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0152 : Tree := (.split [o29x4091,o29x6305,o29x4715,o29x6331]
    q29x5f4_part_0148 q29x5f4_part_0149 q29x5f4_part_0150 q29x5f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0153 : Tree := (.split [o29x6332, o29x4199, o29x6297,
    o29x4327, o29x4275, o29x6333, o29x6536, o29x6334,
   o29x6379, o29x4140, o29x6353, o29x4087, o29x6471, o29x4088, o29x4205, o29x4331, o29x4348,
   o29x6342, o29x6394, o29x4324, o29x6540, o29x6752, o29x4368, o29x6488, o29x6460, o29x4101,
   o29x4371, o29x4410, o29x6392, o29x6343, o29x6313, o29x4102, o29x6624, o29x6317, o29x6346,
   o29x6327, o29x4744, o29x4857, o29x6330] q29x5f4_part_0137 q29x5f4_part_0142 q29x5f4_part_0147
    q29x5f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0154 : Tree := (.split [o29x6352, o29x6658, o29x6560,
    o29x4402, o29x6635, o29x6337, o29x4362, o29x4403,
   o29x4489, o29x4602, o29x6340, o29x6304, o29x6691, o29x4605, o29x4210, o29x6308, o29x6422,
   o29x6561, o29x4369, o29x6426, o29x6348, o29x6758, o29x4787, o29x4813, o29x4374, o29x6509,
   o29x4325, o29x4820, o29x6350, o29x4379, o29x6475, o29x6825, o29x6532, o29x4355, o29x6805,
   o29x6826, o29x6630, o29x6600, o29x6463, o29x6800, o29x4849, o29x6827, o29x4109, o29x6648,
   o29x4775, o29x4382, o29x6550, o29x6396, o29x4790, o29x6487, o29x4777, o29x4564, o29x6801,
   o29x6538, o29x6806, o29x6698, o29x6385, o29x4609, o29x6828, o29x6829, o29x6393, o29x6425,
   o29x4398, o29x6813, o29x6651, o29x6816] q29x5f4_part_0094 q29x5f4_part_0111 q29x5f4_part_0132
    q29x5f4_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0155 : Tree := (.leaf [o29x3709, o29x3813, o29x6234,
    o29x6256, o29x4614, o29x4431])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0156 : Tree := (.leaf
    [o29x3709,o29x3813,o29x6234,o29x6256,o29x4614,o29x4277,o29x4431,o29x6778])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0157 : Tree := (.leaf [o29x4199,o29x4277,o29x4469,o29x4705])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0158 : Tree := (.leaf
    [o29x3709,o29x4203,o29x6234,o29x4614,o29x4277,o29x4324,o29x4705,o29x6745,o29x6499])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0159 : Tree := (.split [o29x3812, o29x3979, o29x6337,
    o29x6286, o29x6342, o29x3781, o29x4483, o29x4374, o29x6531,
   o29x4697, o29x6826, o29x6800, o29x6801, o29x6841, o29x4609, o29x6785, o29x4707, o29x6720,
   o29x6267, o29x6652] q29x5f4_part_0155 q29x5f4_part_0156 q29x5f4_part_0157 q29x5f4_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0160 : Tree := (.leaf [o29x3812, o29x6342, o29x6531,
    o29x4697, o29x6800, o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0161 : Tree := (.leaf [o29x3812,o29x6374])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0162 : Tree := (.leaf
    [o29x3812,o29x6342,o29x6374,o29x6531,o29x4697,o29x6800,o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0163 : Tree := (.leaf
    [o29x3761,o29x6374,o29x6759,o29x6531,o29x4697,o29x6800,o29x6842])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0164 : Tree := (.split [o29x3709, o29x3828, o29x6252,
    o29x6234, o29x4277, o29x6286, o29x4324, o29x6395,
   o29x3781, o29x6361, o29x6778, o29x4705, o29x6702, o29x6745, o29x6753, o29x6499, o29x6785,
   o29x6651] q29x5f4_part_0160 q29x5f4_part_0161 q29x5f4_part_0162 q29x5f4_part_0163)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0165 : Tree := (.leaf [o29x3812, o29x3979, o29x4371,
   o29x6513])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0166 : Tree := (.leaf
    [o29x3812,o29x3979,o29x4614,o29x3781,o29x6513,o29x6720])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0167 : Tree := (.leaf [o29x6332,o29x6297,o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0168 : Tree := (.leaf [o29x6332,o29x6374])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0169 : Tree := (.split [o29x4199, o29x6353, o29x6342,
    o29x6395, o29x6392, o29x4374, o29x6531, o29x6518,
   o29x6537, o29x6826, o29x4705, o29x6801, o29x4609] q29x5f4_part_0165 q29x5f4_part_0166
    q29x5f4_part_0167 q29x5f4_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0170 : Tree := (.leaf [o29x6252, o29x6342,
   o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0171 : Tree := (.leaf [o29x3709,o29x6372])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0172 : Tree := (.leaf [o29x6372,o29x6342,o29x6801])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0173 : Tree := (.leaf [o29x6252,o29x6372])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0174 : Tree := (.split [o29x4199, o29x3828, o29x4614,
    o29x4277, o29x6395, o29x3781, o29x6374, o29x6581,
   o29x4353, o29x4374, o29x6531, o29x4697, o29x4705, o29x4707] q29x5f4_part_0170 q29x5f4_part_0171
    q29x5f4_part_0172 q29x5f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0175 : Tree := (.split [o29x6551,
   o29x6448, o29x6283, o29x6560, o29x6248, o29x6775, o29x6285, o29x6391, o29x4602, o29x6340,
   o29x6304, o29x3838, o29x4819, o29x4605, o29x6459, o29x6659, o29x6313, o29x6758, o29x6736,
   o29x6794, o29x6628, o29x4414, o29x6350, o29x6381, o29x4355, o29x6805, o29x6600, o29x6821,
   o29x4720, o29x4849, o29x6538, o29x6366, o29x4756, o29x4652, o29x4827, o29x6766] q29x5f4_part_0159
    q29x5f4_part_0164 q29x5f4_part_0169 q29x5f4_part_0174)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0176 : Tree := (.leaf [o29x6340, o29x4277, o29x4639,
   o29x6356, o29x6755, o29x6805, o29x6779, o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0177 : Tree := (.leaf
    [o29x6372,o29x4639,o29x6356,o29x6755,o29x6805,o29x6779,o29x4185,o29x4807,o29x6824])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0178 : Tree := (.leaf [o29x6372, o29x6340, o29x4277,
    o29x6459, o29x6759, o29x6531, o29x6805, o29x4849,
   o29x6842, o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0179 : Tree := (.leaf
    [o29x6372,o29x6399,o29x4277,o29x6459,o29x6759,o29x6779,o29x6842,o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0180 : Tree := (.split [o29x3709, o29x3761, o29x6391]
    q29x5f4_part_0176 q29x5f4_part_0177 q29x5f4_part_0178 q29x5f4_part_0179)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0181 : Tree := (.leaf [o29x6391, o29x3713, o29x4639])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0182 : Tree := (.leaf [o29x6566,o29x6391,o29x3713,o29x4639])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0183 : Tree := (.leaf [o29x6336,o29x6391,o29x6459])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0184 : Tree := (.leaf [o29x6566,o29x6336,o29x6250,o29x6439])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0185 : Tree := (.split [o29x3709, o29x3761, o29x6372,
    o29x6399, o29x6287, o29x6755, o29x6261, o29x6779,
   o29x4185, o29x6824] q29x5f4_part_0181 q29x5f4_part_0182 q29x5f4_part_0183 q29x5f4_part_0184)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0186 : Tree := (.leaf [o29x3709, o29x3761, o29x6805,
    o29x4807])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0187 : Tree := (.leaf [o29x3709,o29x3761,o29x6336,o29x6261])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0188 : Tree := (.leaf [o29x4199,o29x6399,o29x6421,o29x4238])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0189 : Tree := (.leaf [o29x4199,o29x6336,o29x6399,o29x6421])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0190 : Tree := (.split [o29x6372, o29x6391, o29x4277,
    o29x6459, o29x6313, o29x6759, o29x6531, o29x6843,
   o29x6381, o29x4849, o29x6842, o29x6785] q29x5f4_part_0186 q29x5f4_part_0187 q29x5f4_part_0188
    q29x5f4_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0191 : Tree := (.leaf [o29x6391, o29x6421, o29x6531,
    o29x6779, o29x6295, o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0192 : Tree := (.leaf [o29x6421,o29x6250,o29x6779,o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0193 : Tree := (.leaf [o29x4199,o29x6391,o29x6421,o29x6531])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0194 : Tree := (.leaf
    [o29x6421,o29x6250,o29x6779,o29x6295,o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0195 : Tree := (.split [o29x3709, o29x4085, o29x6336,
    o29x6372, o29x6399, o29x4277, o29x6459, o29x6261,
   o29x6439] q29x5f4_part_0191 q29x5f4_part_0192 q29x5f4_part_0193 q29x5f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0196 : Tree := (.split [o29x6551, o29x6448, o29x6283,
    o29x3828, o29x6560, o29x6252, o29x6248, o29x6775,
   o29x6234, o29x6401, o29x4614, o29x6433, o29x3838, o29x4712, o29x4819, o29x4605, o29x4324,
   o29x4211, o29x6395, o29x6348, o29x3781, o29x6374, o29x6314, o29x6736, o29x6581, o29x4353,
   o29x6441, o29x4483, o29x6628, o29x6290, o29x4697, o29x4355, o29x6600, o29x6361, o29x6821,
   o29x6778, o29x4705, o29x6589, o29x6499, o29x4707, o29x6720, o29x6651, o29x6652, o29x6816,
   o29x6766] q29x5f4_part_0180 q29x5f4_part_0185 q29x5f4_part_0190 q29x5f4_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0197 : Tree := (.leaf [o29x6297, o29x6471])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0198 : Tree := (.leaf [o29x6374])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0199 : Tree := (.leaf [o29x6297,o29x6471])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0200 : Tree := (.leaf [o29x6297,o29x6374,o29x6359])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0201 : Tree := (.split [o29x6551, o29x6332, o29x6283,
    o29x6334, o29x4087,
   o29x4605, o29x6342, o29x6736] q29x5f4_part_0197 q29x5f4_part_0198 q29x5f4_part_0199
    q29x5f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0202 : Tree := (.leaf [o29x6334, o29x6342, o29x6530])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0203 : Tree := (.leaf [o29x6399,o29x6530])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0204 : Tree := (.leaf [o29x6334,o29x4087,o29x6342,o29x6530])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0205 : Tree := (.leaf [o29x6334,o29x6399,o29x6421])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0206 : Tree := (.split [o29x6551, o29x6283, o29x3828,
    o29x6372, o29x6374, o29x6736, o29x3886, o29x4353,
   o29x6359, o29x4238, o29x4180] q29x5f4_part_0202 q29x5f4_part_0203 q29x5f4_part_0204
    q29x5f4_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0207 : Tree := (.leaf [o29x6551, o29x6471])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0208 : Tree := (.leaf [o29x6551,o29x6374,o29x6359])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0209 : Tree := (.leaf [o29x4091,o29x4215,o29x6368])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0210 : Tree := (.leaf [o29x4091,o29x6374,o29x6359])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0211 : Tree := (.split [o29x6332, o29x6297, o29x6352,
    o29x6283, o29x6334, o29x4087, o29x6340, o29x6305,
   o29x4605, o29x6342, o29x4210, o29x4369, o29x6330] q29x5f4_part_0207 q29x5f4_part_0208
    q29x5f4_part_0209 q29x5f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0212 : Tree := (.leaf [o29x6297,
   o29x6736])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0213 : Tree := (.leaf [o29x6372,o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0214 : Tree := (.leaf [o29x6297])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0215 : Tree := (.leaf [o29x6342])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0216 : Tree := (.split [o29x6551, o29x6283, o29x3828,
    o29x6334, o29x6399, o29x4087, o29x6306, o29x6374,
   o29x6529, o29x4353, o29x4154, o29x6530, o29x6359, o29x6543, o29x4180] q29x5f4_part_0212
    q29x5f4_part_0213 q29x5f4_part_0214 q29x5f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0217 : Tree := (.split [o29x4199, o29x6333, o29x6560,
    o29x4203, o29x6248, o29x6353, o29x6391, o29x6400,
   o29x4143, o29x4450, o29x4205, o29x4602, o29x6401, o29x6304, o29x4349, o29x6459, o29x6394,
   o29x4324, o29x6395, o29x4101, o29x6348, o29x4410, o29x6392, o29x6313, o29x4280, o29x6531,
   o29x6350, o29x6381, o29x6518, o29x4355, o29x6537, o29x4382, o29x4815, o29x6520, o29x4237,
   o29x4117, o29x6844, o29x4705, o29x6346, o29x6538, o29x6513, o29x4609, o29x4330, o29x6393,
   o29x4674, o29x6511, o29x6804] q29x5f4_part_0201 q29x5f4_part_0206 q29x5f4_part_0211
    q29x5f4_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0219 : Tree := (.leaf [o29x6252])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0222 : Tree := (.split [o29x6391, o29x6313,
   o29x6736, o29x6381, o29x6589] q29x5f4_part_0218 q29x5f4_part_0219 q29x5f4_part_0220
    q29x5f4_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0223 : Tree := (.leaf [o29x6391,o29x6628])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0224 : Tree := (.leaf [o29x6628,o29x6779,o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0225 : Tree := (.leaf [o29x6391])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0226 : Tree := (.leaf [o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0227 : Tree := (.split [o29x6252,o29x6370,o29x6589,o29x6588]
    q29x5f4_part_0223 q29x5f4_part_0224 q29x5f4_part_0225 q29x5f4_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0228 : Tree := (.leaf [o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0229 : Tree := (.leaf [o29x6589,o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0230 : Tree := (.leaf [o29x4087])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0231 : Tree := (.leaf [o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0232 : Tree := (.split [o29x6334,o29x6391,o29x6313,o29x6381]
    q29x5f4_part_0228 q29x5f4_part_0229 q29x5f4_part_0230 q29x5f4_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0233 : Tree := (.leaf [o29x6391,o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0234 : Tree := (.leaf [o29x6252,o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0235 : Tree := (.leaf [o29x6334,o29x6391])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0236 : Tree := (.leaf [o29x6334,o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0237 : Tree := (.split [o29x6547,o29x6588] q29x5f4_part_0233
    q29x5f4_part_0234 q29x5f4_part_0235 q29x5f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0238 : Tree := (.split [o29x6551, o29x4199, o29x6283,
    o29x6333, o29x3828, o29x6560, o29x4203, o29x6248,
   o29x6353, o29x6775, o29x6372, o29x6399, o29x6401, o29x6459, o29x6421, o29x6348, o29x6374,
   o29x6314, o29x6758, o29x6581, o29x6529, o29x4353, o29x6531, o29x4697, o29x6359, o29x4355,
   o29x4705, o29x6564, o29x4238, o29x4180, o29x6393, o29x4287] q29x5f4_part_0222 q29x5f4_part_0227
    q29x5f4_part_0232 q29x5f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0239 : Tree := (.split [o29x4327, o29x4275, o29x6536,
    o29x4289, o29x4402, o29x6299, o29x4297, o29x4088,
   o29x4347, o29x4331, o29x6817, o29x4348, o29x4844, o29x6540, o29x6752, o29x6343, o29x4787,
   o29x4345, o29x4715, o29x6532, o29x4721, o29x6317, o29x6550, o29x6838, o29x6344, o29x6839,
   o29x6837, o29x6398, o29x4318, o29x4833, o29x4793, o29x4779, o29x6567, o29x6327, o29x4780,
   o29x4744, o29x4745, o29x6840, o29x4806, o29x6835, o29x6781, o29x6836, o29x4256, o29x4857,
   o29x4290, o29x4228, o29x4735, o29x6331, o29x4129, o29x6820, o29x6751] q29x5f4_part_0175
    q29x5f4_part_0196 q29x5f4_part_0217 q29x5f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x5f4_part_0240 : Tree := (.split [] q29x5f4_part_0044 q29x5f4_part_0073
    q29x5f4_part_0154 q29x5f4_part_0239)

/-- Generated certificate tree. -/
noncomputable def q29x5f4 : Tree := q29x5f4_part_0240
theorem okq29x5f4 : (covered 29 dirs29 (2, 5, 5) (0, 0, 1) (1, 1, 0) q29x5f4 |||
  (sunMask% [
      "2z21/8z1046/110000144z70/220004z10/41z12/802000888000444000000000488z28/4z21/8",
      "8040008z24/4000801z42/11z32/10000000004244z12/88000000006195z38/18401800122z10",
      "/4002a000002z22/4000103110410810b00000001520004084z15/101000883000010000000200",
      "00000014z10/8z99/4000001z17/20000410010104z52/11z21/4z19/2000088z10/11z47/2az2",
      "0/a004z17/4010000004100002z49/1z35/1z101/280000az14/4021051010ca8z43/a8z16/110",
      "00005002000c400000440000008z11/1000c580000000018az50/8004000000604z19/1z61/4z3",
      "4/1808000a0000014048005z39/8005z11/5z25/128z12/10000004010860128438z23/2z14/40",
      "00000002z14/5000000006z24/2000az71/1z141/440084z18/10001z19/4z32/4z26/10001z17",
      "/1z132/8z31/8z138/200008000004z101/16000009z69/2004z34/4z86/8z11/4600028z12/40",
      "0008z15/8400a00028z37/8z131/80002z42/2z59/80012840001z64/840000000080000000002",
      "000001z19/4z75/4z24/31z77/2z91/2z61/c002z25/20010001z451/8z1079/3z12/4z49/6z28",
      "/1z1473/10814z25/103az21/a8z19/60201z47/2z90/8z30/2z106/804z21/1z271/40014z27/",
      "28z46/4z34/42014z19/805z21/14z24/8z36/808z54/2z279/4z121/a6z45/13006z15/42z91/",
      "200180100d8z18/64004034z43/10000001bz19/5980"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
