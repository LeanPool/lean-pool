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


/-- Subdivision tree `q29x5f3` for the tripleq29x5face3 case. -/
noncomputable def q29x5f3_part_0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0002 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0003 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0004 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0005 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0006 : Tree := (.leaf
    [o29x3938,o29x4277,o29x3816,o29x4209,o29x6423,o29x4038])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0007 : Tree := (.leaf
    [o29x3938,o29x4277,o29x3816,o29x4209,o29x6423,o29x6731,o29x4038])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0008 : Tree := (.split [o29x4033, o29x6668, o29x6206,
    o29x4642, o29x4639, o29x6472, o29x3846, o29x4687,
   o29x3726, o29x6728, o29x6729, o29x6730, o29x6410, o29x3847, o29x6492, o29x4907, o29x4916,
   o29x3946] q29x5f3_part_0004 q29x5f3_part_0005 q29x5f3_part_0006 q29x5f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0009 : Tree := (.leaf [o29x4033, o29x6358])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0010 : Tree := (.leaf
    [o29x3947,o29x4033,o29x6437,o29x6358,o29x3847])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0011 : Tree := (.leaf [o29x3947,o29x4033,o29x6437,o29x6358])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0012 : Tree := (.leaf
    [o29x3947,o29x6437,o29x6244,o29x6358,o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0013 : Tree := (.split [o29x3938, o29x6668, o29x3769,
    o29x4642, o29x4277, o29x3816, o29x6472, o29x4209,
   o29x6423, o29x4656, o29x4038, o29x3846, o29x4687, o29x4154, o29x6439, o29x4251, o29x6729,
   o29x6410, o29x6732, o29x6411, o29x4358, o29x6492, o29x6733, o29x4907, o29x4688] q29x5f3_part_0009
    q29x5f3_part_0010 q29x5f3_part_0011 q29x5f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0014 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0015 : Tree := (.leaf
    [o29x4033,o29x6668,o29x3769,o29x6423,o29x6730,o29x4907])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0016 : Tree := (.leaf
    [o29x6668,o29x3769,o29x6454,o29x6358,o29x6730,o29x6732,o29x6411,o29x4907,o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0017 : Tree := (.leaf
    [o29x4205,o29x3769,o29x6454,o29x4281,o29x6358,o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0018 : Tree := (.split [o29x4642, o29x4277, o29x3816,
    o29x6472, o29x4209, o29x4656, o29x3846, o29x4687,
   o29x4154, o29x6439, o29x4251, o29x6729, o29x4358, o29x6492, o29x6733, o29x6734, o29x4688,
   o29x6735, o29x4287, o29x3946] q29x5f3_part_0014 q29x5f3_part_0015 q29x5f3_part_0016
    q29x5f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0019 : Tree := (.split [o29x6448, o29x3830, o29x3853,
    o29x6235, o29x3843, o29x6236, o29x6401, o29x6721,
   o29x3836, o29x6580, o29x4547, o29x4899, o29x6376, o29x4669, o29x3893, o29x6554, o29x3785,
   o29x6260, o29x4581, o29x4635, o29x6441, o29x6722, o29x3940, o29x4168, o29x6409, o29x4637,
   o29x4058, o29x6444, o29x6521, o29x6723, o29x6724, o29x4176, o29x6725, o29x4179, o29x4895,
   o29x4529, o29x3901, o29x6726, o29x4029, o29x6727, o29x6269] q29x5f3_part_0003 q29x5f3_part_0008
    q29x5f3_part_0013 q29x5f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0020 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0021 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0022 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0023 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0024 : Tree := (.leaf
    [o29x3830,o29x4205,o29x4324,o29x4687,o29x6492,o29x3901,o29x4586])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0025 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0026 : Tree := (.split [o29x6236, o29x4685, o29x3836,
    o29x3772, o29x4209, o29x4655, o29x6370, o29x6454,
   o29x4656, o29x3785, o29x3846, o29x4154, o29x6404, o29x6439, o29x3881, o29x6409, o29x4637,
   o29x6444, o29x6521, o29x6445, o29x6723, o29x4310, o29x3946, o29x4002] q29x5f3_part_0022
    q29x5f3_part_0023 q29x5f3_part_0024 q29x5f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0027 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0028 : Tree := (.split [o29x6448, o29x6432, o29x6248,
    o29x6399, o29x6235, o29x6401, o29x4277, o29x6721,
   o29x4349, o29x3816, o29x6553, o29x4819, o29x6287, o29x6731, o29x4669, o29x6736, o29x4645,
   o29x6247, o29x4635, o29x6441, o29x6722, o29x6737, o29x6738, o29x4358, o29x6739, o29x3847,
   o29x6724, o29x4176, o29x6740, o29x6725, o29x4660, o29x4179, o29x6589, o29x6741, o29x6742,
   o29x6522, o29x4684, o29x4287, o29x6726] q29x5f3_part_0020 q29x5f3_part_0021 q29x5f3_part_0026
    q29x5f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0029 : Tree := (.split [o29x4230, o29x6436, o29x6252,
    o29x6253, o29x6254, o29x6707, o29x6255, o29x4613,
   o29x4614, o29x3844, o29x3770, o29x6257, o29x6259, o29x6708, o29x3718, o29x6545, o29x4279,
   o29x3919, o29x6585, o29x6581, o29x6261, o29x6239, o29x6440, o29x3939, o29x3738, o29x6709,
   o29x4266, o29x6434, o29x6568, o29x6710, o29x6569, o29x6457, o29x6711, o29x4889, o29x6712,
   o29x6713, o29x6714, o29x6715, o29x4624, o29x6716, o29x4359, o29x4073, o29x6717, o29x4625,
   o29x4626, o29x4627, o29x4187, o29x4628, o29x3857, o29x4629, o29x6718, o29x6719, o29x6720,
   o29x6267, o29x3907, o29x3810] q29x5f3_part_0001 q29x5f3_part_0002 q29x5f3_part_0019
    q29x5f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0030 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0031 : Tree := (.leaf [o29x3772, o29x4819, o29x4676,
    o29x6259, o29x6755, o29x6247, o29x6404, o29x6717,
   o29x6756, o29x6499, o29x3904, o29x6757, o29x6742, o29x3946, o29x6508, o29x3810])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0032 : Tree := (.leaf [o29x6560, o29x6336, o29x6402,
    o29x6236, o29x4819, o29x4676, o29x6404, o29x6444,
   o29x6414, o29x6513, o29x3904, o29x4678, o29x6757, o29x6511, o29x3946, o29x4586, o29x3810])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0033 : Tree := (.leaf [o29x6560, o29x6336, o29x4676,
    o29x6259, o29x6758, o29x6755, o29x4353, o29x6404,
   o29x6414, o29x4118, o29x4180, o29x6513, o29x6499, o29x3904, o29x4678, o29x6757, o29x6511,
   o29x4196])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0034 : Tree := (.split [o29x6379,
   o29x6248, o29x6721, o29x4349, o29x6257, o29x6394, o29x6708, o29x6752, o29x4280, o29x3785,
   o29x6529, o29x3939, o29x6739, o29x4176, o29x6589, o29x6753, o29x6718, o29x6754] q29x5f3_part_0030
    q29x5f3_part_0031 q29x5f3_part_0032 q29x5f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0035 : Tree := (.leaf [o29x6252, o29x6248, o29x4819,
    o29x6259, o29x4280, o29x6739,
   o29x6723, o29x6717, o29x6742])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0036 : Tree := (.leaf
    [o29x6252,o29x6259,o29x4687,o29x6492,o29x6723,o29x6717,o29x6742,o29x4029])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0037 : Tree := (.leaf [o29x6252, o29x3769, o29x6306,
    o29x4280, o29x4687, o29x4637, o29x4172, o29x6723,
   o29x4180, o29x4029])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0038 : Tree := (.leaf [o29x6306,o29x4280,o29x6492])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0039 : Tree := (.split [o29x4289, o29x4205, o29x6402,
    o29x6236, o29x4685, o29x6721, o29x4349, o29x6257,
   o29x3772, o29x6580, o29x4676, o29x6708, o29x6752, o29x3919, o29x4342, o29x3785, o29x6404,
   o29x3939, o29x6443, o29x6444, o29x4176, o29x6589, o29x3904, o29x6757, o29x6718, o29x3946,
   o29x6508, o29x3810] q29x5f3_part_0035 q29x5f3_part_0036 q29x5f3_part_0037 q29x5f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0040 : Tree := (.leaf [o29x6333, o29x6394, o29x3919,
    o29x3939, o29x6414, o29x6589, o29x6511,
   o29x3810])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0041 : Tree := (.leaf
    [o29x3769,o29x3919,o29x3939,o29x6760,o29x4029])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0042 : Tree := (.leaf
    [o29x6333,o29x6382,o29x4313,o29x4760,o29x4252,o29x6760,o29x6511,o29x4029,o29x6420])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0043 : Tree := (.leaf [o29x6333, o29x6394, o29x4313,
    o29x4760, o29x4111, o29x6414, o29x6760, o29x6589,
   o29x6511, o29x6420])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0044 : Tree := (.split [o29x4289, o29x4141, o29x4205,
    o29x6402, o29x6236, o29x4685, o29x6306, o29x6721,
   o29x6257, o29x6708, o29x6752, o29x4280, o29x4342, o29x3785, o29x4038, o29x6404, o29x6759,
   o29x4113, o29x6443, o29x6444, o29x4172, o29x4176, o29x4180, o29x3904, o29x4678, o29x6503,
   o29x4586] q29x5f3_part_0040 q29x5f3_part_0041 q29x5f3_part_0042 q29x5f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0045 : Tree := (.leaf [o29x3828, o29x6248, o29x6257,
    o29x6259, o29x6541,
   o29x4176, o29x4180, o29x6499])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0046 : Tree := (.leaf
    [o29x6402,o29x6236,o29x6257,o29x3919,o29x3785,o29x4038,o29x6443,o29x4176])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0047 : Tree := (.leaf
    [o29x6333,o29x4141,o29x6402,o29x6257,o29x4313,o29x4760,o29x4038,o29x6443,o29x4176])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0048 : Tree := (.leaf
    [o29x3828,o29x4141,o29x6402,o29x6259,o29x4313,o29x4760,o29x6443,o29x4122,o29x6499])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0049 : Tree := (.split [o29x6560, o29x4289, o29x6336,
    o29x4205, o29x6433, o29x4676, o29x6394, o29x6752,
   o29x4280, o29x4302, o29x4342, o29x6404, o29x4111, o29x4113, o29x3798, o29x6761, o29x6414,
   o29x4118, o29x4172, o29x6589, o29x6513, o29x6753, o29x3904, o29x4678, o29x6757, o29x6418,
   o29x6511, o29x4196, o29x6508] q29x5f3_part_0045 q29x5f3_part_0046 q29x5f3_part_0047
    q29x5f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0050 : Tree := (.split [o29x6399, o29x4613, o29x4614,
    o29x3770, o29x6287,
   o29x4324, o29x3718, o29x4892, o29x4213, o29x6584, o29x4669, o29x6736, o29x4645, o29x4281,
   o29x4646, o29x3784, o29x6260, o29x6546, o29x6440, o29x6747, o29x6709, o29x4266, o29x6442,
   o29x6569, o29x6457, o29x4171, o29x6265, o29x3923, o29x6445, o29x6725, o29x6748, o29x4321,
   o29x4187, o29x6749, o29x4310, o29x4287, o29x6750, o29x6419, o29x6751] q29x5f3_part_0034
    q29x5f3_part_0039 q29x5f3_part_0044 q29x5f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0051 : Tree := (.leaf [o29x4676, o29x6472, o29x6717,
    o29x6718, o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0052 : Tree := (.leaf
    [o29x3947,o29x6437,o29x6730,o29x6732,o29x4180,o29x6717,o29x6718,o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0053 : Tree := (.leaf
    [o29x3947,o29x4141,o29x6437,o29x4150,o29x6732,o29x4180,o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0054 : Tree := (.leaf [o29x4676,o29x4150,o29x4280,o29x4180])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0055 : Tree := (.split [o29x6252, o29x4349, o29x6244,
    o29x6580, o29x6259, o29x3919, o29x4281, o29x4637,
   o29x6723, o29x4187, o29x4002] q29x5f3_part_0051 q29x5f3_part_0052 q29x5f3_part_0053
    q29x5f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0056 : Tree := (.leaf [o29x3938,
   o29x6668, o29x6255, o29x6580, o29x6717, o29x4187])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0057 : Tree := (.leaf
    [o29x3938,o29x6668,o29x6255,o29x6717,o29x4187,o29x6375,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0058 : Tree := (.leaf
    [o29x4033,o29x4141,o29x3938,o29x6668,o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0059 : Tree := (.leaf
    [o29x4141,o29x6382,o29x6580,o29x4281,o29x4187,o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0060 : Tree := (.split [o29x3947, o29x3853, o29x6437,
    o29x6244, o29x4547, o29x3919, o29x4637, o29x6730,
   o29x6410, o29x6732, o29x6723, o29x4901, o29x4180, o29x6718, o29x6267] q29x5f3_part_0056
    q29x5f3_part_0057 q29x5f3_part_0058 q29x5f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0061 : Tree := (.leaf [o29x6747,
   o29x4585])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0062 : Tree := (.leaf [o29x3938,o29x6668,o29x4092])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0063 : Tree := (.leaf [o29x3938,o29x4092,o29x6490])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0064 : Tree := (.leaf [o29x4092,o29x4252])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0065 : Tree := (.split [o29x3947, o29x4033, o29x4141,
    o29x6437, o29x6382, o29x6306, o29x4150, o29x6383,
   o29x6557, o29x6410, o29x6732, o29x6412, o29x6723, o29x4187, o29x6762] q29x5f3_part_0061
    q29x5f3_part_0062 q29x5f3_part_0063 q29x5f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0066 : Tree := (.leaf [o29x4289, o29x6382, o29x4349,
   o29x4313, o29x3919, o29x3784, o29x4637, o29x4585, o29x6763])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0067 : Tree := (.leaf [o29x3947, o29x6437, o29x6382,
    o29x4547, o29x4313, o29x3919, o29x6732, o29x4585,
   o29x6723, o29x4901])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0068 : Tree := (.leaf [o29x4033, o29x6437, o29x6382,
    o29x6433, o29x6472, o29x4313, o29x4760, o29x4637,
   o29x4252, o29x4766, o29x6762, o29x6420])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0069 : Tree := (.leaf [o29x6333, o29x4289, o29x6382,
    o29x6433, o29x4313, o29x4760, o29x4252, o29x4901,
   o29x4678, o29x6762, o29x6511, o29x6420])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0070 : Tree := (.split [o29x4141, o29x6306, o29x3776,
    o29x4150, o29x4280, o29x4281, o29x6747, o29x6557,
   o29x6412, o29x4180, o29x4187, o29x4287, o29x6750] q29x5f3_part_0066 q29x5f3_part_0067
    q29x5f3_part_0068 q29x5f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0071 : Tree := (.split [o29x3830, o29x4205, o29x3843,
    o29x6236, o29x3769, o29x4614, o29x4685, o29x6721,
   o29x3770, o29x6257, o29x6708, o29x6403, o29x4892, o29x4686, o29x4645, o29x4646, o29x4342,
   o29x3785, o29x4038, o29x6260, o29x4687, o29x6546, o29x6440, o29x3939, o29x6358, o29x3940,
   o29x4266, o29x6442, o29x6569, o29x6443, o29x6457, o29x6444, o29x6521, o29x6492, o29x4176,
   o29x6725, o29x3904, o29x4688, o29x4310, o29x4029, o29x6419, o29x4545, o29x4586, o29x3810]
    q29x5f3_part_0055 q29x5f3_part_0060 q29x5f3_part_0065 q29x5f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0072 : Tree := (.leaf [o29x6336, o29x3769, o29x6260,
    o29x6747])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0073 : Tree := (.leaf
    [o29x6437,o29x3769,o29x3776,o29x6383,o29x6260,o29x3939,o29x6747])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0074 : Tree := (.leaf
    [o29x4138,o29x6437,o29x3769,o29x6383,o29x6410])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0075 : Tree := (.leaf
    [o29x4138,o29x6383,o29x4102,o29x6747,o29x6410])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0076 : Tree := (.split [o29x6333, o29x4289, o29x6721,
    o29x4098, o29x4669,
   o29x3923, o29x4678, o29x6751] q29x5f3_part_0072 q29x5f3_part_0073 q29x5f3_part_0074
    q29x5f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0077 : Tree := (.leaf [o29x3939, o29x4678])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0078 : Tree := (.leaf [o29x3938,o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0079 : Tree := (.leaf [o29x3939,o29x4678])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0080 : Tree := (.leaf [o29x4678])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0081 : Tree := (.split [o29x3947, o29x3830, o29x6437,
    o29x4092, o29x3769, o29x6721, o29x6490, o29x6260,
   o29x6410, o29x6732] q29x5f3_part_0077 q29x5f3_part_0078 q29x5f3_part_0079 q29x5f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0082 : Tree := (.leaf [o29x4289, o29x3769])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0083 : Tree := (.leaf [o29x3769,o29x6732])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0084 : Tree := (.leaf [o29x3769])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0085 : Tree := (.leaf [o29x4289])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0086 : Tree := (.split [o29x3947, o29x6333, o29x6437,
    o29x4092, o29x6721, o29x6410, o29x4678, o29x6417] q29x5f3_part_0082 q29x5f3_part_0083
    q29x5f3_part_0084 q29x5f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0087 : Tree := (.leaf [o29x6721, o29x6394, o29x4669,
    o29x6747])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0088 : Tree := (.leaf [o29x4092,o29x6721,o29x4669])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0089 : Tree := (.leaf [o29x4140,o29x4142])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0090 : Tree := (.leaf [o29x4275,o29x4142,o29x6394])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0091 : Tree := (.split [o29x4138, o29x6333, o29x4289,
    o29x6383, o29x4102, o29x6410, o29x6413, o29x4678,
   o29x6417] q29x5f3_part_0087 q29x5f3_part_0088 q29x5f3_part_0089 q29x5f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0092 : Tree := (.split [o29x4033, o29x3853, o29x4141,
    o29x4205, o29x6402, o29x3843, o29x6236, o29x4613,
   o29x6382, o29x6306, o29x3770, o29x6433, o29x6257, o29x6403, o29x4313, o29x4150, o29x4892,
   o29x6370, o29x4152, o29x4760, o29x4342, o29x4038, o29x6546, o29x6404, o29x6440, o29x6462,
   o29x4169, o29x6557, o29x6442, o29x6443, o29x6444, o29x6412, o29x6521, o29x4252, o29x4172,
   o29x6445, o29x4901, o29x6323, o29x4176, o29x3876, o29x4187, o29x6447, o29x6764, o29x6762,
   o29x6503, o29x4310, o29x6420] q29x5f3_part_0076 q29x5f3_part_0081 q29x5f3_part_0086
    q29x5f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0093 : Tree := (.leaf [o29x4199, o29x3828, o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0094 : Tree := (.leaf
    [o29x4614,o29x6257,o29x4038,o29x3923,o29x6760,o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0095 : Tree := (.leaf [o29x4199,o29x3828,o29x6413])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0096 : Tree := (.leaf [o29x4199,o29x3828,o29x4693])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0097 : Tree := (.split [o29x6560, o29x6752, o29x4669,
    o29x4302, o29x6736, o29x4646, o29x3784, o29x6440, o29x4111,
   o29x6569, o29x6748, o29x4122, o29x6749] q29x5f3_part_0093 q29x5f3_part_0094 q29x5f3_part_0095
    q29x5f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0098 : Tree := (.leaf [o29x3784, o29x6260,
   o29x4111, o29x6410, o29x4176])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0099 : Tree := (.leaf [o29x6260,o29x4176,o29x4029])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0100 : Tree := (.leaf
    [o29x4138,o29x4033,o29x4152,o29x4102,o29x6410])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0101 : Tree := (.leaf [o29x6560,o29x4152,o29x4102,o29x4111])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0102 : Tree := (.split [o29x6382, o29x4614, o29x6257,
    o29x6752, o29x4669, o29x4646, o29x4038, o29x6440,
   o29x6569, o29x3923, o29x6760, o29x4626, o29x6748, o29x6749] q29x5f3_part_0098 q29x5f3_part_0099
    q29x5f3_part_0100 q29x5f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0103 : Tree := (.leaf [o29x4199, o29x6560, o29x4122])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0104 : Tree := (.leaf [o29x6257,o29x6383])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0105 : Tree := (.leaf [o29x4199,o29x6383])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0106 : Tree := (.leaf [o29x4199,o29x6560,o29x4122])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0107 : Tree := (.split [o29x4275, o29x4138, o29x4033,
    o29x6382, o29x4098, o29x4038, o29x6413, o29x6760,
   o29x4176] q29x5f3_part_0103 q29x5f3_part_0104 q29x5f3_part_0105 q29x5f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0112 : Tree := (.split
    [o29x4199,o29x4275,o29x4138,o29x3828,o29x6560,o29x4142,o29x6413,o29x4122] q29x5f3_part_0108
    q29x5f3_part_0109 q29x5f3_part_0110 q29x5f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0113 : Tree := (.split [o29x6333, o29x4289, o29x3853,
    o29x4141, o29x6336, o29x4205, o29x6402, o29x6236,
   o29x4613, o29x6356, o29x3770, o29x6433, o29x6394, o29x6403, o29x4313, o29x4280, o29x4760,
   o29x4281, o29x4342, o29x6546, o29x6404, o29x6747, o29x6442, o29x6443, o29x6457, o29x6414,
   o29x4172, o29x6445, o29x6323, o29x4180, o29x6765, o29x4187, o29x3904, o29x4678, o29x4256,
   o29x6503, o29x4287, o29x6418, o29x6511, o29x4196, o29x6420, o29x6751, o29x6766] q29x5f3_part_0097
    q29x5f3_part_0102 q29x5f3_part_0107 q29x5f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0114 : Tree := (.split [o29x6430, o29x6448, o29x6436,
    o29x6566, o29x6432, o29x6253, o29x6254, o29x6372,
   o29x6235, o29x6401, o29x4277, o29x3816, o29x3836, o29x4209, o29x4655, o29x6395, o29x4279,
   o29x6743, o29x6454, o29x4656, o29x4282, o29x3846, o29x6517, o29x6439, o29x6441, o29x6434,
   o29x6409, o29x6737, o29x4251, o29x6710, o29x6744, o29x6571, o29x4887, o29x4237, o29x6715,
   o29x6724, o29x4660, o29x4179, o29x4661, o29x4663, o29x6745, o29x6734, o29x6746, o29x6735,
   o29x6726, o29x6453, o29x6449] q29x5f3_part_0050 q29x5f3_part_0071 q29x5f3_part_0092
    q29x5f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0115 : Tree := (.leaf [o29x4639, o29x6628])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0116 : Tree := (.leaf [o29x6628,o29x3969])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0117 : Tree := (.leaf [o29x4085,o29x6336,o29x6421,o29x4733])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0118 : Tree := (.leaf [o29x4085,o29x6336,o29x6628])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0119 : Tree := (.split [o29x3760, o29x3709, o29x6536,
    o29x6252, o29x6299,
   o29x6208, o29x4211, o29x4483, o29x6783, o29x6749] q29x5f3_part_0115 q29x5f3_part_0116
    q29x5f3_part_0117 q29x5f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0120 : Tree := (.leaf [o29x3760, o29x3709, o29x4085,
    o29x6252, o29x3969])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0121 : Tree := (.leaf [o29x6430,o29x6436,o29x6252])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0122 : Tree := (.leaf [o29x6430,o29x6436,o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0123 : Tree := (.leaf
    [o29x3709,o29x4085,o29x6252,o29x6336,o29x6421,o29x6292])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0124 : Tree := (.split [o29x6536, o29x3761, o29x6299,
    o29x6234, o29x6208, o29x3838, o29x6438, o29x6660,
   o29x4754, o29x4733, o29x6748, o29x4187, o29x6749, o29x4808, o29x4287, o29x4810, o29x6784]
    q29x5f3_part_0120 q29x5f3_part_0121 q29x5f3_part_0122 q29x5f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0125 : Tree := (.leaf [o29x3709,
   o29x6536, o29x3838, o29x6327])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0126 : Tree := (.leaf [o29x6430,o29x6436])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0127 : Tree := (.leaf [o29x6430,o29x6436])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0128 : Tree := (.leaf
    [o29x4275,o29x6536,o29x3838,o29x6459,o29x6327])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0129 : Tree := (.split [o29x4085, o29x6336, o29x6299,
    o29x6421, o29x4211, o29x6438, o29x6289, o29x4325,
   o29x6564, o29x4733, o29x4662, o29x6748, o29x4310, o29x4287, o29x4129] q29x5f3_part_0125
    q29x5f3_part_0126 q29x5f3_part_0127 q29x5f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0130 : Tree := (.leaf [o29x6459])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0132 : Tree := (.leaf [o29x6459,o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0133 : Tree := (.leaf [o29x6459,o29x6785])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0134 : Tree := (.split [o29x3709, o29x4327, o29x4085,
    o29x6536, o29x6252, o29x6336, o29x6299, o29x4277,
   o29x6421, o29x4733, o29x6327] q29x5f3_part_0130 q29x5f3_part_0131 q29x5f3_part_0132
    q29x5f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0135 : Tree := (.split [o29x6551, o29x6448, o29x6283,
    o29x6566,
   o29x6248, o29x6775, o29x4297, o29x6401, o29x3832, o29x6433, o29x4712, o29x6776, o29x6777,
   o29x4713, o29x3781, o29x6374, o29x4714, o29x6736, o29x6238, o29x4787, o29x6250, o29x6441,
   o29x6562, o29x4284, o29x4715, o29x4355, o29x4719, o29x4720, o29x6778, o29x6779, o29x6589,
   o29x4120, o29x4663, o29x6780, o29x6295, o29x6781, o29x3825, o29x6587, o29x4290, o29x6782,
   o29x4630, o29x4756, o29x4728] q29x5f3_part_0119 q29x5f3_part_0124 q29x5f3_part_0129
    q29x5f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0136 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0137 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0139 : Tree := (.leaf [o29x4085])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0140 : Tree := (.split [o29x3811, o29x6283, o29x6775,
   o29x4810] q29x5f3_part_0136 q29x5f3_part_0137 q29x5f3_part_0138 q29x5f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0141 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0142 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0143 : Tree := (.leaf [o29x6336, o29x4213, o29x4714,
    o29x6541, o29x4111, o29x6434, o29x6409, o29x4237,
   o29x4118, o29x3923, o29x4176, o29x6757, o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0144 : Tree := (.leaf [o29x3811,o29x6775])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0145 : Tree := (.split [o29x6253, o29x6254, o29x6235,
    o29x4614, o29x4277, o29x6708, o29x6659, o29x4740,
   o29x4656, o29x6755, o29x6546, o29x6440, o29x6737, o29x6788, o29x4897] q29x5f3_part_0141
    q29x5f3_part_0142 q29x5f3_part_0143 q29x5f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0146 : Tree := (.leaf [o29x6299, o29x4740, o29x6755])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0147 : Tree := (.leaf
    [o29x4205,o29x4676,o29x4740,o29x6755,o29x6440,o29x6409,o29x3923,o29x3904])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0148 : Tree := (.leaf
    [o29x6299,o29x4205,o29x6404,o29x6440,o29x6409,o29x6442,o29x4172,o29x3904,o29x6418])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0149 : Tree := (.leaf
    [o29x4199,o29x6299,o29x4740,o29x6409,o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0150 : Tree := (.split [o29x6253, o29x6254, o29x6336,
    o29x6235, o29x4348, o29x3718, o29x4213, o29x4714,
   o29x4656, o29x6541, o29x6546, o29x4111, o29x6709, o29x6434, o29x6737, o29x4237, o29x4118,
   o29x6788, o29x4310] q29x5f3_part_0146 q29x5f3_part_0147 q29x5f3_part_0148 q29x5f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0151 : Tree := (.leaf [o29x3811, o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0152 : Tree := (.leaf [o29x6551,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0153 : Tree := (.leaf
    [o29x4199,o29x6254,o29x6235,o29x4347,o29x6737,o29x6564])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0154 : Tree := (.leaf [o29x6551,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0155 : Tree := (.split [o29x4085, o29x6336, o29x6299,
    o29x4348, o29x4277, o29x6659, o29x4213, o29x6541,
   o29x6546, o29x6434, o29x6789, o29x4118, o29x6780, o29x6295, o29x6781, o29x4756] q29x5f3_part_0151
    q29x5f3_part_0152 q29x5f3_part_0153 q29x5f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0156 : Tree := (.split [o29x6430, o29x6448, o29x6436,
    o29x6566, o29x6432, o29x6248, o29x4613, o29x6401,
   o29x3832, o29x4349, o29x3816, o29x4712, o29x6776, o29x6421, o29x6786, o29x6743, o29x6736,
   o29x4281, o29x4282, o29x6238, o29x6250, o29x6542, o29x6441, o29x4913, o29x3798, o29x4171,
   o29x6712, o29x6787, o29x4733, o29x6779, o29x4179, o29x6589, o29x4662, o29x6748, o29x4187,
   o29x3825, o29x6749, o29x6718, o29x6735, o29x4287] q29x5f3_part_0140 q29x5f3_part_0145
    q29x5f3_part_0150 q29x5f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0157 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0158 : Tree := (.leaf
    [o29x6448,o29x6254,o29x4656,o29x6409,o29x6737])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0159 : Tree := (.leaf
    [o29x6448,o29x6254,o29x4205,o29x6561,o29x4656,o29x6409,o29x6737,o29x6418])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0160 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0161 : Tree := (.split [o29x4203, o29x4347, o29x6736,
    o29x6317,
   o29x3798, o29x6564, o29x6567, o29x6589, o29x4745, o29x4120, o29x6790, o29x4693, o29x6748,
   o29x6587] q29x5f3_part_0157 q29x5f3_part_0158 q29x5f3_part_0159 q29x5f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0162 : Tree := (.leaf [o29x4203, o29x6235,
   o29x6564, o29x6589, o29x4693])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0163 : Tree := (.leaf [o29x6235,o29x6442,o29x6443,o29x6589])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0164 : Tree := (.leaf
    [o29x6333,o29x6334,o29x4203,o29x6235,o29x6442,o29x6443])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0165 : Tree := (.leaf
    [o29x4203,o29x6302,o29x6564,o29x6589,o29x6790])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0166 : Tree := (.split [o29x6448, o29x6253, o29x6254,
    o29x4205, o29x4656, o29x6736, o29x4113, o29x6409,
   o29x6737, o29x4251, o29x3798, o29x6748, o29x6587, o29x6418] q29x5f3_part_0162 q29x5f3_part_0163
    q29x5f3_part_0164 q29x5f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0167 : Tree := (.leaf [o29x3798])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0168 : Tree := (.leaf [o29x4275,o29x6343,o29x6443])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0169 : Tree := (.leaf [o29x4275,o29x4142])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0170 : Tree := (.leaf [o29x4275,o29x6343])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0171 : Tree := (.split [o29x6448, o29x6333, o29x6334,
    o29x6253, o29x6254, o29x4203, o29x4205, o29x4091,
   o29x4656, o29x6736, o29x6790, o29x4693, o29x6748, o29x6418] q29x5f3_part_0167 q29x5f3_part_0168
    q29x5f3_part_0169 q29x5f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0172 : Tree := (.leaf [o29x6528, o29x6589,
   o29x4744, o29x4626, o29x6748, o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0173 : Tree := (.leaf
    [o29x4091,o29x4656,o29x6736,o29x6748,o29x6418])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0174 : Tree := (.leaf
    [o29x4275,o29x6333,o29x4091,o29x6418,o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0175 : Tree := (.leaf
    [o29x4275,o29x4091,o29x6528,o29x6418,o29x6425])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0176 : Tree := (.split [o29x6334, o29x4203, o29x4205,
    o29x6552, o29x6561, o29x6317, o29x6409, o29x3798,
   o29x6564, o29x6716, o29x4745, o29x6790, o29x4693, o29x6587] q29x5f3_part_0172 q29x5f3_part_0173
    q29x5f3_part_0174 q29x5f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0177 : Tree := (.split [o29x6430, o29x4199, o29x6436,
    o29x6566, o29x6336, o29x6299, o29x4143, o29x4348,
   o29x4613, o29x6401, o29x4277, o29x6433, o29x6421, o29x4313, o29x4211, o29x4213, o29x4760,
   o29x4281, o29x6541, o29x6546, o29x6491, o29x6434, o29x6568, o29x4357, o29x4237, o29x4117,
   o29x4172, o29x6445, o29x4733, o29x6323, o29x6779, o29x4179, o29x4662, o29x4664, o29x4806,
   o29x4122, o29x4310, o29x6735, o29x4287] q29x5f3_part_0161 q29x5f3_part_0166 q29x5f3_part_0171
    q29x5f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0178 : Tree := (.leaf [o29x6252])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0182 : Tree := (.split [o29x6551, o29x4327, o29x4275,
    o29x6283, o29x6566, o29x6544, o29x3838, o29x6459,
   o29x6779, o29x6327, o29x6589, o29x6295, o29x6588] q29x5f3_part_0178 q29x5f3_part_0179
    q29x5f3_part_0180 q29x5f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0183 : Tree := (.leaf [o29x6388])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0184 : Tree := (.leaf [o29x6436])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0185 : Tree := (.leaf [o29x6436])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0186 : Tree := (.leaf [o29x6364])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0187 : Tree := (.split
    [o29x6430,o29x6551,o29x6283,o29x4613,o29x6735,o29x4756] q29x5f3_part_0183 q29x5f3_part_0184
    q29x5f3_part_0185 q29x5f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0188 : Tree := (.leaf [o29x6283, o29x6735])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0189 : Tree := (.leaf [o29x6735,o29x6588])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0190 : Tree := (.leaf [o29x4275,o29x6735])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0191 : Tree := (.leaf [o29x4275,o29x6283])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0192 : Tree := (.split [o29x6430, o29x6551, o29x4613,
    o29x6323, o29x4179, o29x6364, o29x6388, o29x4330] q29x5f3_part_0188 q29x5f3_part_0189
    q29x5f3_part_0190 q29x5f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0193 : Tree := (.leaf [o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0194 : Tree := (.leaf [o29x6566,o29x6779,o29x6295])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0195 : Tree := (.leaf [o29x6334,o29x6566])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0196 : Tree := (.leaf [o29x6334])
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0197 : Tree := (.split [o29x6551, o29x4327, o29x4275,
    o29x6283, o29x6544, o29x6459, o29x6327, o29x6589,
   o29x6388, o29x6588] q29x5f3_part_0193 q29x5f3_part_0194 q29x5f3_part_0195 q29x5f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0198 : Tree := (.split [o29x4199, o29x4203, o29x6248,
    o29x6336, o29x6299, o29x6301, o29x4297, o29x4347,
   o29x4143, o29x4205, o29x4348, o29x6401, o29x3832, o29x4277, o29x6433, o29x6776, o29x6421,
   o29x4211, o29x6561, o29x6777, o29x6545, o29x6348, o29x6374, o29x6314, o29x6541, o29x3784,
   o29x6528, o29x6542, o29x4160, o29x4161, o29x6791, o29x6562, o29x6792, o29x4715, o29x6359,
   o29x4355, o29x6316, o29x6539, o29x6317, o29x3798, o29x4357, o29x4237, o29x4117, o29x6711,
   o29x6564, o29x4733, o29x6346, o29x6716, o29x6567, o29x4744, o29x4662, o29x4745, o29x4120,
   o29x6790, o29x4693, o29x4806, o29x4310, o29x6587, o29x4290, o29x4287, o29x6331, o29x4129]
    q29x5f3_part_0182 q29x5f3_part_0187 q29x5f3_part_0192 q29x5f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0199 : Tree := (.split [o29x3828, o29x6560, o29x6379,
    o29x6372, o29x6399, o29x4207, o29x6287, o29x6259,
   o29x6394, o29x4324, o29x6752, o29x4279, o29x6583, o29x6584, o29x6370, o29x6767, o29x4669,
   o29x6585, o29x4302, o29x4646, o29x6581, o29x6554, o29x6529, o29x4353, o29x6261, o29x6439,
   o29x6747, o29x6759, o29x6290, o29x4695, o29x4697, o29x4162, o29x4699, o29x6361, o29x4700,
   o29x4702, o29x6768, o29x6569, o29x6457, o29x6582, o29x6571, o29x6520, o29x4318, o29x4705,
   o29x4071, o29x6586, o29x4180, o29x6513, o29x6769, o29x4264, o29x6770, o29x6771, o29x4185,
   o29x4321, o29x6499, o29x4678, o29x4188, o29x4857, o29x6772, o29x4190, o29x6524, o29x6773,
   o29x6774, o29x4707, o29x6511, o29x6751] q29x5f3_part_0135 q29x5f3_part_0156 q29x5f3_part_0177
    q29x5f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x5f3_part_0200 : Tree := (.split [] q29x5f3_part_0000 q29x5f3_part_0029
    q29x5f3_part_0114 q29x5f3_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x5f3 : Tree := q29x5f3_part_0200
theorem okq29x5f3 : (covered 29 dirs29 (2, 5, 5) (0, -1, 0) (1, 0, 1) q29x5f3 |||
  (sunMask% [
      "8000004z216/18z39/1z20/4z89/8z609/8z475/4z581/802z37/1z106/40400001z300/440000",
      "8z12/400008z19/2z151/1014z19/az42/2z454/204000008z48/4000cz15/3z14/8z17/3z15/2",
      "z19/a5002808404a000000008005z15/140000000108z34/1z22/148005010001400000001000a",
      "z15/2z45/2z22/212101z35/800000010010004z18/88z455/80400008z25/44008z12/1002000",
      "00008z10/8z42/104014z21/9004z13/402z13/2az26/2z23/4z22/10001z13/c004z10/224201",
      "21z13/8400000002z19/140000029001a0240068000000020034z15/cz42/1404z22/422000008",
      "8z10/4z16/1z11/2z56/202a48080092020000000008z16/4z15/2z44/1002z17/23z56/200100",
      "200010c00180000024z125/4180a90160204z19/9001000000005481081z12/2z14/2900002000",
      "4z20/820060008018z32/2z63/106002801840bz29/108160102cz19/4z16/3z248/104z70/82z",
      "35/2z44/201z26/1z348/114008001002z23/80000000006z63/20c0040231002000000008801z",
      "20/2004008z15/2z41/414018005006z30/200cz39/1z95/8z144/20400a001z100/4000120000",
      "04z83/c080040000000080000cz44/8z38/4z780/80006000001z97/100009000002z36/4z60/2",
      "02011000c044z42/4002z36/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
