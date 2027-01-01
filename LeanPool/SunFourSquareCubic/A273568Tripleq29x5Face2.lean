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


/-- Subdivision tree `q29x5f2` for the tripleq29x5face2 case. -/
noncomputable def q29x5f2_part_0000 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0001 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0002 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0003 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0004 : Tree := (.leaf [o29x6231, o29x6298, o29x4273,
    o29x6451, o29x6632, o29x4433, o29x4575, o29x6633,
   o29x6505, o29x6634])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0005 : Tree := (.leaf [o29x6298, o29x4273, o29x6635,
    o29x3771, o29x4270, o29x4490, o29x4433, o29x4575,
   o29x4110, o29x6550, o29x6636, o29x6634])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0006 : Tree := (.split [o29x6245, o29x4402, o29x6335,
    o29x6626, o29x3814,
   o29x3979, o29x4403, o29x3889, o29x6258, o29x6308, o29x4346, o29x4101, o29x3783, o29x6211,
   o29x6627, o29x4431, o29x6274, o29x3730, o29x6628, o29x4413, o29x6629, o29x6630, o29x6631,
   o29x6344, o29x4417, o29x4815, o29x4001, o29x4485, o29x6224] q29x5f2_part_0002 q29x5f2_part_0003
    q29x5f2_part_0004 q29x5f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0007 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0008 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0009 : Tree := (.leaf [o29x4273,o29x6431,o29x4447,o29x6282])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0010 : Tree := (.leaf
    [o29x4273,o29x4403,o29x6431,o29x6629,o29x6282])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0011 : Tree := (.split [o29x6231, o29x6201, o29x6451,
    o29x3829, o29x6245, o29x3979, o29x3767, o29x6204,
   o29x3889, o29x6258, o29x4101, o29x4437, o29x6211, o29x6627, o29x6632, o29x4575, o29x6344,
   o29x6637, o29x4001, o29x6633, o29x6638, o29x4055] q29x5f2_part_0007 q29x5f2_part_0008
    q29x5f2_part_0009 q29x5f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0012 : Tree := (.leaf [o29x4484, o29x6639, o29x4001,
    o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0013 : Tree := (.leaf
    [o29x3950,o29x3767,o29x4486,o29x6632,o29x6637,o29x4001])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0014 : Tree := (.leaf
    [o29x3950,o29x3767,o29x4301,o29x4486,o29x4116,o29x6640])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0015 : Tree := (.leaf
    [o29x6298,o29x4301,o29x4486,o29x4484,o29x4116,o29x4001,o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0016 : Tree := (.split [o29x6231, o29x6201, o29x4273,
    o29x6451, o29x6245, o29x4402, o29x3918, o29x6626,
   o29x4090, o29x3889, o29x6431, o29x4503, o29x4101, o29x6627, o29x4575, o29x6483, o29x6344,
   o29x4441, o29x4518, o29x4055] q29x5f2_part_0012 q29x5f2_part_0013 q29x5f2_part_0014
    q29x5f2_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0017 : Tree := (.leaf [o29x6245, o29x3979, o29x3889,
    o29x6342, o29x4100, o29x4413,
   o29x6630, o29x6550, o29x6636])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0018 : Tree := (.leaf [o29x6231,o29x3979,o29x3889,o29x4441])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0019 : Tree := (.leaf
    [o29x6231,o29x6347,o29x3979,o29x4343,o29x3889,o29x4488,o29x4116,o29x4441])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0020 : Tree := (.leaf
    [o29x4100,o29x6644,o29x6645,o29x6532,o29x4488,o29x6533,o29x6550])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0021 : Tree := (.split [o29x6298, o29x4273, o29x6451,
    o29x4402, o29x4090, o29x4489, o29x6258, o29x3777,
   o29x6308, o29x4346, o29x4270, o29x4101, o29x6641, o29x4490, o29x6628, o29x4896, o29x4575,
   o29x4484, o29x6360, o29x6483, o29x6344, o29x4417, o29x6642, o29x4001, o29x4485, o29x6467,
   o29x6643, o29x6634] q29x5f2_part_0017 q29x5f2_part_0018 q29x5f2_part_0019 q29x5f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0022 : Tree := (.split [o29x3873, o29x4428, o29x3815,
    o29x3980, o29x6471, o29x6338, o29x4450, o29x6614,
   o29x6341, o29x6615, o29x6616, o29x4405, o29x4407, o29x4035, o29x4528, o29x6617, o29x6618,
   o29x6619, o29x6620, o29x6485, o29x6621, o29x6349, o29x4453, o29x6622, o29x6482, o29x6572,
   o29x6623, o29x3874, o29x4558, o29x4455, o29x6624, o29x4459, o29x6501, o29x6504, o29x6480,
   o29x4229, o29x6397, o29x6625] q29x5f2_part_0006 q29x5f2_part_0011 q29x5f2_part_0016
    q29x5f2_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0024 : Tree := (.leaf [o29x4413])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0025 : Tree := (.leaf [o29x6298])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0026 : Tree := (.leaf [o29x6298])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0027 : Tree := (.split [o29x6551, o29x3812, o29x4403,
   o29x4426, o29x3771, o29x3777, o29x4575, o29x6651, o29x6652] q29x5f2_part_0023 q29x5f2_part_0024
    q29x5f2_part_0025 q29x5f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0028 : Tree := (.leaf [o29x6551, o29x3812, o29x6211,
    o29x4413, o29x4575, o29x4729, o29x6651])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0029 : Tree := (.leaf [o29x3889, o29x6656, o29x6211,
    o29x6632, o29x4413, o29x6629, o29x4110, o29x6217,
   o29x4909, o29x4852])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0030 : Tree := (.leaf [o29x6298, o29x4273, o29x3889,
    o29x4270, o29x6656, o29x4035, o29x4490, o29x4413,
   o29x6629, o29x4575, o29x4110, o29x6634, o29x6651])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0031 : Tree := (.leaf [o29x3812, o29x6298, o29x4347,
    o29x4270, o29x6656, o29x4490, o29x4575, o29x4110,
   o29x6657, o29x6651])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0032 : Tree := (.split [o29x6245, o29x3979, o29x3815,
    o29x4403, o29x6338, o29x4450, o29x3771, o29x4431,
   o29x6274, o29x6485, o29x6621, o29x6349, o29x6622, o29x4433, o29x4455, o29x6653, o29x6631,
   o29x4459, o29x6654, o29x3800, o29x4485, o29x6501, o29x6655, o29x6504, o29x6625] q29x5f2_part_0028
    q29x5f2_part_0029 q29x5f2_part_0030 q29x5f2_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0033 : Tree := (.leaf [o29x6352, o29x4403, o29x6656,
    o29x6631, o29x4485, o29x6651])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0034 : Tree := (.leaf
    [o29x3978,o29x6245,o29x3815,o29x4403,o29x4090,o29x4485,o29x6651])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0035 : Tree := (.leaf [o29x6332,o29x4199,o29x6352,o29x6644])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0036 : Tree := (.leaf [o29x6332,o29x4199,o29x6352,o29x6644])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0037 : Tree := (.split [o29x3812, o29x6298, o29x4273,
    o29x4450, o29x4489, o29x3777, o29x4270, o29x6485,
   o29x4490, o29x6622, o29x6506, o29x4575, o29x4455, o29x4110, o29x4459, o29x6501, o29x6504]
    q29x5f2_part_0033 q29x5f2_part_0034 q29x5f2_part_0035 q29x5f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0038 : Tree := (.leaf [o29x6551])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0039 : Tree := (.leaf [o29x6656,o29x6622,o29x6631])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0040 : Tree := (.leaf
    [o29x4201,o29x6656,o29x6644,o29x4325,o29x6622])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0041 : Tree := (.leaf [o29x4201,o29x6656,o29x6644,o29x4325])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0042 : Tree := (.split [o29x4199, o29x6352, o29x6658,
    o29x3812, o29x6298, o29x4273, o29x4489, o29x4426,
   o29x6659, o29x6660] q29x5f2_part_0038 q29x5f2_part_0039 q29x5f2_part_0040 q29x5f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0043 : Tree := (.split [o29x4402, o29x6335, o29x3873,
    o29x3814, o29x6635, o29x6337, o29x6258, o29x6341,
   o29x6342, o29x6615, o29x6616, o29x6308, o29x4346, o29x4100, o29x4503, o29x4407, o29x4101,
   o29x4528, o29x6641, o29x6646, o29x6620, o29x4896, o29x6647, o29x4453, o29x6482, o29x6572,
   o29x4484, o29x6630, o29x6623, o29x3790, o29x3874, o29x4558, o29x4478, o29x4109, o29x6648,
   o29x6624, o29x6649, o29x4921, o29x6650, o29x6550, o29x6344, o29x4417, o29x4922, o29x4789,
   o29x4815, o29x4001, o29x6636, o29x6487, o29x4229] q29x5f2_part_0027 q29x5f2_part_0032
    q29x5f2_part_0037 q29x5f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0044 : Tree := (.split [o29x3977, o29x6590, o29x6591,
    o29x6300, o29x4362, o29x6592, o29x6593,
    o29x3817, o29x3818, o29x4365, o29x4366, o29x4368, o29x4369, o29x4370, o29x6594, o29x4371,
    o29x4019, o29x6595, o29x4010, o29x6368, o29x6272, o29x6473, o29x6596, o29x4377, o29x6597,
    o29x3734, o29x6598, o29x4379, o29x6381, o29x6599, o29x4045, o29x3996, o29x4524, o29x6600,
    o29x6601, o29x6602, o29x6603, o29x4382, o29x4384, o29x6396, o29x6604, o29x4386, o29x6605,
    o29x6478, o29x6377, o29x4389, o29x4390, o29x6606, o29x6607, o29x6608, o29x6609, o29x4393,
    o29x6610, o29x6393, o29x4049, o29x4399, o29x4401, o29x6611, o29x6612, o29x6613]
    q29x5f2_part_0000 q29x5f2_part_0001 q29x5f2_part_0022 q29x5f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0045 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0046 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0047 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0048 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0049 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0050 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0051 : Tree := (.leaf [o29x4039,o29x4141,o29x6460,o29x4575])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0052 : Tree := (.leaf [o29x4141,o29x6460,o29x4575,o29x3874])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0053 : Tree := (.split [o29x4087, o29x6233, o29x6354,
    o29x6645, o29x4551, o29x4552, o29x4241, o29x6478,
   o29x4546, o29x6415, o29x4548] q29x5f2_part_0049 q29x5f2_part_0050 q29x5f2_part_0051
    q29x5f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0054 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0055 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0056 : Tree := (.leaf [o29x6460,o29x4551,o29x6415])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0057 : Tree := (.leaf [o29x6460,o29x4551,o29x6672])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0058 : Tree := (.split [o29x6233, o29x6338, o29x6354,
    o29x4553, o29x6645, o29x4575, o29x4552, o29x3874,
   o29x6478, o29x4546, o29x6671] q29x5f2_part_0054 q29x5f2_part_0055 q29x5f2_part_0056
    q29x5f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0059 : Tree := (.split [o29x3977, o29x3950, o29x6249,
    o29x3978, o29x4273, o29x4052, o29x6232, o29x6335,
   o29x3918, o29x3873, o29x3767, o29x6204, o29x6458, o29x6205, o29x6668, o29x6206, o29x6500,
   o29x6431, o29x4486, o29x4526, o29x6618, o29x6632, o29x6669, o29x3963, o29x6670, o29x4541,
   o29x6483] q29x5f2_part_0047 q29x5f2_part_0048 q29x5f2_part_0053 q29x5f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0060 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0061 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0062 : Tree := (.leaf [o29x6245, o29x6206,
   o29x6272, o29x6211, o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0063 : Tree := (.leaf [o29x6245,o29x6206,o29x6354,o29x6211])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0064 : Tree := (.leaf [o29x6206,o29x6460,o29x4936,o29x4546])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0065 : Tree := (.leaf [o29x6245,o29x6437,o29x4936,o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0066 : Tree := (.split [o29x3950, o29x6249, o29x6233,
    o29x6204, o29x6458, o29x6205, o29x4450, o29x4407,
   o29x4486, o29x6632, o29x6669, o29x3963, o29x4000, o29x6640] q29x5f2_part_0062 q29x5f2_part_0063
    q29x5f2_part_0064 q29x5f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0067 : Tree := (.leaf [o29x6233, o29x6205,
   o29x6632, o29x4524, o29x6344, o29x4001, o29x6640])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0068 : Tree := (.leaf [o29x6233, o29x6458, o29x6205,
    o29x6206, o29x6211, o29x6632, o29x6670, o29x4524,
   o29x4001, o29x6640])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0069 : Tree := (.leaf
    [o29x6233,o29x6458,o29x4301,o29x6460,o29x6632,o29x6670,o29x6360,o29x6640,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0070 : Tree := (.leaf
    [o29x6458,o29x4301,o29x6670,o29x4524,o29x6360,o29x4488,o29x6640,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0071 : Tree := (.split [o29x3950, o29x6245, o29x6204,
    o29x4362, o29x4450, o29x4553, o29x4368, o29x4486,
   o29x6272, o29x6669, o29x6675, o29x4116, o29x4386, o29x4399] q29x5f2_part_0067 q29x5f2_part_0068
    q29x5f2_part_0069 q29x5f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0072 : Tree := (.split [o29x3977, o29x6590, o29x3978,
    o29x4273, o29x6451, o29x3829, o29x3918, o29x3873,
   o29x3767, o29x6471, o29x6338, o29x6668, o29x6431, o29x4370, o29x4526, o29x6621, o29x4575,
   o29x4552, o29x6623, o29x3874, o29x6602, o29x6478, o29x6673, o29x6671, o29x4389, o29x6672,
   o29x6674] q29x5f2_part_0060 q29x5f2_part_0061 q29x5f2_part_0066 q29x5f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0073 : Tree := (.split [o29x6231, o29x6201, o29x4501,
    o29x6626, o29x3815, o29x3980, o29x4004, o29x3889,
   o29x4050, o29x4042, o29x6661, o29x3818, o29x6614, o29x6341, o29x4405, o29x4503, o29x4437,
   o29x4010, o29x6627, o29x6646, o29x6619, o29x4505, o29x6485, o29x6473, o29x4506, o29x4507,
   o29x6662, o29x6663, o29x6639, o29x6664, o29x4455, o29x4384, o29x6665, o29x3998, o29x4447,
   o29x6654, o29x4027, o29x6666, o29x4514, o29x4516, o29x4441, o29x4440, o29x6633, o29x6667,
   o29x4401, o29x4518, o29x4015, o29x6625, o29x4055] q29x5f2_part_0045 q29x5f2_part_0046
    q29x5f2_part_0059 q29x5f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0074 : Tree := (.leaf [o29x6201, o29x6245, o29x3767,
    o29x3889, o29x6668, o29x6621])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0075 : Tree := (.leaf
    [o29x6201,o29x6245,o29x3767,o29x3889,o29x6668,o29x6437,o29x6621,o29x4541])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0076 : Tree := (.leaf
    [o29x6201,o29x6353,o29x3767,o29x6668,o29x6437,o29x6686,o29x6476,o29x4546,o29x4577])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0077 : Tree := (.leaf [o29x6332,o29x6437,o29x6687,o29x6476])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0078 : Tree := (.split [o29x6590, o29x6626, o29x4362,
    o29x3818, o29x4368, o29x6683, o29x6646, o29x6597, o29x6475,
   o29x6645, o29x4524, o29x4593, o29x4386, o29x6684, o29x6685, o29x6377, o29x6505, o29x4517,
   o29x4401, o29x4557] q29x5f2_part_0074 q29x5f2_part_0075 q29x5f2_part_0076 q29x5f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0079 : Tree := (.leaf [o29x6590, o29x4368, o29x6475,
    o29x6645, o29x4524, o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0080 : Tree := (.leaf [o29x6590,o29x4151])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0081 : Tree := (.leaf
    [o29x6232,o29x4151,o29x4106,o29x6475,o29x6645,o29x4524,o29x4585])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0082 : Tree := (.leaf
    [o29x6590,o29x4368,o29x4151,o29x6475,o29x6645,o29x4524,o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0083 : Tree := (.split [o29x6201, o29x6249, o29x3829,
    o29x3767, o29x6437, o29x3818, o29x6686, o29x4936,
   o29x6683, o29x4551, o29x4541, o29x6476, o29x4384, o29x4546, o29x6685, o29x4577, o29x6688,
   o29x4399] q29x5f2_part_0079 q29x5f2_part_0080 q29x5f2_part_0081 q29x5f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0084 : Tree := (.leaf [o29x3829, o29x4368,
   o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0085 : Tree := (.leaf [o29x6201,o29x4141])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0086 : Tree := (.leaf [o29x3829,o29x4141])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0087 : Tree := (.leaf [o29x4141,o29x4368,o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0088 : Tree := (.split [o29x6332, o29x6249, o29x6668,
    o29x6437, o29x4936, o29x6683, o29x4151, o29x4581,
   o29x6485, o29x6597, o29x6475, o29x6645, o29x6476, o29x6505] q29x5f2_part_0084 q29x5f2_part_0085
    q29x5f2_part_0086 q29x5f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0089 : Tree := (.leaf [o29x6590, o29x6626, o29x6313,
   o29x4914])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0090 : Tree := (.leaf
    [o29x6590,o29x6626,o29x6668,o29x6683,o29x4914,o29x4517])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0091 : Tree := (.leaf [o29x4199,o29x4151])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0092 : Tree := (.leaf [o29x4199,o29x4327,o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0093 : Tree := (.split [o29x6332, o29x4203, o29x4368,
    o29x4936, o29x4760, o29x6597, o29x6475, o29x6463,
   o29x4593, o29x4772, o29x6476, o29x4386, o29x6377] q29x5f2_part_0089 q29x5f2_part_0090
    q29x5f2_part_0091 q29x5f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0094 : Tree := (.split [o29x3977,
   o29x3947, o29x3950, o29x4273, o29x3918, o29x3873, o29x3815, o29x3980, o29x4090, o29x6338,
   o29x4450, o29x6661, o29x6614, o29x6341, o29x4301, o29x4370, o29x4371, o29x4035, o29x4528,
   o29x4019, o29x4507, o29x6349, o29x4574, o29x6662, o29x4575, o29x6670, o29x4552, o29x6360,
   o29x6483, o29x3874, o29x4554, o29x6363, o29x6682, o29x6625, o29x4055, o29x6674] q29x5f2_part_0078
    q29x5f2_part_0083 q29x5f2_part_0088 q29x5f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0095 : Tree := (.leaf [o29x4450, o29x6437,
   o29x6206, o29x6354, o29x6632, o29x3874, o29x4250, o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0096 : Tree := (.leaf
    [o29x4141,o29x6206,o29x6354,o29x6632,o29x3874,o29x4250,o29x6671,o29x6415,o29x4548])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0097 : Tree := (.leaf
    [o29x4141,o29x4142,o29x6437,o29x4301,o29x4106,o29x4250,o29x4585,o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0098 : Tree := (.leaf [o29x4141, o29x4450, o29x6437,
    o29x4301, o29x4106, o29x6475, o29x6360, o29x3874,
   o29x4585, o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0099 : Tree := (.split [o29x6201, o29x6232, o29x3980]
    q29x5f2_part_0095 q29x5f2_part_0096 q29x5f2_part_0097 q29x5f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0100 : Tree := (.leaf [o29x3980, o29x6204, o29x6206])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0101 : Tree := (.leaf [o29x4039,o29x3980,o29x6204,o29x6206])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0102 : Tree := (.leaf [o29x4039,o29x4140,o29x4342,o29x3881])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0103 : Tree := (.leaf [o29x4140,o29x3980,o29x4301])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0104 : Tree := (.split [o29x6201, o29x6232, o29x4141,
    o29x4142, o29x3943, o29x3893, o29x6632, o29x4250,
   o29x6415, o29x4548] q29x5f2_part_0100 q29x5f2_part_0101 q29x5f2_part_0102 q29x5f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0105 : Tree := (.leaf [o29x3980, o29x4213, o29x6475,
    o29x4250, o29x6685, o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0106 : Tree := (.leaf [o29x4213,o29x3881,o29x4250,o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0107 : Tree := (.leaf
    [o29x4213,o29x3881,o29x4250,o29x6685,o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0108 : Tree := (.leaf [o29x6332,o29x3980,o29x4213,o29x6475])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0109 : Tree := (.split [o29x6201, o29x6298, o29x4140,
    o29x4141, o29x4142, o29x6437, o29x4301, o29x3893,
   o29x4342] q29x5f2_part_0105 q29x5f2_part_0106 q29x5f2_part_0107 q29x5f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0110 : Tree := (.leaf [o29x6201, o29x6232, o29x3874,
    o29x6671])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0111 : Tree := (.leaf [o29x6201,o29x6232,o29x4140,o29x3893])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0112 : Tree := (.leaf [o29x6332,o29x4140,o29x4142,o29x4213])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0113 : Tree := (.leaf [o29x6332,o29x4142,o29x4213,o29x6557])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0114 : Tree := (.split [o29x4141, o29x3980, o29x6437,
    o29x4301, o29x4371, o29x4106, o29x4579, o29x4574,
   o29x6475, o29x6360, o29x4585, o29x6685] q29x5f2_part_0110 q29x5f2_part_0111 q29x5f2_part_0112
    q29x5f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0115 : Tree := (.split [o29x3977, o29x3947, o29x3950,
    o29x6249, o29x4273, o29x3829, o29x3918, o29x3873,
   o29x3767, o29x3938, o29x6668, o29x6500, o29x6661, o29x6614, o29x6689, o29x6341, o29x6686,
   o29x6460, o29x4936, o29x4215, o29x4035, o29x4528, o29x4451, o29x6683, o29x4151, o29x4038,
   o29x6646, o29x4581, o29x6485, o29x3963, o29x4507, o29x6645, o29x4575, o29x4551, o29x4552,
   o29x4541, o29x6483, o29x6476, o29x3998, o29x4546, o29x6505, o29x4517, o29x4399, o29x4401,
   o29x4518, o29x4055] q29x5f2_part_0099 q29x5f2_part_0104 q29x5f2_part_0109 q29x5f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0117 : Tree := (.leaf [o29x3829])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0120 : Tree := (.split [o29x3980, o29x4371,
   o29x4035, o29x4574, o29x3998] q29x5f2_part_0116 q29x5f2_part_0117 q29x5f2_part_0118
    q29x5f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0121 : Tree := (.leaf [o29x3980,o29x4507])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0122 : Tree := (.leaf [o29x4507,o29x4250,o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0123 : Tree := (.leaf [o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0124 : Tree := (.leaf [o29x3980])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0125 : Tree := (.split [o29x3829,o29x4152,o29x3998,o29x4909]
    q29x5f2_part_0121 q29x5f2_part_0122 q29x5f2_part_0123 q29x5f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0126 : Tree := (.leaf [o29x3980,o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0127 : Tree := (.leaf [o29x3829,o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0128 : Tree := (.leaf [o29x4201,o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0129 : Tree := (.leaf [o29x4201,o29x3980])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0130 : Tree := (.split [o29x4885,o29x4909] q29x5f2_part_0126
    q29x5f2_part_0127 q29x5f2_part_0128 q29x5f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0131 : Tree := (.leaf [o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0132 : Tree := (.leaf [o29x3998,o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0133 : Tree := (.leaf [o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0134 : Tree := (.leaf [o29x6299])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0135 : Tree := (.split [o29x4201,o29x3980,o29x4371,o29x4574]
    q29x5f2_part_0131 q29x5f2_part_0132 q29x5f2_part_0133 q29x5f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0136 : Tree := (.split [o29x3977, o29x6332, o29x4138,
    o29x3950, o29x6249, o29x4273, o29x4203, o29x6353,
   o29x4141, o29x3918, o29x4142, o29x3873, o29x3938, o29x4301, o29x4213, o29x4215, o29x4528,
   o29x4451, o29x4151, o29x4581, o29x4867, o29x6485, o29x4926, o29x6475, o29x6645, o29x6483,
   o29x6476, o29x4921, o29x6557, o29x6411, o29x6371, o29x4193] q29x5f2_part_0120 q29x5f2_part_0125
    q29x5f2_part_0130 q29x5f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0137 : Tree := (.leaf [o29x4327, o29x4344])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0138 : Tree := (.leaf [o29x4151])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0139 : Tree := (.leaf [o29x4327,o29x4151,o29x4926])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0140 : Tree := (.leaf [o29x4327,o29x4344])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0141 : Tree := (.split [o29x3977, o29x4199, o29x3950,
    o29x4201, o29x6299,
   o29x6341, o29x4368, o29x4035] q29x5f2_part_0137 q29x5f2_part_0138 q29x5f2_part_0139
    q29x5f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0142 : Tree := (.leaf [o29x4201, o29x4368, o29x6474])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0143 : Tree := (.leaf [o29x4142,o29x6474])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0144 : Tree := (.leaf [o29x4201,o29x4142,o29x4213])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0145 : Tree := (.leaf [o29x4201,o29x6299,o29x4368,o29x6474])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0146 : Tree := (.split [o29x3977, o29x3950, o29x6249,
    o29x4141, o29x4035, o29x4151, o29x6274, o29x6485,
   o29x4926, o29x6557, o29x6411] q29x5f2_part_0142 q29x5f2_part_0143 q29x5f2_part_0144
    q29x5f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0147 : Tree := (.leaf [o29x4327,
   o29x4035])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0148 : Tree := (.leaf [o29x4141,o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0149 : Tree := (.leaf [o29x4368])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0150 : Tree := (.leaf [o29x4327])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0151 : Tree := (.split [o29x3977, o29x3950, o29x6249,
    o29x4201, o29x4142, o29x6299, o29x4092, o29x4151,
   o29x4867, o29x6485, o29x6358, o29x6474, o29x4926, o29x6486, o29x6411] q29x5f2_part_0147
    q29x5f2_part_0148 q29x5f2_part_0149 q29x5f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0152 : Tree := (.leaf [o29x3977, o29x4344])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0153 : Tree := (.leaf [o29x3977,o29x4151,o29x4926])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0154 : Tree := (.leaf [o29x6305,o29x4151,o29x4926])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0155 : Tree := (.leaf [o29x6305,o29x4768,o29x6314])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0156 : Tree := (.split [o29x4199, o29x4327, o29x4018,
    o29x3950, o29x4201, o29x6299, o29x4450, o29x4091,
   o29x6341, o29x6616, o29x4368, o29x6488, o29x4129] q29x5f2_part_0152 q29x5f2_part_0153
    q29x5f2_part_0154 q29x5f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0157 : Tree := (.split [o29x6332, o29x4138, o29x4273,
    o29x4203, o29x6353, o29x3918, o29x3980, o29x4004,
   o29x4090, o29x6338, o29x3938, o29x6500, o29x6390, o29x6340, o29x6382, o29x6308, o29x4301,
   o29x4527, o29x4150, o29x4936, o29x4371, o29x6450, o29x4451, o29x6351, o29x4760, o29x6349,
   o29x4574, o29x6475, o29x6463, o29x6483, o29x4772, o29x6476, o29x4520, o29x4554, o29x4914,
   o29x6377, o29x6345, o29x6385, o29x4917, o29x6447, o29x4932, o29x6690, o29x6480, o29x6435,
   o29x4193, o29x4556, o29x6613] q29x5f2_part_0141 q29x5f2_part_0146 q29x5f2_part_0151
    q29x5f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0158 : Tree := (.split [o29x6297, o29x6347, o29x3978,
    o29x6451, o29x6335, o29x4087, o29x6458, o29x6303,
   o29x6676, o29x6355, o29x4050, o29x6484, o29x6431, o29x4407, o29x4486, o29x4526, o29x4505,
   o29x6669, o29x6482, o29x4488, o29x6603, o29x6497, o29x4241, o29x4116, o29x6477, o29x6605,
   o29x6478, o29x4562, o29x6640, o29x6501, o29x6677, o29x4389, o29x4481, o29x4119, o29x4563,
   o29x3944, o29x4564, o29x6678, o29x6389, o29x4567, o29x4568, o29x6679, o29x6455, o29x6466,
   o29x6467, o29x6386, o29x6680, o29x4535, o29x6330, o29x6681, o29x4015] q29x5f2_part_0094
    q29x5f2_part_0115 q29x5f2_part_0136 q29x5f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0160 : Tree := (.leaf [o29x6351])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0161 : Tree := (.leaf [o29x4327,o29x6351])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0162 : Tree := (.leaf [o29x4348,o29x6351])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0163 : Tree := (.split [o29x6352, o29x3812, o29x6591,
    o29x3814, o29x6701, o29x6342, o29x4503, o29x4896, o29x4384,
   o29x6702] q29x5f2_part_0159 q29x5f2_part_0160 q29x5f2_part_0161 q29x5f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0164 : Tree := (.leaf [o29x3977, o29x4896, o29x6622])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0165 : Tree := (.leaf [o29x3977,o29x6451,o29x4896,o29x6622])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0166 : Tree := (.leaf [o29x3977,o29x4327,o29x4138,o29x6622])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0167 : Tree := (.leaf [o29x4327,o29x4052,o29x6342])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0168 : Tree := (.split [o29x6352, o29x3812, o29x3873,
    o29x6591, o29x4503, o29x6351, o29x4384, o29x6702] q29x5f2_part_0164 q29x5f2_part_0165
    q29x5f2_part_0166 q29x5f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0169 : Tree := (.leaf [o29x6352,
   o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0170 : Tree := (.leaf [o29x6347,o29x6703])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0171 : Tree := (.leaf [o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0172 : Tree := (.leaf [o29x6347,o29x6352])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0173 : Tree := (.split [o29x6297, o29x4327, o29x4138,
    o29x4052, o29x3873, o29x4370, o29x6317] q29x5f2_part_0169 q29x5f2_part_0170 q29x5f2_part_0171
    q29x5f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0174 : Tree := (.leaf [o29x4384,o29x6702])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0175 : Tree := (.leaf [o29x6310,o29x4384,o29x6702])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0176 : Tree := (.leaf [o29x4138])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0177 : Tree := (.leaf [o29x6310])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0178 : Tree := (.split
    [o29x6297,o29x4327,o29x6352,o29x3812,o29x6342,o29x4503] q29x5f2_part_0174 q29x5f2_part_0175
    q29x5f2_part_0176 q29x5f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0179 : Tree := (.split [o29x6332, o29x4199, o29x6590,
    o29x4201,
   o29x4402, o29x6635, o29x4088, o29x4602, o29x4042, o29x6484, o29x4605, o29x6307, o29x6615,
   o29x4210, o29x6308, o29x6561, o29x4100, o29x4368, o29x4527, o29x4369, o29x4407, o29x6348,
   o29x6641, o29x3989, o29x6509, o29x4325, o29x4607, o29x4453, o29x6506, o29x4379, o29x6482,
   o29x6572, o29x6533, o29x6539, o29x6624, o29x4360, o29x4382, o29x6550, o29x4536, o29x4790,
   o29x6605, o29x6478, o29x6564, o29x4564, o29x4882, o29x6698, o29x6699, o29x6700] q29x5f2_part_0163
    q29x5f2_part_0168 q29x5f2_part_0173 q29x5f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0180 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0181 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0182 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0183 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0184 : Tree := (.split [o29x3977, o29x6332, o29x4327,
    o29x3817,
   o29x4453, o29x6601, o29x6687, o29x6550, o29x4384, o29x6612] q29x5f2_part_0180 q29x5f2_part_0181
    q29x5f2_part_0182 q29x5f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0185 : Tree := (.leaf [o29x4327, o29x6298, o29x4010])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0186 : Tree := (.leaf
    [o29x6201,o29x6245,o29x3889,o29x4553,o29x3817,o29x4010,o29x6669,o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0187 : Tree := (.leaf [o29x6332,o29x6509,o29x6463])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0188 : Tree := (.leaf [o29x6332,o29x4199,o29x4327])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0189 : Tree := (.split [o29x3977, o29x3950, o29x6626,
    o29x3815, o29x6431, o29x6661, o29x3818, o29x6614,
   o29x4453, o29x4379, o29x6706, o29x6601, o29x6687, o29x6640, o29x4481, o29x4535, o29x6625]
    q29x5f2_part_0185 q29x5f2_part_0186 q29x5f2_part_0187 q29x5f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0190 : Tree := (.leaf [o29x3977,o29x6332,o29x4199,o29x4327])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0191 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0192 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0193 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0194 : Tree := (.leaf [o29x4211,o29x6550,o29x6703])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0195 : Tree := (.split [o29x6332, o29x4199, o29x4327,
    o29x4203, o29x6570, o29x6615, o29x4210, o29x6308,
   o29x6533, o29x6539, o29x4382] q29x5f2_part_0191 q29x5f2_part_0192 q29x5f2_part_0193
    q29x5f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0196 : Tree := (.split [o29x6297, o29x6347, o29x4138,
    o29x6590, o29x3978, o29x6451, o29x3873, o29x4344,
   o29x6355, o29x4301, o29x4368, o29x4527, o29x4407, o29x4486, o29x4370, o29x4371, o29x4019,
   o29x6351, o29x4526, o29x6482, o29x6645, o29x6572, o29x4484, o29x6623, o29x6704, o29x6624,
   o29x4116, o29x6478, o29x4389, o29x4119, o29x4511, o29x4608, o29x6705, o29x6480, o29x6386,
   o29x6682, o29x4401, o29x6681, o29x4015] q29x5f2_part_0184 q29x5f2_part_0189 q29x5f2_part_0190
    q29x5f2_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0197 : Tree := (.leaf [o29x4382, o29x6550])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0199 : Tree := (.leaf [o29x4091])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0200 : Tree := (.leaf [o29x4382])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0201 : Tree := (.split [o29x6590, o29x6539, o29x6478]
    q29x5f2_part_0197 q29x5f2_part_0198 q29x5f2_part_0199 q29x5f2_part_0200)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0202 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0203 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0204 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0205 : Tree := (.leaf [o29x4091])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0206 : Tree := (.split [o29x6590,o29x6478] q29x5f2_part_0202
    q29x5f2_part_0203 q29x5f2_part_0204 q29x5f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0207 : Tree := (.leaf [o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0208 : Tree := (.leaf [o29x6476])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0209 : Tree := (.leaf [o29x6314,o29x6476])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0210 : Tree := (.leaf [o29x6314,o29x4934])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0211 : Tree := (.split [o29x4091,o29x6305,o29x6482,o29x4535]
    q29x5f2_part_0207 q29x5f2_part_0208 q29x5f2_part_0209 q29x5f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0212 : Tree := (.leaf [o29x6590,o29x4382])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0213 : Tree := (.leaf [o29x6590])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0214 : Tree := (.leaf [o29x6346])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0215 : Tree := (.leaf [o29x6346])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0216 : Tree := (.split
    [o29x4091,o29x6305,o29x6314,o29x6482,o29x4535,o29x4533] q29x5f2_part_0212 q29x5f2_part_0213
    q29x5f2_part_0214 q29x5f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0217 : Tree := (.split [o29x6332, o29x4199, o29x6297,
    o29x4327, o29x6347, o29x4138, o29x3978, o29x4201,
   o29x6451, o29x4203, o29x6336, o29x6299, o29x4344, o29x6303, o29x6382, o29x6355, o29x6484,
   o29x6342, o29x4210, o29x4211, o29x6308, o29x4368, o29x4527, o29x4150, o29x4407, o29x6310,
   o29x4371, o29x6312, o29x6313, o29x6351, o29x4760, o29x4526, o29x4520, o29x4116, o29x6477,
   o29x4119, o29x4608, o29x6386, o29x4129] q29x5f2_part_0201 q29x5f2_part_0206 q29x5f2_part_0211
    q29x5f2_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0218 : Tree := (.leaf [o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0219 : Tree := (.leaf [o29x3812])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0220 : Tree := (.leaf [o29x6347])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0221 : Tree := (.leaf [o29x6333])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0222 : Tree := (.split [o29x6352, o29x6590, o29x6701,
    o29x4098,
   o29x6550] q29x5f2_part_0218 q29x5f2_part_0219 q29x5f2_part_0220 q29x5f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0223 : Tree := (.leaf [o29x6352])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0227 : Tree := (.split [o29x6347, o29x6590, o29x4203,
    o29x6484, o29x6615, o29x4211, o29x6539, o29x6550,
   o29x6478] q29x5f2_part_0223 q29x5f2_part_0224 q29x5f2_part_0225 q29x5f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0228 : Tree := (.leaf [o29x6590, o29x4091, o29x6305,
    o29x6484, o29x6539])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0229 : Tree := (.leaf [o29x6590,o29x4091,o29x6305,o29x6484])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0230 : Tree := (.leaf
    [o29x6333,o29x4091,o29x6305,o29x6484,o29x6346])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0231 : Tree := (.leaf
    [o29x6333,o29x4091,o29x6305,o29x4207,o29x6348,o29x6346])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0232 : Tree := (.split [o29x6347, o29x4052, o29x4203,
    o29x6339, o29x4211, o29x4527, o29x6314, o29x4520,
   o29x4535] q29x5f2_part_0228 q29x5f2_part_0229 q29x5f2_part_0230 q29x5f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0233 : Tree := (.leaf [o29x6352, o29x6590, o29x6484])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0234 : Tree := (.leaf [o29x6352,o29x6590,o29x6484])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0235 : Tree := (.leaf
    [o29x4091,o29x6305,o29x4207,o29x4520,o29x6346,o29x4535])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0236 : Tree := (.leaf [o29x6352,o29x6379,o29x4520])
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0237 : Tree := (.split [o29x6347, o29x6333, o29x4052,
    o29x4098, o29x4211, o29x6348, o29x4280, o29x6550] q29x5f2_part_0233 q29x5f2_part_0234
    q29x5f2_part_0235 q29x5f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0238 : Tree := (.split [o29x6332, o29x4199, o29x6297,
    o29x4327, o29x4138, o29x4201, o29x4402, o29x4140,
   o29x6336, o29x6299, o29x4087, o29x4088, o29x4602, o29x4605, o29x6342, o29x4210, o29x6308,
   o29x4100, o29x4368, o29x4369, o29x6310, o29x4371, o29x6450, o29x6312, o29x6641, o29x6313,
   o29x6351, o29x4102, o29x3989, o29x4526, o29x4379, o29x6482, o29x4382, o29x6317, o29x6396,
   o29x4119, o29x6385, o29x6393, o29x4129] q29x5f2_part_0222 q29x5f2_part_0227 q29x5f2_part_0232
    q29x5f2_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0239 : Tree := (.split [o29x4018, o29x4501, o29x4273,
    o29x6335, o29x6337, o29x3981, o29x4362, o29x6592,
   o29x4090, o29x6338, o29x4450, o29x4489, o29x6691, o29x6341, o29x4366, o29x6616, o29x4270,
   o29x6488, o29x4101, o29x4214, o29x4528, o29x4451, o29x6357, o29x6620, o29x4490, o29x6644,
   o29x6692, o29x6597, o29x6349, o29x6647, o29x6531, o29x4494, o29x6518, o29x4575, o29x4524,
   o29x6360, o29x4488, o29x6483, o29x4593, o29x3874, o29x4558, o29x6344, o29x4417, o29x6642,
   o29x4386, o29x4554, o29x4001, o29x6377, o29x6345, o29x4563, o29x4597, o29x6324, o29x4795,
   o29x6693, o29x6387, o29x6694, o29x6548, o29x6695, o29x6696, o29x6697, o29x4229, o29x6369,
   o29x6634, o29x4556, o29x4399, o29x4518] q29x5f2_part_0179 q29x5f2_part_0196 q29x5f2_part_0217
    q29x5f2_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x5f2_part_0240 : Tree := (.split [] q29x5f2_part_0044 q29x5f2_part_0073
    q29x5f2_part_0158 q29x5f2_part_0239)

/-- Generated certificate tree. -/
noncomputable def q29x5f2 : Tree := q29x5f2_part_0240
theorem okq29x5f2 : (covered 29 dirs29 (2, 5, 5) (0, 1, 0) (1, 0, 1) q29x5f2 |||
  (sunMask% [
      "b0000024z71/60004z20/20101008000402z44/24z25/1z109/81z23/4010041z17/1z31/2z57/",
      "80024z16/24z27/1az24/a02z24/8010000004z33/9z38/4z22/60080424000002000024800000",
      "000109z36/1000000001200000008001z21/123018000400000e4000000000448a8z12/8080122",
      "000000400020200068000000014z12/2z14/4248z11/24z15/f34z27/92000005100c002000680",
      "000002z10/1z108/6080009000000001200120000048z28/10009z12/24z31/1z26/1z47/8z35/",
      "2c000000cz12/20000004008e00000000011dz45/100000000068004z11/120005004030az20/4",
      "0e68z42/d0090000001404z15/240000008211042z18/1a451z21/80000000800004z10/a00000",
      "000088z278/2z13/1z1359/200028z77/1z25/10004z23/1z217/1z83/304z22/81z54/808z22/",
      "30042z36/800100002z33/4z175/4z44/2z20/20002z12/4z78/4z12/4a000240000001000008z",
      "11/2200240000000012z45/2001000004z37/2z78/400981z22/4z46/408000000002z22/10000",
      "2z39/1z164/1z10/418z79/2z84/4z224/8z379/281z46/1020000004z905/4008az16/11dz48/",
      "7z10/d0002z21/80018z17/3z59/1z161/808z32/4z65/4011800023z43/6z10/8z26/8z20/2z1",
      "00/1z223/11z49/4z135/81z94/4z44/c44z57/44444z36/1z194/440048a8000105z21/245z43",
      "/2000115000002a0000204z76/88z20/8z583/az48/4z899/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
