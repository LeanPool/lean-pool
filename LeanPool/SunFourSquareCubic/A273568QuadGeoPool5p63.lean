/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p63 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool63` for the quad geo pool5p63 case. -/
noncomputable abbrev gPool5p63_pool63_part_0000 : BasePool := (.leaf ⟨((6295, 1790, -370), (82,
    1049,
    6470), (1826, -6218, 985)), 4, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0001 : BasePool := (.leaf ⟨((-4999, -4118, -1010), (4090,
    -5095, 530),
    (-1118, -226, 6455)), 4, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0002 : BasePool := (.node gPool5p63_pool63_part_0000
    gPool5p63_pool63_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0003 : BasePool := (.leaf ⟨((5945, -2570, -1010), (-1850,
    -1927,
    -5986), (2050, 5714, -2473)), 4, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0004 : BasePool := (.leaf ⟨((1895, 1430, -6110), (4030,
    4615, 2330),
    (4810, -4430, 455)), 2, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0005 : BasePool := (.node gPool5p63_pool63_part_0003
    gPool5p63_pool63_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0006 : BasePool := (.node gPool5p63_pool63_part_0002
    gPool5p63_pool63_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0007 : BasePool := (.leaf ⟨((-1437, -4320, -4716),
    (-5616,
    3165, -1188), (3060, 3780, -4395)), 0, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0008 : BasePool := (.leaf ⟨((2695, -5558, -2194), (2890,
    3319,
    -4858), (5230, 1030, 3815)), 2, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0009 : BasePool := (.node gPool5p63_pool63_part_0007
    gPool5p63_pool63_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0010 : BasePool := (.leaf ⟨((-503, -3754, 5350), (3946,
    4103,
    3250), (-5210, 3470, 1945)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0011 : BasePool := (.leaf ⟨((-6215, -1570, -1370),
    (-1906,
    6025,
    1742), (842, 2050, -6169)), 3, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0012 : BasePool := (.node gPool5p63_pool63_part_0010
    gPool5p63_pool63_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0013 : BasePool := (.node gPool5p63_pool63_part_0009
    gPool5p63_pool63_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0014 : BasePool := (.node gPool5p63_pool63_part_0006
    gPool5p63_pool63_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0015 : BasePool := (.leaf ⟨((-1609, -3638,
    -5210), (5770, 1415, -2770), (2662, -5266, 2855)), 4, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0016 : BasePool := (.leaf ⟨((-599, 3682, 5390),
    (770, -5335, 3730), (6482, 974, 55)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0017 : BasePool := (.node gPool5p63_pool63_part_0015
    gPool5p63_pool63_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0018 : BasePool := (.leaf ⟨((-3305, -4690, 3170),
    (-4310, -295, -4930), (3670, -4570, -2935)), 4, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0019 : BasePool := (.leaf ⟨((-4825, 250, -4430),
    (1570, -6025, -2050), (-4150, -2570, 4375)), 4, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0020 : BasePool := (.node gPool5p63_pool63_part_0018
    gPool5p63_pool63_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0021 : BasePool := (.node gPool5p63_pool63_part_0017
    gPool5p63_pool63_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0022 : BasePool := (.leaf ⟨((-3305,
    -5150, -2350), (5570, -2473, -2414), (1010, -3214, 5623)), 2, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0023 : BasePool := (.leaf ⟨((-4759,
    -3962, 2150), (-790, -2345, -6070), (4438, -4666, 1225)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0024 : BasePool := (.node gPool5p63_pool63_part_0022
    gPool5p63_pool63_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0025 : BasePool := (.leaf ⟨((-4345, -4010, -2830),
    (-2998,
    5161, -2710), (3886, -502, -5255)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0026 : BasePool := (.leaf ⟨((6295, -1030, 1510), (-1654,
    -905, 6278), (-778, -6410, -1129)), 3, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0027 : BasePool := (.node gPool5p63_pool63_part_0025
    gPool5p63_pool63_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0028 : BasePool := (.node gPool5p63_pool63_part_0024
    gPool5p63_pool63_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0029 : BasePool := (.node gPool5p63_pool63_part_0021
    gPool5p63_pool63_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0030 : BasePool := (.node gPool5p63_pool63_part_0014
    gPool5p63_pool63_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0031 : BasePool := (.leaf ⟨((2759, -2570, -5362), (-4138,
    3415, -3766), (4270, 4970, -185)),
    3, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0032 : BasePool := (.leaf ⟨((-2473, 4090, -4486), (-1370,
    -5095, -3890), (-5914, -530, 2777)), 3, 3,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0033 : BasePool := (.node gPool5p63_pool63_part_0031
    gPool5p63_pool63_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0034 : BasePool := (.leaf ⟨((3815, 5230, -1030), (5278,
    -3529, 1630), (746, -1778, -6265)), 3,
    4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0035 : BasePool := (.leaf ⟨((2695, 5558, 2194), (-2890,
    3319, -4858), (-5230, 1030, 3815)), 3, 5, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0036 : BasePool := (.node gPool5p63_pool63_part_0034
    gPool5p63_pool63_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0037 : BasePool := (.node gPool5p63_pool63_part_0033
    gPool5p63_pool63_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0038 : BasePool := (.leaf ⟨((-5335, -3338, -1834), (3130,
    -5641, 1162), (-2170, 70, 6185)),
    3, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0039 : BasePool := (.leaf ⟨((3193, -3526, -4510), (3526,
    -2857, 4730), (-4510, -4730, 505)), 4, 1,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0040 : BasePool := (.node gPool5p63_pool63_part_0038
    gPool5p63_pool63_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0041 : BasePool := (.leaf ⟨((5353, 530, 3746), (-1010,
    6455,
    530), (-3646, -1010, 5353)), 4, 3,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0042 : BasePool := (.leaf ⟨((-4745, -2998, 3386), (-4310,
    1511, -4702), (1370, -5630, -3065)), 4, 5, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0043 : BasePool := (.node gPool5p63_pool63_part_0041
    gPool5p63_pool63_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0044 : BasePool := (.node gPool5p63_pool63_part_0040
    gPool5p63_pool63_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0045 : BasePool := (.node gPool5p63_pool63_part_0037
    gPool5p63_pool63_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0046 : BasePool := (.leaf ⟨((2855, 2770, -5210), (-4030,
    5143, 526), (4310, 2974,
    3943)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0047 : BasePool := (.leaf ⟨((-6055, 2290, 1030), (2450,
    5977, 1114), (-550, 1414, -6377)),
    4, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0048 : BasePool := (.node gPool5p63_pool63_part_0046
    gPool5p63_pool63_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0049 : BasePool := (.leaf ⟨((-2681, 1210, 5858), (-4858,
    3305, -2906), (-3490, -5530,
    -455)), 2, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0050 : BasePool := (.leaf ⟨((-1015, 622, 6446), (6430,
    -679,
    1078), (770, 6490, -505)), 3,
    5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0051 : BasePool := (.node gPool5p63_pool63_part_0049
    gPool5p63_pool63_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0052 : BasePool := (.node gPool5p63_pool63_part_0048
    gPool5p63_pool63_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0053 : BasePool := (.leaf ⟨((3645, 4920, 2340), (5112,
    -2115, -3516), (-1884, 3780,
    -5013)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0054 : BasePool := (.leaf ⟨((5095, 2878, 2954), (2290,
    -5879, 1778), (3430, -350, -5575)),
    2, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0055 : BasePool := (.node gPool5p63_pool63_part_0053
    gPool5p63_pool63_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0056 : BasePool := (.leaf ⟨((3865, -3130, 4270), (-4502,
    839, 4690), (-2786, -5698, -1655)),
    3, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0057 : BasePool := (.leaf ⟨((4391, -4262, -2350), (-4790,
    -4345, -1070), (-862, 2434, -6025)), 3,
    1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0058 : BasePool := (.node gPool5p63_pool63_part_0056
    gPool5p63_pool63_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0059 : BasePool := (.node gPool5p63_pool63_part_0055
    gPool5p63_pool63_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0060 : BasePool := (.node gPool5p63_pool63_part_0052
    gPool5p63_pool63_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0061 : BasePool := (.node gPool5p63_pool63_part_0045
    gPool5p63_pool63_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0062 : BasePool := (.node gPool5p63_pool63_part_0030
    gPool5p63_pool63_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0063 : BasePool := (.leaf ⟨((-4105, -1190, -4970), (1190,
    5977, -2414), (4970, -2414, -3527)), 4, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0064 : BasePool := (.leaf ⟨((-2681, -4858, -3490), (1210,
    3305, -5530), (5858, -2906, -455)), 4, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0065 : BasePool := (.node gPool5p63_pool63_part_0063
    gPool5p63_pool63_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0066 : BasePool := (.leaf ⟨((-185, -3766, 5362), (4970,
    3415, 2570), (-4270, 4138, 2759)), 3, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0067 : BasePool := (.leaf ⟨((5945, -2486, 1202), (2570,
    6025,
    -250), (-1010, 698, 6439)), 3, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0068 : BasePool := (.node gPool5p63_pool63_part_0066
    gPool5p63_pool63_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0069 : BasePool := (.node gPool5p63_pool63_part_0065
    gPool5p63_pool63_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0070 : BasePool := (.leaf ⟨((-3625, 4250, 3430),
    (1078, -3479, 5450), (5354, 3578, 1225)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0071 : BasePool := (.leaf ⟨((5335, -3130, -2170), (-3338,
    -5641, -70), (-1834, 1162, -6185)), 4, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0072 : BasePool := (.node gPool5p63_pool63_part_0070
    gPool5p63_pool63_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0073 : BasePool := (.leaf ⟨((985, 4730, 4430), (6362,
    -1559, 250), (1234, 4262, -4825)), 4, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0074 : BasePool := (.leaf ⟨((-1437, -5616, 3060), (-4320,
    3165,
    3780), (-4716, -1188, -4395)), 0, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0075 : BasePool := (.node gPool5p63_pool63_part_0073
    gPool5p63_pool63_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0076 : BasePool := (.node gPool5p63_pool63_part_0072
    gPool5p63_pool63_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0077 : BasePool := (.node gPool5p63_pool63_part_0069
    gPool5p63_pool63_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0078 : BasePool := (.leaf ⟨((-4873, -3886,
    -2030), (-3886, 2423, 4690), (-2030, 4690, -4105)), 2, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0079 : BasePool := (.leaf ⟨((2809, -5462,
    -2290), (-1370, -3065, 5630), (-5762, -1934, -2455)), 2, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0080 : BasePool := (.node gPool5p63_pool63_part_0078
    gPool5p63_pool63_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0081 : BasePool := (.leaf ⟨((2455,
    4990, 3470), (-5630, 457, 3326), (2290, -4226, 4457)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0082 : BasePool := (.leaf ⟨((2855, -4310,
    -4030), (-4118, 1751, -4790), (4226, 4618, -1945)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0083 : BasePool := (.node gPool5p63_pool63_part_0081
    gPool5p63_pool63_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0084 : BasePool := (.node gPool5p63_pool63_part_0080
    gPool5p63_pool63_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0085 : BasePool := (.leaf ⟨((-4825, 1234, 4262), (-4430,
    -985, -4730), (-250, -6362, 1559)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0086 : BasePool := (.leaf ⟨((2695, 3878, 4546), (4010,
    -4871, 1778), (4430, 2050, -4375)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0087 : BasePool := (.node gPool5p63_pool63_part_0085
    gPool5p63_pool63_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0088 : BasePool := (.leaf ⟨((-5495, 770, 3490), (-1070,
    5753, -2954), (-3410, -3046, -4697)), 3, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0089 : BasePool := (.leaf ⟨((2167, 4130, -4606), (5950,
    -55,
    2750), (1694, -5090, -3767)), 4, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0090 : BasePool := (.node gPool5p63_pool63_part_0088
    gPool5p63_pool63_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0091 : BasePool := (.node gPool5p63_pool63_part_0087
    gPool5p63_pool63_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0092 : BasePool := (.node gPool5p63_pool63_part_0084
    gPool5p63_pool63_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0093 : BasePool := (.node gPool5p63_pool63_part_0077
    gPool5p63_pool63_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0094 : BasePool := (.leaf ⟨((-2057, 5126, 3530), (3974,
    3943, -3410), (-4790, 1070, -4345)),
    4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0095 : BasePool := (.leaf ⟨((295, 842, 6494), (4310,
    -4919,
    442), (4930, 4250, -775)), 4, 6, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0096 : BasePool := (.node gPool5p63_pool63_part_0094
    gPool5p63_pool63_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0097 : BasePool := (.leaf ⟨((-4985, 1030, 4130), (3514,
    4585, 3098), (-2402, 4570, -4039)), 2, 3, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0098 : BasePool := (.leaf ⟨((-3625, -5354, -1078), (3430,
    -1225, -5450), (4250, -3578, 3479)), 3, 6, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0099 : BasePool := (.node gPool5p63_pool63_part_0097
    gPool5p63_pool63_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0100 : BasePool := (.node gPool5p63_pool63_part_0096
    gPool5p63_pool63_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0101 : BasePool := (.leaf ⟨((-4649, 170, -4618), (-3418,
    -4535, 3274), (-3110, 4730, 3305)),
    4, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0102 : BasePool := (.leaf ⟨((-343, -5174, -4010), (-3626,
    -3193, 4430), (-5450, 2450, -2695)), 4,
    1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0103 : BasePool := (.node gPool5p63_pool63_part_0101
    gPool5p63_pool63_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0104 : BasePool := (.leaf ⟨((-2329, -5822, 1910), (1730,
    -2585, -5770), (5878, -1546, 2455)),
    3, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0105 : BasePool := (.leaf ⟨((3575, -4430, -3250), (1826,
    4615, -4282), (5182, 1430, 3751)), 3, 2,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0106 : BasePool := (.node gPool5p63_pool63_part_0104
    gPool5p63_pool63_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0107 : BasePool := (.node gPool5p63_pool63_part_0103
    gPool5p63_pool63_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0108 : BasePool := (.node gPool5p63_pool63_part_0100
    gPool5p63_pool63_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0109 : BasePool := (.leaf ⟨((425, -5294, 3842), (-1570,
    3655, 5210), (-6350,
    -1258, -1031)), 3, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0110 : BasePool := (.leaf ⟨((667, 1840, 6256), (-6256,
    1955,
    92), (-1840, -5980,
    1955)), 1, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0111 : BasePool := (.node gPool5p63_pool63_part_0109
    gPool5p63_pool63_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0112 : BasePool := (.leaf ⟨((-195, -3960, -5220), (5544,
    -2883, 1980), (-3492,
    -4356, 3435)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0113 : BasePool := (.leaf ⟨((2787, 5580, -2016), (4716,
    -3435, -2988), (-3600, -180,
    -5475)), 0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0114 : BasePool := (.node gPool5p63_pool63_part_0112
    gPool5p63_pool63_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0115 : BasePool := (.node gPool5p63_pool63_part_0111
    gPool5p63_pool63_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0116 : BasePool := (.leaf ⟨((2935, 4930, -3170), (5678,
    -3271, 170),
    (-1454, -2822, -5735)), 1, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0117 : BasePool := (.leaf ⟨((-3977, -2186, -4730), (86,
    -5977, 2690),
    (-5210, 1570, 3655)), 1, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0118 : BasePool := (.node gPool5p63_pool63_part_0116
    gPool5p63_pool63_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0119 : BasePool := (.leaf ⟨((-985, -2830, -5830), (706,
    5815,
    -2942), (6442, -1070, -569)), 1, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0120 : BasePool := (.leaf ⟨((4265, 4430, 2270), (-3746,
    4825, -2378),
    (-3278, 250, 5671)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0121 : BasePool := (.node gPool5p63_pool63_part_0119
    gPool5p63_pool63_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0122 : BasePool := (.node gPool5p63_pool63_part_0118
    gPool5p63_pool63_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0123 : BasePool := (.node gPool5p63_pool63_part_0115
    gPool5p63_pool63_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0124 : BasePool := (.node gPool5p63_pool63_part_0108
    gPool5p63_pool63_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0125 : BasePool := (.node gPool5p63_pool63_part_0093
    gPool5p63_pool63_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0126 : BasePool := (.node gPool5p63_pool63_part_0062
    gPool5p63_pool63_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0127 : BasePool := (.leaf ⟨((-2567, 2890, -5294), (-5990,
    -1895, 1870), (-706, 5570, 3383)), 1, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0128 : BasePool := (.leaf ⟨((3113, 4766, -3250), (-2434,
    -2263, -5650), (-5230, 3890, 695)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0129 : BasePool := (.node gPool5p63_pool63_part_0127
    gPool5p63_pool63_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0130 : BasePool := (.leaf ⟨((-5641, 3338, -70), (3130,
    5335,
    2170), (1162, 1834, -6185)), 1, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0131 : BasePool := (.leaf ⟨((-2567, 706, -5990), (5294,
    3383, -1870), (2890, -5570, -1895)), 1, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0132 : BasePool := (.node gPool5p63_pool63_part_0130
    gPool5p63_pool63_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0133 : BasePool := (.node gPool5p63_pool63_part_0129
    gPool5p63_pool63_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0134 : BasePool := (.leaf ⟨((-6377, 286, -1490), (1214,
    4823, -4270), (910, -4430, -4745)), 1, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0135 : BasePool := (.leaf ⟨((-5977, -1114, 2450), (-1414,
    6377, -550), (-2290, -1030, -6055)), 1, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0136 : BasePool := (.node gPool5p63_pool63_part_0134
    gPool5p63_pool63_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0137 : BasePool := (.leaf ⟨((-5095, -4090, 530), (-4118,
    4999, -1010), (226, -1118, -6455)), 1, 4, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0138 : BasePool := (.leaf ⟨((-6055, 770, 2390), (-2050,
    2087, -5866), (-1450, -6166, -1687)), 1, 6, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0139 : BasePool := (.node gPool5p63_pool63_part_0137
    gPool5p63_pool63_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0140 : BasePool := (.node gPool5p63_pool63_part_0136
    gPool5p63_pool63_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0141 : BasePool := (.node gPool5p63_pool63_part_0133
    gPool5p63_pool63_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0142 : BasePool := (.leaf ⟨((6025, -698, -2486), (-250,
    -6439, 1202), (-2570, -1010,
    -5945)), 1, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0143 : BasePool := (.leaf ⟨((1687, 5866, 2390), (6166,
    -2087, 770), (1450, 2050, -6055)),
    2, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0144 : BasePool := (.node gPool5p63_pool63_part_0142
    gPool5p63_pool63_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0145 : BasePool := (.leaf ⟨((1511, 3050, 5602), (6298,
    -1625, -814), (1010, 5570, -3305)),
    2, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0146 : BasePool := (.leaf ⟨((425, 6158, 2206), (-6350,
    919,
    -1342), (-1570, -2050, 6025)), 2, 6, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0147 : BasePool := (.node gPool5p63_pool63_part_0145
    gPool5p63_pool63_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0148 : BasePool := (.node gPool5p63_pool63_part_0144
    gPool5p63_pool63_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0149 : BasePool := (.leaf ⟨((601, 6518, -350), (1190,
    -455,
    -6430), (-6418, 526, -1225)), 3,
    1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0150 : BasePool := (.leaf ⟨((-5575, 3430, 350), (2954,
    5095,
    -2878), (-1778, -2290, -5879)), 3, 2, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0151 : BasePool := (.node gPool5p63_pool63_part_0149
    gPool5p63_pool63_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0152 : BasePool := (.leaf ⟨((-6407, -1210, -674), (1030,
    -6295, 1510), (-926, 1370, 6343)), 3, 3, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0153 : BasePool := (.leaf ⟨((-4087, 3166, -4030), (-2434,
    3337, 5090), (4510, 4670, -905)), 3, 4, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0154 : BasePool := (.node gPool5p63_pool63_part_0152
    gPool5p63_pool63_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0155 : BasePool := (.node gPool5p63_pool63_part_0151
    gPool5p63_pool63_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0156 : BasePool := (.node gPool5p63_pool63_part_0148
    gPool5p63_pool63_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0157 : BasePool := (.node gPool5p63_pool63_part_0141
    gPool5p63_pool63_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0158 : BasePool := (.leaf ⟨((6407, -926, -1030), (674,
    6343,
    -1510), (1210,
    1370, 6295)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0159 : BasePool := (.leaf ⟨((-3047, 3446, -4670), (5654,
    2953, -1510), (1310, -4730,
    -4345)), 3, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0160 : BasePool := (.node gPool5p63_pool63_part_0158
    gPool5p63_pool63_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0161 : BasePool := (.leaf ⟨((-3481, -5042, 2330), (-5410,
    2455, -2770), (1258,
    -3394, -5465)), 3, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0162 : BasePool := (.leaf ⟨((359, 2638, 5990), (5630,
    2935,
    -1630), (-3338, 5234,
    -2105)), 3, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0163 : BasePool := (.node gPool5p63_pool63_part_0161
    gPool5p63_pool63_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0164 : BasePool := (.node gPool5p63_pool63_part_0160
    gPool5p63_pool63_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0165 : BasePool := (.leaf ⟨((6439, 698, -1010), (250,
    -6025,
    -2570),
    (-1202, 2486, -5945)), 3, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0166 : BasePool := (.leaf ⟨((6185, 70, -2170), (1162,
    -5641,
    3130), (-1834,
    -3338, -5335)), 3, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0167 : BasePool := (.node gPool5p63_pool63_part_0165
    gPool5p63_pool63_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0168 : BasePool := (.leaf ⟨((-2345, -2458, -5606),
    (-5110,
    -2519, 3242),
    (-3370, 5530, -1015)), 3, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0169 : BasePool := (.leaf ⟨((-4615, 4030, -2330), (4402,
    2711, -4030),
    (-1514, -4402, -4615)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0170 : BasePool := (.node gPool5p63_pool63_part_0168
    gPool5p63_pool63_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0171 : BasePool := (.node gPool5p63_pool63_part_0167
    gPool5p63_pool63_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0172 : BasePool := (.node gPool5p63_pool63_part_0164
    gPool5p63_pool63_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0173 : BasePool := (.leaf ⟨((1415, 6070, -2030),
    (2954, 1225, 5722), (5678, -2150, -2471)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0174 : BasePool := (.leaf ⟨((2953, -1510, 5654), (4730,
    4345, -1310), (-3446, 4670, 3047)), 4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0175 : BasePool := (.node gPool5p63_pool63_part_0173
    gPool5p63_pool63_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0176 : BasePool := (.leaf ⟨((4535, -170, -4730), (-2186,
    5735, -2302), (4198, 3170, 3911)), 4, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0177 : BasePool := (.leaf ⟨((3065, 3430, -4670), (4934,
    1225,
    4138), (3038, -5450, -2009)), 4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0178 : BasePool := (.node gPool5p63_pool63_part_0176
    gPool5p63_pool63_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0179 : BasePool := (.node gPool5p63_pool63_part_0175
    gPool5p63_pool63_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0180 : BasePool := (.leaf ⟨((-5063, -1030, 4034),
    (-3670, -1895, -5090), (1966, -6190, 887)), 4, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0181 : BasePool := (.leaf ⟨((4871, 4222, -1190), (4130,
    -3815, 3370), (1478, -3254, -5495)), 4, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0182 : BasePool := (.node gPool5p63_pool63_part_0180
    gPool5p63_pool63_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0183 : BasePool := (.leaf ⟨((-6089, -1498, 1910),
    (1030, -6265, -1630), (2198, -1214, 6055)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0184 : BasePool := (.leaf ⟨((2087, 3934, 4810), (-2834,
    -3913, 4430), (5530, -3490, 455)), 4, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0185 : BasePool := (.node gPool5p63_pool63_part_0183
    gPool5p63_pool63_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0186 : BasePool := (.node gPool5p63_pool63_part_0182
    gPool5p63_pool63_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0187 : BasePool := (.node gPool5p63_pool63_part_0179
    gPool5p63_pool63_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0188 : BasePool := (.node gPool5p63_pool63_part_0172
    gPool5p63_pool63_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0189 : BasePool := (.node gPool5p63_pool63_part_0157
    gPool5p63_pool63_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0190 : BasePool := (.leaf ⟨((-3689, -5398, 470), (5110,
    -3655, -1870), (1802, -686, 6265)), 4, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0191 : BasePool := (.leaf ⟨((-3833, -2506, -4690), (5306,
    -2183, -3170), (-350, -5650, 3305)), 4, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0192 : BasePool := (.node gPool5p63_pool63_part_0190
    gPool5p63_pool63_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0193 : BasePool := (.leaf ⟨((-455, -3490, -5530), (4430,
    3913, -2834), (4810, -3934, 2087)), 4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0194 : BasePool := (.leaf ⟨((-5495, 1190, -3370), (-2710,
    -5417, 2506), (-2330, 3494, 5033)), 4, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0195 : BasePool := (.node gPool5p63_pool63_part_0193
    gPool5p63_pool63_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0196 : BasePool := (.node gPool5p63_pool63_part_0192
    gPool5p63_pool63_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0197 : BasePool := (.leaf ⟨((5735, -2822, -1454), (-170,
    -3271, 5678), (-3170, -4930, -2935)), 4, 6, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0198 : BasePool := (.leaf ⟨((-3305, 4690, -3170), (4310,
    -295, -4930), (-3670, -4570, -2935)), 1, 0, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0199 : BasePool := (.node gPool5p63_pool63_part_0197
    gPool5p63_pool63_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0200 : BasePool := (.leaf ⟨((-6439, 302, 1190), (-1070,
    1735, -6230), (-602, -6314, -1655)), 1, 4,
    8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0201 : BasePool := (.leaf ⟨((-5209, -3890, -838), (-1538,
    695, 6334), (-3670, 5230, -1465)), 3, 3, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0202 : BasePool := (.node gPool5p63_pool63_part_0200
    gPool5p63_pool63_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0203 : BasePool := (.node gPool5p63_pool63_part_0199
    gPool5p63_pool63_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0204 : BasePool := (.node gPool5p63_pool63_part_0196
    gPool5p63_pool63_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0205 : BasePool := (.leaf ⟨((6553, 146, 70), (-146, 4103,
    5110), (70, -5110, 4105)),
    3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0206 : BasePool := (.leaf ⟨((-3977, 2186, 4730), (-86,
    -5977, 2690), (5210, 1570, 3655)), 4, 4, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0207 : BasePool := (.node gPool5p63_pool63_part_0205
    gPool5p63_pool63_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0208 : BasePool := (.leaf ⟨((-2875, 3680, -4600), (-5888,
    -1955, 2116), (-184, 5060, 4163)), 1, 2,
    1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0209 : BasePool := (.leaf ⟨((-5209, 3890, -838), (1538,
    695,
    -6334), (-3670, -5230, -1465)), 1, 3, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0210 : BasePool := (.node gPool5p63_pool63_part_0208
    gPool5p63_pool63_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0211 : BasePool := (.node gPool5p63_pool63_part_0207
    gPool5p63_pool63_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0212 : BasePool := (.leaf ⟨((-1241, -4930, 4138), (1538,
    3865, 5066), (-6250, 1930, 425)),
    3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0213 : BasePool := (.leaf ⟨((4151, 3682, -3490), (4670,
    -4535, 770), (-1982, -2974, -5495)), 3, 4,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0214 : BasePool := (.node gPool5p63_pool63_part_0212
    gPool5p63_pool63_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0215 : BasePool := (.leaf ⟨((6365, 1520, 380), (1216,
    -5795,
    2812), (988, -2660, -5909)), 1, 3,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0216 : BasePool := (.leaf ⟨((1031, 1258, 6350), (5210,
    3655,
    -1570), (-3842, 5294, -425)), 3, 1, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0217 : BasePool := (.node gPool5p63_pool63_part_0215
    gPool5p63_pool63_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0218 : BasePool := (.node gPool5p63_pool63_part_0214
    gPool5p63_pool63_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0219 : BasePool := (.node gPool5p63_pool63_part_0211
    gPool5p63_pool63_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0220 : BasePool := (.node gPool5p63_pool63_part_0204
    gPool5p63_pool63_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0221 : BasePool := (.leaf ⟨((-1655, 1190, -6230), (602,
    6439, 1070), (6314,
    -302, -1735)), 3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0222 : BasePool := (.leaf ⟨((233, -106, -6550), (-6406,
    1367, -250), (1370, 6410,
    -55)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0223 : BasePool := (.node gPool5p63_pool63_part_0221
    gPool5p63_pool63_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0224 : BasePool := (.leaf ⟨((-5733, -1344, -2880), (2880,
    315, -5880), (1344, -6408,
    315)), 0, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0225 : BasePool := (.leaf ⟨((2951, 5390, 2282), (1918,
    -3305, 5326), (5530, -1730, -3065)),
    1, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0226 : BasePool := (.node gPool5p63_pool63_part_0224
    gPool5p63_pool63_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0227 : BasePool := (.node gPool5p63_pool63_part_0223
    gPool5p63_pool63_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0228 : BasePool := (.leaf ⟨((6439, -698, 1010), (-250,
    -6025, -2570), (1202, 2486,
    -5945)), 2, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0229 : BasePool := (.leaf ⟨((5161, -2330, 3302), (3802,
    4615, -2686), (-1370, 4030,
    4985)), 2, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0230 : BasePool := (.node gPool5p63_pool63_part_0228
    gPool5p63_pool63_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0231 : BasePool := (.leaf ⟨((-3913, -2834, 4430), (3934,
    2087, 4810), (-3490, 5530,
    455)), 3, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0232 : BasePool := (.leaf ⟨((839, -4502, -4690), (3130,
    -3865, 4270), (-5698, -2786, 1655)),
    3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0233 : BasePool := (.node gPool5p63_pool63_part_0231
    gPool5p63_pool63_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0234 : BasePool := (.node gPool5p63_pool63_part_0230
    gPool5p63_pool63_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0235 : BasePool := (.node gPool5p63_pool63_part_0227
    gPool5p63_pool63_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0236 : BasePool := (.leaf ⟨((6281, 142, -1870), (-1310,
    -4345, -4730),
    (-1342, 4906, -4135)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0237 : BasePool := (.leaf ⟨((667, -1840, -6256), (6256,
    1955, 92), (1840,
    -5980, 1955)), 4, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0238 : BasePool := (.node gPool5p63_pool63_part_0236
    gPool5p63_pool63_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0239 : BasePool := (.leaf ⟨((-4745, 910, -4430), (-3682,
    2951, 4550), (2626,
    5782, -1625)), 1, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0240 : BasePool := (.leaf ⟨((695, -6470, 790), (3526,
    -295,
    -5518), (5482, 1010,
    3449)), 4, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0241 : BasePool := (.node gPool5p63_pool63_part_0239
    gPool5p63_pool63_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0242 : BasePool := (.node gPool5p63_pool63_part_0238
    gPool5p63_pool63_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0243 : BasePool := (.leaf ⟨((3337, 3166, 4670), (2434,
    4087,
    -4510),
    (-5090, 4030, 905)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0244 : BasePool := (.leaf ⟨((1721, -6278, -770), (6070,
    1415, 2030), (-1778,
    -1246, 6185)), 4, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0245 : BasePool := (.node gPool5p63_pool63_part_0243
    gPool5p63_pool63_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0246 : BasePool := (.leaf ⟨((-2105, -1630, 5990), (-4670,
    4583, -394),
    (-4090, -4394, -2633)), 4, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0247 : BasePool := (.leaf ⟨((1895, -1430, 6110), (-4030,
    4615, 2330),
    (-4810, -4430, 455)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0248 : BasePool := (.node gPool5p63_pool63_part_0246
    gPool5p63_pool63_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0249 : BasePool := (.node gPool5p63_pool63_part_0245
    gPool5p63_pool63_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0250 : BasePool := (.node gPool5p63_pool63_part_0242
    gPool5p63_pool63_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0251 : BasePool := (.node gPool5p63_pool63_part_0235
    gPool5p63_pool63_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0252 : BasePool := (.node gPool5p63_pool63_part_0220
    gPool5p63_pool63_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0253 : BasePool := (.node gPool5p63_pool63_part_0189
    gPool5p63_pool63_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0254 : BasePool := (.node gPool5p63_pool63_part_0126
    gPool5p63_pool63_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0255 : BasePool := (.leaf ⟨((5355, 60, 3780), (-3780,
    189,
    5352), (-60, -6552, 189)), 0, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0256 : BasePool := (.leaf ⟨((5401, -182, -3710), (-490,
    6455, -1030), (3682, 1126, 5305)), 1, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0257 : BasePool := (.node gPool5p63_pool63_part_0255
    gPool5p63_pool63_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0258 : BasePool := (.leaf ⟨((-359, 2638, -5990), (-5630,
    2935, 1630), (3338, 5234, 2105)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0259 : BasePool := (.leaf ⟨((2777, -5914, 530), (-4486,
    -2473, -4090), (3890, 1370, -5095)), 1, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0260 : BasePool := (.node gPool5p63_pool63_part_0258
    gPool5p63_pool63_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0261 : BasePool := (.node gPool5p63_pool63_part_0257
    gPool5p63_pool63_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0262 : BasePool := (.leaf ⟨((6295, -1370, 1210), (-566,
    2665, 5962), (-1738, -5830, 2441)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0263 : BasePool := (.leaf ⟨((-5335, -1570, 3470), (-3806,
    1975, -4958), (142, -6050, -2519)), 1, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0264 : BasePool := (.node gPool5p63_pool63_part_0262
    gPool5p63_pool63_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0265 : BasePool := (.leaf ⟨((41, 5990, -2662), (4538,
    1895,
    4334), (4730, -1870, -4135)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0266 : BasePool := (.leaf ⟨((5063, -4150, -334), (-3050,
    -4055, 4150), (-2834, -3050, -5063)), 1, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0267 : BasePool := (.node gPool5p63_pool63_part_0265
    gPool5p63_pool63_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0268 : BasePool := (.node gPool5p63_pool63_part_0264
    gPool5p63_pool63_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0269 : BasePool := (.node gPool5p63_pool63_part_0261
    gPool5p63_pool63_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0270 : BasePool := (.leaf ⟨((6263, 1730, 866), (1790,
    -6295,
    -370), (734, 590, -6487)), 1,
    3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0271 : BasePool := (.leaf ⟨((1129, -6410, 778), (6278,
    905,
    -1654), (1510, 1030, 6295)), 1, 3, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0272 : BasePool := (.node gPool5p63_pool63_part_0270
    gPool5p63_pool63_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0273 : BasePool := (.leaf ⟨((3943, -3974, -3410), (-5126,
    -2057, -3530), (1070, 4790, -4345)), 1, 4,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0274 : BasePool := (.leaf ⟨((2519, -142, 6050), (3470,
    -5335, -1570), (4958, 3806, -1975)), 1, 4, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0275 : BasePool := (.node gPool5p63_pool63_part_0273
    gPool5p63_pool63_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0276 : BasePool := (.node gPool5p63_pool63_part_0272
    gPool5p63_pool63_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0277 : BasePool := (.leaf ⟨((-3911, 4198, -3170), (-4730,
    -4535, -170), (-2302, 2186, 5735)),
    1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0278 : BasePool := (.leaf ⟨((5815, 2830, -1070), (3022,
    -5321, 2350), (146, -2578, -6025)), 1, 4, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0279 : BasePool := (.node gPool5p63_pool63_part_0277
    gPool5p63_pool63_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0280 : BasePool := (.leaf ⟨((-1895, 2722, -5654), (-5090,
    -4121, -278), (-3670, 4310, 3305)), 1, 5,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0281 : BasePool := (.leaf ⟨((-1625, 3682, -5174), (6350,
    1001, -1282), (70, -5330, -3815)), 1, 5, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0282 : BasePool := (.node gPool5p63_pool63_part_0280
    gPool5p63_pool63_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0283 : BasePool := (.node gPool5p63_pool63_part_0279
    gPool5p63_pool63_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0284 : BasePool := (.node gPool5p63_pool63_part_0276
    gPool5p63_pool63_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0285 : BasePool := (.node gPool5p63_pool63_part_0269
    gPool5p63_pool63_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0286 : BasePool := (.leaf ⟨((-2855, 4030, -4310), (2770,
    5143, 2974), (5210,
    -526, -3943)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0287 : BasePool := (.leaf ⟨((-5945, -2750, 250), (2050,
    -4793, -3974), (1850,
    -3526, 5207)), 1, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0288 : BasePool := (.node gPool5p63_pool63_part_0286
    gPool5p63_pool63_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0289 : BasePool := (.leaf ⟨((-1289, 3898, -5110), (-6250,
    -1975, 70),
    (-1498, 4886, 4105)), 2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0290 : BasePool := (.leaf ⟨((-3833, 2506, -4690), (-5306,
    -2183, 3170),
    (-350, 5650, 3305)), 2, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0291 : BasePool := (.node gPool5p63_pool63_part_0289
    gPool5p63_pool63_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0292 : BasePool := (.node gPool5p63_pool63_part_0288
    gPool5p63_pool63_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0293 : BasePool := (.leaf ⟨((3479, -4690, -2978), (5522,
    3305, 1246), (610, -3170, 5705)), 2, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0294 : BasePool := (.leaf ⟨((5063, -1030, -4034), (-3670,
    1895,
    -5090), (1966, 6190, 887)), 2, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0295 : BasePool := (.node gPool5p63_pool63_part_0293
    gPool5p63_pool63_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0296 : BasePool := (.leaf ⟨((-4391, 2638, -4090), (530,
    5735,
    3130), (4838, 1766, -4055)), 2, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0297 : BasePool := (.leaf ⟨((-695, -1538, -6334), (-3890,
    5209,
    -838), (5230, 3670, -1465)), 2, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0298 : BasePool := (.node gPool5p63_pool63_part_0296
    gPool5p63_pool63_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0299 : BasePool := (.node gPool5p63_pool63_part_0295
    gPool5p63_pool63_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0300 : BasePool := (.node gPool5p63_pool63_part_0292
    gPool5p63_pool63_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0301 : BasePool := (.leaf ⟨((-4633, -2294,
    -4030), (-2294, -3817, 4810), (-4030, 4810, 1895)), 3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0302 : BasePool := (.leaf ⟨((2567, 706, 5990),
    (5294, -3383, -1870), (2890, 5570, -1895)), 3, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0303 : BasePool := (.node gPool5p63_pool63_part_0301
    gPool5p63_pool63_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0304 : BasePool := (.leaf ⟨((-2471, 2150,
    -5678), (5722, -1225, -2954), (-2030, -6070, -1415)), 3, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0305 : BasePool := (.leaf ⟨((-1687, 1450,
    -6166), (-2390, -6055, -770), (-5866, 2050, 2087)), 3, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0306 : BasePool := (.node gPool5p63_pool63_part_0304
    gPool5p63_pool63_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0307 : BasePool := (.node gPool5p63_pool63_part_0303
    gPool5p63_pool63_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0308 : BasePool := (.leaf ⟨((5335, -3718, 826), (2170,
    1799,
    -5918), (3130, 5090, 2695)), 3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0309 : BasePool := (.leaf ⟨((-4345,
    -1310, -4730), (142, 6281, -1870), (4906, -1342, -4135)), 4, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0310 : BasePool := (.node gPool5p63_pool63_part_0308
    gPool5p63_pool63_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0311 : BasePool := (.leaf ⟨((-6551, -70, 218), (218,
    -3815,
    5326), (70, 5330, 3815)), 4, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0312 : BasePool := (.leaf ⟨((-4105,
    -3122, -4046), (-3010, 5671, -1322), (4130, 1030, -4985)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0313 : BasePool := (.node gPool5p63_pool63_part_0311
    gPool5p63_pool63_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0314 : BasePool := (.node gPool5p63_pool63_part_0310
    gPool5p63_pool63_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0315 : BasePool := (.node gPool5p63_pool63_part_0307
    gPool5p63_pool63_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0316 : BasePool := (.node gPool5p63_pool63_part_0300
    gPool5p63_pool63_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0317 : BasePool := (.node gPool5p63_pool63_part_0285
    gPool5p63_pool63_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0318 : BasePool := (.leaf ⟨((6215, 1906, -842), (1570,
    -6025, -2050), (-1370, 1742, -6169)),
    4, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0319 : BasePool := (.leaf ⟨((-4345, 4846, 778), (3730,
    2585,
    4730), (3190, 3578, -4471)), 4, 5,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0320 : BasePool := (.node gPool5p63_pool63_part_0318
    gPool5p63_pool63_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0321 : BasePool := (.leaf ⟨((-6439, -302, 1190), (1070,
    1735, 6230), (-602, 6314, -1655)), 3, 1,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0322 : BasePool := (.leaf ⟨((3655, 5210, -1570), (1258,
    1031, 6350), (5294, -3842, -425)), 4, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0323 : BasePool := (.node gPool5p63_pool63_part_0321
    gPool5p63_pool63_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0324 : BasePool := (.node gPool5p63_pool63_part_0320
    gPool5p63_pool63_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0325 : BasePool := (.leaf ⟨((887, 4034, -5090), (-1966,
    5063, 3670), (6190, 1030, 1895)), 2, 4, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0326 : BasePool := (.leaf ⟨((1687, 6334, 50), (5134,
    -1337,
    -3850), (-3710, 1030, -5305)), 2, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0327 : BasePool := (.node gPool5p63_pool63_part_0325
    gPool5p63_pool63_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0328 : BasePool := (.leaf ⟨((5495, -1070, 3410), (2330,
    5815, -1930), (-2710, 2830, 5255)), 3, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0329 : BasePool := (.leaf ⟨((6281, -142, -1870), (1310,
    -4345, 4730), (-1342, -4906, -4135)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0330 : BasePool := (.node gPool5p63_pool63_part_0328
    gPool5p63_pool63_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0331 : BasePool := (.node gPool5p63_pool63_part_0327
    gPool5p63_pool63_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0332 : BasePool := (.node gPool5p63_pool63_part_0324
    gPool5p63_pool63_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0333 : BasePool := (.leaf ⟨((-503, 3754, -5350), (-3946,
    4103, 3250), (5210, 3470, 1945)),
    2, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0334 : BasePool := (.leaf ⟨((-1289, 6098, -2030), (-610,
    1945, 6230), (6398, 1414, 185)), 3, 1, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0335 : BasePool := (.node gPool5p63_pool63_part_0333
    gPool5p63_pool63_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0336 : BasePool := (.leaf ⟨((4825, -250, 4430), (2378,
    5671,
    -2270), (-3746, 3278, 4265)), 4, 4, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0337 : BasePool := (.leaf ⟨((697, 4046, 5110), (6146,
    1303,
    -1870), (-2170, 4990, -3655)), 3, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0338 : BasePool := (.node gPool5p63_pool63_part_0336
    gPool5p63_pool63_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0339 : BasePool := (.node gPool5p63_pool63_part_0335
    gPool5p63_pool63_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0340 : BasePool := (.leaf ⟨((-425, 1930, 6250), (6350,
    1625,
    -70), (-1570, 6050, -1975)), 1, 0, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0341 : BasePool := (.leaf ⟨((405, 1260, -6420), (6540,
    99,
    432), (180, -6432, -1251)), 0, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0342 : BasePool := (.node gPool5p63_pool63_part_0340
    gPool5p63_pool63_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0343 : BasePool := (.leaf ⟨((-839, -4502, 4690), (3130,
    3865, 4270), (-5698, 2786, 1655)), 1, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0344 : BasePool := (.leaf ⟨((1927, -4814, -4010), (-4286,
    -4073, 2830), (-4570, 1790, -4345)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0345 : BasePool := (.node gPool5p63_pool63_part_0343
    gPool5p63_pool63_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0346 : BasePool := (.node gPool5p63_pool63_part_0342
    gPool5p63_pool63_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0347 : BasePool := (.node gPool5p63_pool63_part_0339
    gPool5p63_pool63_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0348 : BasePool := (.node gPool5p63_pool63_part_0332
    gPool5p63_pool63_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0349 : BasePool := (.leaf ⟨((-4345, -3190, -3730), (-778,
    -4471, 4730), (-4846, 3578,
    2585)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0350 : BasePool := (.leaf ⟨((1751, -4310, -4618), (4118,
    -2855, 4226), (-4790, -4030,
    1945)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0351 : BasePool := (.node gPool5p63_pool63_part_0349
    gPool5p63_pool63_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0352 : BasePool := (.leaf ⟨((1687, 50, 6334), (-3710,
    -5305,
    1030), (5134, -3850,
    -1337)), 3, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0353 : BasePool := (.leaf ⟨((6215, 2038, 434), (470, -41,
    -6538), (-2030, 6230, -185)),
    3, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0354 : BasePool := (.node gPool5p63_pool63_part_0352
    gPool5p63_pool63_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0355 : BasePool := (.node gPool5p63_pool63_part_0351
    gPool5p63_pool63_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0356 : BasePool := (.leaf ⟨((-2455, -3470, 4990), (6046,
    -1945, 1622), (622, 5210,
    3929)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0357 : BasePool := (.leaf ⟨((-4345, 4010, -2830), (1310,
    -2695, -5830), (-4730, -4430,
    985)), 1, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0358 : BasePool := (.node gPool5p63_pool63_part_0356
    gPool5p63_pool63_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0359 : BasePool := (.leaf ⟨((-1755, -1560, -6120), (-216,
    6363, -1560), (6312,
    -216, -1755)), 0, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0360 : BasePool := (.leaf ⟨((4249, -2390, -4382), (-118,
    5705, -3226), (4990, 2170,
    3655)), 1, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0361 : BasePool := (.node gPool5p63_pool63_part_0359
    gPool5p63_pool63_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0362 : BasePool := (.node gPool5p63_pool63_part_0358
    gPool5p63_pool63_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0363 : BasePool := (.node gPool5p63_pool63_part_0355
    gPool5p63_pool63_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0364 : BasePool := (.leaf ⟨((775, 2350, 6070), (-5938,
    2759,
    -310),
    (-2666, -5462, 2455)), 1, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0365 : BasePool := (.leaf ⟨((-3515, 4408, 3344), (5320,
    3781, 608), (-1520,
    3040, -5605)), 2, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0366 : BasePool := (.node gPool5p63_pool63_part_0364
    gPool5p63_pool63_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0367 : BasePool := (.leaf ⟨((5495, 1070, -3410), (-2330,
    5815, -1930),
    (2710, 2830, 5255)), 2, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0368 : BasePool := (.leaf ⟨((939, 5220, -3852), (-6300,
    -195, -1800), (-1548,
    3960, 4989)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0369 : BasePool := (.node gPool5p63_pool63_part_0367
    gPool5p63_pool63_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0370 : BasePool := (.node gPool5p63_pool63_part_0366
    gPool5p63_pool63_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0371 : BasePool := (.leaf ⟨((2787, 3600, 4716), (2016,
    -5475, 2988),
    (5580, 180, -3435)), 0, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0372 : BasePool := (.leaf ⟨((3767, -4594, -2770), (3694,
    -233, 5410), (-3890,
    -4670, 2455)), 1, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0373 : BasePool := (.node gPool5p63_pool63_part_0371
    gPool5p63_pool63_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0374 : BasePool := (.leaf ⟨((2167, 4606, -4130), (1694,
    3767, 5090), (5950,
    -2750, 55)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0375 : BasePool := (.leaf ⟨((6343, -926, -1370), (-674,
    -6407, 1210), (-1510, -1030,
    -6295)), 1, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0376 : BasePool := (.node gPool5p63_pool63_part_0374
    gPool5p63_pool63_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0377 : BasePool := (.node gPool5p63_pool63_part_0373
    gPool5p63_pool63_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0378 : BasePool := (.node gPool5p63_pool63_part_0370
    gPool5p63_pool63_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0379 : BasePool := (.node gPool5p63_pool63_part_0363
    gPool5p63_pool63_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0380 : BasePool := (.node gPool5p63_pool63_part_0348
    gPool5p63_pool63_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0381 : BasePool := (.node gPool5p63_pool63_part_0317
    gPool5p63_pool63_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0382 : BasePool := (.leaf ⟨((-3065,
    -4670, 3430), (3038, 2009, 5450), (-4934, 4138, 1225)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0383 : BasePool := (.leaf ⟨((3305, 5630,
    590), (-4286, 2935, -3998), (-3698, 1630, 5161)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0384 : BasePool := (.node gPool5p63_pool63_part_0382
    gPool5p63_pool63_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0385 : BasePool := (.leaf ⟨((4039, 4270,
    2902), (-5102, 3865, 1414), (-790, -3130, 5705)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0386 : BasePool := (.leaf ⟨((-6551, 70, -218),
    (-218, -3815, 5326), (-70, 5330, 3815)), 1, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0387 : BasePool := (.node gPool5p63_pool63_part_0385
    gPool5p63_pool63_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0388 : BasePool := (.node gPool5p63_pool63_part_0384
    gPool5p63_pool63_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0389 : BasePool := (.leaf ⟨((569, 1490,
    -6358), (-4958, -4055, -1394), (-4250, 4930, 775)), 1, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0390 : BasePool := (.leaf ⟨((4937, -3130,
    2966), (-1910, 2455, 5770), (-3866, -5210, 937)), 1, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0391 : BasePool := (.node gPool5p63_pool63_part_0389
    gPool5p63_pool63_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0392 : BasePool := (.leaf ⟨((2455, 1030,
    -5990), (5914, -1895, 2098), (-1402, -6190, -1639)), 1, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0393 : BasePool := (.leaf ⟨((1639, 4150,
    -4802), (-4298, 4375, 2314), (4670, 2570, 3815)), 1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0394 : BasePool := (.node gPool5p63_pool63_part_0392
    gPool5p63_pool63_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0395 : BasePool := (.node gPool5p63_pool63_part_0391
    gPool5p63_pool63_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0396 : BasePool := (.node gPool5p63_pool63_part_0388
    gPool5p63_pool63_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0397 : BasePool := (.leaf ⟨((743, -3274, 5630), (-6074,
    -2393, -590), (2350, -5150, -3305)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0398 : BasePool := (.leaf ⟨((-1897, 746, 6230), (554,
    6503,
    -610), (-6250, 350, -1945)), 1, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0399 : BasePool := (.node gPool5p63_pool63_part_0397
    gPool5p63_pool63_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0400 : BasePool := (.leaf ⟨((1175, -742, -6406), (-4550,
    4519, -1358), (4570, 4690, 295)), 1, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0401 : BasePool := (.leaf ⟨((-1225,
    -5722, 2954), (-2150, -2471, -5678), (6070, -2030, -1415)), 1, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0402 : BasePool := (.node gPool5p63_pool63_part_0400
    gPool5p63_pool63_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0403 : BasePool := (.node gPool5p63_pool63_part_0399
    gPool5p63_pool63_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0404 : BasePool := (.leaf ⟨((-3415, -4774, 2918), (-2570,
    4375, 4150), (-4970, 1018, -4151)), 1, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0405 : BasePool := (.leaf ⟨((1895, -118, -6274), (-2890,
    5801, -982), (5570, 3050, 1625)), 1, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0406 : BasePool := (.node gPool5p63_pool63_part_0404
    gPool5p63_pool63_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0407 : BasePool := (.leaf ⟨((-1945, -1414, 6098), (-6230,
    -185, -2030), (610, -6398, -1289)), 1, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0408 : BasePool := (.leaf ⟨((5815, -1622, 2554), (-2330,
    1129, 6022), (-1930, -6250, 425)), 1, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0409 : BasePool := (.node gPool5p63_pool63_part_0407
    gPool5p63_pool63_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0410 : BasePool := (.node gPool5p63_pool63_part_0406
    gPool5p63_pool63_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0411 : BasePool := (.node gPool5p63_pool63_part_0403
    gPool5p63_pool63_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0412 : BasePool := (.node gPool5p63_pool63_part_0396
    gPool5p63_pool63_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0413 : BasePool := (.leaf ⟨((-4985, 1654, 3922), (1370,
    -5095, 3890), (4030, 3778, 3529)),
    1, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0414 : BasePool := (.leaf ⟨((-5945, -1010, -2570), (2050,
    2473, -5714), (1850, -5986, -1927)), 1,
    6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0415 : BasePool := (.node gPool5p63_pool63_part_0413
    gPool5p63_pool63_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0416 : BasePool := (.leaf ⟨((-1559, -4262, 4730), (-250,
    -4825, -4430), (6362, -1234, 985)),
    2, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0417 : BasePool := (.leaf ⟨((3529, 3922, 3890), (4030,
    -4985, 1370), (3778, 1654, -5095)), 2, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0418 : BasePool := (.node gPool5p63_pool63_part_0416
    gPool5p63_pool63_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0419 : BasePool := (.node gPool5p63_pool63_part_0415
    gPool5p63_pool63_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0420 : BasePool := (.leaf ⟨((1367, 3110, -5606), (5770,
    -3095, -310), (-2794, -4870,
    -3383)), 2, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0421 : BasePool := (.leaf ⟨((-5705, 790, -3130), (-2902,
    -4039, 4270), (-1414, 5102,
    3865)), 2, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0422 : BasePool := (.node gPool5p63_pool63_part_0420
    gPool5p63_pool63_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0423 : BasePool := (.leaf ⟨((905, 5294, -3758), (-4670,
    -2105, -4090), (-4510, 3242,
    3481)), 2, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0424 : BasePool := (.leaf ⟨((4375, -4298, -2314), (-4150,
    -1639, -4802), (2570, 4670,
    -3815)), 2, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0425 : BasePool := (.node gPool5p63_pool63_part_0423
    gPool5p63_pool63_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0426 : BasePool := (.node gPool5p63_pool63_part_0422
    gPool5p63_pool63_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0427 : BasePool := (.node gPool5p63_pool63_part_0419
    gPool5p63_pool63_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0428 : BasePool := (.leaf ⟨((-6185, 1246, 1778), (-2030,
    -1415,
    -6070), (-770, -6278, 1721)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0429 : BasePool := (.leaf ⟨((-5335, 3338, 1834), (-3130,
    -5641,
    1162), (2170, 70, 6185)), 2, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0430 : BasePool := (.node gPool5p63_pool63_part_0428
    gPool5p63_pool63_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0431 : BasePool := (.leaf ⟨((1175, 6386, 898), (5570,
    -1465,
    3130), (3250, 202, -5689)), 2, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0432 : BasePool := (.leaf ⟨((3815, 4802, 2314), (-4670,
    1639, 4298),
    (2570, -4150, 4375)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0433 : BasePool := (.node gPool5p63_pool63_part_0431
    gPool5p63_pool63_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0434 : BasePool := (.node gPool5p63_pool63_part_0430
    gPool5p63_pool63_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0435 : BasePool := (.leaf ⟨((-1945, -6250, -350), (-2330,
    1063, -6034), (5810, -1666, -2537)), 2, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0436 : BasePool := (.leaf ⟨((1927, 2570, -5714), (-1850,
    5945, 2050), (5986, 1010, 2473)), 3, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0437 : BasePool := (.node gPool5p63_pool63_part_0435
    gPool5p63_pool63_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0438 : BasePool := (.leaf ⟨((5671, -1030, -3122), (-1322,
    4985, -4046), (3010, 4130, 4105)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0439 : BasePool := (.leaf ⟨((-295, -6470, 1010), (-3526,
    -695,
    -5482), (5518, -790, -3449)), 3, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0440 : BasePool := (.node gPool5p63_pool63_part_0438
    gPool5p63_pool63_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0441 : BasePool := (.node gPool5p63_pool63_part_0437
    gPool5p63_pool63_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0442 : BasePool := (.node gPool5p63_pool63_part_0434
    gPool5p63_pool63_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0443 : BasePool := (.node gPool5p63_pool63_part_0427
    gPool5p63_pool63_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0444 : BasePool := (.node gPool5p63_pool63_part_0412
    gPool5p63_pool63_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0445 : BasePool := (.leaf ⟨((4391, 2350, 4262), (862,
    -6025,
    2434), (4790, -1070, -4345)), 3, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0446 : BasePool := (.leaf ⟨((6025, -2206, 1342), (1570,
    425,
    -6350), (2050, 6158, 919)), 3, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0447 : BasePool := (.node gPool5p63_pool63_part_0445
    gPool5p63_pool63_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0448 : BasePool := (.leaf ⟨((-4745, 3386, 2998), (1370,
    -3065, 5630), (4310, 4702, 1511)), 3, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0449 : BasePool := (.leaf ⟨((1625, 982, -6274), (3050,
    -5801, -118), (-5570, -2890, -1895)), 3, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0450 : BasePool := (.node gPool5p63_pool63_part_0448
    gPool5p63_pool63_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0451 : BasePool := (.node gPool5p63_pool63_part_0447
    gPool5p63_pool63_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0452 : BasePool := (.leaf ⟨((-2935, -5678, 1454), (4930,
    -3271, -2822), (3170, -170, 5735)), 3, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0453 : BasePool := (.leaf ⟨((-3095, -5770, 310), (-3110,
    1367, -5606), (4870, -2794, -3383)), 3, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0454 : BasePool := (.node gPool5p63_pool63_part_0452
    gPool5p63_pool63_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0455 : BasePool := (.leaf ⟨((-4039, -2402, 4570), (-4130,
    4985, -1030), (-3098, -3514, -4585)), 4, 1, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0456 : BasePool := (.leaf ⟨((-1225, -6350, -1070), (5362,
    -1609, 3410), (-3566, -238, 5495)), 4, 1, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0457 : BasePool := (.node gPool5p63_pool63_part_0455
    gPool5p63_pool63_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0458 : BasePool := (.node gPool5p63_pool63_part_0454
    gPool5p63_pool63_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0459 : BasePool := (.node gPool5p63_pool63_part_0451
    gPool5p63_pool63_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0460 : BasePool := (.leaf ⟨((-6263, 866, 1730), (734,
    6487,
    -590), (-1790, -370,
    -6295)), 4, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0461 : BasePool := (.leaf ⟨((295, -4930, 4310), (6494,
    775,
    442), (-842, 4250, 4919)), 4,
    2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0462 : BasePool := (.node gPool5p63_pool63_part_0460
    gPool5p63_pool63_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0463 : BasePool := (.leaf ⟨((3065, -1370, -5630), (3386,
    -4745, 2998), (-4702, -4310, -1511)),
    4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0464 : BasePool := (.leaf ⟨((-2855, -2770, 5210), (-5266,
    -1415, -3638), (2662, -5770, -1609)), 4,
    2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0465 : BasePool := (.node gPool5p63_pool63_part_0463
    gPool5p63_pool63_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0466 : BasePool := (.node gPool5p63_pool63_part_0462
    gPool5p63_pool63_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0467 : BasePool := (.leaf ⟨((4727, 2350, 3886), (2750,
    -5945, 250), (3614, 1450,
    -5273)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0468 : BasePool := (.leaf ⟨((-2455, -5630, 2290), (-1934,
    3065, 5462), (-5762, 1370,
    -2809)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0469 : BasePool := (.node gPool5p63_pool63_part_0467
    gPool5p63_pool63_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0470 : BasePool := (.leaf ⟨((-1225, -5450, 3430), (3578,
    -3479, -4250), (5354,
    1078, 3625)), 4, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0471 : BasePool := (.leaf ⟨((-2471, -5722, 2030), (-2150,
    -1225, -6070), (5678,
    -2954, -1415)), 4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0472 : BasePool := (.node gPool5p63_pool63_part_0470
    gPool5p63_pool63_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0473 : BasePool := (.node gPool5p63_pool63_part_0469
    gPool5p63_pool63_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0474 : BasePool := (.node gPool5p63_pool63_part_0466
    gPool5p63_pool63_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0475 : BasePool := (.node gPool5p63_pool63_part_0459
    gPool5p63_pool63_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0476 : BasePool := (.leaf ⟨((3767, 4594, 2770),
    (-3694, -233, 5410), (3890, -4670, 2455)), 4, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0477 : BasePool := (.leaf ⟨((-4871, 1778, 4010), (-2050,
    4375, -4430), (-3878, -4546, -2695)), 4, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0478 : BasePool := (.node gPool5p63_pool63_part_0476
    gPool5p63_pool63_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0479 : BasePool := (.leaf ⟨((2777, 5914, -530),
    (4486, -2473, -4090), (-3890, 1370, -5095)), 4, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0480 : BasePool := (.leaf ⟨((-6185, 1358, 1694),
    (2030, 5431, 3058), (-770, 3410, -5545)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0481 : BasePool := (.node gPool5p63_pool63_part_0479
    gPool5p63_pool63_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0482 : BasePool := (.node gPool5p63_pool63_part_0478
    gPool5p63_pool63_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0483 : BasePool := (.leaf ⟨((-3095,
    -5626, -1318), (-4870, 1735, 4030), (-3110, 2882, -4999)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0484 : BasePool := (.leaf ⟨((-1625,
    -3682, 5174), (-6350, 1001, -1282), (-70, -5330, -3815)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0485 : BasePool := (.node gPool5p63_pool63_part_0483
    gPool5p63_pool63_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0486 : BasePool := (.leaf ⟨((1975, 5042, -3694), (6050,
    -569, 2458), (1570, -4150, -4825)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0487 : BasePool := (.leaf ⟨((3865, 4502, 2786), (3130,
    839,
    -5698), (-4270, 4690, -1655)), 4, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0488 : BasePool := (.node gPool5p63_pool63_part_0486
    gPool5p63_pool63_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0489 : BasePool := (.node gPool5p63_pool63_part_0485
    gPool5p63_pool63_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0490 : BasePool := (.node gPool5p63_pool63_part_0482
    gPool5p63_pool63_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0491 : BasePool := (.leaf ⟨((-1175, -2506, 5942), (-4570,
    4585, 1030), (-4550, -3958, -2569)), 4,
    5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0492 : BasePool := (.leaf ⟨((-3305, 590, 5630), (-5150,
    2393, -3274), (-2350, -6074, -743)), 4, 6, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0493 : BasePool := (.node gPool5p63_pool63_part_0491
    gPool5p63_pool63_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0494 : BasePool := (.leaf ⟨((5815, 2906, 842), (2330,
    -5465,
    2770), (1930, -2158, -5881)), 4, 6, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0495 : BasePool := (.leaf ⟨((1895, -338, -6266), (6110,
    1591, 1762), (1430, -6350, 775)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0496 : BasePool := (.node gPool5p63_pool63_part_0494
    gPool5p63_pool63_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0497 : BasePool := (.node gPool5p63_pool63_part_0493
    gPool5p63_pool63_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0498 : BasePool := (.leaf ⟨((-3529, -5230, 1778), (-5278,
    3815, 746), (-1630, -1030, -6265)), 1, 2,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0499 : BasePool := (.leaf ⟨((-6295, -370, 1790), (-1826,
    985, -6218), (82, -6470, -1049)), 1, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0500 : BasePool := (.node gPool5p63_pool63_part_0498
    gPool5p63_pool63_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0501 : BasePool := (.leaf ⟨((6455, -1030, -490), (1126,
    5305, 3682), (-182, -3710, 5401)), 1, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0502 : BasePool := (.leaf ⟨((-953, -6470, -446), (-4310,
    295, 4930), (-4846, 1010, -4297)), 1, 3, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0503 : BasePool := (.node gPool5p63_pool63_part_0501
    gPool5p63_pool63_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0504 : BasePool := (.node gPool5p63_pool63_part_0500
    gPool5p63_pool63_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0505 : BasePool := (.node gPool5p63_pool63_part_0497
    gPool5p63_pool63_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0506 : BasePool := (.node gPool5p63_pool63_part_0490
    gPool5p63_pool63_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0507 : BasePool := (.node gPool5p63_pool63_part_0475
    gPool5p63_pool63_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0508 : BasePool := (.node gPool5p63_pool63_part_0444
    gPool5p63_pool63_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0509 : BasePool := (.node gPool5p63_pool63_part_0381
    gPool5p63_pool63_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p63_pool63_part_0510 : BasePool := (.node gPool5p63_pool63_part_0254
    gPool5p63_pool63_part_0509)

/-- Generated certificate root. -/
noncomputable def pool63 : BasePool := gPool5p63_pool63_part_0510

theorem pool63_ok : poolValid 19 23 dirs19 dirs23 pool63 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
