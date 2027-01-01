/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool5p34 case. -/
noncomputable abbrev gPool5p34_pool34_part_0000 : BasePool := (.leaf ⟨((5705, 1414, 2902), (-3130,
    3865, 4270), (-790, -5102, 4039)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0001 : BasePool := (.leaf ⟨((-6295, -1826, 82), (370,
    -985,
    6470), (-1790, 6218, 1049)), 4, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0002 : BasePool := (.node gPool5p34_pool34_part_0000
    gPool5p34_pool34_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0003 : BasePool := (.leaf ⟨((1895, 1870, -5990), (-5570,
    3383,
    -706), (2890, 5294, 2567)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0004 : BasePool := (.leaf ⟨((-4345, -4790, -1070), (3530,
    -2057,
    -5126), (3410, -3974, 3943)), 4, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0005 : BasePool := (.node gPool5p34_pool34_part_0003
    gPool5p34_pool34_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0006 : BasePool := (.node gPool5p34_pool34_part_0002
    gPool5p34_pool34_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0007 : BasePool := (.leaf ⟨((-4055, 1490, -4930), (50,
    -6263, -1934), (-5150, -1234, 3863)), 4, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0008 : BasePool := (.leaf ⟨((-5335, -1622, -3446),
    (-3530,
    -121, 5522), (-1430, 6350, -775)), 4, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0009 : BasePool := (.node gPool5p34_pool34_part_0007
    gPool5p34_pool34_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0010 : BasePool := (.leaf ⟨((-775, -1394, 6358), (4930,
    4055, 1490), (-4250, 4958, 569)), 4, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0011 : BasePool := (.leaf ⟨((-3625, -4838, -2534),
    (-4250,
    4409,
    -2338), (3430, 350, -5575)), 4, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0012 : BasePool := (.node gPool5p34_pool34_part_0010
    gPool5p34_pool34_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0013 : BasePool := (.node gPool5p34_pool34_part_0009
    gPool5p34_pool34_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0014 : BasePool := (.node gPool5p34_pool34_part_0006
    gPool5p34_pool34_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0015 : BasePool := (.leaf ⟨((4825, 3746,
    2378), (-4430, 4265, 2270), (-250, -3278, 5671)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0016 : BasePool := (.leaf ⟨((4345, 1310, 4730),
    (4670, -3047, -3446), (1510, 5654, -2953)), 4, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0017 : BasePool := (.node gPool5p34_pool34_part_0015
    gPool5p34_pool34_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0018 : BasePool := (.leaf ⟨((4375, -2314,
    4298), (2570, -3815, -4670), (4150, 4802, -1639)), 4, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0019 : BasePool := (.leaf ⟨((-4985, 2402,
    -3514), (4130, 4039, -3098), (1030, -4570, -4585)), 4, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0020 : BasePool := (.node gPool5p34_pool34_part_0018
    gPool5p34_pool34_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0021 : BasePool := (.node gPool5p34_pool34_part_0017
    gPool5p34_pool34_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0022 : BasePool := (.leaf ⟨((4345, -3886, -2998), (2830,
    5255, -2710), (4010, 502, 5161)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0023 : BasePool := (.leaf ⟨((-5465, 818, -3526), (-3470,
    -3001, 4682), (-1030, 5770, 2935)), 4, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0024 : BasePool := (.node gPool5p34_pool34_part_0022
    gPool5p34_pool34_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0025 : BasePool := (.leaf ⟨((4375, 434, 4862), (4430,
    -3095,
    -3710), (2050, 5762, -2359)), 4, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0026 : BasePool := (.leaf ⟨((1225, -526, -6418), (6430,
    455,
    1190), (350, -6518, 601)), 4, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0027 : BasePool := (.node gPool5p34_pool34_part_0025
    gPool5p34_pool34_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0028 : BasePool := (.node gPool5p34_pool34_part_0024
    gPool5p34_pool34_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0029 : BasePool := (.node gPool5p34_pool34_part_0021
    gPool5p34_pool34_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0030 : BasePool := (.node gPool5p34_pool34_part_0014
    gPool5p34_pool34_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0031 : BasePool := (.leaf ⟨((4745, -2114, -3998), (4270,
    185, 4970), (-1490, -6202, 1511)), 4, 6,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0032 : BasePool := (.leaf ⟨((-5705, -790, -3130), (-2170,
    -3767, 4906), (-2390, 5306, 3017)), 4, 6, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0033 : BasePool := (.node gPool5p34_pool34_part_0031
    gPool5p34_pool34_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0034 : BasePool := (.leaf ⟨((-5575, 2338, -2534), (350,
    -4409, -4838), (-3430, -4250, 3625)), 4, 6,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0035 : BasePool := (.leaf ⟨((6295, 1790, -370), (1730,
    -6263, -866), (-590, 734, -6487)), 4, 6, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0036 : BasePool := (.node gPool5p34_pool34_part_0034
    gPool5p34_pool34_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0037 : BasePool := (.node gPool5p34_pool34_part_0033
    gPool5p34_pool34_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0038 : BasePool := (.leaf ⟨((-1655, -4270, -4690),
    (-4690,
    4087, -2066), (4270, 2834,
    -4087)), 4, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0039 : BasePool := (.leaf ⟨((3305, -350, 5650), (1730,
    -6167, -1394), (5390, 2194,
    -3017)), 4, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0040 : BasePool := (.node gPool5p34_pool34_part_0038
    gPool5p34_pool34_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0041 : BasePool := (.leaf ⟨((-1015, -5606, -3242), (3370,
    2345, -5110), (5530,
    -2458, 2519)), 4, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0042 : BasePool := (.leaf ⟨((-1945, -350, 6250), (5810,
    -2537, 1666), (2330, 6034,
    1063)), 4, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0043 : BasePool := (.node gPool5p34_pool34_part_0041
    gPool5p34_pool34_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0044 : BasePool := (.node gPool5p34_pool34_part_0040
    gPool5p34_pool34_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0045 : BasePool := (.node gPool5p34_pool34_part_0037
    gPool5p34_pool34_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0046 : BasePool := (.leaf ⟨((455, -2330, -6110), (-1190,
    5993,
    -2374), (6430, 1274, -7)), 4, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0047 : BasePool := (.leaf ⟨((-3065, -3682, -4474), (1730,
    4249, -4682),
    (5530, -3370, -1015)), 4, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0048 : BasePool := (.node gPool5p34_pool34_part_0046
    gPool5p34_pool34_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0049 : BasePool := (.leaf ⟨((4345, -2998, -3886), (4010,
    5161,
    502), (2830, -2710, 5255)), 4, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0050 : BasePool := (.leaf ⟨((-1625, 5174, -3682), (-70,
    -3815, -5330),
    (-6350, -1282, 1001)), 4, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0051 : BasePool := (.node gPool5p34_pool34_part_0049
    gPool5p34_pool34_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0052 : BasePool := (.node gPool5p34_pool34_part_0048
    gPool5p34_pool34_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0053 : BasePool := (.leaf ⟨((3515, 5320, 1520), (5320,
    -2755, -2660), (-1520, 2660, -5795)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0054 : BasePool := (.leaf ⟨((-475, 3800, 5320), (-5320,
    -3325, 1900), (3800, -4180, 3325)), 2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0055 : BasePool := (.node gPool5p34_pool34_part_0053
    gPool5p34_pool34_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0056 : BasePool := (.leaf ⟨((-2645, -3220, -5060),
    (-460, -5405, 3680), (-5980, 1840, 1955)), 3, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0057 : BasePool := (.leaf ⟨((855, 6270, 1710), (-6498,
    855, 114), (-114, -1710, 6327)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0058 : BasePool := (.node gPool5p34_pool34_part_0056
    gPool5p34_pool34_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0059 : BasePool := (.node gPool5p34_pool34_part_0055
    gPool5p34_pool34_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0060 : BasePool := (.node gPool5p34_pool34_part_0052
    gPool5p34_pool34_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0061 : BasePool := (.node gPool5p34_pool34_part_0045
    gPool5p34_pool34_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0062 : BasePool := (.node gPool5p34_pool34_part_0030
    gPool5p34_pool34_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0063 : BasePool := (.leaf ⟨((2645, 460, 5980), (-5980,
    -299,
    2668), (460, -6532, 299)), 4, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0064 : BasePool := (.leaf ⟨((2261,
    1900, 5852), (-5548, 3325, 1064), (-2660, -5320, 2755)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0065 : BasePool := (.node gPool5p34_pool34_part_0063
    gPool5p34_pool34_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0066 : BasePool := (.leaf ⟨((-4715,
    644, -4508), (3220, -4117, -3956), (-3220, -5060, 2645)), 3, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0067 : BasePool := (.leaf ⟨((893, -3724,
    -5320), (-3724, -4693, 2660), (-5320, 2660, -2755)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0068 : BasePool := (.node gPool5p34_pool34_part_0066
    gPool5p34_pool34_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0069 : BasePool := (.node gPool5p34_pool34_part_0065
    gPool5p34_pool34_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0070 : BasePool := (.leaf ⟨((1045, 4180, 4940), (4940,
    2717,
    -3344), (-4180, 4256, -2717)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0071 : BasePool := (.leaf ⟨((-3325, -3800, -4180),
    (-4712,
    4541, -380), (3116, 2812, -5035)), 3, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0072 : BasePool := (.node gPool5p34_pool34_part_0070
    gPool5p34_pool34_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0073 : BasePool := (.leaf ⟨((-2645, 3220, 5060), (460,
    -5405, 3680), (5980, 1840, 1955)), 2, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0074 : BasePool := (.leaf ⟨((-5635, -3220, -920), (1196,
    -253, -6440), (3128, -5704, 805)), 2, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0075 : BasePool := (.node gPool5p34_pool34_part_0073
    gPool5p34_pool34_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0076 : BasePool := (.node gPool5p34_pool34_part_0072
    gPool5p34_pool34_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0077 : BasePool := (.node gPool5p34_pool34_part_0069
    gPool5p34_pool34_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0078 : BasePool := (.leaf ⟨((5405, -2576, -2668), (-1840,
    -5957, 2024), (-3220, -920, -5635)), 3,
    5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0079 : BasePool := (.leaf ⟨((475, -152, -6536), (3800,
    5339,
    152), (5320, -3800, 475)), 1, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0080 : BasePool := (.node gPool5p34_pool34_part_0078
    gPool5p34_pool34_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0081 : BasePool := (.leaf ⟨((-4163, -5060, 184), (-2116,
    1955, 5888), (-4600, 3680, -2875)), 1, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0082 : BasePool := (.leaf ⟨((-2875, 4600, 3680), (-184,
    -4163, 5060), (5888, 2116, 1955)), 3, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0083 : BasePool := (.node gPool5p34_pool34_part_0081
    gPool5p34_pool34_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0084 : BasePool := (.node gPool5p34_pool34_part_0080
    gPool5p34_pool34_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0085 : BasePool := (.leaf ⟨((-1955, 2116, 5888), (5060,
    4163, 184), (-3680, 4600, -2875)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0086 : BasePool := (.leaf ⟨((-4715, -644, 4508), (-3220,
    -4117, -3956), (3220, -5060, 2645)), 2, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0087 : BasePool := (.node gPool5p34_pool34_part_0085
    gPool5p34_pool34_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0088 : BasePool := (.leaf ⟨((2645, -5612, -2116), (-5980,
    -2645, -460), (-460, 2116, -6187)), 3, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0089 : BasePool := (.leaf ⟨((5405, 2576, 2668), (1840,
    -5957, 2024), (3220, -920, -5635)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0090 : BasePool := (.node gPool5p34_pool34_part_0088
    gPool5p34_pool34_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0091 : BasePool := (.node gPool5p34_pool34_part_0087
    gPool5p34_pool34_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0092 : BasePool := (.node gPool5p34_pool34_part_0084
    gPool5p34_pool34_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0093 : BasePool := (.node gPool5p34_pool34_part_0077
    gPool5p34_pool34_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0094 : BasePool := (.leaf ⟨((315, 1224, 6432), (4920,
    -4293,
    576), (4320, 4800,
    -1125)), 0, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0095 : BasePool := (.leaf ⟨((-5205, -1260, -3780), (3780,
    405, -5340), (1260, -6420,
    405)), 0, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0096 : BasePool := (.node gPool5p34_pool34_part_0094
    gPool5p34_pool34_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0097 : BasePool := (.leaf ⟨((-775, 6070, 2350), (6350,
    1225,
    -1070), (-1430, 2150,
    -6025)), 4, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0098 : BasePool := (.leaf ⟨((3555, 2700, 4800), (-2220,
    5931, -1692), (-5040, -708,
    4131)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0099 : BasePool := (.node gPool5p34_pool34_part_0097
    gPool5p34_pool34_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0100 : BasePool := (.node gPool5p34_pool34_part_0096
    gPool5p34_pool34_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0101 : BasePool := (.leaf ⟨((3435, 5580, 180), (5220,
    -3285,
    2220), (1980,
    -1020, -6165)), 0, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0102 : BasePool := (.leaf ⟨((-295, -4690, -4570), (4310,
    3305, -3670), (4930,
    -3170, 2935)), 1, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0103 : BasePool := (.node gPool5p34_pool34_part_0101
    gPool5p34_pool34_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0104 : BasePool := (.leaf ⟨((2455, 1030, 5990), (-4670,
    -3815, 2570), (3890,
    -5230, -695)), 2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0105 : BasePool := (.leaf ⟨((-1735, 4030, -4870), (-6230,
    -1945, 610), (-1070, 4790,
    4345)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0106 : BasePool := (.node gPool5p34_pool34_part_0104
    gPool5p34_pool34_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0107 : BasePool := (.node gPool5p34_pool34_part_0103
    gPool5p34_pool34_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0108 : BasePool := (.node gPool5p34_pool34_part_0100
    gPool5p34_pool34_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0109 : BasePool := (.leaf ⟨((-6055, 550, 2450), (-2450,
    -2695,
    -5450), (550, -5950, 2695)), 3, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0110 : BasePool := (.leaf ⟨((2105, 6190, -470), (-5990,
    1895, -1870),
    (-1630, 1030, 6265)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0111 : BasePool := (.node gPool5p34_pool34_part_0109
    gPool5p34_pool34_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0112 : BasePool := (.leaf ⟨((-1895, 1430, 6110), (4030,
    -4615, 2330),
    (4810, 4430, 455)), 4, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0113 : BasePool := (.leaf ⟨((-4745, -4090, -1930), (1490,
    -4055, 4930), (-4270,
    3130, 3865)), 4, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0114 : BasePool := (.node gPool5p34_pool34_part_0112
    gPool5p34_pool34_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0115 : BasePool := (.node gPool5p34_pool34_part_0111
    gPool5p34_pool34_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0116 : BasePool := (.leaf ⟨((-4615, -4430, -1430),
    (-2330,
    455,
    6110), (-4030, 4810, -1895)), 4, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0117 : BasePool := (.leaf ⟨((315, 2880, 5880), (6528,
    315,
    -504),
    (-504, 5880, -2853)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0118 : BasePool := (.node gPool5p34_pool34_part_0116
    gPool5p34_pool34_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0119 : BasePool := (.leaf ⟨((-2883, -3960, -4356),
    (-5544,
    195,
    3492), (-1980, 5220, -3435)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0120 : BasePool := (.leaf ⟨((-5475, -180, -3600), (2772,
    -4395,
    -3996), (-2304, -4860, 3747)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0121 : BasePool := (.node gPool5p34_pool34_part_0119
    gPool5p34_pool34_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0122 : BasePool := (.node gPool5p34_pool34_part_0118
    gPool5p34_pool34_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0123 : BasePool := (.node gPool5p34_pool34_part_0115
    gPool5p34_pool34_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0124 : BasePool := (.node gPool5p34_pool34_part_0108
    gPool5p34_pool34_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0125 : BasePool := (.node gPool5p34_pool34_part_0093
    gPool5p34_pool34_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0126 : BasePool := (.node gPool5p34_pool34_part_0062
    gPool5p34_pool34_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0127 : BasePool := (.leaf ⟨((-1917, -5580, 2856), (-1356,
    3285, 5508), (-6120, 1020, -2115)), 0, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0128 : BasePool := (.leaf ⟨((2115, -1020, 6120), (-4284,
    4437, 2220), (-4488, -4716, 765)), 0, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0129 : BasePool := (.node gPool5p34_pool34_part_0127
    gPool5p34_pool34_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0130 : BasePool := (.leaf ⟨((2709, 588, 5940), (-2412,
    -5859, 1680), (5460, -2880, -2205)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0131 : BasePool := (.leaf ⟨((3555, -2700, -4800), (2220,
    5931, -1692), (5040, -708, 4131)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0132 : BasePool := (.node gPool5p34_pool34_part_0130
    gPool5p34_pool34_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0133 : BasePool := (.node gPool5p34_pool34_part_0129
    gPool5p34_pool34_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0134 : BasePool := (.leaf ⟨((-2085, 2808, 5544), (1080,
    -5595, 3240), (6120, 1944, 1317)), 0, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0135 : BasePool := (.leaf ⟨((675, -2436, -6048), (6300,
    -1323, 1236), (-1680, -5940, 2205)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0136 : BasePool := (.node gPool5p34_pool34_part_0134
    gPool5p34_pool34_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0137 : BasePool := (.leaf ⟨((2115, 72, 6204), (-5880,
    2115,
    1980), (-1980, -6204, 747)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0138 : BasePool := (.leaf ⟨((405, 1260, 6420), (-3780,
    -5205, 1260), (5340, -3780, 405)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0139 : BasePool := (.node gPool5p34_pool34_part_0137
    gPool5p34_pool34_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0140 : BasePool := (.node gPool5p34_pool34_part_0136
    gPool5p34_pool34_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0141 : BasePool := (.node gPool5p34_pool34_part_0133
    gPool5p34_pool34_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0142 : BasePool := (.leaf ⟨((-1975, -70, -6250), (6050,
    1625, -1930), (1570, -6350, -425)), 1, 0,
    5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0143 : BasePool := (.leaf ⟨((5335, 3130, 2170), (3470,
    -2455, -4990), (-1570, 5210, -3655)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0144 : BasePool := (.node gPool5p34_pool34_part_0142
    gPool5p34_pool34_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0145 : BasePool := (.leaf ⟨((-1895, -1430, -6110),
    (-4030,
    -4615, 2330), (-4810, 4430, 455)), 1, 0, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0146 : BasePool := (.leaf ⟨((3815, 5330, -70), (-3370,
    2345,
    -5110), (-4130, 3010, 4105)), 1, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0147 : BasePool := (.node gPool5p34_pool34_part_0145
    gPool5p34_pool34_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0148 : BasePool := (.node gPool5p34_pool34_part_0144
    gPool5p34_pool34_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0149 : BasePool := (.leaf ⟨((-4615, 4430, 1430), (2330,
    455,
    6110), (4030, 4810, -1895)), 1, 0, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0150 : BasePool := (.leaf ⟨((295, -1010, 6470), (-490,
    6455,
    1030), (-6530, -530, 215)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0151 : BasePool := (.node gPool5p34_pool34_part_0149
    gPool5p34_pool34_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0152 : BasePool := (.leaf ⟨((-2695, 4010, -4430), (1310,
    -4345, -4730), (-5830, -2830, 985)), 2, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0153 : BasePool := (.leaf ⟨((505, -770, -6490), (-4730,
    -4535, 170), (-4510, 4670, -905)), 2, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0154 : BasePool := (.node gPool5p34_pool34_part_0152
    gPool5p34_pool34_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0155 : BasePool := (.node gPool5p34_pool34_part_0151
    gPool5p34_pool34_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0156 : BasePool := (.node gPool5p34_pool34_part_0148
    gPool5p34_pool34_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0157 : BasePool := (.node gPool5p34_pool34_part_0141
    gPool5p34_pool34_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0158 : BasePool := (.leaf ⟨((-4535, -4670, 770), (-170,
    -905, -6490), (4730, -4510,
    505)), 2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0159 : BasePool := (.leaf ⟨((4585, 1030, -4570), (370,
    6295,
    1790), (4670, -1510, 4345)),
    2, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0160 : BasePool := (.node gPool5p34_pool34_part_0158
    gPool5p34_pool34_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0161 : BasePool := (.leaf ⟨((-4135, -1870, -4730), (4730,
    -3655, -2690), (-1870, -5110,
    3655)), 2, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0162 : BasePool := (.leaf ⟨((2345, 6070, -790), (370,
    -985,
    -6470), (-6110, 2270, -695)),
    3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0163 : BasePool := (.node gPool5p34_pool34_part_0161
    gPool5p34_pool34_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0164 : BasePool := (.node gPool5p34_pool34_part_0160
    gPool5p34_pool34_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0165 : BasePool := (.leaf ⟨((-2455, -3890, 4670), (-5990,
    695, -2570), (1030, -5230,
    -3815)), 3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0166 : BasePool := (.leaf ⟨((-4135, 1870, 4730), (-4730,
    -3655, -2690), (1870, -5110,
    3655)), 3, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0167 : BasePool := (.node gPool5p34_pool34_part_0165
    gPool5p34_pool34_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0168 : BasePool := (.leaf ⟨((-1975, 70, 6250), (-6050,
    1625,
    -1930), (-1570,
    -6350, -425)), 4, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0169 : BasePool := (.leaf ⟨((-6295, 1510, 1030), (1790,
    4345, 4570), (370, 4670,
    -4585)), 4, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0170 : BasePool := (.node gPool5p34_pool34_part_0168
    gPool5p34_pool34_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0171 : BasePool := (.node gPool5p34_pool34_part_0167
    gPool5p34_pool34_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0172 : BasePool := (.node gPool5p34_pool34_part_0164
    gPool5p34_pool34_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0173 : BasePool := (.leaf ⟨((5305, 3110, 2270), (-3710,
    3095,
    4430), (1030, -4870, 4265)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0174 : BasePool := (.leaf ⟨((-189, 60, 6552), (3780,
    5355,
    60),
    (-5352, 3780, -189)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0175 : BasePool := (.node gPool5p34_pool34_part_0173
    gPool5p34_pool34_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0176 : BasePool := (.leaf ⟨((-3141, -2640, -5112), (3600,
    -5445,
    600), (-4488, -2520, 4059)), 0, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0177 : BasePool := (.leaf ⟨((5355, 60, -3780), (-1116,
    -6237, -1680),
    (-3612, 2016, -5085)), 0, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0178 : BasePool := (.node gPool5p34_pool34_part_0176
    gPool5p34_pool34_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0179 : BasePool := (.node gPool5p34_pool34_part_0175
    gPool5p34_pool34_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0180 : BasePool := (.leaf ⟨((3099, -432, -5760), (-432,
    6501, -720), (5760, 720, 3045)), 0, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0181 : BasePool := (.leaf ⟨((-765, 5448, 3564), (1080,
    3645,
    -5340), (-6420, -36, -1323)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0182 : BasePool := (.node gPool5p34_pool34_part_0180
    gPool5p34_pool34_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0183 : BasePool := (.leaf ⟨((-5445, 1680, 3240), (3600,
    3429,
    4272), (-600, 5328, -3771)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0184 : BasePool := (.leaf ⟨((-2115, -5892, 1944), (-3780,
    -405,
    -5340), (4920, -2844, -3267)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0185 : BasePool := (.node gPool5p34_pool34_part_0183
    gPool5p34_pool34_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0186 : BasePool := (.node gPool5p34_pool34_part_0182
    gPool5p34_pool34_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0187 : BasePool := (.node gPool5p34_pool34_part_0179
    gPool5p34_pool34_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0188 : BasePool := (.node gPool5p34_pool34_part_0172
    gPool5p34_pool34_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0189 : BasePool := (.node gPool5p34_pool34_part_0157
    gPool5p34_pool34_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0190 : BasePool := (.leaf ⟨((3285, -1356, -5508), (-5580,
    -1917, -2856), (-1020, 6120, -2115)), 0, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0191 : BasePool := (.leaf ⟨((-2205, -2220, -5760),
    (-5580,
    -1899, 2868), (-2640, 5868, -1251)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0192 : BasePool := (.node gPool5p34_pool34_part_0190
    gPool5p34_pool34_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0193 : BasePool := (.leaf ⟨((-2205, -1680, -5940), (2880,
    -5859, 588), (-5460, -2412, 2709)), 0, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0194 : BasePool := (.leaf ⟨((5355, -3612, -1116), (3780,
    5085, 1680), (-60, -2016, 6237)), 0, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0195 : BasePool := (.node gPool5p34_pool34_part_0193
    gPool5p34_pool34_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0196 : BasePool := (.node gPool5p34_pool34_part_0192
    gPool5p34_pool34_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0197 : BasePool := (.leaf ⟨((-765, 5784, 2988), (6120,
    -387,
    2316), (2220, 3060, -5355)), 0, 6, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0198 : BasePool := (.leaf ⟨((-6165, -1668, -1476), (1980,
    -2115, -5880), (1020, -5976, 2493)), 0, 6, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0199 : BasePool := (.node gPool5p34_pool34_part_0197
    gPool5p34_pool34_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0200 : BasePool := (.leaf ⟨((3555, 2220, 5040), (2700,
    -5931, 708), (4800, 1692, -4131)), 0, 6, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0201 : BasePool := (.leaf ⟨((6075, -264, -2448), (-1800,
    -4923, -3936), (-1680, 4320, -4635)), 0, 6, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0202 : BasePool := (.node gPool5p34_pool34_part_0200
    gPool5p34_pool34_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0203 : BasePool := (.node gPool5p34_pool34_part_0199
    gPool5p34_pool34_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0204 : BasePool := (.node gPool5p34_pool34_part_0196
    gPool5p34_pool34_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0205 : BasePool := (.leaf ⟨((-5445, 2520, 2640), (-600,
    4059, -5112), (-3600, -4488,
    -3141)), 0, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0206 : BasePool := (.leaf ⟨((887, 5090, 4034), (-6190,
    1895,
    -1030), (-1966, -3670,
    5063)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0207 : BasePool := (.node gPool5p34_pool34_part_0205
    gPool5p34_pool34_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0208 : BasePool := (.leaf ⟨((-1625, 70, -6350), (5174,
    3815,
    -1282), (3682, -5330,
    -1001)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0209 : BasePool := (.leaf ⟨((-1625, -3050, -5570), (-982,
    5801, -2890), (6274, 118,
    -1895)), 1, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0210 : BasePool := (.node gPool5p34_pool34_part_0208
    gPool5p34_pool34_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0211 : BasePool := (.node gPool5p34_pool34_part_0207
    gPool5p34_pool34_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0212 : BasePool := (.leaf ⟨((-1945, 5210, 3470), (1622,
    3929, -4990),
    (-6046, -622, -2455)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0213 : BasePool := (.leaf ⟨((5335, -1430, -3530), (2522,
    5879, 1430), (2854,
    -2522, 5335)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0214 : BasePool := (.node gPool5p34_pool34_part_0212
    gPool5p34_pool34_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0215 : BasePool := (.leaf ⟨((2455, -5990, 1030), (6070,
    2473, -86), (-310,
    986, 6473)), 1, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0216 : BasePool := (.leaf ⟨((4825, -3746, -2378), (4430,
    4265, 2270), (250, -3278,
    5671)), 1, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0217 : BasePool := (.node gPool5p34_pool34_part_0215
    gPool5p34_pool34_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0218 : BasePool := (.node gPool5p34_pool34_part_0214
    gPool5p34_pool34_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0219 : BasePool := (.node gPool5p34_pool34_part_0211
    gPool5p34_pool34_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0220 : BasePool := (.node gPool5p34_pool34_part_0204
    gPool5p34_pool34_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0221 : BasePool := (.leaf ⟨((4375, 2314, -4298), (-2570,
    -3815, -4670), (-4150, 4802, -1639)), 1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0222 : BasePool := (.leaf ⟨((-2345, -5762, -2066),
    (-3010,
    -841, 5762), (-5330, 3010, -2345)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0223 : BasePool := (.node gPool5p34_pool34_part_0221
    gPool5p34_pool34_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0224 : BasePool := (.leaf ⟨((4345, 3886, 2998),
    (-2830, 5255, -2710), (-4010, 502, 5161)), 1, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0225 : BasePool := (.leaf ⟨((1225, 526, 6418), (-6430,
    455, 1190), (-350, -6518, 601)), 1, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0226 : BasePool := (.node gPool5p34_pool34_part_0224
    gPool5p34_pool34_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0227 : BasePool := (.node gPool5p34_pool34_part_0223
    gPool5p34_pool34_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0228 : BasePool := (.leaf ⟨((1415, 2018, 6074),
    (-2770, 5801, -1282), (-5770, -2290, 2105)), 1, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0229 : BasePool := (.leaf ⟨((1655, 1190, 6230),
    (-6230, 1513, 1366), (-1190, -6266, 1513)), 1, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0230 : BasePool := (.node gPool5p34_pool34_part_0228
    gPool5p34_pool34_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0231 : BasePool := (.leaf ⟨((3305, 350, -5650),
    (-1730, -6167, -1394), (-5390, 2194, -3017)), 1, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0232 : BasePool := (.leaf ⟨((-695, 3250, 5650),
    (-5230, 3113, -2434), (-3890, -4766, 2263)), 1, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0233 : BasePool := (.node gPool5p34_pool34_part_0231
    gPool5p34_pool34_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0234 : BasePool := (.node gPool5p34_pool34_part_0230
    gPool5p34_pool34_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0235 : BasePool := (.node gPool5p34_pool34_part_0227
    gPool5p34_pool34_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0236 : BasePool := (.leaf ⟨((1175, -3250, -5570), (-6382,
    -1399, -530), (-926, 5518, -3415)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0237 : BasePool := (.leaf ⟨((-4361, -1802, 4550), (-4810,
    455, -4430), (902, -6286, -1625)), 2, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0238 : BasePool := (.node gPool5p34_pool34_part_0236
    gPool5p34_pool34_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0239 : BasePool := (.leaf ⟨((-2855, -5210, -2770),
    (-2662,
    -1609, 5770), (-5266, 3638, -1415)), 2, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0240 : BasePool := (.leaf ⟨((-905, 6490, 170), (-6442,
    -919,
    790), (806, -58, 6505)), 2, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0241 : BasePool := (.node gPool5p34_pool34_part_0239
    gPool5p34_pool34_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0242 : BasePool := (.node gPool5p34_pool34_part_0238
    gPool5p34_pool34_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0243 : BasePool := (.leaf ⟨((457, -4226, -4990), (-3326,
    -4457, 3470), (-5630, 2290, -2455)), 2, 4, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0244 : BasePool := (.leaf ⟨((6295, 1822, 146), (590,
    -2521,
    6022), (1730, -5770, -2585)), 2, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0245 : BasePool := (.node gPool5p34_pool34_part_0243
    gPool5p34_pool34_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0246 : BasePool := (.leaf ⟨((-2855, -5810, -1030), (-910,
    -697, 6454), (-5830, 2954, -503)), 2, 5, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0247 : BasePool := (.leaf ⟨((-4825, -3694, 2458), (1570,
    1975, 6050), (-4150, 5042, -569)), 2, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0248 : BasePool := (.node gPool5p34_pool34_part_0246
    gPool5p34_pool34_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0249 : BasePool := (.node gPool5p34_pool34_part_0245
    gPool5p34_pool34_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0250 : BasePool := (.node gPool5p34_pool34_part_0242
    gPool5p34_pool34_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0251 : BasePool := (.node gPool5p34_pool34_part_0235
    gPool5p34_pool34_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0252 : BasePool := (.node gPool5p34_pool34_part_0220
    gPool5p34_pool34_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0253 : BasePool := (.node gPool5p34_pool34_part_0189
    gPool5p34_pool34_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0254 : BasePool := (.node gPool5p34_pool34_part_0126
    gPool5p34_pool34_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0255 : BasePool := (.leaf ⟨((-2695, -3130, -5090),
    (5450, -3577, -686), (-2450, -4514, 4073)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0256 : BasePool := (.leaf ⟨((2951, -5390, 2282),
    (-1918, -3305, -5326), (5530, 1730, -3065)), 3, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0257 : BasePool := (.node gPool5p34_pool34_part_0255
    gPool5p34_pool34_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0258 : BasePool := (.leaf ⟨((1801, -1030,
    -6218), (5482, -2935, 2074), (-3110, -5770, 55)), 3, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0259 : BasePool := (.leaf ⟨((-215, 6530, -530),
    (4706, -215, -4558), (-4558, -530, -4681)), 3, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0260 : BasePool := (.node gPool5p34_pool34_part_0258
    gPool5p34_pool34_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0261 : BasePool := (.node gPool5p34_pool34_part_0257
    gPool5p34_pool34_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0262 : BasePool := (.leaf ⟨((887, 610,
    -6466), (610, -6505, -530), (-6466, -530, -937)), 3, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0263 : BasePool := (.leaf ⟨((5209, -370, -3962),
    (3038, 4585, 3566), (2570, -4670, 3815)), 3, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0264 : BasePool := (.node gPool5p34_pool34_part_0262
    gPool5p34_pool34_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0265 : BasePool := (.leaf ⟨((-4105, -4970,
    1190), (-2534, 3305, 5062), (-4438, 2710, -3991)), 3, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0266 : BasePool := (.leaf ⟨((2345, -6110,
    -370), (4382, 1399, 4670), (-4274, -1918, 4585)), 3, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0267 : BasePool := (.node gPool5p34_pool34_part_0265
    gPool5p34_pool34_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0268 : BasePool := (.node gPool5p34_pool34_part_0264
    gPool5p34_pool34_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0269 : BasePool := (.node gPool5p34_pool34_part_0261
    gPool5p34_pool34_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0270 : BasePool := (.leaf ⟨((4073, -4814, 1790), (4286,
    1927, -4570), (2830, 4010, 4345)), 3, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0271 : BasePool := (.leaf ⟨((-1225,
    -350, -6430), (-2302, -6089, 770), (-6014, 2402, 1015)), 3, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0272 : BasePool := (.node gPool5p34_pool34_part_0270
    gPool5p34_pool34_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0273 : BasePool := (.leaf ⟨((2455,
    -1402, 5914), (5990, 1639, -2098), (-1030, 6190, 1895)), 3, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0274 : BasePool := (.leaf ⟨((2665, 5486,
    -2402), (-4430, 3575, 3250), (4030, 302, 5161)), 3, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0275 : BasePool := (.node gPool5p34_pool34_part_0273
    gPool5p34_pool34_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0276 : BasePool := (.node gPool5p34_pool34_part_0272
    gPool5p34_pool34_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0277 : BasePool := (.leaf ⟨((3575,
    -5258, -1594), (-3050, -3481, 4642), (-4570, -1790, -4345)), 3, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0278 : BasePool := (.leaf ⟨((-2695,
    3130, 5090), (-5450, -3577, -686), (2450, -4514, 4073)), 3, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0279 : BasePool := (.node gPool5p34_pool34_part_0277
    gPool5p34_pool34_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0280 : BasePool := (.leaf ⟨((4391, -530, -4838), (2638,
    5735, 1766), (4090, -3130, 4055)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0281 : BasePool := (.leaf ⟨((-505,
    -770, 6490), (-6446, -1015, -622), (1078, -6430, -679)), 4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0282 : BasePool := (.node gPool5p34_pool34_part_0280
    gPool5p34_pool34_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0283 : BasePool := (.node gPool5p34_pool34_part_0279
    gPool5p34_pool34_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0284 : BasePool := (.node gPool5p34_pool34_part_0276
    gPool5p34_pool34_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0285 : BasePool := (.node gPool5p34_pool34_part_0269
    gPool5p34_pool34_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0286 : BasePool := (.leaf ⟨((-2263, 5650, 2434), (-3890,
    695, -5230), (-4766, -3250, 3113)), 4, 3,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0287 : BasePool := (.leaf ⟨((2471, -2030, 5722), (-5678,
    1415, 2954), (-2150, -6070, -1225)), 4, 3, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0288 : BasePool := (.node gPool5p34_pool34_part_0286
    gPool5p34_pool34_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0289 : BasePool := (.leaf ⟨((2455, 5990, -1030), (-6070,
    2473, -86), (310, 986, 6473)), 4, 5, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0290 : BasePool := (.leaf ⟨((-2345, 5762, 2066), (3010,
    -841, 5762), (5330, 3010, -2345)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0291 : BasePool := (.node gPool5p34_pool34_part_0289
    gPool5p34_pool34_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0292 : BasePool := (.node gPool5p34_pool34_part_0288
    gPool5p34_pool34_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0293 : BasePool := (.leaf ⟨((985, 3494, -5458), (6470,
    -215,
    1030), (370, -5542, -3481)), 4, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0294 : BasePool := (.leaf ⟨((3095, -2030, 5410), (-3710,
    4007, 3626), (-4430, -4774, 743)), 4, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0295 : BasePool := (.node gPool5p34_pool34_part_0293
    gPool5p34_pool34_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0296 : BasePool := (.leaf ⟨((4055, -1766, -4838), (3130,
    5735, 530), (4090, -2638, 4391)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0297 : BasePool := (.leaf ⟨((-295, 490, -6530), (4570,
    4697,
    146), (4690, -4546, -553)), 4, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0298 : BasePool := (.node gPool5p34_pool34_part_0296
    gPool5p34_pool34_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0299 : BasePool := (.node gPool5p34_pool34_part_0295
    gPool5p34_pool34_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0300 : BasePool := (.node gPool5p34_pool34_part_0292
    gPool5p34_pool34_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0301 : BasePool := (.leaf ⟨((1415, -2018, -6074), (2770,
    5801, -1282), (5770, -2290, 2105)), 4, 5,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0302 : BasePool := (.leaf ⟨((-2105, 3338, 5234), (5990,
    -359, 2638), (1630, 5630, -2935)), 4, 5, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0303 : BasePool := (.node gPool5p34_pool34_part_0301
    gPool5p34_pool34_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0304 : BasePool := (.leaf ⟨((-985, 706, 6442), (-2830,
    5815,
    -1070), (-5830, -2942, -569)), 4, 6, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0305 : BasePool := (.leaf ⟨((6215, 1342, 1594), (1570,
    281,
    -6358), (-1370, 6410, -55)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0306 : BasePool := (.node gPool5p34_pool34_part_0304
    gPool5p34_pool34_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0307 : BasePool := (.node gPool5p34_pool34_part_0303
    gPool5p34_pool34_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0308 : BasePool := (.leaf ⟨((2345, 5110, 3370), (-6070,
    2407, 574), (-790, -3326, 5593)), 4, 6, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0309 : BasePool := (.leaf ⟨((3815, 2194, 4858), (5230,
    -2695, -2890), (1030, 5558, -3319)), 4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0310 : BasePool := (.node gPool5p34_pool34_part_0308
    gPool5p34_pool34_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0311 : BasePool := (.leaf ⟨((-695, -3250, -5650), (5230,
    3113, -2434), (3890, -4766, 2263)), 4, 6, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0312 : BasePool := (.leaf ⟨((-475, -3800, -5320), (5320,
    -3325, 1900), (-3800, -4180, 3325)), 3, 0, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0313 : BasePool := (.node gPool5p34_pool34_part_0311
    gPool5p34_pool34_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0314 : BasePool := (.node gPool5p34_pool34_part_0310
    gPool5p34_pool34_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0315 : BasePool := (.node gPool5p34_pool34_part_0307
    gPool5p34_pool34_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0316 : BasePool := (.node gPool5p34_pool34_part_0300
    gPool5p34_pool34_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0317 : BasePool := (.node gPool5p34_pool34_part_0285
    gPool5p34_pool34_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0318 : BasePool := (.leaf ⟨((-1955, -2116, -5888),
    (-5060,
    4163,
    184), (3680, 4600, -2875)), 3, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0319 : BasePool := (.leaf ⟨((5035, 3116, -2812), (4180,
    -3325, 3800),
    (380, -4712, -4541)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0320 : BasePool := (.node gPool5p34_pool34_part_0318
    gPool5p34_pool34_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0321 : BasePool := (.leaf ⟨((5035, -3116, 2812), (-4180,
    -3325,
    3800), (-380, -4712, -4541)), 1, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0322 : BasePool := (.leaf ⟨((-5705, 790, 3130), (610,
    6505,
    -530),
    (-3170, -170, -5735)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0323 : BasePool := (.node gPool5p34_pool34_part_0321
    gPool5p34_pool34_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0324 : BasePool := (.node gPool5p34_pool34_part_0320
    gPool5p34_pool34_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0325 : BasePool := (.leaf ⟨((-2695, -1310, -5830),
    (-4010,
    -4345, 2830), (-4430, 4730, 985)), 3, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0326 : BasePool := (.leaf ⟨((-4535, 4670, -770), (170,
    -905,
    -6490), (-4730, -4510, 505)), 3, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0327 : BasePool := (.node gPool5p34_pool34_part_0325
    gPool5p34_pool34_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0328 : BasePool := (.leaf ⟨((4985, 1030, -4130), (4030,
    905,
    5090), (1370, -6410, 55)), 4, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0329 : BasePool := (.leaf ⟨((-5705, -790, -3130), (-610,
    6505, -530),
    (3170, -170, -5735)), 4, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0330 : BasePool := (.node gPool5p34_pool34_part_0328
    gPool5p34_pool34_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0331 : BasePool := (.node gPool5p34_pool34_part_0327
    gPool5p34_pool34_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0332 : BasePool := (.node gPool5p34_pool34_part_0324
    gPool5p34_pool34_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0333 : BasePool := (.leaf ⟨((4745, -4310, -1370),
    (-910, -2855, 5830), (-4430, -4030, -2665)), 4, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0334 : BasePool := (.leaf ⟨((-2205, 2220, 5760),
    (5580, -1899, 2868), (2640, 5868, -1251)), 0, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0335 : BasePool := (.node gPool5p34_pool34_part_0333
    gPool5p34_pool34_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0336 : BasePool := (.leaf ⟨((3555, 1248, 5364),
    (720, -6435, 1020), (5460, 36, -3627)), 0, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0337 : BasePool := (.leaf ⟨((455, 2330, 6110), (1190,
    5993, -2374), (-6430, 1274, -7)), 1, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0338 : BasePool := (.node gPool5p34_pool34_part_0336
    gPool5p34_pool34_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0339 : BasePool := (.node gPool5p34_pool34_part_0335
    gPool5p34_pool34_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0340 : BasePool := (.leaf ⟨((3815, -2194,
    -4858), (-5230, -2695, -2890), (-1030, 5558, -3319)), 1, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0341 : BasePool := (.leaf ⟨((-5575, -2338,
    2534), (-350, -4409, -4838), (3430, -4250, 3625)), 1, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0342 : BasePool := (.node gPool5p34_pool34_part_0340
    gPool5p34_pool34_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0343 : BasePool := (.leaf ⟨((3575,
    5258, 1594), (3050, -3481, 4642), (4570, -1790, -4345)), 2, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0344 : BasePool := (.leaf ⟨((6025, 26,
    -2582), (2570, -695, 5990), (-250, -6518, -649)), 3, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0345 : BasePool := (.node gPool5p34_pool34_part_0343
    gPool5p34_pool34_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0346 : BasePool := (.node gPool5p34_pool34_part_0342
    gPool5p34_pool34_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0347 : BasePool := (.node gPool5p34_pool34_part_0339
    gPool5p34_pool34_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0348 : BasePool := (.node gPool5p34_pool34_part_0332
    gPool5p34_pool34_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0349 : BasePool := (.leaf ⟨((455, -5858, -2906), (3490,
    2681, -4858), (5530, -1210, 3305)), 4, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0350 : BasePool := (.leaf ⟨((3515, -5320, -1520), (-5320,
    -2755, -2660), (1520, 2660, -5795)), 2, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0351 : BasePool := (.node gPool5p34_pool34_part_0349
    gPool5p34_pool34_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0352 : BasePool := (.leaf ⟨((3325, 3800, 4180), (5320,
    -475,
    -3800), (-1900, 5320, -3325)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0353 : BasePool := (.leaf ⟨((-315, -2880, -5880), (-4320,
    4515, -1980), (4920, 3780, -2115)), 0, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0354 : BasePool := (.node gPool5p34_pool34_part_0352
    gPool5p34_pool34_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0355 : BasePool := (.node gPool5p34_pool34_part_0351
    gPool5p34_pool34_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0356 : BasePool := (.leaf ⟨((3435, -5580, -180), (-5220,
    -3285, 2220), (-1980, -1020, -6165)), 0,
    0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0357 : BasePool := (.leaf ⟨((5255, -2710, -2830), (3410,
    5495, 1070), (1930, -2330, 5815)), 1, 0, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0358 : BasePool := (.node gPool5p34_pool34_part_0356
    gPool5p34_pool34_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0359 : BasePool := (.leaf ⟨((-1225, -3430, -5450), (350,
    -5575, 3430), (-6430, 350, 1225)), 2, 0, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0360 : BasePool := (.leaf ⟨((2345, -3370, 5110), (5330,
    3815, 70), (-3010, 4130, 4105)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0361 : BasePool := (.node gPool5p34_pool34_part_0359
    gPool5p34_pool34_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0362 : BasePool := (.node gPool5p34_pool34_part_0358
    gPool5p34_pool34_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0363 : BasePool := (.node gPool5p34_pool34_part_0355
    gPool5p34_pool34_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0364 : BasePool := (.leaf ⟨((-4395, -1188, 4716), (-3780,
    -3165, -4320), (3060, -5616,
    1437)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0365 : BasePool := (.leaf ⟨((3045, 720, 5760), (720,
    -6501,
    432), (5760, 432, -3099)), 0,
    5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0366 : BasePool := (.node gPool5p34_pool34_part_0364
    gPool5p34_pool34_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0367 : BasePool := (.leaf ⟨((-2455, -2770, -5410), (3890,
    3767, -3694), (4670, -4594, 233)),
    1, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0368 : BasePool := (.leaf ⟨((-2695, 2450, 5450), (5090,
    4073, 686), (-3130, 4514, -3577)), 1, 6, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0369 : BasePool := (.node gPool5p34_pool34_part_0367
    gPool5p34_pool34_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0370 : BasePool := (.node gPool5p34_pool34_part_0366
    gPool5p34_pool34_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0371 : BasePool := (.leaf ⟨((-1225, -5362, 3566), (-6350,
    1609, 238), (-1070, -3410,
    -5495)), 1, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0372 : BasePool := (.leaf ⟨((1225, -5354, 3578), (-3430,
    -3625, -4250), (5450, -1078,
    -3479)), 2, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0373 : BasePool := (.node gPool5p34_pool34_part_0371
    gPool5p34_pool34_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0374 : BasePool := (.leaf ⟨((855, 2394, 6042), (-3990,
    -4617, 2394), (5130,
    -3990, 855)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0375 : BasePool := (.leaf ⟨((-2717, -3344, 4940), (-4256,
    -2717, -4180), (4180,
    -4940, -1045)), 2, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0376 : BasePool := (.node gPool5p34_pool34_part_0374
    gPool5p34_pool34_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0377 : BasePool := (.node gPool5p34_pool34_part_0373
    gPool5p34_pool34_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0378 : BasePool := (.node gPool5p34_pool34_part_0370
    gPool5p34_pool34_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0379 : BasePool := (.node gPool5p34_pool34_part_0363
    gPool5p34_pool34_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0380 : BasePool := (.node gPool5p34_pool34_part_0348
    gPool5p34_pool34_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0381 : BasePool := (.node gPool5p34_pool34_part_0317
    gPool5p34_pool34_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0382 : BasePool := (.leaf ⟨((855,
    -2394, -6042), (3990, -4617, 2394), (-5130, -3990, 855)), 0, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0383 : BasePool := (.leaf ⟨((2645, -5060,
    3220), (-3220, 1771, 5428), (-5060, -3772, -1771)), 4, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0384 : BasePool := (.node gPool5p34_pool34_part_0382
    gPool5p34_pool34_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0385 : BasePool := (.leaf ⟨((2645,
    5060, -3220), (3220, 1771, 5428), (5060, -3772, -1771)), 1, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0386 : BasePool := (.leaf ⟨((-6265, -1030,
    -1630), (-1870, 1895, 5990), (-470, 6190, -2105)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0387 : BasePool := (.node gPool5p34_pool34_part_0385
    gPool5p34_pool34_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0388 : BasePool := (.node gPool5p34_pool34_part_0384
    gPool5p34_pool34_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0389 : BasePool := (.leaf ⟨((-2695, -4010, 4430), (-1310,
    -4345, -4730), (5830, -2830, 985)), 3, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0390 : BasePool := (.leaf ⟨((-3575, -3250, 4430), (-4570,
    -1175, -4550), (3050, -5570, -1625)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0391 : BasePool := (.node gPool5p34_pool34_part_0389
    gPool5p34_pool34_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0392 : BasePool := (.leaf ⟨((-5475, -2988, -2016), (180,
    3435, -5580), (3600, -4716, -2787)), 0, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0393 : BasePool := (.leaf ⟨((2695, 550, 5950), (-2450,
    6055,
    550), (-5450, -2450, 2695)), 1, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0394 : BasePool := (.node gPool5p34_pool34_part_0392
    gPool5p34_pool34_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0395 : BasePool := (.node gPool5p34_pool34_part_0391
    gPool5p34_pool34_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0396 : BasePool := (.node gPool5p34_pool34_part_0388
    gPool5p34_pool34_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0397 : BasePool := (.leaf ⟨((-455, 3490, -5530), (-1190,
    -5495, -3370), (-6430, 770, 1015)), 2, 0,
    4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0398 : BasePool := (.leaf ⟨((-4375, 2570, 4150), (2050,
    6025, -1570), (-4430, 250, -4825)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0399 : BasePool := (.node gPool5p34_pool34_part_0397
    gPool5p34_pool34_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0400 : BasePool := (.leaf ⟨((-4825, -1570, 4150), (-250,
    -6025, -2570), (4430, -2050, 4375)), 2, 0, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0401 : BasePool := (.leaf ⟨((-455, -3490, 5530), (1190,
    -5495, -3370), (6430, 770, 1015)), 3, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0402 : BasePool := (.node gPool5p34_pool34_part_0400
    gPool5p34_pool34_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0403 : BasePool := (.node gPool5p34_pool34_part_0399
    gPool5p34_pool34_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0404 : BasePool := (.leaf ⟨((55, -6550, 250), (5950, -55,
    -2750), (2750, 250, 5945)), 3, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0405 : BasePool := (.leaf ⟨((-2695, -5090, -3130), (2890,
    1895, -5570), (5230, -3670, 1465)), 3, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0406 : BasePool := (.node gPool5p34_pool34_part_0404
    gPool5p34_pool34_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0407 : BasePool := (.leaf ⟨((2345, 3370, -5110), (-5330,
    3815, 70), (3010, 4130, 4105)), 3, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0408 : BasePool := (.leaf ⟨((-2695, 3130, 5090), (-5230,
    1465, -3670), (-2890, -5570, 1895)), 3, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0409 : BasePool := (.node gPool5p34_pool34_part_0407
    gPool5p34_pool34_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0410 : BasePool := (.node gPool5p34_pool34_part_0406
    gPool5p34_pool34_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0411 : BasePool := (.node gPool5p34_pool34_part_0403
    gPool5p34_pool34_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0412 : BasePool := (.node gPool5p34_pool34_part_0396
    gPool5p34_pool34_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0413 : BasePool := (.leaf ⟨((985, 4730, 4430), (2830,
    -4345,
    4010), (5830, 1310,
    -2695)), 4, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0414 : BasePool := (.leaf ⟨((-2455, 3130, -5210), (3470,
    5335, 1570), (4990, -2170,
    -3655)), 4, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0415 : BasePool := (.node gPool5p34_pool34_part_0413
    gPool5p34_pool34_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0416 : BasePool := (.leaf ⟨((2695, -550, -5950), (2450,
    6055, 550), (5450, -2450,
    2695)), 4, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0417 : BasePool := (.leaf ⟨((-2455, -4670, -3890),
    (-1030,
    -3815, 5230), (-5990, 2570,
    695)), 4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0418 : BasePool := (.node gPool5p34_pool34_part_0416
    gPool5p34_pool34_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0419 : BasePool := (.node gPool5p34_pool34_part_0415
    gPool5p34_pool34_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0420 : BasePool := (.leaf ⟨((1923, 3240, -5364), (6264,
    -1155, 1548), (-180,
    -5580, -3435)), 0, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0421 : BasePool := (.leaf ⟨((3267, 2844, 4920), (-5340,
    -405, 3780), (1944, -5892,
    2115)), 0, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0422 : BasePool := (.node gPool5p34_pool34_part_0420
    gPool5p34_pool34_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0423 : BasePool := (.leaf ⟨((4059, -1512, -4920), (-3288,
    4059, -3960), (3960,
    4920, 1755)), 0, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0424 : BasePool := (.leaf ⟨((-3645, -2532, 4824), (-5220,
    3285, -2220), (-1560,
    -5076, -3843)), 0, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0425 : BasePool := (.node gPool5p34_pool34_part_0423
    gPool5p34_pool34_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0426 : BasePool := (.node gPool5p34_pool34_part_0422
    gPool5p34_pool34_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0427 : BasePool := (.node gPool5p34_pool34_part_0419
    gPool5p34_pool34_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0428 : BasePool := (.leaf ⟨((-5595, 2808, 1944), (1080,
    -2085, 6120), (3240, 5544, 1317)), 0, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0429 : BasePool := (.leaf ⟨((-405, -1260, -6420), (6540,
    99,
    -432), (180, -6432, 1251)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0430 : BasePool := (.node gPool5p34_pool34_part_0428
    gPool5p34_pool34_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0431 : BasePool := (.leaf ⟨((5205, -3276, 2268), (-1260,
    -4893,
    -4176), (3780, 2880, -4515)), 0, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0432 : BasePool := (.leaf ⟨((-295, -4570, 4690), (4930,
    2935, 3170),
    (-4310, 3670, 3305)), 2, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0433 : BasePool := (.node gPool5p34_pool34_part_0431
    gPool5p34_pool34_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0434 : BasePool := (.node gPool5p34_pool34_part_0430
    gPool5p34_pool34_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0435 : BasePool := (.leaf ⟨((-6055, -550, -2450), (2450,
    -2695, -5450), (-550, -5950, 2695)), 2, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0436 : BasePool := (.leaf ⟨((1465, 3670, -5230), (5570,
    1895,
    2890), (3130, -5090, -2695)), 2, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0437 : BasePool := (.node gPool5p34_pool34_part_0435
    gPool5p34_pool34_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0438 : BasePool := (.leaf ⟨((295, 4310, 4930), (-4690,
    -3305,
    3170), (4570, -3670, 2935)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0439 : BasePool := (.leaf ⟨((-99, 1260, 6432), (6540,
    -405,
    180),
    (432, 6420, -1251)), 0, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0440 : BasePool := (.node gPool5p34_pool34_part_0438
    gPool5p34_pool34_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0441 : BasePool := (.node gPool5p34_pool34_part_0437
    gPool5p34_pool34_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0442 : BasePool := (.node gPool5p34_pool34_part_0434
    gPool5p34_pool34_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0443 : BasePool := (.node gPool5p34_pool34_part_0427
    gPool5p34_pool34_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0444 : BasePool := (.node gPool5p34_pool34_part_0412
    gPool5p34_pool34_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0445 : BasePool := (.leaf ⟨((3747,
    -1296, -5220), (-4320, -4515, -1980), (-3204, 4572, -3435)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0446 : BasePool := (.leaf ⟨((3645,
    2340, -4920), (-1884, -5013, -3780), (-5112, 3516, -2115)), 0, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0447 : BasePool := (.node gPool5p34_pool34_part_0445
    gPool5p34_pool34_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0448 : BasePool := (.leaf ⟨((-2781, -2592, 5340), (3408,
    4131, 3780), (-4860, 4380, -405)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0449 : BasePool := (.leaf ⟨((195,
    2340, 6120), (36, -6123, 2340), (6552, -36, -195)), 0, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0450 : BasePool := (.node gPool5p34_pool34_part_0448
    gPool5p34_pool34_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0451 : BasePool := (.node gPool5p34_pool34_part_0447
    gPool5p34_pool34_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0452 : BasePool := (.leaf ⟨((3285, 1356, 5508), (5580,
    -1917, -2856), (1020, 6120, -2115)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0453 : BasePool := (.leaf ⟨((-2085, -2808, -5544),
    (-1080,
    -5595, 3240), (-6120, 1944, 1317)), 0, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0454 : BasePool := (.node gPool5p34_pool34_part_0452
    gPool5p34_pool34_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0455 : BasePool := (.leaf ⟨((195, 1800, -6300), (3960,
    4989,
    1548), (5220, -3852, -939)), 0, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0456 : BasePool := (.leaf ⟨((-405, -4860, 4380), (5340,
    -2781, -2592), (3780, 3408, 4131)), 0, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0457 : BasePool := (.node gPool5p34_pool34_part_0455
    gPool5p34_pool34_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0458 : BasePool := (.node gPool5p34_pool34_part_0454
    gPool5p34_pool34_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0459 : BasePool := (.node gPool5p34_pool34_part_0451
    gPool5p34_pool34_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0460 : BasePool := (.leaf ⟨((-1625, -5570, -3050), (6274,
    -1895, 118), (-982, -2890, 5801)), 1, 3,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0461 : BasePool := (.leaf ⟨((2809, -1370, -5762), (-5462,
    -3065, -1934), (-2290, 5630, -2455)), 1, 3, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0462 : BasePool := (.node gPool5p34_pool34_part_0460
    gPool5p34_pool34_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0463 : BasePool := (.leaf ⟨((1225, -1070, -6350), (3566,
    5495, -238), (5362, -3410, 1609)), 1, 3, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0464 : BasePool := (.leaf ⟨((937, -5210, -3866), (5770,
    2455, -1910), (2966, -3130, 4937)), 1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0465 : BasePool := (.node gPool5p34_pool34_part_0463
    gPool5p34_pool34_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0466 : BasePool := (.node gPool5p34_pool34_part_0462
    gPool5p34_pool34_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0467 : BasePool := (.leaf ⟨((-1433, -3506, 5350), (4306,
    -4583, -1850), (4730, 3110, 3305)), 1, 4,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0468 : BasePool := (.leaf ⟨((-695, -3890, 5230), (1538,
    -5209, -3670), (6334, 838, 1465)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0469 : BasePool := (.node gPool5p34_pool34_part_0467
    gPool5p34_pool34_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0470 : BasePool := (.leaf ⟨((-1225, -2302, 6014), (350,
    6089, 2402), (-6430, 770, -1015)), 1, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0471 : BasePool := (.leaf ⟨((5705, -1414, -2902), (3130,
    3865, 4270), (790, -5102, 4039)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0472 : BasePool := (.node gPool5p34_pool34_part_0470
    gPool5p34_pool34_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0473 : BasePool := (.node gPool5p34_pool34_part_0469
    gPool5p34_pool34_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0474 : BasePool := (.node gPool5p34_pool34_part_0466
    gPool5p34_pool34_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0475 : BasePool := (.node gPool5p34_pool34_part_0459
    gPool5p34_pool34_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0476 : BasePool := (.leaf ⟨((-3095, -1622, -5546), (310,
    -6329, 1678), (-5770, 530,
    3065)), 1, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0477 : BasePool := (.leaf ⟨((4535, -4198, 2186), (4730,
    3911, -2302), (170, 3170, 5735)),
    1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0478 : BasePool := (.node gPool5p34_pool34_part_0476
    gPool5p34_pool34_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0479 : BasePool := (.leaf ⟨((4375, -434, -4862), (-4430,
    -3095, -3710), (-2050, 5762,
    -2359)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0480 : BasePool := (.leaf ⟨((2105, -2290, -5770), (-6190,
    -313, -2134), (470, 6134,
    -2263)), 1, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0481 : BasePool := (.node gPool5p34_pool34_part_0479
    gPool5p34_pool34_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0482 : BasePool := (.node gPool5p34_pool34_part_0478
    gPool5p34_pool34_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0483 : BasePool := (.leaf ⟨((3305, -3670, 4310), (1850,
    5417, 3194),
    (-5350, -394, 3767)), 1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0484 : BasePool := (.leaf ⟨((1735, 4870, -4030), (4342,
    2119, 4430), (4594,
    -3842, -2665)), 2, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0485 : BasePool := (.node gPool5p34_pool34_part_0483
    gPool5p34_pool34_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0486 : BasePool := (.leaf ⟨((-2105, 4090, 4670), (3242,
    -3481, 4510),
    (5294, 3758, -905)), 2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0487 : BasePool := (.leaf ⟨((1625, 6050, 1930), (-5122,
    71,
    4090), (3754,
    -2522, 4745)), 2, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0488 : BasePool := (.node gPool5p34_pool34_part_0486
    gPool5p34_pool34_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0489 : BasePool := (.node gPool5p34_pool34_part_0485
    gPool5p34_pool34_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0490 : BasePool := (.node gPool5p34_pool34_part_0482
    gPool5p34_pool34_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0491 : BasePool := (.leaf ⟨((-3863, 1234, 5150), (1934,
    6263, -50), (-4930, 1490, -4055)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0492 : BasePool := (.leaf ⟨((295, -1010, 6470), (-4930,
    -4297,
    -446), (4310, -4846, -953)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0493 : BasePool := (.node gPool5p34_pool34_part_0491
    gPool5p34_pool34_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0494 : BasePool := (.leaf ⟨((-4985, -3302, -2686), (1370,
    -5161, 3802), (-4030, 2330, 4615)), 2, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0495 : BasePool := (.leaf ⟨((4615, 2686, -3802), (-4030,
    4985,
    -1370), (2330, 3302, 5161)), 2, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0496 : BasePool := (.node gPool5p34_pool34_part_0494
    gPool5p34_pool34_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0497 : BasePool := (.node gPool5p34_pool34_part_0493
    gPool5p34_pool34_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0498 : BasePool := (.leaf ⟨((2665, 1126, 5882),
    (-5830, -985, 2830), (1370, -6382, 601)), 2, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0499 : BasePool := (.leaf ⟨((-5335, 2522, 2854), (1430,
    5879, -2522), (-3530, -1430, -5335)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0500 : BasePool := (.node gPool5p34_pool34_part_0498
    gPool5p34_pool34_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0501 : BasePool := (.leaf ⟨((3065, 3038, -4934),
    (-4670, -2009, -4138), (-3430, 5450, 1225)), 2, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0502 : BasePool := (.leaf ⟨((-2665, 2402, -5486),
    (-4030, -5161, -302), (-4430, 3250, 3575)), 2, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0503 : BasePool := (.node gPool5p34_pool34_part_0501
    gPool5p34_pool34_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0504 : BasePool := (.node gPool5p34_pool34_part_0500
    gPool5p34_pool34_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0505 : BasePool := (.node gPool5p34_pool34_part_0497
    gPool5p34_pool34_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0506 : BasePool := (.node gPool5p34_pool34_part_0490
    gPool5p34_pool34_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0507 : BasePool := (.node gPool5p34_pool34_part_0475
    gPool5p34_pool34_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0508 : BasePool := (.node gPool5p34_pool34_part_0444
    gPool5p34_pool34_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0509 : BasePool := (.node gPool5p34_pool34_part_0381
    gPool5p34_pool34_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p34_pool34_part_0510 : BasePool := (.node gPool5p34_pool34_part_0254
    gPool5p34_pool34_part_0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool5p34_pool34_part_0510

theorem pool34_ok : poolValid 19 23 dirs19 dirs23 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
