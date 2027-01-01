/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool5p28 case. -/
noncomputable abbrev gPool5p28_pool28_part_0000 : BasePool := (.leaf ⟨((-4635, 1680, 4320), (4464,
    -27, 4800), (1248, 6336, -1125)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0001 : BasePool := (.leaf ⟨((1923, -6264, -180), (-3240,
    -1155,
    5580), (-5364, -1548, -3435)), 0, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0002 : BasePool := (.node gPool5p28_pool28_part_0000
    gPool5p28_pool28_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0003 : BasePool := (.leaf ⟨((-195, 3492, 5544), (-5220,
    -3435, 1980), (3960, -4356, 2883)), 0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0004 : BasePool := (.leaf ⟨((-4395, 1188, 4716), (3780,
    -3165,
    4320), (3060, 5616, 1437)), 0, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0005 : BasePool := (.node gPool5p28_pool28_part_0003
    gPool5p28_pool28_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0006 : BasePool := (.node gPool5p28_pool28_part_0002
    gPool5p28_pool28_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0007 : BasePool := (.leaf ⟨((905, -4030, 5090),
    (-1030, 4985, 4130), (-6410, -1370, 55)), 1, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0008 : BasePool := (.leaf ⟨((-3627, -5460, -36), (5364,
    -3555, -1248), (1020, -720, 6435)), 0, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0009 : BasePool := (.node gPool5p28_pool28_part_0007
    gPool5p28_pool28_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0010 : BasePool := (.leaf ⟨((-2085, -6120, 1080), (4248,
    -2235, -4464), (4536, -720, 4677)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0011 : BasePool := (.leaf ⟨((-2205, 1680, 5940), (-6048,
    675,
    -2436), (-1236, -6300, 1323)), 0, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0012 : BasePool := (.node gPool5p28_pool28_part_0010
    gPool5p28_pool28_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0013 : BasePool := (.node gPool5p28_pool28_part_0009
    gPool5p28_pool28_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0014 : BasePool := (.node gPool5p28_pool28_part_0006
    gPool5p28_pool28_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0015 : BasePool := (.leaf ⟨((1557, 6300,
    924), (-5124, 675, 4032), (3780, -1680, 5085)), 0, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0016 : BasePool := (.leaf ⟨((6459, 288, -1080),
    (-288, -5691, -3240), (-1080, 3240, -5595)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0017 : BasePool := (.node gPool5p28_pool28_part_0015
    gPool5p28_pool28_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0018 : BasePool := (.leaf ⟨((2119, 4342,
    -4430), (4870, 1735, 4030), (3842, -4594, -2665)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0019 : BasePool := (.leaf ⟨((4745, -4090,
    -1930), (2522, 71, 6050), (-3754, -5122, 1625)), 1, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0020 : BasePool := (.node gPool5p28_pool28_part_0018
    gPool5p28_pool28_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0021 : BasePool := (.node gPool5p28_pool28_part_0017
    gPool5p28_pool28_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0022 : BasePool := (.leaf ⟨((1303,
    -6146, 1870), (-4046, 697, 5110), (-4990, -2170, -3655)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0023 : BasePool := (.leaf ⟨((-2105, -5990,
    1630), (-3338, -359, -5630), (5234, -2638, -2935)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0024 : BasePool := (.node gPool5p28_pool28_part_0022
    gPool5p28_pool28_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0025 : BasePool := (.leaf ⟨((2183,
    5294, -3190), (-3806, 3817, 3730), (4870, 610, 4345)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0026 : BasePool := (.leaf ⟨((4087, 3166,
    4030), (-2434, -3337, 5090), (4510, -4670, -905)), 1, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0027 : BasePool := (.node gPool5p28_pool28_part_0025
    gPool5p28_pool28_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0028 : BasePool := (.node gPool5p28_pool28_part_0024
    gPool5p28_pool28_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0029 : BasePool := (.node gPool5p28_pool28_part_0021
    gPool5p28_pool28_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0030 : BasePool := (.node gPool5p28_pool28_part_0014
    gPool5p28_pool28_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0031 : BasePool := (.leaf ⟨((2407, 5626, 2350), (6074,
    -1993, -1450), (-530, 2710, -5945)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0032 : BasePool := (.leaf ⟨((-1129, 6278, -1510), (-6410,
    -905, 1030), (778, 1654, 6295)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0033 : BasePool := (.node gPool5p28_pool28_part_0031
    gPool5p28_pool28_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0034 : BasePool := (.leaf ⟨((5063, -1966, -3670), (4034,
    887, 5090), (-1030, -6190, 1895)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0035 : BasePool := (.leaf ⟨((-1399, -6382, 530), (-3250,
    1175, 5570), (-5518, 926, -3415)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0036 : BasePool := (.node gPool5p28_pool28_part_0034
    gPool5p28_pool28_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0037 : BasePool := (.node gPool5p28_pool28_part_0033
    gPool5p28_pool28_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0038 : BasePool := (.leaf ⟨((-2009, 4138, -4670), (5450,
    -1225, -3430), (-3038, -4934, -3065)), 1, 1, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0039 : BasePool := (.leaf ⟨((-2471, -5678, -2150), (2030,
    1415, -6070), (5722, -2954, 1225)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0040 : BasePool := (.node gPool5p28_pool28_part_0038
    gPool5p28_pool28_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0041 : BasePool := (.leaf ⟨((1945, -4790, 4030), (-4618,
    1751, 4310), (-4226, -4118, -2855)), 1, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0042 : BasePool := (.leaf ⟨((-2791, -5038, -3130),
    (-5570,
    3415, -530), (2038, 2434, -5735)), 1, 1, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0043 : BasePool := (.node gPool5p28_pool28_part_0041
    gPool5p28_pool28_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0044 : BasePool := (.node gPool5p28_pool28_part_0040
    gPool5p28_pool28_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0045 : BasePool := (.node gPool5p28_pool28_part_0037
    gPool5p28_pool28_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0046 : BasePool := (.leaf ⟨((-1015, -3370, -5530), (4682,
    -4249, 1730), (-4474,
    -3682, 3065)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0047 : BasePool := (.leaf ⟨((185, 2030, 6230), (6398,
    1289,
    -610), (-1414, 6098,
    -1945)), 1, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0048 : BasePool := (.node gPool5p28_pool28_part_0046
    gPool5p28_pool28_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0049 : BasePool := (.leaf ⟨((-6487, 734, 590), (-866,
    -6263,
    -1730), (370, -1790,
    6295)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0050 : BasePool := (.leaf ⟨((-2953, 3446, 4730), (5654,
    3047, 1310), (-1510, 4670, -4345)),
    1, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0051 : BasePool := (.node gPool5p28_pool28_part_0049
    gPool5p28_pool28_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0052 : BasePool := (.node gPool5p28_pool28_part_0048
    gPool5p28_pool28_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0053 : BasePool := (.leaf ⟨((4615, -4430, -1430), (-4622,
    -4121, -2150), (554,
    2522, -6025)), 1, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0054 : BasePool := (.leaf ⟨((4585, -4670, 370), (1918,
    1399,
    -6110), (4274, 4382,
    2345)), 1, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0055 : BasePool := (.node gPool5p28_pool28_part_0053
    gPool5p28_pool28_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0056 : BasePool := (.leaf ⟨((2711, -4030, -4402), (4402,
    4615, -1514), (4030,
    -2330, 4615)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0057 : BasePool := (.leaf ⟨((569, 6530, -58), (-3058,
    215,
    -5794), (-5770, 530,
    3065)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0058 : BasePool := (.node gPool5p28_pool28_part_0056
    gPool5p28_pool28_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0059 : BasePool := (.node gPool5p28_pool28_part_0055
    gPool5p28_pool28_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0060 : BasePool := (.node gPool5p28_pool28_part_0052
    gPool5p28_pool28_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0061 : BasePool := (.node gPool5p28_pool28_part_0045
    gPool5p28_pool28_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0062 : BasePool := (.node gPool5p28_pool28_part_0030
    gPool5p28_pool28_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0063 : BasePool := (.leaf ⟨((-1175, -5570, 3250),
    (6386, -1465, -202), (898, 3130, 5689)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0064 : BasePool := (.leaf ⟨((-3481, 2330, 5042), (-1258,
    5465, -3394), (-5410, -2770, -2455)), 1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0065 : BasePool := (.node gPool5p28_pool28_part_0063
    gPool5p28_pool28_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0066 : BasePool := (.leaf ⟨((-569, 5830, -2942),
    (-6442, -985, -706), (-1070, 2830, 5815)), 1, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0067 : BasePool := (.leaf ⟨((-5593, -790, 3326),
    (-3370, 2345, -5110), (-574, -6070, -2407)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0068 : BasePool := (.node gPool5p28_pool28_part_0066
    gPool5p28_pool28_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0069 : BasePool := (.node gPool5p28_pool28_part_0065
    gPool5p28_pool28_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0070 : BasePool := (.leaf ⟨((-2057,
    5950, -1826), (5230, 2695, 2890), (3374, -550, -5593)), 1, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0071 : BasePool := (.leaf ⟨((5735, -3130,
    530), (1766, 4055, 4838), (-2638, -4090, 4391)), 1, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0072 : BasePool := (.node gPool5p28_pool28_part_0070
    gPool5p28_pool28_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0073 : BasePool := (.leaf ⟨((-4889, 3430,
    -2702), (4298, 3065, -3886), (-770, -4670, -4535)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0074 : BasePool := (.leaf ⟨((-1465, -5230,
    -3670), (6334, -695, -1538), (838, -3890, 5209)), 1, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0075 : BasePool := (.node gPool5p28_pool28_part_0073
    gPool5p28_pool28_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0076 : BasePool := (.node gPool5p28_pool28_part_0072
    gPool5p28_pool28_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0077 : BasePool := (.node gPool5p28_pool28_part_0069
    gPool5p28_pool28_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0078 : BasePool := (.leaf ⟨((-185, -2030, -6230), (434,
    6215, -2038), (6538, -470, -41)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0079 : BasePool := (.leaf ⟨((6185,
    -2170, -70), (1834, 5335, -3338), (1162, 3130, 5641)), 1, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0080 : BasePool := (.node gPool5p28_pool28_part_0078
    gPool5p28_pool28_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0081 : BasePool := (.leaf ⟨((-569,
    6442, -1070), (-5830, -985, -2830), (-2942, 706, 5815)), 1, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0082 : BasePool := (.leaf ⟨((3383, 5606,
    -310), (-2794, 1367, -5770), (-4870, 3110, 3095)), 1, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0083 : BasePool := (.node gPool5p28_pool28_part_0081
    gPool5p28_pool28_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0084 : BasePool := (.node gPool5p28_pool28_part_0080
    gPool5p28_pool28_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0085 : BasePool := (.leaf ⟨((-1225, 5450, -3430), (4138,
    -2009, -4670), (-4934, -3038, -3065)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0086 : BasePool := (.leaf ⟨((-313, 6134, -2290), (-2134,
    -2263, -5770), (-6190, 470, 2105)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0087 : BasePool := (.node gPool5p28_pool28_part_0085
    gPool5p28_pool28_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0088 : BasePool := (.leaf ⟨((-3575, 3250, -4430), (302,
    -5161, -4030), (-5486, -2402, 2665)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0089 : BasePool := (.leaf ⟨((3383, -2794, -4870), (5606,
    1367, 3110), (-310, -5770, 3095)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0090 : BasePool := (.node gPool5p28_pool28_part_0088
    gPool5p28_pool28_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0091 : BasePool := (.node gPool5p28_pool28_part_0087
    gPool5p28_pool28_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0092 : BasePool := (.node gPool5p28_pool28_part_0084
    gPool5p28_pool28_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0093 : BasePool := (.node gPool5p28_pool28_part_0077
    gPool5p28_pool28_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0094 : BasePool := (.leaf ⟨((2009, 3038, 5450), (-4670,
    -3065, 3430), (4138, -4934,
    1225)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0095 : BasePool := (.leaf ⟨((4825, 4150, 1570), (2458,
    -569,
    -6050), (-3694, 5042, -1975)),
    1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0096 : BasePool := (.node gPool5p28_pool28_part_0094
    gPool5p28_pool28_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0097 : BasePool := (.leaf ⟨((4327, -4886, 610), (-4486,
    -3577, 3170), (-2030, -2510,
    -5705)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0098 : BasePool := (.leaf ⟨((-425, 6250, 1930), (6022,
    1129,
    -2330), (-2554, 1622,
    -5815)), 1, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0099 : BasePool := (.node gPool5p28_pool28_part_0097
    gPool5p28_pool28_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0100 : BasePool := (.node gPool5p28_pool28_part_0096
    gPool5p28_pool28_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0101 : BasePool := (.leaf ⟨((1415, -5266, 3638), (-2770,
    2855, 5210),
    (-5770, -2662, -1609)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0102 : BasePool := (.leaf ⟨((1625, -814, -6298), (-5570,
    -3305, -1010),
    (-3050, 5602, -1511)), 1, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0103 : BasePool := (.node gPool5p28_pool28_part_0101
    gPool5p28_pool28_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0104 : BasePool := (.leaf ⟨((-3625, 5294, -1342), (-4930,
    -3865,
    -1930), (-2350, -58, 6119)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0105 : BasePool := (.leaf ⟨((5495, -2710, 2330), (1190,
    5417, 3494),
    (-3370, -2506, 5033)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0106 : BasePool := (.node gPool5p28_pool28_part_0104
    gPool5p28_pool28_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0107 : BasePool := (.node gPool5p28_pool28_part_0103
    gPool5p28_pool28_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0108 : BasePool := (.node gPool5p28_pool28_part_0100
    gPool5p28_pool28_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0109 : BasePool := (.leaf ⟨((-5305, 3050, -2350),
    (3110, 5753, 446), (2270, -754, -6103)), 1, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0110 : BasePool := (.leaf ⟨((-2345, -4382, -4274), (6110,
    -1399, -1918), (370, -4670, 4585)), 1, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0111 : BasePool := (.node gPool5p28_pool28_part_0109
    gPool5p28_pool28_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0112 : BasePool := (.leaf ⟨((-2585, -5654, -2078),
    (4730, -505, -4510), (3730, -3278, 4279)), 1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0113 : BasePool := (.leaf ⟨((-1415, -6074, -2018),
    (5770, -2105, 2290), (-2770, -1282, 5801)), 1, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0114 : BasePool := (.node gPool5p28_pool28_part_0112
    gPool5p28_pool28_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0115 : BasePool := (.node gPool5p28_pool28_part_0111
    gPool5p28_pool28_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0116 : BasePool := (.leaf ⟨((1367,
    5606, -3110), (-2794, 3383, 4870), (5770, 310, 3095)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0117 : BasePool := (.leaf ⟨((919, -6158,
    -2050), (-6350, -425, -1570), (1342, 2206, -6025)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0118 : BasePool := (.node gPool5p28_pool28_part_0116
    gPool5p28_pool28_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0119 : BasePool := (.leaf ⟨((-4649,
    4618, 170), (-3110, -3305, 4730), (3418, 3274, 4535)), 2, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0120 : BasePool := (.leaf ⟨((-2759, -5462,
    -2350), (310, 2455, -6070), (5938, -2666, -775)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0121 : BasePool := (.node gPool5p28_pool28_part_0119
    gPool5p28_pool28_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0122 : BasePool := (.node gPool5p28_pool28_part_0118
    gPool5p28_pool28_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0123 : BasePool := (.node gPool5p28_pool28_part_0115
    gPool5p28_pool28_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0124 : BasePool := (.node gPool5p28_pool28_part_0108
    gPool5p28_pool28_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0125 : BasePool := (.node gPool5p28_pool28_part_0093
    gPool5p28_pool28_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0126 : BasePool := (.node gPool5p28_pool28_part_0062
    gPool5p28_pool28_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0127 : BasePool := (.leaf ⟨((6055, -1910, -1630), (-2198,
    -6089, -1030), (-1214, 1498,
    -6265)), 2, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0128 : BasePool := (.leaf ⟨((-5335, 770, 3730), (3682,
    -599,
    5390), (974, 6482, 55)), 2,
    1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0129 : BasePool := (.node gPool5p28_pool28_part_0127
    gPool5p28_pool28_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0130 : BasePool := (.leaf ⟨((41, -2662, -5990), (-4730,
    4135, -1870), (4538, 4334, -1895)),
    2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0131 : BasePool := (.leaf ⟨((5977, -2414, 1190), (-2414,
    -3527, 4970), (-1190, -4970, -4105)), 2,
    1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0132 : BasePool := (.node gPool5p28_pool28_part_0130
    gPool5p28_pool28_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0133 : BasePool := (.node gPool5p28_pool28_part_0129
    gPool5p28_pool28_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0134 : BasePool := (.leaf ⟨((-5095, 3890, -1370), (-3778,
    -3529, 4030), (1654, 3922,
    4985)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0135 : BasePool := (.leaf ⟨((-2953, -1510, -5654),
    (-4730,
    4345, 1310), (3446, 4670,
    -3047)), 2, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0136 : BasePool := (.node gPool5p28_pool28_part_0134
    gPool5p28_pool28_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0137 : BasePool := (.leaf ⟨((295, 4930, 4310), (-6494,
    775,
    -442), (-842, -4250,
    4919)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0138 : BasePool := (.leaf ⟨((5671, -2270, 2378), (3278,
    4265, -3746), (-250, 4430, 4825)),
    2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0139 : BasePool := (.node gPool5p28_pool28_part_0137
    gPool5p28_pool28_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0140 : BasePool := (.node gPool5p28_pool28_part_0136
    gPool5p28_pool28_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0141 : BasePool := (.node gPool5p28_pool28_part_0133
    gPool5p28_pool28_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0142 : BasePool := (.leaf ⟨((-4345, 4730, -1310), (-4906,
    -4135, 1342),
    (142, 1870, 6281)), 2, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0143 : BasePool := (.leaf ⟨((-2521, 590, 6022), (-1822,
    -6295, -146), (5770,
    -1730, 2585)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0144 : BasePool := (.node gPool5p28_pool28_part_0142
    gPool5p28_pool28_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0145 : BasePool := (.leaf ⟨((5063, -4150, 334), (-3050,
    -4055, -4150),
    (2834, 3050, -5063)), 2, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0146 : BasePool := (.leaf ⟨((3095, -5770, 310), (-5546,
    -3065, -1678),
    (1622, 530, -6329)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0147 : BasePool := (.node gPool5p28_pool28_part_0145
    gPool5p28_pool28_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0148 : BasePool := (.node gPool5p28_pool28_part_0144
    gPool5p28_pool28_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0149 : BasePool := (.leaf ⟨((-4105, 4130, 3010), (-4046,
    -4985, 1322), (3122, -1030, 5671)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0150 : BasePool := (.leaf ⟨((-4681, 3590, -2858), (1958,
    5255,
    3394), (4150, 1570, -4825)), 2, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0151 : BasePool := (.node gPool5p28_pool28_part_0149
    gPool5p28_pool28_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0152 : BasePool := (.leaf ⟨((4615, 4030, 2330), (2686,
    -4985,
    3302), (3802, -1370, -5161)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0153 : BasePool := (.leaf ⟨((-1609, 5210, -3638), (2662,
    -2855,
    -5266), (-5770, -2770, -1415)), 2, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0154 : BasePool := (.node gPool5p28_pool28_part_0152
    gPool5p28_pool28_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0155 : BasePool := (.node gPool5p28_pool28_part_0151
    gPool5p28_pool28_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0156 : BasePool := (.node gPool5p28_pool28_part_0148
    gPool5p28_pool28_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0157 : BasePool := (.node gPool5p28_pool28_part_0141
    gPool5p28_pool28_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0158 : BasePool := (.leaf ⟨((2855,
    -5830, 910), (5866, 2695, -1138), (638, 1310, 6391)), 2, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0159 : BasePool := (.leaf ⟨((-3001, 3470,
    -4682), (-818, -5465, -3526), (-5770, -1030, 2935)), 2, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0160 : BasePool := (.node gPool5p28_pool28_part_0158
    gPool5p28_pool28_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0161 : BasePool := (.leaf ⟨((185,
    6230, -2030), (1414, 1945, 6098), (6398, -610, -1289)), 2, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0162 : BasePool := (.leaf ⟨((-2695, -3130,
    -5090), (-826, -5335, 3718), (-5918, 2170, 1799)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0163 : BasePool := (.node gPool5p28_pool28_part_0161
    gPool5p28_pool28_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0164 : BasePool := (.node gPool5p28_pool28_part_0160
    gPool5p28_pool28_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0165 : BasePool := (.leaf ⟨((4697, -4570, -146), (-490,
    -295, -6530), (4546, 4690, -553)), 2, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0166 : BasePool := (.leaf ⟨((-5671, 3278, 250), (-2270,
    -4265, 4430), (2378, 3746, 4825)), 2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0167 : BasePool := (.node gPool5p28_pool28_part_0165
    gPool5p28_pool28_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0168 : BasePool := (.leaf ⟨((6169, -842, -2050), (-1370,
    -6215, -1570), (-1742, 1906, -6025)), 2, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0169 : BasePool := (.leaf ⟨((-6089, 2302, 770), (350,
    -1225,
    6430), (2402, 6014, 1015)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0170 : BasePool := (.node gPool5p28_pool28_part_0168
    gPool5p28_pool28_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0171 : BasePool := (.node gPool5p28_pool28_part_0167
    gPool5p28_pool28_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0172 : BasePool := (.node gPool5p28_pool28_part_0164
    gPool5p28_pool28_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0173 : BasePool := (.leaf ⟨((1751, -4618, -4310), (-4790,
    1945, -4030), (4118, 4226, -2855)), 2, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0174 : BasePool := (.leaf ⟨((2345, -3010, -5330), (5762,
    -841, 3010), (-2066, -5762, 2345)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0175 : BasePool := (.node gPool5p28_pool28_part_0173
    gPool5p28_pool28_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0176 : BasePool := (.leaf ⟨((215, 6530, -530), (3058,
    -569,
    -5770), (-5794, -58, -3065)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0177 : BasePool := (.leaf ⟨((-2087, -2834, -5530),
    (-3934,
    -3913, 3490), (-4810, 4430, -455)), 2, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0178 : BasePool := (.node gPool5p28_pool28_part_0176
    gPool5p28_pool28_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0179 : BasePool := (.node gPool5p28_pool28_part_0175
    gPool5p28_pool28_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0180 : BasePool := (.leaf ⟨((-4105, -5110, 70), (-1498,
    1289, 6250), (-4886, 3898, -1975)), 2, 4,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0181 : BasePool := (.leaf ⟨((-55, 5390, 3730), (-6482,
    -599,
    770), (974, -3682, 5335)), 2, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0182 : BasePool := (.node gPool5p28_pool28_part_0180
    gPool5p28_pool28_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0183 : BasePool := (.leaf ⟨((-743, 4774, 4430), (3626,
    4007,
    -3710), (-5410, 2030, -3095)), 2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0184 : BasePool := (.leaf ⟨((-2665, -5830, -1370),
    (-5962,
    2441, 1210), (-566, 1738, -6295)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0185 : BasePool := (.node gPool5p28_pool28_part_0183
    gPool5p28_pool28_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0186 : BasePool := (.node gPool5p28_pool28_part_0182
    gPool5p28_pool28_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0187 : BasePool := (.node gPool5p28_pool28_part_0179
    gPool5p28_pool28_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0188 : BasePool := (.node gPool5p28_pool28_part_0172
    gPool5p28_pool28_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0189 : BasePool := (.node gPool5p28_pool28_part_0157
    gPool5p28_pool28_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0190 : BasePool := (.leaf ⟨((6055, -2390, 770), (-1562,
    -5159, -3730), (1966,
    3262, -5335)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0191 : BasePool := (.leaf ⟨((-1433, 5794, -2710), (-5294,
    -2633, -2830), (-3590,
    1570, 5255)), 2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0192 : BasePool := (.node gPool5p28_pool28_part_0190
    gPool5p28_pool28_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0193 : BasePool := (.leaf ⟨((41, -6538, -470), (-6230,
    -185,
    2030), (-2038,
    434, -6215)), 2, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0194 : BasePool := (.leaf ⟨((-2935, -5770, 1030), (4682,
    -3001, -3470), (3526, -818,
    5465)), 2, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0195 : BasePool := (.node gPool5p28_pool28_part_0193
    gPool5p28_pool28_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0196 : BasePool := (.node gPool5p28_pool28_part_0192
    gPool5p28_pool28_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0197 : BasePool := (.leaf ⟨((1975, 5782, -2374), (-6250,
    1799, -818),
    (-70, 2510, 6055)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0198 : BasePool := (.leaf ⟨((5465, -3394, 1258), (-2770,
    -2455, 5410), (-2330,
    -5042, -3481)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0199 : BasePool := (.node gPool5p28_pool28_part_0197
    gPool5p28_pool28_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0200 : BasePool := (.leaf ⟨((-1625, -3866, -5038),
    (-1930,
    5255, -3410),
    (6050, 638, -2441)), 2, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0201 : BasePool := (.leaf ⟨((695, -790, -6470), (1850,
    6263,
    -566), (6250,
    -1766, 887)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0202 : BasePool := (.node gPool5p28_pool28_part_0200
    gPool5p28_pool28_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0203 : BasePool := (.node gPool5p28_pool28_part_0199
    gPool5p28_pool28_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0204 : BasePool := (.node gPool5p28_pool28_part_0196
    gPool5p28_pool28_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0205 : BasePool := (.leaf ⟨((-6025, 1742, 1906), (-2050,
    -6169, -842), (1570, -1370, 6215)), 2, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0206 : BasePool := (.leaf ⟨((-4105, 4970, -1190), (-4970,
    -3527, 2414), (1190, 2414, 5977)), 2, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0207 : BasePool := (.node gPool5p28_pool28_part_0205
    gPool5p28_pool28_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0208 : BasePool := (.leaf ⟨((-4345, 3530, -3410),
    (-4790, -2057, 3974), (1070, 5126, 3943)), 2, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0209 : BasePool := (.leaf ⟨((-2105, -6074, -1282),
    (-5770, 1415, 2770), (-2290, 2018, -5801)), 2, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0210 : BasePool := (.node gPool5p28_pool28_part_0208
    gPool5p28_pool28_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0211 : BasePool := (.node gPool5p28_pool28_part_0207
    gPool5p28_pool28_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0212 : BasePool := (.leaf ⟨((775,
    -2666, -5938), (-6070, -2455, 310), (-2350, 5462, -2759)), 2, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0213 : BasePool := (.leaf ⟨((5095,
    -530, -4090), (-3890, -2777, -4486), (-1370, 5914, -2473)), 2, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0214 : BasePool := (.node gPool5p28_pool28_part_0212
    gPool5p28_pool28_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0215 : BasePool := (.leaf ⟨((-695, 4702, 4514), (-6110,
    1111, -2098), (-2270, -4430, 4265)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0216 : BasePool := (.leaf ⟨((2105, -3814, -4898), (470,
    5255, -3890), (6190, 898, 1961)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0217 : BasePool := (.node gPool5p28_pool28_part_0215
    gPool5p28_pool28_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0218 : BasePool := (.node gPool5p28_pool28_part_0214
    gPool5p28_pool28_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0219 : BasePool := (.node gPool5p28_pool28_part_0211
    gPool5p28_pool28_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0220 : BasePool := (.node gPool5p28_pool28_part_0204
    gPool5p28_pool28_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0221 : BasePool := (.leaf ⟨((-1465, 6386, 202), (-5570,
    -1175, -3250), (-3130, -898, 5689)),
    2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0222 : BasePool := (.leaf ⟨((5735, -2638, -1766), (530,
    4391, -4838), (3130, 4090, 4055)), 2, 6, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0223 : BasePool := (.node gPool5p28_pool28_part_0221
    gPool5p28_pool28_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0224 : BasePool := (.leaf ⟨((-4585, 4274, 1918), (-370,
    2345, -6110), (-4670, -4382, -1399)), 2, 6,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0225 : BasePool := (.leaf ⟨((-1225, -526, 6418), (-6430,
    455, -1190), (-350, -6518, -601)), 2, 6, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0226 : BasePool := (.node gPool5p28_pool28_part_0224
    gPool5p28_pool28_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0227 : BasePool := (.node gPool5p28_pool28_part_0223
    gPool5p28_pool28_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0228 : BasePool := (.leaf ⟨((-905, 1654, 6278), (1030,
    6295,
    -1510), (-6410, 778, -1129)), 2,
    6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0229 : BasePool := (.leaf ⟨((1751, 4618, 4310), (4790,
    1945,
    -4030), (-4118, 4226, -2855)), 3, 1, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0230 : BasePool := (.node gPool5p28_pool28_part_0228
    gPool5p28_pool28_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0231 : BasePool := (.leaf ⟨((695, -5990, 2570), (6518,
    649,
    -250), (-26, 2582, 6025)), 3, 1, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0232 : BasePool := (.leaf ⟨((-3017, 1394, 5650), (2194,
    6167, -350), (-5390, 1730, -3305)), 3, 1, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0233 : BasePool := (.node gPool5p28_pool28_part_0231
    gPool5p28_pool28_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0234 : BasePool := (.node gPool5p28_pool28_part_0230
    gPool5p28_pool28_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0235 : BasePool := (.node gPool5p28_pool28_part_0227
    gPool5p28_pool28_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0236 : BasePool := (.leaf ⟨((-1433, -5794, 2710), (5294,
    -2633, -2830), (3590, 1570,
    5255)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0237 : BasePool := (.leaf ⟨((-7, 5074, -4150), (4274,
    -3143,
    -3850), (-4970, -2710,
    -3305)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0238 : BasePool := (.node gPool5p28_pool28_part_0236
    gPool5p28_pool28_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0239 : BasePool := (.leaf ⟨((-1289, 6398, 610), (2030,
    -185,
    6230), (6098, 1414,
    -1945)), 3, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0240 : BasePool := (.leaf ⟨((-6407, 674, 1210), (926,
    6343,
    1370), (-1030, 1510, -6295)),
    3, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0241 : BasePool := (.node gPool5p28_pool28_part_0239
    gPool5p28_pool28_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0242 : BasePool := (.node gPool5p28_pool28_part_0238
    gPool5p28_pool28_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0243 : BasePool := (.leaf ⟨((3479, -2978, -4690), (610,
    5705, -3170), (5522, 1246,
    3305)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0244 : BasePool := (.leaf ⟨((-743, -4774, -4430), (-3626,
    4007, -3710), (5410, 2030,
    -3095)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0245 : BasePool := (.node gPool5p28_pool28_part_0243
    gPool5p28_pool28_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0246 : BasePool := (.leaf ⟨((1129, -778, -6410), (-1510,
    6295, -1030), (6278,
    1654, 905)), 3, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0247 : BasePool := (.leaf ⟨((-1129, -1622, -6250), (2330,
    5815, -1930), (6022, -2554,
    -425)), 3, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0248 : BasePool := (.node gPool5p28_pool28_part_0246
    gPool5p28_pool28_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0249 : BasePool := (.node gPool5p28_pool28_part_0245
    gPool5p28_pool28_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0250 : BasePool := (.node gPool5p28_pool28_part_0242
    gPool5p28_pool28_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0251 : BasePool := (.node gPool5p28_pool28_part_0235
    gPool5p28_pool28_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0252 : BasePool := (.node gPool5p28_pool28_part_0220
    gPool5p28_pool28_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0253 : BasePool := (.node gPool5p28_pool28_part_0189
    gPool5p28_pool28_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0254 : BasePool := (.node gPool5p28_pool28_part_0126
    gPool5p28_pool28_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0255 : BasePool := (.leaf ⟨((5353,
    -3646, -1010), (3746, 5353, 530), (530, -1010, 6455)), 3, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0256 : BasePool := (.leaf ⟨((-4793, 2750,
    3526), (-2050, -5945, 1850), (3974, 250, 5207)), 3, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0257 : BasePool := (.node gPool5p28_pool28_part_0255
    gPool5p28_pool28_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0258 : BasePool := (.leaf ⟨((-3577, 3130,
    4514), (-5450, -2695, -2450), (686, -5090, 4073)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0259 : BasePool := (.leaf ⟨((-601, -1190,
    -6418), (-6518, 455, 526), (350, 6430, -1225)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0260 : BasePool := (.node gPool5p28_pool28_part_0258
    gPool5p28_pool28_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0261 : BasePool := (.node gPool5p28_pool28_part_0257
    gPool5p28_pool28_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0262 : BasePool := (.leaf ⟨((-2585,
    1730, 5770), (146, 6295, -1822), (-6022, -590, -2521)), 3, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0263 : BasePool := (.leaf ⟨((2473, -6070,
    -86), (-5990, -2455, 1030), (-986, -310, -6473)), 3, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0264 : BasePool := (.node gPool5p28_pool28_part_0262
    gPool5p28_pool28_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0265 : BasePool := (.leaf ⟨((1945, 6230,
    610), (1414, 185, -6398), (-6098, 2030, -1289)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0266 : BasePool := (.leaf ⟨((2855, 5830, -910),
    (-5866, 2695, -1138), (-638, 1310, 6391)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0267 : BasePool := (.node gPool5p28_pool28_part_0265
    gPool5p28_pool28_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0268 : BasePool := (.node gPool5p28_pool28_part_0264
    gPool5p28_pool28_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0269 : BasePool := (.node gPool5p28_pool28_part_0261
    gPool5p28_pool28_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0270 : BasePool := (.leaf ⟨((-7, 6430, 1274), (-6110,
    455,
    -2330), (-2374, -1190, 5993)), 3, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0271 : BasePool := (.leaf ⟨((185,
    -6230, 2030), (-1414, 1945, 6098), (-6398, -610, -1289)), 3, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0272 : BasePool := (.node gPool5p28_pool28_part_0270
    gPool5p28_pool28_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0273 : BasePool := (.leaf ⟨((-2695, 3130, 5090), (826,
    -5335, 3718), (5918, 2170, 1799)), 3, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0274 : BasePool := (.leaf ⟨((-3625, 4930, -2350), (-5294,
    -3865, 58), (-1342, 1930, 6119)), 3, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0275 : BasePool := (.node gPool5p28_pool28_part_0273
    gPool5p28_pool28_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0276 : BasePool := (.node gPool5p28_pool28_part_0272
    gPool5p28_pool28_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0277 : BasePool := (.leaf ⟨((455, 5530, -3490), (2906,
    -3305, -4858), (-5858, -1210, -2681)), 3, 3, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0278 : BasePool := (.leaf ⟨((1801, 3110, 5482), (-6218,
    -55,
    2074), (1030, -5770, 2935)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0279 : BasePool := (.node gPool5p28_pool28_part_0277
    gPool5p28_pool28_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0280 : BasePool := (.leaf ⟨((505, 4730, 4510), (-5654,
    2585,
    -2078), (-3278, -3730, 4279)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0281 : BasePool := (.leaf ⟨((4375, 4430, 2050), (4546,
    -2695, -3878), (-1778, 4010, -4871)), 3, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0282 : BasePool := (.node gPool5p28_pool28_part_0280
    gPool5p28_pool28_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0283 : BasePool := (.node gPool5p28_pool28_part_0279
    gPool5p28_pool28_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0284 : BasePool := (.node gPool5p28_pool28_part_0276
    gPool5p28_pool28_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0285 : BasePool := (.node gPool5p28_pool28_part_0269
    gPool5p28_pool28_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0286 : BasePool := (.leaf ⟨((1399, 6110, 1918), (-4382,
    2345, -4274), (-4670, -370,
    4585)), 3, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0287 : BasePool := (.leaf ⟨((2359, -2050, -5762), (-4862,
    -4375, -434), (-3710, 4430,
    -3095)), 3, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0288 : BasePool := (.node gPool5p28_pool28_part_0286
    gPool5p28_pool28_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0289 : BasePool := (.leaf ⟨((2119, -4870, -3842), (4342,
    -1735, 4594), (-4430,
    -4030, 2665)), 3, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0290 : BasePool := (.leaf ⟨((-1337, -6334, 1030), (5134,
    -1687, -3710), (3850, 50,
    5305)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0291 : BasePool := (.node gPool5p28_pool28_part_0289
    gPool5p28_pool28_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0292 : BasePool := (.node gPool5p28_pool28_part_0288
    gPool5p28_pool28_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0293 : BasePool := (.leaf ⟨((6295, -1210, -1370), (-1738,
    -2441, -5830),
    (566, 5962, -2665)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0294 : BasePool := (.leaf ⟨((5033, -3494, 2330), (-2506,
    -5417, -2710), (3370,
    1190, -5495)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0295 : BasePool := (.node gPool5p28_pool28_part_0293
    gPool5p28_pool28_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0296 : BasePool := (.leaf ⟨((-505, 6490, 770), (-1078,
    679,
    -6430), (-6446,
    -622, 1015)), 3, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0297 : BasePool := (.leaf ⟨((887, -1766, -6250), (566,
    -6263, 1850), (-6470, -790,
    -695)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0298 : BasePool := (.node gPool5p28_pool28_part_0296
    gPool5p28_pool28_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0299 : BasePool := (.node gPool5p28_pool28_part_0295
    gPool5p28_pool28_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0300 : BasePool := (.node gPool5p28_pool28_part_0292
    gPool5p28_pool28_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0301 : BasePool := (.leaf ⟨((5047, -3646, 2050), (-3346,
    -5447,
    -1450), (2510, 70, -6055)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0302 : BasePool := (.leaf ⟨((-5767, -194, 3110), (3106,
    167,
    5770),
    (-250, 6550, -55)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0303 : BasePool := (.node gPool5p28_pool28_part_0301
    gPool5p28_pool28_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0304 : BasePool := (.leaf ⟨((-5801, 2018, 2290), (-2770,
    -1415, -5770),
    (-1282, -6074, 2105)), 3, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0305 : BasePool := (.leaf ⟨((-1433, 5294, -3590), (-5794,
    -2633, -1570),
    (-2710, 2830, 5255)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0306 : BasePool := (.node gPool5p28_pool28_part_0304
    gPool5p28_pool28_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0307 : BasePool := (.node gPool5p28_pool28_part_0303
    gPool5p28_pool28_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0308 : BasePool := (.leaf ⟨((905, -6410, -1030), (-170,
    -1063, 6466), (-6490, -866, -313)), 3, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0309 : BasePool := (.leaf ⟨((-3305, 2906, 4858), (5530,
    455,
    3490), (1210, 5858, -2681)), 3, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0310 : BasePool := (.node gPool5p28_pool28_part_0308
    gPool5p28_pool28_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0311 : BasePool := (.leaf ⟨((2855, 5866, 638), (-5830,
    2695,
    1310), (910, -1138, 6391)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0312 : BasePool := (.leaf ⟨((-5705, -118, 3226), (-2390,
    -4249, -4382),
    (2170, -4990, 3655)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0313 : BasePool := (.node gPool5p28_pool28_part_0311
    gPool5p28_pool28_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0314 : BasePool := (.node gPool5p28_pool28_part_0310
    gPool5p28_pool28_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0315 : BasePool := (.node gPool5p28_pool28_part_0307
    gPool5p28_pool28_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0316 : BasePool := (.node gPool5p28_pool28_part_0300
    gPool5p28_pool28_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0317 : BasePool := (.node gPool5p28_pool28_part_0285
    gPool5p28_pool28_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0318 : BasePool := (.leaf ⟨((-3065,
    5462, -1934), (1370, 2809, 5762), (5630, 2290, -2455)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0319 : BasePool := (.leaf ⟨((-5945, 2750,
    250), (2350, 4727, 3886), (1450, 3614, -5273)), 3, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0320 : BasePool := (.node gPool5p28_pool28_part_0318
    gPool5p28_pool28_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0321 : BasePool := (.leaf ⟨((-4345, 3730,
    -3190), (-610, 3817, 5294), (4870, 3806, -2183)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0322 : BasePool := (.leaf ⟨((-4745, -4270,
    -1490), (4430, -4823, -286), (-910, -1214, 6377)), 3, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0323 : BasePool := (.node gPool5p28_pool28_part_0321
    gPool5p28_pool28_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0324 : BasePool := (.node gPool5p28_pool28_part_0320
    gPool5p28_pool28_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0325 : BasePool := (.leaf ⟨((455, -4430, -4810), (3490,
    -3913, 3934), (-5530, -2834, 2087)), 3, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0326 : BasePool := (.leaf ⟨((-2695, -5918, -826), (-5090,
    1799, 3718), (-3130, 2170, -5335)), 3, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0327 : BasePool := (.node gPool5p28_pool28_part_0325
    gPool5p28_pool28_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0328 : BasePool := (.leaf ⟨((-1625, -6274, 982), (5570,
    -1895, -2890), (3050, 118, 5801)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0329 : BasePool := (.leaf ⟨((-215, -4342, 4906), (6470,
    631,
    842), (-1030, 4870, 4265)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0330 : BasePool := (.node gPool5p28_pool28_part_0328
    gPool5p28_pool28_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0331 : BasePool := (.node gPool5p28_pool28_part_0327
    gPool5p28_pool28_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0332 : BasePool := (.node gPool5p28_pool28_part_0324
    gPool5p28_pool28_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0333 : BasePool := (.leaf ⟨((-985, -5762, 2966), (4430,
    1591, 4562), (-4730, 2690, 3655)), 3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0334 : BasePool := (.leaf ⟨((-55, 5950, 2750), (4130,
    2167,
    -4606), (-5090, 1694, -3767)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0335 : BasePool := (.node gPool5p28_pool28_part_0333
    gPool5p28_pool28_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0336 : BasePool := (.leaf ⟨((2455, -6070, 310), (5990,
    2473,
    986), (-1030, -86, 6473)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0337 : BasePool := (.leaf ⟨((1399, 4382, 4670), (-6110,
    2345, -370), (-1918, -4274, 4585)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0338 : BasePool := (.node gPool5p28_pool28_part_0336
    gPool5p28_pool28_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0339 : BasePool := (.node gPool5p28_pool28_part_0335
    gPool5p28_pool28_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0340 : BasePool := (.leaf ⟨((5977, -1414, -2290), (-1114,
    -6377, 1030), (-2450, -550, -6055)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0341 : BasePool := (.leaf ⟨((2569, 5942, -1030), (-4550,
    1175, -4570), (-3958, 2506, 4585)), 4, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0342 : BasePool := (.node gPool5p28_pool28_part_0340
    gPool5p28_pool28_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0343 : BasePool := (.leaf ⟨((1945, 5810, 2330), (5902,
    -889,
    -2710), (-2086, 2902, -5495)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0344 : BasePool := (.leaf ⟨((-1225, -5450, 3430), (-4138,
    -2009, -4670), (4934, -3038, -3065)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0345 : BasePool := (.node gPool5p28_pool28_part_0343
    gPool5p28_pool28_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0346 : BasePool := (.node gPool5p28_pool28_part_0342
    gPool5p28_pool28_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0347 : BasePool := (.node gPool5p28_pool28_part_0339
    gPool5p28_pool28_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0348 : BasePool := (.node gPool5p28_pool28_part_0332
    gPool5p28_pool28_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0349 : BasePool := (.leaf ⟨((679, -1078, -6430), (6490,
    -505, 770), (-622, -6446,
    1015)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0350 : BasePool := (.leaf ⟨((-4055, -4090, -3130),
    (-4838,
    4391, 530), (1766, 2638, -5735)),
    4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0351 : BasePool := (.node gPool5p28_pool28_part_0349
    gPool5p28_pool28_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0352 : BasePool := (.leaf ⟨((41, 6538, -470), (6230,
    -185,
    -2030), (-2038, -434, -6215)),
    4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0353 : BasePool := (.leaf ⟨((2455, -310, -6070), (5462,
    -2759, 2350), (-2666, -5938, -775)), 4, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0354 : BasePool := (.node gPool5p28_pool28_part_0352
    gPool5p28_pool28_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0355 : BasePool := (.node gPool5p28_pool28_part_0351
    gPool5p28_pool28_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0356 : BasePool := (.leaf ⟨((-1895, 5090, -3670), (2722,
    4121, 4310), (5654, -278,
    -3305)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0357 : BasePool := (.leaf ⟨((4471, -4222, 2270), (-2350,
    775, 6070), (-4178, -4954,
    -985)), 4, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0358 : BasePool := (.node gPool5p28_pool28_part_0356
    gPool5p28_pool28_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0359 : BasePool := (.leaf ⟨((1801, -5482, 3110), (-1030,
    2935, 5770), (-6218,
    -2074, -55)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0360 : BasePool := (.leaf ⟨((-343, -4010, -5174), (-5450,
    -2695, 2450), (-3626,
    4430, -3193)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0361 : BasePool := (.node gPool5p28_pool28_part_0359
    gPool5p28_pool28_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0362 : BasePool := (.node gPool5p28_pool28_part_0358
    gPool5p28_pool28_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0363 : BasePool := (.node gPool5p28_pool28_part_0355
    gPool5p28_pool28_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0364 : BasePool := (.leaf ⟨((-1961, -6190, -898), (-4898,
    2105, -3814), (3890, -470, -5255)), 4, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0365 : BasePool := (.leaf ⟨((-1289, 2030, 6098), (-6398,
    185,
    -1414), (-610, -6230, 1945)), 4, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0366 : BasePool := (.node gPool5p28_pool28_part_0364
    gPool5p28_pool28_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0367 : BasePool := (.leaf ⟨((1031, -6350, 1258), (3842,
    -425,
    -5294), (5210, 1570, 3655)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0368 : BasePool := (.leaf ⟨((-3481, 370, 5542), (-5458,
    985,
    -3494),
    (-1030, -6470, -215)), 4, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0369 : BasePool := (.node gPool5p28_pool28_part_0367
    gPool5p28_pool28_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0370 : BasePool := (.node gPool5p28_pool28_part_0366
    gPool5p28_pool28_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0371 : BasePool := (.leaf ⟨((-4697, 3410, -3046), (3490,
    5495, 770), (2954, -1070, -5753)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0372 : BasePool := (.leaf ⟨((1465, 5570, -3130), (6386,
    -1175,
    898), (202, -3250, -5689)), 4, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0373 : BasePool := (.node gPool5p28_pool28_part_0371
    gPool5p28_pool28_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0374 : BasePool := (.leaf ⟨((-1225, 6070, -2150), (4666,
    2345,
    3962), (4438, -790, -4759)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0375 : BasePool := (.leaf ⟨((-5335, 3730, -770), (-974,
    -55,
    6482),
    (3682, 5390, 599)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0376 : BasePool := (.node gPool5p28_pool28_part_0374
    gPool5p28_pool28_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0377 : BasePool := (.node gPool5p28_pool28_part_0373
    gPool5p28_pool28_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0378 : BasePool := (.node gPool5p28_pool28_part_0370
    gPool5p28_pool28_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0379 : BasePool := (.node gPool5p28_pool28_part_0363
    gPool5p28_pool28_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0380 : BasePool := (.node gPool5p28_pool28_part_0348
    gPool5p28_pool28_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0381 : BasePool := (.node gPool5p28_pool28_part_0317
    gPool5p28_pool28_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0382 : BasePool := (.leaf ⟨((-6103, 2350, -446), (-2270,
    -5305, 3110), (754, 3050, 5753)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0383 : BasePool := (.leaf ⟨((5945, -2570, -1010), (2486,
    6025, -698), (1202, 250, 6439)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0384 : BasePool := (.node gPool5p28_pool28_part_0382
    gPool5p28_pool28_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0385 : BasePool := (.leaf ⟨((-2057, -5950, 1826), (-5230,
    2695, 2890), (-3374, -550, -5593)), 4, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0386 : BasePool := (.leaf ⟨((-3463, 1534, 5350), (2834,
    -4937, 3250), (4790, 4030, 1945)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0387 : BasePool := (.node gPool5p28_pool28_part_0385
    gPool5p28_pool28_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0388 : BasePool := (.node gPool5p28_pool28_part_0384
    gPool5p28_pool28_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0389 : BasePool := (.leaf ⟨((2183, 2506, 5650), (5306,
    -3833, -350), (3170, 4690, -3305)), 4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0390 : BasePool := (.leaf ⟨((-6329, 1622, 530), (310,
    3095,
    -5770), (-1678, -5546, -3065)), 4, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0391 : BasePool := (.node gPool5p28_pool28_part_0389
    gPool5p28_pool28_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0392 : BasePool := (.leaf ⟨((775, 6350, 1430), (1762,
    -1591,
    6110), (6266, -338, -1895)), 4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0393 : BasePool := (.leaf ⟨((-5033,
    3494, 2330), (-2506, -5417, 2710), (3370, 1190, 5495)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0394 : BasePool := (.node gPool5p28_pool28_part_0392
    gPool5p28_pool28_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0395 : BasePool := (.node gPool5p28_pool28_part_0391
    gPool5p28_pool28_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0396 : BasePool := (.node gPool5p28_pool28_part_0388
    gPool5p28_pool28_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0397 : BasePool := (.leaf ⟨((937, -6466, 530), (-6466,
    -887,
    610), (-530, -610, -6505)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0398 : BasePool := (.leaf ⟨((-905, 5090, -4030), (-3022,
    3271, 4810), (5746, 2522, 1895)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0399 : BasePool := (.node gPool5p28_pool28_part_0397
    gPool5p28_pool28_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0400 : BasePool := (.leaf ⟨((-2743, -5426, -2450), (5726,
    -3143, 550), (-1630, -1910, 6055)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0401 : BasePool := (.leaf ⟨((4073, -4514, -2450), (-686,
    -3577, 5450), (-5090, -3130, -2695)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0402 : BasePool := (.node gPool5p28_pool28_part_0400
    gPool5p28_pool28_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0403 : BasePool := (.node gPool5p28_pool28_part_0399
    gPool5p28_pool28_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0404 : BasePool := (.leaf ⟨((-985, -6362, 1234), (4730,
    -1559, -4262), (4430, 250, 4825)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0405 : BasePool := (.leaf ⟨((-4345, 3730, 3190), (-610,
    3817, -5294), (-4870, -3806, -2183)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0406 : BasePool := (.node gPool5p28_pool28_part_0404
    gPool5p28_pool28_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0407 : BasePool := (.leaf ⟨((6055, -1450, -2050), (2390,
    1687, 5866), (-770, -6166, 2087)), 4, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0408 : BasePool := (.leaf ⟨((-2455, -3890, -4670),
    (-2770,
    -3767, 4594), (-5410, 3694, -233)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0409 : BasePool := (.node gPool5p28_pool28_part_0407
    gPool5p28_pool28_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0410 : BasePool := (.node gPool5p28_pool28_part_0406
    gPool5p28_pool28_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0411 : BasePool := (.node gPool5p28_pool28_part_0403
    gPool5p28_pool28_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0412 : BasePool := (.node gPool5p28_pool28_part_0396
    gPool5p28_pool28_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0413 : BasePool := (.leaf ⟨((5305, 50, -3850), (-50,
    -6553,
    -154), (-3850, 154,
    -5303)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0414 : BasePool := (.leaf ⟨((425, -6158, 2206), (6350,
    919,
    1342), (-1570, 2050, 6025)),
    4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0415 : BasePool := (.node gPool5p28_pool28_part_0413
    gPool5p28_pool28_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0416 : BasePool := (.leaf ⟨((-295, 3526, 5518), (-6470,
    695,
    -790), (-1010, -5482, 3449)),
    4, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0417 : BasePool := (.leaf ⟨((-3065, 1934, 5462), (-5630,
    -2455, -2290), (1370, -5762, 2809)), 4,
    5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0418 : BasePool := (.node gPool5p28_pool28_part_0416
    gPool5p28_pool28_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0419 : BasePool := (.node gPool5p28_pool28_part_0415
    gPool5p28_pool28_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0420 : BasePool := (.leaf ⟨((-1225, -4934, 4138), (3430,
    3065, 4670), (-5450, 3038,
    2009)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0421 : BasePool := (.leaf ⟨((3305, -278, -5654), (4310,
    -4121, 2722), (-3670, -5090,
    -1895)), 4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0422 : BasePool := (.node gPool5p28_pool28_part_0420
    gPool5p28_pool28_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0423 : BasePool := (.leaf ⟨((1625, 5782, 2626), (-4550,
    2951, -3682), (-4430,
    -910, 4745)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0424 : BasePool := (.leaf ⟨((-4105, 5110, 70), (-5110,
    -4103, -146), (-70, -146,
    6553)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0425 : BasePool := (.node gPool5p28_pool28_part_0423
    gPool5p28_pool28_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0426 : BasePool := (.node gPool5p28_pool28_part_0422
    gPool5p28_pool28_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0427 : BasePool := (.node gPool5p28_pool28_part_0419
    gPool5p28_pool28_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0428 : BasePool := (.leaf ⟨((-4615, 4282, -1826), (1430,
    3751,
    5182), (4430, 3250, -3575)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0429 : BasePool := (.leaf ⟨((-6295, 1654, 778), (1030,
    905,
    6410),
    (1510, 6278, -1129)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0430 : BasePool := (.node gPool5p28_pool28_part_0428
    gPool5p28_pool28_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0431 : BasePool := (.leaf ⟨((2935, 3998, 4286), (-1630,
    5161, -3698),
    (-5630, 590, 3305)), 4, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0432 : BasePool := (.leaf ⟨((5255, -470, -3890), (-1930,
    5353, -3254), (3410,
    3754, 4153)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0433 : BasePool := (.node gPool5p28_pool28_part_0431
    gPool5p28_pool28_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0434 : BasePool := (.node gPool5p28_pool28_part_0430
    gPool5p28_pool28_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0435 : BasePool := (.leaf ⟨((5335, -1966, -3262), (-770,
    -6055,
    2390), (-3730, -1562, -5159)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0436 : BasePool := (.leaf ⟨((-985, -2966, -5762), (4730,
    3655,
    -2690), (4430, -4562, 1591)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0437 : BasePool := (.node gPool5p28_pool28_part_0435
    gPool5p28_pool28_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0438 : BasePool := (.leaf ⟨((-3305, 5522, -1246), (-4690,
    -3479, -2978), (-3170, -610, 5705)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0439 : BasePool := (.leaf ⟨((3575, 5182, -1826), (-3250,
    3751, 4282), (4430, -1430, 4615)), 4, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0440 : BasePool := (.node gPool5p28_pool28_part_0438
    gPool5p28_pool28_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0441 : BasePool := (.node gPool5p28_pool28_part_0437
    gPool5p28_pool28_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0442 : BasePool := (.node gPool5p28_pool28_part_0434
    gPool5p28_pool28_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0443 : BasePool := (.node gPool5p28_pool28_part_0427
    gPool5p28_pool28_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0444 : BasePool := (.node gPool5p28_pool28_part_0412
    gPool5p28_pool28_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0445 : BasePool := (.leaf ⟨((5865, -414, 2898), (-2070,
    -5175, 3450), (2070, -4002, -4761)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0446 : BasePool := (.leaf ⟨((1449, -6210, 1518), (5382,
    345,
    -3726), (3450, 2070, 5175)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0447 : BasePool := (.node gPool5p28_pool28_part_0445
    gPool5p28_pool28_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0448 : BasePool := (.leaf ⟨((3705, 4446, -3078), (-1710,
    4503, 4446), (5130, -1710, 3705)), 0, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0449 : BasePool := (.leaf ⟨((667,
    6256, -1840), (1840, -1955, -5980), (-6256, 92, -1955)), 2, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0450 : BasePool := (.node gPool5p28_pool28_part_0448
    gPool5p28_pool28_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0451 : BasePool := (.node gPool5p28_pool28_part_0447
    gPool5p28_pool28_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0452 : BasePool := (.leaf ⟨((805, -4600, -4600), (-920,
    -4669, 4508), (-6440, 92, -1219)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0453 : BasePool := (.leaf ⟨((5795,
    1216, -2812), (1520, -6365, 380), (-2660, -988, -5909)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0454 : BasePool := (.node gPool5p28_pool28_part_0452
    gPool5p28_pool28_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0455 : BasePool := (.leaf ⟨((893,
    -3724, 5320), (-3724, -4693, -2660), (5320, -2660, -2755)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0456 : BasePool := (.leaf ⟨((2261,
    -5852, 1900), (2660, 2755, 5320), (-5548, -1064, 3325)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0457 : BasePool := (.node gPool5p28_pool28_part_0455
    gPool5p28_pool28_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0458 : BasePool := (.node gPool5p28_pool28_part_0454
    gPool5p28_pool28_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0459 : BasePool := (.node gPool5p28_pool28_part_0451
    gPool5p28_pool28_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0460 : BasePool := (.leaf ⟨((5035, -3572, 2204), (-4180,
    -4579, 2128), (380, -3040, -5795)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0461 : BasePool := (.leaf ⟨((-405, 6540, -180), (-4380,
    -405, -4860), (-4860, -180, 4395)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0462 : BasePool := (.node gPool5p28_pool28_part_0460
    gPool5p28_pool28_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0463 : BasePool := (.leaf ⟨((1655, -6230, 1190), (-4270,
    -185, 4970), (-4690, -2030, -4105)), 3, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0464 : BasePool := (.leaf ⟨((-4677, 720, -4536), (-4464,
    -2235, 4248), (-1080, 6120, 2085)), 0, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0465 : BasePool := (.node gPool5p28_pool28_part_0463
    gPool5p28_pool28_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0466 : BasePool := (.node gPool5p28_pool28_part_0462
    gPool5p28_pool28_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0467 : BasePool := (.leaf ⟨((6525, -600, -180), (216,
    387,
    6540), (-588, -6516, 405)), 0, 4, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0468 : BasePool := (.leaf ⟨((-405, 6228, -2004), (-6420,
    -765, -1080), (-1260, 1896, 6147)), 0, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0469 : BasePool := (.node gPool5p28_pool28_part_0467
    gPool5p28_pool28_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0470 : BasePool := (.leaf ⟨((-4745, 4270, 1490), (-1930,
    -3865, 4930), (4090, 3130, 4055)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0471 : BasePool := (.leaf ⟨((-55, 5390, 3730), (-3110,
    -3305, 4730), (5770, -1730, 2585)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0472 : BasePool := (.node gPool5p28_pool28_part_0470
    gPool5p28_pool28_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0473 : BasePool := (.node gPool5p28_pool28_part_0469
    gPool5p28_pool28_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0474 : BasePool := (.node gPool5p28_pool28_part_0466
    gPool5p28_pool28_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0475 : BasePool := (.node gPool5p28_pool28_part_0459
    gPool5p28_pool28_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0476 : BasePool := (.leaf ⟨((1225, -1070, 6350), (2150,
    -6025, -1430), (6070, 2350,
    -775)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0477 : BasePool := (.leaf ⟨((-2935, 5770, 1030), (5630,
    2455, 2290), (1630, 1910, -6055)),
    4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0478 : BasePool := (.node gPool5p28_pool28_part_0476
    gPool5p28_pool28_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0479 : BasePool := (.leaf ⟨((-1317, 3240, 5544), (-1944,
    -5595, 2808), (6120, -1080,
    2085)), 0, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0480 : BasePool := (.leaf ⟨((-3261, 4860, -2952), (-3780,
    -4395, -3060), (-4248, 180,
    4989)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0481 : BasePool := (.node gPool5p28_pool28_part_0479
    gPool5p28_pool28_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0482 : BasePool := (.node gPool5p28_pool28_part_0478
    gPool5p28_pool28_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0483 : BasePool := (.leaf ⟨((-4923, 264, 4320), (1800,
    6075,
    1680), (-3936,
    2448, -4635)), 0, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0484 : BasePool := (.leaf ⟨((-405, -5892, -2844), (-3780,
    -2115, 4920), (-5340,
    1944, -3267)), 0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0485 : BasePool := (.node gPool5p28_pool28_part_0483
    gPool5p28_pool28_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0486 : BasePool := (.leaf ⟨((2681, 5858, 1210), (3490,
    -455,
    -5530), (-4858,
    2906, -3305)), 2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0487 : BasePool := (.leaf ⟨((5161, -302, -4030), (3250,
    -3575, 4430), (-2402,
    -5486, -2665)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0488 : BasePool := (.node gPool5p28_pool28_part_0486
    gPool5p28_pool28_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0489 : BasePool := (.node gPool5p28_pool28_part_0485
    gPool5p28_pool28_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0490 : BasePool := (.node gPool5p28_pool28_part_0482
    gPool5p28_pool28_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0491 : BasePool := (.leaf ⟨((2695, -4430, 4010), (-4546,
    -4375, -1778), (3878, -2050, -4871)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0492 : BasePool := (.leaf ⟨((5671, 250, 3278), (-2378,
    4825,
    3746), (-2270, -4430, 4265)), 2, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0493 : BasePool := (.node gPool5p28_pool28_part_0491
    gPool5p28_pool28_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0494 : BasePool := (.leaf ⟨((-1303, 3050, -5654), (4090,
    -4055, -3130), (-4954, -4150, -1097)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0495 : BasePool := (.leaf ⟨((4375, -4430, -2050), (-4546,
    -2695, -3878), (1778, 4010, -4871)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0496 : BasePool := (.node gPool5p28_pool28_part_0494
    gPool5p28_pool28_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0497 : BasePool := (.node gPool5p28_pool28_part_0493
    gPool5p28_pool28_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0498 : BasePool := (.leaf ⟨((-4937, 4090,
    -1366), (-4310, -4745, 1370), (-134, 1930, 6263)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0499 : BasePool := (.leaf ⟨((-5095, 530, 4090),
    (226, -6455, 1118), (4118, 1010, 4999)), 2, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0500 : BasePool := (.node gPool5p28_pool28_part_0498
    gPool5p28_pool28_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0501 : BasePool := (.leaf ⟨((-1799, 2170, 5918),
    (-3718, -5335, 826), (5090, -3130, 2695)), 2, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0502 : BasePool := (.leaf ⟨((-1367, 5770, -2794),
    (-3110, -3095, -4870), (-5606, 310, 3383)), 2, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0503 : BasePool := (.node gPool5p28_pool28_part_0501
    gPool5p28_pool28_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0504 : BasePool := (.node gPool5p28_pool28_part_0500
    gPool5p28_pool28_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0505 : BasePool := (.node gPool5p28_pool28_part_0497
    gPool5p28_pool28_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0506 : BasePool := (.node gPool5p28_pool28_part_0490
    gPool5p28_pool28_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0507 : BasePool := (.node gPool5p28_pool28_part_0475
    gPool5p28_pool28_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0508 : BasePool := (.node gPool5p28_pool28_part_0444
    gPool5p28_pool28_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0509 : BasePool := (.node gPool5p28_pool28_part_0381
    gPool5p28_pool28_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28_part_0510 : BasePool := (.node gPool5p28_pool28_part_0254
    gPool5p28_pool28_part_0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool5p28_pool28_part_0510

theorem pool28_ok : poolValid 19 23 dirs19 dirs23 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
