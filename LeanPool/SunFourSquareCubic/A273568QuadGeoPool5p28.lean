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
noncomputable abbrev gPool5p28_pool28Part0000 : BasePool := (.leaf ⟨((-4635, 1680, 4320), (4464,
    -27, 4800), (1248, 6336, -1125)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0001 : BasePool := (.leaf ⟨((1923, -6264, -180), (-3240,
    -1155,
    5580), (-5364, -1548, -3435)), 0, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0002 : BasePool := (.node gPool5p28_pool28Part0000
    gPool5p28_pool28Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0003 : BasePool := (.leaf ⟨((-195, 3492, 5544), (-5220,
    -3435, 1980), (3960, -4356, 2883)), 0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0004 : BasePool := (.leaf ⟨((-4395, 1188, 4716), (3780,
    -3165,
    4320), (3060, 5616, 1437)), 0, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0005 : BasePool := (.node gPool5p28_pool28Part0003
    gPool5p28_pool28Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0006 : BasePool := (.node gPool5p28_pool28Part0002
    gPool5p28_pool28Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0007 : BasePool := (.leaf ⟨((905, -4030, 5090),
    (-1030, 4985, 4130), (-6410, -1370, 55)), 1, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0008 : BasePool := (.leaf ⟨((-3627, -5460, -36), (5364,
    -3555, -1248), (1020, -720, 6435)), 0, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0009 : BasePool := (.node gPool5p28_pool28Part0007
    gPool5p28_pool28Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0010 : BasePool := (.leaf ⟨((-2085, -6120, 1080), (4248,
    -2235, -4464), (4536, -720, 4677)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0011 : BasePool := (.leaf ⟨((-2205, 1680, 5940), (-6048,
    675,
    -2436), (-1236, -6300, 1323)), 0, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0012 : BasePool := (.node gPool5p28_pool28Part0010
    gPool5p28_pool28Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0013 : BasePool := (.node gPool5p28_pool28Part0009
    gPool5p28_pool28Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0014 : BasePool := (.node gPool5p28_pool28Part0006
    gPool5p28_pool28Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0015 : BasePool := (.leaf ⟨((1557, 6300,
    924), (-5124, 675, 4032), (3780, -1680, 5085)), 0, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0016 : BasePool := (.leaf ⟨((6459, 288, -1080),
    (-288, -5691, -3240), (-1080, 3240, -5595)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0017 : BasePool := (.node gPool5p28_pool28Part0015
    gPool5p28_pool28Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0018 : BasePool := (.leaf ⟨((2119, 4342,
    -4430), (4870, 1735, 4030), (3842, -4594, -2665)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0019 : BasePool := (.leaf ⟨((4745, -4090,
    -1930), (2522, 71, 6050), (-3754, -5122, 1625)), 1, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0020 : BasePool := (.node gPool5p28_pool28Part0018
    gPool5p28_pool28Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0021 : BasePool := (.node gPool5p28_pool28Part0017
    gPool5p28_pool28Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0022 : BasePool := (.leaf ⟨((1303,
    -6146, 1870), (-4046, 697, 5110), (-4990, -2170, -3655)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0023 : BasePool := (.leaf ⟨((-2105, -5990,
    1630), (-3338, -359, -5630), (5234, -2638, -2935)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0024 : BasePool := (.node gPool5p28_pool28Part0022
    gPool5p28_pool28Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0025 : BasePool := (.leaf ⟨((2183,
    5294, -3190), (-3806, 3817, 3730), (4870, 610, 4345)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0026 : BasePool := (.leaf ⟨((4087, 3166,
    4030), (-2434, -3337, 5090), (4510, -4670, -905)), 1, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0027 : BasePool := (.node gPool5p28_pool28Part0025
    gPool5p28_pool28Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0028 : BasePool := (.node gPool5p28_pool28Part0024
    gPool5p28_pool28Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0029 : BasePool := (.node gPool5p28_pool28Part0021
    gPool5p28_pool28Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0030 : BasePool := (.node gPool5p28_pool28Part0014
    gPool5p28_pool28Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0031 : BasePool := (.leaf ⟨((2407, 5626, 2350), (6074,
    -1993, -1450), (-530, 2710, -5945)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0032 : BasePool := (.leaf ⟨((-1129, 6278, -1510), (-6410,
    -905, 1030), (778, 1654, 6295)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0033 : BasePool := (.node gPool5p28_pool28Part0031
    gPool5p28_pool28Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0034 : BasePool := (.leaf ⟨((5063, -1966, -3670), (4034,
    887, 5090), (-1030, -6190, 1895)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0035 : BasePool := (.leaf ⟨((-1399, -6382, 530), (-3250,
    1175, 5570), (-5518, 926, -3415)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0036 : BasePool := (.node gPool5p28_pool28Part0034
    gPool5p28_pool28Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0037 : BasePool := (.node gPool5p28_pool28Part0033
    gPool5p28_pool28Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0038 : BasePool := (.leaf ⟨((-2009, 4138, -4670), (5450,
    -1225, -3430), (-3038, -4934, -3065)), 1, 1, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0039 : BasePool := (.leaf ⟨((-2471, -5678, -2150), (2030,
    1415, -6070), (5722, -2954, 1225)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0040 : BasePool := (.node gPool5p28_pool28Part0038
    gPool5p28_pool28Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0041 : BasePool := (.leaf ⟨((1945, -4790, 4030), (-4618,
    1751, 4310), (-4226, -4118, -2855)), 1, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0042 : BasePool := (.leaf ⟨((-2791, -5038, -3130),
    (-5570,
    3415, -530), (2038, 2434, -5735)), 1, 1, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0043 : BasePool := (.node gPool5p28_pool28Part0041
    gPool5p28_pool28Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0044 : BasePool := (.node gPool5p28_pool28Part0040
    gPool5p28_pool28Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0045 : BasePool := (.node gPool5p28_pool28Part0037
    gPool5p28_pool28Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0046 : BasePool := (.leaf ⟨((-1015, -3370, -5530), (4682,
    -4249, 1730), (-4474,
    -3682, 3065)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0047 : BasePool := (.leaf ⟨((185, 2030, 6230), (6398,
    1289,
    -610), (-1414, 6098,
    -1945)), 1, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0048 : BasePool := (.node gPool5p28_pool28Part0046
    gPool5p28_pool28Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0049 : BasePool := (.leaf ⟨((-6487, 734, 590), (-866,
    -6263,
    -1730), (370, -1790,
    6295)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0050 : BasePool := (.leaf ⟨((-2953, 3446, 4730), (5654,
    3047, 1310), (-1510, 4670, -4345)),
    1, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0051 : BasePool := (.node gPool5p28_pool28Part0049
    gPool5p28_pool28Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0052 : BasePool := (.node gPool5p28_pool28Part0048
    gPool5p28_pool28Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0053 : BasePool := (.leaf ⟨((4615, -4430, -1430), (-4622,
    -4121, -2150), (554,
    2522, -6025)), 1, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0054 : BasePool := (.leaf ⟨((4585, -4670, 370), (1918,
    1399,
    -6110), (4274, 4382,
    2345)), 1, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0055 : BasePool := (.node gPool5p28_pool28Part0053
    gPool5p28_pool28Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0056 : BasePool := (.leaf ⟨((2711, -4030, -4402), (4402,
    4615, -1514), (4030,
    -2330, 4615)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0057 : BasePool := (.leaf ⟨((569, 6530, -58), (-3058,
    215,
    -5794), (-5770, 530,
    3065)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0058 : BasePool := (.node gPool5p28_pool28Part0056
    gPool5p28_pool28Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0059 : BasePool := (.node gPool5p28_pool28Part0055
    gPool5p28_pool28Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0060 : BasePool := (.node gPool5p28_pool28Part0052
    gPool5p28_pool28Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0061 : BasePool := (.node gPool5p28_pool28Part0045
    gPool5p28_pool28Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0062 : BasePool := (.node gPool5p28_pool28Part0030
    gPool5p28_pool28Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0063 : BasePool := (.leaf ⟨((-1175, -5570, 3250),
    (6386, -1465, -202), (898, 3130, 5689)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0064 : BasePool := (.leaf ⟨((-3481, 2330, 5042), (-1258,
    5465, -3394), (-5410, -2770, -2455)), 1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0065 : BasePool := (.node gPool5p28_pool28Part0063
    gPool5p28_pool28Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0066 : BasePool := (.leaf ⟨((-569, 5830, -2942),
    (-6442, -985, -706), (-1070, 2830, 5815)), 1, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0067 : BasePool := (.leaf ⟨((-5593, -790, 3326),
    (-3370, 2345, -5110), (-574, -6070, -2407)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0068 : BasePool := (.node gPool5p28_pool28Part0066
    gPool5p28_pool28Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0069 : BasePool := (.node gPool5p28_pool28Part0065
    gPool5p28_pool28Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0070 : BasePool := (.leaf ⟨((-2057,
    5950, -1826), (5230, 2695, 2890), (3374, -550, -5593)), 1, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0071 : BasePool := (.leaf ⟨((5735, -3130,
    530), (1766, 4055, 4838), (-2638, -4090, 4391)), 1, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0072 : BasePool := (.node gPool5p28_pool28Part0070
    gPool5p28_pool28Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0073 : BasePool := (.leaf ⟨((-4889, 3430,
    -2702), (4298, 3065, -3886), (-770, -4670, -4535)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0074 : BasePool := (.leaf ⟨((-1465, -5230,
    -3670), (6334, -695, -1538), (838, -3890, 5209)), 1, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0075 : BasePool := (.node gPool5p28_pool28Part0073
    gPool5p28_pool28Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0076 : BasePool := (.node gPool5p28_pool28Part0072
    gPool5p28_pool28Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0077 : BasePool := (.node gPool5p28_pool28Part0069
    gPool5p28_pool28Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0078 : BasePool := (.leaf ⟨((-185, -2030, -6230), (434,
    6215, -2038), (6538, -470, -41)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0079 : BasePool := (.leaf ⟨((6185,
    -2170, -70), (1834, 5335, -3338), (1162, 3130, 5641)), 1, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0080 : BasePool := (.node gPool5p28_pool28Part0078
    gPool5p28_pool28Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0081 : BasePool := (.leaf ⟨((-569,
    6442, -1070), (-5830, -985, -2830), (-2942, 706, 5815)), 1, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0082 : BasePool := (.leaf ⟨((3383, 5606,
    -310), (-2794, 1367, -5770), (-4870, 3110, 3095)), 1, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0083 : BasePool := (.node gPool5p28_pool28Part0081
    gPool5p28_pool28Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0084 : BasePool := (.node gPool5p28_pool28Part0080
    gPool5p28_pool28Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0085 : BasePool := (.leaf ⟨((-1225, 5450, -3430), (4138,
    -2009, -4670), (-4934, -3038, -3065)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0086 : BasePool := (.leaf ⟨((-313, 6134, -2290), (-2134,
    -2263, -5770), (-6190, 470, 2105)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0087 : BasePool := (.node gPool5p28_pool28Part0085
    gPool5p28_pool28Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0088 : BasePool := (.leaf ⟨((-3575, 3250, -4430), (302,
    -5161, -4030), (-5486, -2402, 2665)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0089 : BasePool := (.leaf ⟨((3383, -2794, -4870), (5606,
    1367, 3110), (-310, -5770, 3095)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0090 : BasePool := (.node gPool5p28_pool28Part0088
    gPool5p28_pool28Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0091 : BasePool := (.node gPool5p28_pool28Part0087
    gPool5p28_pool28Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0092 : BasePool := (.node gPool5p28_pool28Part0084
    gPool5p28_pool28Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0093 : BasePool := (.node gPool5p28_pool28Part0077
    gPool5p28_pool28Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0094 : BasePool := (.leaf ⟨((2009, 3038, 5450), (-4670,
    -3065, 3430), (4138, -4934,
    1225)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0095 : BasePool := (.leaf ⟨((4825, 4150, 1570), (2458,
    -569,
    -6050), (-3694, 5042, -1975)),
    1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0096 : BasePool := (.node gPool5p28_pool28Part0094
    gPool5p28_pool28Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0097 : BasePool := (.leaf ⟨((4327, -4886, 610), (-4486,
    -3577, 3170), (-2030, -2510,
    -5705)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0098 : BasePool := (.leaf ⟨((-425, 6250, 1930), (6022,
    1129,
    -2330), (-2554, 1622,
    -5815)), 1, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0099 : BasePool := (.node gPool5p28_pool28Part0097
    gPool5p28_pool28Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0100 : BasePool := (.node gPool5p28_pool28Part0096
    gPool5p28_pool28Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0101 : BasePool := (.leaf ⟨((1415, -5266, 3638), (-2770,
    2855, 5210),
    (-5770, -2662, -1609)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0102 : BasePool := (.leaf ⟨((1625, -814, -6298), (-5570,
    -3305, -1010),
    (-3050, 5602, -1511)), 1, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0103 : BasePool := (.node gPool5p28_pool28Part0101
    gPool5p28_pool28Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0104 : BasePool := (.leaf ⟨((-3625, 5294, -1342), (-4930,
    -3865,
    -1930), (-2350, -58, 6119)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0105 : BasePool := (.leaf ⟨((5495, -2710, 2330), (1190,
    5417, 3494),
    (-3370, -2506, 5033)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0106 : BasePool := (.node gPool5p28_pool28Part0104
    gPool5p28_pool28Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0107 : BasePool := (.node gPool5p28_pool28Part0103
    gPool5p28_pool28Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0108 : BasePool := (.node gPool5p28_pool28Part0100
    gPool5p28_pool28Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0109 : BasePool := (.leaf ⟨((-5305, 3050, -2350),
    (3110, 5753, 446), (2270, -754, -6103)), 1, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0110 : BasePool := (.leaf ⟨((-2345, -4382, -4274), (6110,
    -1399, -1918), (370, -4670, 4585)), 1, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0111 : BasePool := (.node gPool5p28_pool28Part0109
    gPool5p28_pool28Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0112 : BasePool := (.leaf ⟨((-2585, -5654, -2078),
    (4730, -505, -4510), (3730, -3278, 4279)), 1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0113 : BasePool := (.leaf ⟨((-1415, -6074, -2018),
    (5770, -2105, 2290), (-2770, -1282, 5801)), 1, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0114 : BasePool := (.node gPool5p28_pool28Part0112
    gPool5p28_pool28Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0115 : BasePool := (.node gPool5p28_pool28Part0111
    gPool5p28_pool28Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0116 : BasePool := (.leaf ⟨((1367,
    5606, -3110), (-2794, 3383, 4870), (5770, 310, 3095)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0117 : BasePool := (.leaf ⟨((919, -6158,
    -2050), (-6350, -425, -1570), (1342, 2206, -6025)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0118 : BasePool := (.node gPool5p28_pool28Part0116
    gPool5p28_pool28Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0119 : BasePool := (.leaf ⟨((-4649,
    4618, 170), (-3110, -3305, 4730), (3418, 3274, 4535)), 2, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0120 : BasePool := (.leaf ⟨((-2759, -5462,
    -2350), (310, 2455, -6070), (5938, -2666, -775)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0121 : BasePool := (.node gPool5p28_pool28Part0119
    gPool5p28_pool28Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0122 : BasePool := (.node gPool5p28_pool28Part0118
    gPool5p28_pool28Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0123 : BasePool := (.node gPool5p28_pool28Part0115
    gPool5p28_pool28Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0124 : BasePool := (.node gPool5p28_pool28Part0108
    gPool5p28_pool28Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0125 : BasePool := (.node gPool5p28_pool28Part0093
    gPool5p28_pool28Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0126 : BasePool := (.node gPool5p28_pool28Part0062
    gPool5p28_pool28Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0127 : BasePool := (.leaf ⟨((6055, -1910, -1630), (-2198,
    -6089, -1030), (-1214, 1498,
    -6265)), 2, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0128 : BasePool := (.leaf ⟨((-5335, 770, 3730), (3682,
    -599,
    5390), (974, 6482, 55)), 2,
    1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0129 : BasePool := (.node gPool5p28_pool28Part0127
    gPool5p28_pool28Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0130 : BasePool := (.leaf ⟨((41, -2662, -5990), (-4730,
    4135, -1870), (4538, 4334, -1895)),
    2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0131 : BasePool := (.leaf ⟨((5977, -2414, 1190), (-2414,
    -3527, 4970), (-1190, -4970, -4105)), 2,
    1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0132 : BasePool := (.node gPool5p28_pool28Part0130
    gPool5p28_pool28Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0133 : BasePool := (.node gPool5p28_pool28Part0129
    gPool5p28_pool28Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0134 : BasePool := (.leaf ⟨((-5095, 3890, -1370), (-3778,
    -3529, 4030), (1654, 3922,
    4985)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0135 : BasePool := (.leaf ⟨((-2953, -1510, -5654),
    (-4730,
    4345, 1310), (3446, 4670,
    -3047)), 2, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0136 : BasePool := (.node gPool5p28_pool28Part0134
    gPool5p28_pool28Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0137 : BasePool := (.leaf ⟨((295, 4930, 4310), (-6494,
    775,
    -442), (-842, -4250,
    4919)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0138 : BasePool := (.leaf ⟨((5671, -2270, 2378), (3278,
    4265, -3746), (-250, 4430, 4825)),
    2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0139 : BasePool := (.node gPool5p28_pool28Part0137
    gPool5p28_pool28Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0140 : BasePool := (.node gPool5p28_pool28Part0136
    gPool5p28_pool28Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0141 : BasePool := (.node gPool5p28_pool28Part0133
    gPool5p28_pool28Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0142 : BasePool := (.leaf ⟨((-4345, 4730, -1310), (-4906,
    -4135, 1342),
    (142, 1870, 6281)), 2, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0143 : BasePool := (.leaf ⟨((-2521, 590, 6022), (-1822,
    -6295, -146), (5770,
    -1730, 2585)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0144 : BasePool := (.node gPool5p28_pool28Part0142
    gPool5p28_pool28Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0145 : BasePool := (.leaf ⟨((5063, -4150, 334), (-3050,
    -4055, -4150),
    (2834, 3050, -5063)), 2, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0146 : BasePool := (.leaf ⟨((3095, -5770, 310), (-5546,
    -3065, -1678),
    (1622, 530, -6329)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0147 : BasePool := (.node gPool5p28_pool28Part0145
    gPool5p28_pool28Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0148 : BasePool := (.node gPool5p28_pool28Part0144
    gPool5p28_pool28Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0149 : BasePool := (.leaf ⟨((-4105, 4130, 3010), (-4046,
    -4985, 1322), (3122, -1030, 5671)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0150 : BasePool := (.leaf ⟨((-4681, 3590, -2858), (1958,
    5255,
    3394), (4150, 1570, -4825)), 2, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0151 : BasePool := (.node gPool5p28_pool28Part0149
    gPool5p28_pool28Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0152 : BasePool := (.leaf ⟨((4615, 4030, 2330), (2686,
    -4985,
    3302), (3802, -1370, -5161)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0153 : BasePool := (.leaf ⟨((-1609, 5210, -3638), (2662,
    -2855,
    -5266), (-5770, -2770, -1415)), 2, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0154 : BasePool := (.node gPool5p28_pool28Part0152
    gPool5p28_pool28Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0155 : BasePool := (.node gPool5p28_pool28Part0151
    gPool5p28_pool28Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0156 : BasePool := (.node gPool5p28_pool28Part0148
    gPool5p28_pool28Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0157 : BasePool := (.node gPool5p28_pool28Part0141
    gPool5p28_pool28Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0158 : BasePool := (.leaf ⟨((2855,
    -5830, 910), (5866, 2695, -1138), (638, 1310, 6391)), 2, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0159 : BasePool := (.leaf ⟨((-3001, 3470,
    -4682), (-818, -5465, -3526), (-5770, -1030, 2935)), 2, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0160 : BasePool := (.node gPool5p28_pool28Part0158
    gPool5p28_pool28Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0161 : BasePool := (.leaf ⟨((185,
    6230, -2030), (1414, 1945, 6098), (6398, -610, -1289)), 2, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0162 : BasePool := (.leaf ⟨((-2695, -3130,
    -5090), (-826, -5335, 3718), (-5918, 2170, 1799)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0163 : BasePool := (.node gPool5p28_pool28Part0161
    gPool5p28_pool28Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0164 : BasePool := (.node gPool5p28_pool28Part0160
    gPool5p28_pool28Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0165 : BasePool := (.leaf ⟨((4697, -4570, -146), (-490,
    -295, -6530), (4546, 4690, -553)), 2, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0166 : BasePool := (.leaf ⟨((-5671, 3278, 250), (-2270,
    -4265, 4430), (2378, 3746, 4825)), 2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0167 : BasePool := (.node gPool5p28_pool28Part0165
    gPool5p28_pool28Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0168 : BasePool := (.leaf ⟨((6169, -842, -2050), (-1370,
    -6215, -1570), (-1742, 1906, -6025)), 2, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0169 : BasePool := (.leaf ⟨((-6089, 2302, 770), (350,
    -1225,
    6430), (2402, 6014, 1015)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0170 : BasePool := (.node gPool5p28_pool28Part0168
    gPool5p28_pool28Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0171 : BasePool := (.node gPool5p28_pool28Part0167
    gPool5p28_pool28Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0172 : BasePool := (.node gPool5p28_pool28Part0164
    gPool5p28_pool28Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0173 : BasePool := (.leaf ⟨((1751, -4618, -4310), (-4790,
    1945, -4030), (4118, 4226, -2855)), 2, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0174 : BasePool := (.leaf ⟨((2345, -3010, -5330), (5762,
    -841, 3010), (-2066, -5762, 2345)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0175 : BasePool := (.node gPool5p28_pool28Part0173
    gPool5p28_pool28Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0176 : BasePool := (.leaf ⟨((215, 6530, -530), (3058,
    -569,
    -5770), (-5794, -58, -3065)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0177 : BasePool := (.leaf ⟨((-2087, -2834, -5530),
    (-3934,
    -3913, 3490), (-4810, 4430, -455)), 2, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0178 : BasePool := (.node gPool5p28_pool28Part0176
    gPool5p28_pool28Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0179 : BasePool := (.node gPool5p28_pool28Part0175
    gPool5p28_pool28Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0180 : BasePool := (.leaf ⟨((-4105, -5110, 70), (-1498,
    1289, 6250), (-4886, 3898, -1975)), 2, 4,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0181 : BasePool := (.leaf ⟨((-55, 5390, 3730), (-6482,
    -599,
    770), (974, -3682, 5335)), 2, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0182 : BasePool := (.node gPool5p28_pool28Part0180
    gPool5p28_pool28Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0183 : BasePool := (.leaf ⟨((-743, 4774, 4430), (3626,
    4007,
    -3710), (-5410, 2030, -3095)), 2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0184 : BasePool := (.leaf ⟨((-2665, -5830, -1370),
    (-5962,
    2441, 1210), (-566, 1738, -6295)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0185 : BasePool := (.node gPool5p28_pool28Part0183
    gPool5p28_pool28Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0186 : BasePool := (.node gPool5p28_pool28Part0182
    gPool5p28_pool28Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0187 : BasePool := (.node gPool5p28_pool28Part0179
    gPool5p28_pool28Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0188 : BasePool := (.node gPool5p28_pool28Part0172
    gPool5p28_pool28Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0189 : BasePool := (.node gPool5p28_pool28Part0157
    gPool5p28_pool28Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0190 : BasePool := (.leaf ⟨((6055, -2390, 770), (-1562,
    -5159, -3730), (1966,
    3262, -5335)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0191 : BasePool := (.leaf ⟨((-1433, 5794, -2710), (-5294,
    -2633, -2830), (-3590,
    1570, 5255)), 2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0192 : BasePool := (.node gPool5p28_pool28Part0190
    gPool5p28_pool28Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0193 : BasePool := (.leaf ⟨((41, -6538, -470), (-6230,
    -185,
    2030), (-2038,
    434, -6215)), 2, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0194 : BasePool := (.leaf ⟨((-2935, -5770, 1030), (4682,
    -3001, -3470), (3526, -818,
    5465)), 2, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0195 : BasePool := (.node gPool5p28_pool28Part0193
    gPool5p28_pool28Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0196 : BasePool := (.node gPool5p28_pool28Part0192
    gPool5p28_pool28Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0197 : BasePool := (.leaf ⟨((1975, 5782, -2374), (-6250,
    1799, -818),
    (-70, 2510, 6055)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0198 : BasePool := (.leaf ⟨((5465, -3394, 1258), (-2770,
    -2455, 5410), (-2330,
    -5042, -3481)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0199 : BasePool := (.node gPool5p28_pool28Part0197
    gPool5p28_pool28Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0200 : BasePool := (.leaf ⟨((-1625, -3866, -5038),
    (-1930,
    5255, -3410),
    (6050, 638, -2441)), 2, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0201 : BasePool := (.leaf ⟨((695, -790, -6470), (1850,
    6263,
    -566), (6250,
    -1766, 887)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0202 : BasePool := (.node gPool5p28_pool28Part0200
    gPool5p28_pool28Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0203 : BasePool := (.node gPool5p28_pool28Part0199
    gPool5p28_pool28Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0204 : BasePool := (.node gPool5p28_pool28Part0196
    gPool5p28_pool28Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0205 : BasePool := (.leaf ⟨((-6025, 1742, 1906), (-2050,
    -6169, -842), (1570, -1370, 6215)), 2, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0206 : BasePool := (.leaf ⟨((-4105, 4970, -1190), (-4970,
    -3527, 2414), (1190, 2414, 5977)), 2, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0207 : BasePool := (.node gPool5p28_pool28Part0205
    gPool5p28_pool28Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0208 : BasePool := (.leaf ⟨((-4345, 3530, -3410),
    (-4790, -2057, 3974), (1070, 5126, 3943)), 2, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0209 : BasePool := (.leaf ⟨((-2105, -6074, -1282),
    (-5770, 1415, 2770), (-2290, 2018, -5801)), 2, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0210 : BasePool := (.node gPool5p28_pool28Part0208
    gPool5p28_pool28Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0211 : BasePool := (.node gPool5p28_pool28Part0207
    gPool5p28_pool28Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0212 : BasePool := (.leaf ⟨((775,
    -2666, -5938), (-6070, -2455, 310), (-2350, 5462, -2759)), 2, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0213 : BasePool := (.leaf ⟨((5095,
    -530, -4090), (-3890, -2777, -4486), (-1370, 5914, -2473)), 2, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0214 : BasePool := (.node gPool5p28_pool28Part0212
    gPool5p28_pool28Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0215 : BasePool := (.leaf ⟨((-695, 4702, 4514), (-6110,
    1111, -2098), (-2270, -4430, 4265)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0216 : BasePool := (.leaf ⟨((2105, -3814, -4898), (470,
    5255, -3890), (6190, 898, 1961)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0217 : BasePool := (.node gPool5p28_pool28Part0215
    gPool5p28_pool28Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0218 : BasePool := (.node gPool5p28_pool28Part0214
    gPool5p28_pool28Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0219 : BasePool := (.node gPool5p28_pool28Part0211
    gPool5p28_pool28Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0220 : BasePool := (.node gPool5p28_pool28Part0204
    gPool5p28_pool28Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0221 : BasePool := (.leaf ⟨((-1465, 6386, 202), (-5570,
    -1175, -3250), (-3130, -898, 5689)),
    2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0222 : BasePool := (.leaf ⟨((5735, -2638, -1766), (530,
    4391, -4838), (3130, 4090, 4055)), 2, 6, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0223 : BasePool := (.node gPool5p28_pool28Part0221
    gPool5p28_pool28Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0224 : BasePool := (.leaf ⟨((-4585, 4274, 1918), (-370,
    2345, -6110), (-4670, -4382, -1399)), 2, 6,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0225 : BasePool := (.leaf ⟨((-1225, -526, 6418), (-6430,
    455, -1190), (-350, -6518, -601)), 2, 6, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0226 : BasePool := (.node gPool5p28_pool28Part0224
    gPool5p28_pool28Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0227 : BasePool := (.node gPool5p28_pool28Part0223
    gPool5p28_pool28Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0228 : BasePool := (.leaf ⟨((-905, 1654, 6278), (1030,
    6295,
    -1510), (-6410, 778, -1129)), 2,
    6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0229 : BasePool := (.leaf ⟨((1751, 4618, 4310), (4790,
    1945,
    -4030), (-4118, 4226, -2855)), 3, 1, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0230 : BasePool := (.node gPool5p28_pool28Part0228
    gPool5p28_pool28Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0231 : BasePool := (.leaf ⟨((695, -5990, 2570), (6518,
    649,
    -250), (-26, 2582, 6025)), 3, 1, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0232 : BasePool := (.leaf ⟨((-3017, 1394, 5650), (2194,
    6167, -350), (-5390, 1730, -3305)), 3, 1, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0233 : BasePool := (.node gPool5p28_pool28Part0231
    gPool5p28_pool28Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0234 : BasePool := (.node gPool5p28_pool28Part0230
    gPool5p28_pool28Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0235 : BasePool := (.node gPool5p28_pool28Part0227
    gPool5p28_pool28Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0236 : BasePool := (.leaf ⟨((-1433, -5794, 2710), (5294,
    -2633, -2830), (3590, 1570,
    5255)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0237 : BasePool := (.leaf ⟨((-7, 5074, -4150), (4274,
    -3143,
    -3850), (-4970, -2710,
    -3305)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0238 : BasePool := (.node gPool5p28_pool28Part0236
    gPool5p28_pool28Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0239 : BasePool := (.leaf ⟨((-1289, 6398, 610), (2030,
    -185,
    6230), (6098, 1414,
    -1945)), 3, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0240 : BasePool := (.leaf ⟨((-6407, 674, 1210), (926,
    6343,
    1370), (-1030, 1510, -6295)),
    3, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0241 : BasePool := (.node gPool5p28_pool28Part0239
    gPool5p28_pool28Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0242 : BasePool := (.node gPool5p28_pool28Part0238
    gPool5p28_pool28Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0243 : BasePool := (.leaf ⟨((3479, -2978, -4690), (610,
    5705, -3170), (5522, 1246,
    3305)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0244 : BasePool := (.leaf ⟨((-743, -4774, -4430), (-3626,
    4007, -3710), (5410, 2030,
    -3095)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0245 : BasePool := (.node gPool5p28_pool28Part0243
    gPool5p28_pool28Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0246 : BasePool := (.leaf ⟨((1129, -778, -6410), (-1510,
    6295, -1030), (6278,
    1654, 905)), 3, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0247 : BasePool := (.leaf ⟨((-1129, -1622, -6250), (2330,
    5815, -1930), (6022, -2554,
    -425)), 3, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0248 : BasePool := (.node gPool5p28_pool28Part0246
    gPool5p28_pool28Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0249 : BasePool := (.node gPool5p28_pool28Part0245
    gPool5p28_pool28Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0250 : BasePool := (.node gPool5p28_pool28Part0242
    gPool5p28_pool28Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0251 : BasePool := (.node gPool5p28_pool28Part0235
    gPool5p28_pool28Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0252 : BasePool := (.node gPool5p28_pool28Part0220
    gPool5p28_pool28Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0253 : BasePool := (.node gPool5p28_pool28Part0189
    gPool5p28_pool28Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0254 : BasePool := (.node gPool5p28_pool28Part0126
    gPool5p28_pool28Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0255 : BasePool := (.leaf ⟨((5353,
    -3646, -1010), (3746, 5353, 530), (530, -1010, 6455)), 3, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0256 : BasePool := (.leaf ⟨((-4793, 2750,
    3526), (-2050, -5945, 1850), (3974, 250, 5207)), 3, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0257 : BasePool := (.node gPool5p28_pool28Part0255
    gPool5p28_pool28Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0258 : BasePool := (.leaf ⟨((-3577, 3130,
    4514), (-5450, -2695, -2450), (686, -5090, 4073)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0259 : BasePool := (.leaf ⟨((-601, -1190,
    -6418), (-6518, 455, 526), (350, 6430, -1225)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0260 : BasePool := (.node gPool5p28_pool28Part0258
    gPool5p28_pool28Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0261 : BasePool := (.node gPool5p28_pool28Part0257
    gPool5p28_pool28Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0262 : BasePool := (.leaf ⟨((-2585,
    1730, 5770), (146, 6295, -1822), (-6022, -590, -2521)), 3, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0263 : BasePool := (.leaf ⟨((2473, -6070,
    -86), (-5990, -2455, 1030), (-986, -310, -6473)), 3, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0264 : BasePool := (.node gPool5p28_pool28Part0262
    gPool5p28_pool28Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0265 : BasePool := (.leaf ⟨((1945, 6230,
    610), (1414, 185, -6398), (-6098, 2030, -1289)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0266 : BasePool := (.leaf ⟨((2855, 5830, -910),
    (-5866, 2695, -1138), (-638, 1310, 6391)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0267 : BasePool := (.node gPool5p28_pool28Part0265
    gPool5p28_pool28Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0268 : BasePool := (.node gPool5p28_pool28Part0264
    gPool5p28_pool28Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0269 : BasePool := (.node gPool5p28_pool28Part0261
    gPool5p28_pool28Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0270 : BasePool := (.leaf ⟨((-7, 6430, 1274), (-6110,
    455,
    -2330), (-2374, -1190, 5993)), 3, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0271 : BasePool := (.leaf ⟨((185,
    -6230, 2030), (-1414, 1945, 6098), (-6398, -610, -1289)), 3, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0272 : BasePool := (.node gPool5p28_pool28Part0270
    gPool5p28_pool28Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0273 : BasePool := (.leaf ⟨((-2695, 3130, 5090), (826,
    -5335, 3718), (5918, 2170, 1799)), 3, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0274 : BasePool := (.leaf ⟨((-3625, 4930, -2350), (-5294,
    -3865, 58), (-1342, 1930, 6119)), 3, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0275 : BasePool := (.node gPool5p28_pool28Part0273
    gPool5p28_pool28Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0276 : BasePool := (.node gPool5p28_pool28Part0272
    gPool5p28_pool28Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0277 : BasePool := (.leaf ⟨((455, 5530, -3490), (2906,
    -3305, -4858), (-5858, -1210, -2681)), 3, 3, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0278 : BasePool := (.leaf ⟨((1801, 3110, 5482), (-6218,
    -55,
    2074), (1030, -5770, 2935)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0279 : BasePool := (.node gPool5p28_pool28Part0277
    gPool5p28_pool28Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0280 : BasePool := (.leaf ⟨((505, 4730, 4510), (-5654,
    2585,
    -2078), (-3278, -3730, 4279)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0281 : BasePool := (.leaf ⟨((4375, 4430, 2050), (4546,
    -2695, -3878), (-1778, 4010, -4871)), 3, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0282 : BasePool := (.node gPool5p28_pool28Part0280
    gPool5p28_pool28Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0283 : BasePool := (.node gPool5p28_pool28Part0279
    gPool5p28_pool28Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0284 : BasePool := (.node gPool5p28_pool28Part0276
    gPool5p28_pool28Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0285 : BasePool := (.node gPool5p28_pool28Part0269
    gPool5p28_pool28Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0286 : BasePool := (.leaf ⟨((1399, 6110, 1918), (-4382,
    2345, -4274), (-4670, -370,
    4585)), 3, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0287 : BasePool := (.leaf ⟨((2359, -2050, -5762), (-4862,
    -4375, -434), (-3710, 4430,
    -3095)), 3, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0288 : BasePool := (.node gPool5p28_pool28Part0286
    gPool5p28_pool28Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0289 : BasePool := (.leaf ⟨((2119, -4870, -3842), (4342,
    -1735, 4594), (-4430,
    -4030, 2665)), 3, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0290 : BasePool := (.leaf ⟨((-1337, -6334, 1030), (5134,
    -1687, -3710), (3850, 50,
    5305)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0291 : BasePool := (.node gPool5p28_pool28Part0289
    gPool5p28_pool28Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0292 : BasePool := (.node gPool5p28_pool28Part0288
    gPool5p28_pool28Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0293 : BasePool := (.leaf ⟨((6295, -1210, -1370), (-1738,
    -2441, -5830),
    (566, 5962, -2665)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0294 : BasePool := (.leaf ⟨((5033, -3494, 2330), (-2506,
    -5417, -2710), (3370,
    1190, -5495)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0295 : BasePool := (.node gPool5p28_pool28Part0293
    gPool5p28_pool28Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0296 : BasePool := (.leaf ⟨((-505, 6490, 770), (-1078,
    679,
    -6430), (-6446,
    -622, 1015)), 3, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0297 : BasePool := (.leaf ⟨((887, -1766, -6250), (566,
    -6263, 1850), (-6470, -790,
    -695)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0298 : BasePool := (.node gPool5p28_pool28Part0296
    gPool5p28_pool28Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0299 : BasePool := (.node gPool5p28_pool28Part0295
    gPool5p28_pool28Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0300 : BasePool := (.node gPool5p28_pool28Part0292
    gPool5p28_pool28Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0301 : BasePool := (.leaf ⟨((5047, -3646, 2050), (-3346,
    -5447,
    -1450), (2510, 70, -6055)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0302 : BasePool := (.leaf ⟨((-5767, -194, 3110), (3106,
    167,
    5770),
    (-250, 6550, -55)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0303 : BasePool := (.node gPool5p28_pool28Part0301
    gPool5p28_pool28Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0304 : BasePool := (.leaf ⟨((-5801, 2018, 2290), (-2770,
    -1415, -5770),
    (-1282, -6074, 2105)), 3, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0305 : BasePool := (.leaf ⟨((-1433, 5294, -3590), (-5794,
    -2633, -1570),
    (-2710, 2830, 5255)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0306 : BasePool := (.node gPool5p28_pool28Part0304
    gPool5p28_pool28Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0307 : BasePool := (.node gPool5p28_pool28Part0303
    gPool5p28_pool28Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0308 : BasePool := (.leaf ⟨((905, -6410, -1030), (-170,
    -1063, 6466), (-6490, -866, -313)), 3, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0309 : BasePool := (.leaf ⟨((-3305, 2906, 4858), (5530,
    455,
    3490), (1210, 5858, -2681)), 3, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0310 : BasePool := (.node gPool5p28_pool28Part0308
    gPool5p28_pool28Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0311 : BasePool := (.leaf ⟨((2855, 5866, 638), (-5830,
    2695,
    1310), (910, -1138, 6391)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0312 : BasePool := (.leaf ⟨((-5705, -118, 3226), (-2390,
    -4249, -4382),
    (2170, -4990, 3655)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0313 : BasePool := (.node gPool5p28_pool28Part0311
    gPool5p28_pool28Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0314 : BasePool := (.node gPool5p28_pool28Part0310
    gPool5p28_pool28Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0315 : BasePool := (.node gPool5p28_pool28Part0307
    gPool5p28_pool28Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0316 : BasePool := (.node gPool5p28_pool28Part0300
    gPool5p28_pool28Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0317 : BasePool := (.node gPool5p28_pool28Part0285
    gPool5p28_pool28Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0318 : BasePool := (.leaf ⟨((-3065,
    5462, -1934), (1370, 2809, 5762), (5630, 2290, -2455)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0319 : BasePool := (.leaf ⟨((-5945, 2750,
    250), (2350, 4727, 3886), (1450, 3614, -5273)), 3, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0320 : BasePool := (.node gPool5p28_pool28Part0318
    gPool5p28_pool28Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0321 : BasePool := (.leaf ⟨((-4345, 3730,
    -3190), (-610, 3817, 5294), (4870, 3806, -2183)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0322 : BasePool := (.leaf ⟨((-4745, -4270,
    -1490), (4430, -4823, -286), (-910, -1214, 6377)), 3, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0323 : BasePool := (.node gPool5p28_pool28Part0321
    gPool5p28_pool28Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0324 : BasePool := (.node gPool5p28_pool28Part0320
    gPool5p28_pool28Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0325 : BasePool := (.leaf ⟨((455, -4430, -4810), (3490,
    -3913, 3934), (-5530, -2834, 2087)), 3, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0326 : BasePool := (.leaf ⟨((-2695, -5918, -826), (-5090,
    1799, 3718), (-3130, 2170, -5335)), 3, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0327 : BasePool := (.node gPool5p28_pool28Part0325
    gPool5p28_pool28Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0328 : BasePool := (.leaf ⟨((-1625, -6274, 982), (5570,
    -1895, -2890), (3050, 118, 5801)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0329 : BasePool := (.leaf ⟨((-215, -4342, 4906), (6470,
    631,
    842), (-1030, 4870, 4265)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0330 : BasePool := (.node gPool5p28_pool28Part0328
    gPool5p28_pool28Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0331 : BasePool := (.node gPool5p28_pool28Part0327
    gPool5p28_pool28Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0332 : BasePool := (.node gPool5p28_pool28Part0324
    gPool5p28_pool28Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0333 : BasePool := (.leaf ⟨((-985, -5762, 2966), (4430,
    1591, 4562), (-4730, 2690, 3655)), 3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0334 : BasePool := (.leaf ⟨((-55, 5950, 2750), (4130,
    2167,
    -4606), (-5090, 1694, -3767)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0335 : BasePool := (.node gPool5p28_pool28Part0333
    gPool5p28_pool28Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0336 : BasePool := (.leaf ⟨((2455, -6070, 310), (5990,
    2473,
    986), (-1030, -86, 6473)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0337 : BasePool := (.leaf ⟨((1399, 4382, 4670), (-6110,
    2345, -370), (-1918, -4274, 4585)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0338 : BasePool := (.node gPool5p28_pool28Part0336
    gPool5p28_pool28Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0339 : BasePool := (.node gPool5p28_pool28Part0335
    gPool5p28_pool28Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0340 : BasePool := (.leaf ⟨((5977, -1414, -2290), (-1114,
    -6377, 1030), (-2450, -550, -6055)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0341 : BasePool := (.leaf ⟨((2569, 5942, -1030), (-4550,
    1175, -4570), (-3958, 2506, 4585)), 4, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0342 : BasePool := (.node gPool5p28_pool28Part0340
    gPool5p28_pool28Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0343 : BasePool := (.leaf ⟨((1945, 5810, 2330), (5902,
    -889,
    -2710), (-2086, 2902, -5495)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0344 : BasePool := (.leaf ⟨((-1225, -5450, 3430), (-4138,
    -2009, -4670), (4934, -3038, -3065)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0345 : BasePool := (.node gPool5p28_pool28Part0343
    gPool5p28_pool28Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0346 : BasePool := (.node gPool5p28_pool28Part0342
    gPool5p28_pool28Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0347 : BasePool := (.node gPool5p28_pool28Part0339
    gPool5p28_pool28Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0348 : BasePool := (.node gPool5p28_pool28Part0332
    gPool5p28_pool28Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0349 : BasePool := (.leaf ⟨((679, -1078, -6430), (6490,
    -505, 770), (-622, -6446,
    1015)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0350 : BasePool := (.leaf ⟨((-4055, -4090, -3130),
    (-4838,
    4391, 530), (1766, 2638, -5735)),
    4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0351 : BasePool := (.node gPool5p28_pool28Part0349
    gPool5p28_pool28Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0352 : BasePool := (.leaf ⟨((41, 6538, -470), (6230,
    -185,
    -2030), (-2038, -434, -6215)),
    4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0353 : BasePool := (.leaf ⟨((2455, -310, -6070), (5462,
    -2759, 2350), (-2666, -5938, -775)), 4, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0354 : BasePool := (.node gPool5p28_pool28Part0352
    gPool5p28_pool28Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0355 : BasePool := (.node gPool5p28_pool28Part0351
    gPool5p28_pool28Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0356 : BasePool := (.leaf ⟨((-1895, 5090, -3670), (2722,
    4121, 4310), (5654, -278,
    -3305)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0357 : BasePool := (.leaf ⟨((4471, -4222, 2270), (-2350,
    775, 6070), (-4178, -4954,
    -985)), 4, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0358 : BasePool := (.node gPool5p28_pool28Part0356
    gPool5p28_pool28Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0359 : BasePool := (.leaf ⟨((1801, -5482, 3110), (-1030,
    2935, 5770), (-6218,
    -2074, -55)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0360 : BasePool := (.leaf ⟨((-343, -4010, -5174), (-5450,
    -2695, 2450), (-3626,
    4430, -3193)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0361 : BasePool := (.node gPool5p28_pool28Part0359
    gPool5p28_pool28Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0362 : BasePool := (.node gPool5p28_pool28Part0358
    gPool5p28_pool28Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0363 : BasePool := (.node gPool5p28_pool28Part0355
    gPool5p28_pool28Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0364 : BasePool := (.leaf ⟨((-1961, -6190, -898), (-4898,
    2105, -3814), (3890, -470, -5255)), 4, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0365 : BasePool := (.leaf ⟨((-1289, 2030, 6098), (-6398,
    185,
    -1414), (-610, -6230, 1945)), 4, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0366 : BasePool := (.node gPool5p28_pool28Part0364
    gPool5p28_pool28Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0367 : BasePool := (.leaf ⟨((1031, -6350, 1258), (3842,
    -425,
    -5294), (5210, 1570, 3655)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0368 : BasePool := (.leaf ⟨((-3481, 370, 5542), (-5458,
    985,
    -3494),
    (-1030, -6470, -215)), 4, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0369 : BasePool := (.node gPool5p28_pool28Part0367
    gPool5p28_pool28Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0370 : BasePool := (.node gPool5p28_pool28Part0366
    gPool5p28_pool28Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0371 : BasePool := (.leaf ⟨((-4697, 3410, -3046), (3490,
    5495, 770), (2954, -1070, -5753)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0372 : BasePool := (.leaf ⟨((1465, 5570, -3130), (6386,
    -1175,
    898), (202, -3250, -5689)), 4, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0373 : BasePool := (.node gPool5p28_pool28Part0371
    gPool5p28_pool28Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0374 : BasePool := (.leaf ⟨((-1225, 6070, -2150), (4666,
    2345,
    3962), (4438, -790, -4759)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0375 : BasePool := (.leaf ⟨((-5335, 3730, -770), (-974,
    -55,
    6482),
    (3682, 5390, 599)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0376 : BasePool := (.node gPool5p28_pool28Part0374
    gPool5p28_pool28Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0377 : BasePool := (.node gPool5p28_pool28Part0373
    gPool5p28_pool28Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0378 : BasePool := (.node gPool5p28_pool28Part0370
    gPool5p28_pool28Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0379 : BasePool := (.node gPool5p28_pool28Part0363
    gPool5p28_pool28Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0380 : BasePool := (.node gPool5p28_pool28Part0348
    gPool5p28_pool28Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0381 : BasePool := (.node gPool5p28_pool28Part0317
    gPool5p28_pool28Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0382 : BasePool := (.leaf ⟨((-6103, 2350, -446), (-2270,
    -5305, 3110), (754, 3050, 5753)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0383 : BasePool := (.leaf ⟨((5945, -2570, -1010), (2486,
    6025, -698), (1202, 250, 6439)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0384 : BasePool := (.node gPool5p28_pool28Part0382
    gPool5p28_pool28Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0385 : BasePool := (.leaf ⟨((-2057, -5950, 1826), (-5230,
    2695, 2890), (-3374, -550, -5593)), 4, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0386 : BasePool := (.leaf ⟨((-3463, 1534, 5350), (2834,
    -4937, 3250), (4790, 4030, 1945)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0387 : BasePool := (.node gPool5p28_pool28Part0385
    gPool5p28_pool28Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0388 : BasePool := (.node gPool5p28_pool28Part0384
    gPool5p28_pool28Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0389 : BasePool := (.leaf ⟨((2183, 2506, 5650), (5306,
    -3833, -350), (3170, 4690, -3305)), 4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0390 : BasePool := (.leaf ⟨((-6329, 1622, 530), (310,
    3095,
    -5770), (-1678, -5546, -3065)), 4, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0391 : BasePool := (.node gPool5p28_pool28Part0389
    gPool5p28_pool28Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0392 : BasePool := (.leaf ⟨((775, 6350, 1430), (1762,
    -1591,
    6110), (6266, -338, -1895)), 4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0393 : BasePool := (.leaf ⟨((-5033,
    3494, 2330), (-2506, -5417, 2710), (3370, 1190, 5495)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0394 : BasePool := (.node gPool5p28_pool28Part0392
    gPool5p28_pool28Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0395 : BasePool := (.node gPool5p28_pool28Part0391
    gPool5p28_pool28Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0396 : BasePool := (.node gPool5p28_pool28Part0388
    gPool5p28_pool28Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0397 : BasePool := (.leaf ⟨((937, -6466, 530), (-6466,
    -887,
    610), (-530, -610, -6505)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0398 : BasePool := (.leaf ⟨((-905, 5090, -4030), (-3022,
    3271, 4810), (5746, 2522, 1895)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0399 : BasePool := (.node gPool5p28_pool28Part0397
    gPool5p28_pool28Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0400 : BasePool := (.leaf ⟨((-2743, -5426, -2450), (5726,
    -3143, 550), (-1630, -1910, 6055)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0401 : BasePool := (.leaf ⟨((4073, -4514, -2450), (-686,
    -3577, 5450), (-5090, -3130, -2695)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0402 : BasePool := (.node gPool5p28_pool28Part0400
    gPool5p28_pool28Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0403 : BasePool := (.node gPool5p28_pool28Part0399
    gPool5p28_pool28Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0404 : BasePool := (.leaf ⟨((-985, -6362, 1234), (4730,
    -1559, -4262), (4430, 250, 4825)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0405 : BasePool := (.leaf ⟨((-4345, 3730, 3190), (-610,
    3817, -5294), (-4870, -3806, -2183)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0406 : BasePool := (.node gPool5p28_pool28Part0404
    gPool5p28_pool28Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0407 : BasePool := (.leaf ⟨((6055, -1450, -2050), (2390,
    1687, 5866), (-770, -6166, 2087)), 4, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0408 : BasePool := (.leaf ⟨((-2455, -3890, -4670),
    (-2770,
    -3767, 4594), (-5410, 3694, -233)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0409 : BasePool := (.node gPool5p28_pool28Part0407
    gPool5p28_pool28Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0410 : BasePool := (.node gPool5p28_pool28Part0406
    gPool5p28_pool28Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0411 : BasePool := (.node gPool5p28_pool28Part0403
    gPool5p28_pool28Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0412 : BasePool := (.node gPool5p28_pool28Part0396
    gPool5p28_pool28Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0413 : BasePool := (.leaf ⟨((5305, 50, -3850), (-50,
    -6553,
    -154), (-3850, 154,
    -5303)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0414 : BasePool := (.leaf ⟨((425, -6158, 2206), (6350,
    919,
    1342), (-1570, 2050, 6025)),
    4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0415 : BasePool := (.node gPool5p28_pool28Part0413
    gPool5p28_pool28Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0416 : BasePool := (.leaf ⟨((-295, 3526, 5518), (-6470,
    695,
    -790), (-1010, -5482, 3449)),
    4, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0417 : BasePool := (.leaf ⟨((-3065, 1934, 5462), (-5630,
    -2455, -2290), (1370, -5762, 2809)), 4,
    5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0418 : BasePool := (.node gPool5p28_pool28Part0416
    gPool5p28_pool28Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0419 : BasePool := (.node gPool5p28_pool28Part0415
    gPool5p28_pool28Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0420 : BasePool := (.leaf ⟨((-1225, -4934, 4138), (3430,
    3065, 4670), (-5450, 3038,
    2009)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0421 : BasePool := (.leaf ⟨((3305, -278, -5654), (4310,
    -4121, 2722), (-3670, -5090,
    -1895)), 4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0422 : BasePool := (.node gPool5p28_pool28Part0420
    gPool5p28_pool28Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0423 : BasePool := (.leaf ⟨((1625, 5782, 2626), (-4550,
    2951, -3682), (-4430,
    -910, 4745)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0424 : BasePool := (.leaf ⟨((-4105, 5110, 70), (-5110,
    -4103, -146), (-70, -146,
    6553)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0425 : BasePool := (.node gPool5p28_pool28Part0423
    gPool5p28_pool28Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0426 : BasePool := (.node gPool5p28_pool28Part0422
    gPool5p28_pool28Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0427 : BasePool := (.node gPool5p28_pool28Part0419
    gPool5p28_pool28Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0428 : BasePool := (.leaf ⟨((-4615, 4282, -1826), (1430,
    3751,
    5182), (4430, 3250, -3575)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0429 : BasePool := (.leaf ⟨((-6295, 1654, 778), (1030,
    905,
    6410),
    (1510, 6278, -1129)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0430 : BasePool := (.node gPool5p28_pool28Part0428
    gPool5p28_pool28Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0431 : BasePool := (.leaf ⟨((2935, 3998, 4286), (-1630,
    5161, -3698),
    (-5630, 590, 3305)), 4, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0432 : BasePool := (.leaf ⟨((5255, -470, -3890), (-1930,
    5353, -3254), (3410,
    3754, 4153)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0433 : BasePool := (.node gPool5p28_pool28Part0431
    gPool5p28_pool28Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0434 : BasePool := (.node gPool5p28_pool28Part0430
    gPool5p28_pool28Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0435 : BasePool := (.leaf ⟨((5335, -1966, -3262), (-770,
    -6055,
    2390), (-3730, -1562, -5159)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0436 : BasePool := (.leaf ⟨((-985, -2966, -5762), (4730,
    3655,
    -2690), (4430, -4562, 1591)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0437 : BasePool := (.node gPool5p28_pool28Part0435
    gPool5p28_pool28Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0438 : BasePool := (.leaf ⟨((-3305, 5522, -1246), (-4690,
    -3479, -2978), (-3170, -610, 5705)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0439 : BasePool := (.leaf ⟨((3575, 5182, -1826), (-3250,
    3751, 4282), (4430, -1430, 4615)), 4, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0440 : BasePool := (.node gPool5p28_pool28Part0438
    gPool5p28_pool28Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0441 : BasePool := (.node gPool5p28_pool28Part0437
    gPool5p28_pool28Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0442 : BasePool := (.node gPool5p28_pool28Part0434
    gPool5p28_pool28Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0443 : BasePool := (.node gPool5p28_pool28Part0427
    gPool5p28_pool28Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0444 : BasePool := (.node gPool5p28_pool28Part0412
    gPool5p28_pool28Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0445 : BasePool := (.leaf ⟨((5865, -414, 2898), (-2070,
    -5175, 3450), (2070, -4002, -4761)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0446 : BasePool := (.leaf ⟨((1449, -6210, 1518), (5382,
    345,
    -3726), (3450, 2070, 5175)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0447 : BasePool := (.node gPool5p28_pool28Part0445
    gPool5p28_pool28Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0448 : BasePool := (.leaf ⟨((3705, 4446, -3078), (-1710,
    4503, 4446), (5130, -1710, 3705)), 0, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0449 : BasePool := (.leaf ⟨((667,
    6256, -1840), (1840, -1955, -5980), (-6256, 92, -1955)), 2, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0450 : BasePool := (.node gPool5p28_pool28Part0448
    gPool5p28_pool28Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0451 : BasePool := (.node gPool5p28_pool28Part0447
    gPool5p28_pool28Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0452 : BasePool := (.leaf ⟨((805, -4600, -4600), (-920,
    -4669, 4508), (-6440, 92, -1219)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0453 : BasePool := (.leaf ⟨((5795,
    1216, -2812), (1520, -6365, 380), (-2660, -988, -5909)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0454 : BasePool := (.node gPool5p28_pool28Part0452
    gPool5p28_pool28Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0455 : BasePool := (.leaf ⟨((893,
    -3724, 5320), (-3724, -4693, -2660), (5320, -2660, -2755)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0456 : BasePool := (.leaf ⟨((2261,
    -5852, 1900), (2660, 2755, 5320), (-5548, -1064, 3325)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0457 : BasePool := (.node gPool5p28_pool28Part0455
    gPool5p28_pool28Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0458 : BasePool := (.node gPool5p28_pool28Part0454
    gPool5p28_pool28Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0459 : BasePool := (.node gPool5p28_pool28Part0451
    gPool5p28_pool28Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0460 : BasePool := (.leaf ⟨((5035, -3572, 2204), (-4180,
    -4579, 2128), (380, -3040, -5795)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0461 : BasePool := (.leaf ⟨((-405, 6540, -180), (-4380,
    -405, -4860), (-4860, -180, 4395)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0462 : BasePool := (.node gPool5p28_pool28Part0460
    gPool5p28_pool28Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0463 : BasePool := (.leaf ⟨((1655, -6230, 1190), (-4270,
    -185, 4970), (-4690, -2030, -4105)), 3, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0464 : BasePool := (.leaf ⟨((-4677, 720, -4536), (-4464,
    -2235, 4248), (-1080, 6120, 2085)), 0, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0465 : BasePool := (.node gPool5p28_pool28Part0463
    gPool5p28_pool28Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0466 : BasePool := (.node gPool5p28_pool28Part0462
    gPool5p28_pool28Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0467 : BasePool := (.leaf ⟨((6525, -600, -180), (216,
    387,
    6540), (-588, -6516, 405)), 0, 4, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0468 : BasePool := (.leaf ⟨((-405, 6228, -2004), (-6420,
    -765, -1080), (-1260, 1896, 6147)), 0, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0469 : BasePool := (.node gPool5p28_pool28Part0467
    gPool5p28_pool28Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0470 : BasePool := (.leaf ⟨((-4745, 4270, 1490), (-1930,
    -3865, 4930), (4090, 3130, 4055)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0471 : BasePool := (.leaf ⟨((-55, 5390, 3730), (-3110,
    -3305, 4730), (5770, -1730, 2585)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0472 : BasePool := (.node gPool5p28_pool28Part0470
    gPool5p28_pool28Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0473 : BasePool := (.node gPool5p28_pool28Part0469
    gPool5p28_pool28Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0474 : BasePool := (.node gPool5p28_pool28Part0466
    gPool5p28_pool28Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0475 : BasePool := (.node gPool5p28_pool28Part0459
    gPool5p28_pool28Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0476 : BasePool := (.leaf ⟨((1225, -1070, 6350), (2150,
    -6025, -1430), (6070, 2350,
    -775)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0477 : BasePool := (.leaf ⟨((-2935, 5770, 1030), (5630,
    2455, 2290), (1630, 1910, -6055)),
    4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0478 : BasePool := (.node gPool5p28_pool28Part0476
    gPool5p28_pool28Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0479 : BasePool := (.leaf ⟨((-1317, 3240, 5544), (-1944,
    -5595, 2808), (6120, -1080,
    2085)), 0, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0480 : BasePool := (.leaf ⟨((-3261, 4860, -2952), (-3780,
    -4395, -3060), (-4248, 180,
    4989)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0481 : BasePool := (.node gPool5p28_pool28Part0479
    gPool5p28_pool28Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0482 : BasePool := (.node gPool5p28_pool28Part0478
    gPool5p28_pool28Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0483 : BasePool := (.leaf ⟨((-4923, 264, 4320), (1800,
    6075,
    1680), (-3936,
    2448, -4635)), 0, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0484 : BasePool := (.leaf ⟨((-405, -5892, -2844), (-3780,
    -2115, 4920), (-5340,
    1944, -3267)), 0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0485 : BasePool := (.node gPool5p28_pool28Part0483
    gPool5p28_pool28Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0486 : BasePool := (.leaf ⟨((2681, 5858, 1210), (3490,
    -455,
    -5530), (-4858,
    2906, -3305)), 2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0487 : BasePool := (.leaf ⟨((5161, -302, -4030), (3250,
    -3575, 4430), (-2402,
    -5486, -2665)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0488 : BasePool := (.node gPool5p28_pool28Part0486
    gPool5p28_pool28Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0489 : BasePool := (.node gPool5p28_pool28Part0485
    gPool5p28_pool28Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0490 : BasePool := (.node gPool5p28_pool28Part0482
    gPool5p28_pool28Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0491 : BasePool := (.leaf ⟨((2695, -4430, 4010), (-4546,
    -4375, -1778), (3878, -2050, -4871)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0492 : BasePool := (.leaf ⟨((5671, 250, 3278), (-2378,
    4825,
    3746), (-2270, -4430, 4265)), 2, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0493 : BasePool := (.node gPool5p28_pool28Part0491
    gPool5p28_pool28Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0494 : BasePool := (.leaf ⟨((-1303, 3050, -5654), (4090,
    -4055, -3130), (-4954, -4150, -1097)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0495 : BasePool := (.leaf ⟨((4375, -4430, -2050), (-4546,
    -2695, -3878), (1778, 4010, -4871)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0496 : BasePool := (.node gPool5p28_pool28Part0494
    gPool5p28_pool28Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0497 : BasePool := (.node gPool5p28_pool28Part0493
    gPool5p28_pool28Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0498 : BasePool := (.leaf ⟨((-4937, 4090,
    -1366), (-4310, -4745, 1370), (-134, 1930, 6263)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0499 : BasePool := (.leaf ⟨((-5095, 530, 4090),
    (226, -6455, 1118), (4118, 1010, 4999)), 2, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0500 : BasePool := (.node gPool5p28_pool28Part0498
    gPool5p28_pool28Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0501 : BasePool := (.leaf ⟨((-1799, 2170, 5918),
    (-3718, -5335, 826), (5090, -3130, 2695)), 2, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0502 : BasePool := (.leaf ⟨((-1367, 5770, -2794),
    (-3110, -3095, -4870), (-5606, 310, 3383)), 2, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0503 : BasePool := (.node gPool5p28_pool28Part0501
    gPool5p28_pool28Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0504 : BasePool := (.node gPool5p28_pool28Part0500
    gPool5p28_pool28Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0505 : BasePool := (.node gPool5p28_pool28Part0497
    gPool5p28_pool28Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0506 : BasePool := (.node gPool5p28_pool28Part0490
    gPool5p28_pool28Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0507 : BasePool := (.node gPool5p28_pool28Part0475
    gPool5p28_pool28Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0508 : BasePool := (.node gPool5p28_pool28Part0444
    gPool5p28_pool28Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0509 : BasePool := (.node gPool5p28_pool28Part0381
    gPool5p28_pool28Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p28_pool28Part0510 : BasePool := (.node gPool5p28_pool28Part0254
    gPool5p28_pool28Part0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool5p28_pool28Part0510

theorem pool28_ok : poolValid 19 23 dirs19 dirs23 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
