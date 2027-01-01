/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p56 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool56` for the quad geo pool5p56 case. -/
noncomputable abbrev gPool5p56_pool56_part_0000 : BasePool := (.leaf ⟨((5207, -3526, -1850), (-3974,
    -4793, -2050), (-250, 2750, -5945)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0001 : BasePool := (.leaf ⟨((4345, -3410, 3530), (-1070,
    3943, 5126), (-4790, -3974, 2057)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0002 : BasePool := (.node gPool5p56_pool56_part_0000
    gPool5p56_pool56_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0003 : BasePool := (.leaf ⟨((-3065, -5770, -530), (58,
    569, -6530), (5794, -3058, -215)), 3, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0004 : BasePool := (.leaf ⟨((-5417, 1190, -3494), (-2710,
    -5495,
    2330), (-2506, 3370, 5033)), 3, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0005 : BasePool := (.node gPool5p56_pool56_part_0003
    gPool5p56_pool56_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0006 : BasePool := (.node gPool5p56_pool56_part_0002
    gPool5p56_pool56_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0007 : BasePool := (.leaf ⟨((-1559, 6362, -250),
    (-4730, -985, 4430), (4262, 1234, 4825)), 4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0008 : BasePool := (.leaf ⟨((1975, 3898, 4886), (-6250,
    1289, 1498), (-70, -5110, 4105)), 2, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0009 : BasePool := (.node gPool5p56_pool56_part_0007
    gPool5p56_pool56_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0010 : BasePool := (.leaf ⟨((4087, 2834, 4270), (2066,
    4087, -4690), (-4690, 4270, 1655)), 3, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0011 : BasePool := (.leaf ⟨((5417, 3670, 394), (-1850,
    3305,
    -5350), (-3194, 4310, 3767)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0012 : BasePool := (.node gPool5p56_pool56_part_0010
    gPool5p56_pool56_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0013 : BasePool := (.node gPool5p56_pool56_part_0009
    gPool5p56_pool56_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0014 : BasePool := (.node gPool5p56_pool56_part_0006
    gPool5p56_pool56_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0015 : BasePool := (.leaf ⟨((5159, -2390,
    -3262), (-1562, -6055, 1966), (-3730, -770, -5335)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0016 : BasePool := (.leaf ⟨((3843, 1560,
    5076), (4824, -3645, -2532), (2220, 5220, -3285)), 0, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0017 : BasePool := (.node gPool5p56_pool56_part_0015
    gPool5p56_pool56_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0018 : BasePool := (.leaf ⟨((-3383,
    310, -5606), (-4870, 3095, 3110), (2794, 5770, -1367)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0019 : BasePool := (.leaf ⟨((3095, -5770,
    -310), (-5546, -3065, 1678), (-1622, -530, -6329)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0020 : BasePool := (.node gPool5p56_pool56_part_0018
    gPool5p56_pool56_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0021 : BasePool := (.node gPool5p56_pool56_part_0017
    gPool5p56_pool56_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0022 : BasePool := (.leaf ⟨((455, 4430, 4810), (-6286,
    1625,
    -902), (-1802, -4550, 4361)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0023 : BasePool := (.leaf ⟨((679,
    -6430, 1078), (-622, 1015, 6446), (-6490, -770, -505)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0024 : BasePool := (.node gPool5p56_pool56_part_0022
    gPool5p56_pool56_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0025 : BasePool := (.leaf ⟨((-2359,
    5762, 2050), (3710, 3095, -4430), (-4862, -434, -4375)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0026 : BasePool := (.leaf ⟨((2183, 4870,
    3806), (-3190, 4345, -3730), (-5294, -610, 3817)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0027 : BasePool := (.node gPool5p56_pool56_part_0025
    gPool5p56_pool56_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0028 : BasePool := (.node gPool5p56_pool56_part_0024
    gPool5p56_pool56_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0029 : BasePool := (.node gPool5p56_pool56_part_0021
    gPool5p56_pool56_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0030 : BasePool := (.node gPool5p56_pool56_part_0014
    gPool5p56_pool56_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0031 : BasePool := (.leaf ⟨((-985, 5830, -2830), (6442,
    569,
    -1070), (-706, -2942, -5815)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0032 : BasePool := (.leaf ⟨((253, -5704, -3220), (6440,
    805,
    -920), (1196, -3128, 5635)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0033 : BasePool := (.node gPool5p56_pool56_part_0031
    gPool5p56_pool56_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0034 : BasePool := (.leaf ⟨((-5465, 2770, -2330), (3394,
    2455, -5042), (-1258, -5410, -3481)), 1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0035 : BasePool := (.leaf ⟨((3767, 3890, 3694), (-2770,
    -2455, 5410), (4594, -4670, 233)), 2, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0036 : BasePool := (.node gPool5p56_pool56_part_0034
    gPool5p56_pool56_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0037 : BasePool := (.node gPool5p56_pool56_part_0033
    gPool5p56_pool56_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0038 : BasePool := (.leaf ⟨((475, -6232, -1976), (-3800,
    1349, -5168), (5320, 1520, -3515)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0039 : BasePool := (.leaf ⟨((5795, -2812, -1216), (-2660,
    -5909, 988), (-1520, -380, -6365)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0040 : BasePool := (.node gPool5p56_pool56_part_0038
    gPool5p56_pool56_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0041 : BasePool := (.leaf ⟨((3747, -3600, -3996), (-2304,
    -5475, 2772), (-4860, -180, -4395)), 0, 3, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0042 : BasePool := (.leaf ⟨((3285, -5508, 1356), (1020,
    2115, 6120), (-5580, -2856, 1917)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0043 : BasePool := (.node gPool5p56_pool56_part_0041
    gPool5p56_pool56_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0044 : BasePool := (.node gPool5p56_pool56_part_0040
    gPool5p56_pool56_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0045 : BasePool := (.node gPool5p56_pool56_part_0037
    gPool5p56_pool56_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0046 : BasePool := (.leaf ⟨((675, 5124, 4032), (-6300,
    1557,
    -924), (-1680, -3780, 5085)),
    0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0047 : BasePool := (.leaf ⟨((5305, -1030, -3710), (2270,
    -4265, 4430), (-3110, -4870, -3095)), 3,
    0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0048 : BasePool := (.node gPool5p56_pool56_part_0046
    gPool5p56_pool56_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0049 : BasePool := (.leaf ⟨((-387, -6540, -216), (-6516,
    405, -588), (600, 180, -6525)), 0, 2,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0050 : BasePool := (.leaf ⟨((-4131, -2592, -4380), (3408,
    2781, -4860), (3780, -5340, -405)), 0, 4, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0051 : BasePool := (.node gPool5p56_pool56_part_0049
    gPool5p56_pool56_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0052 : BasePool := (.node gPool5p56_pool56_part_0048
    gPool5p56_pool56_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0053 : BasePool := (.leaf ⟨((405, -6540, 180), (-6516,
    -387,
    600), (-588, -216, -6525)), 0,
    4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0054 : BasePool := (.leaf ⟨((189, -5352, -3780), (6552,
    189,
    60), (60, -3780, 5355)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0055 : BasePool := (.node gPool5p56_pool56_part_0053
    gPool5p56_pool56_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0056 : BasePool := (.leaf ⟨((4635, -3936, -2448), (-4320,
    -4923, -264), (-1680, 1800, -6075)), 0, 5, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0057 : BasePool := (.leaf ⟨((4151, -3490, -3682), (1982,
    5495, -2974), (4670, 770, 4535)), 1, 2, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0058 : BasePool := (.node gPool5p56_pool56_part_0056
    gPool5p56_pool56_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0059 : BasePool := (.node gPool5p56_pool56_part_0055
    gPool5p56_pool56_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0060 : BasePool := (.node gPool5p56_pool56_part_0052
    gPool5p56_pool56_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0061 : BasePool := (.node gPool5p56_pool56_part_0045
    gPool5p56_pool56_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0062 : BasePool := (.node gPool5p56_pool56_part_0030
    gPool5p56_pool56_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0063 : BasePool := (.leaf ⟨((-3929, -5210, 622), (-1622,
    1945,
    6046), (-4990, 3470, -2455)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0064 : BasePool := (.leaf ⟨((-3577, 5450, 686), (3130,
    2695,
    -5090),
    (-4514, -2450, -4073)), 1, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0065 : BasePool := (.node gPool5p56_pool56_part_0063
    gPool5p56_pool56_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0066 : BasePool := (.leaf ⟨((5447, -3346, -1450), (-3646,
    -5047,
    -2050), (-70, 2510, -6055)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0067 : BasePool := (.leaf ⟨((-1049, -6218, -1790),
    (-6470,
    985, 370),
    (-82, 1826, -6295)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0068 : BasePool := (.node gPool5p56_pool56_part_0066
    gPool5p56_pool56_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0069 : BasePool := (.node gPool5p56_pool56_part_0065
    gPool5p56_pool56_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0070 : BasePool := (.leaf ⟨((1751, -4618, 4310), (-4790,
    1945,
    4030), (-4118, -4226, -2855)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0071 : BasePool := (.leaf ⟨((1625, 4550, 4430), (-5782,
    2951, -910),
    (-2626, -3682, 4745)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0072 : BasePool := (.node gPool5p56_pool56_part_0070
    gPool5p56_pool56_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0073 : BasePool := (.leaf ⟨((-6439, 1202, -250), (1010,
    5945, 2570),
    (698, 2486, -6025)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0074 : BasePool := (.leaf ⟨((-6055, 2198, 1214), (-1910,
    -6089, 1498), (1630,
    1030, 6265)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0075 : BasePool := (.node gPool5p56_pool56_part_0073
    gPool5p56_pool56_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0076 : BasePool := (.node gPool5p56_pool56_part_0072
    gPool5p56_pool56_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0077 : BasePool := (.node gPool5p56_pool56_part_0069
    gPool5p56_pool56_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0078 : BasePool := (.leaf ⟨((4105, -4130, 3010), (-4130,
    -407, 5074), (-3010, -5074, -2857)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0079 : BasePool := (.leaf ⟨((-2855, 5866, -638), (5830,
    2695,
    -1310), (-910, -1138, -6391)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0080 : BasePool := (.node gPool5p56_pool56_part_0078
    gPool5p56_pool56_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0081 : BasePool := (.leaf ⟨((5575, -2954, -1778), (3430,
    5095, 2290), (350, -2878, 5879)), 1, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0082 : BasePool := (.leaf ⟨((5063, -3670, 1966), (1030,
    -1895,
    -6190), (4034, 5090, -887)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0083 : BasePool := (.node gPool5p56_pool56_part_0081
    gPool5p56_pool56_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0084 : BasePool := (.node gPool5p56_pool56_part_0080
    gPool5p56_pool56_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0085 : BasePool := (.leaf ⟨((3943, -4310, -2974),
    (5210, 2855, 2770), (-526, -4030, 5143)), 2, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0086 : BasePool := (.leaf ⟨((-4681, 530, 4558), (-4558,
    215, -4706), (-530, -6530, 215)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0087 : BasePool := (.node gPool5p56_pool56_part_0085
    gPool5p56_pool56_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0088 : BasePool := (.leaf ⟨((5209, -2570, 3038), (3962,
    3815, -3566), (-370, 4670, 4585)), 2, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0089 : BasePool := (.leaf ⟨((1433, 3506, 5350), (4306,
    -4583,
    1850), (4730, 3110, -3305)), 2, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0090 : BasePool := (.node gPool5p56_pool56_part_0088
    gPool5p56_pool56_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0091 : BasePool := (.node gPool5p56_pool56_part_0087
    gPool5p56_pool56_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0092 : BasePool := (.node gPool5p56_pool56_part_0084
    gPool5p56_pool56_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0093 : BasePool := (.node gPool5p56_pool56_part_0077
    gPool5p56_pool56_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0094 : BasePool := (.leaf ⟨((2183,
    3806, 4870), (-5294, 3817, -610), (-3190, -3730, 4345)), 2, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0095 : BasePool := (.leaf ⟨((1015, 5530,
    -3370), (-3242, -2519, -5110), (-5606, 2458, 2345)), 2, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0096 : BasePool := (.node gPool5p56_pool56_part_0094
    gPool5p56_pool56_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0097 : BasePool := (.leaf ⟨((505,
    -6446, -1078), (-770, 1015, -6430), (6490, 622, -679)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0098 : BasePool := (.leaf ⟨((-2665, -4594,
    -3842), (-4030, -1735, 4870), (-4430, 4342, -2119)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0099 : BasePool := (.node gPool5p56_pool56_part_0097
    gPool5p56_pool56_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0100 : BasePool := (.node gPool5p56_pool56_part_0096
    gPool5p56_pool56_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0101 : BasePool := (.leaf ⟨((-4105, 4886, 1498), (70,
    1975,
    -6250), (-5110, -3898, -1289)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0102 : BasePool := (.leaf ⟨((-2455, 4418, 4174), (3890,
    4601, -2582), (-4670, 1510, -4345)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0103 : BasePool := (.node gPool5p56_pool56_part_0101
    gPool5p56_pool56_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0104 : BasePool := (.leaf ⟨((-3481, 5410, -1258), (-5042,
    -2455, 3394), (2330, 2770, 5465)), 3, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0105 : BasePool := (.leaf ⟨((-121, -6350, 1622), (5522,
    775,
    3446), (-3530, 1430, 5335)), 3, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0106 : BasePool := (.node gPool5p56_pool56_part_0104
    gPool5p56_pool56_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0107 : BasePool := (.node gPool5p56_pool56_part_0103
    gPool5p56_pool56_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0108 : BasePool := (.node gPool5p56_pool56_part_0100
    gPool5p56_pool56_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0109 : BasePool := (.leaf ⟨((233, 6550, -106), (1370, 55,
    6410), (6406, -250, -1367)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0110 : BasePool := (.leaf ⟨((-2455, -3470, -4990), (6046,
    -1945, -1622), (-622, -5210, 3929)), 3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0111 : BasePool := (.node gPool5p56_pool56_part_0109
    gPool5p56_pool56_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0112 : BasePool := (.leaf ⟨((4151, 4150, 2918), (1018,
    -4375, 4774), (4970, -2570, -3415)), 3, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0113 : BasePool := (.leaf ⟨((-5161, 4030, 302), (2402,
    2665,
    5486), (3250, 4430, -3575)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0114 : BasePool := (.node gPool5p56_pool56_part_0112
    gPool5p56_pool56_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0115 : BasePool := (.node gPool5p56_pool56_part_0111
    gPool5p56_pool56_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0116 : BasePool := (.leaf ⟨((-919, 2050, 6158), (-1342,
    6025, -2206), (-6350, -1570, -425)), 3, 2, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0117 : BasePool := (.leaf ⟨((-2281, -6110, -658), (-658,
    -455, 6506), (-6110, 2330, -455)), 3, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0118 : BasePool := (.node gPool5p56_pool56_part_0116
    gPool5p56_pool56_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0119 : BasePool := (.leaf ⟨((4999, -4090, -1118), (4118,
    5095, -226), (1010, -530, 6455)), 3, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0120 : BasePool := (.leaf ⟨((-3065, -5770, -530), (5546,
    -3095, 1622), (-1678, 310, 6329)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0121 : BasePool := (.node gPool5p56_pool56_part_0119
    gPool5p56_pool56_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0122 : BasePool := (.node gPool5p56_pool56_part_0118
    gPool5p56_pool56_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0123 : BasePool := (.node gPool5p56_pool56_part_0115
    gPool5p56_pool56_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0124 : BasePool := (.node gPool5p56_pool56_part_0108
    gPool5p56_pool56_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0125 : BasePool := (.node gPool5p56_pool56_part_0093
    gPool5p56_pool56_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0126 : BasePool := (.node gPool5p56_pool56_part_0062
    gPool5p56_pool56_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0127 : BasePool := (.leaf ⟨((295, 6530, 490), (-3074,
    -295,
    5782),
    (5782, -490, 3049)), 3, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0128 : BasePool := (.leaf ⟨((-4793, -3526, -2750), (3974,
    -5207, -250),
    (-2050, -1850, 5945)), 3, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0129 : BasePool := (.node gPool5p56_pool56_part_0127
    gPool5p56_pool56_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0130 : BasePool := (.leaf ⟨((-2473, 3214, 5150), (-2414,
    -5623,
    2350), (5570, -1010, 3305)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0131 : BasePool := (.leaf ⟨((-185, 6230, -2030), (6538,
    41,
    -470),
    (-434, -2038, -6215)), 3, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0132 : BasePool := (.node gPool5p56_pool56_part_0130
    gPool5p56_pool56_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0133 : BasePool := (.node gPool5p56_pool56_part_0129
    gPool5p56_pool56_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0134 : BasePool := (.leaf ⟨((-1225, -2954, -5722),
    (-6070,
    -1415, 2030), (-2150, 5678, -2471)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0135 : BasePool := (.leaf ⟨((-4345, 4174, 2582), (4670,
    2455,
    3890), (1510, 4418, -4601)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0136 : BasePool := (.node gPool5p56_pool56_part_0134
    gPool5p56_pool56_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0137 : BasePool := (.leaf ⟨((-3415, 4138, -3766), (2570,
    -2759,
    -5362), (-4970, -4270, -185)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0138 : BasePool := (.leaf ⟨((-905, -4030, -5090), (4510,
    -4087,
    2434), (-4670, -3166, 3337)), 3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0139 : BasePool := (.node gPool5p56_pool56_part_0137
    gPool5p56_pool56_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0140 : BasePool := (.node gPool5p56_pool56_part_0136
    gPool5p56_pool56_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0141 : BasePool := (.node gPool5p56_pool56_part_0133
    gPool5p56_pool56_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0142 : BasePool := (.leaf ⟨((-2105, 5234,
    -3338), (1630, -2935, -5630), (-5990, -2638, -359)), 3, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0143 : BasePool := (.leaf ⟨((4615, -3802,
    2686), (2330, 5161, 3302), (-4030, -1370, 4985)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0144 : BasePool := (.node gPool5p56_pool56_part_0142
    gPool5p56_pool56_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0145 : BasePool := (.leaf ⟨((-1415, 5678,
    -2954), (2030, -2471, -5722), (-6070, -2150, -1225)), 3, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0146 : BasePool := (.leaf ⟨((1625, 6286, 902),
    (-4430, 455, 4810), (4550, -1802, 4361)), 3, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0147 : BasePool := (.node gPool5p56_pool56_part_0145
    gPool5p56_pool56_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0148 : BasePool := (.node gPool5p56_pool56_part_0144
    gPool5p56_pool56_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0149 : BasePool := (.leaf ⟨((185, 1414,
    6398), (-6230, -1945, 610), (2030, -6098, 1289)), 3, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0150 : BasePool := (.leaf ⟨((3655, -5398, -686),
    (5110, 3689, -1802), (1870, 470, 6265)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0151 : BasePool := (.node gPool5p56_pool56_part_0149
    gPool5p56_pool56_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0152 : BasePool := (.leaf ⟨((4345, -4570, -1790),
    (4010, 1927, 4814), (-2830, -4286, 4073)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0153 : BasePool := (.leaf ⟨((985, -4954, -4178), (-6070,
    775, -2350), (2270, 4222, -4471)), 3, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0154 : BasePool := (.node gPool5p56_pool56_part_0152
    gPool5p56_pool56_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0155 : BasePool := (.node gPool5p56_pool56_part_0151
    gPool5p56_pool56_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0156 : BasePool := (.node gPool5p56_pool56_part_0148
    gPool5p56_pool56_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0157 : BasePool := (.node gPool5p56_pool56_part_0141
    gPool5p56_pool56_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0158 : BasePool := (.leaf ⟨((-4583, 4670, -394), (1630,
    2105, 5990), (4394, 4090, -2633)), 4, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0159 : BasePool := (.leaf ⟨((-295,
    -6470, -1010), (-3526, -695, 5482), (-5518, 790, -3449)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0160 : BasePool := (.node gPool5p56_pool56_part_0158
    gPool5p56_pool56_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0161 : BasePool := (.leaf ⟨((2633, -5990, 394), (4090,
    2105,
    4670), (-4394, -1630, 4583)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0162 : BasePool := (.leaf ⟨((1177,
    -5950, 2486), (1310, 2695, 5830), (-6314, -550, 1673)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0163 : BasePool := (.node gPool5p56_pool56_part_0161
    gPool5p56_pool56_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0164 : BasePool := (.node gPool5p56_pool56_part_0160
    gPool5p56_pool56_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0165 : BasePool := (.leaf ⟨((-5095, 3430, 2290), (-2954,
    -5575, 1778), (2878, 350, 5879)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0166 : BasePool := (.leaf ⟨((-4585, -4670, 370), (3566,
    -3815, -3962), (3038, -2570, 5209)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0167 : BasePool := (.node gPool5p56_pool56_part_0165
    gPool5p56_pool56_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0168 : BasePool := (.leaf ⟨((-569, -5770, -3058), (58,
    3065,
    -5794), (6530, -530, -215)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0169 : BasePool := (.leaf ⟨((-5993, 2330, 1274), (-1190,
    455, -6430), (-2374, -6110, 7)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0170 : BasePool := (.node gPool5p56_pool56_part_0168
    gPool5p56_pool56_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0171 : BasePool := (.node gPool5p56_pool56_part_0167
    gPool5p56_pool56_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0172 : BasePool := (.node gPool5p56_pool56_part_0164
    gPool5p56_pool56_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0173 : BasePool := (.leaf ⟨((-5305, 1402, 3586), (-3110,
    2039, -5398), (-2270, -6070, -985)), 4, 5,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0174 : BasePool := (.leaf ⟨((905, 4510, -4670), (-4030,
    4087, 3166), (5090, 2434, 3337)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0175 : BasePool := (.node gPool5p56_pool56_part_0173
    gPool5p56_pool56_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0176 : BasePool := (.leaf ⟨((1945, 6230, -610), (-6250,
    1897, -554), (-350, 746, 6503)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0177 : BasePool := (.leaf ⟨((-2935, -5858, -194), (-3170,
    1769, -5458), (4930, -2350, -3625)), 4, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0178 : BasePool := (.node gPool5p56_pool56_part_0176
    gPool5p56_pool56_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0179 : BasePool := (.node gPool5p56_pool56_part_0175
    gPool5p56_pool56_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0180 : BasePool := (.leaf ⟨((2585, -1730, -5770), (4730,
    -3305, 3110), (-3730, -5390, -55)), 3, 0,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0181 : BasePool := (.leaf ⟨((-3305, -2534, 5062), (-4970,
    4105, -1190), (-2710, -4438, -3991)), 1, 6, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0182 : BasePool := (.node gPool5p56_pool56_part_0180
    gPool5p56_pool56_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0183 : BasePool := (.leaf ⟨((-5335, -1202, 3614), (-1570,
    6361, -202), (-3470, -1030, -5465)), 3, 5,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0184 : BasePool := (.leaf ⟨((4585, -3958, 2506), (1030,
    -2569, -5942), (4570, 4550, -1175)), 3, 5, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0185 : BasePool := (.node gPool5p56_pool56_part_0183
    gPool5p56_pool56_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0186 : BasePool := (.node gPool5p56_pool56_part_0182
    gPool5p56_pool56_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0187 : BasePool := (.node gPool5p56_pool56_part_0179
    gPool5p56_pool56_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0188 : BasePool := (.node gPool5p56_pool56_part_0172
    gPool5p56_pool56_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0189 : BasePool := (.node gPool5p56_pool56_part_0157
    gPool5p56_pool56_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0190 : BasePool := (.leaf ⟨((215, 3058, 5794), (-6530,
    569,
    -58),
    (-530, -5770, 3065)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0191 : BasePool := (.leaf ⟨((4585, -1030, -4570), (-370,
    6295, -1790), (4670,
    1510, 4345)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0192 : BasePool := (.node gPool5p56_pool56_part_0190
    gPool5p56_pool56_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0193 : BasePool := (.leaf ⟨((-1895, 2890, -5570), (5990,
    2567, -706), (1870,
    -5294, -3383)), 1, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0194 : BasePool := (.leaf ⟨((5819, -2392, -1840), (-2392,
    -1219, -5980), (1840,
    5980, -1955)), 1, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0195 : BasePool := (.node gPool5p56_pool56_part_0193
    gPool5p56_pool56_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0196 : BasePool := (.node gPool5p56_pool56_part_0192
    gPool5p56_pool56_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0197 : BasePool := (.leaf ⟨((-2875, -5888, 184), (-3680,
    1955,
    5060), (-4600, 2116, -4163)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0198 : BasePool := (.leaf ⟨((-6455, -1030, 490), (-530,
    215,
    -6530),
    (1010, -6470, -295)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0199 : BasePool := (.node gPool5p56_pool56_part_0197
    gPool5p56_pool56_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0200 : BasePool := (.leaf ⟨((3305, -2710, 4970), (1010,
    5945, 2570),
    (-5570, -530, 3415)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0201 : BasePool := (.leaf ⟨((1465, 5230, -3670), (-3130,
    -2695, -5090),
    (-5570, 2890, 1895)), 2, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0202 : BasePool := (.node gPool5p56_pool56_part_0200
    gPool5p56_pool56_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0203 : BasePool := (.node gPool5p56_pool56_part_0199
    gPool5p56_pool56_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0204 : BasePool := (.node gPool5p56_pool56_part_0196
    gPool5p56_pool56_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0205 : BasePool := (.leaf ⟨((5013, 3780, -1884),
    (3516, -2115, 5112), (2340, -4920, -3645)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0206 : BasePool := (.leaf ⟨((1721, -6070, 1778),
    (-6278, -1415, 1246), (-770, -2030, -6185)), 1, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0207 : BasePool := (.node gPool5p56_pool56_part_0205
    gPool5p56_pool56_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0208 : BasePool := (.leaf ⟨((889, -5810,
    -2902), (-5902, -1945, 2086), (-2710, 2330, -5495)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0209 : BasePool := (.leaf ⟨((3065, 530, 5770),
    (-1678, 6329, 310), (-5546, -1622, 3095)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0210 : BasePool := (.node gPool5p56_pool56_part_0208
    gPool5p56_pool56_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0211 : BasePool := (.node gPool5p56_pool56_part_0207
    gPool5p56_pool56_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0212 : BasePool := (.leaf ⟨((1769,
    -3170, -5458), (5858, 2935, 194), (2350, -4930, 3625)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0213 : BasePool := (.leaf ⟨((-2473, 5914,
    1370), (4486, 2777, -3890), (-4090, -530, -5095)), 3, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0214 : BasePool := (.node gPool5p56_pool56_part_0212
    gPool5p56_pool56_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0215 : BasePool := (.leaf ⟨((4745,
    4090, -1930), (-4310, 4937, -134), (1370, 1366, 6263)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0216 : BasePool := (.leaf ⟨((-4105, 70,
    5110), (-4886, -1975, -3898), (1498, -6250, 1289)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0217 : BasePool := (.node gPool5p56_pool56_part_0215
    gPool5p56_pool56_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0218 : BasePool := (.node gPool5p56_pool56_part_0214
    gPool5p56_pool56_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0219 : BasePool := (.node gPool5p56_pool56_part_0211
    gPool5p56_pool56_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0220 : BasePool := (.node gPool5p56_pool56_part_0204
    gPool5p56_pool56_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0221 : BasePool := (.leaf ⟨((-6487, 370, -866), (590,
    6295,
    -1730), (734, -1790, -6263)), 4, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0222 : BasePool := (.leaf ⟨((-4087, 4690, -2066), (4270,
    1655, -4690), (-2834, -4270, -4087)), 4, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0223 : BasePool := (.node gPool5p56_pool56_part_0221
    gPool5p56_pool56_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0224 : BasePool := (.leaf ⟨((-1771, 5060, -3772), (-3220,
    2645, 5060), (5428, 3220, 1771)), 1, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0225 : BasePool := (.leaf ⟨((-695, 6250, 1850), (3250,
    1945,
    -5350), (-5650, 350, -3305)), 2, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0226 : BasePool := (.node gPool5p56_pool56_part_0224
    gPool5p56_pool56_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0227 : BasePool := (.node gPool5p56_pool56_part_0223
    gPool5p56_pool56_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0228 : BasePool := (.leaf ⟨((6487, -590, -734), (370,
    6295,
    -1790), (866, 1730, 6263)), 1, 2, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0229 : BasePool := (.leaf ⟨((-3479, -4250, -3578), (1078,
    3625, -5354), (5450, -3430, -1225)), 1, 3, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0230 : BasePool := (.node gPool5p56_pool56_part_0228
    gPool5p56_pool56_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0231 : BasePool := (.leaf ⟨((-5945, -1450, -2350),
    (-2710,
    1993, 5626), (-530, 6074, -2407)), 4, 6,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0232 : BasePool := (.leaf ⟨((-1945, 610, -6230), (350,
    -6503, -746), (-6250, -554, 1897)), 4, 6, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0233 : BasePool := (.node gPool5p56_pool56_part_0231
    gPool5p56_pool56_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0234 : BasePool := (.node gPool5p56_pool56_part_0230
    gPool5p56_pool56_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0235 : BasePool := (.node gPool5p56_pool56_part_0227
    gPool5p56_pool56_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0236 : BasePool := (.leaf ⟨((-5495, -2902, -2086),
    (-2710,
    889, 5902), (-2330, 5810,
    -1945)), 4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0237 : BasePool := (.leaf ⟨((-3625, 194, -5458), (-4930,
    -2935, 3170), (-2350, 5858,
    1769)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0238 : BasePool := (.node gPool5p56_pool56_part_0236
    gPool5p56_pool56_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0239 : BasePool := (.leaf ⟨((-6265, 1778, 746), (-1630,
    -3529, -5278), (-1030,
    -5230, 3815)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0240 : BasePool := (.leaf ⟨((3065, 4934, 3038), (3430,
    1225,
    -5450), (-4670, 4138,
    -2009)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0241 : BasePool := (.node gPool5p56_pool56_part_0239
    gPool5p56_pool56_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0242 : BasePool := (.node gPool5p56_pool56_part_0238
    gPool5p56_pool56_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0243 : BasePool := (.leaf ⟨((-3223, 3850, 4214), (-5530,
    -3305, -1210),
    (1414, -4150, 4873)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0244 : BasePool := (.leaf ⟨((6455, 490, -1030), (1030,
    -5047, 4054), (-490,
    -4154, -5047)), 3, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0245 : BasePool := (.node gPool5p56_pool56_part_0243
    gPool5p56_pool56_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0246 : BasePool := (.leaf ⟨((775, -4954, -4222), (6070,
    -985, 2270),
    (-2350, -4178, 4471)), 4, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0247 : BasePool := (.leaf ⟨((695, -5990, -2570), (-3890,
    -2455, 4670),
    (-5230, 1030, -3815)), 4, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0248 : BasePool := (.node gPool5p56_pool56_part_0246
    gPool5p56_pool56_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0249 : BasePool := (.node gPool5p56_pool56_part_0245
    gPool5p56_pool56_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0250 : BasePool := (.node gPool5p56_pool56_part_0242
    gPool5p56_pool56_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0251 : BasePool := (.node gPool5p56_pool56_part_0235
    gPool5p56_pool56_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0252 : BasePool := (.node gPool5p56_pool56_part_0220
    gPool5p56_pool56_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0253 : BasePool := (.node gPool5p56_pool56_part_0189
    gPool5p56_pool56_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0254 : BasePool := (.node gPool5p56_pool56_part_0126
    gPool5p56_pool56_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0255 : BasePool := (.leaf ⟨((4105, 2030, -4690), (2030,
    4873, 3886), (4690, -3886, 2423)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0256 : BasePool := (.leaf ⟨((1045, 3572, -5396), (-4940,
    3971, 1672), (4180, 3800, 3325)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0257 : BasePool := (.node gPool5p56_pool56_part_0255
    gPool5p56_pool56_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0258 : BasePool := (.leaf ⟨((4579, -2128, 4180), (-3040,
    -5795, 380), (3572, -2204, -5035)), 3, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0259 : BasePool := (.leaf ⟨((-3747, -2304, 4860), (3600,
    -5475, 180), (3996, 2772, 4395)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0260 : BasePool := (.node gPool5p56_pool56_part_0258
    gPool5p56_pool56_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0261 : BasePool := (.node gPool5p56_pool56_part_0257
    gPool5p56_pool56_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0262 : BasePool := (.leaf ⟨((1899, 5868, -2220), (2868,
    1251, 5760), (5580, -2640, -2205)), 0, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0263 : BasePool := (.leaf ⟨((-981, 5460, 3492), (2700,
    3555,
    -4800), (-5892, 720, -2781)), 0, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0264 : BasePool := (.node gPool5p56_pool56_part_0262
    gPool5p56_pool56_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0265 : BasePool := (.leaf ⟨((-981, -5460, -3492), (-2700,
    3555, -4800), (5892, 720, -2781)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0266 : BasePool := (.leaf ⟨((1125, -4800, -4320), (-576,
    4293, -4920), (6432, 1224, 315)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0267 : BasePool := (.node gPool5p56_pool56_part_0265
    gPool5p56_pool56_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0268 : BasePool := (.node gPool5p56_pool56_part_0264
    gPool5p56_pool56_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0269 : BasePool := (.node gPool5p56_pool56_part_0261
    gPool5p56_pool56_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0270 : BasePool := (.leaf ⟨((2205, 6096, -972), (5760,
    -2403, -2004), (-2220, -180, -6165)), 0, 5,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0271 : BasePool := (.leaf ⟨((4515, -4572, 1296), (-1980,
    -3435, -5220), (4320, 3204, -3747)), 0, 6, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0272 : BasePool := (.node gPool5p56_pool56_part_0270
    gPool5p56_pool56_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0273 : BasePool := (.leaf ⟨((675, 2436, -6048), (-6300,
    -1323, -1236), (-1680, 5940, 2205)), 0, 6,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0274 : BasePool := (.leaf ⟨((-4395, 4860, -180), (-3780,
    -3261, 4248), (3060, 2952, 4989)), 0, 6, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0275 : BasePool := (.node gPool5p56_pool56_part_0273
    gPool5p56_pool56_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0276 : BasePool := (.node gPool5p56_pool56_part_0272
    gPool5p56_pool56_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0277 : BasePool := (.leaf ⟨((71, -5122, 4090), (-6050,
    -1625, -1930), (2522, -3754, -4745)),
    2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0278 : BasePool := (.leaf ⟨((3865, 4270, -3130), (5102,
    -4039, 790), (-1414, -2902, -5705)), 2, 1,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0279 : BasePool := (.node gPool5p56_pool56_part_0277
    gPool5p56_pool56_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0280 : BasePool := (.leaf ⟨((-3943, 5126, -1070), (3974,
    2057, -4790), (-3410, -3530, -4345)),
    2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0281 : BasePool := (.leaf ⟨((-3625, 4250, 3430), (-4838,
    -4409, 350), (2534, -2338, 5575)), 2, 1,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0282 : BasePool := (.node gPool5p56_pool56_part_0280
    gPool5p56_pool56_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0283 : BasePool := (.node gPool5p56_pool56_part_0279
    gPool5p56_pool56_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0284 : BasePool := (.node gPool5p56_pool56_part_0276
    gPool5p56_pool56_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0285 : BasePool := (.node gPool5p56_pool56_part_0269
    gPool5p56_pool56_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0286 : BasePool := (.leaf ⟨((3689, -5398, -470), (-5110,
    -3655, 1870),
    (-1802, -686, -6265)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0287 : BasePool := (.leaf ⟨((-1687, 3710, 5134), (-50,
    5305,
    -3850),
    (-6334, -1030, -1337)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0288 : BasePool := (.node gPool5p56_pool56_part_0286
    gPool5p56_pool56_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0289 : BasePool := (.leaf ⟨((-4825, 4430, 250), (1234,
    985,
    6362),
    (4262, 4730, -1559)), 2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0290 : BasePool := (.leaf ⟨((-1609, 6350, 238), (5362,
    1225,
    3566), (3410,
    1070, -5495)), 2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0291 : BasePool := (.node gPool5p56_pool56_part_0289
    gPool5p56_pool56_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0292 : BasePool := (.node gPool5p56_pool56_part_0288
    gPool5p56_pool56_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0293 : BasePool := (.leaf ⟨((1399, 3250, -5518), (6382,
    -1175, 926),
    (-530, -5570, -3415)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0294 : BasePool := (.leaf ⟨((1655, -4270, 4690), (2786,
    -3865, -4502),
    (5698, 3130, 839)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0295 : BasePool := (.node gPool5p56_pool56_part_0293
    gPool5p56_pool56_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0296 : BasePool := (.leaf ⟨((4265, -1030, 4870), (-4906,
    215, 4342),
    (-842, -6470, -631)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0297 : BasePool := (.leaf ⟨((3655, 2170, -4990), (3226,
    -5705, -118),
    (-4382, -2390, -4249)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0298 : BasePool := (.node gPool5p56_pool56_part_0296
    gPool5p56_pool56_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0299 : BasePool := (.node gPool5p56_pool56_part_0295
    gPool5p56_pool56_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0300 : BasePool := (.node gPool5p56_pool56_part_0292
    gPool5p56_pool56_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0301 : BasePool := (.leaf ⟨((-2585, 5770, 1730),
    (-1546, -2455, 5878), (5822, 1910, 2329)), 2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0302 : BasePool := (.leaf ⟨((-3223, -5530, 1414), (3850,
    -3305, -4150), (4214, -1210, 4873)), 2, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0303 : BasePool := (.node gPool5p56_pool56_part_0301
    gPool5p56_pool56_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0304 : BasePool := (.leaf ⟨((-3415, 5570, -530),
    (926, 1175, 6382), (5518, 3250, -1399)), 2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0305 : BasePool := (.leaf ⟨((-4345, 1310, -4730), (-142,
    6281, 1870), (4906, 1342, -4135)), 2, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0306 : BasePool := (.node gPool5p56_pool56_part_0304
    gPool5p56_pool56_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0307 : BasePool := (.node gPool5p56_pool56_part_0303
    gPool5p56_pool56_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0308 : BasePool := (.leaf ⟨((-2263, 6134,
    -470), (2134, 313, -6190), (-5770, -2290, -2105)), 2, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0309 : BasePool := (.leaf ⟨((697, -6146, -2170),
    (-4046, 1303, -4990), (5110, 1870, -3655)), 2, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0310 : BasePool := (.node gPool5p56_pool56_part_0308
    gPool5p56_pool56_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0311 : BasePool := (.leaf ⟨((-3655, 2690,
    -4730), (-4562, 1591, 4430), (2966, 5762, 985)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0312 : BasePool := (.leaf ⟨((-377, -5714, -3190),
    (-6386, -377, 1430), (-1430, 3190, -5545)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0313 : BasePool := (.node gPool5p56_pool56_part_0311
    gPool5p56_pool56_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0314 : BasePool := (.node gPool5p56_pool56_part_0310
    gPool5p56_pool56_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0315 : BasePool := (.node gPool5p56_pool56_part_0307
    gPool5p56_pool56_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0316 : BasePool := (.node gPool5p56_pool56_part_0300
    gPool5p56_pool56_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0317 : BasePool := (.node gPool5p56_pool56_part_0285
    gPool5p56_pool56_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0318 : BasePool := (.leaf ⟨((-1945, -2086, 5902), (-2330,
    -5495, -2710), (5810, -2902, 889)), 2, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0319 : BasePool := (.leaf ⟨((5945, -2710, -530), (1450,
    1993, 6074), (-2350, -5626, 2407)), 2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0320 : BasePool := (.node gPool5p56_pool56_part_0318
    gPool5p56_pool56_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0321 : BasePool := (.leaf ⟨((3065, -4702, -3386), (-5630,
    -1511, -2998), (1370, 4310, -4745)), 2, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0322 : BasePool := (.leaf ⟨((1895, 6110, -1430), (-6110,
    2137, 1034), (1430, 1034, 6313)), 2, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0323 : BasePool := (.node gPool5p56_pool56_part_0321
    gPool5p56_pool56_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0324 : BasePool := (.node gPool5p56_pool56_part_0320
    gPool5p56_pool56_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0325 : BasePool := (.leaf ⟨((5465, -1258, 3394), (2330,
    -3481, -5042), (2770, 5410, -2455)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0326 : BasePool := (.leaf ⟨((6295, -1826, -82), (370,
    985,
    6470), (-1790, -6218, 1049)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0327 : BasePool := (.node gPool5p56_pool56_part_0325
    gPool5p56_pool56_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0328 : BasePool := (.leaf ⟨((695, 2270, -6110), (-3250,
    5447, 1654), (5650, 2854, 1703)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0329 : BasePool := (.leaf ⟨((775, -6266, -1762), (-1430,
    -1895, 6110), (-6350, -338, -1591)), 2, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0330 : BasePool := (.node gPool5p56_pool56_part_0328
    gPool5p56_pool56_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0331 : BasePool := (.node gPool5p56_pool56_part_0327
    gPool5p56_pool56_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0332 : BasePool := (.node gPool5p56_pool56_part_0324
    gPool5p56_pool56_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0333 : BasePool := (.leaf ⟨((-4985, 1654, -3922), (1370,
    -5095, -3890), (-4030, -3778, 3529)), 2,
    6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0334 : BasePool := (.leaf ⟨((-5335, 3806, 142), (1570,
    1975,
    6050), (3470, 4958, -2519)), 2, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0335 : BasePool := (.node gPool5p56_pool56_part_0333
    gPool5p56_pool56_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0336 : BasePool := (.leaf ⟨((217, 6506, -770), (-5594,
    -217,
    -3410), (-3410, 770, 5545)), 3, 1, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0337 : BasePool := (.leaf ⟨((-5767, 3094, -370), (-806,
    -2233, -6110), (-3010, -5330, 2345)), 3, 1, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0338 : BasePool := (.node gPool5p56_pool56_part_0336
    gPool5p56_pool56_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0339 : BasePool := (.node gPool5p56_pool56_part_0335
    gPool5p56_pool56_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0340 : BasePool := (.leaf ⟨((-2087, -6166, -770), (-5866,
    1687, 2390), (-2050, 1450,
    -6055)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0341 : BasePool := (.leaf ⟨((6265, -1630, 1030), (-1778,
    -3529, 5230), (-746, -5278,
    -3815)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0342 : BasePool := (.node gPool5p56_pool56_part_0340
    gPool5p56_pool56_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0343 : BasePool := (.leaf ⟨((-1465, 5230, -3670), (-2578,
    -3929, -4570), (-5846,
    422, 2935)), 3, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0344 : BasePool := (.leaf ⟨((-1721, -6070, -1778),
    (-6278,
    1415, 1246), (-770, 2030,
    -6185)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0345 : BasePool := (.node gPool5p56_pool56_part_0343
    gPool5p56_pool56_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0346 : BasePool := (.node gPool5p56_pool56_part_0342
    gPool5p56_pool56_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0347 : BasePool := (.node gPool5p56_pool56_part_0339
    gPool5p56_pool56_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0348 : BasePool := (.node gPool5p56_pool56_part_0332
    gPool5p56_pool56_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0349 : BasePool := (.leaf ⟨((-185, 4970, 4270), (3766,
    -3415, 4138), (5362, 2570, -2759)), 3, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0350 : BasePool := (.leaf ⟨((-4121, 5090, -278), (-2722,
    -1895,
    5654), (4310, 3670, 3305)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0351 : BasePool := (.node gPool5p56_pool56_part_0349
    gPool5p56_pool56_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0352 : BasePool := (.leaf ⟨((-2953, -4730, 3446), (-1510,
    4345,
    4670), (-5654, 1310, -3047)), 3, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0353 : BasePool := (.leaf ⟨((4103, 5110, 146), (-5110,
    4105,
    -70),
    (-146, -70, 6553)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0354 : BasePool := (.node gPool5p56_pool56_part_0352
    gPool5p56_pool56_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0355 : BasePool := (.node gPool5p56_pool56_part_0351
    gPool5p56_pool56_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0356 : BasePool := (.leaf ⟨((3865, -4930, 1930), (5294,
    3625,
    -1342), (-58, 2350, 6119)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0357 : BasePool := (.leaf ⟨((4265, -2270, 4430), (-4514,
    695, 4702),
    (-2098, -6110, -1111)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0358 : BasePool := (.node gPool5p56_pool56_part_0356
    gPool5p56_pool56_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0359 : BasePool := (.leaf ⟨((-1625, 4550, -4430), (902,
    -4361,
    -4810), (-6286, -1802, 455)), 3, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0360 : BasePool := (.leaf ⟨((5161, -2998, 2710), (4010,
    4345, -2830),
    (-502, 3886, 5255)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0361 : BasePool := (.node gPool5p56_pool56_part_0359
    gPool5p56_pool56_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0362 : BasePool := (.node gPool5p56_pool56_part_0358
    gPool5p56_pool56_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0363 : BasePool := (.node gPool5p56_pool56_part_0355
    gPool5p56_pool56_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0364 : BasePool := (.leaf ⟨((1625, -3050, 5570),
    (6298, 1511, -1010), (-814, 5602, 3305)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0365 : BasePool := (.leaf ⟨((-985, -6470, -370), (6218,
    -1049, 1790), (-1826, -82, 6295)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0366 : BasePool := (.node gPool5p56_pool56_part_0364
    gPool5p56_pool56_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0367 : BasePool := (.leaf ⟨((-3991, 4438, -2710),
    (-1190, -4105, -4970), (-5062, -2534, 3305)), 3, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0368 : BasePool := (.leaf ⟨((-775, -6494, -442),
    (4930, -295, -4310), (4250, -842, 4919)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0369 : BasePool := (.node gPool5p56_pool56_part_0367
    gPool5p56_pool56_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0370 : BasePool := (.node gPool5p56_pool56_part_0366
    gPool5p56_pool56_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0371 : BasePool := (.leaf ⟨((-3305,
    -3274, 4618), (-4730, 4535, -170), (-3110, -3418, -4649)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0372 : BasePool := (.leaf ⟨((-1625,
    -5122, 3754), (6050, -71, 2522), (-1930, 4090, 4745)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0373 : BasePool := (.node gPool5p56_pool56_part_0371
    gPool5p56_pool56_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0374 : BasePool := (.leaf ⟨((695,
    -2570, 5990), (6250, -1447, -1346), (1850, 5854, 2297)), 3, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0375 : BasePool := (.leaf ⟨((425, 6022,
    -2554), (-6250, 1129, 1622), (1930, 2330, 5815)), 3, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0376 : BasePool := (.node gPool5p56_pool56_part_0374
    gPool5p56_pool56_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0377 : BasePool := (.node gPool5p56_pool56_part_0373
    gPool5p56_pool56_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0378 : BasePool := (.node gPool5p56_pool56_part_0370
    gPool5p56_pool56_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0379 : BasePool := (.node gPool5p56_pool56_part_0363
    gPool5p56_pool56_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0380 : BasePool := (.node gPool5p56_pool56_part_0348
    gPool5p56_pool56_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0381 : BasePool := (.node gPool5p56_pool56_part_0317
    gPool5p56_pool56_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0382 : BasePool := (.leaf ⟨((-2105, 5990, 1630), (-4090,
    -2633, 4394), (4670, 394, 4583)),
    3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0383 : BasePool := (.leaf ⟨((-3095, -5626, 1318), (-4870,
    1735, -4030), (3110, -2882, -4999)), 3, 6,
    7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0384 : BasePool := (.node gPool5p56_pool56_part_0382
    gPool5p56_pool56_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0385 : BasePool := (.leaf ⟨((-3625, -194, -5458), (4930,
    -2935, -3170), (-2350, -5858, 1769)), 3,
    6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0386 : BasePool := (.leaf ⟨((-5305, 3850, 50), (-1030,
    -1337, -6334), (-3710, -5134, 1687)), 3, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0387 : BasePool := (.node gPool5p56_pool56_part_0385
    gPool5p56_pool56_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0388 : BasePool := (.node gPool5p56_pool56_part_0384
    gPool5p56_pool56_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0389 : BasePool := (.leaf ⟨((295, 6494, -842), (4930,
    -775,
    -4250), (-4310, -442, -4919)),
    3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0390 : BasePool := (.leaf ⟨((-3165, 3780, -4320), (-5724,
    -1707, 2700), (432, 5076, 4125)), 0, 1,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0391 : BasePool := (.node gPool5p56_pool56_part_0389
    gPool5p56_pool56_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0392 : BasePool := (.leaf ⟨((-3529, -4030, 3778), (-3922,
    4985, 1654), (-3890, -1370, -5095)),
    2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0393 : BasePool := (.leaf ⟨((6265, 154, 1922), (470,
    6215,
    -2030), (-1870, 2078, 5929)), 2, 5, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0394 : BasePool := (.node gPool5p56_pool56_part_0392
    gPool5p56_pool56_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0395 : BasePool := (.node gPool5p56_pool56_part_0391
    gPool5p56_pool56_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0396 : BasePool := (.node gPool5p56_pool56_part_0388
    gPool5p56_pool56_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0397 : BasePool := (.leaf ⟨((-1895, -1870, -5990),
    (-4334,
    -4135, 2662), (-4538,
    4730, -41)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0398 : BasePool := (.leaf ⟨((1655, 4270, -4690), (-2786,
    -3865, -4502), (-5698, 3130,
    839)), 3, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0399 : BasePool := (.node gPool5p56_pool56_part_0397
    gPool5p56_pool56_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0400 : BasePool := (.leaf ⟨((6505, 734, -338), (-530,
    5945,
    2710), (610, -2662,
    5959)), 3, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0401 : BasePool := (.leaf ⟨((-2345, 4382, -4274), (-6110,
    -1399, 1918), (370, 4670, 4585)),
    3, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0402 : BasePool := (.node gPool5p56_pool56_part_0400
    gPool5p56_pool56_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0403 : BasePool := (.node gPool5p56_pool56_part_0399
    gPool5p56_pool56_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0404 : BasePool := (.leaf ⟨((-747, -1980, 6204), (-6204,
    2115, -72), (-1980,
    -5880, -2115)), 0, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0405 : BasePool := (.leaf ⟨((-295, 6530, 490), (-4690,
    -553,
    4546), (4570, -146,
    4697)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0406 : BasePool := (.node gPool5p56_pool56_part_0404
    gPool5p56_pool56_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0407 : BasePool := (.leaf ⟨((1125, 4800, 4320), (576,
    4293,
    -4920), (-6432, 1224,
    315)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0408 : BasePool := (.leaf ⟨((-4293, -4800, -1224), (-576,
    -1125, 6432), (-4920, 4320, 315)),
    0, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0409 : BasePool := (.node gPool5p56_pool56_part_0407
    gPool5p56_pool56_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0410 : BasePool := (.node gPool5p56_pool56_part_0406
    gPool5p56_pool56_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0411 : BasePool := (.node gPool5p56_pool56_part_0403
    gPool5p56_pool56_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0412 : BasePool := (.node gPool5p56_pool56_part_0396
    gPool5p56_pool56_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0413 : BasePool := (.leaf ⟨((2085, -4536, -4248), (1080,
    4677,
    -4464), (6120, 720, 2235)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0414 : BasePool := (.leaf ⟨((905, 5090, 4030), (-3022,
    -3271, 4810),
    (5746, -2522, 1895)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0415 : BasePool := (.node gPool5p56_pool56_part_0413
    gPool5p56_pool56_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0416 : BasePool := (.leaf ⟨((-5465, -2330, -2770), (2906,
    -5815,
    -842), (-2158, -1930, 5881)), 2, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0417 : BasePool := (.leaf ⟨((1367, -6406, 250), (-106,
    233,
    6550),
    (-6410, -1370, -55)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0418 : BasePool := (.node gPool5p56_pool56_part_0416
    gPool5p56_pool56_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0419 : BasePool := (.node gPool5p56_pool56_part_0415
    gPool5p56_pool56_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0420 : BasePool := (.leaf ⟨((-3095, 5410, 2030), (-4802,
    -3689, 2510), (3214, -302, 5705)), 2, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0421 : BasePool := (.leaf ⟨((55, 5090, -4130), (-4942,
    -2681,
    -3370), (-4306, 3142, 3815)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0422 : BasePool := (.node gPool5p56_pool56_part_0420
    gPool5p56_pool56_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0423 : BasePool := (.leaf ⟨((-4375, 4150, 2570), (4298,
    1639,
    4670), (2314, 4802, -3815)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0424 : BasePool := (.leaf ⟨((-1591, -6110, -1762), (338,
    -1895, 6266),
    (-6350, 1430, 775)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0425 : BasePool := (.node gPool5p56_pool56_part_0423
    gPool5p56_pool56_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0426 : BasePool := (.node gPool5p56_pool56_part_0422
    gPool5p56_pool56_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0427 : BasePool := (.node gPool5p56_pool56_part_0419
    gPool5p56_pool56_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0428 : BasePool := (.leaf ⟨((-1175, -4550, -4570),
    (-5942, 2569, -1030), (2506, 3958, -4585)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0429 : BasePool := (.leaf ⟨((3143, 3850, 4274),
    (-2710, -3305, 4970), (5074, -4150, 7)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0430 : BasePool := (.node gPool5p56_pool56_part_0428
    gPool5p56_pool56_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0431 : BasePool := (.leaf ⟨((-2057, 5230, 3374),
    (-5950, -2695, 550), (1826, -2890, 5593)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0432 : BasePool := (.leaf ⟨((-5545, 1430, 3190), (-2266,
    -6025, -1238), (2662, -2150, 5591)), 2, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0433 : BasePool := (.node gPool5p56_pool56_part_0431
    gPool5p56_pool56_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0434 : BasePool := (.node gPool5p56_pool56_part_0430
    gPool5p56_pool56_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0435 : BasePool := (.leaf ⟨((855, 114, 6498),
    (1710, -6327, -114), (6270, 1710, -855)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0436 : BasePool := (.leaf ⟨((4515, 4572, -1296), (1980,
    -3435, -5220), (-4320, 3204, -3747)), 0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0437 : BasePool := (.node gPool5p56_pool56_part_0435
    gPool5p56_pool56_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0438 : BasePool := (.leaf ⟨((-4395, 3780, 3060),
    (4860, 3261, 2952), (180, 4248, -4989)), 0, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0439 : BasePool := (.leaf ⟨((-2105, 6190, 470), (5990,
    1895, 1870), (1630, 1030, -6265)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0440 : BasePool := (.node gPool5p56_pool56_part_0438
    gPool5p56_pool56_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0441 : BasePool := (.node gPool5p56_pool56_part_0437
    gPool5p56_pool56_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0442 : BasePool := (.node gPool5p56_pool56_part_0434
    gPool5p56_pool56_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0443 : BasePool := (.node gPool5p56_pool56_part_0427
    gPool5p56_pool56_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0444 : BasePool := (.node gPool5p56_pool56_part_0412
    gPool5p56_pool56_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0445 : BasePool := (.leaf ⟨((1125, -4320, -4800), (6432,
    315, 1224), (-576, -4920, 4293)), 0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0446 : BasePool := (.leaf ⟨((675,
    -2436, 6048), (6300, -1323, -1236), (1680, 5940, 2205)), 0, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0447 : BasePool := (.node gPool5p56_pool56_part_0445
    gPool5p56_pool56_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0448 : BasePool := (.leaf ⟨((-1591, 6110, 1762), (-338,
    -1895, 6266), (6350, 1430, 775)), 2, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0449 : BasePool := (.leaf ⟨((-905,
    4030, 5090), (5746, -1895, 2522), (3022, 4810, -3271)), 2, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0450 : BasePool := (.node gPool5p56_pool56_part_0448
    gPool5p56_pool56_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0451 : BasePool := (.node gPool5p56_pool56_part_0447
    gPool5p56_pool56_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0452 : BasePool := (.leaf ⟨((3143, -3850, -4274), (2710,
    -3305, 4970), (-5074, -4150, 7)), 2, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0453 : BasePool := (.leaf ⟨((455,
    -6430, -1190), (-526, -1225, 6418), (-6518, -350, -601)), 2, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0454 : BasePool := (.node gPool5p56_pool56_part_0452
    gPool5p56_pool56_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0455 : BasePool := (.leaf ⟨((-2953, 4730, -3446), (1510,
    4345, 4670), (5654, 1310, -3047)), 2, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0456 : BasePool := (.leaf ⟨((3479, 5450, 1078), (3578,
    -1225, -5354), (-4250, 3430, -3625)), 2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0457 : BasePool := (.node gPool5p56_pool56_part_0455
    gPool5p56_pool56_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0458 : BasePool := (.node gPool5p56_pool56_part_0454
    gPool5p56_pool56_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0459 : BasePool := (.node gPool5p56_pool56_part_0451
    gPool5p56_pool56_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0460 : BasePool := (.leaf ⟨((-679, -6230, 1922), (-1478,
    -1735, -6146), (6350, -1070, -1225)), 3,
    3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0461 : BasePool := (.leaf ⟨((5945, 2710, 530), (-1450,
    1993,
    6074), (2350, -5626, 2407)), 3, 5, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0462 : BasePool := (.node gPool5p56_pool56_part_0460
    gPool5p56_pool56_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0463 : BasePool := (.leaf ⟨((5095, 3590, -2030), (3430,
    -1897, 5254), (2290, -5146, -3353)), 3, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0464 : BasePool := (.leaf ⟨((3305, 1210, -5530), (4150,
    -4873, 1414), (-3850, -4214, -3223)), 3, 6, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0465 : BasePool := (.node gPool5p56_pool56_part_0463
    gPool5p56_pool56_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0466 : BasePool := (.node gPool5p56_pool56_part_0462
    gPool5p56_pool56_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0467 : BasePool := (.leaf ⟨((5335, 3614, -1202), (-3470,
    5465, 1030), (1570, -202, 6361)),
    3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0468 : BasePool := (.leaf ⟨((1415, -6278, -1246), (6070,
    1721, -1778), (2030, -770, 6185)), 3, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0469 : BasePool := (.node gPool5p56_pool56_part_0467
    gPool5p56_pool56_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0470 : BasePool := (.leaf ⟨((-5705, -790, 3130), (-2170,
    -3767, -4906), (2390, -5306, 3017)), 3,
    5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0471 : BasePool := (.leaf ⟨((855, -114, -6498), (-1710,
    -6327, -114), (-6270, 1710, -855)), 0, 6, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0472 : BasePool := (.node gPool5p56_pool56_part_0470
    gPool5p56_pool56_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0473 : BasePool := (.node gPool5p56_pool56_part_0469
    gPool5p56_pool56_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0474 : BasePool := (.node gPool5p56_pool56_part_0466
    gPool5p56_pool56_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0475 : BasePool := (.node gPool5p56_pool56_part_0459
    gPool5p56_pool56_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0476 : BasePool := (.leaf ⟨((-3625, 194, 5458), (-4930,
    -2935, -3170), (2350,
    -5858, 1769)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0477 : BasePool := (.leaf ⟨((-4395, -3780, -3060),
    (-4860,
    3261, 2952), (-180, 4248,
    -4989)), 0, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0478 : BasePool := (.node gPool5p56_pool56_part_0476
    gPool5p56_pool56_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0479 : BasePool := (.leaf ⟨((-2393, -5150, -3274), (590,
    3305, -5630), (6074,
    -2350, -743)), 2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0480 : BasePool := (.leaf ⟨((425, -6022, 2554), (6250,
    1129,
    1622), (-1930, 2330,
    5815)), 2, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0481 : BasePool := (.node gPool5p56_pool56_part_0479
    gPool5p56_pool56_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0482 : BasePool := (.node gPool5p56_pool56_part_0478
    gPool5p56_pool56_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0483 : BasePool := (.leaf ⟨((295, -6494, 842), (-4930,
    -775,
    -4250),
    (4310, -442, -4919)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0484 : BasePool := (.leaf ⟨((-4825, -4430, -250), (-1234,
    985, 6362), (-4262,
    4730, -1559)), 3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0485 : BasePool := (.node gPool5p56_pool56_part_0483
    gPool5p56_pool56_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0486 : BasePool := (.leaf ⟨((775, 6266, 1762), (1430,
    -1895,
    6110), (6350,
    -338, -1591)), 3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0487 : BasePool := (.leaf ⟨((4131, 4800, -1692), (-5040,
    3555, -2220), (-708, 2700,
    5931)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0488 : BasePool := (.node gPool5p56_pool56_part_0486
    gPool5p56_pool56_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0489 : BasePool := (.node gPool5p56_pool56_part_0485
    gPool5p56_pool56_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0490 : BasePool := (.node gPool5p56_pool56_part_0482
    gPool5p56_pool56_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0491 : BasePool := (.leaf ⟨((4131, -4800, 1692), (5040,
    3555,
    -2220), (708, 2700, 5931)), 0, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0492 : BasePool := (.leaf ⟨((4635, 1248, -4464), (4320,
    1125, 4800),
    (1680, -6336, -27)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0493 : BasePool := (.node gPool5p56_pool56_part_0491
    gPool5p56_pool56_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0494 : BasePool := (.leaf ⟨((-4121, -5090, 278), (2722,
    -1895, 5654),
    (-4310, 3670, 3305)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0495 : BasePool := (.leaf ⟨((4615, 4402, 1514), (-4030,
    2711, 4402), (2330,
    -4030, 4615)), 2, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0496 : BasePool := (.node gPool5p56_pool56_part_0494
    gPool5p56_pool56_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0497 : BasePool := (.node gPool5p56_pool56_part_0493
    gPool5p56_pool56_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0498 : BasePool := (.leaf ⟨((-3415, -3766, 4138), (-4970,
    -185,
    -4270), (2570, -5362, -2759)), 2, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0499 : BasePool := (.leaf ⟨((-1625, 5570, -3050), (-6274,
    -1895,
    -118), (-982, 2890, 5801)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0500 : BasePool := (.node gPool5p56_pool56_part_0498
    gPool5p56_pool56_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0501 : BasePool := (.leaf ⟨((-4615, -1826, -4282), (4430,
    -3575, -3250), (-1430, -5182, 3751)), 3, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0502 : BasePool := (.leaf ⟨((4615, -4402, -1514), (4030,
    2711, 4402), (-2330, -4030, 4615)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0503 : BasePool := (.node gPool5p56_pool56_part_0501
    gPool5p56_pool56_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0504 : BasePool := (.node gPool5p56_pool56_part_0500
    gPool5p56_pool56_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0505 : BasePool := (.node gPool5p56_pool56_part_0497
    gPool5p56_pool56_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0506 : BasePool := (.node gPool5p56_pool56_part_0490
    gPool5p56_pool56_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0507 : BasePool := (.node gPool5p56_pool56_part_0475
    gPool5p56_pool56_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0508 : BasePool := (.node gPool5p56_pool56_part_0444
    gPool5p56_pool56_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0509 : BasePool := (.node gPool5p56_pool56_part_0381
    gPool5p56_pool56_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56_part_0510 : BasePool := (.node gPool5p56_pool56_part_0254
    gPool5p56_pool56_part_0509)

/-- Generated certificate root. -/
noncomputable def pool56 : BasePool := gPool5p56_pool56_part_0510

theorem pool56_ok : poolValid 19 23 dirs19 dirs23 pool56 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
