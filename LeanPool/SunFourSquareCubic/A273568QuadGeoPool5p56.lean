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
noncomputable abbrev gPool5p56_pool56Part0000 : BasePool := (.leaf ⟨((5207, -3526, -1850), (-3974,
    -4793, -2050), (-250, 2750, -5945)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0001 : BasePool := (.leaf ⟨((4345, -3410, 3530), (-1070,
    3943, 5126), (-4790, -3974, 2057)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0002 : BasePool := (.node gPool5p56_pool56Part0000
    gPool5p56_pool56Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0003 : BasePool := (.leaf ⟨((-3065, -5770, -530), (58,
    569, -6530), (5794, -3058, -215)), 3, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0004 : BasePool := (.leaf ⟨((-5417, 1190, -3494), (-2710,
    -5495,
    2330), (-2506, 3370, 5033)), 3, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0005 : BasePool := (.node gPool5p56_pool56Part0003
    gPool5p56_pool56Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0006 : BasePool := (.node gPool5p56_pool56Part0002
    gPool5p56_pool56Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0007 : BasePool := (.leaf ⟨((-1559, 6362, -250),
    (-4730, -985, 4430), (4262, 1234, 4825)), 4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0008 : BasePool := (.leaf ⟨((1975, 3898, 4886), (-6250,
    1289, 1498), (-70, -5110, 4105)), 2, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0009 : BasePool := (.node gPool5p56_pool56Part0007
    gPool5p56_pool56Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0010 : BasePool := (.leaf ⟨((4087, 2834, 4270), (2066,
    4087, -4690), (-4690, 4270, 1655)), 3, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0011 : BasePool := (.leaf ⟨((5417, 3670, 394), (-1850,
    3305,
    -5350), (-3194, 4310, 3767)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0012 : BasePool := (.node gPool5p56_pool56Part0010
    gPool5p56_pool56Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0013 : BasePool := (.node gPool5p56_pool56Part0009
    gPool5p56_pool56Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0014 : BasePool := (.node gPool5p56_pool56Part0006
    gPool5p56_pool56Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0015 : BasePool := (.leaf ⟨((5159, -2390,
    -3262), (-1562, -6055, 1966), (-3730, -770, -5335)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0016 : BasePool := (.leaf ⟨((3843, 1560,
    5076), (4824, -3645, -2532), (2220, 5220, -3285)), 0, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0017 : BasePool := (.node gPool5p56_pool56Part0015
    gPool5p56_pool56Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0018 : BasePool := (.leaf ⟨((-3383,
    310, -5606), (-4870, 3095, 3110), (2794, 5770, -1367)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0019 : BasePool := (.leaf ⟨((3095, -5770,
    -310), (-5546, -3065, 1678), (-1622, -530, -6329)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0020 : BasePool := (.node gPool5p56_pool56Part0018
    gPool5p56_pool56Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0021 : BasePool := (.node gPool5p56_pool56Part0017
    gPool5p56_pool56Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0022 : BasePool := (.leaf ⟨((455, 4430, 4810), (-6286,
    1625,
    -902), (-1802, -4550, 4361)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0023 : BasePool := (.leaf ⟨((679,
    -6430, 1078), (-622, 1015, 6446), (-6490, -770, -505)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0024 : BasePool := (.node gPool5p56_pool56Part0022
    gPool5p56_pool56Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0025 : BasePool := (.leaf ⟨((-2359,
    5762, 2050), (3710, 3095, -4430), (-4862, -434, -4375)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0026 : BasePool := (.leaf ⟨((2183, 4870,
    3806), (-3190, 4345, -3730), (-5294, -610, 3817)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0027 : BasePool := (.node gPool5p56_pool56Part0025
    gPool5p56_pool56Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0028 : BasePool := (.node gPool5p56_pool56Part0024
    gPool5p56_pool56Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0029 : BasePool := (.node gPool5p56_pool56Part0021
    gPool5p56_pool56Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0030 : BasePool := (.node gPool5p56_pool56Part0014
    gPool5p56_pool56Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0031 : BasePool := (.leaf ⟨((-985, 5830, -2830), (6442,
    569,
    -1070), (-706, -2942, -5815)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0032 : BasePool := (.leaf ⟨((253, -5704, -3220), (6440,
    805,
    -920), (1196, -3128, 5635)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0033 : BasePool := (.node gPool5p56_pool56Part0031
    gPool5p56_pool56Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0034 : BasePool := (.leaf ⟨((-5465, 2770, -2330), (3394,
    2455, -5042), (-1258, -5410, -3481)), 1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0035 : BasePool := (.leaf ⟨((3767, 3890, 3694), (-2770,
    -2455, 5410), (4594, -4670, 233)), 2, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0036 : BasePool := (.node gPool5p56_pool56Part0034
    gPool5p56_pool56Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0037 : BasePool := (.node gPool5p56_pool56Part0033
    gPool5p56_pool56Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0038 : BasePool := (.leaf ⟨((475, -6232, -1976), (-3800,
    1349, -5168), (5320, 1520, -3515)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0039 : BasePool := (.leaf ⟨((5795, -2812, -1216), (-2660,
    -5909, 988), (-1520, -380, -6365)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0040 : BasePool := (.node gPool5p56_pool56Part0038
    gPool5p56_pool56Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0041 : BasePool := (.leaf ⟨((3747, -3600, -3996), (-2304,
    -5475, 2772), (-4860, -180, -4395)), 0, 3, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0042 : BasePool := (.leaf ⟨((3285, -5508, 1356), (1020,
    2115, 6120), (-5580, -2856, 1917)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0043 : BasePool := (.node gPool5p56_pool56Part0041
    gPool5p56_pool56Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0044 : BasePool := (.node gPool5p56_pool56Part0040
    gPool5p56_pool56Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0045 : BasePool := (.node gPool5p56_pool56Part0037
    gPool5p56_pool56Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0046 : BasePool := (.leaf ⟨((675, 5124, 4032), (-6300,
    1557,
    -924), (-1680, -3780, 5085)),
    0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0047 : BasePool := (.leaf ⟨((5305, -1030, -3710), (2270,
    -4265, 4430), (-3110, -4870, -3095)), 3,
    0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0048 : BasePool := (.node gPool5p56_pool56Part0046
    gPool5p56_pool56Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0049 : BasePool := (.leaf ⟨((-387, -6540, -216), (-6516,
    405, -588), (600, 180, -6525)), 0, 2,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0050 : BasePool := (.leaf ⟨((-4131, -2592, -4380), (3408,
    2781, -4860), (3780, -5340, -405)), 0, 4, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0051 : BasePool := (.node gPool5p56_pool56Part0049
    gPool5p56_pool56Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0052 : BasePool := (.node gPool5p56_pool56Part0048
    gPool5p56_pool56Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0053 : BasePool := (.leaf ⟨((405, -6540, 180), (-6516,
    -387,
    600), (-588, -216, -6525)), 0,
    4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0054 : BasePool := (.leaf ⟨((189, -5352, -3780), (6552,
    189,
    60), (60, -3780, 5355)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0055 : BasePool := (.node gPool5p56_pool56Part0053
    gPool5p56_pool56Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0056 : BasePool := (.leaf ⟨((4635, -3936, -2448), (-4320,
    -4923, -264), (-1680, 1800, -6075)), 0, 5, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0057 : BasePool := (.leaf ⟨((4151, -3490, -3682), (1982,
    5495, -2974), (4670, 770, 4535)), 1, 2, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0058 : BasePool := (.node gPool5p56_pool56Part0056
    gPool5p56_pool56Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0059 : BasePool := (.node gPool5p56_pool56Part0055
    gPool5p56_pool56Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0060 : BasePool := (.node gPool5p56_pool56Part0052
    gPool5p56_pool56Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0061 : BasePool := (.node gPool5p56_pool56Part0045
    gPool5p56_pool56Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0062 : BasePool := (.node gPool5p56_pool56Part0030
    gPool5p56_pool56Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0063 : BasePool := (.leaf ⟨((-3929, -5210, 622), (-1622,
    1945,
    6046), (-4990, 3470, -2455)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0064 : BasePool := (.leaf ⟨((-3577, 5450, 686), (3130,
    2695,
    -5090),
    (-4514, -2450, -4073)), 1, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0065 : BasePool := (.node gPool5p56_pool56Part0063
    gPool5p56_pool56Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0066 : BasePool := (.leaf ⟨((5447, -3346, -1450), (-3646,
    -5047,
    -2050), (-70, 2510, -6055)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0067 : BasePool := (.leaf ⟨((-1049, -6218, -1790),
    (-6470,
    985, 370),
    (-82, 1826, -6295)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0068 : BasePool := (.node gPool5p56_pool56Part0066
    gPool5p56_pool56Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0069 : BasePool := (.node gPool5p56_pool56Part0065
    gPool5p56_pool56Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0070 : BasePool := (.leaf ⟨((1751, -4618, 4310), (-4790,
    1945,
    4030), (-4118, -4226, -2855)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0071 : BasePool := (.leaf ⟨((1625, 4550, 4430), (-5782,
    2951, -910),
    (-2626, -3682, 4745)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0072 : BasePool := (.node gPool5p56_pool56Part0070
    gPool5p56_pool56Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0073 : BasePool := (.leaf ⟨((-6439, 1202, -250), (1010,
    5945, 2570),
    (698, 2486, -6025)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0074 : BasePool := (.leaf ⟨((-6055, 2198, 1214), (-1910,
    -6089, 1498), (1630,
    1030, 6265)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0075 : BasePool := (.node gPool5p56_pool56Part0073
    gPool5p56_pool56Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0076 : BasePool := (.node gPool5p56_pool56Part0072
    gPool5p56_pool56Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0077 : BasePool := (.node gPool5p56_pool56Part0069
    gPool5p56_pool56Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0078 : BasePool := (.leaf ⟨((4105, -4130, 3010), (-4130,
    -407, 5074), (-3010, -5074, -2857)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0079 : BasePool := (.leaf ⟨((-2855, 5866, -638), (5830,
    2695,
    -1310), (-910, -1138, -6391)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0080 : BasePool := (.node gPool5p56_pool56Part0078
    gPool5p56_pool56Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0081 : BasePool := (.leaf ⟨((5575, -2954, -1778), (3430,
    5095, 2290), (350, -2878, 5879)), 1, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0082 : BasePool := (.leaf ⟨((5063, -3670, 1966), (1030,
    -1895,
    -6190), (4034, 5090, -887)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0083 : BasePool := (.node gPool5p56_pool56Part0081
    gPool5p56_pool56Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0084 : BasePool := (.node gPool5p56_pool56Part0080
    gPool5p56_pool56Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0085 : BasePool := (.leaf ⟨((3943, -4310, -2974),
    (5210, 2855, 2770), (-526, -4030, 5143)), 2, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0086 : BasePool := (.leaf ⟨((-4681, 530, 4558), (-4558,
    215, -4706), (-530, -6530, 215)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0087 : BasePool := (.node gPool5p56_pool56Part0085
    gPool5p56_pool56Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0088 : BasePool := (.leaf ⟨((5209, -2570, 3038), (3962,
    3815, -3566), (-370, 4670, 4585)), 2, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0089 : BasePool := (.leaf ⟨((1433, 3506, 5350), (4306,
    -4583,
    1850), (4730, 3110, -3305)), 2, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0090 : BasePool := (.node gPool5p56_pool56Part0088
    gPool5p56_pool56Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0091 : BasePool := (.node gPool5p56_pool56Part0087
    gPool5p56_pool56Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0092 : BasePool := (.node gPool5p56_pool56Part0084
    gPool5p56_pool56Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0093 : BasePool := (.node gPool5p56_pool56Part0077
    gPool5p56_pool56Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0094 : BasePool := (.leaf ⟨((2183,
    3806, 4870), (-5294, 3817, -610), (-3190, -3730, 4345)), 2, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0095 : BasePool := (.leaf ⟨((1015, 5530,
    -3370), (-3242, -2519, -5110), (-5606, 2458, 2345)), 2, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0096 : BasePool := (.node gPool5p56_pool56Part0094
    gPool5p56_pool56Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0097 : BasePool := (.leaf ⟨((505,
    -6446, -1078), (-770, 1015, -6430), (6490, 622, -679)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0098 : BasePool := (.leaf ⟨((-2665, -4594,
    -3842), (-4030, -1735, 4870), (-4430, 4342, -2119)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0099 : BasePool := (.node gPool5p56_pool56Part0097
    gPool5p56_pool56Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0100 : BasePool := (.node gPool5p56_pool56Part0096
    gPool5p56_pool56Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0101 : BasePool := (.leaf ⟨((-4105, 4886, 1498), (70,
    1975,
    -6250), (-5110, -3898, -1289)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0102 : BasePool := (.leaf ⟨((-2455, 4418, 4174), (3890,
    4601, -2582), (-4670, 1510, -4345)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0103 : BasePool := (.node gPool5p56_pool56Part0101
    gPool5p56_pool56Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0104 : BasePool := (.leaf ⟨((-3481, 5410, -1258), (-5042,
    -2455, 3394), (2330, 2770, 5465)), 3, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0105 : BasePool := (.leaf ⟨((-121, -6350, 1622), (5522,
    775,
    3446), (-3530, 1430, 5335)), 3, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0106 : BasePool := (.node gPool5p56_pool56Part0104
    gPool5p56_pool56Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0107 : BasePool := (.node gPool5p56_pool56Part0103
    gPool5p56_pool56Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0108 : BasePool := (.node gPool5p56_pool56Part0100
    gPool5p56_pool56Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0109 : BasePool := (.leaf ⟨((233, 6550, -106), (1370, 55,
    6410), (6406, -250, -1367)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0110 : BasePool := (.leaf ⟨((-2455, -3470, -4990), (6046,
    -1945, -1622), (-622, -5210, 3929)), 3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0111 : BasePool := (.node gPool5p56_pool56Part0109
    gPool5p56_pool56Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0112 : BasePool := (.leaf ⟨((4151, 4150, 2918), (1018,
    -4375, 4774), (4970, -2570, -3415)), 3, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0113 : BasePool := (.leaf ⟨((-5161, 4030, 302), (2402,
    2665,
    5486), (3250, 4430, -3575)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0114 : BasePool := (.node gPool5p56_pool56Part0112
    gPool5p56_pool56Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0115 : BasePool := (.node gPool5p56_pool56Part0111
    gPool5p56_pool56Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0116 : BasePool := (.leaf ⟨((-919, 2050, 6158), (-1342,
    6025, -2206), (-6350, -1570, -425)), 3, 2, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0117 : BasePool := (.leaf ⟨((-2281, -6110, -658), (-658,
    -455, 6506), (-6110, 2330, -455)), 3, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0118 : BasePool := (.node gPool5p56_pool56Part0116
    gPool5p56_pool56Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0119 : BasePool := (.leaf ⟨((4999, -4090, -1118), (4118,
    5095, -226), (1010, -530, 6455)), 3, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0120 : BasePool := (.leaf ⟨((-3065, -5770, -530), (5546,
    -3095, 1622), (-1678, 310, 6329)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0121 : BasePool := (.node gPool5p56_pool56Part0119
    gPool5p56_pool56Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0122 : BasePool := (.node gPool5p56_pool56Part0118
    gPool5p56_pool56Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0123 : BasePool := (.node gPool5p56_pool56Part0115
    gPool5p56_pool56Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0124 : BasePool := (.node gPool5p56_pool56Part0108
    gPool5p56_pool56Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0125 : BasePool := (.node gPool5p56_pool56Part0093
    gPool5p56_pool56Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0126 : BasePool := (.node gPool5p56_pool56Part0062
    gPool5p56_pool56Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0127 : BasePool := (.leaf ⟨((295, 6530, 490), (-3074,
    -295,
    5782),
    (5782, -490, 3049)), 3, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0128 : BasePool := (.leaf ⟨((-4793, -3526, -2750), (3974,
    -5207, -250),
    (-2050, -1850, 5945)), 3, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0129 : BasePool := (.node gPool5p56_pool56Part0127
    gPool5p56_pool56Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0130 : BasePool := (.leaf ⟨((-2473, 3214, 5150), (-2414,
    -5623,
    2350), (5570, -1010, 3305)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0131 : BasePool := (.leaf ⟨((-185, 6230, -2030), (6538,
    41,
    -470),
    (-434, -2038, -6215)), 3, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0132 : BasePool := (.node gPool5p56_pool56Part0130
    gPool5p56_pool56Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0133 : BasePool := (.node gPool5p56_pool56Part0129
    gPool5p56_pool56Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0134 : BasePool := (.leaf ⟨((-1225, -2954, -5722),
    (-6070,
    -1415, 2030), (-2150, 5678, -2471)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0135 : BasePool := (.leaf ⟨((-4345, 4174, 2582), (4670,
    2455,
    3890), (1510, 4418, -4601)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0136 : BasePool := (.node gPool5p56_pool56Part0134
    gPool5p56_pool56Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0137 : BasePool := (.leaf ⟨((-3415, 4138, -3766), (2570,
    -2759,
    -5362), (-4970, -4270, -185)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0138 : BasePool := (.leaf ⟨((-905, -4030, -5090), (4510,
    -4087,
    2434), (-4670, -3166, 3337)), 3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0139 : BasePool := (.node gPool5p56_pool56Part0137
    gPool5p56_pool56Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0140 : BasePool := (.node gPool5p56_pool56Part0136
    gPool5p56_pool56Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0141 : BasePool := (.node gPool5p56_pool56Part0133
    gPool5p56_pool56Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0142 : BasePool := (.leaf ⟨((-2105, 5234,
    -3338), (1630, -2935, -5630), (-5990, -2638, -359)), 3, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0143 : BasePool := (.leaf ⟨((4615, -3802,
    2686), (2330, 5161, 3302), (-4030, -1370, 4985)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0144 : BasePool := (.node gPool5p56_pool56Part0142
    gPool5p56_pool56Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0145 : BasePool := (.leaf ⟨((-1415, 5678,
    -2954), (2030, -2471, -5722), (-6070, -2150, -1225)), 3, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0146 : BasePool := (.leaf ⟨((1625, 6286, 902),
    (-4430, 455, 4810), (4550, -1802, 4361)), 3, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0147 : BasePool := (.node gPool5p56_pool56Part0145
    gPool5p56_pool56Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0148 : BasePool := (.node gPool5p56_pool56Part0144
    gPool5p56_pool56Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0149 : BasePool := (.leaf ⟨((185, 1414,
    6398), (-6230, -1945, 610), (2030, -6098, 1289)), 3, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0150 : BasePool := (.leaf ⟨((3655, -5398, -686),
    (5110, 3689, -1802), (1870, 470, 6265)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0151 : BasePool := (.node gPool5p56_pool56Part0149
    gPool5p56_pool56Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0152 : BasePool := (.leaf ⟨((4345, -4570, -1790),
    (4010, 1927, 4814), (-2830, -4286, 4073)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0153 : BasePool := (.leaf ⟨((985, -4954, -4178), (-6070,
    775, -2350), (2270, 4222, -4471)), 3, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0154 : BasePool := (.node gPool5p56_pool56Part0152
    gPool5p56_pool56Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0155 : BasePool := (.node gPool5p56_pool56Part0151
    gPool5p56_pool56Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0156 : BasePool := (.node gPool5p56_pool56Part0148
    gPool5p56_pool56Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0157 : BasePool := (.node gPool5p56_pool56Part0141
    gPool5p56_pool56Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0158 : BasePool := (.leaf ⟨((-4583, 4670, -394), (1630,
    2105, 5990), (4394, 4090, -2633)), 4, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0159 : BasePool := (.leaf ⟨((-295,
    -6470, -1010), (-3526, -695, 5482), (-5518, 790, -3449)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0160 : BasePool := (.node gPool5p56_pool56Part0158
    gPool5p56_pool56Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0161 : BasePool := (.leaf ⟨((2633, -5990, 394), (4090,
    2105,
    4670), (-4394, -1630, 4583)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0162 : BasePool := (.leaf ⟨((1177,
    -5950, 2486), (1310, 2695, 5830), (-6314, -550, 1673)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0163 : BasePool := (.node gPool5p56_pool56Part0161
    gPool5p56_pool56Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0164 : BasePool := (.node gPool5p56_pool56Part0160
    gPool5p56_pool56Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0165 : BasePool := (.leaf ⟨((-5095, 3430, 2290), (-2954,
    -5575, 1778), (2878, 350, 5879)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0166 : BasePool := (.leaf ⟨((-4585, -4670, 370), (3566,
    -3815, -3962), (3038, -2570, 5209)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0167 : BasePool := (.node gPool5p56_pool56Part0165
    gPool5p56_pool56Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0168 : BasePool := (.leaf ⟨((-569, -5770, -3058), (58,
    3065,
    -5794), (6530, -530, -215)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0169 : BasePool := (.leaf ⟨((-5993, 2330, 1274), (-1190,
    455, -6430), (-2374, -6110, 7)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0170 : BasePool := (.node gPool5p56_pool56Part0168
    gPool5p56_pool56Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0171 : BasePool := (.node gPool5p56_pool56Part0167
    gPool5p56_pool56Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0172 : BasePool := (.node gPool5p56_pool56Part0164
    gPool5p56_pool56Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0173 : BasePool := (.leaf ⟨((-5305, 1402, 3586), (-3110,
    2039, -5398), (-2270, -6070, -985)), 4, 5,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0174 : BasePool := (.leaf ⟨((905, 4510, -4670), (-4030,
    4087, 3166), (5090, 2434, 3337)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0175 : BasePool := (.node gPool5p56_pool56Part0173
    gPool5p56_pool56Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0176 : BasePool := (.leaf ⟨((1945, 6230, -610), (-6250,
    1897, -554), (-350, 746, 6503)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0177 : BasePool := (.leaf ⟨((-2935, -5858, -194), (-3170,
    1769, -5458), (4930, -2350, -3625)), 4, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0178 : BasePool := (.node gPool5p56_pool56Part0176
    gPool5p56_pool56Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0179 : BasePool := (.node gPool5p56_pool56Part0175
    gPool5p56_pool56Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0180 : BasePool := (.leaf ⟨((2585, -1730, -5770), (4730,
    -3305, 3110), (-3730, -5390, -55)), 3, 0,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0181 : BasePool := (.leaf ⟨((-3305, -2534, 5062), (-4970,
    4105, -1190), (-2710, -4438, -3991)), 1, 6, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0182 : BasePool := (.node gPool5p56_pool56Part0180
    gPool5p56_pool56Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0183 : BasePool := (.leaf ⟨((-5335, -1202, 3614), (-1570,
    6361, -202), (-3470, -1030, -5465)), 3, 5,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0184 : BasePool := (.leaf ⟨((4585, -3958, 2506), (1030,
    -2569, -5942), (4570, 4550, -1175)), 3, 5, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0185 : BasePool := (.node gPool5p56_pool56Part0183
    gPool5p56_pool56Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0186 : BasePool := (.node gPool5p56_pool56Part0182
    gPool5p56_pool56Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0187 : BasePool := (.node gPool5p56_pool56Part0179
    gPool5p56_pool56Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0188 : BasePool := (.node gPool5p56_pool56Part0172
    gPool5p56_pool56Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0189 : BasePool := (.node gPool5p56_pool56Part0157
    gPool5p56_pool56Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0190 : BasePool := (.leaf ⟨((215, 3058, 5794), (-6530,
    569,
    -58),
    (-530, -5770, 3065)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0191 : BasePool := (.leaf ⟨((4585, -1030, -4570), (-370,
    6295, -1790), (4670,
    1510, 4345)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0192 : BasePool := (.node gPool5p56_pool56Part0190
    gPool5p56_pool56Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0193 : BasePool := (.leaf ⟨((-1895, 2890, -5570), (5990,
    2567, -706), (1870,
    -5294, -3383)), 1, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0194 : BasePool := (.leaf ⟨((5819, -2392, -1840), (-2392,
    -1219, -5980), (1840,
    5980, -1955)), 1, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0195 : BasePool := (.node gPool5p56_pool56Part0193
    gPool5p56_pool56Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0196 : BasePool := (.node gPool5p56_pool56Part0192
    gPool5p56_pool56Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0197 : BasePool := (.leaf ⟨((-2875, -5888, 184), (-3680,
    1955,
    5060), (-4600, 2116, -4163)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0198 : BasePool := (.leaf ⟨((-6455, -1030, 490), (-530,
    215,
    -6530),
    (1010, -6470, -295)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0199 : BasePool := (.node gPool5p56_pool56Part0197
    gPool5p56_pool56Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0200 : BasePool := (.leaf ⟨((3305, -2710, 4970), (1010,
    5945, 2570),
    (-5570, -530, 3415)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0201 : BasePool := (.leaf ⟨((1465, 5230, -3670), (-3130,
    -2695, -5090),
    (-5570, 2890, 1895)), 2, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0202 : BasePool := (.node gPool5p56_pool56Part0200
    gPool5p56_pool56Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0203 : BasePool := (.node gPool5p56_pool56Part0199
    gPool5p56_pool56Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0204 : BasePool := (.node gPool5p56_pool56Part0196
    gPool5p56_pool56Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0205 : BasePool := (.leaf ⟨((5013, 3780, -1884),
    (3516, -2115, 5112), (2340, -4920, -3645)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0206 : BasePool := (.leaf ⟨((1721, -6070, 1778),
    (-6278, -1415, 1246), (-770, -2030, -6185)), 1, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0207 : BasePool := (.node gPool5p56_pool56Part0205
    gPool5p56_pool56Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0208 : BasePool := (.leaf ⟨((889, -5810,
    -2902), (-5902, -1945, 2086), (-2710, 2330, -5495)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0209 : BasePool := (.leaf ⟨((3065, 530, 5770),
    (-1678, 6329, 310), (-5546, -1622, 3095)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0210 : BasePool := (.node gPool5p56_pool56Part0208
    gPool5p56_pool56Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0211 : BasePool := (.node gPool5p56_pool56Part0207
    gPool5p56_pool56Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0212 : BasePool := (.leaf ⟨((1769,
    -3170, -5458), (5858, 2935, 194), (2350, -4930, 3625)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0213 : BasePool := (.leaf ⟨((-2473, 5914,
    1370), (4486, 2777, -3890), (-4090, -530, -5095)), 3, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0214 : BasePool := (.node gPool5p56_pool56Part0212
    gPool5p56_pool56Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0215 : BasePool := (.leaf ⟨((4745,
    4090, -1930), (-4310, 4937, -134), (1370, 1366, 6263)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0216 : BasePool := (.leaf ⟨((-4105, 70,
    5110), (-4886, -1975, -3898), (1498, -6250, 1289)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0217 : BasePool := (.node gPool5p56_pool56Part0215
    gPool5p56_pool56Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0218 : BasePool := (.node gPool5p56_pool56Part0214
    gPool5p56_pool56Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0219 : BasePool := (.node gPool5p56_pool56Part0211
    gPool5p56_pool56Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0220 : BasePool := (.node gPool5p56_pool56Part0204
    gPool5p56_pool56Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0221 : BasePool := (.leaf ⟨((-6487, 370, -866), (590,
    6295,
    -1730), (734, -1790, -6263)), 4, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0222 : BasePool := (.leaf ⟨((-4087, 4690, -2066), (4270,
    1655, -4690), (-2834, -4270, -4087)), 4, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0223 : BasePool := (.node gPool5p56_pool56Part0221
    gPool5p56_pool56Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0224 : BasePool := (.leaf ⟨((-1771, 5060, -3772), (-3220,
    2645, 5060), (5428, 3220, 1771)), 1, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0225 : BasePool := (.leaf ⟨((-695, 6250, 1850), (3250,
    1945,
    -5350), (-5650, 350, -3305)), 2, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0226 : BasePool := (.node gPool5p56_pool56Part0224
    gPool5p56_pool56Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0227 : BasePool := (.node gPool5p56_pool56Part0223
    gPool5p56_pool56Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0228 : BasePool := (.leaf ⟨((6487, -590, -734), (370,
    6295,
    -1790), (866, 1730, 6263)), 1, 2, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0229 : BasePool := (.leaf ⟨((-3479, -4250, -3578), (1078,
    3625, -5354), (5450, -3430, -1225)), 1, 3, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0230 : BasePool := (.node gPool5p56_pool56Part0228
    gPool5p56_pool56Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0231 : BasePool := (.leaf ⟨((-5945, -1450, -2350),
    (-2710,
    1993, 5626), (-530, 6074, -2407)), 4, 6,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0232 : BasePool := (.leaf ⟨((-1945, 610, -6230), (350,
    -6503, -746), (-6250, -554, 1897)), 4, 6, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0233 : BasePool := (.node gPool5p56_pool56Part0231
    gPool5p56_pool56Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0234 : BasePool := (.node gPool5p56_pool56Part0230
    gPool5p56_pool56Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0235 : BasePool := (.node gPool5p56_pool56Part0227
    gPool5p56_pool56Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0236 : BasePool := (.leaf ⟨((-5495, -2902, -2086),
    (-2710,
    889, 5902), (-2330, 5810,
    -1945)), 4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0237 : BasePool := (.leaf ⟨((-3625, 194, -5458), (-4930,
    -2935, 3170), (-2350, 5858,
    1769)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0238 : BasePool := (.node gPool5p56_pool56Part0236
    gPool5p56_pool56Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0239 : BasePool := (.leaf ⟨((-6265, 1778, 746), (-1630,
    -3529, -5278), (-1030,
    -5230, 3815)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0240 : BasePool := (.leaf ⟨((3065, 4934, 3038), (3430,
    1225,
    -5450), (-4670, 4138,
    -2009)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0241 : BasePool := (.node gPool5p56_pool56Part0239
    gPool5p56_pool56Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0242 : BasePool := (.node gPool5p56_pool56Part0238
    gPool5p56_pool56Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0243 : BasePool := (.leaf ⟨((-3223, 3850, 4214), (-5530,
    -3305, -1210),
    (1414, -4150, 4873)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0244 : BasePool := (.leaf ⟨((6455, 490, -1030), (1030,
    -5047, 4054), (-490,
    -4154, -5047)), 3, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0245 : BasePool := (.node gPool5p56_pool56Part0243
    gPool5p56_pool56Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0246 : BasePool := (.leaf ⟨((775, -4954, -4222), (6070,
    -985, 2270),
    (-2350, -4178, 4471)), 4, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0247 : BasePool := (.leaf ⟨((695, -5990, -2570), (-3890,
    -2455, 4670),
    (-5230, 1030, -3815)), 4, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0248 : BasePool := (.node gPool5p56_pool56Part0246
    gPool5p56_pool56Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0249 : BasePool := (.node gPool5p56_pool56Part0245
    gPool5p56_pool56Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0250 : BasePool := (.node gPool5p56_pool56Part0242
    gPool5p56_pool56Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0251 : BasePool := (.node gPool5p56_pool56Part0235
    gPool5p56_pool56Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0252 : BasePool := (.node gPool5p56_pool56Part0220
    gPool5p56_pool56Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0253 : BasePool := (.node gPool5p56_pool56Part0189
    gPool5p56_pool56Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0254 : BasePool := (.node gPool5p56_pool56Part0126
    gPool5p56_pool56Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0255 : BasePool := (.leaf ⟨((4105, 2030, -4690), (2030,
    4873, 3886), (4690, -3886, 2423)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0256 : BasePool := (.leaf ⟨((1045, 3572, -5396), (-4940,
    3971, 1672), (4180, 3800, 3325)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0257 : BasePool := (.node gPool5p56_pool56Part0255
    gPool5p56_pool56Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0258 : BasePool := (.leaf ⟨((4579, -2128, 4180), (-3040,
    -5795, 380), (3572, -2204, -5035)), 3, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0259 : BasePool := (.leaf ⟨((-3747, -2304, 4860), (3600,
    -5475, 180), (3996, 2772, 4395)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0260 : BasePool := (.node gPool5p56_pool56Part0258
    gPool5p56_pool56Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0261 : BasePool := (.node gPool5p56_pool56Part0257
    gPool5p56_pool56Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0262 : BasePool := (.leaf ⟨((1899, 5868, -2220), (2868,
    1251, 5760), (5580, -2640, -2205)), 0, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0263 : BasePool := (.leaf ⟨((-981, 5460, 3492), (2700,
    3555,
    -4800), (-5892, 720, -2781)), 0, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0264 : BasePool := (.node gPool5p56_pool56Part0262
    gPool5p56_pool56Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0265 : BasePool := (.leaf ⟨((-981, -5460, -3492), (-2700,
    3555, -4800), (5892, 720, -2781)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0266 : BasePool := (.leaf ⟨((1125, -4800, -4320), (-576,
    4293, -4920), (6432, 1224, 315)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0267 : BasePool := (.node gPool5p56_pool56Part0265
    gPool5p56_pool56Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0268 : BasePool := (.node gPool5p56_pool56Part0264
    gPool5p56_pool56Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0269 : BasePool := (.node gPool5p56_pool56Part0261
    gPool5p56_pool56Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0270 : BasePool := (.leaf ⟨((2205, 6096, -972), (5760,
    -2403, -2004), (-2220, -180, -6165)), 0, 5,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0271 : BasePool := (.leaf ⟨((4515, -4572, 1296), (-1980,
    -3435, -5220), (4320, 3204, -3747)), 0, 6, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0272 : BasePool := (.node gPool5p56_pool56Part0270
    gPool5p56_pool56Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0273 : BasePool := (.leaf ⟨((675, 2436, -6048), (-6300,
    -1323, -1236), (-1680, 5940, 2205)), 0, 6,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0274 : BasePool := (.leaf ⟨((-4395, 4860, -180), (-3780,
    -3261, 4248), (3060, 2952, 4989)), 0, 6, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0275 : BasePool := (.node gPool5p56_pool56Part0273
    gPool5p56_pool56Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0276 : BasePool := (.node gPool5p56_pool56Part0272
    gPool5p56_pool56Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0277 : BasePool := (.leaf ⟨((71, -5122, 4090), (-6050,
    -1625, -1930), (2522, -3754, -4745)),
    2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0278 : BasePool := (.leaf ⟨((3865, 4270, -3130), (5102,
    -4039, 790), (-1414, -2902, -5705)), 2, 1,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0279 : BasePool := (.node gPool5p56_pool56Part0277
    gPool5p56_pool56Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0280 : BasePool := (.leaf ⟨((-3943, 5126, -1070), (3974,
    2057, -4790), (-3410, -3530, -4345)),
    2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0281 : BasePool := (.leaf ⟨((-3625, 4250, 3430), (-4838,
    -4409, 350), (2534, -2338, 5575)), 2, 1,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0282 : BasePool := (.node gPool5p56_pool56Part0280
    gPool5p56_pool56Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0283 : BasePool := (.node gPool5p56_pool56Part0279
    gPool5p56_pool56Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0284 : BasePool := (.node gPool5p56_pool56Part0276
    gPool5p56_pool56Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0285 : BasePool := (.node gPool5p56_pool56Part0269
    gPool5p56_pool56Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0286 : BasePool := (.leaf ⟨((3689, -5398, -470), (-5110,
    -3655, 1870),
    (-1802, -686, -6265)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0287 : BasePool := (.leaf ⟨((-1687, 3710, 5134), (-50,
    5305,
    -3850),
    (-6334, -1030, -1337)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0288 : BasePool := (.node gPool5p56_pool56Part0286
    gPool5p56_pool56Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0289 : BasePool := (.leaf ⟨((-4825, 4430, 250), (1234,
    985,
    6362),
    (4262, 4730, -1559)), 2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0290 : BasePool := (.leaf ⟨((-1609, 6350, 238), (5362,
    1225,
    3566), (3410,
    1070, -5495)), 2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0291 : BasePool := (.node gPool5p56_pool56Part0289
    gPool5p56_pool56Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0292 : BasePool := (.node gPool5p56_pool56Part0288
    gPool5p56_pool56Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0293 : BasePool := (.leaf ⟨((1399, 3250, -5518), (6382,
    -1175, 926),
    (-530, -5570, -3415)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0294 : BasePool := (.leaf ⟨((1655, -4270, 4690), (2786,
    -3865, -4502),
    (5698, 3130, 839)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0295 : BasePool := (.node gPool5p56_pool56Part0293
    gPool5p56_pool56Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0296 : BasePool := (.leaf ⟨((4265, -1030, 4870), (-4906,
    215, 4342),
    (-842, -6470, -631)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0297 : BasePool := (.leaf ⟨((3655, 2170, -4990), (3226,
    -5705, -118),
    (-4382, -2390, -4249)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0298 : BasePool := (.node gPool5p56_pool56Part0296
    gPool5p56_pool56Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0299 : BasePool := (.node gPool5p56_pool56Part0295
    gPool5p56_pool56Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0300 : BasePool := (.node gPool5p56_pool56Part0292
    gPool5p56_pool56Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0301 : BasePool := (.leaf ⟨((-2585, 5770, 1730),
    (-1546, -2455, 5878), (5822, 1910, 2329)), 2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0302 : BasePool := (.leaf ⟨((-3223, -5530, 1414), (3850,
    -3305, -4150), (4214, -1210, 4873)), 2, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0303 : BasePool := (.node gPool5p56_pool56Part0301
    gPool5p56_pool56Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0304 : BasePool := (.leaf ⟨((-3415, 5570, -530),
    (926, 1175, 6382), (5518, 3250, -1399)), 2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0305 : BasePool := (.leaf ⟨((-4345, 1310, -4730), (-142,
    6281, 1870), (4906, 1342, -4135)), 2, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0306 : BasePool := (.node gPool5p56_pool56Part0304
    gPool5p56_pool56Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0307 : BasePool := (.node gPool5p56_pool56Part0303
    gPool5p56_pool56Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0308 : BasePool := (.leaf ⟨((-2263, 6134,
    -470), (2134, 313, -6190), (-5770, -2290, -2105)), 2, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0309 : BasePool := (.leaf ⟨((697, -6146, -2170),
    (-4046, 1303, -4990), (5110, 1870, -3655)), 2, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0310 : BasePool := (.node gPool5p56_pool56Part0308
    gPool5p56_pool56Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0311 : BasePool := (.leaf ⟨((-3655, 2690,
    -4730), (-4562, 1591, 4430), (2966, 5762, 985)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0312 : BasePool := (.leaf ⟨((-377, -5714, -3190),
    (-6386, -377, 1430), (-1430, 3190, -5545)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0313 : BasePool := (.node gPool5p56_pool56Part0311
    gPool5p56_pool56Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0314 : BasePool := (.node gPool5p56_pool56Part0310
    gPool5p56_pool56Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0315 : BasePool := (.node gPool5p56_pool56Part0307
    gPool5p56_pool56Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0316 : BasePool := (.node gPool5p56_pool56Part0300
    gPool5p56_pool56Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0317 : BasePool := (.node gPool5p56_pool56Part0285
    gPool5p56_pool56Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0318 : BasePool := (.leaf ⟨((-1945, -2086, 5902), (-2330,
    -5495, -2710), (5810, -2902, 889)), 2, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0319 : BasePool := (.leaf ⟨((5945, -2710, -530), (1450,
    1993, 6074), (-2350, -5626, 2407)), 2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0320 : BasePool := (.node gPool5p56_pool56Part0318
    gPool5p56_pool56Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0321 : BasePool := (.leaf ⟨((3065, -4702, -3386), (-5630,
    -1511, -2998), (1370, 4310, -4745)), 2, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0322 : BasePool := (.leaf ⟨((1895, 6110, -1430), (-6110,
    2137, 1034), (1430, 1034, 6313)), 2, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0323 : BasePool := (.node gPool5p56_pool56Part0321
    gPool5p56_pool56Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0324 : BasePool := (.node gPool5p56_pool56Part0320
    gPool5p56_pool56Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0325 : BasePool := (.leaf ⟨((5465, -1258, 3394), (2330,
    -3481, -5042), (2770, 5410, -2455)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0326 : BasePool := (.leaf ⟨((6295, -1826, -82), (370,
    985,
    6470), (-1790, -6218, 1049)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0327 : BasePool := (.node gPool5p56_pool56Part0325
    gPool5p56_pool56Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0328 : BasePool := (.leaf ⟨((695, 2270, -6110), (-3250,
    5447, 1654), (5650, 2854, 1703)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0329 : BasePool := (.leaf ⟨((775, -6266, -1762), (-1430,
    -1895, 6110), (-6350, -338, -1591)), 2, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0330 : BasePool := (.node gPool5p56_pool56Part0328
    gPool5p56_pool56Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0331 : BasePool := (.node gPool5p56_pool56Part0327
    gPool5p56_pool56Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0332 : BasePool := (.node gPool5p56_pool56Part0324
    gPool5p56_pool56Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0333 : BasePool := (.leaf ⟨((-4985, 1654, -3922), (1370,
    -5095, -3890), (-4030, -3778, 3529)), 2,
    6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0334 : BasePool := (.leaf ⟨((-5335, 3806, 142), (1570,
    1975,
    6050), (3470, 4958, -2519)), 2, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0335 : BasePool := (.node gPool5p56_pool56Part0333
    gPool5p56_pool56Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0336 : BasePool := (.leaf ⟨((217, 6506, -770), (-5594,
    -217,
    -3410), (-3410, 770, 5545)), 3, 1, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0337 : BasePool := (.leaf ⟨((-5767, 3094, -370), (-806,
    -2233, -6110), (-3010, -5330, 2345)), 3, 1, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0338 : BasePool := (.node gPool5p56_pool56Part0336
    gPool5p56_pool56Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0339 : BasePool := (.node gPool5p56_pool56Part0335
    gPool5p56_pool56Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0340 : BasePool := (.leaf ⟨((-2087, -6166, -770), (-5866,
    1687, 2390), (-2050, 1450,
    -6055)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0341 : BasePool := (.leaf ⟨((6265, -1630, 1030), (-1778,
    -3529, 5230), (-746, -5278,
    -3815)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0342 : BasePool := (.node gPool5p56_pool56Part0340
    gPool5p56_pool56Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0343 : BasePool := (.leaf ⟨((-1465, 5230, -3670), (-2578,
    -3929, -4570), (-5846,
    422, 2935)), 3, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0344 : BasePool := (.leaf ⟨((-1721, -6070, -1778),
    (-6278,
    1415, 1246), (-770, 2030,
    -6185)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0345 : BasePool := (.node gPool5p56_pool56Part0343
    gPool5p56_pool56Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0346 : BasePool := (.node gPool5p56_pool56Part0342
    gPool5p56_pool56Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0347 : BasePool := (.node gPool5p56_pool56Part0339
    gPool5p56_pool56Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0348 : BasePool := (.node gPool5p56_pool56Part0332
    gPool5p56_pool56Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0349 : BasePool := (.leaf ⟨((-185, 4970, 4270), (3766,
    -3415, 4138), (5362, 2570, -2759)), 3, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0350 : BasePool := (.leaf ⟨((-4121, 5090, -278), (-2722,
    -1895,
    5654), (4310, 3670, 3305)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0351 : BasePool := (.node gPool5p56_pool56Part0349
    gPool5p56_pool56Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0352 : BasePool := (.leaf ⟨((-2953, -4730, 3446), (-1510,
    4345,
    4670), (-5654, 1310, -3047)), 3, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0353 : BasePool := (.leaf ⟨((4103, 5110, 146), (-5110,
    4105,
    -70),
    (-146, -70, 6553)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0354 : BasePool := (.node gPool5p56_pool56Part0352
    gPool5p56_pool56Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0355 : BasePool := (.node gPool5p56_pool56Part0351
    gPool5p56_pool56Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0356 : BasePool := (.leaf ⟨((3865, -4930, 1930), (5294,
    3625,
    -1342), (-58, 2350, 6119)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0357 : BasePool := (.leaf ⟨((4265, -2270, 4430), (-4514,
    695, 4702),
    (-2098, -6110, -1111)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0358 : BasePool := (.node gPool5p56_pool56Part0356
    gPool5p56_pool56Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0359 : BasePool := (.leaf ⟨((-1625, 4550, -4430), (902,
    -4361,
    -4810), (-6286, -1802, 455)), 3, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0360 : BasePool := (.leaf ⟨((5161, -2998, 2710), (4010,
    4345, -2830),
    (-502, 3886, 5255)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0361 : BasePool := (.node gPool5p56_pool56Part0359
    gPool5p56_pool56Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0362 : BasePool := (.node gPool5p56_pool56Part0358
    gPool5p56_pool56Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0363 : BasePool := (.node gPool5p56_pool56Part0355
    gPool5p56_pool56Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0364 : BasePool := (.leaf ⟨((1625, -3050, 5570),
    (6298, 1511, -1010), (-814, 5602, 3305)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0365 : BasePool := (.leaf ⟨((-985, -6470, -370), (6218,
    -1049, 1790), (-1826, -82, 6295)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0366 : BasePool := (.node gPool5p56_pool56Part0364
    gPool5p56_pool56Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0367 : BasePool := (.leaf ⟨((-3991, 4438, -2710),
    (-1190, -4105, -4970), (-5062, -2534, 3305)), 3, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0368 : BasePool := (.leaf ⟨((-775, -6494, -442),
    (4930, -295, -4310), (4250, -842, 4919)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0369 : BasePool := (.node gPool5p56_pool56Part0367
    gPool5p56_pool56Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0370 : BasePool := (.node gPool5p56_pool56Part0366
    gPool5p56_pool56Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0371 : BasePool := (.leaf ⟨((-3305,
    -3274, 4618), (-4730, 4535, -170), (-3110, -3418, -4649)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0372 : BasePool := (.leaf ⟨((-1625,
    -5122, 3754), (6050, -71, 2522), (-1930, 4090, 4745)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0373 : BasePool := (.node gPool5p56_pool56Part0371
    gPool5p56_pool56Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0374 : BasePool := (.leaf ⟨((695,
    -2570, 5990), (6250, -1447, -1346), (1850, 5854, 2297)), 3, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0375 : BasePool := (.leaf ⟨((425, 6022,
    -2554), (-6250, 1129, 1622), (1930, 2330, 5815)), 3, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0376 : BasePool := (.node gPool5p56_pool56Part0374
    gPool5p56_pool56Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0377 : BasePool := (.node gPool5p56_pool56Part0373
    gPool5p56_pool56Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0378 : BasePool := (.node gPool5p56_pool56Part0370
    gPool5p56_pool56Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0379 : BasePool := (.node gPool5p56_pool56Part0363
    gPool5p56_pool56Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0380 : BasePool := (.node gPool5p56_pool56Part0348
    gPool5p56_pool56Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0381 : BasePool := (.node gPool5p56_pool56Part0317
    gPool5p56_pool56Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0382 : BasePool := (.leaf ⟨((-2105, 5990, 1630), (-4090,
    -2633, 4394), (4670, 394, 4583)),
    3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0383 : BasePool := (.leaf ⟨((-3095, -5626, 1318), (-4870,
    1735, -4030), (3110, -2882, -4999)), 3, 6,
    7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0384 : BasePool := (.node gPool5p56_pool56Part0382
    gPool5p56_pool56Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0385 : BasePool := (.leaf ⟨((-3625, -194, -5458), (4930,
    -2935, -3170), (-2350, -5858, 1769)), 3,
    6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0386 : BasePool := (.leaf ⟨((-5305, 3850, 50), (-1030,
    -1337, -6334), (-3710, -5134, 1687)), 3, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0387 : BasePool := (.node gPool5p56_pool56Part0385
    gPool5p56_pool56Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0388 : BasePool := (.node gPool5p56_pool56Part0384
    gPool5p56_pool56Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0389 : BasePool := (.leaf ⟨((295, 6494, -842), (4930,
    -775,
    -4250), (-4310, -442, -4919)),
    3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0390 : BasePool := (.leaf ⟨((-3165, 3780, -4320), (-5724,
    -1707, 2700), (432, 5076, 4125)), 0, 1,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0391 : BasePool := (.node gPool5p56_pool56Part0389
    gPool5p56_pool56Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0392 : BasePool := (.leaf ⟨((-3529, -4030, 3778), (-3922,
    4985, 1654), (-3890, -1370, -5095)),
    2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0393 : BasePool := (.leaf ⟨((6265, 154, 1922), (470,
    6215,
    -2030), (-1870, 2078, 5929)), 2, 5, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0394 : BasePool := (.node gPool5p56_pool56Part0392
    gPool5p56_pool56Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0395 : BasePool := (.node gPool5p56_pool56Part0391
    gPool5p56_pool56Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0396 : BasePool := (.node gPool5p56_pool56Part0388
    gPool5p56_pool56Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0397 : BasePool := (.leaf ⟨((-1895, -1870, -5990),
    (-4334,
    -4135, 2662), (-4538,
    4730, -41)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0398 : BasePool := (.leaf ⟨((1655, 4270, -4690), (-2786,
    -3865, -4502), (-5698, 3130,
    839)), 3, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0399 : BasePool := (.node gPool5p56_pool56Part0397
    gPool5p56_pool56Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0400 : BasePool := (.leaf ⟨((6505, 734, -338), (-530,
    5945,
    2710), (610, -2662,
    5959)), 3, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0401 : BasePool := (.leaf ⟨((-2345, 4382, -4274), (-6110,
    -1399, 1918), (370, 4670, 4585)),
    3, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0402 : BasePool := (.node gPool5p56_pool56Part0400
    gPool5p56_pool56Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0403 : BasePool := (.node gPool5p56_pool56Part0399
    gPool5p56_pool56Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0404 : BasePool := (.leaf ⟨((-747, -1980, 6204), (-6204,
    2115, -72), (-1980,
    -5880, -2115)), 0, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0405 : BasePool := (.leaf ⟨((-295, 6530, 490), (-4690,
    -553,
    4546), (4570, -146,
    4697)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0406 : BasePool := (.node gPool5p56_pool56Part0404
    gPool5p56_pool56Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0407 : BasePool := (.leaf ⟨((1125, 4800, 4320), (576,
    4293,
    -4920), (-6432, 1224,
    315)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0408 : BasePool := (.leaf ⟨((-4293, -4800, -1224), (-576,
    -1125, 6432), (-4920, 4320, 315)),
    0, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0409 : BasePool := (.node gPool5p56_pool56Part0407
    gPool5p56_pool56Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0410 : BasePool := (.node gPool5p56_pool56Part0406
    gPool5p56_pool56Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0411 : BasePool := (.node gPool5p56_pool56Part0403
    gPool5p56_pool56Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0412 : BasePool := (.node gPool5p56_pool56Part0396
    gPool5p56_pool56Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0413 : BasePool := (.leaf ⟨((2085, -4536, -4248), (1080,
    4677,
    -4464), (6120, 720, 2235)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0414 : BasePool := (.leaf ⟨((905, 5090, 4030), (-3022,
    -3271, 4810),
    (5746, -2522, 1895)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0415 : BasePool := (.node gPool5p56_pool56Part0413
    gPool5p56_pool56Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0416 : BasePool := (.leaf ⟨((-5465, -2330, -2770), (2906,
    -5815,
    -842), (-2158, -1930, 5881)), 2, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0417 : BasePool := (.leaf ⟨((1367, -6406, 250), (-106,
    233,
    6550),
    (-6410, -1370, -55)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0418 : BasePool := (.node gPool5p56_pool56Part0416
    gPool5p56_pool56Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0419 : BasePool := (.node gPool5p56_pool56Part0415
    gPool5p56_pool56Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0420 : BasePool := (.leaf ⟨((-3095, 5410, 2030), (-4802,
    -3689, 2510), (3214, -302, 5705)), 2, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0421 : BasePool := (.leaf ⟨((55, 5090, -4130), (-4942,
    -2681,
    -3370), (-4306, 3142, 3815)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0422 : BasePool := (.node gPool5p56_pool56Part0420
    gPool5p56_pool56Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0423 : BasePool := (.leaf ⟨((-4375, 4150, 2570), (4298,
    1639,
    4670), (2314, 4802, -3815)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0424 : BasePool := (.leaf ⟨((-1591, -6110, -1762), (338,
    -1895, 6266),
    (-6350, 1430, 775)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0425 : BasePool := (.node gPool5p56_pool56Part0423
    gPool5p56_pool56Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0426 : BasePool := (.node gPool5p56_pool56Part0422
    gPool5p56_pool56Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0427 : BasePool := (.node gPool5p56_pool56Part0419
    gPool5p56_pool56Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0428 : BasePool := (.leaf ⟨((-1175, -4550, -4570),
    (-5942, 2569, -1030), (2506, 3958, -4585)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0429 : BasePool := (.leaf ⟨((3143, 3850, 4274),
    (-2710, -3305, 4970), (5074, -4150, 7)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0430 : BasePool := (.node gPool5p56_pool56Part0428
    gPool5p56_pool56Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0431 : BasePool := (.leaf ⟨((-2057, 5230, 3374),
    (-5950, -2695, 550), (1826, -2890, 5593)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0432 : BasePool := (.leaf ⟨((-5545, 1430, 3190), (-2266,
    -6025, -1238), (2662, -2150, 5591)), 2, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0433 : BasePool := (.node gPool5p56_pool56Part0431
    gPool5p56_pool56Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0434 : BasePool := (.node gPool5p56_pool56Part0430
    gPool5p56_pool56Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0435 : BasePool := (.leaf ⟨((855, 114, 6498),
    (1710, -6327, -114), (6270, 1710, -855)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0436 : BasePool := (.leaf ⟨((4515, 4572, -1296), (1980,
    -3435, -5220), (-4320, 3204, -3747)), 0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0437 : BasePool := (.node gPool5p56_pool56Part0435
    gPool5p56_pool56Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0438 : BasePool := (.leaf ⟨((-4395, 3780, 3060),
    (4860, 3261, 2952), (180, 4248, -4989)), 0, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0439 : BasePool := (.leaf ⟨((-2105, 6190, 470), (5990,
    1895, 1870), (1630, 1030, -6265)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0440 : BasePool := (.node gPool5p56_pool56Part0438
    gPool5p56_pool56Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0441 : BasePool := (.node gPool5p56_pool56Part0437
    gPool5p56_pool56Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0442 : BasePool := (.node gPool5p56_pool56Part0434
    gPool5p56_pool56Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0443 : BasePool := (.node gPool5p56_pool56Part0427
    gPool5p56_pool56Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0444 : BasePool := (.node gPool5p56_pool56Part0412
    gPool5p56_pool56Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0445 : BasePool := (.leaf ⟨((1125, -4320, -4800), (6432,
    315, 1224), (-576, -4920, 4293)), 0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0446 : BasePool := (.leaf ⟨((675,
    -2436, 6048), (6300, -1323, -1236), (1680, 5940, 2205)), 0, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0447 : BasePool := (.node gPool5p56_pool56Part0445
    gPool5p56_pool56Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0448 : BasePool := (.leaf ⟨((-1591, 6110, 1762), (-338,
    -1895, 6266), (6350, 1430, 775)), 2, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0449 : BasePool := (.leaf ⟨((-905,
    4030, 5090), (5746, -1895, 2522), (3022, 4810, -3271)), 2, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0450 : BasePool := (.node gPool5p56_pool56Part0448
    gPool5p56_pool56Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0451 : BasePool := (.node gPool5p56_pool56Part0447
    gPool5p56_pool56Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0452 : BasePool := (.leaf ⟨((3143, -3850, -4274), (2710,
    -3305, 4970), (-5074, -4150, 7)), 2, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0453 : BasePool := (.leaf ⟨((455,
    -6430, -1190), (-526, -1225, 6418), (-6518, -350, -601)), 2, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0454 : BasePool := (.node gPool5p56_pool56Part0452
    gPool5p56_pool56Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0455 : BasePool := (.leaf ⟨((-2953, 4730, -3446), (1510,
    4345, 4670), (5654, 1310, -3047)), 2, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0456 : BasePool := (.leaf ⟨((3479, 5450, 1078), (3578,
    -1225, -5354), (-4250, 3430, -3625)), 2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0457 : BasePool := (.node gPool5p56_pool56Part0455
    gPool5p56_pool56Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0458 : BasePool := (.node gPool5p56_pool56Part0454
    gPool5p56_pool56Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0459 : BasePool := (.node gPool5p56_pool56Part0451
    gPool5p56_pool56Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0460 : BasePool := (.leaf ⟨((-679, -6230, 1922), (-1478,
    -1735, -6146), (6350, -1070, -1225)), 3,
    3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0461 : BasePool := (.leaf ⟨((5945, 2710, 530), (-1450,
    1993,
    6074), (2350, -5626, 2407)), 3, 5, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0462 : BasePool := (.node gPool5p56_pool56Part0460
    gPool5p56_pool56Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0463 : BasePool := (.leaf ⟨((5095, 3590, -2030), (3430,
    -1897, 5254), (2290, -5146, -3353)), 3, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0464 : BasePool := (.leaf ⟨((3305, 1210, -5530), (4150,
    -4873, 1414), (-3850, -4214, -3223)), 3, 6, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0465 : BasePool := (.node gPool5p56_pool56Part0463
    gPool5p56_pool56Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0466 : BasePool := (.node gPool5p56_pool56Part0462
    gPool5p56_pool56Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0467 : BasePool := (.leaf ⟨((5335, 3614, -1202), (-3470,
    5465, 1030), (1570, -202, 6361)),
    3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0468 : BasePool := (.leaf ⟨((1415, -6278, -1246), (6070,
    1721, -1778), (2030, -770, 6185)), 3, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0469 : BasePool := (.node gPool5p56_pool56Part0467
    gPool5p56_pool56Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0470 : BasePool := (.leaf ⟨((-5705, -790, 3130), (-2170,
    -3767, -4906), (2390, -5306, 3017)), 3,
    5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0471 : BasePool := (.leaf ⟨((855, -114, -6498), (-1710,
    -6327, -114), (-6270, 1710, -855)), 0, 6, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0472 : BasePool := (.node gPool5p56_pool56Part0470
    gPool5p56_pool56Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0473 : BasePool := (.node gPool5p56_pool56Part0469
    gPool5p56_pool56Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0474 : BasePool := (.node gPool5p56_pool56Part0466
    gPool5p56_pool56Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0475 : BasePool := (.node gPool5p56_pool56Part0459
    gPool5p56_pool56Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0476 : BasePool := (.leaf ⟨((-3625, 194, 5458), (-4930,
    -2935, -3170), (2350,
    -5858, 1769)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0477 : BasePool := (.leaf ⟨((-4395, -3780, -3060),
    (-4860,
    3261, 2952), (-180, 4248,
    -4989)), 0, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0478 : BasePool := (.node gPool5p56_pool56Part0476
    gPool5p56_pool56Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0479 : BasePool := (.leaf ⟨((-2393, -5150, -3274), (590,
    3305, -5630), (6074,
    -2350, -743)), 2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0480 : BasePool := (.leaf ⟨((425, -6022, 2554), (6250,
    1129,
    1622), (-1930, 2330,
    5815)), 2, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0481 : BasePool := (.node gPool5p56_pool56Part0479
    gPool5p56_pool56Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0482 : BasePool := (.node gPool5p56_pool56Part0478
    gPool5p56_pool56Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0483 : BasePool := (.leaf ⟨((295, -6494, 842), (-4930,
    -775,
    -4250),
    (4310, -442, -4919)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0484 : BasePool := (.leaf ⟨((-4825, -4430, -250), (-1234,
    985, 6362), (-4262,
    4730, -1559)), 3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0485 : BasePool := (.node gPool5p56_pool56Part0483
    gPool5p56_pool56Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0486 : BasePool := (.leaf ⟨((775, 6266, 1762), (1430,
    -1895,
    6110), (6350,
    -338, -1591)), 3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0487 : BasePool := (.leaf ⟨((4131, 4800, -1692), (-5040,
    3555, -2220), (-708, 2700,
    5931)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0488 : BasePool := (.node gPool5p56_pool56Part0486
    gPool5p56_pool56Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0489 : BasePool := (.node gPool5p56_pool56Part0485
    gPool5p56_pool56Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0490 : BasePool := (.node gPool5p56_pool56Part0482
    gPool5p56_pool56Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0491 : BasePool := (.leaf ⟨((4131, -4800, 1692), (5040,
    3555,
    -2220), (708, 2700, 5931)), 0, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0492 : BasePool := (.leaf ⟨((4635, 1248, -4464), (4320,
    1125, 4800),
    (1680, -6336, -27)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0493 : BasePool := (.node gPool5p56_pool56Part0491
    gPool5p56_pool56Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0494 : BasePool := (.leaf ⟨((-4121, -5090, 278), (2722,
    -1895, 5654),
    (-4310, 3670, 3305)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0495 : BasePool := (.leaf ⟨((4615, 4402, 1514), (-4030,
    2711, 4402), (2330,
    -4030, 4615)), 2, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0496 : BasePool := (.node gPool5p56_pool56Part0494
    gPool5p56_pool56Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0497 : BasePool := (.node gPool5p56_pool56Part0493
    gPool5p56_pool56Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0498 : BasePool := (.leaf ⟨((-3415, -3766, 4138), (-4970,
    -185,
    -4270), (2570, -5362, -2759)), 2, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0499 : BasePool := (.leaf ⟨((-1625, 5570, -3050), (-6274,
    -1895,
    -118), (-982, 2890, 5801)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0500 : BasePool := (.node gPool5p56_pool56Part0498
    gPool5p56_pool56Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0501 : BasePool := (.leaf ⟨((-4615, -1826, -4282), (4430,
    -3575, -3250), (-1430, -5182, 3751)), 3, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0502 : BasePool := (.leaf ⟨((4615, -4402, -1514), (4030,
    2711, 4402), (-2330, -4030, 4615)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0503 : BasePool := (.node gPool5p56_pool56Part0501
    gPool5p56_pool56Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0504 : BasePool := (.node gPool5p56_pool56Part0500
    gPool5p56_pool56Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0505 : BasePool := (.node gPool5p56_pool56Part0497
    gPool5p56_pool56Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0506 : BasePool := (.node gPool5p56_pool56Part0490
    gPool5p56_pool56Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0507 : BasePool := (.node gPool5p56_pool56Part0475
    gPool5p56_pool56Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0508 : BasePool := (.node gPool5p56_pool56Part0444
    gPool5p56_pool56Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0509 : BasePool := (.node gPool5p56_pool56Part0381
    gPool5p56_pool56Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p56_pool56Part0510 : BasePool := (.node gPool5p56_pool56Part0254
    gPool5p56_pool56Part0509)

/-- Generated certificate root. -/
noncomputable def pool56 : BasePool := gPool5p56_pool56Part0510

theorem pool56_ok : poolValid 19 23 dirs19 dirs23 pool56 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
