/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool5p61 case. -/
noncomputable abbrev gPool5p61_pool61Part0000 : BasePool := (.leaf ⟨((5273, -3886, 250), (3614,
    4727, -2750), (1450, 2350, 5945)), 2, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0001 : BasePool := (.leaf ⟨((-5545, -1694, -3058), (-770,
    6185,
    -2030), (3410, -1358, -5431)), 3, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0002 : BasePool := (.node gPool5p61_pool61Part0000
    gPool5p61_pool61Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0003 : BasePool := (.leaf ⟨((195, 5544, 3492), (3960,
    -2883,
    4356), (5220, 1980, -3435)), 0, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0004 : BasePool := (.leaf ⟨((-4601, -4418, -1510), (3890,
    -2455,
    -4670), (2582, -4174, 4345)), 2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0005 : BasePool := (.node gPool5p61_pool61Part0003
    gPool5p61_pool61Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0006 : BasePool := (.node gPool5p61_pool61Part0002
    gPool5p61_pool61Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0007 : BasePool := (.leaf ⟨((-3815, -3254, -4222),
    (3370, -5495, 1190), (-4130, -1478, 4871)), 2, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0008 : BasePool := (.leaf ⟨((4345, 2998, -3886),
    (-4010, 5161, -502), (2830, 2710, 5255)), 2, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0009 : BasePool := (.node gPool5p61_pool61Part0007
    gPool5p61_pool61Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0010 : BasePool := (.leaf ⟨((-679, -1922, 6230),
    (-6350, -1225, -1070), (1478, -6146, -1735)), 3, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0011 : BasePool := (.leaf ⟨((2105, 4090, 4670),
    (5990, -2633, -394), (1630, 4394, -4583)), 3, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0012 : BasePool := (.node gPool5p61_pool61Part0010
    gPool5p61_pool61Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0013 : BasePool := (.node gPool5p61_pool61Part0009
    gPool5p61_pool61Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0014 : BasePool := (.node gPool5p61_pool61Part0006
    gPool5p61_pool61Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0015 : BasePool := (.leaf ⟨((-3305, -5530, 1210), (3850,
    -3223, -4214), (4150, -1414, 4873)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0016 : BasePool := (.leaf ⟨((-1415, -1246, -6278), (2030,
    -6185, 770), (-6070, -1778, 1721)), 3, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0017 : BasePool := (.node gPool5p61_pool61Part0015
    gPool5p61_pool61Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0018 : BasePool := (.leaf ⟨((-2393, 3274, 5150), (-6074,
    -743, -2350), (-590, -5630, 3305)), 2, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0019 : BasePool := (.leaf ⟨((407, 5074, 4130), (5074,
    -2857,
    3010), (4130, 3010, -4105)), 3, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0020 : BasePool := (.node gPool5p61_pool61Part0018
    gPool5p61_pool61Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0021 : BasePool := (.node gPool5p61_pool61Part0017
    gPool5p61_pool61Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0022 : BasePool := (.leaf ⟨((-233, -3694, 5410), (4594,
    3767, 2770), (-4670, 3890, 2455)), 3, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0023 : BasePool := (.leaf ⟨((-5447, -2854, -2270),
    (-1654,
    -1703, 6110), (-3250, 5650, 695)), 3, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0024 : BasePool := (.node gPool5p61_pool61Part0022
    gPool5p61_pool61Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0025 : BasePool := (.leaf ⟨((5495, 238, 3566), (3410,
    1609,
    -5362), (-1070, 6350, 1225)), 3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0026 : BasePool := (.leaf ⟨((6025, 1070, 2350), (2434,
    -4345, -4262), (862, 4790, -4391)), 3, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0027 : BasePool := (.node gPool5p61_pool61Part0025
    gPool5p61_pool61Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0028 : BasePool := (.node gPool5p61_pool61Part0024
    gPool5p61_pool61Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0029 : BasePool := (.node gPool5p61_pool61Part0021
    gPool5p61_pool61Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0030 : BasePool := (.node gPool5p61_pool61Part0014
    gPool5p61_pool61Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0031 : BasePool := (.leaf ⟨((-2585, -3730, -4730),
    (-2078,
    -4279, 4510), (-5654, 3278,
    505)), 3, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0032 : BasePool := (.leaf ⟨((-6501, 720, -432), (720,
    3045,
    -5760), (-432, -5760, -3099)),
    0, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0033 : BasePool := (.node gPool5p61_pool61Part0031
    gPool5p61_pool61Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0034 : BasePool := (.leaf ⟨((-675, 1680, 6300), (-4032,
    -5085, 924), (5124, -3780, 1557)),
    0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0035 : BasePool := (.leaf ⟨((-455, -4810, 4430), (-6110,
    1895, 1430), (-2330, -4030, -4615)), 4,
    0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0036 : BasePool := (.node gPool5p61_pool61Part0034
    gPool5p61_pool61Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0037 : BasePool := (.node gPool5p61_pool61Part0033
    gPool5p61_pool61Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0038 : BasePool := (.leaf ⟨((-2205, 2220, -5760), (-972,
    -6165, -2004), (-6096, 180,
    2403)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0039 : BasePool := (.leaf ⟨((-1323, -36, -6420), (-5340,
    3645, 1080), (3564, 5448, -765)),
    0, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0040 : BasePool := (.node gPool5p61_pool61Part0038
    gPool5p61_pool61Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0041 : BasePool := (.leaf ⟨((1945, 610, -6230), (6098,
    1289,
    2030), (1414, -6398, -185)), 1,
    1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0042 : BasePool := (.leaf ⟨((1639, -4298, -4670), (-4150,
    -4375, 2570), (-4802, 2314, -3815)), 1, 1,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0043 : BasePool := (.node gPool5p61_pool61Part0041
    gPool5p61_pool61Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0044 : BasePool := (.node gPool5p61_pool61Part0040
    gPool5p61_pool61Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0045 : BasePool := (.node gPool5p61_pool61Part0037
    gPool5p61_pool61Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0046 : BasePool := (.leaf ⟨((-3929, 2578, 4570), (-5230,
    -1465, -3670), (-422,
    -5846, 2935)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0047 : BasePool := (.leaf ⟨((2521, 5770, 1822), (-6022,
    2585, 146), (-590, -1730,
    6295)), 1, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0048 : BasePool := (.node gPool5p61_pool61Part0046
    gPool5p61_pool61Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0049 : BasePool := (.leaf ⟨((217, -770, -6506), (-3410,
    5545, -770), (5594, 3410,
    -217)), 1, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0050 : BasePool := (.leaf ⟨((-1975, -70, -6250), (-4886,
    4105, 1498), (3898, 5110, -1289)),
    1, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0051 : BasePool := (.node gPool5p61_pool61Part0049
    gPool5p61_pool61Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0052 : BasePool := (.node gPool5p61_pool61Part0048
    gPool5p61_pool61Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0053 : BasePool := (.leaf ⟨((2759, 2570, -5362), (4138,
    3415, 3766), (4270, -4970,
    -185)), 1, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0054 : BasePool := (.leaf ⟨((5161, -1370, 3802), (3302,
    4985, -2686), (-2330, 4030, 4615)),
    1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0055 : BasePool := (.node gPool5p61_pool61Part0053
    gPool5p61_pool61Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0056 : BasePool := (.leaf ⟨((5641, 3130, 1162), (-3338,
    5335, 1834), (-70, -2170, 6185)),
    1, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0057 : BasePool := (.leaf ⟨((167, -5770, -3106), (-6550,
    -55, -250), (194, 3110, -5767)), 1, 3,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0058 : BasePool := (.node gPool5p61_pool61Part0056
    gPool5p61_pool61Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0059 : BasePool := (.node gPool5p61_pool61Part0055
    gPool5p61_pool61Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0060 : BasePool := (.node gPool5p61_pool61Part0052
    gPool5p61_pool61Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0061 : BasePool := (.node gPool5p61_pool61Part0045
    gPool5p61_pool61Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0062 : BasePool := (.node gPool5p61_pool61Part0030
    gPool5p61_pool61Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0063 : BasePool := (.leaf ⟨((-3529, -4030, -3778),
    (-3922,
    4985,
    -1654), (3890, 1370, -5095)), 1, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0064 : BasePool := (.leaf ⟨((455, -3490, -5530), (-5858,
    -2681,
    1210), (-2906, 4858, -3305)), 1, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0065 : BasePool := (.node gPool5p61_pool61Part0063
    gPool5p61_pool61Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0066 : BasePool := (.leaf ⟨((-3305, -3110, -4730),
    (-4618,
    4649, 170), (3274, 3418, -4535)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0067 : BasePool := (.leaf ⟨((-407, 826, 6490), (826,
    6457,
    -770),
    (-6490, 770, -505)), 1, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0068 : BasePool := (.node gPool5p61_pool61Part0066
    gPool5p61_pool61Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0069 : BasePool := (.node gPool5p61_pool61Part0065
    gPool5p61_pool61Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0070 : BasePool := (.leaf ⟨((553, 4546, 4690), (-146,
    -4697,
    4570), (6530, -490, -295)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0071 : BasePool := (.leaf ⟨((-4583, -3506, -3110), (4306,
    -1433,
    -4730), (1850, -5350, 3305)), 1, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0072 : BasePool := (.node gPool5p61_pool61Part0070
    gPool5p61_pool61Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0073 : BasePool := (.leaf ⟨((-2519, -4958, -3470), (6050,
    -1975, -1570), (142, -3806, 5335)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0074 : BasePool := (.leaf ⟨((-2455, -3394, 5042), (2770,
    -5465, -2330), (5410, 1258, 3481)), 1, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0075 : BasePool := (.node gPool5p61_pool61Part0073
    gPool5p61_pool61Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0076 : BasePool := (.node gPool5p61_pool61Part0072
    gPool5p61_pool61Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0077 : BasePool := (.node gPool5p61_pool61Part0069
    gPool5p61_pool61Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0078 : BasePool := (.leaf ⟨((1895,
    -4030, -4810), (4030, 4633, -2294), (4810, -2294, 3817)), 1, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0079 : BasePool := (.leaf ⟨((4073, 1790,
    -4814), (-2830, -4345, -4010), (-4286, 4570, -1927)), 2, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0080 : BasePool := (.node gPool5p61_pool61Part0078
    gPool5p61_pool61Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0081 : BasePool := (.leaf ⟨((-775,
    -4930, -4250), (-6494, 295, 842), (-442, 4310, -4919)), 2, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0082 : BasePool := (.leaf ⟨((1447, -1346,
    -6250), (-5854, 2297, -1850), (2570, 5990, -695)), 2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0083 : BasePool := (.node gPool5p61_pool61Part0081
    gPool5p61_pool61Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0084 : BasePool := (.node gPool5p61_pool61Part0080
    gPool5p61_pool61Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0085 : BasePool := (.leaf ⟨((2537, -1666, -5810), (6034,
    1063, 2330), (350, -6250, 1945)), 2, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0086 : BasePool := (.leaf ⟨((-1225, 3578, -5354), (5450,
    3479, 1078), (3430, -4250, -3625)), 2, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0087 : BasePool := (.node gPool5p61_pool61Part0085
    gPool5p61_pool61Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0088 : BasePool := (.leaf ⟨((-3337, 2434, 5090), (3166,
    -4087, 4030), (4670, 4510, 905)), 3, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0089 : BasePool := (.leaf ⟨((3943, -526, -5210), (-2974,
    5143, -2770), (4310, 4030, 2855)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0090 : BasePool := (.node gPool5p61_pool61Part0088
    gPool5p61_pool61Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0091 : BasePool := (.node gPool5p61_pool61Part0087
    gPool5p61_pool61Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0092 : BasePool := (.node gPool5p61_pool61Part0084
    gPool5p61_pool61Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0093 : BasePool := (.node gPool5p61_pool61Part0077
    gPool5p61_pool61Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0094 : BasePool := (.leaf ⟨((-3481, 4090, 3758), (-3242,
    2105, -5294), (-4510, -4670, 905)),
    3, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0095 : BasePool := (.leaf ⟨((-4039, 4570, 2402), (-3098,
    -4585, 3514), (4130, 1030, 4985)), 3, 3,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0096 : BasePool := (.node gPool5p61_pool61Part0094
    gPool5p61_pool61Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0097 : BasePool := (.leaf ⟨((4585, -1030, 4570), (3514,
    4985, -2402), (-3098, 4130, 4039)), 3, 3,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0098 : BasePool := (.leaf ⟨((-4135, 1870, 4730), (-4334,
    1895, -4538), (-2662, -5990, 41)), 3, 3, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0099 : BasePool := (.node gPool5p61_pool61Part0097
    gPool5p61_pool61Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0100 : BasePool := (.node gPool5p61_pool61Part0096
    gPool5p61_pool61Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0101 : BasePool := (.leaf ⟨((-4073, -2830, -4286),
    (-1790,
    -4345, 4570), (-4814, 4010,
    1927)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0102 : BasePool := (.leaf ⟨((2183, 2506, -5650), (5306,
    -3833, 350), (-3170, -4690,
    -3305)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0103 : BasePool := (.node gPool5p61_pool61Part0101
    gPool5p61_pool61Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0104 : BasePool := (.leaf ⟨((695, 790, 6470), (-5482,
    -3449,
    1010), (3526, -5518,
    295)), 3, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0105 : BasePool := (.leaf ⟨((-4249, 3682, -3370), (1730,
    -3065, -5530), (-4682, -4474,
    1015)), 3, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0106 : BasePool := (.node gPool5p61_pool61Part0104
    gPool5p61_pool61Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0107 : BasePool := (.node gPool5p61_pool61Part0103
    gPool5p61_pool61Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0108 : BasePool := (.node gPool5p61_pool61Part0100
    gPool5p61_pool61Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0109 : BasePool := (.leaf ⟨((-6089, -1498, -1910), (1030,
    -6265,
    1630), (-2198, 1214, 6055)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0110 : BasePool := (.leaf ⟨((4039, -2902, 4270), (-790,
    -5705, -3130),
    (5102, 1414, -3865)), 3, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0111 : BasePool := (.node gPool5p61_pool61Part0109
    gPool5p61_pool61Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0112 : BasePool := (.leaf ⟨((-569, -2458, -6050), (-4150,
    4825,
    -1570), (5042, 3694, -1975)), 3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0113 : BasePool := (.leaf ⟨((-3655, -5210, -1570), (4730,
    -3977,
    2186), (-2690, 86, 5977)), 3, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0114 : BasePool := (.node gPool5p61_pool61Part0112
    gPool5p61_pool61Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0115 : BasePool := (.node gPool5p61_pool61Part0111
    gPool5p61_pool61Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0116 : BasePool := (.leaf ⟨((4103, -146, 5110), (146,
    6553, 70), (-5110, 70, 4105)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0117 : BasePool := (.leaf ⟨((-695, 5990, 2570), (6518,
    649,
    250),
    (-26, 2582, -6025)), 4, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0118 : BasePool := (.node gPool5p61_pool61Part0116
    gPool5p61_pool61Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0119 : BasePool := (.leaf ⟨((-6025, 250, -2570), (698,
    6439,
    -1010),
    (2486, -1202, -5945)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0120 : BasePool := (.leaf ⟨((-6377, -1030, -1114), (-550,
    6055, -2450),
    (1414, -2290, -5977)), 4, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0121 : BasePool := (.node gPool5p61_pool61Part0119
    gPool5p61_pool61Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0122 : BasePool := (.node gPool5p61_pool61Part0118
    gPool5p61_pool61Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0123 : BasePool := (.node gPool5p61_pool61Part0115
    gPool5p61_pool61Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0124 : BasePool := (.node gPool5p61_pool61Part0108
    gPool5p61_pool61Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0125 : BasePool := (.node gPool5p61_pool61Part0093
    gPool5p61_pool61Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0126 : BasePool := (.node gPool5p61_pool61Part0062
    gPool5p61_pool61Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0127 : BasePool := (.leaf ⟨((1367, -5606, -3110), (2794,
    3383, -4870), (5770, -310, 3095)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0128 : BasePool := (.leaf ⟨((-3481, 1258, 5410), (2330,
    -5465, 2770), (5042, 3394, 2455)), 4, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0129 : BasePool := (.node gPool5p61_pool61Part0127
    gPool5p61_pool61Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0130 : BasePool := (.leaf ⟨((-6377, -1414, -550), (1114,
    -5977, 2450), (-1030, 2290, 6055)), 4, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0131 : BasePool := (.leaf ⟨((-3575, 302, -5486), (3250,
    -5161, -2402), (-4430, -4030, 2665)), 3, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0132 : BasePool := (.node gPool5p61_pool61Part0130
    gPool5p61_pool61Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0133 : BasePool := (.node gPool5p61_pool61Part0129
    gPool5p61_pool61Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0134 : BasePool := (.leaf ⟨((-5465, -1030, -3470),
    (-2770,
    -2855, 5210), (-2330, 5810, 1945)), 3, 0, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0135 : BasePool := (.leaf ⟨((-3815, -5230, -1030),
    (-5278,
    3529, 1630), (-746, 1778, -6265)), 4, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0136 : BasePool := (.node gPool5p61_pool61Part0134
    gPool5p61_pool61Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0137 : BasePool := (.leaf ⟨((-985, -3494, -5458), (-6470,
    215, 1030), (-370, 5542, -3481)), 3, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0138 : BasePool := (.leaf ⟨((1591, -4562, -4430), (2690,
    -3655, 4730), (-5762, -2966, 985)), 1, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0139 : BasePool := (.node gPool5p61_pool61Part0137
    gPool5p61_pool61Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0140 : BasePool := (.node gPool5p61_pool61Part0136
    gPool5p61_pool61Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0141 : BasePool := (.node gPool5p61_pool61Part0133
    gPool5p61_pool61Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0142 : BasePool := (.leaf ⟨((6147, 2196, -600), (2220,
    -6165, 180), (-504, -372, -6525)), 0,
    1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0143 : BasePool := (.leaf ⟨((-3625, 4838, -2534), (4250,
    4409, 2338), (3430, -350, -5575)), 2, 6, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0144 : BasePool := (.node gPool5p61_pool61Part0142
    gPool5p61_pool61Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0145 : BasePool := (.leaf ⟨((1945, 5210, -3470), (-1622,
    3929, 4990), (6046, -622, 2455)), 3, 1, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0146 : BasePool := (.leaf ⟨((1945, 4790, 4030), (4618,
    1751,
    -4310), (-4226, 4118, -2855)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0147 : BasePool := (.node gPool5p61_pool61Part0145
    gPool5p61_pool61Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0148 : BasePool := (.node gPool5p61_pool61Part0144
    gPool5p61_pool61Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0149 : BasePool := (.leaf ⟨((-4745, 4310, -1370), (-2998,
    -1511, 5630), (3386, 4702, 3065)), 3, 4,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0150 : BasePool := (.leaf ⟨((-667, -6256, -1840), (-1840,
    1955, -5980), (6256, -92, -1955)), 1, 1, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0151 : BasePool := (.node gPool5p61_pool61Part0149
    gPool5p61_pool61Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0152 : BasePool := (.leaf ⟨((387, 600, 6516), (216,
    -6525,
    588), (6540, 180, -405)), 0, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0153 : BasePool := (.leaf ⟨((-5595, -3240, 1080), (-1944,
    1317, -6120), (2808, -5544, -2085)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0154 : BasePool := (.node gPool5p61_pool61Part0152
    gPool5p61_pool61Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0155 : BasePool := (.node gPool5p61_pool61Part0151
    gPool5p61_pool61Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0156 : BasePool := (.node gPool5p61_pool61Part0148
    gPool5p61_pool61Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0157 : BasePool := (.node gPool5p61_pool61Part0141
    gPool5p61_pool61Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0158 : BasePool := (.leaf ⟨((3305, 590, 5630), (3698,
    -5161,
    -1630), (4286, 3998,
    -2935)), 1, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0159 : BasePool := (.leaf ⟨((-5255, -3890, -470), (-898,
    1961, -6190), (3814, -4898,
    -2105)), 1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0160 : BasePool := (.node gPool5p61_pool61Part0158
    gPool5p61_pool61Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0161 : BasePool := (.leaf ⟨((6329, -1678, -310), (530,
    3065,
    -5770), (1622, 5546,
    3095)), 1, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0162 : BasePool := (.leaf ⟨((4585, 1030, 4570), (-3958,
    -2569, 4550), (2506, -5942,
    -1175)), 1, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0163 : BasePool := (.node gPool5p61_pool61Part0161
    gPool5p61_pool61Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0164 : BasePool := (.node gPool5p61_pool61Part0160
    gPool5p61_pool61Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0165 : BasePool := (.leaf ⟨((5063, -3670, -1966), (1030,
    -1895, 6190),
    (-4034, -5090, -887)), 1, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0166 : BasePool := (.leaf ⟨((5465, 2330, -2770), (-2906,
    5815, -842), (2158,
    1930, 5881)), 1, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0167 : BasePool := (.node gPool5p61_pool61Part0165
    gPool5p61_pool61Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0168 : BasePool := (.leaf ⟨((-5143, -4030, -526), (2770,
    -2855, -5210),
    (2974, -4310, 3943)), 1, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0169 : BasePool := (.leaf ⟨((4999, -3110, -2882), (-1318,
    3095, -5626), (4030,
    4870, 1735)), 1, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0170 : BasePool := (.node gPool5p61_pool61Part0168
    gPool5p61_pool61Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0171 : BasePool := (.node gPool5p61_pool61Part0167
    gPool5p61_pool61Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0172 : BasePool := (.node gPool5p61_pool61Part0164
    gPool5p61_pool61Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0173 : BasePool := (.leaf ⟨((5095, -530, 4090), (-226,
    6455,
    1118), (-4118, -1010, 4999)), 1, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0174 : BasePool := (.leaf ⟨((-6377, -1490, 286), (910,
    -4745, -4430),
    (1214, -4270, 4823)), 1, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0175 : BasePool := (.node gPool5p61_pool61Part0173
    gPool5p61_pool61Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0176 : BasePool := (.leaf ⟨((-5209, -838, 3890), (-3670,
    -1465,
    -5230), (1538, -6334, 695)), 1, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0177 : BasePool := (.leaf ⟨((-3751, -4282, -3250), (1430,
    -4615,
    4430), (-5182, 1826, 3575)), 1, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0178 : BasePool := (.node gPool5p61_pool61Part0176
    gPool5p61_pool61Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0179 : BasePool := (.node gPool5p61_pool61Part0175
    gPool5p61_pool61Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0180 : BasePool := (.leaf ⟨((-6391, 638, 1310),
    (-910, 2855, -5830), (-1138, -5866, -2695)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0181 : BasePool := (.leaf ⟨((-4345, -4870, -610),
    (-3190, 2183, 5294), (-3730, 3806, -3817)), 1, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0182 : BasePool := (.node gPool5p61_pool61Part0180
    gPool5p61_pool61Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0183 : BasePool := (.leaf ⟨((3815, 3962, 3566),
    (-2570, 5209, -3038), (-4670, 370, 4585)), 1, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0184 : BasePool := (.leaf ⟨((6361, -1202, -1030), (1570,
    5335, 3470), (202, -3614, 5465)), 2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0185 : BasePool := (.node gPool5p61_pool61Part0183
    gPool5p61_pool61Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0186 : BasePool := (.node gPool5p61_pool61Part0182
    gPool5p61_pool61Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0187 : BasePool := (.node gPool5p61_pool61Part0179
    gPool5p61_pool61Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0188 : BasePool := (.node gPool5p61_pool61Part0172
    gPool5p61_pool61Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0189 : BasePool := (.node gPool5p61_pool61Part0157
    gPool5p61_pool61Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0190 : BasePool := (.leaf ⟨((4471, 3190, 3578), (778,
    4345,
    -4846), (-4730, 3730, 2585)), 2, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0191 : BasePool := (.leaf ⟨((5767,
    250, -3106), (-3110, 55, -5770), (-194, 6550, 167)), 2, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0192 : BasePool := (.node gPool5p61_pool61Part0190
    gPool5p61_pool61Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0193 : BasePool := (.leaf ⟨((-3481,
    2330, -5042), (-1258, 5465, 3394), (5410, 2770, -2455)), 2, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0194 : BasePool := (.leaf ⟨((6167, 1394,
    -1730), (2194, -3017, 5390), (350, -5650, -3305)), 2, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0195 : BasePool := (.node gPool5p61_pool61Part0193
    gPool5p61_pool61Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0196 : BasePool := (.node gPool5p61_pool61Part0192
    gPool5p61_pool61Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0197 : BasePool := (.leaf ⟨((1465, 3130, 5570), (-202,
    -5689, 3250), (6386, -898, -1175)), 2, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0198 : BasePool := (.leaf ⟨((-4265, -3278, 3746), (2270,
    -5671, -2378), (4430, -250, 4825)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0199 : BasePool := (.node gPool5p61_pool61Part0197
    gPool5p61_pool61Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0200 : BasePool := (.leaf ⟨((-5335, -1966, 3262), (-770,
    6055, 2390), (-3730, 1562, -5159)), 2, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0201 : BasePool := (.leaf ⟨((1625, -982, 6274), (-3050,
    -5801, -118), (5570, -2890, -1895)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0202 : BasePool := (.node gPool5p61_pool61Part0200
    gPool5p61_pool61Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0203 : BasePool := (.node gPool5p61_pool61Part0199
    gPool5p61_pool61Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0204 : BasePool := (.node gPool5p61_pool61Part0196
    gPool5p61_pool61Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0205 : BasePool := (.leaf ⟨((-2633, -5794, 1570), (5294,
    -1433, 3590), (-2830, 2710, 5255)),
    3, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0206 : BasePool := (.leaf ⟨((-4391, -2638, 4090), (-530,
    5735, 3130), (-4838, 1766, -4055)), 3, 1,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0207 : BasePool := (.node gPool5p61_pool61Part0205
    gPool5p61_pool61Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0208 : BasePool := (.leaf ⟨((6167, -1394, 1730), (-2194,
    -3017, 5390), (-350, -5650, -3305)), 3,
    1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0209 : BasePool := (.leaf ⟨((-2681, -1210, -5858), (4858,
    3305, -2906), (3490, -5530, -455)), 3, 2,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0210 : BasePool := (.node gPool5p61_pool61Part0208
    gPool5p61_pool61Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0211 : BasePool := (.node gPool5p61_pool61Part0207
    gPool5p61_pool61Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0212 : BasePool := (.leaf ⟨((5753, -3050, -754), (-3110,
    -5305, -2270), (446, 2350,
    -6103)), 3, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0213 : BasePool := (.leaf ⟨((3479, 4690, 2978), (-5522,
    3305, 1246), (-610, -3170,
    5705)), 3, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0214 : BasePool := (.node gPool5p61_pool61Part0212
    gPool5p61_pool61Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0215 : BasePool := (.leaf ⟨((2585, 5770, 1730), (6022,
    -2521, -590), (146, 1822,
    -6295)), 3, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0216 : BasePool := (.leaf ⟨((4279, 3278, 3730), (-4510,
    505,
    4730), (2078, -5654, 2585)),
    3, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0217 : BasePool := (.node gPool5p61_pool61Part0215
    gPool5p61_pool61Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0218 : BasePool := (.node gPool5p61_pool61Part0214
    gPool5p61_pool61Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0219 : BasePool := (.node gPool5p61_pool61Part0211
    gPool5p61_pool61Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0220 : BasePool := (.node gPool5p61_pool61Part0204
    gPool5p61_pool61Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0221 : BasePool := (.leaf ⟨((-233, -6406, -1370), (-106,
    -1367,
    6410), (-6550, 250, -55)), 3, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0222 : BasePool := (.leaf ⟨((-4121, -2722, -4310), (5090,
    -1895,
    -3670), (278, -5654, 3305)), 3, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0223 : BasePool := (.node gPool5p61_pool61Part0221
    gPool5p61_pool61Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0224 : BasePool := (.leaf ⟨((6215, -2078, -154), (2030,
    5929,
    1922), (-470, -1870, 6265)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0225 : BasePool := (.leaf ⟨((425, 2206, 6158), (-1570,
    6025,
    -2050),
    (-6350, -1342, 919)), 3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0226 : BasePool := (.node gPool5p61_pool61Part0224
    gPool5p61_pool61Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0227 : BasePool := (.node gPool5p61_pool61Part0223
    gPool5p61_pool61Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0228 : BasePool := (.leaf ⟨((695, 5230, 3890), (3250,
    3113,
    -4766), (-5650, 2434, -2263)), 3, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0229 : BasePool := (.leaf ⟨((5495, 3490, 770), (3410,
    -4697,
    -3046),
    (-1070, 2954, -5753)), 3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0230 : BasePool := (.node gPool5p61_pool61Part0228
    gPool5p61_pool61Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0231 : BasePool := (.leaf ⟨((-6265, 1498, 1214), (1030,
    6089,
    -2198), (-1630, -1910, -6055)), 3, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0232 : BasePool := (.leaf ⟨((-6439, -302, -1190), (1070,
    1735,
    -6230), (602, -6314, -1655)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0233 : BasePool := (.node gPool5p61_pool61Part0231
    gPool5p61_pool61Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0234 : BasePool := (.node gPool5p61_pool61Part0230
    gPool5p61_pool61Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0235 : BasePool := (.node gPool5p61_pool61Part0227
    gPool5p61_pool61Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0236 : BasePool := (.leaf ⟨((1415, -2030,
    6070), (5678, -2471, -2150), (2954, 5722, 1225)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0237 : BasePool := (.leaf ⟨((-2953, -5654, 1510),
    (3446, -3047, -4670), (4730, -1310, 4345)), 4, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0238 : BasePool := (.node gPool5p61_pool61Part0236
    gPool5p61_pool61Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0239 : BasePool := (.leaf ⟨((-5641, -3338, 70),
    (-3130, 5335, 2170), (-1162, 1834, -6185)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0240 : BasePool := (.leaf ⟨((-3577, -4886, -2510),
    (4486, -4327, 2030), (-3170, -610, 5705)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0241 : BasePool := (.node gPool5p61_pool61Part0239
    gPool5p61_pool61Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0242 : BasePool := (.node gPool5p61_pool61Part0238
    gPool5p61_pool61Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0243 : BasePool := (.leaf ⟨((-4135,
    -4730, 1870), (2662, 41, 5990), (-4334, 4538, 1895)), 4, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0244 : BasePool := (.leaf ⟨((5063, 4150,
    334), (3050, -4055, 4150), (2834, -3050, -5063)), 4, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0245 : BasePool := (.node gPool5p61_pool61Part0243
    gPool5p61_pool61Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0246 : BasePool := (.leaf ⟨((3575, 4570,
    -3050), (-5494, 2935, -2042), (-58, 3670, 5431)), 4, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0247 : BasePool := (.leaf ⟨((3767, -3890, 3694),
    (2770, -2455, -5410), (4594, 4670, 233)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0248 : BasePool := (.node gPool5p61_pool61Part0246
    gPool5p61_pool61Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0249 : BasePool := (.node gPool5p61_pool61Part0245
    gPool5p61_pool61Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0250 : BasePool := (.node gPool5p61_pool61Part0242
    gPool5p61_pool61Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0251 : BasePool := (.node gPool5p61_pool61Part0235
    gPool5p61_pool61Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0252 : BasePool := (.node gPool5p61_pool61Part0220
    gPool5p61_pool61Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0253 : BasePool := (.node gPool5p61_pool61Part0189
    gPool5p61_pool61Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0254 : BasePool := (.node gPool5p61_pool61Part0126
    gPool5p61_pool61Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0255 : BasePool := (.leaf ⟨((4871, -1190, 4222), (-1478,
    5495, 3254), (-4130, -3370, 3815)),
    4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0256 : BasePool := (.leaf ⟨((3911, -4730, 2302), (4198,
    4535, 2186), (-3170, 170, 5735)), 4, 3, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0257 : BasePool := (.node gPool5p61_pool61Part0255
    gPool5p61_pool61Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0258 : BasePool := (.leaf ⟨((6281, 142, 1870), (-1310,
    -4345, 4730), (1342, -4906, -4135)), 4, 4, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0259 : BasePool := (.leaf ⟨((-4535, 4730, 170), (4198,
    3911,
    3170), (2186, 2302, -5735)), 4, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0260 : BasePool := (.node gPool5p61_pool61Part0258
    gPool5p61_pool61Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0261 : BasePool := (.node gPool5p61_pool61Part0257
    gPool5p61_pool61Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0262 : BasePool := (.leaf ⟨((5623, -3214, 1010), (2414,
    2473, -5570), (2350, 5150, 3305)), 4, 4,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0263 : BasePool := (.leaf ⟨((-5353, -3746, -530), (3646,
    -5353, 1010), (-1010, 530, 6455)), 4, 4, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0264 : BasePool := (.node gPool5p61_pool61Part0262
    gPool5p61_pool61Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0265 : BasePool := (.leaf ⟨((5335, 770, -3730), (3682,
    599,
    5390), (974, -6482, 55)), 4, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0266 : BasePool := (.leaf ⟨((-455, -5530, -3490), (4810,
    2087, -3934), (4430, -2834, 3913)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0267 : BasePool := (.node gPool5p61_pool61Part0265
    gPool5p61_pool61Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0268 : BasePool := (.node gPool5p61_pool61Part0264
    gPool5p61_pool61Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0269 : BasePool := (.node gPool5p61_pool61Part0261
    gPool5p61_pool61Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0270 : BasePool := (.leaf ⟨((-1465, -6074, -1982),
    (-3130,
    2455, -5210), (5570, -218,
    -3449)), 4, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0271 : BasePool := (.leaf ⟨((-5735, 1454, 2822), (-3170,
    -2935, -4930), (170, -5678,
    3271)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0272 : BasePool := (.node gPool5p61_pool61Part0270
    gPool5p61_pool61Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0273 : BasePool := (.leaf ⟨((-5353, 3254, -1930), (3754,
    4153, -3410), (-470,
    -3890, -5255)), 1, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0274 : BasePool := (.leaf ⟨((-1625, 1930, 6050), (3754,
    -4745, 2522), (5122, 4090,
    71)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0275 : BasePool := (.node gPool5p61_pool61Part0273
    gPool5p61_pool61Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0276 : BasePool := (.node gPool5p61_pool61Part0272
    gPool5p61_pool61Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0277 : BasePool := (.leaf ⟨((-6281, -1310, -1342), (142,
    4345, -4906), (1870,
    -4730, -4135)), 2, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0278 : BasePool := (.leaf ⟨((5495, 770, 3490), (-2974,
    4535,
    3682), (-1982, -4670,
    4151)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0279 : BasePool := (.node gPool5p61_pool61Part0277
    gPool5p61_pool61Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0280 : BasePool := (.leaf ⟨((-6055, -1630, -1910), (1214,
    -6265, 1498), (-2198,
    1030, 6089)), 2, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0281 : BasePool := (.leaf ⟨((-3977, -5210, 86), (-4730,
    3655, 2690), (-2186, 1570,
    -5977)), 2, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0282 : BasePool := (.node gPool5p61_pool61Part0280
    gPool5p61_pool61Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0283 : BasePool := (.node gPool5p61_pool61Part0279
    gPool5p61_pool61Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0284 : BasePool := (.node gPool5p61_pool61Part0276
    gPool5p61_pool61Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0285 : BasePool := (.node gPool5p61_pool61Part0269
    gPool5p61_pool61Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0286 : BasePool := (.leaf ⟨((6215, -1370, -1570), (842,
    6169, -2050), (1906, 1742, 6025)), 3, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0287 : BasePool := (.leaf ⟨((-1609, 2662, -5770), (-5210,
    2855,
    2770), (3638, 5266, 1415)), 3, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0288 : BasePool := (.node gPool5p61_pool61Part0286
    gPool5p61_pool61Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0289 : BasePool := (.leaf ⟨((4515, -2880, 3780), (1008,
    -4515,
    -4644), (4644, 3780, -2667)), 0, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0290 : BasePool := (.leaf ⟨((6295, 1210, -1370), (1738,
    -2441,
    5830), (566, -5962, -2665)), 1, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0291 : BasePool := (.node gPool5p61_pool61Part0289
    gPool5p61_pool61Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0292 : BasePool := (.node gPool5p61_pool61Part0288
    gPool5p61_pool61Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0293 : BasePool := (.leaf ⟨((6457, 826, -770), (-826,
    407, -6490), (-770, 6490, 505)), 1, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0294 : BasePool := (.leaf ⟨((-6439, 1190, 302), (-602,
    -1655,
    -6314), (-1070, -6230, 1735)), 1, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0295 : BasePool := (.node gPool5p61_pool61Part0293
    gPool5p61_pool61Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0296 : BasePool := (.leaf ⟨((3575, -4570, 3050), (5494,
    2935,
    -2042), (58, 3670, 5431)), 1, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0297 : BasePool := (.leaf ⟨((-3815, -5330, 70), (-5326,
    3815, 218),
    (-218, 70, -6551)), 1, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0298 : BasePool := (.node gPool5p61_pool61Part0296
    gPool5p61_pool61Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0299 : BasePool := (.node gPool5p61_pool61Part0295
    gPool5p61_pool61Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0300 : BasePool := (.node gPool5p61_pool61Part0292
    gPool5p61_pool61Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0301 : BasePool := (.leaf ⟨((-4745, -4430, 910), (2626,
    -1625, 5782), (-3682, 4550, 2951)), 1, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0302 : BasePool := (.leaf ⟨((3479, 2978, -4690), (-610,
    5705,
    3170), (5522, -1246, 3305)), 1, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0303 : BasePool := (.node gPool5p61_pool61Part0301
    gPool5p61_pool61Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0304 : BasePool := (.leaf ⟨((5945, 2570, 1010), (1850,
    -1927,
    -5986), (-2050, 5714, -2473)), 1, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0305 : BasePool := (.leaf ⟨((1927, -5714, 2570), (-5986,
    -2473,
    -1010), (1850, -2050, -5945)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0306 : BasePool := (.node gPool5p61_pool61Part0304
    gPool5p61_pool61Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0307 : BasePool := (.node gPool5p61_pool61Part0303
    gPool5p61_pool61Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0308 : BasePool := (.leaf ⟨((4391, -2350, -4262),
    (-862, -6025, 2434), (-4790, -1070, -4345)), 2, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0309 : BasePool := (.leaf ⟨((-505, 770, 6490), (6446,
    -1015, 622), (1078, 6430, -679)), 2, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0310 : BasePool := (.node gPool5p61_pool61Part0308
    gPool5p61_pool61Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0311 : BasePool := (.leaf ⟨((3575, -4570, -3050), (-1594,
    -4345, 4642), (-5258, -1790, -3481)), 2, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0312 : BasePool := (.leaf ⟨((-4345, 4870, -610), (4474,
    4265,
    2182), (2018, 1030, -6151)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0313 : BasePool := (.node gPool5p61_pool61Part0311
    gPool5p61_pool61Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0314 : BasePool := (.node gPool5p61_pool61Part0310
    gPool5p61_pool61Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0315 : BasePool := (.node gPool5p61_pool61Part0307
    gPool5p61_pool61Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0316 : BasePool := (.node gPool5p61_pool61Part0300
    gPool5p61_pool61Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0317 : BasePool := (.node gPool5p61_pool61Part0285
    gPool5p61_pool61Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0318 : BasePool := (.leaf ⟨((5767, -250, 3106), (3110,
    55,
    -5770), (194, 6550, 167)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0319 : BasePool := (.leaf ⟨((-5095,
    -1370, 3890), (-1654, -4985, -3922), (3778, -4030, 3529)), 3, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0320 : BasePool := (.node gPool5p61_pool61Part0318
    gPool5p61_pool61Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0321 : BasePool := (.leaf ⟨((4615, 1430, -4430), (554,
    6025,
    2522), (4622, -2150, 4121)), 3, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0322 : BasePool := (.leaf ⟨((-4361,
    4550, -1802), (902, -1625, -6286), (-4810, -4430, 455)), 3, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0323 : BasePool := (.node gPool5p61_pool61Part0321
    gPool5p61_pool61Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0324 : BasePool := (.node gPool5p61_pool61Part0320
    gPool5p61_pool61Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0325 : BasePool := (.leaf ⟨((-1703, -5650, 2854), (6110,
    -695, 2270), (-1654, 3250, 5447)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0326 : BasePool := (.leaf ⟨((-4391, -4090, 2638), (4838,
    -4055, 1766), (530, 3130, 5735)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0327 : BasePool := (.node gPool5p61_pool61Part0325
    gPool5p61_pool61Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0328 : BasePool := (.leaf ⟨((-3325, 5320, -1900), (5624,
    3325, -532), (532, -1900, -6251)), 3, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0329 : BasePool := (.leaf ⟨((-6455, -530, 1010), (1030,
    -215, 6470), (-490, 6530, 295)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0330 : BasePool := (.node gPool5p61_pool61Part0328
    gPool5p61_pool61Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0331 : BasePool := (.node gPool5p61_pool61Part0327
    gPool5p61_pool61Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0332 : BasePool := (.node gPool5p61_pool61Part0324
    gPool5p61_pool61Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0333 : BasePool := (.leaf ⟨((6391, 910, 1138), (638,
    2855,
    -5866), (-1310, 5830, 2695)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0334 : BasePool := (.leaf ⟨((2167, -4130, 4606), (-5950,
    -55, 2750), (-1694, -5090, -3767)), 1, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0335 : BasePool := (.node gPool5p61_pool61Part0333
    gPool5p61_pool61Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0336 : BasePool := (.leaf ⟨((-6263, -866, -1730), (-734,
    6487, -590), (1790, -370, -6295)), 1, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0337 : BasePool := (.leaf ⟨((-1063, 6410, -866), (-170,
    -905, -6490), (-6466, -1030, 313)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0338 : BasePool := (.node gPool5p61_pool61Part0336
    gPool5p61_pool61Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0339 : BasePool := (.node gPool5p61_pool61Part0335
    gPool5p61_pool61Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0340 : BasePool := (.leaf ⟨((-5735, -530, 3130), (-2434,
    -3415, -5038), (2038, -5570, 2791)), 1, 3,
    20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0341 : BasePool := (.leaf ⟨((-2233, -5950, 1606), (3730,
    55,
    5390), (-4906, 2750, 3367)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0342 : BasePool := (.node gPool5p61_pool61Part0340
    gPool5p61_pool61Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0343 : BasePool := (.leaf ⟨((-3143, -550, -5726), (1910,
    6055, -1630), (5426, -2450, -2743)), 3, 3, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0344 : BasePool := (.leaf ⟨((2461, -3220, 5152), (-3220,
    -5405, -1840), (5152, -1840, -3611)), 3, 3, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0345 : BasePool := (.node gPool5p61_pool61Part0343
    gPool5p61_pool61Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0346 : BasePool := (.node gPool5p61_pool61Part0342
    gPool5p61_pool61Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0347 : BasePool := (.node gPool5p61_pool61Part0339
    gPool5p61_pool61Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0348 : BasePool := (.node gPool5p61_pool61Part0332
    gPool5p61_pool61Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0349 : BasePool := (.leaf ⟨((41, -470, -6538), (-2038,
    -6215, 434), (-6230,
    2030, -185)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0350 : BasePool := (.leaf ⟨((-2057, -5126, -3530),
    (-3974,
    3943, -3410), (4790,
    1070, -4345)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0351 : BasePool := (.node gPool5p61_pool61Part0349
    gPool5p61_pool61Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0352 : BasePool := (.leaf ⟨((2009, -5450, 3038), (-4138,
    1225, 4934), (-4670,
    -3430, -3065)), 3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0353 : BasePool := (.leaf ⟨((2855, 4030, 4310), (-4226,
    -1945, 4618), (4118, -4790,
    1751)), 3, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0354 : BasePool := (.node gPool5p61_pool61Part0352
    gPool5p61_pool61Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0355 : BasePool := (.node gPool5p61_pool61Part0351
    gPool5p61_pool61Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0356 : BasePool := (.leaf ⟨((-6185, -1246, -1778), (2030,
    -1415, -6070),
    (770, -6278, 1721)), 3, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0357 : BasePool := (.leaf ⟨((-3575, -3250, -4430),
    (-5182,
    3751, 1430), (1826,
    4282, -4615)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0358 : BasePool := (.node gPool5p61_pool61Part0356
    gPool5p61_pool61Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0359 : BasePool := (.leaf ⟨((-5465, 2330, 2770), (1258,
    -3481, 5410), (3394,
    5042, 2455)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0360 : BasePool := (.leaf ⟨((-295, 4690, -4570), (1358,
    4519, 4550), (6406, -742,
    -1175)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0361 : BasePool := (.node gPool5p61_pool61Part0359
    gPool5p61_pool61Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0362 : BasePool := (.node gPool5p61_pool61Part0358
    gPool5p61_pool61Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0363 : BasePool := (.node gPool5p61_pool61Part0355
    gPool5p61_pool61Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0364 : BasePool := (.leaf ⟨((631, 6470, -842), (4342,
    215,
    4906),
    (4870, -1030, -4265)), 3, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0365 : BasePool := (.leaf ⟨((-1349, -1520, 6232), (5168,
    3515, 1976),
    (-3800, 5320, 475)), 1, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0366 : BasePool := (.node gPool5p61_pool61Part0364
    gPool5p61_pool61Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0367 : BasePool := (.leaf ⟨((3909, -5040, 1512), (-5040,
    -3045, 2880),
    (-1512, -2880, -5691)), 0, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0368 : BasePool := (.leaf ⟨((5063, 4034, -1030), (1966,
    -887, 6190), (3670,
    -5090, -1895)), 1, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0369 : BasePool := (.node gPool5p61_pool61Part0367
    gPool5p61_pool61Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0370 : BasePool := (.node gPool5p61_pool61Part0366
    gPool5p61_pool61Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0371 : BasePool := (.leaf ⟨((7, -4274, -4970), (5074,
    -3143,
    2710), (-4150, -3850, 3305)), 1, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0372 : BasePool := (.leaf ⟨((-4871, -1778, -4010), (2050,
    4375,
    -4430), (3878, -4546, -2695)), 1, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0373 : BasePool := (.node gPool5p61_pool61Part0371
    gPool5p61_pool61Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0374 : BasePool := (.leaf ⟨((4727, -2350, -3886), (-2750,
    -5945, 250), (-3614, 1450, -5273)), 1, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0375 : BasePool := (.leaf ⟨((-1945, 5810, 2330), (-350,
    -2537,
    6034), (6250, 1666, 1063)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0376 : BasePool := (.node gPool5p61_pool61Part0374
    gPool5p61_pool61Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0377 : BasePool := (.node gPool5p61_pool61Part0373
    gPool5p61_pool61Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0378 : BasePool := (.node gPool5p61_pool61Part0370
    gPool5p61_pool61Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0379 : BasePool := (.node gPool5p61_pool61Part0363
    gPool5p61_pool61Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0380 : BasePool := (.node gPool5p61_pool61Part0348
    gPool5p61_pool61Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0381 : BasePool := (.node gPool5p61_pool61Part0317
    gPool5p61_pool61Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0382 : BasePool := (.leaf ⟨((-4745, 2998, -3386), (4310,
    1511, -4702), (-1370, -5630, -3065)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0383 : BasePool := (.leaf ⟨((-2935, 422, 5846), (4570,
    -3929, 2578), (3670, 5230, 1465)), 1, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0384 : BasePool := (.node gPool5p61_pool61Part0382
    gPool5p61_pool61Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0385 : BasePool := (.leaf ⟨((-2345, 3370, 5110), (790,
    5593,
    -3326), (-6070, -574, -2407)), 1, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0386 : BasePool := (.leaf ⟨((2345, -6070, -790), (5110,
    2407, -3326), (3370, 574, 5593)), 1, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0387 : BasePool := (.node gPool5p61_pool61Part0385
    gPool5p61_pool61Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0388 : BasePool := (.node gPool5p61_pool61Part0384
    gPool5p61_pool61Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0389 : BasePool := (.leaf ⟨((5945, -250, 2750), (1850,
    5207,
    -3526), (-2050, 3974, 4793)), 1, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0390 : BasePool := (.leaf ⟨((-5255, -1958, 3394), (-3590,
    4681, -2858), (-1570, -4150, -4825)), 1, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0391 : BasePool := (.node gPool5p61_pool61Part0389
    gPool5p61_pool61Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0392 : BasePool := (.leaf ⟨((3751, -1430, -5182), (-4282,
    -4615, -1826), (-3250, 4430, -3575)), 2, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0393 : BasePool := (.leaf ⟨((-5063, -3050, 2834), (-4150,
    4055, -3050), (-334, -4150, -5063)), 2, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0394 : BasePool := (.node gPool5p61_pool61Part0392
    gPool5p61_pool61Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0395 : BasePool := (.node gPool5p61_pool61Part0391
    gPool5p61_pool61Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0396 : BasePool := (.node gPool5p61_pool61Part0388
    gPool5p61_pool61Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0397 : BasePool := (.leaf ⟨((-2471, -2150, 5678), (-5722,
    -1225, -2954), (2030, -6070,
    -1415)), 2, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0398 : BasePool := (.leaf ⟨((6343, -1370, 926), (1510,
    6295,
    -1030), (-674, 1210, 6407)),
    2, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0399 : BasePool := (.node gPool5p61_pool61Part0397
    gPool5p61_pool61Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0400 : BasePool := (.leaf ⟨((1895, -6274, 118), (5570,
    1625,
    -3050), (2890, 982, 5801)),
    2, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0401 : BasePool := (.leaf ⟨((-6185, -1778, -1246), (770,
    1721, -6278), (2030, -6070, -1415)), 2,
    6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0402 : BasePool := (.node gPool5p61_pool61Part0400
    gPool5p61_pool61Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0403 : BasePool := (.node gPool5p61_pool61Part0399
    gPool5p61_pool61Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0404 : BasePool := (.leaf ⟨((-775, 1394, 6358), (-4930,
    4055, -1490), (-4250, -4958,
    569)), 2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0405 : BasePool := (.leaf ⟨((6295, 1738, 566), (-1210,
    2441,
    5962), (1370, -5830, 2665)), 2,
    6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0406 : BasePool := (.node gPool5p61_pool61Part0404
    gPool5p61_pool61Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0407 : BasePool := (.leaf ⟨((-233, -4594, -4670), (3694,
    3767, -3890), (5410, -2770, 2455)),
    3, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0408 : BasePool := (.leaf ⟨((1591, 338, -6350), (6110,
    -1895, 1430), (-1762, -6266, -775)), 3, 1,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0409 : BasePool := (.node gPool5p61_pool61Part0407
    gPool5p61_pool61Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0410 : BasePool := (.node gPool5p61_pool61Part0406
    gPool5p61_pool61Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0411 : BasePool := (.node gPool5p61_pool61Part0403
    gPool5p61_pool61Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0412 : BasePool := (.node gPool5p61_pool61Part0396
    gPool5p61_pool61Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0413 : BasePool := (.leaf ⟨((-359, 5990, 2638), (3338,
    -2105, 5234),
    (5630, 1630, -2935)), 3, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0414 : BasePool := (.leaf ⟨((-4871, 4010, -1778), (3878,
    2695, -4546),
    (-2050, -4430, -4375)), 3, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0415 : BasePool := (.node gPool5p61_pool61Part0413
    gPool5p61_pool61Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0416 : BasePool := (.leaf ⟨((5735, -3170, 170), (1454,
    2935,
    5678),
    (-2822, -4930, 3271)), 3, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0417 : BasePool := (.leaf ⟨((-4745, 4430, 910), (-2626,
    -1625, -5782),
    (-3682, -4550, 2951)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0418 : BasePool := (.node gPool5p61_pool61Part0416
    gPool5p61_pool61Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0419 : BasePool := (.node gPool5p61_pool61Part0415
    gPool5p61_pool61Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0420 : BasePool := (.leaf ⟨((-601, -350, 6518), (6418,
    -1225, 526), (1190, 6430, 455)), 3, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0421 : BasePool := (.leaf ⟨((4985, -4130, -1030), (2402,
    4039,
    -4570), (3514, 3098, 4585)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0422 : BasePool := (.node gPool5p61_pool61Part0420
    gPool5p61_pool61Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0423 : BasePool := (.leaf ⟨((-1399, 6382, 530), (3250,
    1175,
    -5570), (-5518, -926, -3415)), 3, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0424 : BasePool := (.leaf ⟨((-2455, 2290, 5630), (5762,
    2809,
    1370), (-1934, 5462, -3065)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0425 : BasePool := (.node gPool5p61_pool61Part0423
    gPool5p61_pool61Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0426 : BasePool := (.node gPool5p61_pool61Part0422
    gPool5p61_pool61Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0427 : BasePool := (.node gPool5p61_pool61Part0419
    gPool5p61_pool61Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0428 : BasePool := (.leaf ⟨((-4457, 3326,
    -3470), (4226, 457, -4990), (-2290, -5630, -2455)), 3, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0429 : BasePool := (.leaf ⟨((-1927, 5986,
    1850), (-5714, -2473, 2050), (2570, -1010, 5945)), 3, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0430 : BasePool := (.node gPool5p61_pool61Part0428
    gPool5p61_pool61Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0431 : BasePool := (.leaf ⟨((-6185,
    1694, -1358), (-770, -5545, -3410), (-2030, -3058, 5431)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0432 : BasePool := (.leaf ⟨((-55, 3730,
    5390), (-5950, 2233, -1606), (-2750, -4906, 3367)), 3, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0433 : BasePool := (.node gPool5p61_pool61Part0431
    gPool5p61_pool61Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0434 : BasePool := (.node gPool5p61_pool61Part0430
    gPool5p61_pool61Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0435 : BasePool := (.leaf ⟨((-3815, -4306, 3142), (-4130,
    -55, -5090), (3370, -4942, -2681)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0436 : BasePool := (.leaf ⟨((6455, 226, 1118), (530,
    5095,
    -4090), (-1010, 4118, 4999)), 3, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0437 : BasePool := (.node gPool5p61_pool61Part0435
    gPool5p61_pool61Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0438 : BasePool := (.leaf ⟨((-2855, 4310, 4030), (-5210,
    -3943, 526), (2770, -2974, 5143)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0439 : BasePool := (.leaf ⟨((1975, -3694, -5042), (1570,
    -4825, 4150), (-6050, -2458, -569)), 3, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0440 : BasePool := (.node gPool5p61_pool61Part0438
    gPool5p61_pool61Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0441 : BasePool := (.node gPool5p61_pool61Part0437
    gPool5p61_pool61Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0442 : BasePool := (.node gPool5p61_pool61Part0434
    gPool5p61_pool61Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0443 : BasePool := (.node gPool5p61_pool61Part0427
    gPool5p61_pool61Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0444 : BasePool := (.node gPool5p61_pool61Part0412
    gPool5p61_pool61Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0445 : BasePool := (.leaf ⟨((-6313, -1430, -1034), (1430,
    -1895, -6110), (1034,
    -6110, 2137)), 4, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0446 : BasePool := (.leaf ⟨((55, 4130, 5090), (4306,
    3815,
    -3142), (-4942, 3370,
    -2681)), 4, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0447 : BasePool := (.node gPool5p61_pool61Part0445
    gPool5p61_pool61Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0448 : BasePool := (.leaf ⟨((5353, -1930, 3254), (470,
    -5255, -3890), (3754, 3410,
    -4153)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0449 : BasePool := (.leaf ⟨((2521, 590, -6022), (-1822,
    6295, -146), (5770, 1730, 2585)),
    4, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0450 : BasePool := (.node gPool5p61_pool61Part0448
    gPool5p61_pool61Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0451 : BasePool := (.node gPool5p61_pool61Part0447
    gPool5p61_pool61Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0452 : BasePool := (.leaf ⟨((-6361, 1570, 202), (-1202,
    -5335, 3614), (1030, 3470,
    5465)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0453 : BasePool := (.leaf ⟨((6455, 1030, 490), (-1126,
    5305,
    3682), (182, -3710, 5401)), 4,
    2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0454 : BasePool := (.node gPool5p61_pool61Part0452
    gPool5p61_pool61Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0455 : BasePool := (.leaf ⟨((-3815, 5330, -70), (5326,
    3815,
    218), (218, 70, -6551)), 4, 2,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0456 : BasePool := (.leaf ⟨((2695, -5230, -2890), (-2194,
    -3815, 4858), (-5558, -1030, -3319)), 4, 2, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0457 : BasePool := (.node gPool5p61_pool61Part0455
    gPool5p61_pool61Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0458 : BasePool := (.node gPool5p61_pool61Part0454
    gPool5p61_pool61Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0459 : BasePool := (.node gPool5p61_pool61Part0451
    gPool5p61_pool61Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0460 : BasePool := (.leaf ⟨((-5161, -590, -3998), (3698,
    -3305, -4286), (-1630,
    -5630, 2935)), 4, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0461 : BasePool := (.leaf ⟨((-1511, 6350, 602), (5998,
    1625,
    -2086), (-2170, 70,
    -6185)), 4, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0462 : BasePool := (.node gPool5p61_pool61Part0460
    gPool5p61_pool61Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0463 : BasePool := (.leaf ⟨((2567, -5990, 706), (-2890,
    -1895, -5570), (5294,
    1870, -3383)), 4, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0464 : BasePool := (.leaf ⟨((-2233, 3730, 4906), (-5950,
    55,
    -2750), (-1606, -5390,
    3367)), 4, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0465 : BasePool := (.node gPool5p61_pool61Part0463
    gPool5p61_pool61Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0466 : BasePool := (.node gPool5p61_pool61Part0462
    gPool5p61_pool61Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0467 : BasePool := (.leaf ⟨((6265, 470, -1870), (154,
    6215,
    2078), (1922,
    -2030, 5929)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0468 : BasePool := (.leaf ⟨((4039, -4270, -2902), (5102,
    3865, 1414), (790, -3130,
    5705)), 4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0469 : BasePool := (.node gPool5p61_pool61Part0467
    gPool5p61_pool61Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0470 : BasePool := (.leaf ⟨((-6295, 370, -1790), (1826,
    985,
    -6218), (-82, -6470,
    -1049)), 4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0471 : BasePool := (.leaf ⟨((3017, -5306, -2390), (4906,
    3767, -2170), (3130, -790,
    5705)), 4, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0472 : BasePool := (.node gPool5p61_pool61Part0470
    gPool5p61_pool61Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0473 : BasePool := (.node gPool5p61_pool61Part0469
    gPool5p61_pool61Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0474 : BasePool := (.node gPool5p61_pool61Part0466
    gPool5p61_pool61Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0475 : BasePool := (.node gPool5p61_pool61Part0459
    gPool5p61_pool61Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0476 : BasePool := (.leaf ⟨((3305, -3110, -4730), (-1850,
    4583, -4306), (5350, 3506, 1433)), 4, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0477 : BasePool := (.leaf ⟨((6455, 1030, 490), (490,
    -5047,
    4154), (1030, -4054, -5047)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0478 : BasePool := (.node gPool5p61_pool61Part0476
    gPool5p61_pool61Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0479 : BasePool := (.leaf ⟨((-5945, -1450, -2350), (250,
    5273, -3886), (2750, -3614, -4727)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0480 : BasePool := (.leaf ⟨((4265, 4906, -842), (1030,
    215,
    6470), (4870, -4342, -631)), 4, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0481 : BasePool := (.node gPool5p61_pool61Part0479
    gPool5p61_pool61Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0482 : BasePool := (.node gPool5p61_pool61Part0478
    gPool5p61_pool61Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0483 : BasePool := (.leaf ⟨((-5945, 1010, 2570),
    (-2050, 2473, -5714), (-1850, -5986, -1927)), 4, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0484 : BasePool := (.leaf ⟨((4535, -2702, 3886),
    (-770, 4889, 4298), (-4670, -3430, 3065)), 4, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0485 : BasePool := (.node gPool5p61_pool61Part0483
    gPool5p61_pool61Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0486 : BasePool := (.leaf ⟨((3325, 4712,
    -3116), (3800, -4541, -2812), (-4180, -380, -5035)), 3, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0487 : BasePool := (.leaf ⟨((-4055, -4090,
    -3130), (1490, -4745, 4270), (-4930, 1930, 3865)), 4, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0488 : BasePool := (.node gPool5p61_pool61Part0486
    gPool5p61_pool61Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0489 : BasePool := (.node gPool5p61_pool61Part0485
    gPool5p61_pool61Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0490 : BasePool := (.node gPool5p61_pool61Part0482
    gPool5p61_pool61Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0491 : BasePool := (.leaf ⟨((-2759, -5462, 2350), (310,
    2455, 6070), (-5938, 2666, -775)), 1, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0492 : BasePool := (.leaf ⟨((-2953, 5654, -1510), (-3446,
    -3047, -4670), (-4730, -1310, 4345)), 1, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0493 : BasePool := (.node gPool5p61_pool61Part0491
    gPool5p61_pool61Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0494 : BasePool := (.leaf ⟨((-2681, 3490, -4858), (-5858,
    -455, 2906), (1210, 5530, 3305)), 2, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0495 : BasePool := (.leaf ⟨((-4871, -2050, -3878), (1778,
    4375, -4546), (4010, -4430, -2695)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0496 : BasePool := (.node gPool5p61_pool61Part0494
    gPool5p61_pool61Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0497 : BasePool := (.node gPool5p61_pool61Part0493
    gPool5p61_pool61Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0498 : BasePool := (.leaf ⟨((-3305, 3170, 4690), (-1246,
    -5705, 2978), (5522, 610, 3479)), 3, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0499 : BasePool := (.leaf ⟨((5255, -3890, 470), (-898,
    -1961, -6190), (3814, 4898, -2105)), 3, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0500 : BasePool := (.node gPool5p61_pool61Part0498
    gPool5p61_pool61Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0501 : BasePool := (.leaf ⟨((4745, 2998, 3386), (-4310,
    1511, 4702), (1370, -5630, 3065)), 3, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0502 : BasePool := (.leaf ⟨((-4745, -3682, 2626), (910,
    2951, 5782), (-4430, 4550, -1625)), 3, 6, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0503 : BasePool := (.node gPool5p61_pool61Part0501
    gPool5p61_pool61Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0504 : BasePool := (.node gPool5p61_pool61Part0500
    gPool5p61_pool61Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0505 : BasePool := (.node gPool5p61_pool61Part0497
    gPool5p61_pool61Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0506 : BasePool := (.node gPool5p61_pool61Part0490
    gPool5p61_pool61Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0507 : BasePool := (.node gPool5p61_pool61Part0475
    gPool5p61_pool61Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0508 : BasePool := (.node gPool5p61_pool61Part0444
    gPool5p61_pool61Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0509 : BasePool := (.node gPool5p61_pool61Part0381
    gPool5p61_pool61Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p61_pool61Part0510 : BasePool := (.node gPool5p61_pool61Part0254
    gPool5p61_pool61Part0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool5p61_pool61Part0510

theorem pool61_ok : poolValid 19 23 dirs19 dirs23 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
