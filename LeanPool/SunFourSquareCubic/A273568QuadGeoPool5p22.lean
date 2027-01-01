/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p22 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool22` for the quad geo pool5p22 case. -/
noncomputable abbrev gPool5p22_pool22_part_0000 : BasePool := (.leaf ⟨((1557, 5124, 3780), (-6300,
    675, 1680), (924, -4032, 5085)), 0, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0001 : BasePool := (.leaf ⟨((-5355, -3060, 2220), (2316,
    387,
    6120), (-2988, 5784, 765)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0002 : BasePool := (.node gPool5p22_pool22_part_0000
    gPool5p22_pool22_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0003 : BasePool := (.leaf ⟨((-4677, -4464, -1080), (720,
    -2235,
    6120), (-4536, 4248, 2085)), 0, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0004 : BasePool := (.leaf ⟨((1125, 4800, -4320), (6336,
    27,
    1680),
    (1248, -4464, -4635)), 0, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0005 : BasePool := (.node gPool5p22_pool22_part_0003
    gPool5p22_pool22_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0006 : BasePool := (.node gPool5p22_pool22_part_0002
    gPool5p22_pool22_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0007 : BasePool := (.leaf ⟨((765, -6420, -1080), (-3564,
    -1323, 5340), (-5448, -36, -3645)), 0, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0008 : BasePool := (.leaf ⟨((4635, 4320, 1680), (-3936,
    4923,
    -1800), (-2448, 264, 6075)), 0, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0009 : BasePool := (.node gPool5p22_pool22_part_0007
    gPool5p22_pool22_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0010 : BasePool := (.leaf ⟨((-387, -5784, 3060), (6120,
    765,
    2220), (-2316, 2988, 5355)), 0, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0011 : BasePool := (.leaf ⟨((4395, 3780, -3060), (-4860,
    3261, -2952),
    (-180, 4248, 4989)), 0, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0012 : BasePool := (.node gPool5p22_pool22_part_0010
    gPool5p22_pool22_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0013 : BasePool := (.node gPool5p22_pool22_part_0009
    gPool5p22_pool22_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0014 : BasePool := (.node gPool5p22_pool22_part_0006
    gPool5p22_pool22_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0015 : BasePool := (.leaf ⟨((1155, -5940, -2520),
    (-5940, 21, -2772), (2520, 2772, -5379)), 0, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0016 : BasePool := (.leaf ⟨((405, -5340, 3780), (4860,
    2781, 3408), (-4380, 2592, 4131)), 0, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0017 : BasePool := (.node gPool5p22_pool22_part_0015
    gPool5p22_pool22_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0018 : BasePool := (.leaf ⟨((6165, 2196, -372), (2220,
    -6147, 504), (-180, -600, -6525)), 0, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0019 : BasePool := (.leaf ⟨((5085, 2016, -3612), (-1680,
    6237,
    1116), (3780, 60, 5355)), 0, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0020 : BasePool := (.node gPool5p22_pool22_part_0018
    gPool5p22_pool22_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0021 : BasePool := (.node gPool5p22_pool22_part_0017
    gPool5p22_pool22_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0022 : BasePool := (.leaf ⟨((1755, 3960, -4920), (-4920,
    4059, 1512), (3960, 3288, 4059)), 0, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0023 : BasePool := (.leaf ⟨((-3435, 5364, -1548), (180,
    1923,
    6264), (5580, 3240, -1155)), 0, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0024 : BasePool := (.node gPool5p22_pool22_part_0022
    gPool5p22_pool22_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0025 : BasePool := (.leaf ⟨((2115, 5892, 1944), (3780,
    405,
    -5340), (-4920, 2844, -3267)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0026 : BasePool := (.leaf ⟨((-2205, 4908, -3744), (5580,
    3285,
    1020), (2640, -2844, -5283)), 0, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0027 : BasePool := (.node gPool5p22_pool22_part_0025
    gPool5p22_pool22_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0028 : BasePool := (.node gPool5p22_pool22_part_0024
    gPool5p22_pool22_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0029 : BasePool := (.node gPool5p22_pool22_part_0021
    gPool5p22_pool22_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0030 : BasePool := (.node gPool5p22_pool22_part_0014
    gPool5p22_pool22_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0031 : BasePool := (.leaf ⟨((-405,
    -6420, 1260), (-180, -1251, -6432), (6540, -432, -99)), 0, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0032 : BasePool := (.leaf ⟨((3555, 3852,
    -3936), (-2220, -3285, -5220), (-5040, 4164, -477)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0033 : BasePool := (.node gPool5p22_pool22_part_0031
    gPool5p22_pool22_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0034 : BasePool := (.leaf ⟨((-2205,
    5460, -2880), (5940, 2709, 588), (1680, -2412, -5859)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0035 : BasePool := (.leaf ⟨((-1721, -1778,
    6070), (770, 6185, 2030), (-6278, 1246, -1415)), 1, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0036 : BasePool := (.node gPool5p22_pool22_part_0034
    gPool5p22_pool22_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0037 : BasePool := (.node gPool5p22_pool22_part_0033
    gPool5p22_pool22_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0038 : BasePool := (.leaf ⟨((985,
    5830, 2830), (-6442, 569, 1070), (706, -2942, 5815)), 1, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0039 : BasePool := (.leaf ⟨((1975, 6250, 70),
    (-5782, 1799, 2510), (2374, -818, 6055)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0040 : BasePool := (.node gPool5p22_pool22_part_0038
    gPool5p22_pool22_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0041 : BasePool := (.leaf ⟨((-3577, 4514, -3130),
    (-686, -4073, -5090), (-5450, -2450, 2695)), 1, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0042 : BasePool := (.leaf ⟨((887, 1766, -6250), (-566,
    -6263, -1850), (-6470, 790, -695)), 1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0043 : BasePool := (.node gPool5p22_pool22_part_0041
    gPool5p22_pool22_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0044 : BasePool := (.node gPool5p22_pool22_part_0040
    gPool5p22_pool22_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0045 : BasePool := (.node gPool5p22_pool22_part_0037
    gPool5p22_pool22_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0046 : BasePool := (.leaf ⟨((-7, 1274,
    -6430), (2374, -5993, -1190), (-6110, -2330, -455)), 1, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0047 : BasePool := (.leaf ⟨((377, 6386,
    1430), (5714, 377, -3190), (-3190, 1430, -5545)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0048 : BasePool := (.node gPool5p22_pool22_part_0046
    gPool5p22_pool22_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0049 : BasePool := (.leaf ⟨((5255, 3590,
    -1570), (1958, -4681, -4150), (-3394, 2858, -4825)), 1, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0050 : BasePool := (.leaf ⟨((1001, -3682,
    5330), (6350, 1625, -70), (-1282, 5174, 3815)), 1, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0051 : BasePool := (.node gPool5p22_pool22_part_0049
    gPool5p22_pool22_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0052 : BasePool := (.node gPool5p22_pool22_part_0048
    gPool5p22_pool22_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0053 : BasePool := (.leaf ⟨((4007,
    -4774, 2030), (-3626, -743, 5410), (-3710, -4430, -3095)), 1, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0054 : BasePool := (.leaf ⟨((887,
    -5734, 3050), (5734, 2137, 2350), (-3050, 2350, 5305)), 1, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0055 : BasePool := (.node gPool5p22_pool22_part_0053
    gPool5p22_pool22_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0056 : BasePool := (.leaf ⟨((4793,
    3974, -2050), (3526, -5207, -1850), (-2750, 250, -5945)), 1, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0057 : BasePool := (.leaf ⟨((-4121,
    -5090, -278), (2722, -1895, -5654), (4310, -3670, 3305)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0058 : BasePool := (.node gPool5p22_pool22_part_0056
    gPool5p22_pool22_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0059 : BasePool := (.node gPool5p22_pool22_part_0055
    gPool5p22_pool22_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0060 : BasePool := (.node gPool5p22_pool22_part_0052
    gPool5p22_pool22_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0061 : BasePool := (.node gPool5p22_pool22_part_0045
    gPool5p22_pool22_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0062 : BasePool := (.node gPool5p22_pool22_part_0030
    gPool5p22_pool22_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0063 : BasePool := (.leaf ⟨((-5305, -1030, 3710), (-1126,
    6455, 182), (-3682, -490, -5401)),
    1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0064 : BasePool := (.leaf ⟨((5273, -250, -3886), (1450,
    -5945, 2350), (-3614, -2750, -4727)), 1, 2,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0065 : BasePool := (.node gPool5p22_pool22_part_0063
    gPool5p22_pool22_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0066 : BasePool := (.leaf ⟨((3929, -5230, 422), (-2578,
    -1465, 5846), (-4570, -3670, -2935)), 1,
    2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0067 : BasePool := (.leaf ⟨((2183, -3190, 5294), (-4870,
    -4345, -610), (3806, -3730, -3817)), 1, 2, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0068 : BasePool := (.node gPool5p22_pool22_part_0066
    gPool5p22_pool22_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0069 : BasePool := (.node gPool5p22_pool22_part_0065
    gPool5p22_pool22_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0070 : BasePool := (.leaf ⟨((-1225, -3430, 5450), (5354,
    -3625, -1078), (3578, 4250, 3479)),
    1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0071 : BasePool := (.leaf ⟨((1639, -4670, -4298), (4802,
    3815, -2314), (4150, -2570, 4375)), 1, 2,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0072 : BasePool := (.node gPool5p22_pool22_part_0070
    gPool5p22_pool22_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0073 : BasePool := (.leaf ⟨((2791, -5570, 2038), (5038,
    3415, 2434), (-3130, 530, 5735)), 1, 2,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0074 : BasePool := (.leaf ⟨((-2857, 4730, -3526), (4730,
    -505, -4510), (-3526, -4510, -3193)), 1, 2, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0075 : BasePool := (.node gPool5p22_pool22_part_0073
    gPool5p22_pool22_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0076 : BasePool := (.node gPool5p22_pool22_part_0072
    gPool5p22_pool22_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0077 : BasePool := (.node gPool5p22_pool22_part_0069
    gPool5p22_pool22_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0078 : BasePool := (.leaf ⟨((601, 2830, -5882), (-6382,
    -985, -1126), (-1370, 5830,
    2665)), 1, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0079 : BasePool := (.leaf ⟨((1591, -4430, -4562), (5762,
    -985, 2966), (-2690, -4730,
    3655)), 1, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0080 : BasePool := (.node gPool5p22_pool22_part_0078
    gPool5p22_pool22_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0081 : BasePool := (.leaf ⟨((-233, -1370, 6406), (6550,
    55,
    250), (-106, 6410,
    1367)), 1, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0082 : BasePool := (.leaf ⟨((1703, -5650, -2854), (6110,
    695, 2270), (-1654, -3250,
    5447)), 1, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0083 : BasePool := (.node gPool5p22_pool22_part_0081
    gPool5p22_pool22_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0084 : BasePool := (.node gPool5p22_pool22_part_0080
    gPool5p22_pool22_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0085 : BasePool := (.leaf ⟨((-2441, 5830, 1738), (-5962,
    -2665, 566), (1210,
    -1370, 6295)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0086 : BasePool := (.leaf ⟨((-3305, -3170, 4690), (1246,
    -5705, -2978), (5522, -610,
    3479)), 1, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0087 : BasePool := (.node gPool5p22_pool22_part_0085
    gPool5p22_pool22_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0088 : BasePool := (.leaf ⟨((5767, 3010, -806), (-370,
    2345,
    6110), (3094, -5330,
    2233)), 1, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0089 : BasePool := (.leaf ⟨((-1513, 6230, -1366), (-1190,
    -1655, -6230), (-6266, -1190,
    1513)), 1, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0090 : BasePool := (.node gPool5p22_pool22_part_0088
    gPool5p22_pool22_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0091 : BasePool := (.node gPool5p22_pool22_part_0087
    gPool5p22_pool22_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0092 : BasePool := (.node gPool5p22_pool22_part_0084
    gPool5p22_pool22_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0093 : BasePool := (.node gPool5p22_pool22_part_0077
    gPool5p22_pool22_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0094 : BasePool := (.leaf ⟨((-2935, -1630, 5630), (-5234,
    -2105, -3338), (2638, -5990, -359)), 1, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0095 : BasePool := (.leaf ⟨((-4873, -1210, 4214), (4150,
    -3305, 3850), (1414, 5530, 3223)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0096 : BasePool := (.node gPool5p22_pool22_part_0094
    gPool5p22_pool22_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0097 : BasePool := (.leaf ⟨((-1049, -6470, 82), (-6218,
    985, -1826), (1790, -370, -6295)), 1, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0098 : BasePool := (.leaf ⟨((-2009, -5450, -3038), (4138,
    1225,
    -4934), (4670, -3430, 3065)), 1, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0099 : BasePool := (.node gPool5p22_pool22_part_0097
    gPool5p22_pool22_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0100 : BasePool := (.node gPool5p22_pool22_part_0096
    gPool5p22_pool22_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0101 : BasePool := (.leaf ⟨((3031, -5810, -158),
    (-5342, -2855, 2506), (-2290, -1030, -6055)), 1, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0102 : BasePool := (.leaf ⟨((3767, 5090, 1694),
    (-2750, 55, 5950), (4606, -4130, 2167)), 1, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0103 : BasePool := (.node gPool5p22_pool22_part_0101
    gPool5p22_pool22_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0104 : BasePool := (.leaf ⟨((505, -4730, 4510),
    (5654, 2585, 2078), (-3278, 3730, 4279)), 1, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0105 : BasePool := (.leaf ⟨((1511, -6298, 1010), (3050,
    1625, 5570), (-5602, -814, 3305)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0106 : BasePool := (.node gPool5p22_pool22_part_0104
    gPool5p22_pool22_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0107 : BasePool := (.node gPool5p22_pool22_part_0103
    gPool5p22_pool22_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0108 : BasePool := (.node gPool5p22_pool22_part_0100
    gPool5p22_pool22_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0109 : BasePool := (.leaf ⟨((-3865,
    -4930, -1930), (-1538, -1241, 6250), (-5066, 4138, -425)), 1, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0110 : BasePool := (.leaf ⟨((2233, 4906,
    3730), (-1606, -3367, 5390), (5950, -2750, 55)), 1, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0111 : BasePool := (.node gPool5p22_pool22_part_0109
    gPool5p22_pool22_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0112 : BasePool := (.leaf ⟨((6167, 1394,
    1730), (2194, -3017, -5390), (-350, 5650, -3305)), 1, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0113 : BasePool := (.leaf ⟨((215, -4558, 4706),
    (530, -4681, -4558), (6530, 530, 215)), 1, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0114 : BasePool := (.node gPool5p22_pool22_part_0112
    gPool5p22_pool22_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0115 : BasePool := (.node gPool5p22_pool22_part_0111
    gPool5p22_pool22_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0116 : BasePool := (.leaf ⟨((3575, -58,
    -5494), (3050, -5431, 2042), (-4570, -3670, -2935)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0117 : BasePool := (.leaf ⟨((-985, -6442,
    -706), (5830, -569, -2942), (2830, -1070, 5815)), 1, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0118 : BasePool := (.node gPool5p22_pool22_part_0116
    gPool5p22_pool22_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0119 : BasePool := (.leaf ⟨((425, -4138,
    5066), (6250, -1241, -1538), (1930, 4930, 3865)), 1, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0120 : BasePool := (.leaf ⟨((4055, 3050, -4150),
    (-4090, -1303, -4954), (-3130, 5654, 1097)), 1, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0121 : BasePool := (.node gPool5p22_pool22_part_0119
    gPool5p22_pool22_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0122 : BasePool := (.node gPool5p22_pool22_part_0118
    gPool5p22_pool22_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0123 : BasePool := (.node gPool5p22_pool22_part_0115
    gPool5p22_pool22_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0124 : BasePool := (.node gPool5p22_pool22_part_0108
    gPool5p22_pool22_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0125 : BasePool := (.node gPool5p22_pool22_part_0093
    gPool5p22_pool22_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0126 : BasePool := (.node gPool5p22_pool22_part_0062
    gPool5p22_pool22_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0127 : BasePool := (.leaf ⟨((-3065, 5326, -2282), (-1730,
    -3305, -5390), (-5530, -1918, 2951)), 1,
    5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0128 : BasePool := (.leaf ⟨((4825, 3394, -2858), (1570,
    -5255, -3590), (-4150, 1958, -4681)), 1, 5,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0129 : BasePool := (.node gPool5p22_pool22_part_0127
    gPool5p22_pool22_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0130 : BasePool := (.leaf ⟨((-3095, -4802, 3214), (-5410,
    3689, 302), (-2030, -2510, -5705)), 1,
    5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0131 : BasePool := (.leaf ⟨((2695, -3878, 4546), (-4010,
    -4871, -1778), (4430, -2050, -4375)), 1, 5,
    20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0132 : BasePool := (.node gPool5p22_pool22_part_0130
    gPool5p22_pool22_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0133 : BasePool := (.node gPool5p22_pool22_part_0129
    gPool5p22_pool22_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0134 : BasePool := (.leaf ⟨((-2105, 1282, -6074), (2290,
    -5801, -2018), (-5770, -2770,
    1415)), 1, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0135 : BasePool := (.leaf ⟨((3305, -5530, -1210), (-3850,
    -3223, 4214), (-4150, -1414,
    -4873)), 1, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0136 : BasePool := (.node gPool5p22_pool22_part_0134
    gPool5p22_pool22_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0137 : BasePool := (.leaf ⟨((-1015, -4474, 4682), (-5530,
    3065, 1730), (-3370,
    -3682, -4249)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0138 : BasePool := (.leaf ⟨((-985, -1234, 6362), (-4430,
    4825, 250), (-4730, -4262,
    -1559)), 1, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0139 : BasePool := (.node gPool5p22_pool22_part_0137
    gPool5p22_pool22_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0140 : BasePool := (.node gPool5p22_pool22_part_0136
    gPool5p22_pool22_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0141 : BasePool := (.node gPool5p22_pool22_part_0133
    gPool5p22_pool22_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0142 : BasePool := (.leaf ⟨((-1465, 5846, -2578), (-3670,
    -2935,
    -4570), (-5230, 422, 3929)), 1, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0143 : BasePool := (.leaf ⟨((455, -4810, 4430), (-5530,
    2087, 2834),
    (-3490, -3934, -3913)), 1, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0144 : BasePool := (.node gPool5p22_pool22_part_0142
    gPool5p22_pool22_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0145 : BasePool := (.leaf ⟨((695, -5650, -3250), (6110,
    1703,
    -1654), (2270, -2854, 5447)), 1, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0146 : BasePool := (.leaf ⟨((2935, -194, -5858), (4930,
    3625, 2350),
    (3170, -5458, 1769)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0147 : BasePool := (.node gPool5p22_pool22_part_0145
    gPool5p22_pool22_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0148 : BasePool := (.node gPool5p22_pool22_part_0144
    gPool5p22_pool22_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0149 : BasePool := (.leaf ⟨((695, 1850, -6250), (790,
    -6263,
    -1766), (-6470, -566, -887)), 1, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0150 : BasePool := (.leaf ⟨((295, -6530, 490), (4690,
    553,
    4546),
    (-4570, 146, 4697)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0151 : BasePool := (.node gPool5p22_pool22_part_0149
    gPool5p22_pool22_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0152 : BasePool := (.leaf ⟨((-3305, -5654, -278), (-3670,
    1895,
    5090), (-4310, 2722, -4121)), 1, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0153 : BasePool := (.leaf ⟨((3449, -218, -5570), (5210,
    2455, 3130),
    (1982, -6074, 1465)), 4, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0154 : BasePool := (.node gPool5p22_pool22_part_0152
    gPool5p22_pool22_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0155 : BasePool := (.node gPool5p22_pool22_part_0151
    gPool5p22_pool22_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0156 : BasePool := (.node gPool5p22_pool22_part_0148
    gPool5p22_pool22_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0157 : BasePool := (.node gPool5p22_pool22_part_0141
    gPool5p22_pool22_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0158 : BasePool := (.leaf ⟨((4249, 4382,
    2390), (-4990, 3655, 2170), (118, -3226, 5705)), 4, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0159 : BasePool := (.leaf ⟨((5447, 3646, 70),
    (-3346, 5047, -2510), (-1450, 2050, 6055)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0160 : BasePool := (.node gPool5p22_pool22_part_0158
    gPool5p22_pool22_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0161 : BasePool := (.leaf ⟨((-2329, -5822,
    -1910), (1730, -2585, 5770), (-5878, 1546, 2455)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0162 : BasePool := (.leaf ⟨((-1177, -2486,
    5950), (-6314, 1673, -550), (-1310, -5830, -2695)), 4, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0163 : BasePool := (.node gPool5p22_pool22_part_0161
    gPool5p22_pool22_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0164 : BasePool := (.node gPool5p22_pool22_part_0160
    gPool5p22_pool22_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0165 : BasePool := (.leaf ⟨((6343, 674, -1510), (-926,
    6407,
    -1030), (1370, 1210, 6295)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0166 : BasePool := (.leaf ⟨((2537,
    1666, -5810), (-6034, 1063, -2330), (350, 6250, 1945)), 4, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0167 : BasePool := (.node gPool5p22_pool22_part_0165
    gPool5p22_pool22_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0168 : BasePool := (.leaf ⟨((3481,
    -4642, 3050), (-1790, -4345, -4570), (5258, 1594, -3575)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0169 : BasePool := (.leaf ⟨((-743,
    3626, -5410), (4774, 4007, 2030), (4430, -3710, -3095)), 4, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0170 : BasePool := (.node gPool5p22_pool22_part_0168
    gPool5p22_pool22_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0171 : BasePool := (.node gPool5p22_pool22_part_0167
    gPool5p22_pool22_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0172 : BasePool := (.node gPool5p22_pool22_part_0164
    gPool5p22_pool22_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0173 : BasePool := (.leaf ⟨((-4073, 4286, -2830), (4814,
    1927, -4010), (-1790, -4570, -4345)), 4, 1, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0174 : BasePool := (.leaf ⟨((-5927, -2686, -790), (2686,
    -5977, 170), (-790, -170, 6505)), 4, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0175 : BasePool := (.node gPool5p22_pool22_part_0173
    gPool5p22_pool22_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0176 : BasePool := (.leaf ⟨((1433, 5794, 2710), (-5294,
    2633, -2830), (-3590, -1570, 5255)), 4, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0177 : BasePool := (.leaf ⟨((-2473, -1010, 5986), (-2050,
    -5945, -1850), (5714, -2570, 1927)), 4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0178 : BasePool := (.node gPool5p22_pool22_part_0176
    gPool5p22_pool22_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0179 : BasePool := (.node gPool5p22_pool22_part_0175
    gPool5p22_pool22_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0180 : BasePool := (.leaf ⟨((-3415, -4970, -2570), (3766,
    185, -5362), (4138, -4270, 2759)), 4, 2,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0181 : BasePool := (.leaf ⟨((3383, 4870, 2794), (310,
    3095,
    -5770), (-5606, 3110, 1367)), 4, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0182 : BasePool := (.node gPool5p22_pool22_part_0180
    gPool5p22_pool22_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0183 : BasePool := (.leaf ⟨((1703, 5650, 2854), (-6110,
    695,
    2270), (1654, -3250, 5447)), 4, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0184 : BasePool := (.leaf ⟨((1063, -6250, -1666), (2330,
    1945, -5810), (6034, 350, 2537)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0185 : BasePool := (.node gPool5p22_pool22_part_0183
    gPool5p22_pool22_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0186 : BasePool := (.node gPool5p22_pool22_part_0182
    gPool5p22_pool22_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0187 : BasePool := (.node gPool5p22_pool22_part_0179
    gPool5p22_pool22_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0188 : BasePool := (.node gPool5p22_pool22_part_0172
    gPool5p22_pool22_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0189 : BasePool := (.node gPool5p22_pool22_part_0157
    gPool5p22_pool22_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0190 : BasePool := (.leaf ⟨((-2665, -1370, 5830), (-566,
    -6295, -1738), (5962,
    -1210, 2441)), 4, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0191 : BasePool := (.leaf ⟨((4409, -350, -4838), (-2338,
    5575, -2534), (4250, 3430,
    3625)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0192 : BasePool := (.node gPool5p22_pool22_part_0190
    gPool5p22_pool22_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0193 : BasePool := (.leaf ⟨((-1241, -4930, -4138), (1538,
    3865, -5066), (6250,
    -1930, 425)), 4, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0194 : BasePool := (.leaf ⟨((-1225, 3430, -5450), (-5354,
    -3625, -1078), (-3578,
    4250, 3479)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0195 : BasePool := (.node gPool5p22_pool22_part_0193
    gPool5p22_pool22_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0196 : BasePool := (.node gPool5p22_pool22_part_0192
    gPool5p22_pool22_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0197 : BasePool := (.leaf ⟨((4055, 4930, -1490), (-1394,
    -775, -6358),
    (-4958, 4250, 569)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0198 : BasePool := (.leaf ⟨((-4391, 4790, -862), (4262,
    4345, 2434), (2350,
    1070, -6025)), 4, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0199 : BasePool := (.node gPool5p22_pool22_part_0197
    gPool5p22_pool22_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0200 : BasePool := (.leaf ⟨((1673, 550, -6314), (-5830,
    2695, -1310), (2486,
    5950, 1177)), 4, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0201 : BasePool := (.leaf ⟨((-6025, -1070, 2350), (-146,
    -5815, -3022), (2578, -2830,
    5321)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0202 : BasePool := (.node gPool5p22_pool22_part_0200
    gPool5p22_pool22_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0203 : BasePool := (.node gPool5p22_pool22_part_0199
    gPool5p22_pool22_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0204 : BasePool := (.node gPool5p22_pool22_part_0196
    gPool5p22_pool22_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0205 : BasePool := (.leaf ⟨((-743, -2350, 6074), (5630,
    -3305,
    -590), (3274, 5150, 2393)), 4, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0206 : BasePool := (.leaf ⟨((2935, -5770, -1030), (-2074,
    55, -6218),
    (5482, 3110, -1801)), 4, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0207 : BasePool := (.node gPool5p22_pool22_part_0205
    gPool5p22_pool22_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0208 : BasePool := (.leaf ⟨((-569, 6050, -2458), (5042,
    1975, 3694),
    (4150, -1570, -4825)), 4, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0209 : BasePool := (.leaf ⟨((-5591, -3190, 1238), (-2662,
    5545, 2266),
    (-2150, 1430, -6025)), 4, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0210 : BasePool := (.node gPool5p22_pool22_part_0208
    gPool5p22_pool22_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0211 : BasePool := (.node gPool5p22_pool22_part_0207
    gPool5p22_pool22_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0212 : BasePool := (.leaf ⟨((-185, 6230, 2030), (-1414,
    1945, -6098), (-6398, -610, 1289)), 4, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0213 : BasePool := (.leaf ⟨((-1975, 1570, -6050), (-3806,
    -5335, -142), (-4958, 3470, 2519)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0214 : BasePool := (.node gPool5p22_pool22_part_0212
    gPool5p22_pool22_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0215 : BasePool := (.leaf ⟨((2519, 5110, -3242),
    (-2458, -2345, -5606), (-5530, 3370, 1015)), 4, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0216 : BasePool := (.leaf ⟨((-1129, -2330, 6022),
    (1622, 5815, 2554), (-6250, 1930, -425)), 4, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0217 : BasePool := (.node gPool5p22_pool22_part_0215
    gPool5p22_pool22_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0218 : BasePool := (.node gPool5p22_pool22_part_0214
    gPool5p22_pool22_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0219 : BasePool := (.node gPool5p22_pool22_part_0211
    gPool5p22_pool22_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0220 : BasePool := (.node gPool5p22_pool22_part_0204
    gPool5p22_pool22_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0221 : BasePool := (.leaf ⟨((313, -6190, -2134), (2290,
    2105, -5770), (6134, -470, 2263)), 4, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0222 : BasePool := (.leaf ⟨((1591, 4430, 4562), (-5762,
    -985, 2966), (2690, -4730, 3655)), 4, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0223 : BasePool := (.node gPool5p22_pool22_part_0221
    gPool5p22_pool22_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0224 : BasePool := (.leaf ⟨((2711, 4402, 4030), (4030,
    -4615, 2330), (4402, 1514, -4615)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0225 : BasePool := (.leaf ⟨((3575,
    3250, -4430), (5182, -3751, 1430), (-1826, -4282, -4615)), 4, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0226 : BasePool := (.node gPool5p22_pool22_part_0224
    gPool5p22_pool22_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0227 : BasePool := (.node gPool5p22_pool22_part_0223
    gPool5p22_pool22_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0228 : BasePool := (.leaf ⟨((-4681, 4558, -530), (530,
    -215,
    -6530), (-4558, -4706, -215)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0229 : BasePool := (.leaf ⟨((-2455, 4990, -3470), (-622,
    -3929, -5210), (-6046, -1622, 1945)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0230 : BasePool := (.node gPool5p22_pool22_part_0228
    gPool5p22_pool22_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0231 : BasePool := (.leaf ⟨((1895, 6190, 1030), (2098,
    -1639, 5990), (5914, -1402, -2455)), 4, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0232 : BasePool := (.leaf ⟨((-2633, 5294, -2830), (5794,
    1433, -2710), (-1570, -3590, -5255)), 4, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0233 : BasePool := (.node gPool5p22_pool22_part_0231
    gPool5p22_pool22_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0234 : BasePool := (.node gPool5p22_pool22_part_0230
    gPool5p22_pool22_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0235 : BasePool := (.node gPool5p22_pool22_part_0227
    gPool5p22_pool22_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0236 : BasePool := (.leaf ⟨((2455, -2290, 5630), (-5762,
    -2809, 1370), (1934, -5462, -3065)), 4, 4,
    20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0237 : BasePool := (.leaf ⟨((-5161, -2402, 3250), (4030,
    -2665, 4430), (-302, 5486, 3575)), 4, 4, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0238 : BasePool := (.node gPool5p22_pool22_part_0236
    gPool5p22_pool22_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0239 : BasePool := (.leaf ⟨((4055, 4150, -3050), (3050,
    -5063, -2834), (-4150, 334, -5063)), 4, 5,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0240 : BasePool := (.leaf ⟨((3305, -5150, 2350), (590,
    -2393, -6074), (5630, 3274, -743)), 4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0241 : BasePool := (.node gPool5p22_pool22_part_0239
    gPool5p22_pool22_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0242 : BasePool := (.node gPool5p22_pool22_part_0238
    gPool5p22_pool22_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0243 : BasePool := (.leaf ⟨((2345, 4666, -3962), (-6070,
    1225, -2150), (-790, 4438, 4759)), 4, 5,
    7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0244 : BasePool := (.leaf ⟨((-1895, 4538, 4334), (-5990,
    41,
    -2662), (-1870, -4730, 4135)), 4, 5, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0245 : BasePool := (.node gPool5p22_pool22_part_0243
    gPool5p22_pool22_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0246 : BasePool := (.leaf ⟨((695, -26, -6518), (-2570,
    -6025, -250), (-5990, 2582, -649)), 4, 5, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0247 : BasePool := (.leaf ⟨((4535, 3886, -2702), (-4670,
    3065, -3430), (-770, 4298, 4889)), 4, 5, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0248 : BasePool := (.node gPool5p22_pool22_part_0246
    gPool5p22_pool22_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0249 : BasePool := (.node gPool5p22_pool22_part_0245
    gPool5p22_pool22_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0250 : BasePool := (.node gPool5p22_pool22_part_0242
    gPool5p22_pool22_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0251 : BasePool := (.node gPool5p22_pool22_part_0235
    gPool5p22_pool22_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0252 : BasePool := (.node gPool5p22_pool22_part_0220
    gPool5p22_pool22_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0253 : BasePool := (.node gPool5p22_pool22_part_0189
    gPool5p22_pool22_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0254 : BasePool := (.node gPool5p22_pool22_part_0126
    gPool5p22_pool22_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0255 : BasePool := (.leaf ⟨((-3865, -5066, -1538),
    (1930, 425, -6250), (4930, -4138, 1241)), 4, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0256 : BasePool := (.leaf ⟨((-3305, -4150, -3850), (4970,
    7, -4274), (2710, -5074, 3143)), 4, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0257 : BasePool := (.node gPool5p22_pool22_part_0255
    gPool5p22_pool22_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0258 : BasePool := (.leaf ⟨((-5305, -3050, 2350), (3050,
    -887, 5734), (-2350, 5734, 2137)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0259 : BasePool := (.leaf ⟨((-2455, -1910, 5770), (3130,
    4937,
    2966), (-5210, 3866, -937)), 4, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0260 : BasePool := (.node gPool5p22_pool22_part_0258
    gPool5p22_pool22_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0261 : BasePool := (.node gPool5p22_pool22_part_0257
    gPool5p22_pool22_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0262 : BasePool := (.leaf ⟨((5465, 2158, -2906),
    (2770, -5881, 842), (-2330, -1930, -5815)), 4, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0263 : BasePool := (.leaf ⟨((-2105, -1282, 6074),
    (-2290, -5801, -2018), (5770, -2770, 1415)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0264 : BasePool := (.node gPool5p22_pool22_part_0262
    gPool5p22_pool22_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0265 : BasePool := (.leaf ⟨((295, -5782,
    3074), (-490, 3049, 5782), (-6530, -490, -295)), 4, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0266 : BasePool := (.leaf ⟨((-505, -5654, -3278),
    (-4730, 2585, -3730), (4510, 2078, -4279)), 4, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0267 : BasePool := (.node gPool5p22_pool22_part_0265
    gPool5p22_pool22_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0268 : BasePool := (.node gPool5p22_pool22_part_0264
    gPool5p22_pool22_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0269 : BasePool := (.node gPool5p22_pool22_part_0261
    gPool5p22_pool22_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0270 : BasePool := (.leaf ⟨((1655, -2786, 5698), (4270,
    -3865, -3130), (4690, 4502, 839)), 4, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0271 : BasePool := (.leaf ⟨((-295,
    6406, -1358), (4570, 1175, 4550), (4690, -742, -4519)), 4, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0272 : BasePool := (.node gPool5p22_pool22_part_0270
    gPool5p22_pool22_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0273 : BasePool := (.leaf ⟨((4135,
    4334, -2662), (1870, 1895, 5990), (4730, -4538, -41)), 4, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0274 : BasePool := (.leaf ⟨((-2105, -5770,
    -2290), (470, 2263, -6134), (6190, -2134, -313)), 4, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0275 : BasePool := (.node gPool5p22_pool22_part_0273
    gPool5p22_pool22_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0276 : BasePool := (.node gPool5p22_pool22_part_0272
    gPool5p22_pool22_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0277 : BasePool := (.leaf ⟨((1895, -5090, 3670), (6190,
    887,
    -1966), (1030, 4034, 5063)), 4, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0278 : BasePool := (.leaf ⟨((-985,
    5458, -3494), (370, -3481, -5542), (-6470, -1030, 215)), 4, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0279 : BasePool := (.node gPool5p22_pool22_part_0277
    gPool5p22_pool22_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0280 : BasePool := (.leaf ⟨((3065, -5462, -1934), (1370,
    2809, -5762), (5630, 2290, 2455)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0281 : BasePool := (.leaf ⟨((-1449, -5382, -3450),
    (-6210,
    345, 2070), (-1518, 3726, -5175)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0282 : BasePool := (.node gPool5p22_pool22_part_0280
    gPool5p22_pool22_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0283 : BasePool := (.node gPool5p22_pool22_part_0279
    gPool5p22_pool22_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0284 : BasePool := (.node gPool5p22_pool22_part_0276
    gPool5p22_pool22_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0285 : BasePool := (.node gPool5p22_pool22_part_0269
    gPool5p22_pool22_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0286 : BasePool := (.leaf ⟨((1771, -5428, -3220), (-3772,
    1771, -5060), (5060, 3220,
    -2645)), 4, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0287 : BasePool := (.leaf ⟨((5405, 3220, 1840), (-2668,
    5635, -2024), (-2576, 920, 5957)),
    4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0288 : BasePool := (.node gPool5p22_pool22_part_0286
    gPool5p22_pool22_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0289 : BasePool := (.leaf ⟨((-1955, -5980, -1840), (92,
    -1955, 6256), (-6256, 1840, 667)),
    4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0290 : BasePool := (.leaf ⟨((-1349, -6232, 1520), (3800,
    475, 5320), (-5168, 1976, 3515)), 4, 1, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0291 : BasePool := (.node gPool5p22_pool22_part_0289
    gPool5p22_pool22_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0292 : BasePool := (.node gPool5p22_pool22_part_0288
    gPool5p22_pool22_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0293 : BasePool := (.leaf ⟨((5909, 380, -2812), (-988,
    6365,
    -1216), (2660, 1520, 5795)), 1,
    3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0294 : BasePool := (.leaf ⟨((-3555, -5040, 2220), (720,
    -3045, -5760), (5460, -2880, 2205)), 0, 0, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0295 : BasePool := (.node gPool5p22_pool22_part_0293
    gPool5p22_pool22_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0296 : BasePool := (.leaf ⟨((-1349, 6232, -1520), (-3800,
    475, 5320), (5168, 1976, 3515)), 1, 4, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0297 : BasePool := (.leaf ⟨((-5795, -2128, 2204), (3040,
    -4579, 3572), (380, 4180, 5035)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0298 : BasePool := (.node gPool5p22_pool22_part_0296
    gPool5p22_pool22_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0299 : BasePool := (.node gPool5p22_pool22_part_0295
    gPool5p22_pool22_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0300 : BasePool := (.node gPool5p22_pool22_part_0292
    gPool5p22_pool22_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0301 : BasePool := (.leaf ⟨((-1881, -6270, 342), (-1710,
    855, 6270), (-6042, 1710, -1881)),
    0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0302 : BasePool := (.leaf ⟨((405, 6420, 1260), (5340,
    405,
    -3780), (-3780, 1260, -5205)), 0, 0, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0303 : BasePool := (.node gPool5p22_pool22_part_0301
    gPool5p22_pool22_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0304 : BasePool := (.leaf ⟨((-3305, 1850, -5350), (-5650,
    -695, 3250), (350, 6250, 1945)), 4, 0, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0305 : BasePool := (.leaf ⟨((3655, -5110, -1870), (-2690,
    -3655, 4730), (-4730, -1870, -4135)), 4, 0, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0306 : BasePool := (.node gPool5p22_pool22_part_0304
    gPool5p22_pool22_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0307 : BasePool := (.node gPool5p22_pool22_part_0303
    gPool5p22_pool22_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0308 : BasePool := (.leaf ⟨((2235, 6120, 720), (6120,
    -2115,
    -1020), (-720, 1020, -6435)),
    0, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0309 : BasePool := (.leaf ⟨((5909, -380, 2812), (988,
    6365,
    -1216), (-2660, 1520, 5795)), 4, 2, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0310 : BasePool := (.node gPool5p22_pool22_part_0308
    gPool5p22_pool22_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0311 : BasePool := (.leaf ⟨((-55, -5390, 3730), (3110,
    -3305, -4730), (5770, 1730, 2585)), 4, 0, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0312 : BasePool := (.leaf ⟨((-3555, -4800, -2700),
    (-4800,
    1125, 4320), (-2700, 4320, -4125)), 0, 0, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0313 : BasePool := (.node gPool5p22_pool22_part_0311
    gPool5p22_pool22_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0314 : BasePool := (.node gPool5p22_pool22_part_0310
    gPool5p22_pool22_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0315 : BasePool := (.node gPool5p22_pool22_part_0307
    gPool5p22_pool22_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0316 : BasePool := (.node gPool5p22_pool22_part_0300
    gPool5p22_pool22_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0317 : BasePool := (.node gPool5p22_pool22_part_0285
    gPool5p22_pool22_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0318 : BasePool := (.leaf ⟨((-55, 3730, -5390), (5770,
    2585,
    1730),
    (3110, -4730, -3305)), 4, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0319 : BasePool := (.leaf ⟨((985, -6070, 2270), (-370,
    -2345, -6110), (6470,
    790, -695)), 4, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0320 : BasePool := (.node gPool5p22_pool22_part_0318
    gPool5p22_pool22_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0321 : BasePool := (.leaf ⟨((3627, -5364, -1020), (5460,
    3555, 720), (-36,
    -1248, 6435)), 0, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0322 : BasePool := (.leaf ⟨((3141, 4488, -3600), (5112,
    -4059, -600), (-2640,
    -2520, -5445)), 0, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0323 : BasePool := (.node gPool5p22_pool22_part_0321
    gPool5p22_pool22_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0324 : BasePool := (.node gPool5p22_pool22_part_0320
    gPool5p22_pool22_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0325 : BasePool := (.leaf ⟨((-2205, -5940, 1680), (1236,
    1323,
    6300), (-6048, 2436, 675)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0326 : BasePool := (.leaf ⟨((981, 5460, -3492), (2700,
    -3555, -4800),
    (-5892, -720, -2781)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0327 : BasePool := (.node gPool5p22_pool22_part_0325
    gPool5p22_pool22_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0328 : BasePool := (.leaf ⟨((981, -5460, 3492), (-2700,
    -3555,
    -4800), (5892, -720, -2781)), 0, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0329 : BasePool := (.leaf ⟨((3843, 5076, -1560), (2220,
    -3285,
    -5220), (-4824, 2532, -3645)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0330 : BasePool := (.node gPool5p22_pool22_part_0328
    gPool5p22_pool22_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0331 : BasePool := (.node gPool5p22_pool22_part_0327
    gPool5p22_pool22_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0332 : BasePool := (.node gPool5p22_pool22_part_0324
    gPool5p22_pool22_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0333 : BasePool := (.leaf ⟨((6165, -2220,
    180), (1020, 3285, 5580), (-1980, -5220, 3435)), 0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0334 : BasePool := (.leaf ⟨((-5355, 3060, -2220),
    (-2316, 387, 6120), (2988, 5784, 765)), 0, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0335 : BasePool := (.node gPool5p22_pool22_part_0333
    gPool5p22_pool22_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0336 : BasePool := (.leaf ⟨((-2115, -6120, 1020),
    (2856, -1917, -5580), (5508, -1356, 3285)), 0, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0337 : BasePool := (.leaf ⟨((-1323, 2436, -5940),
    (6300, -675, -1680), (-1236, -6048, -2205)), 0, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0338 : BasePool := (.node gPool5p22_pool22_part_0336
    gPool5p22_pool22_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0339 : BasePool := (.node gPool5p22_pool22_part_0335
    gPool5p22_pool22_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0340 : BasePool := (.leaf ⟨((-3141,
    5112, -2640), (4488, 4059, 2520), (3600, -600, -5445)), 0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0341 : BasePool := (.leaf ⟨((-3141, 5112,
    2640), (4488, 4059, -2520), (-3600, 600, -5445)), 0, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0342 : BasePool := (.node gPool5p22_pool22_part_0340
    gPool5p22_pool22_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0343 : BasePool := (.leaf ⟨((1323, -36,
    6420), (-5340, -3645, 1080), (3564, -5448, -765)), 0, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0344 : BasePool := (.leaf ⟨((-3747, 3204,
    4320), (5220, 3435, 1980), (-1296, 4572, -4515)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0345 : BasePool := (.node gPool5p22_pool22_part_0343
    gPool5p22_pool22_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0346 : BasePool := (.node gPool5p22_pool22_part_0342
    gPool5p22_pool22_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0347 : BasePool := (.node gPool5p22_pool22_part_0339
    gPool5p22_pool22_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0348 : BasePool := (.node gPool5p22_pool22_part_0332
    gPool5p22_pool22_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0349 : BasePool := (.leaf ⟨((1707, -5724, 2700), (3780,
    3165, 4320), (-5076, 432, 4125)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0350 : BasePool := (.leaf ⟨((6147, -1080, -2004), (1896,
    -765, 6228), (-1260, -6420, -405)), 0, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0351 : BasePool := (.node gPool5p22_pool22_part_0349
    gPool5p22_pool22_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0352 : BasePool := (.leaf ⟨((4221, 4920, -972), (3240,
    -3645, -4380), (-3828, 2340, -4779)), 0, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0353 : BasePool := (.leaf ⟨((3747, 4860, -2304), (3996,
    -4395, -2772), (-3600, 180, -5475)), 0, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0354 : BasePool := (.node gPool5p22_pool22_part_0352
    gPool5p22_pool22_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0355 : BasePool := (.node gPool5p22_pool22_part_0351
    gPool5p22_pool22_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0356 : BasePool := (.leaf ⟨((-2709, 5460, -2412), (-5940,
    -2205, 1680), (588, 2880, 5859)), 0, 2,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0357 : BasePool := (.leaf ⟨((4923, -4320, -264), (-3936,
    -4635, 2448), (-1800, -1680, -6075)), 0, 3, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0358 : BasePool := (.node gPool5p22_pool22_part_0356
    gPool5p22_pool22_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0359 : BasePool := (.leaf ⟨((1323, -5340, -3564), (-36,
    -3645, 5448), (-6420, -1080, -765)), 0, 3,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0360 : BasePool := (.leaf ⟨((-2115, 6120, -1020), (-2856,
    -1917, -5580), (-5508, -1356, 3285)), 0, 4, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0361 : BasePool := (.node gPool5p22_pool22_part_0359
    gPool5p22_pool22_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0362 : BasePool := (.node gPool5p22_pool22_part_0358
    gPool5p22_pool22_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0363 : BasePool := (.node gPool5p22_pool22_part_0355
    gPool5p22_pool22_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0364 : BasePool := (.leaf ⟨((3627, 5364, 1020), (-5460,
    3555, 720), (36, -1248,
    6435)), 0, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0365 : BasePool := (.leaf ⟨((-3285, 5580, -1020), (-1356,
    -1917, -6120), (-5508, -2856,
    2115)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0366 : BasePool := (.node gPool5p22_pool22_part_0364
    gPool5p22_pool22_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0367 : BasePool := (.leaf ⟨((3645, -1560, 5220), (-4824,
    -3843, 2220), (2532,
    -5076, -3285)), 0, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0368 : BasePool := (.leaf ⟨((3285, 2220, -5220), (5076,
    -3843, 1560), (-2532,
    -4824, -3645)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0369 : BasePool := (.node gPool5p22_pool22_part_0367
    gPool5p22_pool22_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0370 : BasePool := (.node gPool5p22_pool22_part_0366
    gPool5p22_pool22_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0371 : BasePool := (.leaf ⟨((1707, 5724, -2700), (-3780,
    3165,
    4320), (5076, 432, 4125)), 0, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0372 : BasePool := (.leaf ⟨((3645, -1884, 5112), (-2340,
    5013, 3516),
    (-4920, -3780, 2115)), 0, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0373 : BasePool := (.node gPool5p22_pool22_part_0371
    gPool5p22_pool22_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0374 : BasePool := (.leaf ⟨((2115, -5892, -1944), (-3780,
    405,
    -5340), (4920, 2844, -3267)), 0, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0375 : BasePool := (.leaf ⟨((-2205, -5460, 2880), (-5940,
    2709, 588),
    (-1680, -2412, -5859)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0376 : BasePool := (.node gPool5p22_pool22_part_0374
    gPool5p22_pool22_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0377 : BasePool := (.node gPool5p22_pool22_part_0373
    gPool5p22_pool22_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0378 : BasePool := (.node gPool5p22_pool22_part_0370
    gPool5p22_pool22_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0379 : BasePool := (.node gPool5p22_pool22_part_0363
    gPool5p22_pool22_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0380 : BasePool := (.node gPool5p22_pool22_part_0348
    gPool5p22_pool22_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0381 : BasePool := (.node gPool5p22_pool22_part_0317
    gPool5p22_pool22_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0382 : BasePool := (.leaf ⟨((-195, 36, 6552), (2340,
    6123,
    36), (-6120, 2340, -195)), 0, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0383 : BasePool := (.leaf ⟨((-195,
    -36, -6552), (-2340, 6123, 36), (6120, 2340, -195)), 0, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0384 : BasePool := (.node gPool5p22_pool22_part_0382
    gPool5p22_pool22_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0385 : BasePool := (.leaf ⟨((3555,
    -3852, 3936), (2220, -3285, -5220), (5040, 4164, -477)), 0, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0386 : BasePool := (.leaf ⟨((919, 1342,
    -6350), (-2050, -6025, -1570), (-6158, 2206, -425)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0387 : BasePool := (.node gPool5p22_pool22_part_0385
    gPool5p22_pool22_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0388 : BasePool := (.node gPool5p22_pool22_part_0384
    gPool5p22_pool22_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0389 : BasePool := (.leaf ⟨((2711, -4402, -4030), (-4030,
    -4615, 2330), (-4402, 1514, -4615)), 1, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0390 : BasePool := (.leaf ⟨((-985, 2270, -6070), (4178,
    -4471, -2350), (-4954, -4222, -775)), 1, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0391 : BasePool := (.node gPool5p22_pool22_part_0389
    gPool5p22_pool22_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0392 : BasePool := (.leaf ⟨((-4681, -4558, 530), (-530,
    -215, -6530), (4558, -4706, -215)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0393 : BasePool := (.leaf ⟨((-3367, -1606, 5390), (4906,
    2233, 3730), (-2750, 5950, 55)), 1, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0394 : BasePool := (.node gPool5p22_pool22_part_0392
    gPool5p22_pool22_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0395 : BasePool := (.node gPool5p22_pool22_part_0391
    gPool5p22_pool22_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0396 : BasePool := (.node gPool5p22_pool22_part_0388
    gPool5p22_pool22_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0397 : BasePool := (.leaf ⟨((-1241, 6250, -1538), (-4138,
    425, 5066), (4930, 1930, 3865)), 1, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0398 : BasePool := (.leaf ⟨((-3479, -5450, 1078), (3578,
    -1225, 5354), (-4250, 3430, 3625)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0399 : BasePool := (.node gPool5p22_pool22_part_0397
    gPool5p22_pool22_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0400 : BasePool := (.leaf ⟨((2935, 5770, 1030), (2074,
    55,
    -6218), (-5482, 3110, -1801)), 1, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0401 : BasePool := (.leaf ⟨((425, -1930, -6250), (5066,
    -3865, 1538), (-4138, -4930, 1241)), 1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0402 : BasePool := (.node gPool5p22_pool22_part_0400
    gPool5p22_pool22_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0403 : BasePool := (.node gPool5p22_pool22_part_0399
    gPool5p22_pool22_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0404 : BasePool := (.leaf ⟨((-4375, 2570, -4150), (2314,
    -3815, -4802), (-4298, -4670, 1639)), 1,
    3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0405 : BasePool := (.leaf ⟨((-2473, 1010, -5986), (2050,
    -5945, -1850), (-5714, -2570, 1927)), 1, 3, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0406 : BasePool := (.node gPool5p22_pool22_part_0404
    gPool5p22_pool22_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0407 : BasePool := (.leaf ⟨((4409, 350, 4838), (2338,
    5575,
    -2534), (-4250, 3430, 3625)), 1, 3, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0408 : BasePool := (.leaf ⟨((55, -3110, 5770), (250,
    5767,
    3106), (-6550, 194, 167)), 1, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0409 : BasePool := (.node gPool5p22_pool22_part_0407
    gPool5p22_pool22_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0410 : BasePool := (.node gPool5p22_pool22_part_0406
    gPool5p22_pool22_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0411 : BasePool := (.node gPool5p22_pool22_part_0403
    gPool5p22_pool22_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0412 : BasePool := (.node gPool5p22_pool22_part_0396
    gPool5p22_pool22_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0413 : BasePool := (.leaf ⟨((-3305, 4150, 3850), (-4970,
    7,
    -4274), (-2710, -5074,
    3143)), 1, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0414 : BasePool := (.leaf ⟨((-4583, -394, 4670), (4394,
    -2633, 4090), (1630, 5990, 2105)),
    4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0415 : BasePool := (.node gPool5p22_pool22_part_0413
    gPool5p22_pool22_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0416 : BasePool := (.leaf ⟨((4297, 446, -4930), (-4846,
    -953, -4310), (-1010, 6470, -295)),
    4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0417 : BasePool := (.leaf ⟨((-3065, 1730, -5530), (3682,
    -4249, -3370), (-4474, -4682, 1015)), 4,
    1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0418 : BasePool := (.node gPool5p22_pool22_part_0416
    gPool5p22_pool22_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0419 : BasePool := (.node gPool5p22_pool22_part_0415
    gPool5p22_pool22_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0420 : BasePool := (.leaf ⟨((4151, 1018, -4970), (-4150,
    4375, -2570), (2918, 4774,
    3415)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0421 : BasePool := (.leaf ⟨((3415, 5570, 530), (5038,
    -2791,
    -3130), (-2434, 2038,
    -5735)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0422 : BasePool := (.node gPool5p22_pool22_part_0420
    gPool5p22_pool22_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0423 : BasePool := (.leaf ⟨((-41, -2038, 6230), (-470,
    6215,
    2030), (-6538, -434,
    -185)), 4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0424 : BasePool := (.leaf ⟨((1399, -3250, -5518), (-6382,
    -1175, -926), (-530, 5570,
    -3415)), 4, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0425 : BasePool := (.node gPool5p22_pool22_part_0423
    gPool5p22_pool22_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0426 : BasePool := (.node gPool5p22_pool22_part_0422
    gPool5p22_pool22_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0427 : BasePool := (.node gPool5p22_pool22_part_0419
    gPool5p22_pool22_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0428 : BasePool := (.leaf ⟨((-6119, -1930, -1342), (-58,
    3865,
    -5294), (2350, -4930, -3625)), 4, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0429 : BasePool := (.leaf ⟨((-1129, 1510, -6278), (778,
    -6295,
    -1654), (-6410, -1030, 905)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0430 : BasePool := (.node gPool5p22_pool22_part_0428
    gPool5p22_pool22_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0431 : BasePool := (.leaf ⟨((-1175, -4570, 4550), (-2506,
    4585, 3958), (-5942, -1030, -2569)), 4, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0432 : BasePool := (.leaf ⟨((-1241, -6250, 1538), (4138,
    425,
    5066), (-4930, 1930, 3865)), 4, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0433 : BasePool := (.node gPool5p22_pool22_part_0431
    gPool5p22_pool22_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0434 : BasePool := (.node gPool5p22_pool22_part_0430
    gPool5p22_pool22_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0435 : BasePool := (.leaf ⟨((3305, -4970, 2710),
    (-2534, -4105, -4438), (5062, 1190, -3991)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0436 : BasePool := (.leaf ⟨((-3479, 5450, -1078),
    (-3578, -1225, 5354), (4250, 3430, 3625)), 4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0437 : BasePool := (.node gPool5p22_pool22_part_0435
    gPool5p22_pool22_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0438 : BasePool := (.leaf ⟨((919, -1342, 6350),
    (2050, -6025, -1570), (6158, 2206, -425)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0439 : BasePool := (.leaf ⟨((695, 790, -6470), (-5482,
    -3449, -1010), (-3526, 5518, 295)), 4, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0440 : BasePool := (.node gPool5p22_pool22_part_0438
    gPool5p22_pool22_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0441 : BasePool := (.node gPool5p22_pool22_part_0437
    gPool5p22_pool22_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0442 : BasePool := (.node gPool5p22_pool22_part_0434
    gPool5p22_pool22_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0443 : BasePool := (.node gPool5p22_pool22_part_0427
    gPool5p22_pool22_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0444 : BasePool := (.node gPool5p22_pool22_part_0412
    gPool5p22_pool22_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0445 : BasePool := (.leaf ⟨((-3367, 1606, -5390), (-4906,
    2233, 3730), (2750, 5950, 55)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0446 : BasePool := (.leaf ⟨((5255, -3590, 1570), (-1958,
    -4681, -4150), (3394, 2858, -4825)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0447 : BasePool := (.node gPool5p22_pool22_part_0445
    gPool5p22_pool22_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0448 : BasePool := (.leaf ⟨((-3095, 4802, -3214), (5410,
    3689, 302), (2030, -2510, -5705)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0449 : BasePool := (.leaf ⟨((-4345, -314, -4898), (3530,
    4345, -3410), (3410, -4898, -2711)), 4, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0450 : BasePool := (.node gPool5p22_pool22_part_0448
    gPool5p22_pool22_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0451 : BasePool := (.node gPool5p22_pool22_part_0447
    gPool5p22_pool22_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0452 : BasePool := (.leaf ⟨((1735, 1478, 6146), (6230,
    679,
    -1922), (-1070, 6350, -1225)), 4, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0453 : BasePool := (.leaf ⟨((-4163, -2116, -4600), (5060,
    -1955, -3680), (-184, -5888, 2875)), 4, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0454 : BasePool := (.node gPool5p22_pool22_part_0452
    gPool5p22_pool22_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0455 : BasePool := (.leaf ⟨((2755, 5320, -2660), (1064,
    -3325, -5548), (-5852, 1900, -2261)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0456 : BasePool := (.leaf ⟨((3285, 1020, 5580), (-2220,
    6165, 180), (-5220, -1980, 3435)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0457 : BasePool := (.node gPool5p22_pool22_part_0455
    gPool5p22_pool22_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0458 : BasePool := (.node gPool5p22_pool22_part_0454
    gPool5p22_pool22_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0459 : BasePool := (.node gPool5p22_pool22_part_0451
    gPool5p22_pool22_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0460 : BasePool := (.leaf ⟨((2853, -5880, -504), (-504,
    315,
    -6528), (5880, 2880, -315)), 0,
    3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0461 : BasePool := (.leaf ⟨((3141, -4488, 3600), (-5112,
    -4059, -600), (2640, -2520, -5445)), 0, 4,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0462 : BasePool := (.node gPool5p22_pool22_part_0460
    gPool5p22_pool22_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0463 : BasePool := (.leaf ⟨((315, -1344, -6408), (-2880,
    5733, -1344), (5880, 2880, -315)), 0,
    6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0464 : BasePool := (.leaf ⟨((-5635, -920, 3220), (3128,
    805,
    5704), (-1196, 6440, -253)), 4, 2, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0465 : BasePool := (.node gPool5p22_pool22_part_0463
    gPool5p22_pool22_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0466 : BasePool := (.node gPool5p22_pool22_part_0462
    gPool5p22_pool22_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0467 : BasePool := (.leaf ⟨((-6237, 60, -2016), (-1116,
    5355, 3612), (1680, 3780, -5085)), 0,
    2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0468 : BasePool := (.leaf ⟨((-4893, 1260, 4176), (3276,
    5205, 2268), (-2880, 3780, -4515)), 0, 2, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0469 : BasePool := (.node gPool5p22_pool22_part_0467
    gPool5p22_pool22_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0470 : BasePool := (.leaf ⟨((2667, -3780, -4644), (-4644,
    -4515, 1008), (-3780, 2880, -4515)), 0, 2,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0471 : BasePool := (.leaf ⟨((3771, -600, -5328), (-3240,
    -5445, -1680), (-4272, 3600, -3429)), 0, 3, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0472 : BasePool := (.node gPool5p22_pool22_part_0470
    gPool5p22_pool22_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0473 : BasePool := (.node gPool5p22_pool22_part_0469
    gPool5p22_pool22_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0474 : BasePool := (.node gPool5p22_pool22_part_0466
    gPool5p22_pool22_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0475 : BasePool := (.node gPool5p22_pool22_part_0459
    gPool5p22_pool22_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0476 : BasePool := (.leaf ⟨((-4893, -1260, -4176),
    (-3276,
    5205, 2268),
    (2880, 3780, -4515)), 0, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0477 : BasePool := (.leaf ⟨((-6165, -1020, -1980),
    (-1188,
    6435, 384), (1884,
    720, -6237)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0478 : BasePool := (.node gPool5p22_pool22_part_0476
    gPool5p22_pool22_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0479 : BasePool := (.leaf ⟨((-3285, -4908, -2844),
    (-5580,
    2205, 2640),
    (-1020, 3744, -5283)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0480 : BasePool := (.leaf ⟨((-5929, 2030, 1922), (-2078,
    -6215, 154), (1870,
    -470, 6265)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0481 : BasePool := (.node gPool5p22_pool22_part_0479
    gPool5p22_pool22_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0482 : BasePool := (.node gPool5p22_pool22_part_0478
    gPool5p22_pool22_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0483 : BasePool := (.leaf ⟨((3065, 3386, -4702), (-1370,
    -4745,
    -4310), (-5630, 2998, -1511)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0484 : BasePool := (.leaf ⟨((-6089, -2302, 770), (-350,
    -1225,
    -6430), (2402, -6014, 1015)), 4, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0485 : BasePool := (.node gPool5p22_pool22_part_0483
    gPool5p22_pool22_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0486 : BasePool := (.leaf ⟨((-6265, 1030, 1630), (-1498,
    -6089, -1910), (1214, -2198, 6055)), 4, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0487 : BasePool := (.leaf ⟨((4327, -610, 4886), (2030,
    -5705,
    -2510), (4486, 3170, -3577)), 4, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0488 : BasePool := (.node gPool5p22_pool22_part_0486
    gPool5p22_pool22_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0489 : BasePool := (.node gPool5p22_pool22_part_0485
    gPool5p22_pool22_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0490 : BasePool := (.node gPool5p22_pool22_part_0482
    gPool5p22_pool22_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0491 : BasePool := (.leaf ⟨((55, 3110,
    -5770), (-250, 5767, 3106), (6550, 194, 167)), 4, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0492 : BasePool := (.leaf ⟨((-6265, -1214, 1498),
    (1630, -6055, 1910), (1030, 2198, 6089)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0493 : BasePool := (.node gPool5p22_pool22_part_0491
    gPool5p22_pool22_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0494 : BasePool := (.leaf ⟨((-6327, 1710, -114),
    (114, 855, 6498), (1710, 6270, -855)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0495 : BasePool := (.leaf ⟨((2645, -5980, -460), (-5612,
    -2645, 2116), (-2116, -460, -6187)), 1, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0496 : BasePool := (.node gPool5p22_pool22_part_0494
    gPool5p22_pool22_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0497 : BasePool := (.node gPool5p22_pool22_part_0493
    gPool5p22_pool22_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0498 : BasePool := (.leaf ⟨((-1895, 4030,
    4810), (1430, -4615, 4430), (6110, 2330, 455)), 1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0499 : BasePool := (.leaf ⟨((-3165, 3780, 4320),
    (-5724, -1707, -2700), (-432, -5076, 4125)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0500 : BasePool := (.node gPool5p22_pool22_part_0498
    gPool5p22_pool22_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0501 : BasePool := (.leaf ⟨((-405, 6420,
    -1260), (180, -1251, -6432), (-6540, -432, -99)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0502 : BasePool := (.leaf ⟨((5767, 250, 3106),
    (-3110, 55, 5770), (194, -6550, 167)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0503 : BasePool := (.node gPool5p22_pool22_part_0501
    gPool5p22_pool22_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0504 : BasePool := (.node gPool5p22_pool22_part_0500
    gPool5p22_pool22_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0505 : BasePool := (.node gPool5p22_pool22_part_0497
    gPool5p22_pool22_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0506 : BasePool := (.node gPool5p22_pool22_part_0490
    gPool5p22_pool22_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0507 : BasePool := (.node gPool5p22_pool22_part_0475
    gPool5p22_pool22_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0508 : BasePool := (.node gPool5p22_pool22_part_0444
    gPool5p22_pool22_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0509 : BasePool := (.node gPool5p22_pool22_part_0381
    gPool5p22_pool22_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p22_pool22_part_0510 : BasePool := (.node gPool5p22_pool22_part_0254
    gPool5p22_pool22_part_0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool5p22_pool22_part_0510

theorem pool22_ok : poolValid 19 23 dirs19 dirs23 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
