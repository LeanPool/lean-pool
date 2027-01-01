/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool5p20 case. -/
noncomputable abbrev gPool5p20_pool20_part_0000 : BasePool := (.leaf ⟨((-695, 5650, -3250), (-6110,
    -1703, -1654), (-2270, 2854, 5447)), 2, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0001 : BasePool := (.leaf ⟨((1625, -2626, 5782), (4430,
    4745,
    910), (-4550, 3682, 2951)), 2, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0002 : BasePool := (.node gPool5p20_pool20_part_0000
    gPool5p20_pool20_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0003 : BasePool := (.leaf ⟨((-2935, 5846, -422), (3670,
    1465,
    -5230), (-4570, -2578, -3929)), 2, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0004 : BasePool := (.leaf ⟨((-6025, 2582, -26), (250,
    649,
    6518),
    (2570, 5990, -695)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0005 : BasePool := (.node gPool5p20_pool20_part_0003
    gPool5p20_pool20_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0006 : BasePool := (.node gPool5p20_pool20_part_0002
    gPool5p20_pool20_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0007 : BasePool := (.leaf ⟨((-2695, 4010, -4430), (5450,
    -343,
    -3626), (-2450, -5174, -3193)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0008 : BasePool := (.leaf ⟨((-6295, 1730, -590), (1790,
    6263, -734),
    (370, -866, -6487)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0009 : BasePool := (.node gPool5p20_pool20_part_0007
    gPool5p20_pool20_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0010 : BasePool := (.leaf ⟨((-4375, -2314, -4298),
    (-2570,
    -3815,
    4670), (-4150, 4802, 1639)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0011 : BasePool := (.leaf ⟨((2695, 2194, 5558), (-5230,
    3815, 1030),
    (-2890, -4858, 3319)), 2, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0012 : BasePool := (.node gPool5p20_pool20_part_0010
    gPool5p20_pool20_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0013 : BasePool := (.node gPool5p20_pool20_part_0009
    gPool5p20_pool20_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0014 : BasePool := (.node gPool5p20_pool20_part_0006
    gPool5p20_pool20_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0015 : BasePool := (.leaf ⟨((-1625, 3754, -5122),
    (-1930, 4745, 4090), (6050, 2522, -71)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0016 : BasePool := (.leaf ⟨((215, -3058, 5794), (6530,
    569, 58), (-530, 5770, 3065)), 2, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0017 : BasePool := (.node gPool5p20_pool20_part_0015
    gPool5p20_pool20_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0018 : BasePool := (.leaf ⟨((6055, 550, 2450), (1030,
    -6377, -1114), (2290, 1414, -5977)), 2, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0019 : BasePool := (.leaf ⟨((-5465, -818, -3526), (3470,
    -3001, -4682), (-1030, -5770, 2935)), 2, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0020 : BasePool := (.node gPool5p20_pool20_part_0018
    gPool5p20_pool20_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0021 : BasePool := (.node gPool5p20_pool20_part_0017
    gPool5p20_pool20_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0022 : BasePool := (.leaf ⟨((5335, 3262,
    -1966), (3730, -5159, 1562), (-770, -2390, -6055)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0023 : BasePool := (.leaf ⟨((-2855, 4030,
    4310), (2770, 5143, -2974), (-5210, 526, -3943)), 2, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0024 : BasePool := (.node gPool5p20_pool20_part_0022
    gPool5p20_pool20_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0025 : BasePool := (.leaf ⟨((2455, -5410,
    2770), (-5042, -3481, -2330), (3394, -1258, -5465)), 3, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0026 : BasePool := (.leaf ⟨((-2233, 1606,
    -5950), (-4906, 3367, 2750), (3730, 5390, 55)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0027 : BasePool := (.node gPool5p20_pool20_part_0025
    gPool5p20_pool20_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0028 : BasePool := (.node gPool5p20_pool20_part_0024
    gPool5p20_pool20_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0029 : BasePool := (.node gPool5p20_pool20_part_0021
    gPool5p20_pool20_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0030 : BasePool := (.node gPool5p20_pool20_part_0014
    gPool5p20_pool20_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0031 : BasePool := (.leaf ⟨((-3001, -818, -5770), (-3470,
    5465, 1030), (4682, 3526, -2935)), 3, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0032 : BasePool := (.leaf ⟨((3305, -1010, 5570), (-5602,
    -1511, 3050), (814, -6298, -1625)), 3, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0033 : BasePool := (.node gPool5p20_pool20_part_0031
    gPool5p20_pool20_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0034 : BasePool := (.leaf ⟨((1031, -3842, 5210), (-6350,
    425, 1570), (-1258, -5294, -3655)), 3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0035 : BasePool := (.leaf ⟨((5095, -4090, -530), (4118,
    4999, 1010), (-226, -1118, 6455)), 3, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0036 : BasePool := (.node gPool5p20_pool20_part_0034
    gPool5p20_pool20_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0037 : BasePool := (.node gPool5p20_pool20_part_0033
    gPool5p20_pool20_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0038 : BasePool := (.leaf ⟨((-2473, 4486, -4090), (5914,
    2777, -530), (1370, -3890, -5095)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0039 : BasePool := (.leaf ⟨((167, 3106, -5770), (-194,
    -5767, -3110), (-6550, 250, -55)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0040 : BasePool := (.node gPool5p20_pool20_part_0038
    gPool5p20_pool20_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0041 : BasePool := (.leaf ⟨((4135, -1870, -4730), (-1342,
    -6281, 1310), (-4906, 142, -4345)), 3, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0042 : BasePool := (.leaf ⟨((2455, -310, 6070), (5462,
    -2759, -2350), (2666, 5938, -775)), 3, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0043 : BasePool := (.node gPool5p20_pool20_part_0041
    gPool5p20_pool20_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0044 : BasePool := (.node gPool5p20_pool20_part_0040
    gPool5p20_pool20_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0045 : BasePool := (.node gPool5p20_pool20_part_0037
    gPool5p20_pool20_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0046 : BasePool := (.leaf ⟨((5465, 1030, 3470), (-3526,
    2935, 4682), (-818, -5770, 3001)), 3, 2, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0047 : BasePool := (.leaf ⟨((-4649, 3110, 3418), (-4618,
    -3305, -3274), (170, -4730, 4535)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0048 : BasePool := (.node gPool5p20_pool20_part_0046
    gPool5p20_pool20_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0049 : BasePool := (.leaf ⟨((-3865, 3130, -4270), (1414,
    5705, 2902), (5102, 790, -4039)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0050 : BasePool := (.leaf ⟨((-1559, -250, -6362), (-4262,
    -4825, 1234), (-4730, 4430, 985)), 3, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0051 : BasePool := (.node gPool5p20_pool20_part_0049
    gPool5p20_pool20_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0052 : BasePool := (.node gPool5p20_pool20_part_0048
    gPool5p20_pool20_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0053 : BasePool := (.leaf ⟨((-4535, 170, -4730), (-2186,
    5735, 2302), (4198, 3170, -3911)), 3, 2,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0054 : BasePool := (.leaf ⟨((-5335, -770, -3730), (-1966,
    6055, 1562), (3262, 2390, -5159)), 3, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0055 : BasePool := (.node gPool5p20_pool20_part_0053
    gPool5p20_pool20_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0056 : BasePool := (.leaf ⟨((-2455, 5770, 1910), (-1546,
    -2585, 5822), (5878, 1730, 2329)), 3, 2,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0057 : BasePool := (.leaf ⟨((-2633, -2830, -5294), (1570,
    5255, -3590), (5794, -2710, -1433)), 3, 2, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0058 : BasePool := (.node gPool5p20_pool20_part_0056
    gPool5p20_pool20_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0059 : BasePool := (.node gPool5p20_pool20_part_0055
    gPool5p20_pool20_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0060 : BasePool := (.node gPool5p20_pool20_part_0052
    gPool5p20_pool20_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0061 : BasePool := (.node gPool5p20_pool20_part_0045
    gPool5p20_pool20_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0062 : BasePool := (.node gPool5p20_pool20_part_0030
    gPool5p20_pool20_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0063 : BasePool := (.leaf ⟨((6025, 1430, -2150), (-554,
    -4615,
    -4622), (-2522, 4430, -4121)), 3, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0064 : BasePool := (.leaf ⟨((-1465, 5230, -3670), (-6334,
    -695,
    1538), (838, 3890, 5209)), 3, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0065 : BasePool := (.node gPool5p20_pool20_part_0063
    gPool5p20_pool20_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0066 : BasePool := (.leaf ⟨((-3929, 5210, 622), (1622,
    1945,
    -6046), (-4990, -3470, -2455)), 3, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0067 : BasePool := (.leaf ⟨((2519, -6050, -142), (-4958,
    -1975,
    -3806), (3470, 1570, -5335)), 3, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0068 : BasePool := (.node gPool5p20_pool20_part_0066
    gPool5p20_pool20_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0069 : BasePool := (.node gPool5p20_pool20_part_0065
    gPool5p20_pool20_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0070 : BasePool := (.leaf ⟨((-2585, 4730, 3730),
    (5654, 505, 3278), (2078, 4510, -4279)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0071 : BasePool := (.leaf ⟨((-5255, -1930, -3410),
    (-3866,
    1625, 5038), (-638, 6050, -2441)), 3, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0072 : BasePool := (.node gPool5p20_pool20_part_0070
    gPool5p20_pool20_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0073 : BasePool := (.leaf ⟨((-3911, 3170, 4198), (2302,
    5735, -2186), (-4730, 170, -4535)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0074 : BasePool := (.leaf ⟨((-5321, -2830, 2578), (3022,
    -5815,
    -146), (2350, 1070, 6025)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0075 : BasePool := (.node gPool5p20_pool20_part_0073
    gPool5p20_pool20_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0076 : BasePool := (.node gPool5p20_pool20_part_0072
    gPool5p20_pool20_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0077 : BasePool := (.node gPool5p20_pool20_part_0069
    gPool5p20_pool20_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0078 : BasePool := (.leaf ⟨((3863, -5150,
    -1234), (4930, 4055, -1490), (1934, -50, 6263)), 3, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0079 : BasePool := (.leaf ⟨((1225, -6430, -350),
    (-526, -455, 6518), (-6418, -1190, -601)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0080 : BasePool := (.node gPool5p20_pool20_part_0078
    gPool5p20_pool20_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0081 : BasePool := (.leaf ⟨((6151, -1030,
    -2018), (-2182, -4265, -4474), (-610, 4870, -4345)), 3, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0082 : BasePool := (.leaf ⟨((4919, -4310,
    -442), (-842, -295, -6494), (4250, 4930, -775)), 3, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0083 : BasePool := (.node gPool5p20_pool20_part_0081
    gPool5p20_pool20_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0084 : BasePool := (.node gPool5p20_pool20_part_0080
    gPool5p20_pool20_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0085 : BasePool := (.leaf ⟨((-6455, 530, -1010), (226,
    -5095, -4118), (-1118, -4090, 4999)), 3, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0086 : BasePool := (.leaf ⟨((-4121, 2150, -4622), (-2522,
    -6025, -554), (-4430, 1430, 4615)), 3, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0087 : BasePool := (.node gPool5p20_pool20_part_0085
    gPool5p20_pool20_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0088 : BasePool := (.leaf ⟨((3481, 3050, 4642), (5258,
    -3575, -1594), (1790, 4570, -4345)), 3, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0089 : BasePool := (.leaf ⟨((-6377, 1490, 286), (-910,
    -4745, 4430), (1214, 4270, 4823)), 3, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0090 : BasePool := (.node gPool5p20_pool20_part_0088
    gPool5p20_pool20_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0091 : BasePool := (.node gPool5p20_pool20_part_0087
    gPool5p20_pool20_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0092 : BasePool := (.node gPool5p20_pool20_part_0084
    gPool5p20_pool20_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0093 : BasePool := (.node gPool5p20_pool20_part_0077
    gPool5p20_pool20_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0094 : BasePool := (.leaf ⟨((-4535, -3274, 3418), (-4730,
    3305, -3110), (-170, -4618,
    -4649)), 3, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0095 : BasePool := (.leaf ⟨((1415, -2954, 5678), (6070,
    -1225, -2150), (2030, 5722, 2471)),
    3, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0096 : BasePool := (.node gPool5p20_pool20_part_0094
    gPool5p20_pool20_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0097 : BasePool := (.leaf ⟨((3575, -5486, 302), (4430,
    2665,
    -4030), (3250, 2402, 5161)),
    3, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0098 : BasePool := (.leaf ⟨((4105, -4438, -2534), (1190,
    3991, -5062), (4970, 2710, 3305)), 3, 5,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0099 : BasePool := (.node gPool5p20_pool20_part_0097
    gPool5p20_pool20_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0100 : BasePool := (.node gPool5p20_pool20_part_0096
    gPool5p20_pool20_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0101 : BasePool := (.leaf ⟨((5495, 2974, 1982), (-770,
    4535,
    -4670), (-3490, 3682,
    4151)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0102 : BasePool := (.leaf ⟨((4105, -3010, -4130), (3010,
    -2857, 5074), (-4130, -5074,
    -407)), 3, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0103 : BasePool := (.node gPool5p20_pool20_part_0101
    gPool5p20_pool20_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0104 : BasePool := (.leaf ⟨((1225, -6418, 526), (350,
    601,
    6518), (-6430, -1190,
    455)), 3, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0105 : BasePool := (.leaf ⟨((-2935, -2042, -5494),
    (-3670,
    5431, -58), (4570, 3050,
    -3575)), 3, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0106 : BasePool := (.node gPool5p20_pool20_part_0104
    gPool5p20_pool20_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0107 : BasePool := (.node gPool5p20_pool20_part_0103
    gPool5p20_pool20_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0108 : BasePool := (.node gPool5p20_pool20_part_0100
    gPool5p20_pool20_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0109 : BasePool := (.leaf ⟨((1655, -6230, 1190), (1190,
    1513,
    6266), (-6230, -1366, 1513)), 3, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0110 : BasePool := (.leaf ⟨((-4585, 2506, -3958), (4570,
    1175,
    -4550), (-1030, -5942, -2569)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0111 : BasePool := (.node gPool5p20_pool20_part_0109
    gPool5p20_pool20_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0112 : BasePool := (.leaf ⟨((6455, 1126, 182), (1030,
    -5305,
    -3710), (-490, 3682, -5401)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0113 : BasePool := (.leaf ⟨((-3815, -4222, -3254),
    (-4130,
    4871,
    -1478), (3370, 1190, -5495)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0114 : BasePool := (.node gPool5p20_pool20_part_0112
    gPool5p20_pool20_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0115 : BasePool := (.node gPool5p20_pool20_part_0111
    gPool5p20_pool20_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0116 : BasePool := (.leaf ⟨((1655, -6314, 602),
    (6230, 1735, 1070), (-1190, 302, 6439)), 3, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0117 : BasePool := (.leaf ⟨((2695, -5230, 2890), (5950,
    2057, -1826), (550, 3374, 5593)), 3, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0118 : BasePool := (.node gPool5p20_pool20_part_0116
    gPool5p20_pool20_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0119 : BasePool := (.leaf ⟨((-5305, 2350, 3050), (-2270,
    -6103, 754), (3110, -446, 5753)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0120 : BasePool := (.leaf ⟨((6185, 2086, 602), (-70,
    -1625,
    6350), (2170, -5998, -1511)), 3, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0121 : BasePool := (.node gPool5p20_pool20_part_0119
    gPool5p20_pool20_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0122 : BasePool := (.node gPool5p20_pool20_part_0118
    gPool5p20_pool20_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0123 : BasePool := (.node gPool5p20_pool20_part_0115
    gPool5p20_pool20_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0124 : BasePool := (.node gPool5p20_pool20_part_0108
    gPool5p20_pool20_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0125 : BasePool := (.node gPool5p20_pool20_part_0093
    gPool5p20_pool20_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0126 : BasePool := (.node gPool5p20_pool20_part_0062
    gPool5p20_pool20_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0127 : BasePool := (.leaf ⟨((-2345, 4274, -4382), (-370,
    4585, 4670), (6110, 1918, -1399)), 3, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0128 : BasePool := (.leaf ⟨((-985, 6382, -1126), (-2830,
    601, 5882), (5830, 1370, 2665)), 3, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0129 : BasePool := (.node gPool5p20_pool20_part_0127
    gPool5p20_pool20_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0130 : BasePool := (.leaf ⟨((6265, -1630, -1030), (-1778,
    -3529, -5230), (746, 5278, -3815)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0131 : BasePool := (.leaf ⟨((6151, 2018, -1030), (610,
    -4345, -4870), (-2182, 4474, -4265)), 4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0132 : BasePool := (.node gPool5p20_pool20_part_0130
    gPool5p20_pool20_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0133 : BasePool := (.node gPool5p20_pool20_part_0129
    gPool5p20_pool20_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0134 : BasePool := (.leaf ⟨((6505, -610, 530), (338,
    5959,
    2710), (-734, -2662, 5945)), 4, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0135 : BasePool := (.leaf ⟨((3463, 2834, 4790), (-1534,
    -4937, 4030), (5350, -3250, -1945)), 4, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0136 : BasePool := (.node gPool5p20_pool20_part_0134
    gPool5p20_pool20_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0137 : BasePool := (.leaf ⟨((-2665, 5830, -1370), (5962,
    2441, -1210), (-566, -1738, -6295)), 4, 1, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0138 : BasePool := (.leaf ⟨((-2393, 5150, -3274), (-590,
    3305, 5630), (6074, 2350, -743)), 4, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0139 : BasePool := (.node gPool5p20_pool20_part_0137
    gPool5p20_pool20_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0140 : BasePool := (.node gPool5p20_pool20_part_0136
    gPool5p20_pool20_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0141 : BasePool := (.node gPool5p20_pool20_part_0133
    gPool5p20_pool20_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0142 : BasePool := (.leaf ⟨((5575, -3430, 350), (2534,
    3625,
    -4838), (2338, 4250, 4409)), 4,
    2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0143 : BasePool := (.leaf ⟨((-2441, 3410, -5038), (638,
    -5255, -3866), (-6050, -1930, 1625)), 4, 2, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0144 : BasePool := (.node gPool5p20_pool20_part_0142
    gPool5p20_pool20_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0145 : BasePool := (.leaf ⟨((-5735, 3170, 170), (-1454,
    -2935, 5678), (2822, 4930, 3271)), 4, 2, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0146 : BasePool := (.leaf ⟨((-1993, 1450, -6074), (2710,
    5945, 530), (5626, -2350, -2407)), 4, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0147 : BasePool := (.node gPool5p20_pool20_part_0145
    gPool5p20_pool20_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0148 : BasePool := (.node gPool5p20_pool20_part_0144
    gPool5p20_pool20_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0149 : BasePool := (.leaf ⟨((4297, -4930, 446), (-1010,
    -295, 6470), (-4846, -4310, -953)), 4, 2,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0150 : BasePool := (.leaf ⟨((-3625, 3430, -4250), (5354,
    1225, -3578), (-1078, -5450, -3479)), 4, 2, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0151 : BasePool := (.node gPool5p20_pool20_part_0149
    gPool5p20_pool20_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0152 : BasePool := (.leaf ⟨((-4585, 1030, 4570), (-3514,
    -4985, -2402), (3098, -4130, 4039)), 4, 2,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0153 : BasePool := (.leaf ⟨((2455, -6070, -310), (-2666,
    -775, -5938), (5462, 2350, -2759)), 4, 2, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0154 : BasePool := (.node gPool5p20_pool20_part_0152
    gPool5p20_pool20_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0155 : BasePool := (.node gPool5p20_pool20_part_0151
    gPool5p20_pool20_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0156 : BasePool := (.node gPool5p20_pool20_part_0148
    gPool5p20_pool20_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0157 : BasePool := (.node gPool5p20_pool20_part_0141
    gPool5p20_pool20_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0158 : BasePool := (.leaf ⟨((-5321, -2350, -3022),
    (-2578,
    6025, -146),
    (2830, 1070, -5815)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0159 : BasePool := (.leaf ⟨((5801, 2890, 982), (118,
    1895,
    -6274), (-3050,
    5570, 1625)), 4, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0160 : BasePool := (.node gPool5p20_pool20_part_0158
    gPool5p20_pool20_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0161 : BasePool := (.leaf ⟨((3481, -5410, -1258), (5042,
    2455, 3394), (-2330,
    -2770, 5465)), 4, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0162 : BasePool := (.leaf ⟨((6215, 1570, -1370), (1906,
    -6025, 1742), (-842, -2050,
    -6169)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0163 : BasePool := (.node gPool5p20_pool20_part_0161
    gPool5p20_pool20_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0164 : BasePool := (.node gPool5p20_pool20_part_0160
    gPool5p20_pool20_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0165 : BasePool := (.leaf ⟨((6281, 1870, 142), (-1342,
    4135,
    4906), (1310,
    -4730, 4345)), 4, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0166 : BasePool := (.leaf ⟨((3865, -3130, -4270), (1414,
    5705, -2902), (5102, 790,
    4039)), 4, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0167 : BasePool := (.node gPool5p20_pool20_part_0165
    gPool5p20_pool20_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0168 : BasePool := (.leaf ⟨((-2441, 6050, 638), (-5038,
    -1625, -3866), (-3410,
    -1930, 5255)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0169 : BasePool := (.leaf ⟨((-4519, -4550, -1358), (-742,
    -1175, 6406), (-4690,
    4570, 295)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0170 : BasePool := (.node gPool5p20_pool20_part_0168
    gPool5p20_pool20_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0171 : BasePool := (.node gPool5p20_pool20_part_0167
    gPool5p20_pool20_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0172 : BasePool := (.node gPool5p20_pool20_part_0164
    gPool5p20_pool20_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0173 : BasePool := (.leaf ⟨((-5881, 2770, -842), (2158,
    5465,
    2906), (1930, 2330, -5815)), 4, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0174 : BasePool := (.leaf ⟨((5273, 1450, -3614), (250,
    5945,
    2750),
    (3886, -2350, 4727)), 4, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0175 : BasePool := (.node gPool5p20_pool20_part_0173
    gPool5p20_pool20_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0176 : BasePool := (.leaf ⟨((-4121, 4310, -2722), (278,
    -3305,
    -5654), (-5090, -3670, 1895)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0177 : BasePool := (.leaf ⟨((-1001, 5330, -3682), (1282,
    3815,
    5174), (6350, 70, -1625)), 4, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0178 : BasePool := (.node gPool5p20_pool20_part_0176
    gPool5p20_pool20_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0179 : BasePool := (.node gPool5p20_pool20_part_0175
    gPool5p20_pool20_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0180 : BasePool := (.leaf ⟨((2743, 2450, 5426), (-1630,
    6055, -1910), (-5726, -550, 3143)), 4, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0181 : BasePool := (.leaf ⟨((2855, -638, 5866), (-910,
    6391,
    1138), (-5830, -1310, 2695)), 4, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0182 : BasePool := (.node gPool5p20_pool20_part_0180
    gPool5p20_pool20_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0183 : BasePool := (.leaf ⟨((6055, 158, -2506), (2290,
    -3031,
    5342), (-1030, -5810, -2855)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0184 : BasePool := (.leaf ⟨((-5305, 3850, -50), (-1030,
    -1337,
    6334), (3710, 5134, 1687)), 4, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0185 : BasePool := (.node gPool5p20_pool20_part_0183
    gPool5p20_pool20_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0186 : BasePool := (.node gPool5p20_pool20_part_0182
    gPool5p20_pool20_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0187 : BasePool := (.node gPool5p20_pool20_part_0179
    gPool5p20_pool20_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0188 : BasePool := (.node gPool5p20_pool20_part_0172
    gPool5p20_pool20_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0189 : BasePool := (.node gPool5p20_pool20_part_0157
    gPool5p20_pool20_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0190 : BasePool := (.leaf ⟨((3065, 58, 5794), (-5770,
    -569,
    3058), (530, -6530, -215)), 4, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0191 : BasePool := (.leaf ⟨((5305,
    2270, 3110), (2350, -6103, 446), (3050, 754, -5753)), 4, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0192 : BasePool := (.node gPool5p20_pool20_part_0190
    gPool5p20_pool20_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0193 : BasePool := (.leaf ⟨((-905,
    170, -6490), (-6410, -1063, 866), (-1030, 6466, 313)), 4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0194 : BasePool := (.leaf ⟨((-455, 1190,
    -6430), (2330, -5993, -1274), (-6110, -2374, -7)), 4, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0195 : BasePool := (.node gPool5p20_pool20_part_0193
    gPool5p20_pool20_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0196 : BasePool := (.node gPool5p20_pool20_part_0192
    gPool5p20_pool20_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0197 : BasePool := (.leaf ⟨((-2695, 5230, 2890), (5950,
    2057, 1826), (550, 3374, -5593)), 4, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0198 : BasePool := (.leaf ⟨((-1945,
    6250, -350), (2330, 1063, 6034), (5810, 1666, -2537)), 4, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0199 : BasePool := (.node gPool5p20_pool20_part_0197
    gPool5p20_pool20_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0200 : BasePool := (.leaf ⟨((3655,
    -1870, -5110), (4990, -1303, 4046), (-2170, -6146, 697)), 4, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0201 : BasePool := (.leaf ⟨((3305, 1918,
    5326), (5390, -2951, -2282), (1730, 5530, -3065)), 4, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0202 : BasePool := (.node gPool5p20_pool20_part_0200
    gPool5p20_pool20_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0203 : BasePool := (.node gPool5p20_pool20_part_0199
    gPool5p20_pool20_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0204 : BasePool := (.node gPool5p20_pool20_part_0196
    gPool5p20_pool20_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0205 : BasePool := (.leaf ⟨((-3625, -2534, -4838), (3430,
    -5575, 350), (-4250, -2338, 4409)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0206 : BasePool := (.leaf ⟨((-2695, 826, -5918), (3130,
    -5335, -2170), (-5090, -3718, 1799)), 4, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0207 : BasePool := (.node gPool5p20_pool20_part_0205
    gPool5p20_pool20_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0208 : BasePool := (.leaf ⟨((-5705, -118, -3226), (-2390,
    -4249, 4382), (-2170, 4990, 3655)), 4, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0209 : BasePool := (.leaf ⟨((6025, 146, -2578), (-1070,
    -5815, -2830), (-2350, 3022, -5321)), 4, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0210 : BasePool := (.node gPool5p20_pool20_part_0208
    gPool5p20_pool20_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0211 : BasePool := (.node gPool5p20_pool20_part_0207
    gPool5p20_pool20_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0212 : BasePool := (.leaf ⟨((1975, -3694, 5042), (1570,
    -4825, -4150), (6050, 2458, -569)), 4, 6,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0213 : BasePool := (.leaf ⟨((805, 920, 6440), (-6440,
    -805,
    920), (920, -6440, 805)), 4, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0214 : BasePool := (.node gPool5p20_pool20_part_0212
    gPool5p20_pool20_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0215 : BasePool := (.leaf ⟨((-1863, -2070, -5934), (6210,
    345, -2070), (966, -6210, 1863)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0216 : BasePool := (.leaf ⟨((1045, -4180, 4940), (-380,
    -5035, -4180), (6460, 380, -1045)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0217 : BasePool := (.node gPool5p20_pool20_part_0215
    gPool5p20_pool20_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0218 : BasePool := (.node gPool5p20_pool20_part_0214
    gPool5p20_pool20_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0219 : BasePool := (.node gPool5p20_pool20_part_0211
    gPool5p20_pool20_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0220 : BasePool := (.node gPool5p20_pool20_part_0204
    gPool5p20_pool20_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0221 : BasePool := (.leaf ⟨((1449, 5382, -3450), (-6210,
    345, -2070), (-1518, 3726,
    5175)), 0, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0222 : BasePool := (.leaf ⟨((3705, 1710, 5130), (-1710,
    -5529, 3078), (5130, -3078, -2679)),
    0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0223 : BasePool := (.node gPool5p20_pool20_part_0221
    gPool5p20_pool20_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0224 : BasePool := (.leaf ⟨((-1955, 5980, -1840), (5980,
    1219, -2392), (-1840, -2392,
    -5819)), 2, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0225 : BasePool := (.leaf ⟨((-3781, 5320, -608), (4408,
    3515, 3344), (3040, 1520, -5605)),
    4, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0226 : BasePool := (.node gPool5p20_pool20_part_0224
    gPool5p20_pool20_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0227 : BasePool := (.node gPool5p20_pool20_part_0223
    gPool5p20_pool20_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0228 : BasePool := (.leaf ⟨((1155, 3240, 5580), (2520,
    -5445, 2640), (5940, 1680,
    -2205)), 0, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0229 : BasePool := (.leaf ⟨((-775, 6350, 1430), (6070,
    1225,
    -2150), (-2350, 1070,
    -6025)), 1, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0230 : BasePool := (.node gPool5p20_pool20_part_0228
    gPool5p20_pool20_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0231 : BasePool := (.leaf ⟨((4985, -1370, 4030), (-4130,
    -55, 5090), (-1030, -6410,
    -905)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0232 : BasePool := (.leaf ⟨((-1735, -4870, 4030), (-1070,
    4345, 4790), (-6230, 610,
    -1945)), 2, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0233 : BasePool := (.node gPool5p20_pool20_part_0231
    gPool5p20_pool20_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0234 : BasePool := (.node gPool5p20_pool20_part_0230
    gPool5p20_pool20_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0235 : BasePool := (.node gPool5p20_pool20_part_0227
    gPool5p20_pool20_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0236 : BasePool := (.leaf ⟨((-775, -1430, -6350), (2350,
    -6025,
    1070), (-6070, -2150, 1225)), 4, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0237 : BasePool := (.leaf ⟨((315, -2880, 5880), (1344,
    -5733, -2880),
    (6408, 1344, 315)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0238 : BasePool := (.node gPool5p20_pool20_part_0236
    gPool5p20_pool20_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0239 : BasePool := (.leaf ⟨((315, 504, -6528), (-5880,
    -2853, -504),
    (-2880, 5880, 315)), 0, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0240 : BasePool := (.leaf ⟨((2115, 5508, -2856), (1020,
    -3285, -5580), (-6120,
    1356, -1917)), 0, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0241 : BasePool := (.node gPool5p20_pool20_part_0239
    gPool5p20_pool20_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0242 : BasePool := (.node gPool5p20_pool20_part_0238
    gPool5p20_pool20_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0243 : BasePool := (.leaf ⟨((-5445, 2520, -2640), (-600,
    4059,
    5112), (3600, 4488, -3141)), 0, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0244 : BasePool := (.leaf ⟨((-5595, 3240, 1080), (3240,
    5691, -288),
    (-1080, 288, -6459)), 0, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0245 : BasePool := (.node gPool5p20_pool20_part_0243
    gPool5p20_pool20_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0246 : BasePool := (.leaf ⟨((5445, -600, 3600), (600,
    6525,
    180),
    (-3600, 180, 5475)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0247 : BasePool := (.leaf ⟨((-5255, 1930, -3410), (-2830,
    -5815, 1070), (-2710,
    2330, 5495)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0248 : BasePool := (.node gPool5p20_pool20_part_0246
    gPool5p20_pool20_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0249 : BasePool := (.node gPool5p20_pool20_part_0245
    gPool5p20_pool20_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0250 : BasePool := (.node gPool5p20_pool20_part_0242
    gPool5p20_pool20_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0251 : BasePool := (.node gPool5p20_pool20_part_0235
    gPool5p20_pool20_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0252 : BasePool := (.node gPool5p20_pool20_part_0220
    gPool5p20_pool20_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0253 : BasePool := (.node gPool5p20_pool20_part_0189
    gPool5p20_pool20_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0254 : BasePool := (.node gPool5p20_pool20_part_0126
    gPool5p20_pool20_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0255 : BasePool := (.leaf ⟨((-5495, -770, -3490), (3370,
    1015, -5530), (1190, -6430, -455)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0256 : BasePool := (.leaf ⟨((-3305, 3110, 4730), (-5390,
    -55, -3730), (-1730, -5770, 2585)), 4, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0257 : BasePool := (.node gPool5p20_pool20_part_0255
    gPool5p20_pool20_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0258 : BasePool := (.leaf ⟨((-6215, 1370, -1570), (-2030,
    -5095, 3590), (-470, 3890, 5255)), 4, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0259 : BasePool := (.leaf ⟨((-27, -6336, -1680), (-4800,
    -1125, 4320), (-4464, 1248, -4635)), 0, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0260 : BasePool := (.node gPool5p20_pool20_part_0258
    gPool5p20_pool20_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0261 : BasePool := (.node gPool5p20_pool20_part_0257
    gPool5p20_pool20_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0262 : BasePool := (.leaf ⟨((-2709, -2412, 5460), (588,
    5859, 2880), (-5940, 1680, -2205)), 0, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0263 : BasePool := (.leaf ⟨((-315, -4920, 4320), (-1224,
    4293, 4800), (-6432, -576, -1125)), 0, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0264 : BasePool := (.node gPool5p20_pool20_part_0262
    gPool5p20_pool20_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0265 : BasePool := (.leaf ⟨((-2403, -180, 6096), (2004,
    6165, 972), (-5760, 2220, -2205)), 0, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0266 : BasePool := (.leaf ⟨((675, 6048, -2436), (-1680,
    -2205, -5940), (-6300, 1236, 1323)), 0, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0267 : BasePool := (.node gPool5p20_pool20_part_0265
    gPool5p20_pool20_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0268 : BasePool := (.node gPool5p20_pool20_part_0264
    gPool5p20_pool20_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0269 : BasePool := (.node gPool5p20_pool20_part_0261
    gPool5p20_pool20_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0270 : BasePool := (.leaf ⟨((6075, -264, 2448), (-1800,
    -4923, 3936), (1680, -4320, -4635)),
    0, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0271 : BasePool := (.leaf ⟨((-2205, -2880, 5460), (-1680,
    5859, 2412), (-5940, -588, -2709)), 0,
    5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0272 : BasePool := (.node gPool5p20_pool20_part_0270
    gPool5p20_pool20_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0273 : BasePool := (.leaf ⟨((765, -3564, -5448), (-6420,
    -1323, -36), (-1080, 5340, -3645)),
    0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0274 : BasePool := (.leaf ⟨((6407, 926, -1030), (-674,
    6343,
    1510), (1210, -1370, 6295)), 1, 1, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0275 : BasePool := (.node gPool5p20_pool20_part_0273
    gPool5p20_pool20_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0276 : BasePool := (.node gPool5p20_pool20_part_0272
    gPool5p20_pool20_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0277 : BasePool := (.leaf ⟨((-6263, -134, 1930), (1366,
    -4937, 4090), (1370, 4310, 4745)),
    1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0278 : BasePool := (.leaf ⟨((839, -4690, 4502), (5698,
    -1655, -2786), (3130, 4270, 3865)), 1, 2, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0279 : BasePool := (.node gPool5p20_pool20_part_0277
    gPool5p20_pool20_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0280 : BasePool := (.leaf ⟨((649, 250, -6518), (-2582,
    6025,
    -26), (5990, 2570, 695)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0281 : BasePool := (.leaf ⟨((2935, 2074, 5482), (5770,
    55,
    -3110), (-1030, 6218, -1801)), 1, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0282 : BasePool := (.node gPool5p20_pool20_part_0280
    gPool5p20_pool20_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0283 : BasePool := (.node gPool5p20_pool20_part_0279
    gPool5p20_pool20_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0284 : BasePool := (.node gPool5p20_pool20_part_0276
    gPool5p20_pool20_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0285 : BasePool := (.node gPool5p20_pool20_part_0269
    gPool5p20_pool20_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0286 : BasePool := (.leaf ⟨((3815, -5278, 746), (-5230,
    -3529, 1778), (-1030, -1630,
    -6265)), 1, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0287 : BasePool := (.leaf ⟨((6025, -1238, 2266), (2150,
    5591, -2662), (-1430, 3190,
    5545)), 1, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0288 : BasePool := (.node gPool5p20_pool20_part_0286
    gPool5p20_pool20_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0289 : BasePool := (.leaf ⟨((-4825, -2458, -3694), (4150,
    -569, -5042), (1570,
    -6050, 1975)), 1, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0290 : BasePool := (.leaf ⟨((-3065, -2282, 5326), (-5530,
    2951, -1918), (-1730,
    -5390, -3305)), 1, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0291 : BasePool := (.node gPool5p20_pool20_part_0289
    gPool5p20_pool20_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0292 : BasePool := (.node gPool5p20_pool20_part_0288
    gPool5p20_pool20_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0293 : BasePool := (.leaf ⟨((425, -2206, 6158), (1570,
    6025,
    2050),
    (-6350, 1342, 919)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0294 : BasePool := (.leaf ⟨((1655, 602, 6314), (-1190,
    6439,
    -302), (-6230,
    -1070, 1735)), 1, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0295 : BasePool := (.node gPool5p20_pool20_part_0293
    gPool5p20_pool20_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0296 : BasePool := (.leaf ⟨((-4039, -790, -5102), (-2902,
    5705, 1414),
    (4270, 3130, -3865)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0297 : BasePool := (.leaf ⟨((2935, 3670, -4570), (-5846,
    1465, -2578), (-422,
    5230, 3929)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0298 : BasePool := (.node gPool5p20_pool20_part_0296
    gPool5p20_pool20_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0299 : BasePool := (.node gPool5p20_pool20_part_0295
    gPool5p20_pool20_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0300 : BasePool := (.node gPool5p20_pool20_part_0292
    gPool5p20_pool20_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0301 : BasePool := (.leaf ⟨((3415, 2434, -5038), (530,
    5735,
    3130), (5570, -2038, 2791)), 2, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0302 : BasePool := (.leaf ⟨((-1015, 5606, -3242), (-3370,
    2345,
    5110), (5530, 2458, 2519)), 2, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0303 : BasePool := (.node gPool5p20_pool20_part_0301
    gPool5p20_pool20_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0304 : BasePool := (.leaf ⟨((3655, -5294, -1258), (-1570,
    425,
    -6350), (5210, 3842, -1031)), 2, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0305 : BasePool := (.leaf ⟨((5815, -842, 2906), (-1930,
    -5881, 2158),
    (2330, -2770, -5465)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0306 : BasePool := (.node gPool5p20_pool20_part_0304
    gPool5p20_pool20_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0307 : BasePool := (.node gPool5p20_pool20_part_0303
    gPool5p20_pool20_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0308 : BasePool := (.leaf ⟨((1895, -4810, 4030), (4810,
    3817, 2294), (-4030, 2294, 4633)), 2, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0309 : BasePool := (.leaf ⟨((-937, -2966, 5770), (3866,
    -4937,
    -1910), (5210, 3130, 2455)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0310 : BasePool := (.node gPool5p20_pool20_part_0308
    gPool5p20_pool20_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0311 : BasePool := (.leaf ⟨((2119, 3842, -4870), (4430,
    2665,
    4030), (4342, -4594, -1735)), 4, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0312 : BasePool := (.leaf ⟨((5671, 2270, 2378), (-3278,
    4265, 3746),
    (-250, -4430, 4825)), 4, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0313 : BasePool := (.node gPool5p20_pool20_part_0311
    gPool5p20_pool20_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0314 : BasePool := (.node gPool5p20_pool20_part_0310
    gPool5p20_pool20_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0315 : BasePool := (.node gPool5p20_pool20_part_0307
    gPool5p20_pool20_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0316 : BasePool := (.node gPool5p20_pool20_part_0300
    gPool5p20_pool20_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0317 : BasePool := (.node gPool5p20_pool20_part_0285
    gPool5p20_pool20_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0318 : BasePool := (.leaf ⟨((-4745,
    -4270, 1490), (-2114, 185, -6202), (3998, -4970, -1511)), 4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0319 : BasePool := (.leaf ⟨((697, -910,
    -6454), (5810, -2855, 1030), (-2954, -5830, 503)), 4, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0320 : BasePool := (.node gPool5p20_pool20_part_0318
    gPool5p20_pool20_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0321 : BasePool := (.leaf ⟨((4039, -4570,
    2402), (-3098, -4585, -3514), (4130, 1030, -4985)), 4, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0322 : BasePool := (.leaf ⟨((41, -470, 6538),
    (-2038, -6215, -434), (6230, -2030, -185)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0323 : BasePool := (.node gPool5p20_pool20_part_0321
    gPool5p20_pool20_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0324 : BasePool := (.node gPool5p20_pool20_part_0320
    gPool5p20_pool20_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0325 : BasePool := (.leaf ⟨((-3655,
    -4730, -2690), (2966, 985, -5762), (4562, -4430, 1591)), 4, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0326 : BasePool := (.leaf ⟨((-5305, 2350,
    -3050), (-2270, -6103, -754), (-3110, 446, 5753)), 4, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0327 : BasePool := (.node gPool5p20_pool20_part_0325
    gPool5p20_pool20_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0328 : BasePool := (.leaf ⟨((55, -1594,
    -6358), (-1370, 6215, -1570), (6410, 1342, -281)), 4, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0329 : BasePool := (.leaf ⟨((3865, -1414, 5102),
    (3130, 5705, -790), (-4270, 2902, 4039)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0330 : BasePool := (.node gPool5p20_pool20_part_0328
    gPool5p20_pool20_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0331 : BasePool := (.node gPool5p20_pool20_part_0327
    gPool5p20_pool20_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0332 : BasePool := (.node gPool5p20_pool20_part_0324
    gPool5p20_pool20_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0333 : BasePool := (.leaf ⟨((5795, -380, 3040), (-380,
    6365,
    1520), (-3040, -1520, 5605)), 4, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0334 : BasePool := (.leaf ⟨((-5035, 4180, -380), (-380,
    -1045, -6460), (-4180, -4940, 1045)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0335 : BasePool := (.node gPool5p20_pool20_part_0333
    gPool5p20_pool20_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0336 : BasePool := (.leaf ⟨((-1955, -5060, 3680), (5060,
    989, 4048), (-3680, 4048, 3611)), 2, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0337 : BasePool := (.leaf ⟨((2461, -3220, -5152), (-3220,
    -5405, 1840), (-5152, 1840, -3611)), 4, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0338 : BasePool := (.node gPool5p20_pool20_part_0336
    gPool5p20_pool20_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0339 : BasePool := (.node gPool5p20_pool20_part_0335
    gPool5p20_pool20_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0340 : BasePool := (.leaf ⟨((455, 6110, 2330), (4810,
    -1895,
    4030), (4430, 1430, -4615)), 1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0341 : BasePool := (.leaf ⟨((-695, 3890, -5230), (5990,
    2455, 1030), (2570, -4670, -3815)), 4, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0342 : BasePool := (.node gPool5p20_pool20_part_0340
    gPool5p20_pool20_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0343 : BasePool := (.leaf ⟨((-6165, -1476, 1668), (-1020,
    -2493, -5976), (1980, -5880, 2115)), 0, 6, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0344 : BasePool := (.leaf ⟨((-3655, 5210, -1570), (4990,
    2455, -3470), (-2170, -3130, -5335)), 1, 0, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0345 : BasePool := (.node gPool5p20_pool20_part_0343
    gPool5p20_pool20_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0346 : BasePool := (.node gPool5p20_pool20_part_0342
    gPool5p20_pool20_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0347 : BasePool := (.node gPool5p20_pool20_part_0339
    gPool5p20_pool20_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0348 : BasePool := (.node gPool5p20_pool20_part_0332
    gPool5p20_pool20_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0349 : BasePool := (.leaf ⟨((-4375, 2050, -4430), (-2570,
    -6025, -250),
    (-4150, 1570, 4825)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0350 : BasePool := (.leaf ⟨((195, 3960, -5220), (5544,
    -2883, -1980),
    (-3492, -4356, -3435)), 0, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0351 : BasePool := (.node gPool5p20_pool20_part_0349
    gPool5p20_pool20_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0352 : BasePool := (.leaf ⟨((27, 6336, -1680), (-4800,
    -1125,
    -4320), (-4464, 1248, 4635)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0353 : BasePool := (.leaf ⟨((-6147, 504, -2220), (600,
    6525,
    -180),
    (2196, -372, -6165)), 0, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0354 : BasePool := (.node gPool5p20_pool20_part_0352
    gPool5p20_pool20_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0355 : BasePool := (.node gPool5p20_pool20_part_0351
    gPool5p20_pool20_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0356 : BasePool := (.leaf ⟨((6075, -1800, 1680), (-2424,
    -5157, 3240), (432, -3624, -5445)), 0, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0357 : BasePool := (.leaf ⟨((675, -6300, -1680), (-5124,
    -1557,
    3780), (-4032, 924, -5085)), 0, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0358 : BasePool := (.node gPool5p20_pool20_part_0356
    gPool5p20_pool20_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0359 : BasePool := (.leaf ⟨((-5355, 2220, 3060), (-2988,
    765,
    -5784), (-2316, -6120, 387)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0360 : BasePool := (.leaf ⟨((2115, 5880, -1980), (-72,
    2115,
    6204),
    (6204, -1980, 747)), 0, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0361 : BasePool := (.node gPool5p20_pool20_part_0359
    gPool5p20_pool20_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0362 : BasePool := (.node gPool5p20_pool20_part_0358
    gPool5p20_pool20_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0363 : BasePool := (.node gPool5p20_pool20_part_0355
    gPool5p20_pool20_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0364 : BasePool := (.leaf ⟨((765, 4716, -4488),
    (2220, -4437, -4284), (-6120, -1020, -2115)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0365 : BasePool := (.leaf ⟨((5767, 3106, 250),
    (-194, -167, 6550), (3110, -5770, -55)), 1, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0366 : BasePool := (.node gPool5p20_pool20_part_0364
    gPool5p20_pool20_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0367 : BasePool := (.leaf ⟨((-743, -6074, 2350),
    (3274, -2393, -5150), (5630, 590, 3305)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0368 : BasePool := (.leaf ⟨((233, -6550, -106), (-1370,
    55, -6410), (6406, 250, -1367)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0369 : BasePool := (.node gPool5p20_pool20_part_0367
    gPool5p20_pool20_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0370 : BasePool := (.node gPool5p20_pool20_part_0366
    gPool5p20_pool20_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0371 : BasePool := (.leaf ⟨((695, 2570, 5990),
    (-6250, -1447, 1346), (1850, -5854, 2297)), 1, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0372 : BasePool := (.leaf ⟨((1801, 3110, -5482),
    (-6218, -55, -2074), (-1030, 5770, 2935)), 4, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0373 : BasePool := (.node gPool5p20_pool20_part_0371
    gPool5p20_pool20_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0374 : BasePool := (.leaf ⟨((-3045, 5040,
    -2880), (-720, -3555, -5460), (-5760, -2220, 2205)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0375 : BasePool := (.leaf ⟨((-6075, 1800,
    -1680), (1800, 195, -6300), (-1680, -6300, -675)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0376 : BasePool := (.node gPool5p20_pool20_part_0374
    gPool5p20_pool20_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0377 : BasePool := (.node gPool5p20_pool20_part_0373
    gPool5p20_pool20_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0378 : BasePool := (.node gPool5p20_pool20_part_0370
    gPool5p20_pool20_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0379 : BasePool := (.node gPool5p20_pool20_part_0363
    gPool5p20_pool20_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0380 : BasePool := (.node gPool5p20_pool20_part_0348
    gPool5p20_pool20_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0381 : BasePool := (.node gPool5p20_pool20_part_0317
    gPool5p20_pool20_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0382 : BasePool := (.leaf ⟨((-1735, -4870, -4030),
    (-1070,
    4345, -4790), (6230, -610,
    -1945)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0383 : BasePool := (.leaf ⟨((2115, -2856, -5508), (6120,
    1917, 1356), (1020, -5580,
    3285)), 0, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0384 : BasePool := (.node gPool5p20_pool20_part_0382
    gPool5p20_pool20_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0385 : BasePool := (.leaf ⟨((-3285, -5508, -1356),
    (-1020,
    2115, -6120), (5580,
    -2856, -1917)), 0, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0386 : BasePool := (.leaf ⟨((-6525, 504, -372), (600,
    6147,
    -2196), (180, -2220,
    -6165)), 0, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0387 : BasePool := (.node gPool5p20_pool20_part_0385
    gPool5p20_pool20_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0388 : BasePool := (.node gPool5p20_pool20_part_0384
    gPool5p20_pool20_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0389 : BasePool := (.leaf ⟨((1511, 1490, -6202), (3998,
    4745, 2114), (4970,
    -4270, 185)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0390 : BasePool := (.leaf ⟨((3625, 3430, 4250), (5354,
    -1225, -3578), (-1078, 5450,
    -3479)), 2, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0391 : BasePool := (.node gPool5p20_pool20_part_0389
    gPool5p20_pool20_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0392 : BasePool := (.leaf ⟨((-887, -610, -6466), (610,
    -6505, 530), (-6466, -530,
    937)), 4, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0393 : BasePool := (.leaf ⟨((-1465, 3670, 5230), (5846,
    2935, -422), (-2578, 4570, -3929)),
    4, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0394 : BasePool := (.node gPool5p20_pool20_part_0392
    gPool5p20_pool20_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0395 : BasePool := (.node gPool5p20_pool20_part_0391
    gPool5p20_pool20_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0396 : BasePool := (.node gPool5p20_pool20_part_0388
    gPool5p20_pool20_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0397 : BasePool := (.leaf ⟨((855, 6042, -2394), (-5130,
    -855, -3990),
    (-3990, 2394, 4617)), 0, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0398 : BasePool := (.leaf ⟨((-5605, 1520, -3040), (-1520,
    4123, 4864), (3040,
    4864, -3173)), 1, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0399 : BasePool := (.node gPool5p20_pool20_part_0397
    gPool5p20_pool20_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0400 : BasePool := (.leaf ⟨((475, -6536, 152), (5320,
    475,
    3800), (-3800,
    -152, 5339)), 2, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0401 : BasePool := (.leaf ⟨((-4163, -184, 5060), (4600,
    -2875, 3680), (2116, 5888,
    1955)), 4, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0402 : BasePool := (.node gPool5p20_pool20_part_0400
    gPool5p20_pool20_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0403 : BasePool := (.node gPool5p20_pool20_part_0399
    gPool5p20_pool20_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0404 : BasePool := (.leaf ⟨((-195, -6552, -36), (-6120,
    195,
    -2340), (2340,
    -36, -6123)), 0, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0405 : BasePool := (.leaf ⟨((-4515, 3780, -2880), (-1980,
    2115, 5880), (4320, 4920,
    -315)), 0, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0406 : BasePool := (.node gPool5p20_pool20_part_0404
    gPool5p20_pool20_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0407 : BasePool := (.leaf ⟨((-1225, 5450, -3430), (6430,
    1225, -350), (350, -3430,
    -5575)), 1, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0408 : BasePool := (.leaf ⟨((-2665, -4030, 4430), (5830,
    -2855, 910), (1370, 4310, 4745)),
    1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0409 : BasePool := (.node gPool5p20_pool20_part_0407
    gPool5p20_pool20_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0410 : BasePool := (.node gPool5p20_pool20_part_0406
    gPool5p20_pool20_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0411 : BasePool := (.node gPool5p20_pool20_part_0403
    gPool5p20_pool20_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0412 : BasePool := (.node gPool5p20_pool20_part_0396
    gPool5p20_pool20_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0413 : BasePool := (.leaf ⟨((2853, 504, -5880), (-5880,
    -315,
    -2880), (-504, 6528, 315)), 0, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0414 : BasePool := (.leaf ⟨((765, -6228, 1896), (6420,
    405,
    -1260),
    (1080, 2004, 6147)), 0, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0415 : BasePool := (.node gPool5p20_pool20_part_0413
    gPool5p20_pool20_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0416 : BasePool := (.leaf ⟨((5085, 3612, 2016), (3780,
    -5355, 60),
    (1680, 1116, -6237)), 0, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0417 : BasePool := (.leaf ⟨((-405, 6540, -180), (1260,
    -99,
    -6432), (-6420,
    -432, -1251)), 0, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0418 : BasePool := (.node gPool5p20_pool20_part_0416
    gPool5p20_pool20_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0419 : BasePool := (.node gPool5p20_pool20_part_0415
    gPool5p20_pool20_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0420 : BasePool := (.leaf ⟨((1735, 4870, 4030), (5626,
    -3095,
    1318), (2882, 3110, -4999)), 1, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0421 : BasePool := (.leaf ⟨((-1735, -4030, 4870), (-4594,
    -2665,
    -3842), (4342, -4430, -2119)), 2, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0422 : BasePool := (.node gPool5p20_pool20_part_0420
    gPool5p20_pool20_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0423 : BasePool := (.leaf ⟨((6455, 182, 1126), (-490,
    -5401,
    3682), (1030, -3710, -5305)), 2, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0424 : BasePool := (.leaf ⟨((3065, -5794, 58), (-530,
    -215,
    6530),
    (-5770, -3058, -569)), 2, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0425 : BasePool := (.node gPool5p20_pool20_part_0423
    gPool5p20_pool20_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0426 : BasePool := (.node gPool5p20_pool20_part_0422
    gPool5p20_pool20_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0427 : BasePool := (.node gPool5p20_pool20_part_0419
    gPool5p20_pool20_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0428 : BasePool := (.leaf ⟨((4265, 842, 4906),
    (-4870, -631, 4342), (1030, -6470, 215)), 2, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0429 : BasePool := (.leaf ⟨((-3065, 5630, 1370), (4702,
    1511, 4310), (3386, 2998, -4745)), 4, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0430 : BasePool := (.node gPool5p20_pool20_part_0428
    gPool5p20_pool20_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0431 : BasePool := (.leaf ⟨((-5575, 350, -3430), (1778,
    5879, -2290), (2954, -2878, -5095)), 1, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0432 : BasePool := (.leaf ⟨((2345, 6110, -370), (-4382,
    1399,
    -4670), (-4274, 1918, 4585)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0433 : BasePool := (.node gPool5p20_pool20_part_0431
    gPool5p20_pool20_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0434 : BasePool := (.node gPool5p20_pool20_part_0430
    gPool5p20_pool20_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0435 : BasePool := (.leaf ⟨((2695, 5950, 550),
    (-5230, 2057, 3374), (2890, -1826, 5593)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0436 : BasePool := (.leaf ⟨((2585, 6022, -146), (5770,
    -2521, -1822), (-1730, 590, -6295)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0437 : BasePool := (.node gPool5p20_pool20_part_0435
    gPool5p20_pool20_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0438 : BasePool := (.leaf ⟨((-455, 1802, -6286), (4810,
    4361, 902), (4430, -4550, -1625)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0439 : BasePool := (.leaf ⟨((-805, 4600, 4600), (-4600,
    2875,
    -3680), (-4600, -3680, 2875)), 4, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0440 : BasePool := (.node gPool5p20_pool20_part_0438
    gPool5p20_pool20_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0441 : BasePool := (.node gPool5p20_pool20_part_0437
    gPool5p20_pool20_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0442 : BasePool := (.node gPool5p20_pool20_part_0434
    gPool5p20_pool20_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0443 : BasePool := (.node gPool5p20_pool20_part_0427
    gPool5p20_pool20_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0444 : BasePool := (.node gPool5p20_pool20_part_0412
    gPool5p20_pool20_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0445 : BasePool := (.leaf ⟨((-805, -6440, -920), (920,
    805,
    -6440), (6440, -920, 805)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0446 : BasePool := (.leaf ⟨((-1863,
    966, -6210), (-5934, 1863, 2070), (2070, 6210, 345)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0447 : BasePool := (.node gPool5p20_pool20_part_0445
    gPool5p20_pool20_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0448 : BasePool := (.leaf ⟨((345,
    3726, 5382), (2070, -5175, 3450), (6210, 1518, -1449)), 0, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0449 : BasePool := (.leaf ⟨((345, 6210,
    -2070), (-2070, -1863, -5934), (-6210, 966, 1863)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0450 : BasePool := (.node gPool5p20_pool20_part_0448
    gPool5p20_pool20_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0451 : BasePool := (.node gPool5p20_pool20_part_0447
    gPool5p20_pool20_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0452 : BasePool := (.leaf ⟨((855, -6270, 1710), (6498,
    855,
    -114), (-114, 1710, 6327)), 0, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0453 : BasePool := (.leaf ⟨((1881,
    1710, -6042), (-6270, 855, -1710), (342, 6270, 1881)), 0, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0454 : BasePool := (.node gPool5p20_pool20_part_0452
    gPool5p20_pool20_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0455 : BasePool := (.leaf ⟨((3591,
    -3762, -3990), (-1938, 3591, -5130), (5130, 3990, 855)), 0, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0456 : BasePool := (.leaf ⟨((2875, 3680,
    -4600), (1472, -5405, -3404), (-5704, 460, -3197)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0457 : BasePool := (.node gPool5p20_pool20_part_0455
    gPool5p20_pool20_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0458 : BasePool := (.node gPool5p20_pool20_part_0454
    gPool5p20_pool20_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0459 : BasePool := (.node gPool5p20_pool20_part_0451
    gPool5p20_pool20_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0460 : BasePool := (.leaf ⟨((-5175, 4002, 414), (-3450,
    -4761, 2898), (2070, 2070, 5865)), 0, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0461 : BasePool := (.leaf ⟨((-2875, 1472, -5704), (3680,
    5405, -460), (4600, -3404, -3197)), 1, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0462 : BasePool := (.node gPool5p20_pool20_part_0460
    gPool5p20_pool20_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0463 : BasePool := (.leaf ⟨((-805, 5704, -3128), (6440,
    253,
    -1196), (-920, -3220, -5635)), 4, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0464 : BasePool := (.leaf ⟨((-667, -1840, 6256), (-6256,
    1955, -92), (-1840, -5980, -1955)), 2, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0465 : BasePool := (.node gPool5p20_pool20_part_0463
    gPool5p20_pool20_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0466 : BasePool := (.node gPool5p20_pool20_part_0462
    gPool5p20_pool20_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0467 : BasePool := (.leaf ⟨((5035, 2812, 3116), (-380,
    -4541, 4712), (4180, -3800, -3325)), 2, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0468 : BasePool := (.leaf ⟨((1219, 6440, 92), (-4600,
    805,
    4600), (4508, -920, 4669)), 4, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0469 : BasePool := (.node gPool5p20_pool20_part_0467
    gPool5p20_pool20_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0470 : BasePool := (.leaf ⟨((3325, 1672, 5396), (-3800,
    -3971, 3572), (4180, -4940, -1045)), 2, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0471 : BasePool := (.leaf ⟨((-2147, 6004, -1520), (5396,
    2603, 2660), (3040, -380, -5795)), 1, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0472 : BasePool := (.node gPool5p20_pool20_part_0470
    gPool5p20_pool20_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0473 : BasePool := (.node gPool5p20_pool20_part_0469
    gPool5p20_pool20_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0474 : BasePool := (.node gPool5p20_pool20_part_0466
    gPool5p20_pool20_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0475 : BasePool := (.node gPool5p20_pool20_part_0459
    gPool5p20_pool20_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0476 : BasePool := (.leaf ⟨((-3325, 5624, 532), (5320,
    3325,
    -1900), (-1900, -532, -6251)),
    2, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0477 : BasePool := (.leaf ⟨((4761, -2070, 4002), (2898,
    5865, -414), (-3450, 2070, 5175)), 0, 3,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0478 : BasePool := (.node gPool5p20_pool20_part_0476
    gPool5p20_pool20_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0479 : BasePool := (.leaf ⟨((893, -5320, 3724), (-5320,
    -2755, -2660), (3724, -2660, -4693)), 2,
    2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0480 : BasePool := (.leaf ⟨((-1755, -1560, 6120), (4920,
    3645, 2340), (-3960, 5220, 195)), 0, 0, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0481 : BasePool := (.node gPool5p20_pool20_part_0479
    gPool5p20_pool20_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0482 : BasePool := (.node gPool5p20_pool20_part_0478
    gPool5p20_pool20_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0483 : BasePool := (.leaf ⟨((-323, 6460, 1064), (380,
    -1045,
    6460), (6536, 380, -323)), 2,
    3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0484 : BasePool := (.leaf ⟨((3865, 4270, 3130), (1930,
    -4745, 4090), (4930, -1490, -4055)), 1, 0, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0485 : BasePool := (.node gPool5p20_pool20_part_0483
    gPool5p20_pool20_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0486 : BasePool := (.leaf ⟨((-5095, 2030, -3590), (-1370,
    -6215, -1570), (-3890, -470, 5255)), 2, 0,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0487 : BasePool := (.leaf ⟨((5255, -3410, 1930), (-2710,
    -5495, -2330), (2830, 1070, -5815)), 4, 0, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0488 : BasePool := (.node gPool5p20_pool20_part_0486
    gPool5p20_pool20_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0489 : BasePool := (.node gPool5p20_pool20_part_0485
    gPool5p20_pool20_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0490 : BasePool := (.node gPool5p20_pool20_part_0482
    gPool5p20_pool20_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0491 : BasePool := (.leaf ⟨((-5095, -2030, -3590), (1370,
    -6215, 1570), (-3890, 470,
    5255)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0492 : BasePool := (.leaf ⟨((1465, -3130, 5570), (-5230,
    2695, 2890), (-3670, -5090,
    -1895)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0493 : BasePool := (.node gPool5p20_pool20_part_0491
    gPool5p20_pool20_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0494 : BasePool := (.leaf ⟨((5475, 180, -3600), (180,
    6525,
    600), (3600, -600,
    5445)), 0, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0495 : BasePool := (.leaf ⟨((505, 6490, -770), (4510,
    -905,
    -4670), (-4730, -170, -4535)),
    1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0496 : BasePool := (.node gPool5p20_pool20_part_0494
    gPool5p20_pool20_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0497 : BasePool := (.node gPool5p20_pool20_part_0493
    gPool5p20_pool20_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0498 : BasePool := (.leaf ⟨((2585, 1730, -5770), (-4730,
    -3305, -3110), (-3730,
    5390, -55)), 1, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0499 : BasePool := (.leaf ⟨((3305, 3170, -4690), (3670,
    2935, 4570), (4310, -4930,
    -295)), 1, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0500 : BasePool := (.node gPool5p20_pool20_part_0498
    gPool5p20_pool20_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0501 : BasePool := (.leaf ⟨((4105, 4690, -2030), (1190,
    1655, 6230), (4970, -4270,
    185)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0502 : BasePool := (.leaf ⟨((1465, -5570, 3130), (3670,
    -1895, -5090), (5230, 2890, 2695)),
    1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0503 : BasePool := (.node gPool5p20_pool20_part_0501
    gPool5p20_pool20_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0504 : BasePool := (.node gPool5p20_pool20_part_0500
    gPool5p20_pool20_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0505 : BasePool := (.node gPool5p20_pool20_part_0497
    gPool5p20_pool20_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0506 : BasePool := (.node gPool5p20_pool20_part_0490
    gPool5p20_pool20_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0507 : BasePool := (.node gPool5p20_pool20_part_0475
    gPool5p20_pool20_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0508 : BasePool := (.node gPool5p20_pool20_part_0444
    gPool5p20_pool20_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0509 : BasePool := (.node gPool5p20_pool20_part_0381
    gPool5p20_pool20_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p20_pool20_part_0510 : BasePool := (.node gPool5p20_pool20_part_0254
    gPool5p20_pool20_part_0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool5p20_pool20_part_0510

theorem pool20_ok : poolValid 19 23 dirs19 dirs23 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
