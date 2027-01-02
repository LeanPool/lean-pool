/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p53 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool53` for the quad geo pool5p53 case. -/
noncomputable abbrev gPool5p53_pool53Part0000 : BasePool := (.leaf ⟨((695, 3890, -5230), (-5650,
    -2263, -2434), (-3250, 4766, 3113)), 1, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0001 : BasePool := (.leaf ⟨((-3415, -3766, -4138),
    (-4970,
    -185, 4270), (-2570, 5362, -2759)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0002 : BasePool := (.node gPool5p53_pool53Part0000
    gPool5p53_pool53Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0003 : BasePool := (.leaf ⟨((-6295, -778, -1654),
    (-1510, -1129, 6278), (-1030, 6410, 905)), 1, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0004 : BasePool := (.leaf ⟨((1975, 3898, -4886),
    (-6250, 1289, -1498), (70, 5110, 4105)), 1, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0005 : BasePool := (.node gPool5p53_pool53Part0003
    gPool5p53_pool53Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0006 : BasePool := (.node gPool5p53_pool53Part0002
    gPool5p53_pool53Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0007 : BasePool := (.leaf ⟨((6185, -2086,
    602), (70, -1625, -6350), (2170, 5998, -1511)), 1, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0008 : BasePool := (.leaf ⟨((-2935, -4930, -3170),
    (5678, -3271, -170), (-1454, -2822, 5735)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0009 : BasePool := (.node gPool5p53_pool53Part0007
    gPool5p53_pool53Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0010 : BasePool := (.leaf ⟨((-6377, 1114,
    -1030), (1414, 5977, -2290), (550, -2450, -6055)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0011 : BasePool := (.leaf ⟨((-3449, -1982,
    5210), (5570, -1465, 3130), (218, 6074, 2455)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0012 : BasePool := (.node gPool5p53_pool53Part0010
    gPool5p53_pool53Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0013 : BasePool := (.node gPool5p53_pool53Part0009
    gPool5p53_pool53Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0014 : BasePool := (.node gPool5p53_pool53Part0006
    gPool5p53_pool53Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0015 : BasePool := (.leaf ⟨((5161, -2402, -3250), (4030,
    2665, 4430), (-302, -5486, 3575)), 2, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0016 : BasePool := (.leaf ⟨((-1625, -6350, -70), (-5998,
    1511, 2170), (-2086, 602, -6185)), 2, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0017 : BasePool := (.node gPool5p53_pool53Part0015
    gPool5p53_pool53Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0018 : BasePool := (.leaf ⟨((-2473, 1010, 5986), (2050,
    -5945, 1850), (5714, 2570, 1927)), 2, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0019 : BasePool := (.leaf ⟨((5401, 490, -3682), (-182,
    -6455, -1126), (-3710, 1030, -5305)), 2, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0020 : BasePool := (.node gPool5p53_pool53Part0018
    gPool5p53_pool53Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0021 : BasePool := (.node gPool5p53_pool53Part0017
    gPool5p53_pool53Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0022 : BasePool := (.leaf ⟨((-5207, 250, 3974), (1850,
    5945,
    2050), (-3526, 2750, -4793)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0023 : BasePool := (.leaf ⟨((-5161, 590, -3998), (-3698,
    -3305, 4286), (-1630, 5630, 2935)), 2, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0024 : BasePool := (.node gPool5p53_pool53Part0022
    gPool5p53_pool53Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0025 : BasePool := (.leaf ⟨((2407, 6070, -574), (5110,
    -2345, -3370), (-3326, 790, -5593)), 2, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0026 : BasePool := (.leaf ⟨((-4583, 1630, 4394), (4670,
    2105, 4090), (-394, 5990, -2633)), 2, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0027 : BasePool := (.node gPool5p53_pool53Part0025
    gPool5p53_pool53Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0028 : BasePool := (.node gPool5p53_pool53Part0024
    gPool5p53_pool53Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0029 : BasePool := (.node gPool5p53_pool53Part0021
    gPool5p53_pool53Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0030 : BasePool := (.node gPool5p53_pool53Part0014
    gPool5p53_pool53Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0031 : BasePool := (.leaf ⟨((-4265, -4430, 2270), (3746,
    -4825, -2378), (3278, -250,
    5671)), 2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0032 : BasePool := (.leaf ⟨((-3463, -5350, 1534), (4790,
    -1945, 4030), (-2834, 3250,
    4937)), 2, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0033 : BasePool := (.node gPool5p53_pool53Part0031
    gPool5p53_pool53Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0034 : BasePool := (.leaf ⟨((4919, 4250, -842), (-442,
    -775,
    -6494), (-4310, 4930,
    -295)), 2, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0035 : BasePool := (.leaf ⟨((6295, 370, 1790), (1826,
    -985,
    -6218), (-82, 6470, -1049)), 2,
    3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0036 : BasePool := (.node gPool5p53_pool53Part0034
    gPool5p53_pool53Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0037 : BasePool := (.node gPool5p53_pool53Part0033
    gPool5p53_pool53Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0038 : BasePool := (.leaf ⟨((2695, 5950, -550), (-5230,
    2057, -3374), (-2890, 1826,
    5593)), 2, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0039 : BasePool := (.leaf ⟨((-2345, -2066, 5762), (-5330,
    -2345, -3010), (3010, -5762,
    -841)), 2, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0040 : BasePool := (.node gPool5p53_pool53Part0038
    gPool5p53_pool53Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0041 : BasePool := (.leaf ⟨((5095, -1370, 3890), (4090,
    2473, -4486), (-530, 5914,
    2777)), 2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0042 : BasePool := (.leaf ⟨((1735, 4342, -4594), (-4870,
    -2119, -3842), (-4030, 4430,
    2665)), 2, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0043 : BasePool := (.node gPool5p53_pool53Part0041
    gPool5p53_pool53Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0044 : BasePool := (.node gPool5p53_pool53Part0040
    gPool5p53_pool53Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0045 : BasePool := (.node gPool5p53_pool53Part0037
    gPool5p53_pool53Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0046 : BasePool := (.leaf ⟨((3815, 3566, -3962), (-4670,
    4585,
    -370), (2570, 3038, 5209)), 2, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0047 : BasePool := (.leaf ⟨((3767, 4606, 2750), (1694,
    2167,
    -5950),
    (-5090, 4130, 55)), 3, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0048 : BasePool := (.node gPool5p53_pool53Part0046
    gPool5p53_pool53Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0049 : BasePool := (.leaf ⟨((-4103, -3754, -3470), (3946,
    503, -5210),
    (3250, -5350, 1945)), 3, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0050 : BasePool := (.leaf ⟨((4919, 442, 4310), (-4250,
    -775,
    4930), (842,
    -6494, -295)), 3, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0051 : BasePool := (.node gPool5p53_pool53Part0049
    gPool5p53_pool53Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0052 : BasePool := (.node gPool5p53_pool53Part0048
    gPool5p53_pool53Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0053 : BasePool := (.leaf ⟨((-2345, -5110, 3370), (2458,
    2519,
    5530), (-5606, 3242, 1015)), 3, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0054 : BasePool := (.leaf ⟨((1415, 6070, 2030), (2954,
    1225,
    -5722),
    (-5678, 2150, -2471)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0055 : BasePool := (.node gPool5p53_pool53Part0053
    gPool5p53_pool53Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0056 : BasePool := (.leaf ⟨((-6185, 2030, -770), (-1246,
    -1415,
    6278), (1778, 6070, 1721)), 3, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0057 : BasePool := (.leaf ⟨((5495, 3370, 1190), (-3254,
    3815, 4222),
    (1478, -4130, 4871)), 3, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0058 : BasePool := (.node gPool5p53_pool53Part0056
    gPool5p53_pool53Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0059 : BasePool := (.node gPool5p53_pool53Part0055
    gPool5p53_pool53Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0060 : BasePool := (.node gPool5p53_pool53Part0052
    gPool5p53_pool53Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0061 : BasePool := (.node gPool5p53_pool53Part0045
    gPool5p53_pool53Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0062 : BasePool := (.node gPool5p53_pool53Part0030
    gPool5p53_pool53Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0063 : BasePool := (.leaf ⟨((-2951,
    -5530, 1918), (-2282, 3065, 5326), (-5390, 1730, -3305)), 3, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0064 : BasePool := (.leaf ⟨((-1225,
    -1070, 6350), (-3566, 5495, 238), (-5362, -3410, -1609)), 3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0065 : BasePool := (.node gPool5p53_pool53Part0063
    gPool5p53_pool53Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0066 : BasePool := (.leaf ⟨((167, 5770, -3106), (6550,
    -55,
    250), (194, -3110, -5767)), 3, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0067 : BasePool := (.leaf ⟨((-1415,
    -5770, 2770), (-6074, 2105, 1282), (-2018, -2290, -5801)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0068 : BasePool := (.node gPool5p53_pool53Part0066
    gPool5p53_pool53Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0069 : BasePool := (.node gPool5p53_pool53Part0065
    gPool5p53_pool53Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0070 : BasePool := (.leaf ⟨((1735, 1070, -6230), (-302,
    -6439, -1190), (-6314, 602, -1655)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0071 : BasePool := (.leaf ⟨((3911, 2302, 4730), (3170,
    -5735, 170), (4198, 2186, -4535)), 3, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0072 : BasePool := (.node gPool5p53_pool53Part0070
    gPool5p53_pool53Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0073 : BasePool := (.leaf ⟨((3689, -302, -5410), (2510,
    -5705, 2030), (-4802, -3214, -3095)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0074 : BasePool := (.leaf ⟨((-2759, -5938, 310), (2350,
    -775, 6070), (-5462, 2666, 2455)), 3, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0075 : BasePool := (.node gPool5p53_pool53Part0073
    gPool5p53_pool53Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0076 : BasePool := (.node gPool5p53_pool53Part0072
    gPool5p53_pool53Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0077 : BasePool := (.node gPool5p53_pool53Part0069
    gPool5p53_pool53Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0078 : BasePool := (.leaf ⟨((5753, 3046, 770), (2954,
    -4697,
    -3490), (-1070, 3410, -5495)), 3, 4,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0079 : BasePool := (.leaf ⟨((-6055, 1450, -2050), (-70,
    -5447, -3646), (-2510, -3346, 5047)), 3, 5, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0080 : BasePool := (.node gPool5p53_pool53Part0078
    gPool5p53_pool53Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0081 : BasePool := (.leaf ⟨((5255, -3410, -1930), (-3890,
    -4153, -3254), (470, 3754, -5353)), 3, 5,
    4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0082 : BasePool := (.leaf ⟨((2455, -1030, -5990), (310,
    6473, -986), (6070, 86, 2473)), 3, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0083 : BasePool := (.node gPool5p53_pool53Part0081
    gPool5p53_pool53Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0084 : BasePool := (.node gPool5p53_pool53Part0080
    gPool5p53_pool53Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0085 : BasePool := (.leaf ⟨((-1465, -1982, 6074), (5570,
    -3449, 218), (3130, 5210, 2455)), 3, 5, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0086 : BasePool := (.leaf ⟨((-1625, -5998, 2086), (-6350,
    1511, -602), (70, -2170, -6185)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0087 : BasePool := (.node gPool5p53_pool53Part0085
    gPool5p53_pool53Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0088 : BasePool := (.leaf ⟨((1735, 1478, -6146), (6230,
    679,
    1922), (1070, -6350, -1225)), 3, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0089 : BasePool := (.leaf ⟨((4745, 910, 4430), (-1490,
    6377,
    286), (-4270, -1214, 4823)), 3, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0090 : BasePool := (.node gPool5p53_pool53Part0088
    gPool5p53_pool53Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0091 : BasePool := (.node gPool5p53_pool53Part0087
    gPool5p53_pool53Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0092 : BasePool := (.node gPool5p53_pool53Part0084
    gPool5p53_pool53Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0093 : BasePool := (.node gPool5p53_pool53Part0077
    gPool5p53_pool53Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0094 : BasePool := (.leaf ⟨((5335, -2170, -3130), (3718,
    1799, 5090), (-826, -5918,
    2695)), 4, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0095 : BasePool := (.leaf ⟨((3481, 5258, 1790), (-3050,
    3575, -4570), (-4642, 1594, 4345)),
    4, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0096 : BasePool := (.node gPool5p53_pool53Part0094
    gPool5p53_pool53Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0097 : BasePool := (.leaf ⟨((5431, 1358, 3410), (-2030,
    6185, 770), (-3058, -1694, 5545)),
    4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0098 : BasePool := (.leaf ⟨((-1129, -1622, 6250), (2330,
    5815, 1930), (-6022, 2554, -425)), 4, 1,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0099 : BasePool := (.node gPool5p53_pool53Part0097
    gPool5p53_pool53Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0100 : BasePool := (.node gPool5p53_pool53Part0096
    gPool5p53_pool53Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0101 : BasePool := (.leaf ⟨((6169, 1370, 1742), (842,
    -6215,
    1906), (2050, -1570,
    -6025)), 4, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0102 : BasePool := (.leaf ⟨((-6407, -1210, 674), (1030,
    -6295, -1510), (926, -1370,
    6343)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0103 : BasePool := (.node gPool5p53_pool53Part0101
    gPool5p53_pool53Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0104 : BasePool := (.leaf ⟨((-5161, -4010, 502), (2998,
    -4345, -3886), (2710,
    -2830, 5255)), 4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0105 : BasePool := (.leaf ⟨((-1625, -1930, 6050), (-3866,
    5255, 638), (-5038,
    -3410, -2441)), 4, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0106 : BasePool := (.node gPool5p53_pool53Part0104
    gPool5p53_pool53Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0107 : BasePool := (.node gPool5p53_pool53Part0103
    gPool5p53_pool53Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0108 : BasePool := (.node gPool5p53_pool53Part0100
    gPool5p53_pool53Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0109 : BasePool := (.leaf ⟨((-6185, -70, -2170), (-2086,
    -1625, 5998), (-602, 6350, 1511)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0110 : BasePool := (.leaf ⟨((-3415, -5570, -530), (-926,
    1175,
    -6382), (5518, -3250, -1399)), 4, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0111 : BasePool := (.node gPool5p53_pool53Part0109
    gPool5p53_pool53Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0112 : BasePool := (.leaf ⟨((-5753, 1070, 2954), (770,
    -5495, 3490), (3046, 3410, 4697)), 4, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0113 : BasePool := (.leaf ⟨((4615, 4430, 1430), (-1826,
    3575,
    -5182), (-4282, 3250, 3751)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0114 : BasePool := (.node gPool5p53_pool53Part0112
    gPool5p53_pool53Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0115 : BasePool := (.node gPool5p53_pool53Part0111
    gPool5p53_pool53Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0116 : BasePool := (.leaf ⟨((1799, 3718, -5090),
    (-2170, 5335, 3130), (5918, 826, 2695)), 4, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0117 : BasePool := (.leaf ⟨((5161, 3302, 2330), (1370,
    -4985, 4030), (3802, -2686, -4615)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0118 : BasePool := (.node gPool5p53_pool53Part0116
    gPool5p53_pool53Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0119 : BasePool := (.leaf ⟨((905, 4510, -4670),
    (-3758, -3481, -4090), (-5294, 3242, 2105)), 4, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0120 : BasePool := (.leaf ⟨((3047, -3446, -4670),
    (5654, 2953, 1510), (1310, -4730, 4345)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0121 : BasePool := (.node gPool5p53_pool53Part0119
    gPool5p53_pool53Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0122 : BasePool := (.node gPool5p53_pool53Part0118
    gPool5p53_pool53Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0123 : BasePool := (.node gPool5p53_pool53Part0115
    gPool5p53_pool53Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0124 : BasePool := (.node gPool5p53_pool53Part0108
    gPool5p53_pool53Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0125 : BasePool := (.node gPool5p53_pool53Part0093
    gPool5p53_pool53Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0126 : BasePool := (.node gPool5p53_pool53Part0062
    gPool5p53_pool53Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0127 : BasePool := (.leaf ⟨((-6185, -70, -2170), (1162,
    -5641, -3130), (-1834, -3338, 5335)), 4, 4,
    13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0128 : BasePool := (.leaf ⟨((-407, -5074, 4130), (5074,
    -2857, -3010), (4130, 3010, 4105)), 4, 4, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0129 : BasePool := (.node gPool5p53_pool53Part0127
    gPool5p53_pool53Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0130 : BasePool := (.leaf ⟨((6439, 698, 1010), (250,
    -6025,
    2570), (1202, -2486, -5945)), 4, 4, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0131 : BasePool := (.leaf ⟨((775, 6266, -1762), (1430,
    -1895, -6110), (-6350, 338, -1591)), 4, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0132 : BasePool := (.node gPool5p53_pool53Part0130
    gPool5p53_pool53Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0133 : BasePool := (.node gPool5p53_pool53Part0129
    gPool5p53_pool53Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0134 : BasePool := (.leaf ⟨((4615, -3802, -2686), (2330,
    5161, -3302), (4030, 1370, 4985)), 4, 5,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0135 : BasePool := (.leaf ⟨((-5095, 3430, 2290), (-3590,
    -1897, -5146), (-2030, -5254, 3353)), 4, 5, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0136 : BasePool := (.node gPool5p53_pool53Part0134
    gPool5p53_pool53Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0137 : BasePool := (.leaf ⟨((-5255, -2710, -2830), (3590,
    -1433, -5294), (1570, -5794, 2633)), 4, 5,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0138 : BasePool := (.leaf ⟨((-905, -1654, 6278), (-1030,
    6295, 1510), (-6410, -778, -1129)), 4, 5, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0139 : BasePool := (.node gPool5p53_pool53Part0137
    gPool5p53_pool53Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0140 : BasePool := (.node gPool5p53_pool53Part0136
    gPool5p53_pool53Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0141 : BasePool := (.node gPool5p53_pool53Part0133
    gPool5p53_pool53Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0142 : BasePool := (.leaf ⟨((6295, -1738, 566), (1210,
    2441,
    -5962), (1370, 5830,
    2665)), 4, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0143 : BasePool := (.leaf ⟨((1625, 6274, 982), (5570,
    -1895,
    2890), (3050, 118, -5801)),
    4, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0144 : BasePool := (.node gPool5p53_pool53Part0142
    gPool5p53_pool53Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0145 : BasePool := (.leaf ⟨((-1219, 2392, 5980), (2392,
    5819, -1840), (-5980, 1840,
    -1955)), 4, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0146 : BasePool := (.leaf ⟨((-55, 4130, 5090), (-1370,
    -4985, 4030), (6410, -1030, 905)),
    1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0147 : BasePool := (.node gPool5p53_pool53Part0145
    gPool5p53_pool53Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0148 : BasePool := (.node gPool5p53_pool53Part0144
    gPool5p53_pool53Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0149 : BasePool := (.leaf ⟨((-4395, 4860, 180), (-3780,
    -3261, -4248), (-3060,
    -2952, 4989)), 0, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0150 : BasePool := (.leaf ⟨((-5945, -1850, 2050), (-2350,
    5945, -1450), (-1450,
    -2050, -6055)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0151 : BasePool := (.node gPool5p53_pool53Part0149
    gPool5p53_pool53Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0152 : BasePool := (.leaf ⟨((-5475, -3600, 180), (-2304,
    3747, 4860),
    (-2772, 3996, -4395)), 0, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0153 : BasePool := (.leaf ⟨((-2695, -4430, 4010), (-5830,
    985, -2830),
    (1310, -4730, -4345)), 3, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0154 : BasePool := (.node gPool5p53_pool53Part0152
    gPool5p53_pool53Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0155 : BasePool := (.node gPool5p53_pool53Part0151
    gPool5p53_pool53Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0156 : BasePool := (.node gPool5p53_pool53Part0148
    gPool5p53_pool53Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0157 : BasePool := (.node gPool5p53_pool53Part0141
    gPool5p53_pool53Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0158 : BasePool := (.leaf ⟨((5283, 2640,
    -2844), (3744, -2205, 4908), (1020, -5580, -3285)), 0, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0159 : BasePool := (.leaf ⟨((3285, -5220,
    2220), (-2532, -3645, -4824), (5076, 1560, -3843)), 0, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0160 : BasePool := (.node gPool5p53_pool53Part0158
    gPool5p53_pool53Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0161 : BasePool := (.leaf ⟨((4989,
    4248, -180), (2952, -3261, 4860), (3060, -3780, -4395)), 0, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0162 : BasePool := (.leaf ⟨((-405, 2004,
    -6228), (-1260, -6147, -1896), (-6420, 1080, 765)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0163 : BasePool := (.node gPool5p53_pool53Part0161
    gPool5p53_pool53Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0164 : BasePool := (.node gPool5p53_pool53Part0160
    gPool5p53_pool53Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0165 : BasePool := (.leaf ⟨((-3285, -5076, 2532), (-2220,
    3843, 4824), (-5220, 1560, -3645)), 0, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0166 : BasePool := (.leaf ⟨((2951, -3682, 4550), (910,
    -4745, -4430), (5782, 2626, -1625)), 1, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0167 : BasePool := (.node gPool5p53_pool53Part0165
    gPool5p53_pool53Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0168 : BasePool := (.leaf ⟨((-5801, -2018, 2290), (2770,
    -1415, 5770), (-1282, 6074, 2105)), 1, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0169 : BasePool := (.leaf ⟨((2455, 5770, -1910), (-1546,
    2585, 5822), (5878, -1730, 2329)), 1, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0170 : BasePool := (.node gPool5p53_pool53Part0168
    gPool5p53_pool53Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0171 : BasePool := (.node gPool5p53_pool53Part0167
    gPool5p53_pool53Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0172 : BasePool := (.node gPool5p53_pool53Part0164
    gPool5p53_pool53Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0173 : BasePool := (.leaf ⟨((-6185, -770, -2030), (1778,
    1721, -6070), (1246, -6278, -1415)), 1, 4,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0174 : BasePool := (.leaf ⟨((985, 6070, -2270), (-5398,
    2039, 3110), (3586, 1402, 5305)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0175 : BasePool := (.node gPool5p53_pool53Part0173
    gPool5p53_pool53Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0176 : BasePool := (.leaf ⟨((-5545, 770, 3410), (3410,
    -217,
    5594), (770, 6506, -217)), 1, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0177 : BasePool := (.leaf ⟨((2455, -3470, 4990), (-2290,
    4457, 4226), (-5630, -3326, 457)), 1, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0178 : BasePool := (.node gPool5p53_pool53Part0176
    gPool5p53_pool53Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0179 : BasePool := (.node gPool5p53_pool53Part0175
    gPool5p53_pool53Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0180 : BasePool := (.leaf ⟨((3065, 4298, -3886), (3430,
    -4889, -2702), (-4670, -770, -4535)), 1, 5,
    20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0181 : BasePool := (.leaf ⟨((1511, -4702, -4310), (5630,
    3065, -1370), (2998, -3386, 4745)), 2, 1, 2,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0182 : BasePool := (.node gPool5p53_pool53Part0180
    gPool5p53_pool53Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0183 : BasePool := (.leaf ⟨((-1895, -6110, 1430), (-338,
    1591, 6350), (-6266, 1762, -775)), 2, 1, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0184 : BasePool := (.leaf ⟨((-569, -2942, -5830), (1070,
    -5815, 2830), (-6442, -706, 985)), 2, 1, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0185 : BasePool := (.node gPool5p53_pool53Part0183
    gPool5p53_pool53Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0186 : BasePool := (.node gPool5p53_pool53Part0182
    gPool5p53_pool53Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0187 : BasePool := (.node gPool5p53_pool53Part0179
    gPool5p53_pool53Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0188 : BasePool := (.node gPool5p53_pool53Part0172
    gPool5p53_pool53Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0189 : BasePool := (.node gPool5p53_pool53Part0157
    gPool5p53_pool53Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0190 : BasePool := (.leaf ⟨((2711, 4898, -3410), (3410,
    -4345,
    -3530), (-4898, -314, -4345)), 2, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0191 : BasePool := (.leaf ⟨((-2057, -3530, 5126), (-4790,
    4345,
    1070), (-3974, -3410, -3943)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0192 : BasePool := (.node gPool5p53_pool53Part0190
    gPool5p53_pool53Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0193 : BasePool := (.leaf ⟨((5705, 3170, 610), (1246,
    -3305,
    5522), (2978, -4690, -3479)), 2, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0194 : BasePool := (.leaf ⟨((-3095, -4430, 3710), (434,
    -4375,
    -4862), (5762, -2050, 2359)), 2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0195 : BasePool := (.node gPool5p53_pool53Part0193
    gPool5p53_pool53Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0196 : BasePool := (.node gPool5p53_pool53Part0192
    gPool5p53_pool53Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0197 : BasePool := (.leaf ⟨((839, -3130, 5698),
    (4502, -3865, -2786), (4690, 4270, 1655)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0198 : BasePool := (.leaf ⟨((6295, 1030, -1510),
    (-1210, 6407, -674), (1370, 926, 6343)), 2, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0199 : BasePool := (.node gPool5p53_pool53Part0197
    gPool5p53_pool53Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0200 : BasePool := (.leaf ⟨((-1225, -4138,
    -4934), (5450, 2009, -3038), (3430, -4670, 3065)), 2, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0201 : BasePool := (.leaf ⟨((-167, 194, 6550),
    (-3106, 5767, -250), (-5770, -3110, -55)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0202 : BasePool := (.node gPool5p53_pool53Part0200
    gPool5p53_pool53Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0203 : BasePool := (.node gPool5p53_pool53Part0199
    gPool5p53_pool53Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0204 : BasePool := (.node gPool5p53_pool53Part0196
    gPool5p53_pool53Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0205 : BasePool := (.leaf ⟨((-2585, -6022, -146), (5770,
    -2521, 1822), (-1730, 590, 6295)), 3, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0206 : BasePool := (.leaf ⟨((2455, -3394, -5042), (2770,
    5465, -2330), (5410, -1258, 3481)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0207 : BasePool := (.node gPool5p53_pool53Part0205
    gPool5p53_pool53Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0208 : BasePool := (.leaf ⟨((5815, -2554, -1622), (1930,
    425, 6250), (-2330, -6022, 1129)), 3, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0209 : BasePool := (.leaf ⟨((-3305, -3670, 4310), (-5654,
    1895, -2722), (278, -5090, -4121)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0210 : BasePool := (.node gPool5p53_pool53Part0208
    gPool5p53_pool53Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0211 : BasePool := (.node gPool5p53_pool53Part0207
    gPool5p53_pool53Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0212 : BasePool := (.leaf ⟨((6119, 58, 2350), (-1930,
    3865,
    4930), (-1342, -5294, 3625)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0213 : BasePool := (.leaf ⟨((-601, 6418, -1190), (350,
    1225,
    6430), (6518, 526, -455)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0214 : BasePool := (.node gPool5p53_pool53Part0212
    gPool5p53_pool53Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0215 : BasePool := (.leaf ⟨((-1655, 1190, 6230), (602,
    6439,
    -1070), (-6314, 302, -1735)), 4, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0216 : BasePool := (.leaf ⟨((-1975, 6050, 1570), (-70,
    1625,
    -6350), (-6250, -1930, -425)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0217 : BasePool := (.node gPool5p53_pool53Part0215
    gPool5p53_pool53Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0218 : BasePool := (.node gPool5p53_pool53Part0214
    gPool5p53_pool53Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0219 : BasePool := (.node gPool5p53_pool53Part0211
    gPool5p53_pool53Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0220 : BasePool := (.node gPool5p53_pool53Part0204
    gPool5p53_pool53Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0221 : BasePool := (.leaf ⟨((-1511, 2998, -5630), (4310,
    4745, 1370), (4702, -3386, -3065)),
    1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0222 : BasePool := (.leaf ⟨((1609, -2662, -5770), (5210,
    -2855, 2770), (-3638, -5266, 1415)), 4,
    4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0223 : BasePool := (.node gPool5p53_pool53Part0221
    gPool5p53_pool53Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0224 : BasePool := (.leaf ⟨((2147, -3040, -5396), (-1520,
    -5795, 2660), (-6004, 380, -2603)),
    2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0225 : BasePool := (.leaf ⟨((2115, -4284, 4488), (1020,
    -4437, -4716), (6120, 2220, -765)), 0, 5,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0226 : BasePool := (.node gPool5p53_pool53Part0224
    gPool5p53_pool53Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0227 : BasePool := (.node gPool5p53_pool53Part0223
    gPool5p53_pool53Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0228 : BasePool := (.leaf ⟨((-1097, -5654, 3130), (-4954,
    -1303, -4090), (4150, -3050,
    -4055)), 1, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0229 : BasePool := (.leaf ⟨((775, -6070, 2350), (2666,
    2455,
    5462), (-5938, 310, 2759)),
    3, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0230 : BasePool := (.node gPool5p53_pool53Part0228
    gPool5p53_pool53Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0231 : BasePool := (.leaf ⟨((6025, 146, 2578), (-1070,
    -5815, 2830), (2350, -3022, -5321)),
    3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0232 : BasePool := (.leaf ⟨((-5047, 4154, -490), (4054,
    5047, 1030), (1030, 490, -6455)), 1, 1, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0233 : BasePool := (.node gPool5p53_pool53Part0231
    gPool5p53_pool53Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0234 : BasePool := (.node gPool5p53_pool53Part0230
    gPool5p53_pool53Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0235 : BasePool := (.node gPool5p53_pool53Part0227
    gPool5p53_pool53Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0236 : BasePool := (.leaf ⟨((3515, 5320, 1520), (-4408,
    3781, -3040), (-3344, 608,
    5605)), 3, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0237 : BasePool := (.leaf ⟨((985, 5830, 2830), (4430,
    -2695,
    4010), (4730, 1310, -4345)),
    1, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0238 : BasePool := (.node gPool5p53_pool53Part0236
    gPool5p53_pool53Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0239 : BasePool := (.leaf ⟨((-2781, -3408, -4860), (2592,
    4131, -4380), (5340, -3780,
    -405)), 0, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0240 : BasePool := (.leaf ⟨((-6147, 1896, 1260), (-1080,
    765, -6420), (-2004, -6228,
    -405)), 0, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0241 : BasePool := (.node gPool5p53_pool53Part0239
    gPool5p53_pool53Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0242 : BasePool := (.node gPool5p53_pool53Part0238
    gPool5p53_pool53Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0243 : BasePool := (.leaf ⟨((-5445, 3288, 1584), (2520,
    5445, -2640),
    (-2640, -1584, -5787)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0244 : BasePool := (.leaf ⟨((1975, 1570, -6050), (-3694,
    -4825, -2458),
    (-5042, 4150, -569)), 1, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0245 : BasePool := (.node gPool5p53_pool53Part0243
    gPool5p53_pool53Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0246 : BasePool := (.leaf ⟨((985, 3586, 5398), (2270,
    -5305,
    3110),
    (6070, 1402, -2039)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0247 : BasePool := (.leaf ⟨((4055, 1490, 4930), (-4958,
    -569, 4250), (1394,
    -6358, 775)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0248 : BasePool := (.node gPool5p53_pool53Part0246
    gPool5p53_pool53Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0249 : BasePool := (.node gPool5p53_pool53Part0245
    gPool5p53_pool53Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0250 : BasePool := (.node gPool5p53_pool53Part0242
    gPool5p53_pool53Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0251 : BasePool := (.node gPool5p53_pool53Part0235
    gPool5p53_pool53Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0252 : BasePool := (.node gPool5p53_pool53Part0220
    gPool5p53_pool53Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0253 : BasePool := (.node gPool5p53_pool53Part0189
    gPool5p53_pool53Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0254 : BasePool := (.node gPool5p53_pool53Part0126
    gPool5p53_pool53Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0255 : BasePool := (.leaf ⟨((631, 4870, -4342), (-842,
    -4265, -4906), (-6470, 1030, 215)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0256 : BasePool := (.leaf ⟨((281,
    6410, 1342), (6358, 55, -1594), (-1570, 1370, -6215)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0257 : BasePool := (.node gPool5p53_pool53Part0255
    gPool5p53_pool53Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0258 : BasePool := (.leaf ⟨((-1225,
    -5450, -3430), (-4138, -2009, 4670), (-4934, 3038, -3065)), 3, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0259 : BasePool := (.leaf ⟨((2855,
    2770, 5210), (5266, 1415, -3638), (-2662, 5770, -1609)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0260 : BasePool := (.node gPool5p53_pool53Part0258
    gPool5p53_pool53Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0261 : BasePool := (.node gPool5p53_pool53Part0257
    gPool5p53_pool53Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0262 : BasePool := (.leaf ⟨((-3529, -1778, -5230),
    (-1630,
    6265, -1030), (5278, 746, -3815)), 3, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0263 : BasePool := (.leaf ⟨((-3271, -2522, 5090), (-4810,
    -1895, -4030), (3022, -5746, -905)), 3, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0264 : BasePool := (.node gPool5p53_pool53Part0262
    gPool5p53_pool53Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0265 : BasePool := (.leaf ⟨((5815, 2942, 706), (1070,
    -569,
    -6442), (-2830, 5830, -985)), 3, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0266 : BasePool := (.leaf ⟨((-2585, 5654, -2078), (-4730,
    -505, 4510), (3730, 3278, 4279)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0267 : BasePool := (.node gPool5p53_pool53Part0265
    gPool5p53_pool53Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0268 : BasePool := (.node gPool5p53_pool53Part0264
    gPool5p53_pool53Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0269 : BasePool := (.node gPool5p53_pool53Part0261
    gPool5p53_pool53Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0270 : BasePool := (.leaf ⟨((387, 2316, 6120), (-3060,
    -5355, 2220), (5784, -2988, 765)), 0, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0271 : BasePool := (.leaf ⟨((2205, -2880, -5460), (5232,
    -2205, 3276), (-3276, -5460, 1557)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0272 : BasePool := (.node gPool5p53_pool53Part0270
    gPool5p53_pool53Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0273 : BasePool := (.leaf ⟨((5931, -2220, 1692), (2700,
    3555, -4800), (708, 5040, 4131)), 0, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0274 : BasePool := (.leaf ⟨((-3337, -3166, 4670), (2434,
    4087, 4510), (-5090, 4030, -905)), 1, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0275 : BasePool := (.node gPool5p53_pool53Part0273
    gPool5p53_pool53Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0276 : BasePool := (.node gPool5p53_pool53Part0272
    gPool5p53_pool53Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0277 : BasePool := (.leaf ⟨((-4519, -4690, -742), (-1358,
    295, 6406), (-4550, 4570, -1175)), 1, 2,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0278 : BasePool := (.leaf ⟨((-2695, 4430, 4010), (4546,
    4375, -1778), (-3878, 2050, -4871)), 1, 3, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0279 : BasePool := (.node gPool5p53_pool53Part0277
    gPool5p53_pool53Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0280 : BasePool := (.leaf ⟨((-343, 4010, -5174), (5450,
    -2695, -2450), (-3626, -4430, -3193)), 2, 2,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0281 : BasePool := (.leaf ⟨((2119, -4430, -4342), (-3842,
    2665, -4594), (4870, 4030, -1735)), 2, 3, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0282 : BasePool := (.node gPool5p53_pool53Part0280
    gPool5p53_pool53Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0283 : BasePool := (.node gPool5p53_pool53Part0279
    gPool5p53_pool53Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0284 : BasePool := (.node gPool5p53_pool53Part0276
    gPool5p53_pool53Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0285 : BasePool := (.node gPool5p53_pool53Part0269
    gPool5p53_pool53Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0286 : BasePool := (.leaf ⟨((-6165, -1980, 1020), (1884,
    -6237, -720),
    (1188, -384, 6435)), 0, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0287 : BasePool := (.leaf ⟨((695, 6518, -26), (5990,
    -649,
    -2582), (-2570,
    250, -6025)), 2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0288 : BasePool := (.node gPool5p53_pool53Part0286
    gPool5p53_pool53Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0289 : BasePool := (.leaf ⟨((-457, 4226, -4990), (3326,
    4457, 3470), (5630,
    -2290, -2455)), 1, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0290 : BasePool := (.leaf ⟨((4579, -2128, -4180), (-3040,
    -5795, -380), (-3572,
    2204, -5035)), 4, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0291 : BasePool := (.node gPool5p53_pool53Part0289
    gPool5p53_pool53Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0292 : BasePool := (.node gPool5p53_pool53Part0288
    gPool5p53_pool53Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0293 : BasePool := (.leaf ⟨((-5305, 3850, -50), (-2350,
    -3305,
    -5150), (-3050, -4150, 4055)), 4, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0294 : BasePool := (.leaf ⟨((4745, -1370, -4310), (-4430,
    -2665,
    -4030), (-910, 5830, -2855)), 4, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0295 : BasePool := (.node gPool5p53_pool53Part0293
    gPool5p53_pool53Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0296 : BasePool := (.leaf ⟨((4345, 3730, 3190), (3530,
    -5335, 1430), (3410, 770, -5545)), 1, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0297 : BasePool := (.leaf ⟨((-1655, -6230, -1190), (4270,
    -185,
    -4970), (4690, -2030, 4105)), 1, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0298 : BasePool := (.node gPool5p53_pool53Part0296
    gPool5p53_pool53Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0299 : BasePool := (.node gPool5p53_pool53Part0295
    gPool5p53_pool53Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0300 : BasePool := (.node gPool5p53_pool53Part0292
    gPool5p53_pool53Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0301 : BasePool := (.leaf ⟨((-4345, 2830,
    4010), (4730, 985, 4430), (1310, 5830, -2695)), 3, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0302 : BasePool := (.leaf ⟨((4985, 4130, -1030),
    (-4046, 4105, -3122), (-1322, 3010, 5671)), 1, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0303 : BasePool := (.node gPool5p53_pool53Part0301
    gPool5p53_pool53Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0304 : BasePool := (.leaf ⟨((-3305, 2350,
    -5150), (-1010, 5623, 3214), (5570, 2414, -2473)), 1, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0305 : BasePool := (.leaf ⟨((-6025, -2050,
    1570), (-1742, 6169, 1370), (-1906, 842, -6215)), 2, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0306 : BasePool := (.node gPool5p53_pool53Part0304
    gPool5p53_pool53Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0307 : BasePool := (.node gPool5p53_pool53Part0303
    gPool5p53_pool53Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0308 : BasePool := (.leaf ⟨((55,
    -6218, -2074), (3110, -1801, 5482), (-5770, -1030, 2935)), 2, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0309 : BasePool := (.leaf ⟨((2935,
    -5482, 2074), (1030, -1801, -6218), (5770, 3110, 55)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0310 : BasePool := (.node gPool5p53_pool53Part0308
    gPool5p53_pool53Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0311 : BasePool := (.leaf ⟨((-295,
    5518, -3526), (-1010, 3449, 5482), (6470, 790, 695)), 3, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0312 : BasePool := (.leaf ⟨((-3833, 5306,
    350), (2506, 2183, -5650), (-4690, -3170, -3305)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0313 : BasePool := (.node gPool5p53_pool53Part0311
    gPool5p53_pool53Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0314 : BasePool := (.node gPool5p53_pool53Part0310
    gPool5p53_pool53Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0315 : BasePool := (.node gPool5p53_pool53Part0307
    gPool5p53_pool53Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0316 : BasePool := (.node gPool5p53_pool53Part0300
    gPool5p53_pool53Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0317 : BasePool := (.node gPool5p53_pool53Part0285
    gPool5p53_pool53Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0318 : BasePool := (.leaf ⟨((-1895, 6110, 1430), (338,
    1591,
    -6350), (-6266, -1762, -775)), 4, 4,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0319 : BasePool := (.leaf ⟨((295, 490, -6530), (5782,
    3049,
    490), (3074, -5782, -295)), 1, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0320 : BasePool := (.node gPool5p53_pool53Part0318
    gPool5p53_pool53Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0321 : BasePool := (.leaf ⟨((5047, -3346, 2510), (3646,
    5447, -70), (-2050, 1450, 6055)), 4, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0322 : BasePool := (.leaf ⟨((-457, -3326, 5630), (-4226,
    4457, 2290), (-4990, -3470, -2455)), 3, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0323 : BasePool := (.node gPool5p53_pool53Part0321
    gPool5p53_pool53Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0324 : BasePool := (.node gPool5p53_pool53Part0320
    gPool5p53_pool53Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0325 : BasePool := (.leaf ⟨((-3415, -2918, -4774), (4970,
    -4151, -1018), (-2570, -4150, 4375)), 3,
    5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0326 : BasePool := (.leaf ⟨((1591, -2690, -5762), (4562,
    -3655, 2966), (-4430, -4730, 985)), 1, 2, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0327 : BasePool := (.node gPool5p53_pool53Part0325
    gPool5p53_pool53Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0328 : BasePool := (.leaf ⟨((1945, 5350, -3250), (4790,
    -3463, -2834), (-4030, -1534, -4937)), 2, 5,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0329 : BasePool := (.leaf ⟨((5465, 2906, 2158), (2330,
    -5815, 1930), (2770, -842, -5881)), 2, 5, 19,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0330 : BasePool := (.node gPool5p53_pool53Part0328
    gPool5p53_pool53Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0331 : BasePool := (.node gPool5p53_pool53Part0327
    gPool5p53_pool53Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0332 : BasePool := (.node gPool5p53_pool53Part0324
    gPool5p53_pool53Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0333 : BasePool := (.leaf ⟨((-4105, 1498, -4886), (-5110,
    -1289, 3898), (-70, 6250,
    1975)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0334 : BasePool := (.leaf ⟨((-4105, 4970, 1190), (2534,
    3305, -5062), (-4438, -2710,
    -3991)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0335 : BasePool := (.node gPool5p53_pool53Part0333
    gPool5p53_pool53Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0336 : BasePool := (.leaf ⟨((-3817, -2294, -4810),
    (-2294,
    -4633, 4030), (-4810,
    4030, 1895)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0337 : BasePool := (.leaf ⟨((-5931, 708, -2700), (1692,
    -4131, -4800), (-2220, -5040,
    3555)), 0, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0338 : BasePool := (.node gPool5p53_pool53Part0336
    gPool5p53_pool53Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0339 : BasePool := (.node gPool5p53_pool53Part0335
    gPool5p53_pool53Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0340 : BasePool := (.leaf ⟨((905, 170, -6490), (4670,
    4535,
    770), (4510,
    -4730, 505)), 1, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0341 : BasePool := (.leaf ⟨((-5475, -2304, -2772),
    (-3600,
    3747, 3996), (180, 4860,
    -4395)), 0, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0342 : BasePool := (.node gPool5p53_pool53Part0340
    gPool5p53_pool53Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0343 : BasePool := (.leaf ⟨((4615, 4030, -2330), (2686,
    -4985, -3302), (-3802,
    1370, -5161)), 1, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0344 : BasePool := (.leaf ⟨((649, -2582, -5990), (-250,
    -6025, 2570), (-6518, -26,
    -695)), 1, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0345 : BasePool := (.node gPool5p53_pool53Part0343
    gPool5p53_pool53Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0346 : BasePool := (.node gPool5p53_pool53Part0342
    gPool5p53_pool53Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0347 : BasePool := (.node gPool5p53_pool53Part0339
    gPool5p53_pool53Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0348 : BasePool := (.node gPool5p53_pool53Part0332
    gPool5p53_pool53Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0349 : BasePool := (.leaf ⟨((-281, 1570, -6358), (1342,
    -6215, -1594), (-6410, -1370, -55)), 2, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0350 : BasePool := (.leaf ⟨((1735, 4870, -4030), (5626,
    -3095, -1318), (-2882, -3110, -4999)), 2, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0351 : BasePool := (.node gPool5p53_pool53Part0349
    gPool5p53_pool53Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0352 : BasePool := (.leaf ⟨((6185, 770, -2030),
    (1694, -5545, 3058), (-1358, -3410, -5431)), 2, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0353 : BasePool := (.leaf ⟨((-5273, 1450, 3614), (250,
    -5945, 2750), (3886, 2350, 4727)), 2, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0354 : BasePool := (.node gPool5p53_pool53Part0352
    gPool5p53_pool53Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0355 : BasePool := (.node gPool5p53_pool53Part0351
    gPool5p53_pool53Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0356 : BasePool := (.leaf ⟨((-425, -1930,
    6250), (2554, -5815, -1622), (6022, 2330, 1129)), 3, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0357 : BasePool := (.leaf ⟨((-887, 6470, 566),
    (6250, 695, 1850), (1766, 790, -6263)), 4, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0358 : BasePool := (.node gPool5p53_pool53Part0356
    gPool5p53_pool53Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0359 : BasePool := (.leaf ⟨((-323, 1064, -6460),
    (-6536, 323, 380), (380, 6460, 1045)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0360 : BasePool := (.leaf ⟨((-1155, 5580, 3240), (-5940,
    -2205, 1680), (2520, -2640, 5445)), 0, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0361 : BasePool := (.node gPool5p53_pool53Part0359
    gPool5p53_pool53Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0362 : BasePool := (.node gPool5p53_pool53Part0358
    gPool5p53_pool53Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0363 : BasePool := (.node gPool5p53_pool53Part0355
    gPool5p53_pool53Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0364 : BasePool := (.leaf ⟨((3645,
    -2340, 4920), (-5220, 195, 3960), (-1560, -6120, -1755)), 0, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0365 : BasePool := (.leaf ⟨((-5815,
    -1930, 2330), (2830, -5255, 2710), (1070, 3410, 5495)), 1, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0366 : BasePool := (.node gPool5p53_pool53Part0364
    gPool5p53_pool53Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0367 : BasePool := (.leaf ⟨((-4471, 4730, -778), (-3578,
    -2585, 4846), (3190, 3730, 4345)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0368 : BasePool := (.leaf ⟨((-4535, -770, -4670), (2974,
    -5495, -1982), (-3682, -3490, 4151)), 1, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0369 : BasePool := (.node gPool5p53_pool53Part0367
    gPool5p53_pool53Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0370 : BasePool := (.node gPool5p53_pool53Part0366
    gPool5p53_pool53Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0371 : BasePool := (.leaf ⟨((2441, -3410, -5038), (-638,
    5255, -3866), (6050, 1930, 1625)), 3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0372 : BasePool := (.leaf ⟨((-2183, 3170, -5306), (5650,
    3305, -350), (2506, -4690, -3833)), 3, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0373 : BasePool := (.node gPool5p53_pool53Part0371
    gPool5p53_pool53Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0374 : BasePool := (.leaf ⟨((2403, 6096, -180), (5760,
    -2205, 2220), (2004, -972, -6165)), 0, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0375 : BasePool := (.leaf ⟨((569, 6358, 1490), (-4250,
    -775,
    4930), (4958, -1394, 4055)), 3, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0376 : BasePool := (.node gPool5p53_pool53Part0374
    gPool5p53_pool53Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0377 : BasePool := (.node gPool5p53_pool53Part0373
    gPool5p53_pool53Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0378 : BasePool := (.node gPool5p53_pool53Part0370
    gPool5p53_pool53Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0379 : BasePool := (.node gPool5p53_pool53Part0363
    gPool5p53_pool53Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0380 : BasePool := (.node gPool5p53_pool53Part0348
    gPool5p53_pool53Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0381 : BasePool := (.node gPool5p53_pool53Part0317
    gPool5p53_pool53Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0382 : BasePool := (.leaf ⟨((-3611, -5152, -1840),
    (-5152,
    2461, 3220),
    (-1840, 3220, -5405)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0383 : BasePool := (.leaf ⟨((5335, -3730, 770), (3530,
    4345,
    -3410), (1430,
    3190, 5545)), 4, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0384 : BasePool := (.node gPool5p53_pool53Part0382
    gPool5p53_pool53Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0385 : BasePool := (.leaf ⟨((2057, -4790, 3974), (-3530,
    -4345, -3410),
    (5126, -1070, -3943)), 3, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0386 : BasePool := (.leaf ⟨((475, 6232, 1976), (3800,
    1349,
    -5168), (-5320,
    1520, -3515)), 2, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0387 : BasePool := (.node gPool5p53_pool53Part0385
    gPool5p53_pool53Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0388 : BasePool := (.node gPool5p53_pool53Part0384
    gPool5p53_pool53Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0389 : BasePool := (.leaf ⟨((5405, 3680, -460), (1472,
    -2875, -5704),
    (-3404, 4600, -3197)), 1, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0390 : BasePool := (.leaf ⟨((5795, 2812, 1216), (2660,
    -5909, 988), (1520,
    -380, -6365)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0391 : BasePool := (.node gPool5p53_pool53Part0389
    gPool5p53_pool53Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0392 : BasePool := (.leaf ⟨((695, 2570, 5990), (5230,
    -3815,
    1030), (3890,
    4670, -2455)), 1, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0393 : BasePool := (.leaf ⟨((-1975, 6250, 70), (-1570,
    -425,
    -6350), (-6050, -1930,
    1625)), 4, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0394 : BasePool := (.node gPool5p53_pool53Part0392
    gPool5p53_pool53Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0395 : BasePool := (.node gPool5p53_pool53Part0391
    gPool5p53_pool53Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0396 : BasePool := (.node gPool5p53_pool53Part0388
    gPool5p53_pool53Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0397 : BasePool := (.leaf ⟨((185, -6230, -2030), (-4270,
    -1655,
    4690), (-4970, 1190, -4105)), 4, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0398 : BasePool := (.leaf ⟨((3747, 3600, 3996), (2304,
    -5475, 2772),
    (4860, -180, -4395)), 0, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0399 : BasePool := (.node gPool5p53_pool53Part0397
    gPool5p53_pool53Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0400 : BasePool := (.leaf ⟨((3285, 5508, -1356), (-1020,
    2115, 6120),
    (5580, -2856, 1917)), 0, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0401 : BasePool := (.leaf ⟨((675, -5124, -4032), (6300,
    1557, -924), (1680,
    -3780, 5085)), 0, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0402 : BasePool := (.node gPool5p53_pool53Part0400
    gPool5p53_pool53Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0403 : BasePool := (.node gPool5p53_pool53Part0399
    gPool5p53_pool53Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0404 : BasePool := (.leaf ⟨((1225, -1070, -6350), (2150,
    -6025,
    1430), (-6070, -2350, -775)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0405 : BasePool := (.leaf ⟨((5305, 1030, 3710), (-2270,
    -4265, 4430),
    (3110, -4870, -3095)), 2, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0406 : BasePool := (.node gPool5p53_pool53Part0404
    gPool5p53_pool53Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0407 : BasePool := (.leaf ⟨((-4131, 2592, 4380), (-3408,
    2781,
    -4860), (-3780, -5340, -405)), 0, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0408 : BasePool := (.leaf ⟨((405, 6540, -180), (6516,
    -387,
    600),
    (588, -216, -6525)), 0, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0409 : BasePool := (.node gPool5p53_pool53Part0407
    gPool5p53_pool53Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0410 : BasePool := (.node gPool5p53_pool53Part0406
    gPool5p53_pool53Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0411 : BasePool := (.node gPool5p53_pool53Part0403
    gPool5p53_pool53Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0412 : BasePool := (.node gPool5p53_pool53Part0396
    gPool5p53_pool53Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0413 : BasePool := (.leaf ⟨((-387, 6540,
    216), (6516, 405, -588), (-600, 180, -6525)), 0, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0414 : BasePool := (.leaf ⟨((1755, -6312, 216),
    (-6120, -1755, -1560), (1560, 216, -6363)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0415 : BasePool := (.node gPool5p53_pool53Part0413
    gPool5p53_pool53Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0416 : BasePool := (.leaf ⟨((-5445, -3288,
    1584), (-2520, 5445, 2640), (-2640, 1584, -5787)), 0, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0417 : BasePool := (.leaf ⟨((4585, 4570, 1030),
    (-4670, 4345, 1510), (370, -1790, 6295)), 1, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0418 : BasePool := (.node gPool5p53_pool53Part0416
    gPool5p53_pool53Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0419 : BasePool := (.node gPool5p53_pool53Part0415
    gPool5p53_pool53Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0420 : BasePool := (.leaf ⟨((189, 5352,
    3780), (-6552, 189, 60), (-60, -3780, 5355)), 0, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0421 : BasePool := (.leaf ⟨((1923, 6264, -180),
    (3240, -1155, -5580), (-5364, 1548, -3435)), 0, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0422 : BasePool := (.node gPool5p53_pool53Part0420
    gPool5p53_pool53Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0423 : BasePool := (.leaf ⟨((-4989, -3960,
    1548), (-1800, -195, -6300), (3852, -5220, -939)), 0, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0424 : BasePool := (.leaf ⟨((4635, 3936, 2448),
    (4320, -4923, -264), (1680, 1800, -6075)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0425 : BasePool := (.node gPool5p53_pool53Part0423
    gPool5p53_pool53Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0426 : BasePool := (.node gPool5p53_pool53Part0422
    gPool5p53_pool53Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0427 : BasePool := (.node gPool5p53_pool53Part0419
    gPool5p53_pool53Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0428 : BasePool := (.leaf ⟨((-3435, -1548, -5364),
    (-5580,
    1155, 3240), (180, 6264, -1923)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0429 : BasePool := (.leaf ⟨((-569, 5770, 3058), (-58,
    3065,
    -5794), (-6530, -530, -215)), 1, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0430 : BasePool := (.node gPool5p53_pool53Part0428
    gPool5p53_pool53Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0431 : BasePool := (.leaf ⟨((3815, -5230, -1030), (2194,
    2695, -5558), (4858, 2890, 3319)), 1, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0432 : BasePool := (.leaf ⟨((-2681, -5090, 3142), (-4942,
    -55, -4306), (3370, -4130, -3815)), 1, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0433 : BasePool := (.node gPool5p53_pool53Part0431
    gPool5p53_pool53Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0434 : BasePool := (.node gPool5p53_pool53Part0430
    gPool5p53_pool53Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0435 : BasePool := (.leaf ⟨((-5993, -2330, -1274), (1190,
    455, -6430), (2374, -6110, 7)), 1, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0436 : BasePool := (.leaf ⟨((1175, 5570, -3250), (926,
    -3415, -5518), (-6382, 530, -1399)), 1, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0437 : BasePool := (.node gPool5p53_pool53Part0435
    gPool5p53_pool53Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0438 : BasePool := (.leaf ⟨((-295, 6470, 1010), (3526,
    -695,
    5482), (5518, 790, -3449)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0439 : BasePool := (.leaf ⟨((-4583, -4670, 394), (-1630,
    2105, 5990), (-4394, 4090, -2633)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0440 : BasePool := (.node gPool5p53_pool53Part0438
    gPool5p53_pool53Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0441 : BasePool := (.node gPool5p53_pool53Part0437
    gPool5p53_pool53Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0442 : BasePool := (.node gPool5p53_pool53Part0434
    gPool5p53_pool53Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0443 : BasePool := (.node gPool5p53_pool53Part0427
    gPool5p53_pool53Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0444 : BasePool := (.node gPool5p53_pool53Part0412
    gPool5p53_pool53Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0445 : BasePool := (.leaf ⟨((2633, 5990, -394), (-4090,
    2105, 4670), (4394, -1630,
    4583)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0446 : BasePool := (.leaf ⟨((1177, 5950, -2486), (-1310,
    2695, 5830), (6314, -550, 1673)),
    1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0447 : BasePool := (.node gPool5p53_pool53Part0445
    gPool5p53_pool53Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0448 : BasePool := (.leaf ⟨((-5095, -3430, -2290), (2954,
    -5575, 1778), (-2878, 350,
    5879)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0449 : BasePool := (.leaf ⟨((-4585, 4670, -370), (-3566,
    -3815, -3962), (-3038, -2570,
    5209)), 1, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0450 : BasePool := (.node gPool5p53_pool53Part0448
    gPool5p53_pool53Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0451 : BasePool := (.node gPool5p53_pool53Part0447
    gPool5p53_pool53Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0452 : BasePool := (.leaf ⟨((905, -4510, 4670), (4030,
    4087,
    3166),
    (-5090, 2434, 3337)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0453 : BasePool := (.leaf ⟨((-5305, -1402, -3586), (3110,
    2039, -5398), (2270,
    -6070, -985)), 1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0454 : BasePool := (.node gPool5p53_pool53Part0452
    gPool5p53_pool53Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0455 : BasePool := (.leaf ⟨((-3625, 5354, -1078), (-3430,
    -1225, 5450),
    (4250, 3578, 3479)), 1, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0456 : BasePool := (.leaf ⟨((1945, -6230, 610), (6250,
    1897,
    -554), (350, 746,
    6503)), 1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0457 : BasePool := (.node gPool5p53_pool53Part0455
    gPool5p53_pool53Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0458 : BasePool := (.node gPool5p53_pool53Part0454
    gPool5p53_pool53Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0459 : BasePool := (.node gPool5p53_pool53Part0451
    gPool5p53_pool53Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0460 : BasePool := (.leaf ⟨((1895, 5570, -2890), (1870,
    -3383,
    -5294), (-5990, 706, -2567)), 1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0461 : BasePool := (.leaf ⟨((-695, 5650, 3250), (-3890,
    2263, -4766),
    (-5230, -2434, 3113)), 1, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0462 : BasePool := (.node gPool5p53_pool53Part0460
    gPool5p53_pool53Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0463 : BasePool := (.leaf ⟨((-2935, 5858, 194), (3170,
    1769,
    -5458),
    (-4930, -2350, -3625)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0464 : BasePool := (.leaf ⟨((-2105, 6190, -470), (2290,
    313,
    -6134),
    (-5770, -2134, -2263)), 1, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0465 : BasePool := (.node gPool5p53_pool53Part0463
    gPool5p53_pool53Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0466 : BasePool := (.node gPool5p53_pool53Part0462
    gPool5p53_pool53Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0467 : BasePool := (.leaf ⟨((-2473, -3214, -5150), (2414,
    -5623, 2350), (-5570, -1010, 3305)), 2, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0468 : BasePool := (.leaf ⟨((-4793, 3526, 2750), (-3974,
    -5207,
    -250), (2050, -1850, 5945)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0469 : BasePool := (.node gPool5p53_pool53Part0467
    gPool5p53_pool53Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0470 : BasePool := (.leaf ⟨((-185, -6230, 2030), (-6538,
    41,
    -470), (434, -2038, -6215)), 2, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0471 : BasePool := (.leaf ⟨((-3065, 5770, 530), (-5546,
    -3095, 1622),
    (1678, 310, 6329)), 2, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0472 : BasePool := (.node gPool5p53_pool53Part0470
    gPool5p53_pool53Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0473 : BasePool := (.node gPool5p53_pool53Part0469
    gPool5p53_pool53Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0474 : BasePool := (.node gPool5p53_pool53Part0466
    gPool5p53_pool53Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0475 : BasePool := (.node gPool5p53_pool53Part0459
    gPool5p53_pool53Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0476 : BasePool := (.leaf ⟨((2183, -4870,
    -3806), (3190, 4345, -3730), (5294, -610, 3817)), 2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0477 : BasePool := (.leaf ⟨((-6151, -610, 2182),
    (-2018, 4345, -4474), (-1030, -4870, -4265)), 2, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0478 : BasePool := (.node gPool5p53_pool53Part0476
    gPool5p53_pool53Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0479 : BasePool := (.leaf ⟨((295, -6530,
    -490), (3074, -295, 5782), (-5782, -490, 3049)), 2, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0480 : BasePool := (.leaf ⟨((233, -6550, 106),
    (-1370, 55, 6410), (-6406, -250, -1367)), 2, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0481 : BasePool := (.node gPool5p53_pool53Part0479
    gPool5p53_pool53Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0482 : BasePool := (.node gPool5p53_pool53Part0478
    gPool5p53_pool53Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0483 : BasePool := (.leaf ⟨((-121, 6350,
    -1622), (-5522, 775, 3446), (3530, 1430, 5335)), 2, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0484 : BasePool := (.leaf ⟨((-3481, -5410, 1258),
    (5042, -2455, 3394), (-2330, 2770, 5465)), 2, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0485 : BasePool := (.node gPool5p53_pool53Part0483
    gPool5p53_pool53Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0486 : BasePool := (.leaf ⟨((4151, -4150,
    -2918), (-1018, -4375, 4774), (-4970, -2570, -3415)), 2, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0487 : BasePool := (.leaf ⟨((-919, -2050,
    -6158), (1342, 6025, -2206), (6350, -1570, -425)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0488 : BasePool := (.node gPool5p53_pool53Part0486
    gPool5p53_pool53Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0489 : BasePool := (.node gPool5p53_pool53Part0485
    gPool5p53_pool53Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0490 : BasePool := (.node gPool5p53_pool53Part0482
    gPool5p53_pool53Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0491 : BasePool := (.leaf ⟨((-5161, -4030, -302), (-2402,
    2665, 5486), (-3250, 4430, -3575)), 2, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0492 : BasePool := (.leaf ⟨((-2455, 3470, 4990), (-6046,
    -1945, -1622), (622, -5210, 3929)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0493 : BasePool := (.node gPool5p53_pool53Part0491
    gPool5p53_pool53Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0494 : BasePool := (.leaf ⟨((-1609, 3410, 5362), (238,
    -5495, 3566), (6350, 1070, 1225)), 2, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0495 : BasePool := (.leaf ⟨((4999, 4090, 1118), (-4118,
    5095, -226), (-1010, -530, 6455)), 2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0496 : BasePool := (.node gPool5p53_pool53Part0494
    gPool5p53_pool53Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0497 : BasePool := (.node gPool5p53_pool53Part0493
    gPool5p53_pool53Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0498 : BasePool := (.leaf ⟨((-2281, 6110, 658), (658,
    -455,
    6506), (6110, 2330, -455)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0499 : BasePool := (.leaf ⟨((-4345, -4174, -2582),
    (-4670,
    2455, 3890), (-1510, 4418, -4601)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0500 : BasePool := (.node gPool5p53_pool53Part0498
    gPool5p53_pool53Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0501 : BasePool := (.leaf ⟨((-185, -6398, -1414), (2030,
    1289, -6098), (6230, -610, 1945)), 2, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0502 : BasePool := (.leaf ⟨((-1225, 2954, 5722), (6070,
    -1415, 2030), (2150, 5678, -2471)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0503 : BasePool := (.node gPool5p53_pool53Part0501
    gPool5p53_pool53Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0504 : BasePool := (.node gPool5p53_pool53Part0500
    gPool5p53_pool53Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0505 : BasePool := (.node gPool5p53_pool53Part0497
    gPool5p53_pool53Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0506 : BasePool := (.node gPool5p53_pool53Part0490
    gPool5p53_pool53Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0507 : BasePool := (.node gPool5p53_pool53Part0475
    gPool5p53_pool53Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0508 : BasePool := (.node gPool5p53_pool53Part0444
    gPool5p53_pool53Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0509 : BasePool := (.node gPool5p53_pool53Part0381
    gPool5p53_pool53Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p53_pool53Part0510 : BasePool := (.node gPool5p53_pool53Part0254
    gPool5p53_pool53Part0509)

/-- Generated certificate root. -/
noncomputable def pool53 : BasePool := gPool5p53_pool53Part0510

theorem pool53_ok : poolValid 19 23 dirs19 dirs23 pool53 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
