/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool5p48 case. -/
noncomputable abbrev gPool5p48_pool48_part_0000 : BasePool := (.leaf ⟨((-1465, 1982, -6074), (-5570,
    -3449, 218), (-3130, 5210, 2455)), 2, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0001 : BasePool := (.leaf ⟨((-1625, 5998, -2086), (6350,
    1511,
    -602), (-70, -2170, -6185)), 2, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0002 : BasePool := (.node gPool5p48_pool48_part_0000
    gPool5p48_pool48_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0003 : BasePool := (.leaf ⟨((3865, -2786, 4502), (4270,
    -1655,
    -4690), (3130, 5698, 839)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0004 : BasePool := (.leaf ⟨((4745, -910, -4430), (1490,
    6377, 286),
    (4270, -1214, 4823)), 2, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0005 : BasePool := (.node gPool5p48_pool48_part_0003
    gPool5p48_pool48_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0006 : BasePool := (.node gPool5p48_pool48_part_0002
    gPool5p48_pool48_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0007 : BasePool := (.leaf ⟨((1735, -1478, 6146), (-6230,
    679,
    1922), (-1070, -6350, -1225)), 2, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0008 : BasePool := (.leaf ⟨((-3463, 5350, -1534), (-4790,
    -1945,
    4030), (2834, 3250, 4937)), 3, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0009 : BasePool := (.node gPool5p48_pool48_part_0007
    gPool5p48_pool48_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0010 : BasePool := (.leaf ⟨((-4265, 4430, -2270), (-3746,
    -4825, -2378), (-3278, -250, 5671)), 3, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0011 : BasePool := (.leaf ⟨((-4583, -1630, -4394),
    (-4670,
    2105, 4090), (394, 5990, -2633)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0012 : BasePool := (.node gPool5p48_pool48_part_0010
    gPool5p48_pool48_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0013 : BasePool := (.node gPool5p48_pool48_part_0009
    gPool5p48_pool48_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0014 : BasePool := (.node gPool5p48_pool48_part_0006
    gPool5p48_pool48_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0015 : BasePool := (.leaf ⟨((4919, -4250,
    842), (442, -775, -6494), (4310, 4930, -295)), 3, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0016 : BasePool := (.leaf ⟨((6295, -370, -1790),
    (-1826, -985, -6218), (82, 6470, -1049)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0017 : BasePool := (.node gPool5p48_pool48_part_0015
    gPool5p48_pool48_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0018 : BasePool := (.leaf ⟨((-2473, -1010,
    -5986), (-2050, -5945, 1850), (-5714, 2570, 1927)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0019 : BasePool := (.leaf ⟨((-5207, -250,
    -3974), (-1850, 5945, 2050), (3526, 2750, -4793)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0020 : BasePool := (.node gPool5p48_pool48_part_0018
    gPool5p48_pool48_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0021 : BasePool := (.node gPool5p48_pool48_part_0017
    gPool5p48_pool48_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0022 : BasePool := (.leaf ⟨((5401, -490, 3682), (182,
    -6455,
    -1126), (3710, 1030, -5305)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0023 : BasePool := (.leaf ⟨((-5161, -590, 3998), (3698,
    -3305, 4286), (1630, 5630, 2935)), 3, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0024 : BasePool := (.node gPool5p48_pool48_part_0022
    gPool5p48_pool48_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0025 : BasePool := (.leaf ⟨((2407, -6070, 574), (-5110,
    -2345, -3370), (3326, 790, -5593)), 3, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0026 : BasePool := (.leaf ⟨((-6377, -1114, 1030), (-1414,
    5977, -2290), (-550, -2450, -6055)), 3, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0027 : BasePool := (.node gPool5p48_pool48_part_0025
    gPool5p48_pool48_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0028 : BasePool := (.node gPool5p48_pool48_part_0024
    gPool5p48_pool48_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0029 : BasePool := (.node gPool5p48_pool48_part_0021
    gPool5p48_pool48_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0030 : BasePool := (.node gPool5p48_pool48_part_0014
    gPool5p48_pool48_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0031 : BasePool := (.leaf ⟨((-2935, 4930, 3170), (-5678,
    -3271, -170), (1454, -2822, 5735)),
    3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0032 : BasePool := (.leaf ⟨((-3449, 1982, -5210), (-5570,
    -1465, 3130), (-218, 6074, 2455)), 3, 4,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0033 : BasePool := (.node gPool5p48_pool48_part_0031
    gPool5p48_pool48_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0034 : BasePool := (.leaf ⟨((5161, 2402, 3250), (-4030,
    2665, 4430), (302, -5486, 3575)), 3, 4,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0035 : BasePool := (.leaf ⟨((-1625, 6350, 70), (5998,
    1511,
    2170), (2086, 602, -6185)), 3, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0036 : BasePool := (.node gPool5p48_pool48_part_0034
    gPool5p48_pool48_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0037 : BasePool := (.node gPool5p48_pool48_part_0033
    gPool5p48_pool48_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0038 : BasePool := (.leaf ⟨((2695, -5950, 550), (5230,
    2057,
    -3374), (2890, 1826, 5593)), 3, 5, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0039 : BasePool := (.leaf ⟨((-2345, 2066, -5762), (5330,
    -2345, -3010), (-3010, -5762, -841)), 3, 5, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0040 : BasePool := (.node gPool5p48_pool48_part_0038
    gPool5p48_pool48_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0041 : BasePool := (.leaf ⟨((5095, 1370, -3890), (-4090,
    2473, -4486), (530, 5914, 2777)), 3, 5, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0042 : BasePool := (.leaf ⟨((3815, -3566, 3962), (4670,
    4585, -370), (-2570, 3038, 5209)), 3, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0043 : BasePool := (.node gPool5p48_pool48_part_0041
    gPool5p48_pool48_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0044 : BasePool := (.node gPool5p48_pool48_part_0040
    gPool5p48_pool48_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0045 : BasePool := (.node gPool5p48_pool48_part_0037
    gPool5p48_pool48_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0046 : BasePool := (.leaf ⟨((1735, -4342, 4594), (4870,
    -2119, -3842), (4030, 4430, 2665)),
    3, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0047 : BasePool := (.leaf ⟨((-1513, 1366, -6230), (6266,
    1513, -1190), (1190, -6230, -1655)), 4,
    1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0048 : BasePool := (.node gPool5p48_pool48_part_0046
    gPool5p48_pool48_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0049 : BasePool := (.leaf ⟨((1591, 338, 6350), (6110,
    -1895,
    -1430), (1762, 6266, -775)), 4,
    1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0050 : BasePool := (.leaf ⟨((-3815, 4130, -3370), (4222,
    4871, 1190), (3254, -1478, -5495)), 4, 1,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0051 : BasePool := (.node gPool5p48_pool48_part_0049
    gPool5p48_pool48_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0052 : BasePool := (.node gPool5p48_pool48_part_0048
    gPool5p48_pool48_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0053 : BasePool := (.leaf ⟨((5753, 754, -3050), (-446,
    -6103, -2350), (-3110, 2270,
    -5305)), 4, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0054 : BasePool := (.leaf ⟨((6439, 1070, 602), (-302,
    -1735,
    6314), (1190, -6230,
    -1655)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0055 : BasePool := (.node gPool5p48_pool48_part_0053
    gPool5p48_pool48_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0056 : BasePool := (.leaf ⟨((-3095, 2030, -5410), (3214,
    5705, 302), (4802, -2510,
    -3689)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0057 : BasePool := (.leaf ⟨((919, -6490, -58), (-6442,
    -905,
    -806), (790, 170, -6505)),
    4, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0058 : BasePool := (.node gPool5p48_pool48_part_0056
    gPool5p48_pool48_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0059 : BasePool := (.node gPool5p48_pool48_part_0055
    gPool5p48_pool48_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0060 : BasePool := (.node gPool5p48_pool48_part_0052
    gPool5p48_pool48_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0061 : BasePool := (.node gPool5p48_pool48_part_0045
    gPool5p48_pool48_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0062 : BasePool := (.node gPool5p48_pool48_part_0030
    gPool5p48_pool48_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0063 : BasePool := (.leaf ⟨((6167, -1730, -1394), (350,
    -3305, 5650), (-2194, -5390, -3017)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0064 : BasePool := (.leaf ⟨((-3463, 5350, 1534), (-4790,
    -1945, -4030), (-2834, -3250, 4937)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0065 : BasePool := (.node gPool5p48_pool48_part_0063
    gPool5p48_pool48_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0066 : BasePool := (.leaf ⟨((2167, -5950, 1694),
    (-4130, -55, 5090), (-4606, -2750, -3767)), 4, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0067 : BasePool := (.leaf ⟨((4279, -3730, 3278),
    (2078, -2585, -5654), (4510, 4730, -505)), 4, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0068 : BasePool := (.node gPool5p48_pool48_part_0066
    gPool5p48_pool48_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0069 : BasePool := (.node gPool5p48_pool48_part_0065
    gPool5p48_pool48_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0070 : BasePool := (.leaf ⟨((-2665,
    4030, -4430), (-4594, 1735, 4342), (3842, 4870, 2119)), 4, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0071 : BasePool := (.leaf ⟨((5033, 2506,
    3370), (3494, -5417, -1190), (2330, 2710, -5495)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0072 : BasePool := (.node gPool5p48_pool48_part_0070
    gPool5p48_pool48_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0073 : BasePool := (.leaf ⟨((1735, 1070,
    6230), (-302, -6439, 1190), (6314, -602, -1655)), 4, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0074 : BasePool := (.leaf ⟨((3815, -4670, -2570),
    (4802, 1639, 4150), (-2314, -4298, 4375)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0075 : BasePool := (.node gPool5p48_pool48_part_0073
    gPool5p48_pool48_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0076 : BasePool := (.node gPool5p48_pool48_part_0072
    gPool5p48_pool48_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0077 : BasePool := (.node gPool5p48_pool48_part_0069
    gPool5p48_pool48_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0078 : BasePool := (.leaf ⟨((-3767, -394, -5350), (-3194,
    5417, 1850), (4310, 3670, -3305)), 4, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0079 : BasePool := (.leaf ⟨((-2681, 5858, -1210), (3490,
    455, -5530), (-4858, -2906, -3305)), 4, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0080 : BasePool := (.node gPool5p48_pool48_part_0078
    gPool5p48_pool48_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0081 : BasePool := (.leaf ⟨((1927, -5986, 1850), (-5714,
    -2473, -2050), (2570, -1010, -5945)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0082 : BasePool := (.leaf ⟨((4457, -3326, -3470), (4226,
    457, 4990), (-2290, -5630, 2455)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0083 : BasePool := (.node gPool5p48_pool48_part_0081
    gPool5p48_pool48_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0084 : BasePool := (.node gPool5p48_pool48_part_0080
    gPool5p48_pool48_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0085 : BasePool := (.leaf ⟨((2791, -2038, 5570), (-3130,
    -5735, -530), (5038, -2434, -3415)), 4, 4,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0086 : BasePool := (.leaf ⟨((-103, 4054, -5150), (6554,
    103,
    -50), (50, -5150, -4055)), 4, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0087 : BasePool := (.node gPool5p48_pool48_part_0085
    gPool5p48_pool48_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0088 : BasePool := (.leaf ⟨((1975, -3898, 4886), (6250,
    1289, -1498), (-70, 5110, 4105)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0089 : BasePool := (.leaf ⟨((-3415, 3766, 4138), (4970,
    -185, 4270), (2570, 5362, -2759)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0090 : BasePool := (.node gPool5p48_pool48_part_0088
    gPool5p48_pool48_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0091 : BasePool := (.node gPool5p48_pool48_part_0087
    gPool5p48_pool48_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0092 : BasePool := (.node gPool5p48_pool48_part_0084
    gPool5p48_pool48_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0093 : BasePool := (.node gPool5p48_pool48_part_0077
    gPool5p48_pool48_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0094 : BasePool := (.leaf ⟨((-6295, 778, 1654), (1510,
    -1129, 6278), (1030, 6410,
    905)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0095 : BasePool := (.leaf ⟨((695, -3890, 5230), (5650,
    -2263, -2434), (3250, 4766, 3113)),
    4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0096 : BasePool := (.node gPool5p48_pool48_part_0094
    gPool5p48_pool48_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0097 : BasePool := (.leaf ⟨((6185, 2086, -602), (-70,
    -1625,
    -6350), (-2170, 5998,
    -1511)), 4, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0098 : BasePool := (.leaf ⟨((3197, -3404, 4600), (460,
    5405,
    3680), (-5704, -1472, 2875)),
    4, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0099 : BasePool := (.node gPool5p48_pool48_part_0097
    gPool5p48_pool48_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0100 : BasePool := (.node gPool5p48_pool48_part_0096
    gPool5p48_pool48_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0101 : BasePool := (.leaf ⟨((-1219, -2392, -5980),
    (-2392,
    5819, -1840), (5980,
    1840, -1955)), 1, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0102 : BasePool := (.leaf ⟨((-55, -4130, -5090), (1370,
    -4985, 4030), (-6410, -1030,
    905)), 4, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0103 : BasePool := (.node gPool5p48_pool48_part_0101
    gPool5p48_pool48_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0104 : BasePool := (.leaf ⟨((-4395, -4860, -180), (3780,
    -3261, -4248), (3060,
    -2952, 4989)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0105 : BasePool := (.leaf ⟨((2855, 1030, 5810), (2770,
    5465,
    -2330), (-5210, 3470,
    1945)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0106 : BasePool := (.node gPool5p48_pool48_part_0104
    gPool5p48_pool48_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0107 : BasePool := (.node gPool5p48_pool48_part_0103
    gPool5p48_pool48_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0108 : BasePool := (.node gPool5p48_pool48_part_0100
    gPool5p48_pool48_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0109 : BasePool := (.leaf ⟨((-5945, 1850, -2050), (2350,
    5945,
    -1450), (1450, -2050, -6055)), 4, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0110 : BasePool := (.leaf ⟨((3305, -5390, -1730), (-3110,
    -55,
    -5770), (4730, 3730, -2585)), 4, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0111 : BasePool := (.node gPool5p48_pool48_part_0109
    gPool5p48_pool48_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0112 : BasePool := (.leaf ⟨((-5475, 3600, -180), (2304,
    3747,
    4860), (2772, 3996, -4395)), 0, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0113 : BasePool := (.leaf ⟨((-2781, 4860, -3408), (-5340,
    -405, 3780),
    (2592, 4380, 4131)), 0, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0114 : BasePool := (.node gPool5p48_pool48_part_0112
    gPool5p48_pool48_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0115 : BasePool := (.node gPool5p48_pool48_part_0111
    gPool5p48_pool48_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0116 : BasePool := (.leaf ⟨((-4923, -4320, 264), (3936,
    -4635,
    -2448), (1800, -1680, 6075)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0117 : BasePool := (.leaf ⟨((-2695, 4430, -4010), (5830,
    985, -2830),
    (-1310, -4730, -4345)), 2, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0118 : BasePool := (.node gPool5p48_pool48_part_0116
    gPool5p48_pool48_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0119 : BasePool := (.leaf ⟨((-1175, -3250, -5570), (4570,
    3575,
    -3050), (4550, -4430, 1625)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0120 : BasePool := (.leaf ⟨((4989, -4248, 180), (-2952,
    -3261, 4860),
    (-3060, -3780, -4395)), 0, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0121 : BasePool := (.node gPool5p48_pool48_part_0119
    gPool5p48_pool48_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0122 : BasePool := (.node gPool5p48_pool48_part_0118
    gPool5p48_pool48_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0123 : BasePool := (.node gPool5p48_pool48_part_0115
    gPool5p48_pool48_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0124 : BasePool := (.node gPool5p48_pool48_part_0108
    gPool5p48_pool48_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0125 : BasePool := (.node gPool5p48_pool48_part_0093
    gPool5p48_pool48_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0126 : BasePool := (.node gPool5p48_pool48_part_0062
    gPool5p48_pool48_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0127 : BasePool := (.leaf ⟨((5283, -2640, 2844), (-3744,
    -2205, 4908), (-1020, -5580, -3285)), 0, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0128 : BasePool := (.leaf ⟨((3285, 5220, -2220), (2532,
    -3645, -4824), (-5076, 1560, -3843)), 0, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0129 : BasePool := (.node gPool5p48_pool48_part_0127
    gPool5p48_pool48_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0130 : BasePool := (.leaf ⟨((3141, 3600, -4488), (2640,
    -5445, -2520), (-5112, -600, -4059)), 0, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0131 : BasePool := (.leaf ⟨((-405, -2004, 6228), (1260,
    -6147, -1896), (6420, 1080, 765)), 0, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0132 : BasePool := (.node gPool5p48_pool48_part_0130
    gPool5p48_pool48_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0133 : BasePool := (.node gPool5p48_pool48_part_0129
    gPool5p48_pool48_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0134 : BasePool := (.leaf ⟨((-3285, 5076, -2532), (2220,
    3843, 4824), (5220, 1560, -3645)), 0, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0135 : BasePool := (.leaf ⟨((-1655, -1190, -6230), (-602,
    6439, -1070), (6314, 302, -1735)), 1, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0136 : BasePool := (.node gPool5p48_pool48_part_0134
    gPool5p48_pool48_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0137 : BasePool := (.leaf ⟨((-601, -6418, 1190), (-350,
    1225, 6430), (-6518, 526, -455)), 1, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0138 : BasePool := (.leaf ⟨((6119, -58, -2350), (1930,
    3865,
    4930), (1342, -5294, 3625)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0139 : BasePool := (.node gPool5p48_pool48_part_0137
    gPool5p48_pool48_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0140 : BasePool := (.node gPool5p48_pool48_part_0136
    gPool5p48_pool48_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0141 : BasePool := (.node gPool5p48_pool48_part_0133
    gPool5p48_pool48_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0142 : BasePool := (.leaf ⟨((-3305, 3670, -4310), (5654,
    1895, -2722), (-278, -5090, -4121)), 1, 3,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0143 : BasePool := (.leaf ⟨((-5705, -2030, -2510), (3214,
    -3095, -4802), (302, -5410, 3689)), 1, 3, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0144 : BasePool := (.node gPool5p48_pool48_part_0142
    gPool5p48_pool48_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0145 : BasePool := (.leaf ⟨((5753, -754, 3050), (446,
    -6103,
    -2350), (3110, 2270, -5305)), 1, 4, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0146 : BasePool := (.leaf ⟨((5815, 706, -2942), (-2830,
    -985, -5830), (-1070, 6442, -569)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0147 : BasePool := (.node gPool5p48_pool48_part_0145
    gPool5p48_pool48_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0148 : BasePool := (.node gPool5p48_pool48_part_0144
    gPool5p48_pool48_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0149 : BasePool := (.leaf ⟨((-167, -194, -6550), (3106,
    5767, -250), (5770, -3110, -55)), 2, 4, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0150 : BasePool := (.leaf ⟨((6439, -1202, -250), (-1010,
    -5945, 2570), (-698, -2486, -6025)), 2, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0151 : BasePool := (.node gPool5p48_pool48_part_0149
    gPool5p48_pool48_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0152 : BasePool := (.leaf ⟨((-2585, 6022, 146), (-5770,
    -2521, 1822), (1730, 590, 6295)), 2, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0153 : BasePool := (.leaf ⟨((2455, 3394, 5042), (-2770,
    5465, -2330), (-5410, -1258, 3481)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0154 : BasePool := (.node gPool5p48_pool48_part_0152
    gPool5p48_pool48_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0155 : BasePool := (.node gPool5p48_pool48_part_0151
    gPool5p48_pool48_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0156 : BasePool := (.node gPool5p48_pool48_part_0148
    gPool5p48_pool48_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0157 : BasePool := (.node gPool5p48_pool48_part_0141
    gPool5p48_pool48_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0158 : BasePool := (.leaf ⟨((5815, 2554, 1622), (-1930,
    425,
    6250), (2330, -6022,
    1129)), 2, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0159 : BasePool := (.leaf ⟨((-2057, 3530, -5126), (4790,
    4345, 1070), (3974, -3410,
    -3943)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0160 : BasePool := (.node gPool5p48_pool48_part_0158
    gPool5p48_pool48_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0161 : BasePool := (.leaf ⟨((-3095, 4430, -3710), (-434,
    -4375, -4862), (-5762,
    -2050, 2359)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0162 : BasePool := (.leaf ⟨((839, 3130, -5698), (-4502,
    -3865, -2786), (-4690, 4270,
    1655)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0163 : BasePool := (.node gPool5p48_pool48_part_0161
    gPool5p48_pool48_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0164 : BasePool := (.node gPool5p48_pool48_part_0160
    gPool5p48_pool48_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0165 : BasePool := (.leaf ⟨((5705, -3170, -610), (-1246,
    -3305, 5522),
    (-2978, -4690, -3479)), 3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0166 : BasePool := (.leaf ⟨((-1895, 6110, -1430), (338,
    1591, 6350),
    (6266, 1762, -775)), 3, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0167 : BasePool := (.node gPool5p48_pool48_part_0165
    gPool5p48_pool48_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0168 : BasePool := (.leaf ⟨((1511, 4702, 4310), (-5630,
    3065, -1370),
    (-2998, -3386, 4745)), 3, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0169 : BasePool := (.leaf ⟨((-569, 2942, 5830), (-1070,
    -5815, 2830), (6442,
    -706, 985)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0170 : BasePool := (.node gPool5p48_pool48_part_0168
    gPool5p48_pool48_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0171 : BasePool := (.node gPool5p48_pool48_part_0167
    gPool5p48_pool48_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0172 : BasePool := (.node gPool5p48_pool48_part_0164
    gPool5p48_pool48_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0173 : BasePool := (.leaf ⟨((2711, -4898, 3410), (-3410,
    -4345, -3530), (4898, -314, -4345)), 3, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0174 : BasePool := (.leaf ⟨((-1225, 4138, 4934), (-5450,
    2009, -3038), (-3430, -4670, 3065)), 3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0175 : BasePool := (.node gPool5p48_pool48_part_0173
    gPool5p48_pool48_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0176 : BasePool := (.leaf ⟨((6295, -1030, 1510),
    (1210, 6407, -674), (-1370, 926, 6343)), 3, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0177 : BasePool := (.leaf ⟨((-6185, 770, 2030), (-1778,
    1721, -6070), (-1246, -6278, -1415)), 4, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0178 : BasePool := (.node gPool5p48_pool48_part_0176
    gPool5p48_pool48_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0179 : BasePool := (.node gPool5p48_pool48_part_0175
    gPool5p48_pool48_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0180 : BasePool := (.leaf ⟨((985, -6070,
    2270), (5398, 2039, 3110), (-3586, 1402, 5305)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0181 : BasePool := (.leaf ⟨((-4825, 250, -4430),
    (4262, -1559, -4730), (-1234, -6362, 985)), 4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0182 : BasePool := (.node gPool5p48_pool48_part_0180
    gPool5p48_pool48_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0183 : BasePool := (.leaf ⟨((5495, -770,
    3490), (2974, 4535, -3682), (-1982, 4670, 4151)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0184 : BasePool := (.leaf ⟨((2455, -5770, 1910),
    (1546, 2585, 5822), (-5878, -1730, 2329)), 4, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0185 : BasePool := (.node gPool5p48_pool48_part_0183
    gPool5p48_pool48_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0186 : BasePool := (.node gPool5p48_pool48_part_0182
    gPool5p48_pool48_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0187 : BasePool := (.node gPool5p48_pool48_part_0179
    gPool5p48_pool48_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0188 : BasePool := (.node gPool5p48_pool48_part_0172
    gPool5p48_pool48_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0189 : BasePool := (.node gPool5p48_pool48_part_0157
    gPool5p48_pool48_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0190 : BasePool := (.leaf ⟨((2951, 3682, -4550), (-910,
    -4745, -4430), (-5782, 2626, -1625)), 4, 4, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0191 : BasePool := (.leaf ⟨((-5801, 2018, -2290), (-2770,
    -1415, 5770), (1282, 6074, 2105)), 4, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0192 : BasePool := (.node gPool5p48_pool48_part_0190
    gPool5p48_pool48_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0193 : BasePool := (.leaf ⟨((-5545, -770, -3410), (-3410,
    -217, 5594), (-770, 6506, -217)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0194 : BasePool := (.leaf ⟨((2455, 3470, -4990), (2290,
    4457, 4226), (5630, -3326, 457)), 4, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0195 : BasePool := (.node gPool5p48_pool48_part_0193
    gPool5p48_pool48_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0196 : BasePool := (.node gPool5p48_pool48_part_0192
    gPool5p48_pool48_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0197 : BasePool := (.leaf ⟨((3065, -4298, 3886), (-3430,
    -4889, -2702), (4670, -770, -4535)), 4, 5, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0198 : BasePool := (.leaf ⟨((-1975, -6050, -1570), (70,
    1625, -6350), (6250, -1930, -425)), 3, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0199 : BasePool := (.node gPool5p48_pool48_part_0197
    gPool5p48_pool48_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0200 : BasePool := (.leaf ⟨((-985, -2270, 6070), (-6470,
    695, -790), (-370, -6110, -2345)), 4, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0201 : BasePool := (.leaf ⟨((1609, 2662, 5770), (-5210,
    -2855, 2770), (3638, -5266, 1415)), 1, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0202 : BasePool := (.node gPool5p48_pool48_part_0200
    gPool5p48_pool48_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0203 : BasePool := (.node gPool5p48_pool48_part_0199
    gPool5p48_pool48_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0204 : BasePool := (.node gPool5p48_pool48_part_0196
    gPool5p48_pool48_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0205 : BasePool := (.leaf ⟨((-1511, -2998, 5630), (-4310,
    4745, 1370), (-4702, -3386,
    -3065)), 4, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0206 : BasePool := (.leaf ⟨((2147, 3040, 5396), (1520,
    -5795, 2660), (6004, 380, -2603)),
    3, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0207 : BasePool := (.node gPool5p48_pool48_part_0205
    gPool5p48_pool48_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0208 : BasePool := (.leaf ⟨((-6505, 170, 790), (-530,
    -5735,
    -3130), (610, -3170, 5705)),
    2, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0209 : BasePool := (.leaf ⟨((675, 6300, 1680), (2436,
    1323,
    -5940), (-6048, 1236, -2205)), 0, 1,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0210 : BasePool := (.node gPool5p48_pool48_part_0208
    gPool5p48_pool48_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0211 : BasePool := (.node gPool5p48_pool48_part_0207
    gPool5p48_pool48_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0212 : BasePool := (.leaf ⟨((2115, 4284, -4488), (-1020,
    -4437, -4716), (-6120, 2220,
    -765)), 0, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0213 : BasePool := (.leaf ⟨((775, 6070, -2350), (-2666,
    2455, 5462), (5938, 310, 2759)), 2,
    2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0214 : BasePool := (.node gPool5p48_pool48_part_0212
    gPool5p48_pool48_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0215 : BasePool := (.leaf ⟨((6025, -146, -2578), (1070,
    -5815, 2830), (-2350, -3022, -5321)),
    2, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0216 : BasePool := (.leaf ⟨((-1097, 5654, -3130), (4954,
    -1303, -4090), (-4150, -3050, -4055)), 4,
    1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0217 : BasePool := (.node gPool5p48_pool48_part_0215
    gPool5p48_pool48_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0218 : BasePool := (.node gPool5p48_pool48_part_0214
    gPool5p48_pool48_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0219 : BasePool := (.node gPool5p48_pool48_part_0211
    gPool5p48_pool48_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0220 : BasePool := (.node gPool5p48_pool48_part_0204
    gPool5p48_pool48_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0221 : BasePool := (.leaf ⟨((-5047, -4154, 490), (-4054,
    5047, 1030),
    (-1030, 490, -6455)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0222 : BasePool := (.leaf ⟨((-2585, 2078, 5654), (-3730,
    4279, -3278), (-4730,
    -4510, -505)), 4, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0223 : BasePool := (.node gPool5p48_pool48_part_0221
    gPool5p48_pool48_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0224 : BasePool := (.leaf ⟨((3515, -5320, -1520), (4408,
    3781, -3040),
    (3344, 608, 5605)), 2, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0225 : BasePool := (.leaf ⟨((985, -5830, -2830), (-4430,
    -2695, 4010), (-4730,
    1310, -4345)), 4, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0226 : BasePool := (.node gPool5p48_pool48_part_0224
    gPool5p48_pool48_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0227 : BasePool := (.node gPool5p48_pool48_part_0223
    gPool5p48_pool48_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0228 : BasePool := (.leaf ⟨((-6147, -1896, -1260), (1080,
    765,
    -6420), (2004, -6228, -405)), 0, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0229 : BasePool := (.leaf ⟨((-2781, 3408, 4860), (-2592,
    4131,
    -4380), (-5340, -3780, -405)), 0, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0230 : BasePool := (.node gPool5p48_pool48_part_0228
    gPool5p48_pool48_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0231 : BasePool := (.leaf ⟨((-5445, -3288, -1584),
    (-2520,
    5445, -2640), (2640, -1584, -5787)), 0, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0232 : BasePool := (.leaf ⟨((-3529, 1778, 5230), (1630,
    6265,
    -1030), (-5278, 746, -3815)), 2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0233 : BasePool := (.node gPool5p48_pool48_part_0231
    gPool5p48_pool48_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0234 : BasePool := (.node gPool5p48_pool48_part_0230
    gPool5p48_pool48_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0235 : BasePool := (.node gPool5p48_pool48_part_0227
    gPool5p48_pool48_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0236 : BasePool := (.leaf ⟨((-3271, 2522,
    -5090), (4810, -1895, -4030), (-3022, -5746, -905)), 2, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0237 : BasePool := (.leaf ⟨((2855, -2770,
    -5210), (-5266, 1415, -3638), (2662, 5770, -1609)), 2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0238 : BasePool := (.node gPool5p48_pool48_part_0236
    gPool5p48_pool48_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0239 : BasePool := (.leaf ⟨((-1225,
    5450, 3430), (4138, -2009, 4670), (4934, 3038, -3065)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0240 : BasePool := (.leaf ⟨((5815, -2942,
    -706), (-1070, -569, -6442), (2830, 5830, -985)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0241 : BasePool := (.node gPool5p48_pool48_part_0239
    gPool5p48_pool48_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0242 : BasePool := (.node gPool5p48_pool48_part_0238
    gPool5p48_pool48_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0243 : BasePool := (.leaf ⟨((-2585, -5654, 2078), (4730,
    -505, 4510), (-3730, 3278, 4279)), 2, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0244 : BasePool := (.leaf ⟨((281,
    -6410, -1342), (-6358, 55, -1594), (1570, 1370, -6215)), 3, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0245 : BasePool := (.node gPool5p48_pool48_part_0243
    gPool5p48_pool48_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0246 : BasePool := (.leaf ⟨((-1897, -6230, 746), (6250,
    -1945, -350), (554, 610, 6503)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0247 : BasePool := (.leaf ⟨((631,
    -4870, 4342), (842, -4265, -4906), (6470, 1030, 215)), 3, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0248 : BasePool := (.node gPool5p48_pool48_part_0246
    gPool5p48_pool48_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0249 : BasePool := (.node gPool5p48_pool48_part_0245
    gPool5p48_pool48_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0250 : BasePool := (.node gPool5p48_pool48_part_0242
    gPool5p48_pool48_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0251 : BasePool := (.node gPool5p48_pool48_part_0235
    gPool5p48_pool48_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0252 : BasePool := (.node gPool5p48_pool48_part_0220
    gPool5p48_pool48_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0253 : BasePool := (.node gPool5p48_pool48_part_0189
    gPool5p48_pool48_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0254 : BasePool := (.node gPool5p48_pool48_part_0126
    gPool5p48_pool48_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0255 : BasePool := (.leaf ⟨((4055, -1490, -4930), (4958,
    -569, 4250), (-1394,
    -6358, 775)), 3, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0256 : BasePool := (.leaf ⟨((-1625, 6050, 1930), (5038,
    2441, -3410), (-3866, 638,
    -5255)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0257 : BasePool := (.node gPool5p48_pool48_part_0255
    gPool5p48_pool48_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0258 : BasePool := (.leaf ⟨((-5545, 3190, -1430), (2662,
    5591, 2150), (2266,
    1238, -6025)), 4, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0259 : BasePool := (.leaf ⟨((1975, -1570, 6050), (3694,
    -4825, -2458), (5042, 4150,
    -569)), 4, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0260 : BasePool := (.node gPool5p48_pool48_part_0258
    gPool5p48_pool48_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0261 : BasePool := (.node gPool5p48_pool48_part_0257
    gPool5p48_pool48_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0262 : BasePool := (.leaf ⟨((985, -3586, -5398), (-2270,
    -5305, 3110),
    (-6070, 1402, -2039)), 4, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0263 : BasePool := (.leaf ⟨((5931, 2220, -1692), (-2700,
    3555, -4800),
    (-708, 5040, 4131)), 0, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0264 : BasePool := (.node gPool5p48_pool48_part_0262
    gPool5p48_pool48_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0265 : BasePool := (.leaf ⟨((2205, 2880, 5460), (-5232,
    -2205, 3276),
    (3276, -5460, 1557)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0266 : BasePool := (.leaf ⟨((387, -2316, -6120), (3060,
    -5355, 2220), (-5784,
    -2988, 765)), 0, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0267 : BasePool := (.node gPool5p48_pool48_part_0265
    gPool5p48_pool48_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0268 : BasePool := (.node gPool5p48_pool48_part_0264
    gPool5p48_pool48_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0269 : BasePool := (.node gPool5p48_pool48_part_0261
    gPool5p48_pool48_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0270 : BasePool := (.leaf ⟨((2119, 4430, 4342), (3842,
    2665,
    -4594), (-4870, 4030, -1735)), 3, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0271 : BasePool := (.leaf ⟨((-343, -4010, 5174), (-5450,
    -2695,
    -2450), (3626, -4430, -3193)), 3, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0272 : BasePool := (.node gPool5p48_pool48_part_0270
    gPool5p48_pool48_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0273 : BasePool := (.leaf ⟨((-2695, -4430, -4010),
    (-4546,
    4375, -1778), (3878, 2050, -4871)), 4, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0274 : BasePool := (.leaf ⟨((-4519, 4690, 742), (1358,
    295,
    6406), (4550, 4570, -1175)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0275 : BasePool := (.node gPool5p48_pool48_part_0273
    gPool5p48_pool48_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0276 : BasePool := (.node gPool5p48_pool48_part_0272
    gPool5p48_pool48_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0277 : BasePool := (.leaf ⟨((-3337, 3166, -4670),
    (-2434, 4087, 4510), (5090, 4030, -905)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0278 : BasePool := (.leaf ⟨((-405, 180, 6540), (4860,
    4395, 180), (-4380, 4860, -405)), 0, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0279 : BasePool := (.node gPool5p48_pool48_part_0277
    gPool5p48_pool48_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0280 : BasePool := (.leaf ⟨((-6165, 1980, -1020),
    (-1884, -6237, -720), (-1188, -384, 6435)), 0, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0281 : BasePool := (.leaf ⟨((695, -6518, 26), (-5990,
    -649, -2582), (2570, 250, -6025)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0282 : BasePool := (.node gPool5p48_pool48_part_0280
    gPool5p48_pool48_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0283 : BasePool := (.node gPool5p48_pool48_part_0279
    gPool5p48_pool48_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0284 : BasePool := (.node gPool5p48_pool48_part_0276
    gPool5p48_pool48_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0285 : BasePool := (.node gPool5p48_pool48_part_0269
    gPool5p48_pool48_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0286 : BasePool := (.leaf ⟨((3141, -3600, 4488), (-2640,
    -5445, -2520), (5112, -600, -4059)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0287 : BasePool := (.leaf ⟨((-6439, -250, -1202), (698,
    -6025, -2486), (-1010, -2570, 5945)), 2, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0288 : BasePool := (.node gPool5p48_pool48_part_0286
    gPool5p48_pool48_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0289 : BasePool := (.leaf ⟨((-457, -4226, 4990), (-3326,
    4457, 3470), (-5630, -2290, -2455)), 4, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0290 : BasePool := (.leaf ⟨((3655, 1870, -5110), (4730,
    -4135, 1870), (-2690, -4730, -3655)), 2, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0291 : BasePool := (.node gPool5p48_pool48_part_0289
    gPool5p48_pool48_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0292 : BasePool := (.node gPool5p48_pool48_part_0288
    gPool5p48_pool48_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0293 : BasePool := (.leaf ⟨((4579, 2128, 4180), (3040,
    -5795, -380), (3572, 2204, -5035)), 1, 4, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0294 : BasePool := (.leaf ⟨((-5305, -3850, 50), (2350,
    -3305, -5150), (3050, -4150, 4055)), 1, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0295 : BasePool := (.node gPool5p48_pool48_part_0293
    gPool5p48_pool48_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0296 : BasePool := (.leaf ⟨((4745, 1370, 4310), (4430,
    -2665, -4030), (910, 5830, -2855)), 1, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0297 : BasePool := (.leaf ⟨((-4345, -2830, -4010),
    (-4730,
    985, 4430), (-1310, 5830, -2695)), 2, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0298 : BasePool := (.node gPool5p48_pool48_part_0296
    gPool5p48_pool48_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0299 : BasePool := (.node gPool5p48_pool48_part_0295
    gPool5p48_pool48_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0300 : BasePool := (.node gPool5p48_pool48_part_0292
    gPool5p48_pool48_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0301 : BasePool := (.leaf ⟨((-1655, 6230, 1190), (-4270,
    -185, -4970), (-4690, -2030,
    4105)), 4, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0302 : BasePool := (.leaf ⟨((4345, -3730, -3190), (-3530,
    -5335, 1430), (-3410, 770,
    -5545)), 4, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0303 : BasePool := (.node gPool5p48_pool48_part_0301
    gPool5p48_pool48_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0304 : BasePool := (.leaf ⟨((-1895, -6110, -1430), (-338,
    1591, -6350), (6266,
    -1762, -775)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0305 : BasePool := (.leaf ⟨((-3833, -5306, -350), (-2506,
    2183, -5650), (4690, -3170,
    -3305)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0306 : BasePool := (.node gPool5p48_pool48_part_0304
    gPool5p48_pool48_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0307 : BasePool := (.node gPool5p48_pool48_part_0303
    gPool5p48_pool48_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0308 : BasePool := (.leaf ⟨((-5335, -1834, 3338), (-2170,
    6185, -70),
    (-3130, -1162, -5641)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0309 : BasePool := (.leaf ⟨((5545, -3410, 770), (3058,
    5431,
    2030),
    (-1694, -1358, 6185)), 2, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0310 : BasePool := (.node gPool5p48_pool48_part_0308
    gPool5p48_pool48_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0311 : BasePool := (.leaf ⟨((2935, 5482, -2074), (-1030,
    -1801,
    -6218), (-5770, 3110, 55)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0312 : BasePool := (.leaf ⟨((-295, -5518, 3526), (1010,
    3449, 5482),
    (-6470, 790, 695)), 2, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0313 : BasePool := (.node gPool5p48_pool48_part_0311
    gPool5p48_pool48_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0314 : BasePool := (.node gPool5p48_pool48_part_0310
    gPool5p48_pool48_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0315 : BasePool := (.node gPool5p48_pool48_part_0307
    gPool5p48_pool48_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0316 : BasePool := (.node gPool5p48_pool48_part_0300
    gPool5p48_pool48_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0317 : BasePool := (.node gPool5p48_pool48_part_0285
    gPool5p48_pool48_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0318 : BasePool := (.leaf ⟨((-6025,
    2050, -1570), (1742, 6169, 1370), (1906, 842, -6215)), 3, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0319 : BasePool := (.leaf ⟨((55, 6218,
    2074), (-3110, -1801, 5482), (5770, -1030, 2935)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0320 : BasePool := (.node gPool5p48_pool48_part_0318
    gPool5p48_pool48_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0321 : BasePool := (.leaf ⟨((5977,
    -2290, -1414), (-2450, -6055, -550), (-1114, 1030, -6377)), 4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0322 : BasePool := (.leaf ⟨((4985,
    -4130, 1030), (4046, 4105, -3122), (1322, 3010, 5671)), 4, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0323 : BasePool := (.node gPool5p48_pool48_part_0321
    gPool5p48_pool48_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0324 : BasePool := (.node gPool5p48_pool48_part_0320
    gPool5p48_pool48_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0325 : BasePool := (.leaf ⟨((-3305, -2350, 5150), (1010,
    5623, 3214), (-5570, 2414, -2473)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0326 : BasePool := (.leaf ⟨((-2875, -3680, -4600),
    (-1472,
    5405, -3404), (5704, -460, -3197)), 3, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0327 : BasePool := (.node gPool5p48_pool48_part_0325
    gPool5p48_pool48_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0328 : BasePool := (.leaf ⟨((3197, 5704, -460), (-4600,
    2875, 3680), (3404, -1472, 5405)), 3, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0329 : BasePool := (.leaf ⟨((-1175, 3250, 5570), (-4570,
    3575, -3050), (-4550, -4430, 1625)), 2, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0330 : BasePool := (.node gPool5p48_pool48_part_0328
    gPool5p48_pool48_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0331 : BasePool := (.node gPool5p48_pool48_part_0327
    gPool5p48_pool48_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0332 : BasePool := (.node gPool5p48_pool48_part_0324
    gPool5p48_pool48_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0333 : BasePool := (.leaf ⟨((5047, 3346, -2510), (-3646,
    5447, -70), (2050, 1450, 6055)), 1, 1, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0334 : BasePool := (.leaf ⟨((103, 50, -6554), (-5150,
    4055,
    -50), (4054, 5150, 103)), 3, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0335 : BasePool := (.node gPool5p48_pool48_part_0333
    gPool5p48_pool48_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0336 : BasePool := (.leaf ⟨((295, -490, 6530), (-5782,
    3049,
    490), (-3074, -5782, -295)), 4, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0337 : BasePool := (.leaf ⟨((-3645, -4824, -2532),
    (-1560,
    3843, -5076), (5220, -2220, -3285)), 0, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0338 : BasePool := (.node gPool5p48_pool48_part_0336
    gPool5p48_pool48_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0339 : BasePool := (.node gPool5p48_pool48_part_0335
    gPool5p48_pool48_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0340 : BasePool := (.leaf ⟨((-457, 3326, -5630), (4226,
    4457, 2290), (4990, -3470, -2455)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0341 : BasePool := (.leaf ⟨((-3415, 2918, 4774), (-4970,
    -4151, -1018), (2570, -4150, 4375)), 2, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0342 : BasePool := (.node gPool5p48_pool48_part_0340
    gPool5p48_pool48_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0343 : BasePool := (.leaf ⟨((5945, -250, 2750), (2750,
    -55,
    -5950), (250, 6550, 55)), 1, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0344 : BasePool := (.leaf ⟨((-4105, -1498, 4886), (5110,
    -1289, 3898), (70, 6250, 1975)), 1, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0345 : BasePool := (.node gPool5p48_pool48_part_0343
    gPool5p48_pool48_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0346 : BasePool := (.node gPool5p48_pool48_part_0342
    gPool5p48_pool48_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0347 : BasePool := (.node gPool5p48_pool48_part_0339
    gPool5p48_pool48_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0348 : BasePool := (.node gPool5p48_pool48_part_0332
    gPool5p48_pool48_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0349 : BasePool := (.leaf ⟨((-5495, 3410, -1070), (238,
    -1609, -6350), (-3566, -5362,
    1225)), 3, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0350 : BasePool := (.leaf ⟨((1945, -5350, 3250), (-4790,
    -3463, -2834), (4030, -1534,
    -4937)), 3, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0351 : BasePool := (.node gPool5p48_pool48_part_0349
    gPool5p48_pool48_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0352 : BasePool := (.leaf ⟨((5465, -2906, -2158), (-2330,
    -5815, 1930), (-2770,
    -842, -5881)), 3, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0353 : BasePool := (.leaf ⟨((1591, 2690, 5762), (-4562,
    -3655, 2966), (4430, -4730,
    985)), 4, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0354 : BasePool := (.node gPool5p48_pool48_part_0352
    gPool5p48_pool48_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0355 : BasePool := (.node gPool5p48_pool48_part_0351
    gPool5p48_pool48_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0356 : BasePool := (.leaf ⟨((-3817, 2294, 4810), (2294,
    -4633, 4030), (4810,
    4030, 1895)), 2, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0357 : BasePool := (.leaf ⟨((-4105, -4970, -1190),
    (-2534,
    3305, -5062), (4438,
    -2710, -3991)), 4, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0358 : BasePool := (.node gPool5p48_pool48_part_0356
    gPool5p48_pool48_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0359 : BasePool := (.leaf ⟨((-2717, -4940, 3344), (-4180,
    -1045, -4940),
    (4256, -4180, -2717)), 2, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0360 : BasePool := (.leaf ⟨((-5909, -2660, 988), (-2812,
    5795, -1216), (-380,
    -1520, -6365)), 1, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0361 : BasePool := (.node gPool5p48_pool48_part_0359
    gPool5p48_pool48_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0362 : BasePool := (.node gPool5p48_pool48_part_0358
    gPool5p48_pool48_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0363 : BasePool := (.node gPool5p48_pool48_part_0355
    gPool5p48_pool48_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0364 : BasePool := (.leaf ⟨((-5931, -708, 2700), (-1692,
    -4131, -4800), (2220, -5040, 3555)), 0, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0365 : BasePool := (.leaf ⟨((905, -170, 6490), (-4670,
    4535,
    770), (-4510, -4730, 505)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0366 : BasePool := (.node gPool5p48_pool48_part_0364
    gPool5p48_pool48_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0367 : BasePool := (.leaf ⟨((-765, -6120, 2220), (5784,
    387,
    3060), (-2988, 2316, 5355)), 0, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0368 : BasePool := (.leaf ⟨((-5475, 2304, 2772), (3600,
    3747, 3996),
    (-180, 4860, -4395)), 0, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0369 : BasePool := (.node gPool5p48_pool48_part_0367
    gPool5p48_pool48_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0370 : BasePool := (.node gPool5p48_pool48_part_0366
    gPool5p48_pool48_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0371 : BasePool := (.leaf ⟨((-3645, 4824, 2532), (1560,
    3843, -5076), (-5220, -2220, -3285)), 0, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0372 : BasePool := (.leaf ⟨((3817, -2294, 4810), (2294,
    -4633, -4030), (4810, 4030, -1895)), 1, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0373 : BasePool := (.node gPool5p48_pool48_part_0371
    gPool5p48_pool48_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0374 : BasePool := (.leaf ⟨((-887, -6470, -566),
    (-6250, 695, 1850), (-1766, 790, -6263)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0375 : BasePool := (.leaf ⟨((-425, 1930, -6250), (-2554,
    -5815, -1622), (-6022, 2330, 1129)), 2, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0376 : BasePool := (.node gPool5p48_pool48_part_0374
    gPool5p48_pool48_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0377 : BasePool := (.node gPool5p48_pool48_part_0373
    gPool5p48_pool48_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0378 : BasePool := (.node gPool5p48_pool48_part_0370
    gPool5p48_pool48_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0379 : BasePool := (.node gPool5p48_pool48_part_0363
    gPool5p48_pool48_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0380 : BasePool := (.node gPool5p48_pool48_part_0348
    gPool5p48_pool48_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0381 : BasePool := (.node gPool5p48_pool48_part_0317
    gPool5p48_pool48_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0382 : BasePool := (.leaf ⟨((103, -50, 6554), (5150,
    4055,
    -50), (-4054, 5150, 103)), 2, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0383 : BasePool := (.leaf ⟨((1735, -4870, 4030), (-5626,
    -3095, -1318), (2882, -3110, -4999)), 3, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0384 : BasePool := (.node gPool5p48_pool48_part_0382
    gPool5p48_pool48_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0385 : BasePool := (.leaf ⟨((6185, -770, 2030), (-1694,
    -5545, 3058), (1358, -3410, -5431)), 3, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0386 : BasePool := (.leaf ⟨((-5273, -1450, -3614), (-250,
    -5945, 2750), (-3886, 2350, 4727)), 3, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0387 : BasePool := (.node gPool5p48_pool48_part_0385
    gPool5p48_pool48_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0388 : BasePool := (.node gPool5p48_pool48_part_0384
    gPool5p48_pool48_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0389 : BasePool := (.leaf ⟨((-281, -1570, 6358), (-1342,
    -6215, -1594), (6410, -1370, -55)), 3, 3,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0390 : BasePool := (.leaf ⟨((649, 2582, 5990), (250,
    -6025,
    2570), (6518, -26, -695)), 4, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0391 : BasePool := (.node gPool5p48_pool48_part_0389
    gPool5p48_pool48_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0392 : BasePool := (.leaf ⟨((4615, -4030, 2330), (-2686,
    -4985, -3302), (3802, 1370, -5161)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0393 : BasePool := (.leaf ⟨((-323, -1064, 6460), (6536,
    323,
    380), (-380, 6460, 1045)), 1, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0394 : BasePool := (.node gPool5p48_pool48_part_0392
    gPool5p48_pool48_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0395 : BasePool := (.node gPool5p48_pool48_part_0391
    gPool5p48_pool48_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0396 : BasePool := (.node gPool5p48_pool48_part_0388
    gPool5p48_pool48_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0397 : BasePool := (.leaf ⟨((-1155, -5580, -3240), (5940,
    -2205, 1680), (-2520, -2640, 5445)), 0,
    0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0398 : BasePool := (.leaf ⟨((3645, 2340, -4920), (5220,
    195,
    3960), (1560, -6120, -1755)), 0, 0, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0399 : BasePool := (.node gPool5p48_pool48_part_0397
    gPool5p48_pool48_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0400 : BasePool := (.leaf ⟨((-4745, -4090, 1930), (1490,
    -4055, -4930), (4270, -3130, 3865)), 3, 0,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0401 : BasePool := (.leaf ⟨((-5815, 1930, -2330), (-2830,
    -5255, 2710), (-1070, 3410, 5495)), 4, 0, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0402 : BasePool := (.node gPool5p48_pool48_part_0400
    gPool5p48_pool48_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0403 : BasePool := (.node gPool5p48_pool48_part_0399
    gPool5p48_pool48_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0404 : BasePool := (.leaf ⟨((2441, 3410, 5038), (638,
    5255,
    -3866), (-6050, 1930, 1625)), 2,
    2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0405 : BasePool := (.leaf ⟨((-2183, -3170, 5306), (-5650,
    3305, -350), (-2506, -4690, -3833)), 2, 2,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0406 : BasePool := (.node gPool5p48_pool48_part_0404
    gPool5p48_pool48_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0407 : BasePool := (.leaf ⟨((-4535, 770, 4670), (-2974,
    -5495, -1982), (3682, -3490, 4151)), 4,
    2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0408 : BasePool := (.leaf ⟨((-4471, -4730, 778), (3578,
    -2585, 4846), (-3190, 3730, 4345)), 4, 3, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0409 : BasePool := (.node gPool5p48_pool48_part_0407
    gPool5p48_pool48_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0410 : BasePool := (.node gPool5p48_pool48_part_0406
    gPool5p48_pool48_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0411 : BasePool := (.node gPool5p48_pool48_part_0403
    gPool5p48_pool48_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0412 : BasePool := (.node gPool5p48_pool48_part_0396
    gPool5p48_pool48_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0413 : BasePool := (.leaf ⟨((2403, -6096, 180), (-5760,
    -2205, 2220), (-2004,
    -972, -6165)), 0, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0414 : BasePool := (.leaf ⟨((569, -6358, -1490), (4250,
    -775, 4930), (-4958, -1394,
    4055)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0415 : BasePool := (.node gPool5p48_pool48_part_0413
    gPool5p48_pool48_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0416 : BasePool := (.leaf ⟨((-3611, 5152, 1840), (5152,
    2461, 3220), (1840, 3220,
    -5405)), 1, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0417 : BasePool := (.leaf ⟨((5335, 3730, -770), (-3530,
    4345, -3410), (-1430, 3190,
    5545)), 1, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0418 : BasePool := (.node gPool5p48_pool48_part_0416
    gPool5p48_pool48_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0419 : BasePool := (.node gPool5p48_pool48_part_0415
    gPool5p48_pool48_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0420 : BasePool := (.leaf ⟨((-2345, 6110, 370), (790,
    695,
    -6470), (-6070,
    -2270, -985)), 3, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0421 : BasePool := (.leaf ⟨((2057, 4790, -3974), (3530,
    -4345, -3410), (-5126, -1070,
    -3943)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0422 : BasePool := (.node gPool5p48_pool48_part_0420
    gPool5p48_pool48_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0423 : BasePool := (.leaf ⟨((-599, 5390, -3682), (6482,
    55,
    -974), (-770, -3730,
    -5335)), 4, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0424 : BasePool := (.leaf ⟨((1881, -6042, 1710), (342,
    1881,
    6270), (-6270, -1710, 855)),
    0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0425 : BasePool := (.node gPool5p48_pool48_part_0423
    gPool5p48_pool48_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0426 : BasePool := (.node gPool5p48_pool48_part_0422
    gPool5p48_pool48_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0427 : BasePool := (.node gPool5p48_pool48_part_0419
    gPool5p48_pool48_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0428 : BasePool := (.leaf ⟨((5175, -414, -4002), (2070,
    5865, 2070), (3450,
    -2898, 4761)), 0, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0429 : BasePool := (.leaf ⟨((-2875, 5704, -1472), (-4600,
    -3197, -3404), (-3680,
    -460, 5405)), 4, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0430 : BasePool := (.node gPool5p48_pool48_part_0428
    gPool5p48_pool48_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0431 : BasePool := (.leaf ⟨((4669, -4508, -920), (-92,
    1219,
    -6440), (4600,
    4600, 805)), 1, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0432 : BasePool := (.leaf ⟨((-4669, 920, 4508), (4600,
    805,
    4600), (92, 6440, -1219)),
    1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0433 : BasePool := (.node gPool5p48_pool48_part_0431
    gPool5p48_pool48_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0434 : BasePool := (.node gPool5p48_pool48_part_0430
    gPool5p48_pool48_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0435 : BasePool := (.leaf ⟨((-1955, 5888, 2116), (-3680,
    -2875, 4600), (5060, 184,
    4163)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0436 : BasePool := (.leaf ⟨((-4715, -3220, -3220), (-644,
    -4117, 5060), (-4508, 3956,
    2645)), 4, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0437 : BasePool := (.node gPool5p48_pool48_part_0435
    gPool5p48_pool48_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0438 : BasePool := (.leaf ⟨((-4163, 4600, 2116), (-184,
    -2875, 5888), (5060, 3680,
    1955)), 1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0439 : BasePool := (.leaf ⟨((989, -4048, -5060), (4048,
    -3611, 3680), (-5060, -3680, 1955)),
    2, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0440 : BasePool := (.node gPool5p48_pool48_part_0438
    gPool5p48_pool48_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0441 : BasePool := (.node gPool5p48_pool48_part_0437
    gPool5p48_pool48_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0442 : BasePool := (.node gPool5p48_pool48_part_0434
    gPool5p48_pool48_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0443 : BasePool := (.node gPool5p48_pool48_part_0427
    gPool5p48_pool48_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0444 : BasePool := (.node gPool5p48_pool48_part_0412
    gPool5p48_pool48_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0445 : BasePool := (.leaf ⟨((3285, -5580, 1020), (5220,
    3435, 1980), (-2220, -180, 6165)), 0, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0446 : BasePool := (.leaf ⟨((-5635, 1196, -3128), (3220,
    253,
    -5704), (-920, -6440, -805)), 2, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0447 : BasePool := (.node gPool5p48_pool48_part_0445
    gPool5p48_pool48_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0448 : BasePool := (.leaf ⟨((5405, 460, 3680), (-3404,
    3197,
    4600), (-1472, -5704, 2875)), 3, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0449 : BasePool := (.leaf ⟨((-5405, 460, 3680), (-460,
    6371,
    -1472),
    (-3680, -1472, -5221)), 2, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0450 : BasePool := (.node gPool5p48_pool48_part_0448
    gPool5p48_pool48_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0451 : BasePool := (.node gPool5p48_pool48_part_0447
    gPool5p48_pool48_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0452 : BasePool := (.leaf ⟨((6371, -1472, -460), (1472,
    5221, 3680), (-460, -3680, 5405)), 3, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0453 : BasePool := (.leaf ⟨((4395, -3780, 3060), (-3060,
    -5355,
    -2220), (3780, 60, -5355)), 0, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0454 : BasePool := (.node gPool5p48_pool48_part_0452
    gPool5p48_pool48_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0455 : BasePool := (.leaf ⟨((-6251, 1900, -532), (-532,
    -3325,
    -5624), (-1900, -5320, 3325)), 2, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0456 : BasePool := (.leaf ⟨((-3515, 5168, -1976), (-1520,
    1349,
    6232), (5320, 3800, 475)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0457 : BasePool := (.node gPool5p48_pool48_part_0455
    gPool5p48_pool48_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0458 : BasePool := (.node gPool5p48_pool48_part_0454
    gPool5p48_pool48_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0459 : BasePool := (.node gPool5p48_pool48_part_0451
    gPool5p48_pool48_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0460 : BasePool := (.leaf ⟨((5795, 2812, -1216),
    (2660, -5909, -988), (-1520, 380, -6365)), 3, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0461 : BasePool := (.leaf ⟨((3781, -3040, -4408), (-608,
    -5605, 3344), (-5320, -1520, -3515)), 4, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0462 : BasePool := (.node gPool5p48_pool48_part_0460
    gPool5p48_pool48_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0463 : BasePool := (.leaf ⟨((5909, 2812, -380),
    (-2660, 5795, 1520), (988, -1216, 6365)), 4, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0464 : BasePool := (.leaf ⟨((-1895, 4810, 4030), (6110,
    455, 2330), (1430, 4430, -4615)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0465 : BasePool := (.node gPool5p48_pool48_part_0463
    gPool5p48_pool48_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0466 : BasePool := (.node gPool5p48_pool48_part_0462
    gPool5p48_pool48_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0467 : BasePool := (.leaf ⟨((4265, -1030, -4870),
    (-2270, 5305, -3110), (4430, 3710, 3095)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0468 : BasePool := (.leaf ⟨((4265, -4870, -1030),
    (4430, 3095, 3710), (-2270, -3110, 5305)), 1, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0469 : BasePool := (.node gPool5p48_pool48_part_0467
    gPool5p48_pool48_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0470 : BasePool := (.leaf ⟨((3065, -1370,
    -5630), (-1730, -6295, 590), (-5530, 1210, -3305)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0471 : BasePool := (.leaf ⟨((-4055, -1490,
    4930), (4090, -4745, 1930), (3130, 4270, 3865)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0472 : BasePool := (.node gPool5p48_pool48_part_0470
    gPool5p48_pool48_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0473 : BasePool := (.node gPool5p48_pool48_part_0469
    gPool5p48_pool48_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0474 : BasePool := (.node gPool5p48_pool48_part_0466
    gPool5p48_pool48_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0475 : BasePool := (.node gPool5p48_pool48_part_0459
    gPool5p48_pool48_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0476 : BasePool := (.leaf ⟨((-4055, 4930, -1490), (3130,
    3865, 4270), (4090, 1930, -4745)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0477 : BasePool := (.leaf ⟨((6025, 2050, 1570), (2570,
    -4375, -4150), (-250, 4430, -4825)), 1, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0478 : BasePool := (.node gPool5p48_pool48_part_0476
    gPool5p48_pool48_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0479 : BasePool := (.leaf ⟨((-4345, -3730, 3190), (-3530,
    5335, 1430), (-3410, -770, -5545)), 2, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0480 : BasePool := (.leaf ⟨((-1175, 4570, 4550), (3250,
    -3575, 4430), (5570, 3050, -1625)), 2, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0481 : BasePool := (.node gPool5p48_pool48_part_0479
    gPool5p48_pool48_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0482 : BasePool := (.node gPool5p48_pool48_part_0478
    gPool5p48_pool48_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0483 : BasePool := (.leaf ⟨((2345, -5110, 3370), (3010,
    4105, 4130), (-5330, 70, 3815)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0484 : BasePool := (.leaf ⟨((-4105, 5110, -70), (-3010,
    -2345, 5330), (4130, 3370, 3815)), 3, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0485 : BasePool := (.node gPool5p48_pool48_part_0483
    gPool5p48_pool48_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0486 : BasePool := (.leaf ⟨((-2585, 4730, 3730), (1730,
    -3305, 5390), (5770, 3110, 55)), 3, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0487 : BasePool := (.leaf ⟨((5945, 250, 2750), (-2750,
    -55,
    5950), (250, -6550, 55)), 3, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0488 : BasePool := (.node gPool5p48_pool48_part_0486
    gPool5p48_pool48_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0489 : BasePool := (.node gPool5p48_pool48_part_0485
    gPool5p48_pool48_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0490 : BasePool := (.node gPool5p48_pool48_part_0482
    gPool5p48_pool48_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0491 : BasePool := (.leaf ⟨((3305, -4970, -2710), (5570,
    3415, 530), (1010, -2570, 5945)), 3, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0492 : BasePool := (.leaf ⟨((3865, -3130, -4270), (-4930,
    -4055, -1490), (-1930, 4090, -4745)), 4, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0493 : BasePool := (.node gPool5p48_pool48_part_0491
    gPool5p48_pool48_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0494 : BasePool := (.leaf ⟨((3815, 70, -5330), (4130,
    4105,
    3010), (3370, -5110, 2345)), 4, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0495 : BasePool := (.leaf ⟨((-5085, 1680, -3780), (4032,
    675, -5124), (-924, -6300, -1557)), 0, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0496 : BasePool := (.node gPool5p48_pool48_part_0494
    gPool5p48_pool48_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0497 : BasePool := (.node gPool5p48_pool48_part_0493
    gPool5p48_pool48_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0498 : BasePool := (.leaf ⟨((5445, 2520, -2640), (3288,
    -5445, 1584), (-1584, -2640, -5787)), 0, 2,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0499 : BasePool := (.leaf ⟨((-5735, -170, 3170), (-530,
    6505, -610), (-3130, -790, -5705)), 2, 0, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0500 : BasePool := (.node gPool5p48_pool48_part_0498
    gPool5p48_pool48_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0501 : BasePool := (.leaf ⟨((5335, 3730, 770), (-3530,
    4345,
    3410), (1430, -3190, 5545)), 2, 0, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0502 : BasePool := (.leaf ⟨((-905, 6410, 1030), (-5090,
    -55,
    -4130), (-4030, -1370, 4985)), 3, 0, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0503 : BasePool := (.node gPool5p48_pool48_part_0501
    gPool5p48_pool48_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0504 : BasePool := (.node gPool5p48_pool48_part_0500
    gPool5p48_pool48_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0505 : BasePool := (.node gPool5p48_pool48_part_0497
    gPool5p48_pool48_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0506 : BasePool := (.node gPool5p48_pool48_part_0490
    gPool5p48_pool48_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0507 : BasePool := (.node gPool5p48_pool48_part_0475
    gPool5p48_pool48_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0508 : BasePool := (.node gPool5p48_pool48_part_0444
    gPool5p48_pool48_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0509 : BasePool := (.node gPool5p48_pool48_part_0381
    gPool5p48_pool48_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p48_pool48_part_0510 : BasePool := (.node gPool5p48_pool48_part_0254
    gPool5p48_pool48_part_0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool5p48_pool48_part_0510

theorem pool48_ok : poolValid 19 23 dirs19 dirs23 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
