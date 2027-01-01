/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool5p36 case. -/
noncomputable abbrev gPool5p36_pool36_part_0000 : BasePool := (.leaf ⟨((425, 6250, -1930), (6022,
    -1129, -2330), (-2554, -1622, -5815)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0001 : BasePool := (.leaf ⟨((-1655, -4690, 4270), (-5698,
    -839, -3130), (2786, -4502, -3865)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0002 : BasePool := (.node gPool5p36_pool36_part_0000
    gPool5p36_pool36_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0003 : BasePool := (.leaf ⟨((-4151, 1982, -4670),
    (3490, 5495, -770), (3682, -2974, -4535)), 3, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0004 : BasePool := (.leaf ⟨((-3113, -2434, 5230), (4766,
    2263, 3890), (-3250, 5650, 695)), 3, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0005 : BasePool := (.node gPool5p36_pool36_part_0003
    gPool5p36_pool36_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0006 : BasePool := (.node gPool5p36_pool36_part_0002
    gPool5p36_pool36_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0007 : BasePool := (.leaf ⟨((-4745, -910, -4430),
    (3682, 2951, -4550), (2626, -5782, -1625)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0008 : BasePool := (.leaf ⟨((1225, 6350, -1070),
    (-5362, 1609, 3410), (3566, 238, 5495)), 3, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0009 : BasePool := (.node gPool5p36_pool36_part_0007
    gPool5p36_pool36_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0010 : BasePool := (.leaf ⟨((937, 3866, -5210),
    (-2966, 4937, 3130), (5770, 1910, 2455)), 3, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0011 : BasePool := (.leaf ⟨((775, 4250, 4930), (6358,
    569, -1490), (-1394, 4958, -4055)), 3, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0012 : BasePool := (.node gPool5p36_pool36_part_0010
    gPool5p36_pool36_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0013 : BasePool := (.node gPool5p36_pool36_part_0009
    gPool5p36_pool36_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0014 : BasePool := (.node gPool5p36_pool36_part_0006
    gPool5p36_pool36_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0015 : BasePool := (.leaf ⟨((2777,
    4486, 3890), (5914, -2473, -1370), (530, 4090, -5095)), 3, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0016 : BasePool := (.leaf ⟨((-5353, -470,
    -3754), (1930, 5255, -3410), (3254, -3890, -4153)), 3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0017 : BasePool := (.node gPool5p36_pool36_part_0015
    gPool5p36_pool36_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0018 : BasePool := (.leaf ⟨((5335,
    -2170, 3130), (1834, 6185, 1162), (-3338, -70, 5641)), 3, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0019 : BasePool := (.leaf ⟨((-3193, -4430,
    3626), (2450, 2695, 5450), (-5174, 4010, 343)), 3, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0020 : BasePool := (.node gPool5p36_pool36_part_0018
    gPool5p36_pool36_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0021 : BasePool := (.node gPool5p36_pool36_part_0017
    gPool5p36_pool36_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0022 : BasePool := (.leaf ⟨((4601,
    1510, 4418), (-2582, -4345, 4174), (3890, -4670, -2455)), 3, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0023 : BasePool := (.leaf ⟨((-6391, 910,
    -1138), (-638, 2855, 5866), (1310, 5830, -2695)), 3, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0024 : BasePool := (.node gPool5p36_pool36_part_0022
    gPool5p36_pool36_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0025 : BasePool := (.leaf ⟨((3383, 1870,
    5294), (-5570, 1895, 2890), (-706, -5990, 2567)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0026 : BasePool := (.leaf ⟨((-569, 1490, 6358),
    (-4958, 4055, -1394), (-4250, -4930, 775)), 3, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0027 : BasePool := (.node gPool5p36_pool36_part_0025
    gPool5p36_pool36_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0028 : BasePool := (.node gPool5p36_pool36_part_0024
    gPool5p36_pool36_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0029 : BasePool := (.node gPool5p36_pool36_part_0021
    gPool5p36_pool36_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0030 : BasePool := (.node gPool5p36_pool36_part_0014
    gPool5p36_pool36_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0031 : BasePool := (.leaf ⟨((569, 4150, 5042), (-2458,
    4825,
    -3694), (-6050, -1570, 1975)), 3, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0032 : BasePool := (.leaf ⟨((425, 1930, -6250), (-5066,
    -3865, -1538), (-4138, 4930, 1241)), 3, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0033 : BasePool := (.node gPool5p36_pool36_part_0031
    gPool5p36_pool36_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0034 : BasePool := (.leaf ⟨((-2567, -2890, -5294), (5990,
    -1895, -1870), (-706, -5570, 3383)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0035 : BasePool := (.leaf ⟨((-503, -5350, 3754), (5210,
    1945, 3470), (-3946, 3250, 4103)), 3, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0036 : BasePool := (.node gPool5p36_pool36_part_0034
    gPool5p36_pool36_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0037 : BasePool := (.node gPool5p36_pool36_part_0033
    gPool5p36_pool36_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0038 : BasePool := (.leaf ⟨((-2087, 770, 6166), (2050,
    -6055, 1450), (5866, 2390, 1687)), 3, 3, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0039 : BasePool := (.leaf ⟨((1289, 610, 6398), (6098,
    1945,
    -1414), (-2030, 6230, -185)), 3, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0040 : BasePool := (.node gPool5p36_pool36_part_0038
    gPool5p36_pool36_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0041 : BasePool := (.leaf ⟨((1447, 2570, 5854), (-6250,
    -695, 1850), (1346, -5990, 2297)), 3, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0042 : BasePool := (.leaf ⟨((2935, -1630, -5630), (5234,
    -2105, 3338), (-2638, -5990, 359)), 3, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0043 : BasePool := (.node gPool5p36_pool36_part_0041
    gPool5p36_pool36_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0044 : BasePool := (.node gPool5p36_pool36_part_0040
    gPool5p36_pool36_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0045 : BasePool := (.node gPool5p36_pool36_part_0037
    gPool5p36_pool36_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0046 : BasePool := (.leaf ⟨((2263, 470, -6134), (-5770,
    -2105, -2290), (-2134, 6190, -313)),
    3, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0047 : BasePool := (.leaf ⟨((1721, -6278, 770), (6070,
    1415,
    -2030), (1778, 1246, 6185)), 3, 4, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0048 : BasePool := (.node gPool5p36_pool36_part_0046
    gPool5p36_pool36_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0049 : BasePool := (.leaf ⟨((5959, -2662, 610), (-2710,
    -5945, 530), (338, -734, -6505)), 3, 4, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0050 : BasePool := (.leaf ⟨((-985, -2270, -6070), (-4178,
    -4471, 2350), (-4954, 4222, -775)), 3, 4, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0051 : BasePool := (.node gPool5p36_pool36_part_0049
    gPool5p36_pool36_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0052 : BasePool := (.node gPool5p36_pool36_part_0048
    gPool5p36_pool36_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0053 : BasePool := (.leaf ⟨((2263, 4766, -3890), (-2434,
    -3113, -5230), (-5650, 3250, 695)),
    3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0054 : BasePool := (.leaf ⟨((503, 3946, 5210), (-3754,
    -4103, 3470), (5350, -3250, 1945)), 3, 4,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0055 : BasePool := (.node gPool5p36_pool36_part_0053
    gPool5p36_pool36_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0056 : BasePool := (.leaf ⟨((-4585, 1030, -4570), (3958,
    -2569, -4550), (-2506, -5942, 1175)), 3,
    4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0057 : BasePool := (.leaf ⟨((-839, -5698, 3130), (-4690,
    -1655, -4270), (4502, -2786, -3865)), 3, 4,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0058 : BasePool := (.node gPool5p36_pool36_part_0056
    gPool5p36_pool36_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0059 : BasePool := (.node gPool5p36_pool36_part_0055
    gPool5p36_pool36_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0060 : BasePool := (.node gPool5p36_pool36_part_0052
    gPool5p36_pool36_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0061 : BasePool := (.node gPool5p36_pool36_part_0045
    gPool5p36_pool36_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0062 : BasePool := (.node gPool5p36_pool36_part_0030
    gPool5p36_pool36_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0063 : BasePool := (.leaf ⟨((-4825, 4150, -1570), (-2858,
    -4681,
    -3590), (-3394, -1958, 5255)), 3, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0064 : BasePool := (.leaf ⟨((-5993, 1274, -2330), (2374,
    -7,
    -6110),
    (-1190, -6430, -455)), 3, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0065 : BasePool := (.node gPool5p36_pool36_part_0063
    gPool5p36_pool36_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0066 : BasePool := (.leaf ⟨((-5095, -1238, -3934),
    (-3590,
    4409,
    3262), (2030, 4690, -4105)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0067 : BasePool := (.leaf ⟨((-4345, 4642, -1594), (-1790,
    -3481,
    -5258), (-4570, -3050, 3575)), 3, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0068 : BasePool := (.node gPool5p36_pool36_part_0066
    gPool5p36_pool36_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0069 : BasePool := (.node gPool5p36_pool36_part_0065
    gPool5p36_pool36_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0070 : BasePool := (.leaf ⟨((-4585, -3038, 3566),
    (370, -5209, -3962), (4670, -2570, 3815)), 3, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0071 : BasePool := (.leaf ⟨((-3305, -3670, -4310), (1850,
    -5417, 3194), (-5350, 394, 3767)), 3, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0072 : BasePool := (.node gPool5p36_pool36_part_0070
    gPool5p36_pool36_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0073 : BasePool := (.leaf ⟨((-3095, -310, 5770),
    (-4870, -3383, -2794), (3110, -5606, 1367)), 3, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0074 : BasePool := (.leaf ⟨((455, 4810, 4430), (5530,
    2087, -2834), (-3490, 3934, -3913)), 3, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0075 : BasePool := (.node gPool5p36_pool36_part_0073
    gPool5p36_pool36_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0076 : BasePool := (.node gPool5p36_pool36_part_0072
    gPool5p36_pool36_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0077 : BasePool := (.node gPool5p36_pool36_part_0069
    gPool5p36_pool36_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0078 : BasePool := (.leaf ⟨((6055,
    -2290, 1030), (2450, 5977, -1114), (-550, 1414, 6377)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0079 : BasePool := (.leaf ⟨((1225, 5354,
    -3578), (3430, -3625, -4250), (-5450, -1078, -3479)), 3, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0080 : BasePool := (.node gPool5p36_pool36_part_0078
    gPool5p36_pool36_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0081 : BasePool := (.leaf ⟨((215,
    4906, -4342), (-1030, -4265, -4870), (-6470, 842, 631)), 3, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0082 : BasePool := (.leaf ⟨((1625, 6298,
    -814), (3050, -1511, -5602), (-5570, 1010, -3305)), 3, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0083 : BasePool := (.node gPool5p36_pool36_part_0081
    gPool5p36_pool36_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0084 : BasePool := (.node gPool5p36_pool36_part_0080
    gPool5p36_pool36_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0085 : BasePool := (.leaf ⟨((985, 1826, -6218), (370,
    -6295,
    -1790), (-6470, -82, -1049)), 3, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0086 : BasePool := (.leaf ⟨((5495,
    -1070, 3410), (-770, 5753, 3046), (-3490, -2954, 4697)), 3, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0087 : BasePool := (.node gPool5p36_pool36_part_0085
    gPool5p36_pool36_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0088 : BasePool := (.leaf ⟨((1175,
    3250, -5570), (6382, -1399, 530), (-926, -5518, -3415)), 4, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0089 : BasePool := (.leaf ⟨((3815, 3370,
    -4130), (-3142, -2681, -5090), (-4306, 4942, 55)), 4, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0090 : BasePool := (.node gPool5p36_pool36_part_0088
    gPool5p36_pool36_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0091 : BasePool := (.node gPool5p36_pool36_part_0087
    gPool5p36_pool36_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0092 : BasePool := (.node gPool5p36_pool36_part_0084
    gPool5p36_pool36_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0093 : BasePool := (.node gPool5p36_pool36_part_0077
    gPool5p36_pool36_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0094 : BasePool := (.leaf ⟨((-953, 446, 6470), (4846,
    -4297,
    1010), (4310, 4930, 295)), 4, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0095 : BasePool := (.leaf ⟨((-695, 3890, -5230), (-1538,
    -5209, -3670), (-6334, 838, 1465)), 4, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0096 : BasePool := (.node gPool5p36_pool36_part_0094
    gPool5p36_pool36_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0097 : BasePool := (.leaf ⟨((-601, 6382, -1370), (2830,
    -985, -5830), (-5882, -1126, -2665)), 4, 1, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0098 : BasePool := (.leaf ⟨((-937, -3866, -5210), (2966,
    -4937, 3130), (-5770, -1910, 2455)), 4, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0099 : BasePool := (.node gPool5p36_pool36_part_0097
    gPool5p36_pool36_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0100 : BasePool := (.node gPool5p36_pool36_part_0096
    gPool5p36_pool36_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0101 : BasePool := (.leaf ⟨((-6119, -1342, -1930), (2350,
    -3625, -4930), (-58, -5294,
    3865)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0102 : BasePool := (.leaf ⟨((3031, 158, 5810), (2290,
    -6055,
    -1030), (5342, 2506, -2855)),
    4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0103 : BasePool := (.node gPool5p36_pool36_part_0101
    gPool5p36_pool36_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0104 : BasePool := (.leaf ⟨((-4151, 1982, 4670), (3490,
    5495, 770), (-3682, 2974, -4535)),
    4, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0105 : BasePool := (.leaf ⟨((2359, 4862, 3710), (2050,
    -4375, 4430), (5762, -434, -3095)), 4, 1,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0106 : BasePool := (.node gPool5p36_pool36_part_0104
    gPool5p36_pool36_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0107 : BasePool := (.node gPool5p36_pool36_part_0103
    gPool5p36_pool36_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0108 : BasePool := (.node gPool5p36_pool36_part_0100
    gPool5p36_pool36_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0109 : BasePool := (.leaf ⟨((1447, -5854, 2570), (-1346,
    2297, 5990), (-6250,
    -1850, -695)), 4, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0110 : BasePool := (.leaf ⟨((887, 1966, 6190), (-4034,
    5063,
    -1030), (-5090, -3670,
    1895)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0111 : BasePool := (.node gPool5p36_pool36_part_0109
    gPool5p36_pool36_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0112 : BasePool := (.leaf ⟨((-1895, -4810, -4030),
    (-2522,
    -3271, 5090), (-5746,
    3022, -905)), 4, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0113 : BasePool := (.leaf ⟨((2519, -6050, 142), (-4958,
    -1975, 3806), (-3470, -1570,
    -5335)), 4, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0114 : BasePool := (.node gPool5p36_pool36_part_0112
    gPool5p36_pool36_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0115 : BasePool := (.node gPool5p36_pool36_part_0111
    gPool5p36_pool36_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0116 : BasePool := (.leaf ⟨((-5161, 1630, -3698), (-3998,
    -2935, 4286),
    (-590, 5630, 3305)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0117 : BasePool := (.leaf ⟨((-5447, -1450, -3346), (-70,
    6055, -2510), (3646,
    -2050, -5047)), 4, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0118 : BasePool := (.node gPool5p36_pool36_part_0116
    gPool5p36_pool36_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0119 : BasePool := (.leaf ⟨((-1673, -5830, 2486), (550,
    -2695, -5950),
    (6314, -1310, 1177)), 4, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0120 : BasePool := (.leaf ⟨((985, 2270, -6070), (-3586,
    5305, 1402), (5398,
    3110, 2039)), 4, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0121 : BasePool := (.node gPool5p36_pool36_part_0119
    gPool5p36_pool36_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0122 : BasePool := (.node gPool5p36_pool36_part_0118
    gPool5p36_pool36_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0123 : BasePool := (.node gPool5p36_pool36_part_0115
    gPool5p36_pool36_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0124 : BasePool := (.node gPool5p36_pool36_part_0108
    gPool5p36_pool36_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0125 : BasePool := (.node gPool5p36_pool36_part_0093
    gPool5p36_pool36_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0126 : BasePool := (.node gPool5p36_pool36_part_0062
    gPool5p36_pool36_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0127 : BasePool := (.leaf ⟨((4391,
    2350, -4262), (862, -6025, -2434), (-4790, 1070, -4345)), 4, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0128 : BasePool := (.leaf ⟨((-281, -1570,
    -6358), (-1342, -6215, 1594), (-6410, 1370, -55)), 4, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0129 : BasePool := (.node gPool5p36_pool36_part_0127
    gPool5p36_pool36_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0130 : BasePool := (.leaf ⟨((3767, 2170,
    4906), (790, 5705, -3130), (-5306, 2390, 3017)), 4, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0131 : BasePool := (.leaf ⟨((6025, 1430, 2150),
    (2266, -5545, -2662), (1238, 3190, -5591)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0132 : BasePool := (.node gPool5p36_pool36_part_0130
    gPool5p36_pool36_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0133 : BasePool := (.node gPool5p36_pool36_part_0129
    gPool5p36_pool36_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0134 : BasePool := (.leaf ⟨((3481,
    3050, -4642), (5258, -3575, 1594), (-1790, -4570, -4345)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0135 : BasePool := (.leaf ⟨((2537,
    -5810, 1666), (350, 1945, 6250), (-6034, -2330, 1063)), 4, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0136 : BasePool := (.node gPool5p36_pool36_part_0134
    gPool5p36_pool36_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0137 : BasePool := (.leaf ⟨((4471,
    2270, -4222), (-4178, -985, -4954), (-2350, 6070, 775)), 4, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0138 : BasePool := (.leaf ⟨((-377, -3190,
    5714), (-1430, -5545, -3190), (6386, -1430, -377)), 4, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0139 : BasePool := (.node gPool5p36_pool36_part_0137
    gPool5p36_pool36_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0140 : BasePool := (.node gPool5p36_pool36_part_0136
    gPool5p36_pool36_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0141 : BasePool := (.node gPool5p36_pool36_part_0133
    gPool5p36_pool36_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0142 : BasePool := (.leaf ⟨((-2935, 4930, -3170), (-194,
    -3625, -5458), (-5858, -2350, 1769)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0143 : BasePool := (.leaf ⟨((-3449, -790, -5518), (5482,
    695, -3526), (1010, -6470, 295)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0144 : BasePool := (.node gPool5p36_pool36_part_0142
    gPool5p36_pool36_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0145 : BasePool := (.leaf ⟨((2681, 1210, -5858), (4858,
    3305, 2906), (3490, -5530, 455)), 4, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0146 : BasePool := (.leaf ⟨((2263, 3890, 4766), (-5650,
    -695, 3250), (2434, -5230, 3113)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0147 : BasePool := (.node gPool5p36_pool36_part_0145
    gPool5p36_pool36_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0148 : BasePool := (.node gPool5p36_pool36_part_0144
    gPool5p36_pool36_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0149 : BasePool := (.leaf ⟨((5929, -1870, 2078), (-1922,
    -6265, -154), (2030, -470, -6215)), 4, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0150 : BasePool := (.leaf ⟨((1927, 4010, 4814), (-4570,
    4345, -1790), (-4286, -2830, 4073)), 4, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0151 : BasePool := (.node gPool5p36_pool36_part_0149
    gPool5p36_pool36_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0152 : BasePool := (.leaf ⟨((-1927, -1850, 5986), (2570,
    -5945, -1010), (5714, 2050, 2473)), 4, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0153 : BasePool := (.leaf ⟨((407, -4130, 5074), (4130,
    4105,
    3010), (-5074, 3010, 2857)), 4, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0154 : BasePool := (.node gPool5p36_pool36_part_0152
    gPool5p36_pool36_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0155 : BasePool := (.node gPool5p36_pool36_part_0151
    gPool5p36_pool36_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0156 : BasePool := (.node gPool5p36_pool36_part_0148
    gPool5p36_pool36_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0157 : BasePool := (.node gPool5p36_pool36_part_0141
    gPool5p36_pool36_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0158 : BasePool := (.leaf ⟨((-2935, -3170, 4930), (5858,
    -1769, 2350), (194, 5458,
    3625)), 4, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0159 : BasePool := (.leaf ⟨((2263, -2434, -5650), (4766,
    -3113, 3250), (-3890, -5230, 695)),
    4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0160 : BasePool := (.node gPool5p36_pool36_part_0158
    gPool5p36_pool36_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0161 : BasePool := (.leaf ⟨((2137, 1034, 6110), (-1034,
    -6313, 1430), (6110, -1430, -1895)),
    4, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0162 : BasePool := (.leaf ⟨((1063, -6034, 2330), (1666,
    2537, 5810), (-6250, -350, 1945)), 4, 4,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0163 : BasePool := (.node gPool5p36_pool36_part_0161
    gPool5p36_pool36_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0164 : BasePool := (.node gPool5p36_pool36_part_0160
    gPool5p36_pool36_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0165 : BasePool := (.leaf ⟨((3143, -4274, 3850), (5074,
    -7,
    -4150), (2710, 4970, 3305)),
    4, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0166 : BasePool := (.leaf ⟨((455, -1190, 6430), (6518,
    601,
    -350), (-526, 6418, 1225)), 4, 4, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0167 : BasePool := (.node gPool5p36_pool36_part_0165
    gPool5p36_pool36_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0168 : BasePool := (.leaf ⟨((215, 1030, -6470), (-5542,
    3481, 370), (3494, 5458, 985)), 4, 4, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0169 : BasePool := (.leaf ⟨((-2345, 5330, -3010), (-6110,
    -2233, 806), (-370, 3094, 5767)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0170 : BasePool := (.node gPool5p36_pool36_part_0168
    gPool5p36_pool36_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0171 : BasePool := (.node gPool5p36_pool36_part_0167
    gPool5p36_pool36_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0172 : BasePool := (.node gPool5p36_pool36_part_0164
    gPool5p36_pool36_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0173 : BasePool := (.leaf ⟨((1975, 3806, 4958), (1570,
    -5335, 3470), (6050, 142, -2519)), 4,
    5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0174 : BasePool := (.leaf ⟨((-3305, -1210, -5530),
    (-4150,
    4873, 1414), (3850, 4214, -3223)), 4, 5, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0175 : BasePool := (.node gPool5p36_pool36_part_0173
    gPool5p36_pool36_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0176 : BasePool := (.leaf ⟨((55, 1370, 6410), (6550, 233,
    -106), (-250, 6406, -1367)), 4, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0177 : BasePool := (.leaf ⟨((455, -4430, 4810), (3490,
    -3913, -3934), (5530, 2834, 2087)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0178 : BasePool := (.node gPool5p36_pool36_part_0176
    gPool5p36_pool36_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0179 : BasePool := (.node gPool5p36_pool36_part_0175
    gPool5p36_pool36_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0180 : BasePool := (.leaf ⟨((1175, 898, -6386), (3250,
    -5689, -202), (-5570, -3130, -1465)), 4, 5,
    15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0181 : BasePool := (.leaf ⟨((-905, -3022, -5746), (5090,
    3271, -2522), (4030, -4810, 1895)), 4, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0182 : BasePool := (.node gPool5p36_pool36_part_0180
    gPool5p36_pool36_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0183 : BasePool := (.leaf ⟨((2345, 2458, -5606), (-5110,
    -2519, -3242), (-3370, 5530, 1015)), 4, 5,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0184 : BasePool := (.leaf ⟨((-1015, -3242, -5606), (5530,
    2519, -2458), (3370, -5110, 2345)), 4, 5, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0185 : BasePool := (.node gPool5p36_pool36_part_0183
    gPool5p36_pool36_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0186 : BasePool := (.node gPool5p36_pool36_part_0182
    gPool5p36_pool36_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0187 : BasePool := (.node gPool5p36_pool36_part_0179
    gPool5p36_pool36_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0188 : BasePool := (.node gPool5p36_pool36_part_0172
    gPool5p36_pool36_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0189 : BasePool := (.node gPool5p36_pool36_part_0157
    gPool5p36_pool36_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0190 : BasePool := (.leaf ⟨((-6055, -1214, -2198),
    (-1630,
    6265,
    1030), (1910, 1498, -6089)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0191 : BasePool := (.leaf ⟨((3065, -5546, 1678), (-5770,
    -3095, 310),
    (530, -1622, -6329)), 4, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0192 : BasePool := (.node gPool5p36_pool36_part_0190
    gPool5p36_pool36_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0193 : BasePool := (.leaf ⟨((1655, -1190, -6230), (6230,
    1513, 1366),
    (1190, -6266, 1513)), 4, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0194 : BasePool := (.leaf ⟨((-4985, 3302, -2686), (-1370,
    -5161, -3802),
    (-4030, -2330, 4615)), 4, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0195 : BasePool := (.node gPool5p36_pool36_part_0193
    gPool5p36_pool36_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0196 : BasePool := (.node gPool5p36_pool36_part_0192
    gPool5p36_pool36_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0197 : BasePool := (.leaf ⟨((-5815, 2554, -1622), (-1930,
    -425, 6250), (2330, 6022, 1129)), 4, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0198 : BasePool := (.leaf ⟨((1175, -5942, 2506), (4550,
    2569,
    3958), (-4570, 1030, 4585)), 4, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0199 : BasePool := (.node gPool5p36_pool36_part_0197
    gPool5p36_pool36_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0200 : BasePool := (.leaf ⟨((-905, 6278, -1654), (-6410,
    -1129, -778), (-1030, 1510, 6295)), 4, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0201 : BasePool := (.leaf ⟨((2855, -5342, 2506), (-5810,
    -3031, 158), (1030, -2290, -6055)), 4, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0202 : BasePool := (.node gPool5p36_pool36_part_0200
    gPool5p36_pool36_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0203 : BasePool := (.node gPool5p36_pool36_part_0199
    gPool5p36_pool36_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0204 : BasePool := (.node gPool5p36_pool36_part_0196
    gPool5p36_pool36_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0205 : BasePool := (.leaf ⟨((55, 6218,
    -2074), (-3110, -1801, -5482), (-5770, 1030, 2935)), 4, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0206 : BasePool := (.leaf ⟨((-2755, 2660,
    5320), (-2660, -5795, 1520), (5320, -1520, 3515)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0207 : BasePool := (.node gPool5p36_pool36_part_0205
    gPool5p36_pool36_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0208 : BasePool := (.leaf ⟨((-299, -460,
    -6532), (-5980, -2645, 460), (-2668, 5980, -299)), 4, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0209 : BasePool := (.leaf ⟨((2755, -1064,
    -5852), (5320, 3325, 1900), (2660, -5548, 2261)), 1, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0210 : BasePool := (.node gPool5p36_pool36_part_0208
    gPool5p36_pool36_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0211 : BasePool := (.node gPool5p36_pool36_part_0207
    gPool5p36_pool36_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0212 : BasePool := (.leaf ⟨((475,
    -3800, 5320), (6232, -1349, -1520), (1976, 5168, 3515)), 1, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0213 : BasePool := (.leaf ⟨((2755, 1064,
    5852), (-5320, 3325, 1900), (-2660, -5548, 2261)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0214 : BasePool := (.node gPool5p36_pool36_part_0212
    gPool5p36_pool36_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0215 : BasePool := (.leaf ⟨((475, 152,
    6536), (-3800, 5339, 152), (-5320, -3800, 475)), 4, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0216 : BasePool := (.leaf ⟨((2645, 5060, 3220),
    (-3956, 4117, -3220), (-4508, -644, 4715)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0217 : BasePool := (.node gPool5p36_pool36_part_0215
    gPool5p36_pool36_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0218 : BasePool := (.node gPool5p36_pool36_part_0214
    gPool5p36_pool36_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0219 : BasePool := (.node gPool5p36_pool36_part_0211
    gPool5p36_pool36_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0220 : BasePool := (.node gPool5p36_pool36_part_0204
    gPool5p36_pool36_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0221 : BasePool := (.leaf ⟨((-4541, -3800, 2812), (-4712,
    3325, -3116), (380, -4180, -5035)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0222 : BasePool := (.leaf ⟨((5945, 2570, 1010), (-530,
    3415,
    -5570), (-2710, 4970, 3305)), 1, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0223 : BasePool := (.node gPool5p36_pool36_part_0221
    gPool5p36_pool36_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0224 : BasePool := (.leaf ⟨((4293, 2424, 4320), (-3960,
    -1755, 4920), (2976, -5832, 315)), 0, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0225 : BasePool := (.leaf ⟨((-195, -6300, 1800), (-5220,
    -939, -3852), (3960, -1548, -4989)), 0, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0226 : BasePool := (.node gPool5p36_pool36_part_0224
    gPool5p36_pool36_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0227 : BasePool := (.node gPool5p36_pool36_part_0223
    gPool5p36_pool36_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0228 : BasePool := (.leaf ⟨((-405, 5892, -2844), (3780,
    -2115, -4920), (-5340, -1944, -3267)), 0, 5, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0229 : BasePool := (.leaf ⟨((-2205, 5940, -1680), (-5460,
    -2709, -2412), (-2880, 588, 5859)), 0, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0230 : BasePool := (.node gPool5p36_pool36_part_0228
    gPool5p36_pool36_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0231 : BasePool := (.leaf ⟨((5705, 2510, 2030), (-2390,
    6055, -770), (-2170, -70, 6185)), 1, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0232 : BasePool := (.leaf ⟨((3625, -4250, 3430), (4930,
    775,
    -4250), (2350, 4930, 3625)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0233 : BasePool := (.node gPool5p36_pool36_part_0231
    gPool5p36_pool36_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0234 : BasePool := (.node gPool5p36_pool36_part_0230
    gPool5p36_pool36_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0235 : BasePool := (.node gPool5p36_pool36_part_0227
    gPool5p36_pool36_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0236 : BasePool := (.leaf ⟨((-2695, 5090, 3130), (-2890,
    1895, -5570), (-5230, -3670,
    1465)), 2, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0237 : BasePool := (.leaf ⟨((-1895, -6190, 1030), (-5990,
    2105, 1630), (-1870, -470,
    -6265)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0238 : BasePool := (.node gPool5p36_pool36_part_0236
    gPool5p36_pool36_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0239 : BasePool := (.leaf ⟨((6055, 2450, 550), (550,
    -2695,
    5950), (2450, -5450,
    -2695)), 3, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0240 : BasePool := (.leaf ⟨((3655, -2170, -4990), (1570,
    -5335, 3470), (-5210, -3130,
    -2455)), 4, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0241 : BasePool := (.node gPool5p36_pool36_part_0239
    gPool5p36_pool36_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0242 : BasePool := (.node gPool5p36_pool36_part_0238
    gPool5p36_pool36_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0243 : BasePool := (.leaf ⟨((-55, -2750, 5950), (250,
    5945,
    2750), (-6550,
    250, 55)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0244 : BasePool := (.leaf ⟨((-357, -4176, -5040), (5040,
    3045, -2880), (4176, -4032,
    3045)), 0, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0245 : BasePool := (.node gPool5p36_pool36_part_0243
    gPool5p36_pool36_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0246 : BasePool := (.leaf ⟨((4515, -2880, -3780), (4176,
    4893, 1260), (2268, -3276,
    5205)), 0, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0247 : BasePool := (.leaf ⟨((1125, 4320, -4800), (-6432,
    315, -1224), (-576, 4920, 4293)),
    0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0248 : BasePool := (.node gPool5p36_pool36_part_0246
    gPool5p36_pool36_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0249 : BasePool := (.node gPool5p36_pool36_part_0245
    gPool5p36_pool36_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0250 : BasePool := (.node gPool5p36_pool36_part_0242
    gPool5p36_pool36_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0251 : BasePool := (.node gPool5p36_pool36_part_0235
    gPool5p36_pool36_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0252 : BasePool := (.node gPool5p36_pool36_part_0220
    gPool5p36_pool36_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0253 : BasePool := (.node gPool5p36_pool36_part_0189
    gPool5p36_pool36_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0254 : BasePool := (.node gPool5p36_pool36_part_0126
    gPool5p36_pool36_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0255 : BasePool := (.leaf ⟨((981, 2700,
    5892), (-5460, 3555, -720), (-3492, -4800, 2781)), 0, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0256 : BasePool := (.leaf ⟨((-765, -1080,
    6420), (1896, 6147, 1260), (-6228, 2004, -405)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0257 : BasePool := (.node gPool5p36_pool36_part_0255
    gPool5p36_pool36_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0258 : BasePool := (.leaf ⟨((4293, -2424,
    -4320), (3960, -1755, 4920), (-2976, -5832, 315)), 0, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0259 : BasePool := (.leaf ⟨((3095, -3710,
    -4430), (3110, 5305, -2270), (4870, -1030, 4265)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0260 : BasePool := (.node gPool5p36_pool36_part_0258
    gPool5p36_pool36_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0261 : BasePool := (.node gPool5p36_pool36_part_0257
    gPool5p36_pool36_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0262 : BasePool := (.leaf ⟨((4515, -1980, -4320), (36,
    5973,
    -2700), (4752, 1836, 4125)), 0, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0263 : BasePool := (.leaf ⟨((3051,
    2268, 5340), (2532, -5949, 1080), (5220, 1560, -3645)), 0, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0264 : BasePool := (.node gPool5p36_pool36_part_0262
    gPool5p36_pool36_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0265 : BasePool := (.leaf ⟨((-2781, 2592, -5340), (-3408,
    4131, 3780), (4860, 4380, -405)), 0, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0266 : BasePool := (.leaf ⟨((3267, 5340, -1944), (-2844,
    -405, -5892), (-4920, 3780, 2115)), 0, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0267 : BasePool := (.node gPool5p36_pool36_part_0265
    gPool5p36_pool36_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0268 : BasePool := (.node gPool5p36_pool36_part_0264
    gPool5p36_pool36_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0269 : BasePool := (.node gPool5p36_pool36_part_0261
    gPool5p36_pool36_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0270 : BasePool := (.leaf ⟨((1923, 3240, 5364), (6264,
    -1155, -1548), (180, 5580, -3435)), 0, 2,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0271 : BasePool := (.leaf ⟨((-453, -3096, -5760), (6120,
    -2235, 720), (-2304, -5328, 3045)), 0, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0272 : BasePool := (.node gPool5p36_pool36_part_0270
    gPool5p36_pool36_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0273 : BasePool := (.leaf ⟨((-4029, -3528, -3780), (3528,
    -5379, 1260), (-3780, -1260, 5205)), 0, 4,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0274 : BasePool := (.leaf ⟨((-2667, 756, 5940), (-5940,
    -1155, -2520), (756, -6408, 1155)), 0, 4, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0275 : BasePool := (.node gPool5p36_pool36_part_0273
    gPool5p36_pool36_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0276 : BasePool := (.node gPool5p36_pool36_part_0272
    gPool5p36_pool36_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0277 : BasePool := (.leaf ⟨((3051, -2268, -5340), (-2532,
    -5949, 1080), (-5220, 1560,
    -3645)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0278 : BasePool := (.leaf ⟨((3555, 2220, -5040), (2700,
    -5931, -708), (-4800, -1692,
    -4131)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0279 : BasePool := (.node gPool5p36_pool36_part_0277
    gPool5p36_pool36_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0280 : BasePool := (.leaf ⟨((3555, 4800, 2700), (5040,
    -4131, 708), (2220, 1692,
    -5931)), 0, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0281 : BasePool := (.leaf ⟨((3045, -720, 5760), (-720,
    -6501, -432), (5760, -432, -3099)),
    0, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0282 : BasePool := (.node gPool5p36_pool36_part_0280
    gPool5p36_pool36_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0283 : BasePool := (.node gPool5p36_pool36_part_0279
    gPool5p36_pool36_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0284 : BasePool := (.node gPool5p36_pool36_part_0276
    gPool5p36_pool36_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0285 : BasePool := (.node gPool5p36_pool36_part_0269
    gPool5p36_pool36_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0286 : BasePool := (.leaf ⟨((-1289, 5110, 3898), (-1498,
    -4105,
    4886), (6250, 70, 1975)), 1, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0287 : BasePool := (.leaf ⟨((-4457, -3470, -3326), (2290,
    2455, -5630),
    (4226, -4990, -457)), 1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0288 : BasePool := (.node gPool5p36_pool36_part_0286
    gPool5p36_pool36_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0289 : BasePool := (.leaf ⟨((3767, -2170, -4906), (-790,
    5705,
    -3130), (5306, 2390, 3017)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0290 : BasePool := (.leaf ⟨((2855, -1030, 5810), (-2506,
    -6055, 158),
    (5342, -2290, -3031)), 1, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0291 : BasePool := (.node gPool5p36_pool36_part_0289
    gPool5p36_pool36_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0292 : BasePool := (.node gPool5p36_pool36_part_0288
    gPool5p36_pool36_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0293 : BasePool := (.leaf ⟨((3047, 1310, 5654), (4670,
    -4345, -1510), (3446, 4730, -2953)), 1, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0294 : BasePool := (.leaf ⟨((295, -4310, 4930), (842,
    4919,
    4250), (-6494, 442, 775)), 1, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0295 : BasePool := (.node gPool5p36_pool36_part_0293
    gPool5p36_pool36_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0296 : BasePool := (.leaf ⟨((-2665, 1370, -5830), (-5882,
    601,
    2830), (1126, 6382, 985)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0297 : BasePool := (.leaf ⟨((5545, 3190, -1430), (-1430,
    -377, -6386),
    (-3190, 5714, 377)), 1, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0298 : BasePool := (.node gPool5p36_pool36_part_0296
    gPool5p36_pool36_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0299 : BasePool := (.node gPool5p36_pool36_part_0295
    gPool5p36_pool36_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0300 : BasePool := (.node gPool5p36_pool36_part_0292
    gPool5p36_pool36_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0301 : BasePool := (.leaf ⟨((-5465, -818, 3526),
    (3470, -3001, 4682), (1030, 5770, 2935)), 1, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0302 : BasePool := (.leaf ⟨((3065, 5546, -1678), (5770,
    -3095, 310), (-530, -1622, -6329)), 1, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0303 : BasePool := (.node gPool5p36_pool36_part_0301
    gPool5p36_pool36_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0304 : BasePool := (.leaf ⟨((5465, 3470, 1030), (818,
    -3001, 5770), (3526, -4682, -2935)), 2, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0305 : BasePool := (.leaf ⟨((5209, -3038, 2570), (-370,
    -4585,
    -4670), (3962, 3566, -3815)), 2, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0306 : BasePool := (.node gPool5p36_pool36_part_0304
    gPool5p36_pool36_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0307 : BasePool := (.node gPool5p36_pool36_part_0303
    gPool5p36_pool36_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0308 : BasePool := (.leaf ⟨((-4073, -4514, 2450),
    (686, -3577, -5450), (5090, -3130, 2695)), 2, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0309 : BasePool := (.leaf ⟨((-3865, -4930, 1930),
    (-1538, -1241, -6250), (5066, -4138, -425)), 2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0310 : BasePool := (.node gPool5p36_pool36_part_0308
    gPool5p36_pool36_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0311 : BasePool := (.leaf ⟨((-6055, 1214,
    -2198), (1630, 6265, -1030), (1910, -1498, -6089)), 2, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0312 : BasePool := (.leaf ⟨((55, 6358, -1594),
    (-6410, -281, -1342), (-1370, 1570, 6215)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0313 : BasePool := (.node gPool5p36_pool36_part_0311
    gPool5p36_pool36_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0314 : BasePool := (.node gPool5p36_pool36_part_0310
    gPool5p36_pool36_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0315 : BasePool := (.node gPool5p36_pool36_part_0307
    gPool5p36_pool36_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0316 : BasePool := (.node gPool5p36_pool36_part_0300
    gPool5p36_pool36_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0317 : BasePool := (.node gPool5p36_pool36_part_0285
    gPool5p36_pool36_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0318 : BasePool := (.leaf ⟨((4103, -146, -5110), (146,
    6553,
    -70), (5110, -70, 4105)), 3, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0319 : BasePool := (.leaf ⟨((1927, 4286, 4570), (-4814,
    4073, -1790), (-4010, -2830, 4345)), 3, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0320 : BasePool := (.node gPool5p36_pool36_part_0318
    gPool5p36_pool36_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0321 : BasePool := (.leaf ⟨((5335, -142, -3806), (-3470,
    2519, -4958), (1570, 6050, 1975)), 3, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0322 : BasePool := (.leaf ⟨((-5255, 3866, -638), (1930,
    1625, -6050), (-3410, -5038, -2441)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0323 : BasePool := (.node gPool5p36_pool36_part_0321
    gPool5p36_pool36_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0324 : BasePool := (.node gPool5p36_pool36_part_0320
    gPool5p36_pool36_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0325 : BasePool := (.leaf ⟨((5335, 1430, 3530), (-2522,
    5879, 1430), (-2854, -2522, 5335)), 4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0326 : BasePool := (.leaf ⟨((2951, -2282, -5390), (-5530,
    -3065, -1730), (-1918, 5326, -3305)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0327 : BasePool := (.node gPool5p36_pool36_part_0325
    gPool5p36_pool36_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0328 : BasePool := (.leaf ⟨((-3143, -5074, -2710), (4274,
    7,
    -4970), (3850, -4150, 3305)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0329 : BasePool := (.leaf ⟨((3625, -2350, -4930), (5458,
    1769, 3170), (194, -5858, 2935)), 4, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0330 : BasePool := (.node gPool5p36_pool36_part_0328
    gPool5p36_pool36_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0331 : BasePool := (.node gPool5p36_pool36_part_0327
    gPool5p36_pool36_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0332 : BasePool := (.node gPool5p36_pool36_part_0324
    gPool5p36_pool36_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0333 : BasePool := (.leaf ⟨((3767, -3194, -4310), (394,
    5417, -3670), (5350, 1850, 3305)),
    4, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0334 : BasePool := (.leaf ⟨((887, -5090, -4034), (6190,
    1895, -1030), (1966, -3670, 5063)), 4, 2,
    5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0335 : BasePool := (.node gPool5p36_pool36_part_0333
    gPool5p36_pool36_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0336 : BasePool := (.leaf ⟨((-1289, -610, 6398), (-6098,
    -1945, -1414), (2030, -6230, -185)), 4,
    2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0337 : BasePool := (.leaf ⟨((-1337, -1030, -6334), (3850,
    -5305, 50), (-5134, -3710, 1687)), 4, 3, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0338 : BasePool := (.node gPool5p36_pool36_part_0336
    gPool5p36_pool36_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0339 : BasePool := (.node gPool5p36_pool36_part_0335
    gPool5p36_pool36_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0340 : BasePool := (.leaf ⟨((-3049, 490, 5782), (-5782,
    295,
    -3074), (-490, -6530, 295)), 4,
    3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0341 : BasePool := (.leaf ⟨((-475, 3800, -5320), (-5320,
    -3325, -1900), (-3800, 4180, 3325)), 1, 0,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0342 : BasePool := (.node gPool5p36_pool36_part_0340
    gPool5p36_pool36_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0343 : BasePool := (.leaf ⟨((-3705, -5130, -1710),
    (-3078,
    3705, -4446), (4446, -1710, -4503)), 0,
    3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0344 : BasePool := (.leaf ⟨((-2455, 4670, -3890), (1030,
    -3815, -5230), (-5990, -2570, 695)), 2, 0, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0345 : BasePool := (.node gPool5p36_pool36_part_0343
    gPool5p36_pool36_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0346 : BasePool := (.node gPool5p36_pool36_part_0342
    gPool5p36_pool36_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0347 : BasePool := (.node gPool5p36_pool36_part_0339
    gPool5p36_pool36_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0348 : BasePool := (.node gPool5p36_pool36_part_0332
    gPool5p36_pool36_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0349 : BasePool := (.leaf ⟨((2935, 3670, 4570), (2042,
    -5431, 3050), (5494,
    58, -3575)), 1, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0350 : BasePool := (.leaf ⟨((-1975, 6050, -1570), (-5042,
    -569, 4150), (3694, 2458,
    4825)), 1, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0351 : BasePool := (.node gPool5p36_pool36_part_0349
    gPool5p36_pool36_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0352 : BasePool := (.leaf ⟨((-4265, 4870, -1030), (-842,
    631, 6470), (4906, 4342,
    215)), 2, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0353 : BasePool := (.leaf ⟨((425, 2554, -6022), (-1930,
    5815, 2330), (6250, 1622, 1129)),
    3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0354 : BasePool := (.node gPool5p36_pool36_part_0352
    gPool5p36_pool36_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0355 : BasePool := (.node gPool5p36_pool36_part_0351
    gPool5p36_pool36_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0356 : BasePool := (.leaf ⟨((-1955, 3680, -5060), (5888,
    2875, -184), (2116, -4600,
    -4163)), 3, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0357 : BasePool := (.leaf ⟨((5035, 4180, -380), (-3572,
    4579, 3040), (2204, -2128, 5795)),
    1, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0358 : BasePool := (.node gPool5p36_pool36_part_0356
    gPool5p36_pool36_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0359 : BasePool := (.leaf ⟨((3197, -4600, 3404), (5704,
    2875, -1472), (-460, 3680, 5405)),
    1, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0360 : BasePool := (.leaf ⟨((-2875, -4600, -3680), (184,
    -4163, 5060), (-5888, 2116, 1955)), 2, 1,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0361 : BasePool := (.node gPool5p36_pool36_part_0359
    gPool5p36_pool36_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0362 : BasePool := (.node gPool5p36_pool36_part_0358
    gPool5p36_pool36_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0363 : BasePool := (.node gPool5p36_pool36_part_0355
    gPool5p36_pool36_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0364 : BasePool := (.leaf ⟨((5035, 4180, 380), (3116,
    -3325,
    -4712), (-2812, 3800,
    -4541)), 2, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0365 : BasePool := (.leaf ⟨((-695, 5230, -3890), (-2570,
    -3815, -4670), (-5990, 1030,
    2455)), 1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0366 : BasePool := (.node gPool5p36_pool36_part_0364
    gPool5p36_pool36_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0367 : BasePool := (.leaf ⟨((-387, -216, 6540), (600,
    -6525,
    -180), (6516, 588,
    405)), 0, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0368 : BasePool := (.leaf ⟨((4131, 1692, 4800), (708,
    5931,
    -2700), (-5040, 2220, 3555)), 0,
    4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0369 : BasePool := (.node gPool5p36_pool36_part_0367
    gPool5p36_pool36_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0370 : BasePool := (.node gPool5p36_pool36_part_0366
    gPool5p36_pool36_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0371 : BasePool := (.leaf ⟨((-5465, 3470, 1030), (2330,
    1945, 5810), (2770, 5210,
    -2855)), 3, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0372 : BasePool := (.leaf ⟨((6165, 2220, -180), (2196,
    -6147, -600), (-372, 504, -6525)),
    0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0373 : BasePool := (.node gPool5p36_pool36_part_0371
    gPool5p36_pool36_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0374 : BasePool := (.leaf ⟨((-2853, -504, -5880), (5880,
    315, -2880), (504, -6528, 315)),
    0, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0375 : BasePool := (.leaf ⟨((-195, -6300, 1800), (2340,
    -1749, -5868), (6120, 468, 2301)), 0, 6, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0376 : BasePool := (.node gPool5p36_pool36_part_0374
    gPool5p36_pool36_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0377 : BasePool := (.node gPool5p36_pool36_part_0373
    gPool5p36_pool36_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0378 : BasePool := (.node gPool5p36_pool36_part_0370
    gPool5p36_pool36_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0379 : BasePool := (.node gPool5p36_pool36_part_0363
    gPool5p36_pool36_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0380 : BasePool := (.node gPool5p36_pool36_part_0348
    gPool5p36_pool36_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0381 : BasePool := (.node gPool5p36_pool36_part_0317
    gPool5p36_pool36_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0382 : BasePool := (.leaf ⟨((3367, -5390, 1606), (-2750,
    55,
    5950), (-4906, -3730, -2233)), 1, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0383 : BasePool := (.leaf ⟨((-2057, -3374, 5230), (-1826,
    5593,
    2890), (-5950, -550, -2695)), 1, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0384 : BasePool := (.node gPool5p36_pool36_part_0382
    gPool5p36_pool36_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0385 : BasePool := (.leaf ⟨((-185, 4270, 4970), (-2114,
    -4745, 3998), (6202, -1490, 1511)), 2, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0386 : BasePool := (.leaf ⟨((4151, 4970, 1018), (-2918,
    3415,
    -4774), (-4150, 2570, 4375)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0387 : BasePool := (.node gPool5p36_pool36_part_0385
    gPool5p36_pool36_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0388 : BasePool := (.node gPool5p36_pool36_part_0384
    gPool5p36_pool36_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0389 : BasePool := (.leaf ⟨((-4889, -770, 4298),
    (-2702, -4535, -3886), (3430, -4670, 3065)), 2, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0390 : BasePool := (.leaf ⟨((3815, -5278, -746),
    (-5230, -3529, -1778), (1030, 1630, -6265)), 2, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0391 : BasePool := (.node gPool5p36_pool36_part_0389
    gPool5p36_pool36_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0392 : BasePool := (.leaf ⟨((-3751, 5182,
    1430), (-3250, -3575, 4430), (4282, 1826, 4615)), 3, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0393 : BasePool := (.leaf ⟨((3095, 310, -5770),
    (1622, -6329, 530), (-5546, -1678, -3065)), 3, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0394 : BasePool := (.node gPool5p36_pool36_part_0392
    gPool5p36_pool36_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0395 : BasePool := (.node gPool5p36_pool36_part_0391
    gPool5p36_pool36_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0396 : BasePool := (.node gPool5p36_pool36_part_0388
    gPool5p36_pool36_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0397 : BasePool := (.leaf ⟨((6215, -2030, 470), (2078,
    5929,
    -1870), (154, 1922, 6265)), 3, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0398 : BasePool := (.leaf ⟨((-5335,
    -1430, 3530), (-3446, -775, -5522), (1622, -6350, -121)), 3, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0399 : BasePool := (.node gPool5p36_pool36_part_0397
    gPool5p36_pool36_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0400 : BasePool := (.leaf ⟨((2345, -5330, -3010), (-2066,
    2345, -5762), (5762, 3010, -841)), 3, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0401 : BasePool := (.leaf ⟨((5735, -170, 3170), (-2186,
    4535, 4198), (-2302, -4730, 3911)), 3, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0402 : BasePool := (.node gPool5p36_pool36_part_0400
    gPool5p36_pool36_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0403 : BasePool := (.node gPool5p36_pool36_part_0399
    gPool5p36_pool36_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0404 : BasePool := (.leaf ⟨((-3865, 4270, -3130), (-2786,
    1655, 5698), (4502, 4690, 839)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0405 : BasePool := (.leaf ⟨((2205, -1680, -5940), (-2640,
    5445, -2520), (5580, 3240, 1155)), 0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0406 : BasePool := (.node gPool5p36_pool36_part_0404
    gPool5p36_pool36_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0407 : BasePool := (.leaf ⟨((55, 6410, -1370), (-5090,
    905,
    4030), (4130, 1030, 4985)), 3, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0408 : BasePool := (.leaf ⟨((-3045, 720, 5760), (5328,
    -2235, 3096), (2304, 6120, 453)), 0, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0409 : BasePool := (.node gPool5p36_pool36_part_0407
    gPool5p36_pool36_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0410 : BasePool := (.node gPool5p36_pool36_part_0406
    gPool5p36_pool36_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0411 : BasePool := (.node gPool5p36_pool36_part_0403
    gPool5p36_pool36_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0412 : BasePool := (.node gPool5p36_pool36_part_0396
    gPool5p36_pool36_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0413 : BasePool := (.leaf ⟨((-3065, -530, 5770), (5794,
    -215, 3058), (-58, 6530,
    569)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0414 : BasePool := (.leaf ⟨((-2681, 3490, 4858), (-5858,
    -455, -2906), (-1210, -5530,
    3305)), 1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0415 : BasePool := (.node gPool5p36_pool36_part_0413
    gPool5p36_pool36_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0416 : BasePool := (.leaf ⟨((985, -2270, 6070), (3586,
    5305,
    1402), (-5398, 3110,
    2039)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0417 : BasePool := (.leaf ⟨((-5255, -3866, 638), (-1930,
    1625, -6050), (3410, -5038,
    -2441)), 2, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0418 : BasePool := (.node gPool5p36_pool36_part_0416
    gPool5p36_pool36_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0419 : BasePool := (.node gPool5p36_pool36_part_0415
    gPool5p36_pool36_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0420 : BasePool := (.leaf ⟨((-3113, -5230, 2434), (3250,
    695, 5650),
    (-4766, 3890, 2263)), 3, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0421 : BasePool := (.leaf ⟨((-4745, 1370, 4310), (3386,
    -3065, 4702), (2998,
    5630, 1511)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0422 : BasePool := (.node gPool5p36_pool36_part_0420
    gPool5p36_pool36_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0423 : BasePool := (.leaf ⟨((3095, -4430, -3710), (434,
    4375, -4862), (5762,
    2050, 2359)), 4, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0424 : BasePool := (.leaf ⟨((4131, -1692, -4800), (-708,
    5931, -2700), (5040, 2220,
    3555)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0425 : BasePool := (.node gPool5p36_pool36_part_0423
    gPool5p36_pool36_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0426 : BasePool := (.node gPool5p36_pool36_part_0422
    gPool5p36_pool36_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0427 : BasePool := (.node gPool5p36_pool36_part_0419
    gPool5p36_pool36_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0428 : BasePool := (.leaf ⟨((-455, 6430, -1190), (526,
    1225,
    6418), (6518, 350, -601)), 1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0429 : BasePool := (.leaf ⟨((-985, 4730, 4430), (-2966,
    3655, -4562),
    (-5762, -2690, 1591)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0430 : BasePool := (.node gPool5p36_pool36_part_0428
    gPool5p36_pool36_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0431 : BasePool := (.leaf ⟨((-985, -2830, 5830), (-6382,
    -601,
    -1370), (1126, -5882, -2665)), 2, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0432 : BasePool := (.leaf ⟨((425, -2554, 6022), (1930,
    5815,
    2330),
    (-6250, 1622, 1129)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0433 : BasePool := (.node gPool5p36_pool36_part_0431
    gPool5p36_pool36_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0434 : BasePool := (.node gPool5p36_pool36_part_0430
    gPool5p36_pool36_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0435 : BasePool := (.leaf ⟨((1511, 2170, 5998), (602,
    -6185,
    2086), (6350, 70, -1625)), 4, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0436 : BasePool := (.leaf ⟨((3367, 5390, -1606), (2750,
    55,
    5950),
    (4906, -3730, -2233)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0437 : BasePool := (.node gPool5p36_pool36_part_0435
    gPool5p36_pool36_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0438 : BasePool := (.leaf ⟨((-455, -6430, 1190), (-526,
    1225,
    6418), (-6518, 350, -601)), 4, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0439 : BasePool := (.leaf ⟨((253, -3220, -5704), (-1196,
    -5635, 3128),
    (-6440, 920, -805)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0440 : BasePool := (.node gPool5p36_pool36_part_0438
    gPool5p36_pool36_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0441 : BasePool := (.node gPool5p36_pool36_part_0437
    gPool5p36_pool36_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0442 : BasePool := (.node gPool5p36_pool36_part_0434
    gPool5p36_pool36_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0443 : BasePool := (.node gPool5p36_pool36_part_0427
    gPool5p36_pool36_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0444 : BasePool := (.node gPool5p36_pool36_part_0412
    gPool5p36_pool36_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0445 : BasePool := (.leaf ⟨((3515,
    -1520, 5320), (3344, 5605, -608), (-4408, 3040, 3781)), 4, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0446 : BasePool := (.leaf ⟨((-2695, 1310,
    -5830), (4010, -4345, -2830), (-4430, -4730, 985)), 1, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0447 : BasePool := (.node gPool5p36_pool36_part_0445
    gPool5p36_pool36_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0448 : BasePool := (.leaf ⟨((-1975, 70,
    -6250), (-6050, 1625, 1930), (1570, 6350, -425)), 3, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0449 : BasePool := (.leaf ⟨((1557, 924, 6300),
    (3780, 5085, -1680), (-5124, 4032, 675)), 0, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0450 : BasePool := (.node gPool5p36_pool36_part_0448
    gPool5p36_pool36_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0451 : BasePool := (.node gPool5p36_pool36_part_0447
    gPool5p36_pool36_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0452 : BasePool := (.leaf ⟨((503, 2954,
    -5830), (6454, 697, 910), (1030, -5810, -2855)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0453 : BasePool := (.leaf ⟨((-55, 6410, 1370),
    (6358, -281, 1570), (1594, 1342, -6215)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0454 : BasePool := (.node gPool5p36_pool36_part_0452
    gPool5p36_pool36_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0455 : BasePool := (.leaf ⟨((-2633, -4394, 4090),
    (394, -4583, -4670), (5990, -1630, 2105)), 1, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0456 : BasePool := (.leaf ⟨((-2455, 1910, -5770),
    (-5878, -2329, 1730), (-1546, 5822, 2585)), 1, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0457 : BasePool := (.node gPool5p36_pool36_part_0455
    gPool5p36_pool36_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0458 : BasePool := (.node gPool5p36_pool36_part_0454
    gPool5p36_pool36_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0459 : BasePool := (.node gPool5p36_pool36_part_0451
    gPool5p36_pool36_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0460 : BasePool := (.leaf ⟨((-4697, 4570, -146), (490,
    295,
    -6530), (-4546, -4690, -553)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0461 : BasePool := (.leaf ⟨((3689,
    470, -5398), (-1802, 6265, -686), (5110, 1870, 3655)), 1, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0462 : BasePool := (.node gPool5p36_pool36_part_0460
    gPool5p36_pool36_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0463 : BasePool := (.leaf ⟨((5879,
    -2290, 1778), (-2878, -5095, 2954), (350, -3430, -5575)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0464 : BasePool := (.leaf ⟨((-2407,
    -5110, 3326), (6070, -2345, 790), (574, 3370, 5593)), 1, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0465 : BasePool := (.node gPool5p36_pool36_part_0463
    gPool5p36_pool36_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0466 : BasePool := (.node gPool5p36_pool36_part_0462
    gPool5p36_pool36_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0467 : BasePool := (.leaf ⟨((-4361, -1802, -4550),
    (-4810,
    455, 4430), (-902, 6286, -1625)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0468 : BasePool := (.leaf ⟨((3575, 3050, -4570), (58,
    5431,
    3670), (5494, -2042, 2935)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0469 : BasePool := (.node gPool5p36_pool36_part_0467
    gPool5p36_pool36_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0470 : BasePool := (.leaf ⟨((-1799, 818, 6250), (2510,
    6055,
    -70), (-5782, 2374, -1975)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0471 : BasePool := (.leaf ⟨((2105,
    2290, -5770), (1282, 5801, 2770), (6074, -2018, 1415)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0472 : BasePool := (.node gPool5p36_pool36_part_0470
    gPool5p36_pool36_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0473 : BasePool := (.node gPool5p36_pool36_part_0469
    gPool5p36_pool36_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0474 : BasePool := (.node gPool5p36_pool36_part_0466
    gPool5p36_pool36_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0475 : BasePool := (.node gPool5p36_pool36_part_0459
    gPool5p36_pool36_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0476 : BasePool := (.leaf ⟨((905, 4510, 4670), (-3758,
    -3481, 4090), (5294, -3242, 2105)), 3, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0477 : BasePool := (.leaf ⟨((-4985, -4030, 1370), (-3922,
    3529, -3890), (1654, -3778, -5095)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0478 : BasePool := (.node gPool5p36_pool36_part_0476
    gPool5p36_pool36_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0479 : BasePool := (.leaf ⟨((3575, -3050, 4570), (-58,
    5431,
    3670), (-5494, -2042, 2935)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0480 : BasePool := (.leaf ⟨((-4937, -3250, 2834), (-4030,
    1945, -4790), (1534, -5350, -3463)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0481 : BasePool := (.node gPool5p36_pool36_part_0479
    gPool5p36_pool36_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0482 : BasePool := (.node gPool5p36_pool36_part_0478
    gPool5p36_pool36_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0483 : BasePool := (.leaf ⟨((2855, 1030, -5810), (2506,
    -6055, 158), (-5342, -2290, -3031)), 4, 2,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0484 : BasePool := (.leaf ⟨((-2935, 1030, 5770), (3526,
    5465, 818), (-4682, 3470, -3001)), 4, 2, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0485 : BasePool := (.node gPool5p36_pool36_part_0483
    gPool5p36_pool36_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0486 : BasePool := (.leaf ⟨((-1897, -554, 6250), (746,
    -6503, -350), (6230, 610, 1945)), 4, 4, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0487 : BasePool := (.leaf ⟨((-505, -6446, 1078), (-770,
    -1015, -6430), (6490, -622, -679)), 4, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0488 : BasePool := (.node gPool5p36_pool36_part_0486
    gPool5p36_pool36_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0489 : BasePool := (.node gPool5p36_pool36_part_0485
    gPool5p36_pool36_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0490 : BasePool := (.node gPool5p36_pool36_part_0482
    gPool5p36_pool36_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0491 : BasePool := (.leaf ⟨((3575, -5258, 1594), (-3050,
    -3481, -4642), (4570, 1790,
    -4345)), 4, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0492 : BasePool := (.leaf ⟨((-3325, 3800, 4180), (4712,
    4541, -380), (-3116, 2812,
    -5035)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0493 : BasePool := (.node gPool5p36_pool36_part_0491
    gPool5p36_pool36_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0494 : BasePool := (.leaf ⟨((5035, -380, 4180), (2812,
    -4541, -3800), (3116, 4712,
    -3325)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0495 : BasePool := (.leaf ⟨((1513, -6266, -1190), (-1366,
    -1513, 6230), (-6230, -1190,
    -1655)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0496 : BasePool := (.node gPool5p36_pool36_part_0494
    gPool5p36_pool36_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0497 : BasePool := (.node gPool5p36_pool36_part_0493
    gPool5p36_pool36_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0498 : BasePool := (.leaf ⟨((-2875, 4600, -3680), (-184,
    -4163, -5060),
    (-5888, -2116, 1955)), 4, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0499 : BasePool := (.leaf ⟨((1923, 180, 6264), (5364,
    -3435,
    -1548), (3240,
    5580, -1155)), 0, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0500 : BasePool := (.node gPool5p36_pool36_part_0498
    gPool5p36_pool36_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0501 : BasePool := (.leaf ⟨((-1897, 554, -6250), (-746,
    -6503, -350),
    (-6230, 610, 1945)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0502 : BasePool := (.leaf ⟨((6361, 1570, -202), (-1202,
    5335, 3614), (1030,
    -3470, 5465)), 2, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0503 : BasePool := (.node gPool5p36_pool36_part_0501
    gPool5p36_pool36_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0504 : BasePool := (.node gPool5p36_pool36_part_0500
    gPool5p36_pool36_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0505 : BasePool := (.node gPool5p36_pool36_part_0497
    gPool5p36_pool36_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0506 : BasePool := (.node gPool5p36_pool36_part_0490
    gPool5p36_pool36_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0507 : BasePool := (.node gPool5p36_pool36_part_0475
    gPool5p36_pool36_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0508 : BasePool := (.node gPool5p36_pool36_part_0444
    gPool5p36_pool36_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0509 : BasePool := (.node gPool5p36_pool36_part_0381
    gPool5p36_pool36_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p36_pool36_part_0510 : BasePool := (.node gPool5p36_pool36_part_0254
    gPool5p36_pool36_part_0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool5p36_pool36_part_0510

theorem pool36_ok : poolValid 19 23 dirs19 dirs23 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
