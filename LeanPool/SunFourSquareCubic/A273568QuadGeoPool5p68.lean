/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p68 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool68` for the quad geo pool5p68 case. -/
noncomputable abbrev gPool5p68_pool68_part_0000 : BasePool := (.leaf ⟨((-4937, -1534, 4030), (2834,
    3463, 4790), (-3250, 5350, -1945)), 3, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0001 : BasePool := (.leaf ⟨((-953, 6470, 446), (4310,
    295,
    4930), (4846, 1010, -4297)), 4, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0002 : BasePool := (.node gPool5p68_pool68_part_0000
    gPool5p68_pool68_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0003 : BasePool := (.leaf ⟨((-2057, 4790, 3974), (-3530,
    -4345, 3410), (5126, -1070, 3943)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0004 : BasePool := (.leaf ⟨((-1609, -5210, -3638),
    (-2662,
    -2855, 5266), (-5770, 2770, -1415)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0005 : BasePool := (.node gPool5p68_pool68_part_0003
    gPool5p68_pool68_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0006 : BasePool := (.node gPool5p68_pool68_part_0002
    gPool5p68_pool68_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0007 : BasePool := (.leaf ⟨((-3001, -3470,
    -4682), (818, -5465, 3526), (-5770, 1030, 2935)), 4, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0008 : BasePool := (.leaf ⟨((-5161, -302, 4030),
    (3250, 3575, 4430), (-2402, 5486, -2665)), 4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0009 : BasePool := (.node gPool5p68_pool68_part_0007
    gPool5p68_pool68_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0010 : BasePool := (.leaf ⟨((-4345, -2582,
    4174), (-1510, -4601, -4418), (4670, -3890, 2455)), 4, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0011 : BasePool := (.leaf ⟨((-5335, -974, 3682),
    (-3730, 55, -5390), (770, -6482, -599)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0012 : BasePool := (.node gPool5p68_pool68_part_0010
    gPool5p68_pool68_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0013 : BasePool := (.node gPool5p68_pool68_part_0009
    gPool5p68_pool68_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0014 : BasePool := (.node gPool5p68_pool68_part_0006
    gPool5p68_pool68_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0015 : BasePool := (.leaf ⟨((-2345,
    5606, -2458), (3370, -1015, -5530), (-5110, -3242, -2519)), 4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0016 : BasePool := (.leaf ⟨((-1289,
    -6098, 2030), (610, 1945, 6230), (-6398, 1414, 185)), 2, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0017 : BasePool := (.node gPool5p68_pool68_part_0015
    gPool5p68_pool68_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0018 : BasePool := (.leaf ⟨((-5671,
    3122, 1030), (-3010, -4105, -4130), (-1322, -4046, 4985)), 2, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0019 : BasePool := (.leaf ⟨((7, 2374,
    6110), (-1274, -5993, 2330), (6430, -1190, 455)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0020 : BasePool := (.node gPool5p68_pool68_part_0018
    gPool5p68_pool68_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0021 : BasePool := (.node gPool5p68_pool68_part_0017
    gPool5p68_pool68_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0022 : BasePool := (.leaf ⟨((-55, 6358, 1594), (-6410,
    281,
    -1342), (-1370, -1570, 6215)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0023 : BasePool := (.leaf ⟨((-1639, 2098, 5990), (6190,
    1895, 1030), (-1402, 5914, -2455)), 3, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0024 : BasePool := (.node gPool5p68_pool68_part_0022
    gPool5p68_pool68_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0025 : BasePool := (.leaf ⟨((-215, 530, 6530), (4558,
    -4681,
    530), (4706, 4558, -215)), 4, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0026 : BasePool := (.leaf ⟨((-1625,
    -70, 6350), (2086, 6185, 602), (-5998, 2170, -1511)), 4, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0027 : BasePool := (.node gPool5p68_pool68_part_0025
    gPool5p68_pool68_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0028 : BasePool := (.node gPool5p68_pool68_part_0024
    gPool5p68_pool68_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0029 : BasePool := (.node gPool5p68_pool68_part_0021
    gPool5p68_pool68_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0030 : BasePool := (.node gPool5p68_pool68_part_0014
    gPool5p68_pool68_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0031 : BasePool := (.leaf ⟨((-185, -1414, 6398), (6230,
    1945, 610), (-2030, 6098, 1289)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0032 : BasePool := (.leaf ⟨((1433, -2710, 5794), (3590,
    5255, 1570), (-5294, 2830, 2633)), 2, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0033 : BasePool := (.node gPool5p68_pool68_part_0031
    gPool5p68_pool68_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0034 : BasePool := (.leaf ⟨((5431, 3670, 58), (2042,
    -2935,
    -5494), (-3050, 4570, -3575)), 1, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0035 : BasePool := (.leaf ⟨((2345, -3010, 5330), (5762,
    -841, -3010), (2066, 5762, 2345)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0036 : BasePool := (.node gPool5p68_pool68_part_0034
    gPool5p68_pool68_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0037 : BasePool := (.node gPool5p68_pool68_part_0033
    gPool5p68_pool68_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0038 : BasePool := (.leaf ⟨((775, 4930, -4250), (-1394,
    -4055, -4958), (-6358, 1490, 569)), 1, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0039 : BasePool := (.leaf ⟨((-1639, -2098, -5990),
    (-6190,
    1895, 1030), (1402, 5914, -2455)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0040 : BasePool := (.node gPool5p68_pool68_part_0038
    gPool5p68_pool68_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0041 : BasePool := (.leaf ⟨((4471, 4222, 2270), (2350,
    775,
    -6070), (-4178, 4954, -985)), 2, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0042 : BasePool := (.leaf ⟨((4391, -4838, -530), (-4090,
    -4055, 3130), (-2638, -1766, -5735)), 4, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0043 : BasePool := (.node gPool5p68_pool68_part_0041
    gPool5p68_pool68_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0044 : BasePool := (.node gPool5p68_pool68_part_0040
    gPool5p68_pool68_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0045 : BasePool := (.node gPool5p68_pool68_part_0037
    gPool5p68_pool68_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0046 : BasePool := (.leaf ⟨((4055, -4838, -1766), (4090,
    4391, -2638), (3130, 530, 5735)), 4, 6,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0047 : BasePool := (.leaf ⟨((-215, -6470, 1030), (3494,
    -985, -5458), (5542, 370, 3481)), 1, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0048 : BasePool := (.node gPool5p68_pool68_part_0046
    gPool5p68_pool68_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0049 : BasePool := (.leaf ⟨((1063, -2330, 6034), (-6250,
    -1945, 350), (1666, -5810, -2537)), 1, 2, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0050 : BasePool := (.leaf ⟨((-1673, -2486, 5830), (-6314,
    1177, -1310), (-550, -5950, -2695)), 1, 4, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0051 : BasePool := (.node gPool5p68_pool68_part_0049
    gPool5p68_pool68_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0052 : BasePool := (.node gPool5p68_pool68_part_0048
    gPool5p68_pool68_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0053 : BasePool := (.leaf ⟨((5815, -2906, -842), (-2330,
    -5465, 2770), (-1930, -2158,
    -5881)), 1, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0054 : BasePool := (.leaf ⟨((905, -5746, -3022), (4030,
    -1895, 4810), (-5090, -2522,
    3271)), 1, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0055 : BasePool := (.node gPool5p68_pool68_part_0053
    gPool5p68_pool68_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0056 : BasePool := (.leaf ⟨((-2473, -4090, 4486), (1370,
    -5095, -3890), (5914,
    -530, 2777)), 2, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0057 : BasePool := (.leaf ⟨((1591, -4430, 4562), (5762,
    -985, -2966), (2690, 4730,
    3655)), 2, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0058 : BasePool := (.node gPool5p68_pool68_part_0056
    gPool5p68_pool68_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0059 : BasePool := (.node gPool5p68_pool68_part_0055
    gPool5p68_pool68_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0060 : BasePool := (.node gPool5p68_pool68_part_0052
    gPool5p68_pool68_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0061 : BasePool := (.node gPool5p68_pool68_part_0045
    gPool5p68_pool68_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0062 : BasePool := (.node gPool5p68_pool68_part_0030
    gPool5p68_pool68_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0063 : BasePool := (.leaf ⟨((425, 6350, 1570),
    (6158, -919, 2050), (2206, 1342, -6025)), 2, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0064 : BasePool := (.leaf ⟨((5335, -2170, 3130), (3718,
    1799, -5090), (826, 5918, 2695)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0065 : BasePool := (.node gPool5p68_pool68_part_0063
    gPool5p68_pool68_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0066 : BasePool := (.leaf ⟨((-6263, 566, -1850), (-1766,
    887, 6250), (790, 6470, -695)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0067 : BasePool := (.leaf ⟨((1975, 6050, 1570), (5042,
    -569,
    -4150), (-3694, 2458, -4825)), 3, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0068 : BasePool := (.node gPool5p68_pool68_part_0066
    gPool5p68_pool68_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0069 : BasePool := (.node gPool5p68_pool68_part_0065
    gPool5p68_pool68_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0070 : BasePool := (.leaf ⟨((4471, -4222, -2270),
    (-2350, 775, -6070), (4178, 4954, -985)), 3, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0071 : BasePool := (.leaf ⟨((5993, -2330, 1274), (1190,
    -455, -6430), (2374, 6110, 7)), 3, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0072 : BasePool := (.node gPool5p68_pool68_part_0070
    gPool5p68_pool68_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0073 : BasePool := (.leaf ⟨((-4249, 4990, -118), (-4382,
    -3655, 3226), (2390, 2170, 5705)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0074 : BasePool := (.leaf ⟨((1367, -6410, -106), (250,
    -55,
    6550), (-6406, -1370, 233)), 3, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0075 : BasePool := (.node gPool5p68_pool68_part_0073
    gPool5p68_pool68_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0076 : BasePool := (.node gPool5p68_pool68_part_0072
    gPool5p68_pool68_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0077 : BasePool := (.node gPool5p68_pool68_part_0069
    gPool5p68_pool68_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0078 : BasePool := (.leaf ⟨((905, -5294,
    3758), (4670, -2105, -4090), (4510, 3242, 3481)), 3, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0079 : BasePool := (.leaf ⟨((-4345, -4898, 314),
    (3410, -2711, 4898), (-3530, 3410, 4345)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0080 : BasePool := (.node gPool5p68_pool68_part_0078
    gPool5p68_pool68_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0081 : BasePool := (.leaf ⟨((1975, 5042, 3694),
    (6050, -569, -2458), (-1570, 4150, -4825)), 3, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0082 : BasePool := (.leaf ⟨((887, 6466, 610), (6466,
    -937, 530), (610, 530, -6505)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0083 : BasePool := (.node gPool5p68_pool68_part_0081
    gPool5p68_pool68_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0084 : BasePool := (.node gPool5p68_pool68_part_0080
    gPool5p68_pool68_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0085 : BasePool := (.leaf ⟨((-3017, 1394, -5650),
    (2194, 6167, 350), (5390, -1730, -3305)), 4, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0086 : BasePool := (.leaf ⟨((3943, -526, 5210), (-2974,
    5143, 2770), (-4310, -4030, 2855)), 4, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0087 : BasePool := (.node gPool5p68_pool68_part_0085
    gPool5p68_pool68_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0088 : BasePool := (.leaf ⟨((3479, -2978, 4690), (610,
    5705, 3170), (-5522, -1246, 3305)), 4, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0089 : BasePool := (.leaf ⟨((7, 4970, 4274), (-4150,
    -3305,
    3850), (5074, -2710, 3143)), 4, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0090 : BasePool := (.node gPool5p68_pool68_part_0088
    gPool5p68_pool68_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0091 : BasePool := (.node gPool5p68_pool68_part_0087
    gPool5p68_pool68_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0092 : BasePool := (.node gPool5p68_pool68_part_0084
    gPool5p68_pool68_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0093 : BasePool := (.node gPool5p68_pool68_part_0077
    gPool5p68_pool68_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0094 : BasePool := (.leaf ⟨((-3625,
    4930, 2350), (-5294, -3865, -58), (1342, -1930, 6119)), 4, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0095 : BasePool := (.leaf ⟨((5143, -2770,
    -2974), (-4030, -2855, -4310), (526, 5210, -3943)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0096 : BasePool := (.node gPool5p68_pool68_part_0094
    gPool5p68_pool68_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0097 : BasePool := (.leaf ⟨((3943,
    -2974, 4310), (526, -5143, -4030), (5210, 2770, -2855)), 4, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0098 : BasePool := (.leaf ⟨((-1993, -5626,
    -2710), (6074, -2407, 530), (-1450, -2350, 5945)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0099 : BasePool := (.node gPool5p68_pool68_part_0097
    gPool5p68_pool68_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0100 : BasePool := (.node gPool5p68_pool68_part_0096
    gPool5p68_pool68_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0101 : BasePool := (.leaf ⟨((-55, -1594, 6358), (1370,
    6215,
    1570), (-6410, 1342, 281)), 2, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0102 : BasePool := (.leaf ⟨((4825,
    4430, -250), (3746, -4265, -3278), (-2378, 2270, -5671)), 4, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0103 : BasePool := (.node gPool5p68_pool68_part_0101
    gPool5p68_pool68_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0104 : BasePool := (.leaf ⟨((6295, -1790, 370), (-82,
    1049,
    6470), (-1826, -6218, 985)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0105 : BasePool := (.leaf ⟨((2105,
    5234, 3338), (1630, 2935, -5630), (-5990, 2638, -359)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0106 : BasePool := (.node gPool5p68_pool68_part_0104
    gPool5p68_pool68_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0107 : BasePool := (.node gPool5p68_pool68_part_0103
    gPool5p68_pool68_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0108 : BasePool := (.node gPool5p68_pool68_part_0100
    gPool5p68_pool68_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0109 : BasePool := (.leaf ⟨((1799, 2510, 5782), (-818,
    6055,
    -2374), (-6250, -70, 1975)), 2, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0110 : BasePool := (.leaf ⟨((697, 5110, 4046), (-2170,
    -3655, 4990), (6146, -1870, 1303)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0111 : BasePool := (.node gPool5p68_pool68_part_0109
    gPool5p68_pool68_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0112 : BasePool := (.leaf ⟨((-4345, 4898, -314), (-3410,
    -2711, 4898), (3530, 3410, 4345)), 2, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0113 : BasePool := (.leaf ⟨((1895, 5746, -2522), (-4030,
    -905, -5090), (-4810, 3022, 3271)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0114 : BasePool := (.node gPool5p68_pool68_part_0112
    gPool5p68_pool68_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0115 : BasePool := (.node gPool5p68_pool68_part_0111
    gPool5p68_pool68_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0116 : BasePool := (.leaf ⟨((-121, 6350, 1622), (-5522,
    775,
    -3446), (-3530, -1430, 5335)), 1, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0117 : BasePool := (.leaf ⟨((-985, -1126, 6382), (5830,
    2665, 1370), (-2830, 5882, 601)), 2, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0118 : BasePool := (.node gPool5p68_pool68_part_0116
    gPool5p68_pool68_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0119 : BasePool := (.leaf ⟨((2455, 5990, 1030), (3890,
    -695,
    -5230), (-4670, 2570, -3815)), 3, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0120 : BasePool := (.leaf ⟨((-3193, 3626, 4430), (5174,
    -343, 4010), (2450, 5450, -2695)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0121 : BasePool := (.node gPool5p68_pool68_part_0119
    gPool5p68_pool68_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0122 : BasePool := (.node gPool5p68_pool68_part_0118
    gPool5p68_pool68_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0123 : BasePool := (.node gPool5p68_pool68_part_0115
    gPool5p68_pool68_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0124 : BasePool := (.node gPool5p68_pool68_part_0108
    gPool5p68_pool68_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0125 : BasePool := (.node gPool5p68_pool68_part_0093
    gPool5p68_pool68_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0126 : BasePool := (.node gPool5p68_pool68_part_0062
    gPool5p68_pool68_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0127 : BasePool := (.leaf ⟨((4535, -3274, -3418), (4730,
    3305, 3110), (170,
    -4618, 4649)), 1, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0128 : BasePool := (.leaf ⟨((5335, -1202, -3614), (1570,
    6361, 202), (3470, -1030,
    5465)), 1, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0129 : BasePool := (.node gPool5p68_pool68_part_0127
    gPool5p68_pool68_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0130 : BasePool := (.leaf ⟨((295, -842, -6494), (-4310,
    -4919, 442), (-4930, 4250,
    -775)), 1, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0131 : BasePool := (.leaf ⟨((1513, -6266, 1190), (-1366,
    -1513, -6230), (6230, 1190,
    -1655)), 2, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0132 : BasePool := (.node gPool5p68_pool68_part_0130
    gPool5p68_pool68_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0133 : BasePool := (.node gPool5p68_pool68_part_0129
    gPool5p68_pool68_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0134 : BasePool := (.leaf ⟨((-1225, -5362, -3566),
    (-6350,
    1609, -238),
    (1070, 3410, -5495)), 2, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0135 : BasePool := (.leaf ⟨((1415, 6070, 2030), (-6278,
    1721, -770), (-1246,
    -1778, 6185)), 3, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0136 : BasePool := (.node gPool5p68_pool68_part_0134
    gPool5p68_pool68_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0137 : BasePool := (.leaf ⟨((-3625, -4250, -3430),
    (-1078,
    -3479, 5450),
    (-5354, 3578, 1225)), 3, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0138 : BasePool := (.leaf ⟨((-505, -770, -6490), (-6446,
    -1015, 622), (-1078,
    6430, -679)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0139 : BasePool := (.node gPool5p68_pool68_part_0137
    gPool5p68_pool68_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0140 : BasePool := (.node gPool5p68_pool68_part_0136
    gPool5p68_pool68_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0141 : BasePool := (.node gPool5p68_pool68_part_0133
    gPool5p68_pool68_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0142 : BasePool := (.leaf ⟨((-3751, 4282, 3250), (-1430,
    -4615, 4430), (5182, 1826, 3575)), 4, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0143 : BasePool := (.leaf ⟨((3449, -5570, -218), (1982,
    1465,
    -6074), (5210, 3130, 2455)), 4, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0144 : BasePool := (.node gPool5p68_pool68_part_0142
    gPool5p68_pool68_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0145 : BasePool := (.leaf ⟨((5465, -2330, 2770), (2906,
    5815,
    -842), (-2158, 1930, 5881)), 4, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0146 : BasePool := (.leaf ⟨((-215, -5542, 3494), (1030,
    -3481, -5458),
    (6470, 370, 985)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0147 : BasePool := (.node gPool5p68_pool68_part_0145
    gPool5p68_pool68_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0148 : BasePool := (.node gPool5p68_pool68_part_0144
    gPool5p68_pool68_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0149 : BasePool := (.leaf ⟨((5335, -3682, 974), (-770,
    599,
    6482), (-3730, -5390, 55)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0150 : BasePool := (.leaf ⟨((2345, 6070, 790), (-5110,
    2407,
    -3326),
    (-3370, 574, 5593)), 4, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0151 : BasePool := (.node gPool5p68_pool68_part_0149
    gPool5p68_pool68_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0152 : BasePool := (.leaf ⟨((2695, -2890, -5230), (-550,
    5593, -3374),
    (5950, 1826, 2057)), 4, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0153 : BasePool := (.leaf ⟨((2787, -5580, 2016), (-4716,
    -3435, -2988),
    (3600, -180, -5475)), 0, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0154 : BasePool := (.node gPool5p68_pool68_part_0152
    gPool5p68_pool68_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0155 : BasePool := (.node gPool5p68_pool68_part_0151
    gPool5p68_pool68_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0156 : BasePool := (.node gPool5p68_pool68_part_0148
    gPool5p68_pool68_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0157 : BasePool := (.node gPool5p68_pool68_part_0141
    gPool5p68_pool68_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0158 : BasePool := (.leaf ⟨((4681, 1958,
    4150), (3590, -5255, -1570), (2858, 3394, -4825)), 3, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0159 : BasePool := (.leaf ⟨((2695, -5866,
    -1138), (5830, 2855, -910), (1310, -638, 6391)), 4, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0160 : BasePool := (.node gPool5p68_pool68_part_0158
    gPool5p68_pool68_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0161 : BasePool := (.leaf ⟨((-3481, 5542,
    -370), (-1030, -215, 6470), (5458, 3494, 985)), 3, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0162 : BasePool := (.leaf ⟨((4391, 4838, 530),
    (4090, -4055, 3130), (2638, -1766, -5735)), 1, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0163 : BasePool := (.node gPool5p68_pool68_part_0161
    gPool5p68_pool68_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0164 : BasePool := (.node gPool5p68_pool68_part_0160
    gPool5p68_pool68_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0165 : BasePool := (.leaf ⟨((-5335,
    974, -3682), (3730, 55, -5390), (-770, -6482, -599)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0166 : BasePool := (.leaf ⟨((2407, 5110,
    3326), (-6070, 2345, 790), (-574, -3370, 5593)), 2, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0167 : BasePool := (.node gPool5p68_pool68_part_0165
    gPool5p68_pool68_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0168 : BasePool := (.leaf ⟨((2423, 4690,
    -3886), (-4690, 4105, 2030), (3886, 2030, 4873)), 3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0169 : BasePool := (.leaf ⟨((3305, -5570, -1010),
    (-814, -1625, 6298), (-5602, -3050, -1511)), 4, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0170 : BasePool := (.node gPool5p68_pool68_part_0168
    gPool5p68_pool68_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0171 : BasePool := (.node gPool5p68_pool68_part_0167
    gPool5p68_pool68_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0172 : BasePool := (.node gPool5p68_pool68_part_0164
    gPool5p68_pool68_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0173 : BasePool := (.leaf ⟨((-601, -6418, -1190), (-350,
    1225, -6430), (6518, -526, -455)), 2, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0174 : BasePool := (.leaf ⟨((-1399, -6382, -530), (-3250,
    1175, -5570), (5518, -926, -3415)), 2, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0175 : BasePool := (.node gPool5p68_pool68_part_0173
    gPool5p68_pool68_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0176 : BasePool := (.leaf ⟨((3463, -4790, 2834), (-5350,
    -1945, 3250), (-1534, -4030, -4937)), 2, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0177 : BasePool := (.leaf ⟨((-1655, -2786, -5698),
    (-4270,
    -3865, 3130), (-4690, 4502, -839)), 2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0178 : BasePool := (.node gPool5p68_pool68_part_0176
    gPool5p68_pool68_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0179 : BasePool := (.node gPool5p68_pool68_part_0175
    gPool5p68_pool68_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0180 : BasePool := (.leaf ⟨((1511, 5998, -2170), (6350,
    -1625, -70), (-602, -2086, -6185)), 3, 1,
    20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0181 : BasePool := (.leaf ⟨((-1241, -6250, -1538), (4138,
    425, -5066), (4930, -1930, 3865)), 3, 2, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0182 : BasePool := (.node gPool5p68_pool68_part_0180
    gPool5p68_pool68_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0183 : BasePool := (.leaf ⟨((-1303, 4990, 4046), (1870,
    -3655, 5110), (6146, 2170, -697)), 3, 2, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0184 : BasePool := (.leaf ⟨((5495, -770, -3490), (2974,
    4535, 3682), (1982, -4670, 4151)), 3, 2, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0185 : BasePool := (.node gPool5p68_pool68_part_0183
    gPool5p68_pool68_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0186 : BasePool := (.node gPool5p68_pool68_part_0182
    gPool5p68_pool68_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0187 : BasePool := (.node gPool5p68_pool68_part_0179
    gPool5p68_pool68_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0188 : BasePool := (.node gPool5p68_pool68_part_0172
    gPool5p68_pool68_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0189 : BasePool := (.node gPool5p68_pool68_part_0157
    gPool5p68_pool68_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0190 : BasePool := (.leaf ⟨((2329, 1730, 5878), (5822,
    -2585,
    -1546), (1910, 5770, -2455)), 3, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0191 : BasePool := (.leaf ⟨((-4889, 2702, 3430), (-770,
    4535,
    -4670), (-4298, -3886, -3065)), 3, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0192 : BasePool := (.node gPool5p68_pool68_part_0190
    gPool5p68_pool68_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0193 : BasePool := (.leaf ⟨((-377, 6386, -1430), (-5714,
    377, 3190), (3190, 1430, 5545)), 3, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0194 : BasePool := (.leaf ⟨((-1015, 4474, 4682), (5530,
    3065,
    -1730), (-3370, 3682, -4249)), 3, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0195 : BasePool := (.node gPool5p68_pool68_part_0193
    gPool5p68_pool68_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0196 : BasePool := (.node gPool5p68_pool68_part_0192
    gPool5p68_pool68_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0197 : BasePool := (.leaf ⟨((2855, -5210, 2770),
    (2662, -1609, -5770), (5266, 3638, 1415)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0198 : BasePool := (.leaf ⟨((-2473, 4090, 4486), (-1370,
    -5095, 3890), (5914, 530, 2777)), 4, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0199 : BasePool := (.node gPool5p68_pool68_part_0197
    gPool5p68_pool68_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0200 : BasePool := (.leaf ⟨((4681, -4150, 1958), (-2858,
    -4825, -3394), (3590, 1570, -5255)), 4, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0201 : BasePool := (.leaf ⟨((-5495, 1070, 3410), (-3566,
    -1225, -5362), (-238, -6350, 1609)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0202 : BasePool := (.node gPool5p68_pool68_part_0200
    gPool5p68_pool68_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0203 : BasePool := (.node gPool5p68_pool68_part_0199
    gPool5p68_pool68_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0204 : BasePool := (.node gPool5p68_pool68_part_0196
    gPool5p68_pool68_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0205 : BasePool := (.leaf ⟨((-4327,
    4486, -2030), (-4886, -3577, 2510), (610, 3170, 5705)), 4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0206 : BasePool := (.leaf ⟨((3305, 5650,
    -350), (5390, -3017, 2194), (1730, -1394, -6167)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0207 : BasePool := (.node gPool5p68_pool68_part_0205
    gPool5p68_pool68_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0208 : BasePool := (.leaf ⟨((1895,
    -6190, 1030), (-2098, -1639, -5990), (5914, 1402, -2455)), 2, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0209 : BasePool := (.leaf ⟨((3481, -3242,
    -4510), (-4090, 2105, -4670), (3758, 5294, -905)), 2, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0210 : BasePool := (.node gPool5p68_pool68_part_0208
    gPool5p68_pool68_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0211 : BasePool := (.node gPool5p68_pool68_part_0207
    gPool5p68_pool68_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0212 : BasePool := (.leaf ⟨((-233, 6406, 1370), (106,
    -1367,
    6410), (6550, 250, -55)), 2, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0213 : BasePool := (.leaf ⟨((-1241,
    6250, 1538), (-4138, 425, -5066), (-4930, -1930, 3865)), 2, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0214 : BasePool := (.node gPool5p68_pool68_part_0212
    gPool5p68_pool68_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0215 : BasePool := (.leaf ⟨((-215, -3494, -5542), (-6470,
    985, -370), (1030, 5458, -3481)), 2, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0216 : BasePool := (.leaf ⟨((-1703, -1654, -6110),
    (-2854,
    -5447, 2270), (-5650, 3250, 695)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0217 : BasePool := (.node gPool5p68_pool68_part_0215
    gPool5p68_pool68_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0218 : BasePool := (.node gPool5p68_pool68_part_0214
    gPool5p68_pool68_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0219 : BasePool := (.node gPool5p68_pool68_part_0211
    gPool5p68_pool68_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0220 : BasePool := (.node gPool5p68_pool68_part_0204
    gPool5p68_pool68_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0221 : BasePool := (.leaf ⟨((-5929, -2030, 1922), (2078,
    -6215, -154), (1870, 470, 6265)),
    3, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0222 : BasePool := (.leaf ⟨((5335, 3718, -826), (-2170,
    1799, -5918), (-3130, 5090, 2695)), 2, 5,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0223 : BasePool := (.node gPool5p68_pool68_part_0221
    gPool5p68_pool68_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0224 : BasePool := (.leaf ⟨((-2855, 5266, -2662), (2770,
    -1415, -5770), (-5210, -3638, -1609)),
    2, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0225 : BasePool := (.leaf ⟨((-2105, -5294, 3242), (4670,
    905, 4510), (-4090, 3758, 3481)), 2, 6,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0226 : BasePool := (.node gPool5p68_pool68_part_0224
    gPool5p68_pool68_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0227 : BasePool := (.node gPool5p68_pool68_part_0223
    gPool5p68_pool68_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0228 : BasePool := (.leaf ⟨((-1225, 6430, 350), (-6014,
    -1015, -2402), (-2302, -770,
    6089)), 3, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0229 : BasePool := (.leaf ⟨((-1927, -5986, -1850), (5714,
    -2473, 2050), (-2570, -1010,
    5945)), 2, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0230 : BasePool := (.node gPool5p68_pool68_part_0228
    gPool5p68_pool68_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0231 : BasePool := (.leaf ⟨((-5623, 2350, -2414), (-1010,
    3305, 5570), (3214, 5150,
    -2473)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0232 : BasePool := (.leaf ⟨((-1129, -1510, -6278), (-778,
    -6295, 1654), (-6410, 1030,
    905)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0233 : BasePool := (.node gPool5p68_pool68_part_0231
    gPool5p68_pool68_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0234 : BasePool := (.node gPool5p68_pool68_part_0230
    gPool5p68_pool68_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0235 : BasePool := (.node gPool5p68_pool68_part_0227
    gPool5p68_pool68_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0236 : BasePool := (.leaf ⟨((679, 6490, -622), (-1078,
    -505,
    -6446),
    (-6430, 770, 1015)), 2, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0237 : BasePool := (.leaf ⟨((3929, -5230, -422), (-2578,
    -1465, -5846), (4570,
    3670, -2935)), 2, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0238 : BasePool := (.node gPool5p68_pool68_part_0236
    gPool5p68_pool68_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0239 : BasePool := (.leaf ⟨((-1111, -4702, -4430), (6110,
    695, -2270),
    (2098, -4514, 4265)), 2, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0240 : BasePool := (.leaf ⟨((3929, 5230, 422), (2578,
    -1465,
    -5846), (-4570,
    3670, -2935)), 3, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0241 : BasePool := (.node gPool5p68_pool68_part_0239
    gPool5p68_pool68_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0242 : BasePool := (.node gPool5p68_pool68_part_0238
    gPool5p68_pool68_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0243 : BasePool := (.leaf ⟨((-4105, -2030, -4690), (3934,
    -5095,
    -1238), (-3262, -3590, 4409)), 3, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0244 : BasePool := (.leaf ⟨((1591, 4430, -4562), (-5762,
    -985,
    -2966), (-2690, 4730, 3655)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0245 : BasePool := (.node gPool5p68_pool68_part_0243
    gPool5p68_pool68_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0246 : BasePool := (.leaf ⟨((-5881, -842, -2770), (-1930,
    5815, 2330), (2158, 2906, -5465)), 3, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0247 : BasePool := (.leaf ⟨((2935, 4286, -3998), (-5630,
    3305,
    -590), (1630, 3698, 5161)), 3, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0248 : BasePool := (.node gPool5p68_pool68_part_0246
    gPool5p68_pool68_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0249 : BasePool := (.node gPool5p68_pool68_part_0245
    gPool5p68_pool68_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0250 : BasePool := (.node gPool5p68_pool68_part_0242
    gPool5p68_pool68_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0251 : BasePool := (.node gPool5p68_pool68_part_0235
    gPool5p68_pool68_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0252 : BasePool := (.node gPool5p68_pool68_part_0220
    gPool5p68_pool68_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0253 : BasePool := (.node gPool5p68_pool68_part_0189
    gPool5p68_pool68_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0254 : BasePool := (.node gPool5p68_pool68_part_0126
    gPool5p68_pool68_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0255 : BasePool := (.leaf ⟨((4007, -3710, -3626), (-2030,
    3095, -5410), (4774, 4430, 743)), 4, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0256 : BasePool := (.leaf ⟨((-3001, -4682, -3470), (5770,
    -2935, -1030), (-818, -3526, 5465)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0257 : BasePool := (.node gPool5p68_pool68_part_0255
    gPool5p68_pool68_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0258 : BasePool := (.leaf ⟨((5047, 3346, 2510), (-3646,
    5447, 70), (-2050, -1450, 6055)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0259 : BasePool := (.leaf ⟨((1895, 4538, -4334), (-5990,
    -41, -2662), (-1870, 4730, 4135)), 2, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0260 : BasePool := (.node gPool5p68_pool68_part_0258
    gPool5p68_pool68_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0261 : BasePool := (.node gPool5p68_pool68_part_0257
    gPool5p68_pool68_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0262 : BasePool := (.leaf ⟨((-3479, 4250, -3578), (-1078,
    3625, 5354), (5450, 3430, -1225)), 3, 3,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0263 : BasePool := (.leaf ⟨((5255, 3814, -898), (-470,
    2105,
    6190), (3890, -4898, 1961)), 3, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0264 : BasePool := (.node gPool5p68_pool68_part_0262
    gPool5p68_pool68_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0265 : BasePool := (.leaf ⟨((1175, 6382, 926), (3250,
    -1399,
    5518), (5570, -530, -3415)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0266 : BasePool := (.leaf ⟨((4105, 2534, -4438), (-4970,
    3305, -2710), (1190, 5062, 3991)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0267 : BasePool := (.node gPool5p68_pool68_part_0265
    gPool5p68_pool68_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0268 : BasePool := (.node gPool5p68_pool68_part_0264
    gPool5p68_pool68_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0269 : BasePool := (.node gPool5p68_pool68_part_0261
    gPool5p68_pool68_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0270 : BasePool := (.leaf ⟨((2167, -4606, 4130), (-1694,
    3767, 5090), (-5950, -2750, 55)),
    4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0271 : BasePool := (.leaf ⟨((1625, 6286, -902), (-4430,
    455,
    -4810), (-4550, 1802, 4361)), 4, 5, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0272 : BasePool := (.node gPool5p68_pool68_part_0270
    gPool5p68_pool68_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0273 : BasePool := (.leaf ⟨((-1945, -5810, -2330), (350,
    -2537, 6034), (-6250, 1666, 1063)), 4, 5,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0274 : BasePool := (.leaf ⟨((215, -1030, -6470), (-4906,
    4265, -842), (4342, 4870, -631)), 2, 3, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0275 : BasePool := (.node gPool5p68_pool68_part_0273
    gPool5p68_pool68_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0276 : BasePool := (.node gPool5p68_pool68_part_0272
    gPool5p68_pool68_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0277 : BasePool := (.leaf ⟨((-1993, 2710, -5626), (1450,
    5945, 2350), (6074, -530, -2407)),
    3, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0278 : BasePool := (.leaf ⟨((-695, 1538, 6334), (3890,
    5209,
    -838), (-5230, 3670, -1465)), 3, 5,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0279 : BasePool := (.node gPool5p68_pool68_part_0277
    gPool5p68_pool68_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0280 : BasePool := (.leaf ⟨((-3689, -2510, 4802), (-302,
    -5705, -3214), (5410, -2030, 3095)), 2,
    3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0281 : BasePool := (.leaf ⟨((4535, -3418, 3274), (170,
    4649,
    4618), (-4730, -3110, 3305)), 2, 6, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0282 : BasePool := (.node gPool5p68_pool68_part_0280
    gPool5p68_pool68_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0283 : BasePool := (.node gPool5p68_pool68_part_0279
    gPool5p68_pool68_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0284 : BasePool := (.node gPool5p68_pool68_part_0276
    gPool5p68_pool68_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0285 : BasePool := (.node gPool5p68_pool68_part_0269
    gPool5p68_pool68_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0286 : BasePool := (.leaf ⟨((-5353, -1010, -3646), (-530,
    6455, -1010),
    (3746, -530, -5353)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0287 : BasePool := (.leaf ⟨((6025, 2266, 1238), (-1430,
    5545, -3190), (-2150,
    2662, 5591)), 2, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0288 : BasePool := (.node gPool5p68_pool68_part_0286
    gPool5p68_pool68_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0289 : BasePool := (.leaf ⟨((-775, -1394, -6358), (4930,
    4055, -1490),
    (4250, -4958, 569)), 3, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0290 : BasePool := (.leaf ⟨((5209, -370, 3962), (3038,
    4585,
    -3566), (-2570,
    4670, 3815)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0291 : BasePool := (.node gPool5p68_pool68_part_0289
    gPool5p68_pool68_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0292 : BasePool := (.node gPool5p68_pool68_part_0288
    gPool5p68_pool68_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0293 : BasePool := (.leaf ⟨((775, -4930, 4250), (4250,
    3625,
    3430),
    (-4930, 2350, 3625)), 4, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0294 : BasePool := (.leaf ⟨((775, 4930, -4250), (-4250,
    3625, 3430), (4930,
    2350, 3625)), 1, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0295 : BasePool := (.node gPool5p68_pool68_part_0293
    gPool5p68_pool68_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0296 : BasePool := (.leaf ⟨((1511, -6202, 1490), (-4970,
    -185, 4270),
    (-3998, -2114, -4745)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0297 : BasePool := (.leaf ⟨((839, -5698, -3130), (4690,
    -1655, 4270),
    (-4502, -2786, 3865)), 1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0298 : BasePool := (.node gPool5p68_pool68_part_0296
    gPool5p68_pool68_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0299 : BasePool := (.node gPool5p68_pool68_part_0295
    gPool5p68_pool68_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0300 : BasePool := (.node gPool5p68_pool68_part_0292
    gPool5p68_pool68_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0301 : BasePool := (.leaf ⟨((-2519, -3242, 5110),
    (-5530, -1015, -3370), (2458, -5606, -2345)), 1, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0302 : BasePool := (.leaf ⟨((-953, -4310, 4846),
    (-6470, 295, -1010), (446, -4930, -4297)), 1, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0303 : BasePool := (.node gPool5p68_pool68_part_0301
    gPool5p68_pool68_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0304 : BasePool := (.leaf ⟨((5593, 2890, -1826),
    (550, 2695, 5950), (3374, -5230, 2057)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0305 : BasePool := (.leaf ⟨((4007, 3710, 3626), (2030,
    3095, -5410), (-4774, 4430, 743)), 1, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0306 : BasePool := (.node gPool5p68_pool68_part_0304
    gPool5p68_pool68_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0307 : BasePool := (.node gPool5p68_pool68_part_0303
    gPool5p68_pool68_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0308 : BasePool := (.leaf ⟨((5447, -70, -3646),
    (1450, 6055, 2050), (3346, -2510, 5047)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0309 : BasePool := (.leaf ⟨((-343, 5174, 4010), (3626,
    -3193, 4430), (5450, 2450, -2695)), 1, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0310 : BasePool := (.node gPool5p68_pool68_part_0308
    gPool5p68_pool68_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0311 : BasePool := (.leaf ⟨((-5945, -734, 2662), (530,
    -6505, -610), (2710, -338, 5959)), 1, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0312 : BasePool := (.leaf ⟨((985, -4178, 4954), (2270,
    -4471,
    -4222), (6070, 2350, 775)), 1, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0313 : BasePool := (.node gPool5p68_pool68_part_0311
    gPool5p68_pool68_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0314 : BasePool := (.node gPool5p68_pool68_part_0310
    gPool5p68_pool68_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0315 : BasePool := (.node gPool5p68_pool68_part_0307
    gPool5p68_pool68_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0316 : BasePool := (.node gPool5p68_pool68_part_0300
    gPool5p68_pool68_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0317 : BasePool := (.node gPool5p68_pool68_part_0285
    gPool5p68_pool68_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0318 : BasePool := (.leaf ⟨((1945, 5350, 3250), (4790,
    -3463, 2834), (4030, 1534, -4937)), 1, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0319 : BasePool := (.leaf ⟨((5431, 3058, 2030), (-3410,
    5545, 770), (-1358, -1694, 6185)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0320 : BasePool := (.node gPool5p68_pool68_part_0318
    gPool5p68_pool68_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0321 : BasePool := (.leaf ⟨((-1639, 5990, 2098), (-1402,
    -2455, 5914), (6190, 1030, 1895)), 2, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0322 : BasePool := (.leaf ⟨((-505, -6490, -770), (-6490,
    407, 826), (-770, 826, -6457)), 2, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0323 : BasePool := (.node gPool5p68_pool68_part_0321
    gPool5p68_pool68_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0324 : BasePool := (.node gPool5p68_pool68_part_0320
    gPool5p68_pool68_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0325 : BasePool := (.leaf ⟨((2935, -4286, 3998), (5630,
    3305, -590), (-1630, 3698, 5161)), 2, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0326 : BasePool := (.leaf ⟨((-1465, -5570, -3130), (1982,
    -3449, 5210), (-6074, 218, 2455)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0327 : BasePool := (.node gPool5p68_pool68_part_0325
    gPool5p68_pool68_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0328 : BasePool := (.leaf ⟨((-1241, -4138, 4930), (6250,
    425, 1930), (-1538, 5066, 3865)), 3, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0329 : BasePool := (.leaf ⟨((1225, -6070, -2150), (4666,
    2345, -3962), (4438, -790, 4759)), 3, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0330 : BasePool := (.node gPool5p68_pool68_part_0328
    gPool5p68_pool68_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0331 : BasePool := (.node gPool5p68_pool68_part_0327
    gPool5p68_pool68_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0332 : BasePool := (.node gPool5p68_pool68_part_0324
    gPool5p68_pool68_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0333 : BasePool := (.leaf ⟨((-4345, -4670, -1510), (4174,
    -2455, -4418), (2582, -3890, 4601)), 3,
    2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0334 : BasePool := (.leaf ⟨((-3977, 5210, -86), (4730,
    3655,
    2690), (2186, 1570, -5977)), 3, 2, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0335 : BasePool := (.node gPool5p68_pool68_part_0333
    gPool5p68_pool68_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0336 : BasePool := (.leaf ⟨((4153, 3410, -3754), (3890,
    -5255, -470), (-3254, -1930, -5353)), 4, 3,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0337 : BasePool := (.leaf ⟨((569, -1490, 6358), (4958,
    -4055, -1394), (4250, 4930, 775)), 4, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0338 : BasePool := (.node gPool5p68_pool68_part_0336
    gPool5p68_pool68_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0339 : BasePool := (.node gPool5p68_pool68_part_0335
    gPool5p68_pool68_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0340 : BasePool := (.leaf ⟨((-7, 6430, -1274), (-6110,
    455,
    2330), (2374, 1190, 5993)), 4, 3, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0341 : BasePool := (.leaf ⟨((1063, 2330, -6034), (6250,
    -1945, 350), (-1666, -5810, -2537)), 4, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0342 : BasePool := (.node gPool5p68_pool68_part_0340
    gPool5p68_pool68_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0343 : BasePool := (.leaf ⟨((3817, 5294, -610), (-3806,
    2183, -4870), (-3730, 3190, 4345)), 4, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0344 : BasePool := (.leaf ⟨((-2455, -6074, -218), (3130,
    -1465, 5570), (-5210, 1982, 3449)), 4, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0345 : BasePool := (.node gPool5p68_pool68_part_0343
    gPool5p68_pool68_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0346 : BasePool := (.node gPool5p68_pool68_part_0342
    gPool5p68_pool68_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0347 : BasePool := (.node gPool5p68_pool68_part_0339
    gPool5p68_pool68_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0348 : BasePool := (.node gPool5p68_pool68_part_0332
    gPool5p68_pool68_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0349 : BasePool := (.leaf ⟨((1771, -5060, -3772), (-3220,
    2645, -5060), (5428, 3220,
    -1771)), 2, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0350 : BasePool := (.leaf ⟨((1897, -6230, -746), (-6250,
    -1945, 350), (-554, 610, -6503)),
    1, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0351 : BasePool := (.node gPool5p68_pool68_part_0349
    gPool5p68_pool68_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0352 : BasePool := (.leaf ⟨((-5335, 3614, 1202), (-3470,
    -5465, 1030), (1570, 202, 6361)),
    1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0353 : BasePool := (.leaf ⟨((-905, -5090, 4030), (-4670,
    3337, 3166), (-4510, -2434, -4087)), 1, 5,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0354 : BasePool := (.node gPool5p68_pool68_part_0352
    gPool5p68_pool68_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0355 : BasePool := (.node gPool5p68_pool68_part_0351
    gPool5p68_pool68_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0356 : BasePool := (.leaf ⟨((695, 6470, 790), (-6250,
    887,
    -1766), (-1850, -566, 6263)),
    2, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0357 : BasePool := (.leaf ⟨((-185, -434, -6538), (2030,
    6215, -470), (6230, -2038, -41)), 2, 6, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0358 : BasePool := (.node gPool5p68_pool68_part_0356
    gPool5p68_pool68_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0359 : BasePool := (.leaf ⟨((-1177, 5950, 2486), (-1310,
    -2695, 5830), (6314, 550, 1673)), 3, 3, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0360 : BasePool := (.leaf ⟨((-4073, 5090, 686), (2450,
    2695,
    -5450), (-4514, -3130, -3577)), 4, 2, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0361 : BasePool := (.node gPool5p68_pool68_part_0359
    gPool5p68_pool68_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0362 : BasePool := (.node gPool5p68_pool68_part_0358
    gPool5p68_pool68_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0363 : BasePool := (.node gPool5p68_pool68_part_0355
    gPool5p68_pool68_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0364 : BasePool := (.leaf ⟨((55, -5390, 3730), (-6482,
    -599,
    -770), (974, -3682,
    -5335)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0365 : BasePool := (.leaf ⟨((6263, -1934, 50), (1234,
    3863,
    -5150), (1490, 4930, 4055)),
    3, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0366 : BasePool := (.node gPool5p68_pool68_part_0364
    gPool5p68_pool68_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0367 : BasePool := (.leaf ⟨((425, 3842, -5294), (-6350,
    -1031, -1258), (-1570, 5210,
    3655)), 2, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0368 : BasePool := (.leaf ⟨((-1303, -4954, -4090),
    (-5654,
    -1097, 3130), (-3050, 4150,
    -4055)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0369 : BasePool := (.node gPool5p68_pool68_part_0367
    gPool5p68_pool68_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0370 : BasePool := (.node gPool5p68_pool68_part_0366
    gPool5p68_pool68_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0371 : BasePool := (.leaf ⟨((-4087, -3166, 4030), (2434,
    3337, 5090),
    (-4510, 4670, -905)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0372 : BasePool := (.leaf ⟨((-1303, 4090, 4954), (-3050,
    4055, -4150),
    (-5654, -3130, 1097)), 4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0373 : BasePool := (.node gPool5p68_pool68_part_0371
    gPool5p68_pool68_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0374 : BasePool := (.leaf ⟨((-3865, 4270, 3130), (5102,
    4039, 790),
    (-1414, 2902, -5705)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0375 : BasePool := (.leaf ⟨((-5735, 170, -3170), (2822,
    3271, -4930), (1454,
    -5678, -2935)), 3, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0376 : BasePool := (.node gPool5p68_pool68_part_0374
    gPool5p68_pool68_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0377 : BasePool := (.node gPool5p68_pool68_part_0373
    gPool5p68_pool68_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0378 : BasePool := (.node gPool5p68_pool68_part_0370
    gPool5p68_pool68_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0379 : BasePool := (.node gPool5p68_pool68_part_0363
    gPool5p68_pool68_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0380 : BasePool := (.node gPool5p68_pool68_part_0348
    gPool5p68_pool68_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0381 : BasePool := (.node gPool5p68_pool68_part_0317
    gPool5p68_pool68_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0382 : BasePool := (.leaf ⟨((-3929,
    -4570, 2578), (-422, -2935, -5846), (5230, -3670, 1465)), 3, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0383 : BasePool := (.leaf ⟨((-1015,
    -770, 6430), (6446, 505, 1078), (-622, 6490, 679)), 4, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0384 : BasePool := (.node gPool5p68_pool68_part_0382
    gPool5p68_pool68_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0385 : BasePool := (.leaf ⟨((-1367,
    6410, -106), (250, -55, -6550), (-6406, -1370, -233)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0386 : BasePool := (.leaf ⟨((2695, 550,
    5950), (2890, 5593, -1826), (-5230, 3374, 2057)), 1, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0387 : BasePool := (.node gPool5p68_pool68_part_0385
    gPool5p68_pool68_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0388 : BasePool := (.node gPool5p68_pool68_part_0384
    gPool5p68_pool68_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0389 : BasePool := (.leaf ⟨((387,
    -600, -6516), (-216, -6525, 588), (-6540, 180, -405)), 0, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0390 : BasePool := (.leaf ⟨((-3383, 1870,
    -5294), (-5570, -1895, 2890), (-706, 5990, 2567)), 1, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0391 : BasePool := (.node gPool5p68_pool68_part_0389
    gPool5p68_pool68_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0392 : BasePool := (.leaf ⟨((4135,
    4906, 1342), (-4730, 4345, -1310), (-1870, -142, 6281)), 1, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0393 : BasePool := (.leaf ⟨((-455, 3490,
    5530), (-4430, 3913, -2834), (-4810, -3934, 2087)), 1, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0394 : BasePool := (.node gPool5p68_pool68_part_0392
    gPool5p68_pool68_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0395 : BasePool := (.node gPool5p68_pool68_part_0391
    gPool5p68_pool68_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0396 : BasePool := (.node gPool5p68_pool68_part_0388
    gPool5p68_pool68_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0397 : BasePool := (.leaf ⟨((-3305, -3170, -4690), (1246,
    -5705, 2978), (-5522, 610, 3479)), 2, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0398 : BasePool := (.leaf ⟨((3767, -2170, 4906), (-790,
    5705, 3130), (-5306, -2390, 3017)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0399 : BasePool := (.node gPool5p68_pool68_part_0397
    gPool5p68_pool68_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0400 : BasePool := (.leaf ⟨((919, 6490, -58), (6442,
    -905,
    806), (790, -170, -6505)), 2, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0401 : BasePool := (.leaf ⟨((-4105,
    1190, -4970), (-4438, -3991, 2710), (-2534, 5062, 3305)), 2, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0402 : BasePool := (.node gPool5p68_pool68_part_0400
    gPool5p68_pool68_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0403 : BasePool := (.node gPool5p68_pool68_part_0399
    gPool5p68_pool68_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0404 : BasePool := (.leaf ⟨((1175, -898, -6386), (-3250,
    -5689, 202), (-5570, 3130, -1465)), 2, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0405 : BasePool := (.leaf ⟨((1465, -3130, -5570), (202,
    -5689, 3250), (-6386, -898, -1175)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0406 : BasePool := (.node gPool5p68_pool68_part_0404
    gPool5p68_pool68_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0407 : BasePool := (.leaf ⟨((-6185, -2170, 70), (1834,
    -5335, -3338), (1162, -3130, 5641)), 3, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0408 : BasePool := (.leaf ⟨((-457, 4990, 4226), (-5630,
    -2455, 2290), (3326, -3470, 4457)), 3, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0409 : BasePool := (.node gPool5p68_pool68_part_0407
    gPool5p68_pool68_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0410 : BasePool := (.node gPool5p68_pool68_part_0406
    gPool5p68_pool68_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0411 : BasePool := (.node gPool5p68_pool68_part_0403
    gPool5p68_pool68_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0412 : BasePool := (.node gPool5p68_pool68_part_0396
    gPool5p68_pool68_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0413 : BasePool := (.leaf ⟨((-5321, -2578, -2830),
    (-2350,
    6025, -1070), (3022, 146,
    -5815)), 4, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0414 : BasePool := (.leaf ⟨((-1993, 2710, 5626), (1450,
    5945, -2350), (-6074, 530,
    -2407)), 4, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0415 : BasePool := (.node gPool5p68_pool68_part_0413
    gPool5p68_pool68_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0416 : BasePool := (.leaf ⟨((-3319, 5558, 1030), (2890,
    2695, -5230), (-4858,
    -2194, -3815)), 2, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0417 : BasePool := (.leaf ⟨((-3367, 5390, 1606), (2750,
    -55,
    5950), (4906, 3730,
    -2233)), 2, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0418 : BasePool := (.node gPool5p68_pool68_part_0416
    gPool5p68_pool68_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0419 : BasePool := (.node gPool5p68_pool68_part_0415
    gPool5p68_pool68_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0420 : BasePool := (.leaf ⟨((-4535, 170, -4730), (3418,
    4649, -3110),
    (3274, -4618, -3305)), 3, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0421 : BasePool := (.leaf ⟨((-887, -3050, 5734), (-3050,
    5305, 2350),
    (-5734, -2350, -2137)), 1, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0422 : BasePool := (.node gPool5p68_pool68_part_0420
    gPool5p68_pool68_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0423 : BasePool := (.leaf ⟨((-1993, -2710, 5626), (-1450,
    5945,
    2350), (-6074, -530, -2407)), 2, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0424 : BasePool := (.leaf ⟨((-1337, 5134, 3850), (6334,
    1687, -50),
    (-1030, 3710, -5305)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0425 : BasePool := (.node gPool5p68_pool68_part_0423
    gPool5p68_pool68_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0426 : BasePool := (.node gPool5p68_pool68_part_0422
    gPool5p68_pool68_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0427 : BasePool := (.node gPool5p68_pool68_part_0419
    gPool5p68_pool68_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0428 : BasePool := (.leaf ⟨((-503, 5830, -2954),
    (1030, -2855, -5810), (-6454, -910, -697)), 1, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0429 : BasePool := (.leaf ⟨((3367, -2750, 4906), (5390,
    -55, -3730), (1606, 5950, 2233)), 1, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0430 : BasePool := (.node gPool5p68_pool68_part_0428
    gPool5p68_pool68_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0431 : BasePool := (.leaf ⟨((-3911, -2302, 4730), (3170,
    -5735, -170), (4198, 2186, 4535)), 4, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0432 : BasePool := (.leaf ⟨((2935, 4286, 3998), (-5630,
    3305,
    590), (-1630, -3698, 5161)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0433 : BasePool := (.node gPool5p68_pool68_part_0431
    gPool5p68_pool68_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0434 : BasePool := (.node gPool5p68_pool68_part_0430
    gPool5p68_pool68_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0435 : BasePool := (.leaf ⟨((-553, 6530, 146), (4690,
    295, 4570), (4546, 490, -4697)), 1, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0436 : BasePool := (.leaf ⟨((1751, -4790, 4118), (-4618,
    1945,
    4226), (-4310, -4030, -2855)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0437 : BasePool := (.node gPool5p68_pool68_part_0435
    gPool5p68_pool68_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0438 : BasePool := (.leaf ⟨((1511, 6202, 1490), (4970,
    -185, -4270), (-3998, 2114, -4745)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0439 : BasePool := (.leaf ⟨((4105, 2030, 4690), (2030,
    4873,
    -3886), (-4690, 3886, 2423)), 3, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0440 : BasePool := (.node gPool5p68_pool68_part_0438
    gPool5p68_pool68_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0441 : BasePool := (.node gPool5p68_pool68_part_0437
    gPool5p68_pool68_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0442 : BasePool := (.node gPool5p68_pool68_part_0434
    gPool5p68_pool68_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0443 : BasePool := (.node gPool5p68_pool68_part_0427
    gPool5p68_pool68_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0444 : BasePool := (.node gPool5p68_pool68_part_0412
    gPool5p68_pool68_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0445 : BasePool := (.leaf ⟨((-4457, -3326, 3470), (-4226,
    457, -4990), (2290, -5630, -2455)), 2, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0446 : BasePool := (.leaf ⟨((3305, 1730, 5390), (350,
    6167,
    -2194), (-5650, 1394, 3017)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0447 : BasePool := (.node gPool5p68_pool68_part_0445
    gPool5p68_pool68_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0448 : BasePool := (.leaf ⟨((-1225, 1070, -6350), (-6146,
    1735, 1478), (1922, 6230, 679)), 2, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0449 : BasePool := (.leaf ⟨((-3625, -1078, -5354), (4250,
    3479, -3578), (3430, -5450, -1225)), 2, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0450 : BasePool := (.node gPool5p68_pool68_part_0448
    gPool5p68_pool68_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0451 : BasePool := (.node gPool5p68_pool68_part_0447
    gPool5p68_pool68_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0452 : BasePool := (.leaf ⟨((2519, 142, -6050), (-3470,
    -5335, -1570), (-4958, 3806, -1975)), 4, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0453 : BasePool := (.leaf ⟨((-5095, 4090, -530), (4118,
    4999, -1010), (-226, -1118, -6455)), 4, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0454 : BasePool := (.node gPool5p68_pool68_part_0452
    gPool5p68_pool68_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0455 : BasePool := (.leaf ⟨((5161, -3250, 2402), (302,
    -3575, -5486), (4030, 4430, -2665)), 4, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0456 : BasePool := (.leaf ⟨((1895, 118, 6274), (2890,
    5801,
    -982), (-5570, 3050, 1625)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0457 : BasePool := (.node gPool5p68_pool68_part_0455
    gPool5p68_pool68_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0458 : BasePool := (.node gPool5p68_pool68_part_0454
    gPool5p68_pool68_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0459 : BasePool := (.node gPool5p68_pool68_part_0451
    gPool5p68_pool68_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0460 : BasePool := (.leaf ⟨((6025, -2266, 1238), (1430,
    5545, 3190), (-2150, -2662, 5591)), 4, 6,
    20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0461 : BasePool := (.leaf ⟨((477, 5040, 4164), (-3936,
    3555,
    -3852), (-5220, -2220, 3285)), 0, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0462 : BasePool := (.node gPool5p68_pool68_part_0460
    gPool5p68_pool68_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0463 : BasePool := (.leaf ⟨((4615, -1430, 4430), (-554,
    6025, 2522), (-4622, -2150, 4121)), 2, 3, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0464 : BasePool := (.leaf ⟨((4055, 1394, -4958), (-4930,
    -775, -4250), (-1490, 6358, 569)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0465 : BasePool := (.node gPool5p68_pool68_part_0463
    gPool5p68_pool68_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0466 : BasePool := (.node gPool5p68_pool68_part_0462
    gPool5p68_pool68_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0467 : BasePool := (.leaf ⟨((695, -3250, 5650), (2270,
    5447,
    2854), (-6110, 1654, 1703)), 2, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0468 : BasePool := (.leaf ⟨((5495, 2710, -2330), (-2902,
    889, -5810), (-2086, 5902, 1945)), 4, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0469 : BasePool := (.node gPool5p68_pool68_part_0467
    gPool5p68_pool68_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0470 : BasePool := (.leaf ⟨((-5335, 2854, -2522), (-3530,
    -5335, 1430), (-1430, 2522, 5879)), 4, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0471 : BasePool := (.leaf ⟨((3527, 4970, 2414), (-4970,
    4105, -1190), (-2414, -1190, 5977)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0472 : BasePool := (.node gPool5p68_pool68_part_0470
    gPool5p68_pool68_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0473 : BasePool := (.node gPool5p68_pool68_part_0469
    gPool5p68_pool68_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0474 : BasePool := (.node gPool5p68_pool68_part_0466
    gPool5p68_pool68_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0475 : BasePool := (.node gPool5p68_pool68_part_0459
    gPool5p68_pool68_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0476 : BasePool := (.leaf ⟨((-4105, 2030, 4690), (-3934,
    -5095, -1238), (3262, -3590,
    4409)), 2, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0477 : BasePool := (.leaf ⟨((-697, 2954, -5810), (6454,
    -503, -1030), (-910, -5830,
    -2855)), 2, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0478 : BasePool := (.node gPool5p68_pool68_part_0476
    gPool5p68_pool68_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0479 : BasePool := (.leaf ⟨((-1225, 6350, -1070), (1922,
    -679, -6230), (-6146,
    -1478, -1735)), 2, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0480 : BasePool := (.leaf ⟨((-3815, 1030, -5230), (-746,
    6265, 1778), (5278, 1630,
    -3529)), 2, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0481 : BasePool := (.node gPool5p68_pool68_part_0479
    gPool5p68_pool68_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0482 : BasePool := (.node gPool5p68_pool68_part_0478
    gPool5p68_pool68_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0483 : BasePool := (.leaf ⟨((-4585, -1918, -4274), (4670,
    -1399, -4382),
    (370, -6110, 2345)), 2, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0484 : BasePool := (.leaf ⟨((-2115, 1944, 5892), (-4920,
    3267, -2844), (-3780,
    -5340, 405)), 0, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0485 : BasePool := (.node gPool5p68_pool68_part_0483
    gPool5p68_pool68_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0486 : BasePool := (.leaf ⟨((-1609, 3638, 5210), (-5770,
    1415, -2770),
    (-2662, -5266, 2855)), 1, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0487 : BasePool := (.leaf ⟨((-3337, 5090, -2434), (4670,
    905, -4510),
    (-3166, -4030, -4087)), 1, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0488 : BasePool := (.node gPool5p68_pool68_part_0486
    gPool5p68_pool68_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0489 : BasePool := (.node gPool5p68_pool68_part_0485
    gPool5p68_pool68_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0490 : BasePool := (.node gPool5p68_pool68_part_0482
    gPool5p68_pool68_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0491 : BasePool := (.leaf ⟨((-5335, -2854, 2522),
    (3530, -5335, 1430), (1430, 2522, 5879)), 1, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0492 : BasePool := (.leaf ⟨((6025, 2266, -1238), (-1430,
    5545, 3190), (2150, -2662, 5591)), 1, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0493 : BasePool := (.node gPool5p68_pool68_part_0491
    gPool5p68_pool68_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0494 : BasePool := (.leaf ⟨((-1225, 2150, 6070), (4438,
    4759, -790), (-4666, 3962, -2345)), 2, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0495 : BasePool := (.leaf ⟨((359, -2638, -5990), (-5630,
    2935,
    -1630), (3338, 5234, -2105)), 2, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0496 : BasePool := (.node gPool5p68_pool68_part_0494
    gPool5p68_pool68_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0497 : BasePool := (.node gPool5p68_pool68_part_0493
    gPool5p68_pool68_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0498 : BasePool := (.leaf ⟨((-4361, -4550, 1802),
    (-902, -1625, -6286), (4810, -4430, 455)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0499 : BasePool := (.leaf ⟨((377, 1430, -6386), (3190,
    5545, 1430), (5714, -3190, -377)), 2, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0500 : BasePool := (.node gPool5p68_pool68_part_0498
    gPool5p68_pool68_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0501 : BasePool := (.leaf ⟨((4681, -1958, -4150),
    (-3590, -5255, -1570), (-2858, 3394, -4825)), 2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0502 : BasePool := (.leaf ⟨((919, 58, -6490), (-790,
    -6505, -170), (-6442, 806, -905)), 2, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0503 : BasePool := (.node gPool5p68_pool68_part_0501
    gPool5p68_pool68_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0504 : BasePool := (.node gPool5p68_pool68_part_0500
    gPool5p68_pool68_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0505 : BasePool := (.node gPool5p68_pool68_part_0497
    gPool5p68_pool68_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0506 : BasePool := (.node gPool5p68_pool68_part_0490
    gPool5p68_pool68_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0507 : BasePool := (.node gPool5p68_pool68_part_0475
    gPool5p68_pool68_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0508 : BasePool := (.node gPool5p68_pool68_part_0444
    gPool5p68_pool68_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0509 : BasePool := (.node gPool5p68_pool68_part_0381
    gPool5p68_pool68_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p68_pool68_part_0510 : BasePool := (.node gPool5p68_pool68_part_0254
    gPool5p68_pool68_part_0509)

/-- Generated certificate root. -/
noncomputable def pool68 : BasePool := gPool5p68_pool68_part_0510

theorem pool68_ok : poolValid 19 23 dirs19 dirs23 pool68 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
