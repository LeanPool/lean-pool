/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p19 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool19` for the quad geo pool5p19 case. -/
noncomputable abbrev gPool5p19_pool19_part_0000 : BasePool := (.leaf ⟨((3689, 1802, -5110), (470,
    -6265, -1870), (-5398, 686, -3655)), 1, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0001 : BasePool := (.leaf ⟨((-841, 5762, -3010), (-3010,
    2345,
    5330), (5762, 2066, 2345)), 1, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0002 : BasePool := (.node gPool5p19_pool19_part_0000
    gPool5p19_pool19_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0003 : BasePool := (.leaf ⟨((-4999, -4030, -1318),
    (-2882,
    1735, 5626), (-3110, 4870, -3095)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0004 : BasePool := (.leaf ⟨((71, 6050, 2522), (-5122,
    1625,
    -3754), (-4090, -1930, 4745)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0005 : BasePool := (.node gPool5p19_pool19_part_0003
    gPool5p19_pool19_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0006 : BasePool := (.node gPool5p19_pool19_part_0002
    gPool5p19_pool19_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0007 : BasePool := (.leaf ⟨((-4345, 4730, 1310),
    (-4906, -4135, -1342), (-142, -1870, 6281)), 1, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0008 : BasePool := (.leaf ⟨((3529, 1630, 5278),
    (-1778, 6265, -746), (-5230, -1030, 3815)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0009 : BasePool := (.node gPool5p19_pool19_part_0007
    gPool5p19_pool19_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0010 : BasePool := (.leaf ⟨((-4345, -2830,
    4010), (3886, -5255, 502), (2998, 2710, 5161)), 1, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0011 : BasePool := (.leaf ⟨((-3143, -5726, 550),
    (5426, -2743, 2450), (-1910, 1630, 6055)), 1, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0012 : BasePool := (.node gPool5p19_pool19_part_0010
    gPool5p19_pool19_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0013 : BasePool := (.node gPool5p19_pool19_part_0009
    gPool5p19_pool19_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0014 : BasePool := (.node gPool5p19_pool19_part_0006
    gPool5p19_pool19_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0015 : BasePool := (.leaf ⟨((-2665, -4030, 4430), (-2402,
    5161, 3250), (-5486, -302, -3575)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0016 : BasePool := (.leaf ⟨((-2809, 5762, 1370), (-2290,
    -2455, 5630), (5462, 1934, 3065)), 1, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0017 : BasePool := (.node gPool5p19_pool19_part_0015
    gPool5p19_pool19_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0018 : BasePool := (.leaf ⟨((-4265, -3746, -3278),
    (-4430,
    4825, 250), (2270, 2378, -5671)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0019 : BasePool := (.leaf ⟨((5705, 2510, 2030), (3170,
    -3577, -4486), (-610, 4886, -4327)), 1, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0020 : BasePool := (.node gPool5p19_pool19_part_0018
    gPool5p19_pool19_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0021 : BasePool := (.node gPool5p19_pool19_part_0017
    gPool5p19_pool19_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0022 : BasePool := (.leaf ⟨((-905, -4670, 4510), (-5090,
    3337, 2434), (-4030, -3166, -4087)), 1, 6, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0023 : BasePool := (.leaf ⟨((-4055, -5150, -50), (-50,
    103,
    -6554), (5150, -4054, -103)), 1, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0024 : BasePool := (.node gPool5p19_pool19_part_0022
    gPool5p19_pool19_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0025 : BasePool := (.leaf ⟨((5623, 3214, 1010), (-2414,
    2473, 5570), (2350, -5150, 3305)), 2, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0026 : BasePool := (.leaf ⟨((-6263, -1850, 566), (790,
    -695,
    6470), (-1766, 6250, 887)), 2, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0027 : BasePool := (.node gPool5p19_pool19_part_0025
    gPool5p19_pool19_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0028 : BasePool := (.node gPool5p19_pool19_part_0024
    gPool5p19_pool19_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0029 : BasePool := (.node gPool5p19_pool19_part_0021
    gPool5p19_pool19_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0030 : BasePool := (.node gPool5p19_pool19_part_0014
    gPool5p19_pool19_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0031 : BasePool := (.leaf ⟨((1049, 6470, 82), (-6218,
    985,
    1826), (1790, -370, 6295)), 2, 2,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0032 : BasePool := (.leaf ⟨((-3481, -1030, 5458), (5542,
    -215, 3494), (-370, 6470, 985)), 2, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0033 : BasePool := (.node gPool5p19_pool19_part_0031
    gPool5p19_pool19_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0034 : BasePool := (.leaf ⟨((-455, 3490, -5530), (-4430,
    3913, 2834), (4810, 3934, 2087)), 2, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0035 : BasePool := (.leaf ⟨((-3625, -5458, -194), (-2350,
    1769, -5858), (4930, -3170, -2935)), 2, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0036 : BasePool := (.node gPool5p19_pool19_part_0034
    gPool5p19_pool19_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0037 : BasePool := (.node gPool5p19_pool19_part_0033
    gPool5p19_pool19_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0038 : BasePool := (.leaf ⟨((775, 4222, -4954), (2350,
    4471,
    4178), (6070, -2270, -985)), 2, 5, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0039 : BasePool := (.leaf ⟨((-2585, 4846, 3578), (3730,
    4345, -3190), (-4730, 778, -4471)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0040 : BasePool := (.node gPool5p19_pool19_part_0038
    gPool5p19_pool19_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0041 : BasePool := (.leaf ⟨((-5945, 2050, 1850), (-2750,
    -4793, -3526), (250, -3974, 5207)), 2, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0042 : BasePool := (.leaf ⟨((-6185, -1358, 1694), (-2030,
    5431, -3058), (-770, -3410, -5545)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0043 : BasePool := (.node gPool5p19_pool19_part_0041
    gPool5p19_pool19_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0044 : BasePool := (.node gPool5p19_pool19_part_0040
    gPool5p19_pool19_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0045 : BasePool := (.node gPool5p19_pool19_part_0037
    gPool5p19_pool19_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0046 : BasePool := (.leaf ⟨((4105, 4690, 2030), (-4690,
    2423, 3886), (2030, -3886, 4873)),
    2, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0047 : BasePool := (.leaf ⟨((-5977, -86, 2690), (2186,
    -3977, 4730), (1570, 5210, 3655)), 3, 1, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0048 : BasePool := (.node gPool5p19_pool19_part_0046
    gPool5p19_pool19_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0049 : BasePool := (.leaf ⟨((-6215, -1570, -1370), (1342,
    281, -6410), (1594, -6358, 55)), 3, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0050 : BasePool := (.leaf ⟨((6343, 674, 1510), (-926,
    6407,
    1030), (-1370, -1210, 6295)), 3, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0051 : BasePool := (.node gPool5p19_pool19_part_0049
    gPool5p19_pool19_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0052 : BasePool := (.node gPool5p19_pool19_part_0048
    gPool5p19_pool19_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0053 : BasePool := (.leaf ⟨((-2105, 5990, 1630), (3338,
    -359, 5630), (5234, 2638, -2935)), 3, 4, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0054 : BasePool := (.leaf ⟨((-1945, 6046, 1622), (-3470,
    -2455, 4990), (5210, 622, 3929)), 3, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0055 : BasePool := (.node gPool5p19_pool19_part_0053
    gPool5p19_pool19_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0056 : BasePool := (.leaf ⟨((-345, 6210, -2070), (6210,
    -345, -2070), (-2070, -2070, -5865)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0057 : BasePool := (.leaf ⟨((2185, 4370, -4370), (-6118,
    2185, -874), (874, 4370, 4807)), 3, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0058 : BasePool := (.node gPool5p19_pool19_part_0056
    gPool5p19_pool19_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0059 : BasePool := (.node gPool5p19_pool19_part_0055
    gPool5p19_pool19_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0060 : BasePool := (.node gPool5p19_pool19_part_0052
    gPool5p19_pool19_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0061 : BasePool := (.node gPool5p19_pool19_part_0045
    gPool5p19_pool19_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0062 : BasePool := (.node gPool5p19_pool19_part_0030
    gPool5p19_pool19_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0063 : BasePool := (.leaf ⟨((2875, 4600, 3680), (-4600,
    -805, 4600), (3680,
    -4600, 2875)), 2, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0064 : BasePool := (.leaf ⟨((-855, -3990, 5130), (2394,
    4617, 3990), (-6042, 2394,
    855)), 0, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0065 : BasePool := (.node gPool5p19_pool19_part_0063
    gPool5p19_pool19_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0066 : BasePool := (.leaf ⟨((-5605, -3040, 1520), (608,
    -3781, -5320), (3344, -4408,
    3515)), 1, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0067 : BasePool := (.leaf ⟨((-1735, 6230, 1070), (-4030,
    -1945, 4790), (4870, 610, 4345)),
    1, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0068 : BasePool := (.node gPool5p19_pool19_part_0066
    gPool5p19_pool19_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0069 : BasePool := (.node gPool5p19_pool19_part_0065
    gPool5p19_pool19_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0070 : BasePool := (.leaf ⟨((-3065, 5770, 530), (4670,
    2105,
    4090), (3430, 2290,
    -5095)), 2, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0071 : BasePool := (.leaf ⟨((-805, 4600, -4600), (-920,
    -4669, -4508), (-6440, 92, 1219)),
    3, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0072 : BasePool := (.node gPool5p19_pool19_part_0070
    gPool5p19_pool19_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0073 : BasePool := (.leaf ⟨((-4265, -2270, -4430), (1030,
    5305, -3710), (4870, -3110,
    -3095)), 1, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0074 : BasePool := (.leaf ⟨((4579, 4180, 2128), (3572,
    -5035, 2204), (3040, -380, -5795)),
    1, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0075 : BasePool := (.node gPool5p19_pool19_part_0073
    gPool5p19_pool19_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0076 : BasePool := (.node gPool5p19_pool19_part_0072
    gPool5p19_pool19_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0077 : BasePool := (.node gPool5p19_pool19_part_0069
    gPool5p19_pool19_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0078 : BasePool := (.leaf ⟨((-185, -4970, 4270), (-2030,
    4105, 4690),
    (-6230, -1190, -1655)), 1, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0079 : BasePool := (.leaf ⟨((-3051, 5220, 2532), (-5340,
    -3645, 1080),
    (2268, -1560, 5949)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0080 : BasePool := (.node gPool5p19_pool19_part_0078
    gPool5p19_pool19_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0081 : BasePool := (.leaf ⟨((2085, 4248, -4536), (6120,
    -2235, 720),
    (-1080, -4464, -4677)), 0, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0082 : BasePool := (.leaf ⟨((765, 5448, -3564), (-1080,
    3645, 5340), (6420,
    -36, 1323)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0083 : BasePool := (.node gPool5p19_pool19_part_0081
    gPool5p19_pool19_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0084 : BasePool := (.node gPool5p19_pool19_part_0080
    gPool5p19_pool19_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0085 : BasePool := (.leaf ⟨((2205, -5760, -2220), (-2640,
    1251,
    -5868), (5580, 2868, -1899)), 0, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0086 : BasePool := (.leaf ⟨((-1155, 5580, -3240), (5580,
    -789,
    -3348), (-3240, -3348, -4611)), 0, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0087 : BasePool := (.node gPool5p19_pool19_part_0085
    gPool5p19_pool19_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0088 : BasePool := (.leaf ⟨((-3527, -2414, -4970), (2414,
    -5977, 1190), (-4970, -1190, 4105)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0089 : BasePool := (.leaf ⟨((-6055, -2050, -1450),
    (-2510,
    5047, 3346), (70, 3646, -5447)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0090 : BasePool := (.node gPool5p19_pool19_part_0088
    gPool5p19_pool19_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0091 : BasePool := (.node gPool5p19_pool19_part_0087
    gPool5p19_pool19_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0092 : BasePool := (.node gPool5p19_pool19_part_0084
    gPool5p19_pool19_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0093 : BasePool := (.node gPool5p19_pool19_part_0077
    gPool5p19_pool19_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0094 : BasePool := (.leaf ⟨((2105,
    4898, -3814), (-6190, 1961, -898), (470, 3890, 5255)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0095 : BasePool := (.leaf ⟨((455, -6430,
    1190), (-6110, 7, 2374), (-2330, -1274, -5993)), 1, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0096 : BasePool := (.node gPool5p19_pool19_part_0094
    gPool5p19_pool19_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0097 : BasePool := (.leaf ⟨((-6265, 686,
    -1802), (-1870, -3655, 5110), (-470, 5398, 3689)), 2, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0098 : BasePool := (.leaf ⟨((2855, 5210, 2770),
    (-4310, 3943, -2974), (-4030, -526, 5143)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0099 : BasePool := (.node gPool5p19_pool19_part_0097
    gPool5p19_pool19_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0100 : BasePool := (.node gPool5p19_pool19_part_0096
    gPool5p19_pool19_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0101 : BasePool := (.leaf ⟨((-805,
    920, -6440), (-6440, 805, 920), (920, 6440, 805)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0102 : BasePool := (.leaf ⟨((1955, -5060, 3680),
    (5980, 2645, 460), (-1840, 3220, 5405)), 3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0103 : BasePool := (.node gPool5p19_pool19_part_0101
    gPool5p19_pool19_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0104 : BasePool := (.leaf ⟨((-805, 4600, -4600),
    (-4600, 2875, 3680), (4600, 3680, 2875)), 3, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0105 : BasePool := (.leaf ⟨((-5405, -460, 3680), (-3220,
    -2645, -5060), (1840, -5980, 1955)), 4, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0106 : BasePool := (.node gPool5p19_pool19_part_0104
    gPool5p19_pool19_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0107 : BasePool := (.node gPool5p19_pool19_part_0103
    gPool5p19_pool19_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0108 : BasePool := (.node gPool5p19_pool19_part_0100
    gPool5p19_pool19_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0109 : BasePool := (.leaf ⟨((-5175,
    3450, 2070), (-4002, -4761, -2070), (414, -2898, 5865)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0110 : BasePool := (.leaf ⟨((-5175, -3726,
    -1518), (2070, -345, -6210), (3450, -5382, 1449)), 0, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0111 : BasePool := (.node gPool5p19_pool19_part_0109
    gPool5p19_pool19_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0112 : BasePool := (.leaf ⟨((345, -3726,
    5382), (-2070, -5175, -3450), (6210, -1518, -1449)), 0, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0113 : BasePool := (.leaf ⟨((4761, 2070,
    4002), (-2898, 5865, 414), (-3450, -2070, 5175)), 0, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0114 : BasePool := (.node gPool5p19_pool19_part_0112
    gPool5p19_pool19_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0115 : BasePool := (.node gPool5p19_pool19_part_0111
    gPool5p19_pool19_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0116 : BasePool := (.leaf ⟨((5865, 2898, 414), (-2070,
    4761,
    -4002), (-2070, 3450, 5175)), 0, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0117 : BasePool := (.leaf ⟨((3591,
    -3990, 3762), (5130, 855, -3990), (1938, 5130, 3591)), 0, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0118 : BasePool := (.node gPool5p19_pool19_part_0116
    gPool5p19_pool19_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0119 : BasePool := (.leaf ⟨((-855,
    -5130, 3990), (6042, 855, 2394), (-2394, 3990, 4617)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0120 : BasePool := (.leaf ⟨((-3611, -4048,
    -3680), (4048, 989, -5060), (3680, -5060, 1955)), 3, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0121 : BasePool := (.node gPool5p19_pool19_part_0119
    gPool5p19_pool19_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0122 : BasePool := (.node gPool5p19_pool19_part_0118
    gPool5p19_pool19_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0123 : BasePool := (.node gPool5p19_pool19_part_0115
    gPool5p19_pool19_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0124 : BasePool := (.node gPool5p19_pool19_part_0108
    gPool5p19_pool19_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0125 : BasePool := (.node gPool5p19_pool19_part_0093
    gPool5p19_pool19_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0126 : BasePool := (.node gPool5p19_pool19_part_0062
    gPool5p19_pool19_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0127 : BasePool := (.leaf ⟨((5957, 1840, -2024), (2576,
    -5405, 2668), (-920, -3220, -5635)),
    4, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0128 : BasePool := (.leaf ⟨((-5819, -1840, -2392),
    (-1840,
    -1955, 5980), (-2392, 5980, 1219)), 4, 2,
    20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0129 : BasePool := (.node gPool5p19_pool19_part_0127
    gPool5p19_pool19_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0130 : BasePool := (.leaf ⟨((2645, -4508, -3956), (-3220,
    -4715, 3220), (-5060, 644, -4117)), 4,
    6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0131 : BasePool := (.leaf ⟨((-6435, -720, -1020), (720,
    2235, -6120), (1020, -6120, -2115)), 0, 0, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0132 : BasePool := (.node gPool5p19_pool19_part_0130
    gPool5p19_pool19_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0133 : BasePool := (.node gPool5p19_pool19_part_0129
    gPool5p19_pool19_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0134 : BasePool := (.leaf ⟨((-3555, 2700, -4800), (2700,
    -4125, -4320), (-4800, -4320,
    1125)), 0, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0135 : BasePool := (.leaf ⟨((-6187, -2116, 460), (-460,
    2645, 5980), (-2116, 5612, -2645)),
    2, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0136 : BasePool := (.node gPool5p19_pool19_part_0134
    gPool5p19_pool19_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0137 : BasePool := (.leaf ⟨((1955, -6256, -92), (-1840,
    -667, 6256), (-5980, -1840, -1955)),
    2, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0138 : BasePool := (.leaf ⟨((-2875, -184, -5888), (4600,
    -4163, -2116), (-3680, -5060, 1955)), 2,
    6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0139 : BasePool := (.node gPool5p19_pool19_part_0137
    gPool5p19_pool19_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0140 : BasePool := (.node gPool5p19_pool19_part_0136
    gPool5p19_pool19_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0141 : BasePool := (.node gPool5p19_pool19_part_0133
    gPool5p19_pool19_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0142 : BasePool := (.leaf ⟨((-6365, -608, 1444), (1520,
    -931, 6308), (-380,
    6460, 1045)), 1, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0143 : BasePool := (.leaf ⟨((3971, -3800, 3572), (1672,
    -3325, -5396), (4940, 4180,
    -1045)), 3, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0144 : BasePool := (.node gPool5p19_pool19_part_0142
    gPool5p19_pool19_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0145 : BasePool := (.leaf ⟨((-3781, 5320, 608), (4408,
    3515,
    -3344), (-3040, -1520,
    -5605)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0146 : BasePool := (.leaf ⟨((2603, -2660, 5396), (380,
    -5795, -3040), (6004, 1520,
    -2147)), 3, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0147 : BasePool := (.node gPool5p19_pool19_part_0145
    gPool5p19_pool19_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0148 : BasePool := (.node gPool5p19_pool19_part_0144
    gPool5p19_pool19_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0149 : BasePool := (.leaf ⟨((4579, -3040, -3572), (2128,
    5795, -2204),
    (4180, 380, 5035)), 3, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0150 : BasePool := (.leaf ⟨((-5635, -2668, 2024), (3220,
    -5405, 1840), (920,
    2576, 5957)), 1, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0151 : BasePool := (.node gPool5p19_pool19_part_0149
    gPool5p19_pool19_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0152 : BasePool := (.leaf ⟨((2755, -2660, 5320), (5852,
    2261, -1900), (-1064,
    5548, 3325)), 1, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0153 : BasePool := (.leaf ⟨((-5795, -2204, 2128), (-380,
    5035, 4180), (-3040, 3572,
    -4579)), 1, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0154 : BasePool := (.node gPool5p19_pool19_part_0152
    gPool5p19_pool19_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0155 : BasePool := (.node gPool5p19_pool19_part_0151
    gPool5p19_pool19_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0156 : BasePool := (.node gPool5p19_pool19_part_0148
    gPool5p19_pool19_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0157 : BasePool := (.node gPool5p19_pool19_part_0141
    gPool5p19_pool19_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0158 : BasePool := (.leaf ⟨((3325, -5396, 1672), (-4180,
    -1045, 4940), (-3800, -3572, -3971)), 1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0159 : BasePool := (.leaf ⟨((-1045, 4180, -4940), (5396,
    3325, 1672), (3572, -3800, -3971)), 4, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0160 : BasePool := (.node gPool5p19_pool19_part_0158
    gPool5p19_pool19_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0161 : BasePool := (.leaf ⟨((405, -4860, 4380), (180,
    4395, 4860), (-6540, -180, 405)), 0, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0162 : BasePool := (.leaf ⟨((5795, 1520, -2660), (1216,
    -6365,
    -988), (-2812, 380, -5909)), 2, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0163 : BasePool := (.node gPool5p19_pool19_part_0161
    gPool5p19_pool19_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0164 : BasePool := (.node gPool5p19_pool19_part_0160
    gPool5p19_pool19_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0165 : BasePool := (.leaf ⟨((5035, -4180, 380), (-3116,
    -3325, 4712), (-2812, -3800, -4541)), 4, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0166 : BasePool := (.leaf ⟨((3555, -2220, 5040), (5460,
    2205,
    -2880), (-720, 5760, 3045)), 0, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0167 : BasePool := (.node gPool5p19_pool19_part_0165
    gPool5p19_pool19_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0168 : BasePool := (.leaf ⟨((4579, 3572, 3040), (-4180,
    5035,
    380), (-2128, -2204, 5795)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0169 : BasePool := (.leaf ⟨((-1755, 3960, -4920), (-6120,
    195, 2340),
    (1560, 5220, 3645)), 0, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0170 : BasePool := (.node gPool5p19_pool19_part_0168
    gPool5p19_pool19_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0171 : BasePool := (.node gPool5p19_pool19_part_0167
    gPool5p19_pool19_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0172 : BasePool := (.node gPool5p19_pool19_part_0164
    gPool5p19_pool19_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0173 : BasePool := (.leaf ⟨((-2261, 2660, -5548),
    (-5852, -2755, 1064), (-1900, 5320, 3325)), 4, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0174 : BasePool := (.leaf ⟨((1625, -4550, 4430),
    (-5570, 1175, 3250), (-3050, -4570, -3575)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0175 : BasePool := (.node gPool5p19_pool19_part_0173
    gPool5p19_pool19_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0176 : BasePool := (.leaf ⟨((2935, -4930,
    -3170), (4570, -295, 4690), (-3670, -4310, 3305)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0177 : BasePool := (.leaf ⟨((-695, -3250, 5650),
    (-6250, 1945, 350), (-1850, -5350, -3305)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0178 : BasePool := (.node gPool5p19_pool19_part_0176
    gPool5p19_pool19_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0179 : BasePool := (.node gPool5p19_pool19_part_0175
    gPool5p19_pool19_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0180 : BasePool := (.leaf ⟨((-5335,
    -1430, -3530), (770, 5545, -3410), (3730, -3190, -4345)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0181 : BasePool := (.leaf ⟨((-4055, 5150,
    50), (4150, 3305, -3850), (-3050, -2350, -5305)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0182 : BasePool := (.node gPool5p19_pool19_part_0180
    gPool5p19_pool19_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0183 : BasePool := (.leaf ⟨((-6055, -70,
    2510), (-770, -6185, -2030), (2390, -2170, 5705)), 1, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0184 : BasePool := (.leaf ⟨((-5735, -170,
    -3170), (-530, 6505, 610), (3130, 790, -5705)), 1, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0185 : BasePool := (.node gPool5p19_pool19_part_0183
    gPool5p19_pool19_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0186 : BasePool := (.node gPool5p19_pool19_part_0182
    gPool5p19_pool19_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0187 : BasePool := (.node gPool5p19_pool19_part_0179
    gPool5p19_pool19_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0188 : BasePool := (.node gPool5p19_pool19_part_0172
    gPool5p19_pool19_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0189 : BasePool := (.node gPool5p19_pool19_part_0157
    gPool5p19_pool19_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0190 : BasePool := (.leaf ⟨((-5495, 3370, 1190), (-770,
    1015, -6430), (-3490, -5530, -455)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0191 : BasePool := (.leaf ⟨((3625, -4250, -3430), (4930,
    775, 4250), (-2350, -4930, 3625)), 2, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0192 : BasePool := (.node gPool5p19_pool19_part_0190
    gPool5p19_pool19_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0193 : BasePool := (.leaf ⟨((-3305, 5150, 2350), (-4150,
    -4055, 3050), (3850, 50, 5305)), 3, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0194 : BasePool := (.leaf ⟨((-5255, 3410, 1930), (2710,
    5495, -2330), (-2830, -1070, -5815)), 3, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0195 : BasePool := (.node gPool5p19_pool19_part_0193
    gPool5p19_pool19_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0196 : BasePool := (.node gPool5p19_pool19_part_0192
    gPool5p19_pool19_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0197 : BasePool := (.leaf ⟨((3305, -5630, 590), (-5530,
    -3065, 1730), (-1210, -1370, -6295)), 3, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0198 : BasePool := (.leaf ⟨((-425, -6250, 1930), (1570,
    -1975, -6050), (6350, 70, 1625)), 3, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0199 : BasePool := (.node gPool5p19_pool19_part_0197
    gPool5p19_pool19_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0200 : BasePool := (.leaf ⟨((295, -4930, 4310), (-4570,
    2935, 3670), (-4690, -3170, -3305)), 4, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0201 : BasePool := (.leaf ⟨((-1895, -1030, -6190), (1870,
    -6265, 470), (-5990, -1630, 2105)), 4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0202 : BasePool := (.node gPool5p19_pool19_part_0200
    gPool5p19_pool19_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0203 : BasePool := (.node gPool5p19_pool19_part_0199
    gPool5p19_pool19_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0204 : BasePool := (.node gPool5p19_pool19_part_0196
    gPool5p19_pool19_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0205 : BasePool := (.leaf ⟨((-6215, 470, 2030), (-1570,
    -5255, -3590), (1370, -3890, 5095)),
    4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0206 : BasePool := (.leaf ⟨((2781, -5892, 720), (-3492,
    -981, 5460), (-4800, -2700, -3555)), 0, 1,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0207 : BasePool := (.node gPool5p19_pool19_part_0205
    gPool5p19_pool19_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0208 : BasePool := (.leaf ⟨((5973, -1980, -1836), (36,
    4515,
    -4752), (2700, 4320, 4125)), 0, 2,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0209 : BasePool := (.leaf ⟨((-2205, 6048, -1236), (-1680,
    675, 6300), (5940, 2436, 1323)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0210 : BasePool := (.node gPool5p19_pool19_part_0208
    gPool5p19_pool19_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0211 : BasePool := (.node gPool5p19_pool19_part_0207
    gPool5p19_pool19_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0212 : BasePool := (.leaf ⟨((-5445, -600, 3600), (-2520,
    -4059, -4488), (2640, -5112, 3141)), 0, 6,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0213 : BasePool := (.leaf ⟨((2695, -5450, -2450), (5950,
    2695, 550), (550, -2450, 6055)), 1, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0214 : BasePool := (.node gPool5p19_pool19_part_0212
    gPool5p19_pool19_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0215 : BasePool := (.leaf ⟨((-2345, 3010, -5330), (-5110,
    -4105, -70), (-3370, 4130, 3815)), 1, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0216 : BasePool := (.leaf ⟨((3065, -5530, 1730), (-5630,
    -3305, -590), (1370, -1210, -6295)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0217 : BasePool := (.node gPool5p19_pool19_part_0215
    gPool5p19_pool19_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0218 : BasePool := (.node gPool5p19_pool19_part_0214
    gPool5p19_pool19_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0219 : BasePool := (.node gPool5p19_pool19_part_0211
    gPool5p19_pool19_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0220 : BasePool := (.node gPool5p19_pool19_part_0204
    gPool5p19_pool19_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0221 : BasePool := (.leaf ⟨((775, -4250, 4930), (4930,
    3625,
    2350), (-4250, 3430,
    3625)), 1, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0222 : BasePool := (.leaf ⟨((5095, -1370, -3890), (-2030,
    -6215, -470), (-3590, 1570,
    -5255)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0223 : BasePool := (.node gPool5p19_pool19_part_0221
    gPool5p19_pool19_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0224 : BasePool := (.leaf ⟨((-2695, 5090, -3130), (-2890,
    1895, 5570), (5230,
    3670, 1465)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0225 : BasePool := (.leaf ⟨((-5705, -3170, 610), (-3130,
    5735, 530), (-790, 170,
    -6505)), 1, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0226 : BasePool := (.node gPool5p19_pool19_part_0224
    gPool5p19_pool19_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0227 : BasePool := (.node gPool5p19_pool19_part_0223
    gPool5p19_pool19_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0228 : BasePool := (.leaf ⟨((-1735, 1070, -6230), (4870,
    4345, -610),
    (4030, -4790, -1945)), 2, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0229 : BasePool := (.leaf ⟨((4345, -3410, 3530), (3190,
    5545, 1430), (-3730,
    770, 5335)), 2, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0230 : BasePool := (.node gPool5p19_pool19_part_0228
    gPool5p19_pool19_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0231 : BasePool := (.leaf ⟨((295, 490, 6530), (-1010,
    -6455,
    530), (6470,
    -1030, -215)), 2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0232 : BasePool := (.leaf ⟨((2105, -5770, 2290), (-4670,
    -3065, -3430), (4090,
    -530, -5095)), 2, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0233 : BasePool := (.node gPool5p19_pool19_part_0231
    gPool5p19_pool19_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0234 : BasePool := (.node gPool5p19_pool19_part_0230
    gPool5p19_pool19_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0235 : BasePool := (.node gPool5p19_pool19_part_0227
    gPool5p19_pool19_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0236 : BasePool := (.leaf ⟨((-1415, 2770, -5770), (6070,
    2455, -310), (2030, -5410, -3095)), 2, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0237 : BasePool := (.leaf ⟨((-1655, 1190, -6230), (-4690,
    4105, 2030), (4270, 4970, -185)), 3, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0238 : BasePool := (.node gPool5p19_pool19_part_0236
    gPool5p19_pool19_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0239 : BasePool := (.leaf ⟨((185, -6230, 2030), (-4270,
    -1655, -4690), (4970, -1190, -4105)), 3, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0240 : BasePool := (.leaf ⟨((2455, -1030, 5990), (4670,
    -3815, -2570), (3890, 5230, -695)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0241 : BasePool := (.node gPool5p19_pool19_part_0239
    gPool5p19_pool19_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0242 : BasePool := (.node gPool5p19_pool19_part_0238
    gPool5p19_pool19_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0243 : BasePool := (.leaf ⟨((-1975, 1570,
    -6050), (-6250, -425, 1930), (70, 6350, 1625)), 4, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0244 : BasePool := (.leaf ⟨((-4989, 1548, 3960),
    (3852, -939, 5220), (1800, 6300, -195)), 0, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0245 : BasePool := (.node gPool5p19_pool19_part_0243
    gPool5p19_pool19_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0246 : BasePool := (.leaf ⟨((-3771, 4272, -3240),
    (-5328, -3429, 1680), (-600, 3600, 5445)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0247 : BasePool := (.leaf ⟨((-6435, 1020, -720), (-36,
    3627, 5460), (1248, 5364, -3555)), 0, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0248 : BasePool := (.node gPool5p19_pool19_part_0246
    gPool5p19_pool19_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0249 : BasePool := (.node gPool5p19_pool19_part_0245
    gPool5p19_pool19_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0250 : BasePool := (.node gPool5p19_pool19_part_0242
    gPool5p19_pool19_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0251 : BasePool := (.node gPool5p19_pool19_part_0235
    gPool5p19_pool19_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0252 : BasePool := (.node gPool5p19_pool19_part_0220
    gPool5p19_pool19_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0253 : BasePool := (.node gPool5p19_pool19_part_0189
    gPool5p19_pool19_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0254 : BasePool := (.node gPool5p19_pool19_part_0126
    gPool5p19_pool19_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0255 : BasePool := (.leaf ⟨((-3051, 2532, -5220), (2268,
    5949, 1560), (5340, -1080, -3645)), 0, 1,
    9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0256 : BasePool := (.leaf ⟨((981, -5892, 2700), (3492,
    2781,
    4800), (-5460, 720, 3555)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0257 : BasePool := (.node gPool5p19_pool19_part_0255
    gPool5p19_pool19_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0258 : BasePool := (.leaf ⟨((-5973, 36, 2700), (-1980,
    -4515, -4320), (1836, -4752, 4125)), 0, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0259 : BasePool := (.leaf ⟨((-3645, 3240, -4380), (3624,
    -2493, -4860), (-4068, -5124, -405)), 0, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0260 : BasePool := (.node gPool5p19_pool19_part_0258
    gPool5p19_pool19_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0261 : BasePool := (.node gPool5p19_pool19_part_0257
    gPool5p19_pool19_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0262 : BasePool := (.leaf ⟨((6123, -36, 2340), (-2340,
    -195,
    6120), (36, -6552, -195)), 0, 1, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0263 : BasePool := (.leaf ⟨((-4059, 3288, -3960), (1512,
    -4059, -4920), (-4920, -3960, 1755)), 0, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0264 : BasePool := (.node gPool5p19_pool19_part_0262
    gPool5p19_pool19_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0265 : BasePool := (.leaf ⟨((6123, -36, -2340), (-2340,
    -195, -6120), (-36, 6552, -195)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0266 : BasePool := (.leaf ⟨((-1989, 6120, 1248), (-1560,
    -1755, 6120), (6048, 1560, 1989)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0267 : BasePool := (.node gPool5p19_pool19_part_0265
    gPool5p19_pool19_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0268 : BasePool := (.node gPool5p19_pool19_part_0264
    gPool5p19_pool19_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0269 : BasePool := (.node gPool5p19_pool19_part_0261
    gPool5p19_pool19_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0270 : BasePool := (.leaf ⟨((4779, -4380, 972), (-2340,
    -3645, -4920), (3828, 3240, -4221)),
    0, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0271 : BasePool := (.leaf ⟨((-5445, -1680, 3240), (-432,
    6075, 2424), (-3624, 1800, -5157)), 0, 2,
    8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0272 : BasePool := (.node gPool5p19_pool19_part_0270
    gPool5p19_pool19_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0273 : BasePool := (.leaf ⟨((6459, -1080, -288), (-1080,
    -5595, -3240), (288, 3240, -5691)), 0,
    2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0274 : BasePool := (.leaf ⟨((-453, 6120, -2304), (-3096,
    -2235, -5328), (-5760, 720, 3045)), 0, 2, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0275 : BasePool := (.node gPool5p19_pool19_part_0273
    gPool5p19_pool19_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0276 : BasePool := (.node gPool5p19_pool19_part_0272
    gPool5p19_pool19_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0277 : BasePool := (.leaf ⟨((1917, -6120, -1356), (2856,
    2115, -5508), (5580, 1020, 3285)),
    0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0278 : BasePool := (.leaf ⟨((189, 3780, -5352), (-60,
    5355,
    3780), (6552, -60, 189)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0279 : BasePool := (.node gPool5p19_pool19_part_0277
    gPool5p19_pool19_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0280 : BasePool := (.leaf ⟨((3435, -5220, -1980), (-3492,
    -195, -5544), (4356, 3960, -2883)), 0, 3, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0281 : BasePool := (.leaf ⟨((1557, -3780, 5124), (-924,
    5085, 4032), (-6300, -1680, 675)), 0, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0282 : BasePool := (.node gPool5p19_pool19_part_0280
    gPool5p19_pool19_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0283 : BasePool := (.node gPool5p19_pool19_part_0279
    gPool5p19_pool19_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0284 : BasePool := (.node gPool5p19_pool19_part_0276
    gPool5p19_pool19_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0285 : BasePool := (.node gPool5p19_pool19_part_0269
    gPool5p19_pool19_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0286 : BasePool := (.leaf ⟨((4677, 1080, 4464), (4536,
    -2085, -4248), (720, 6120,
    -2235)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0287 : BasePool := (.leaf ⟨((-2085, -1080, -6120),
    (-2808,
    -5595, 1944), (-5544, 3240,
    1317)), 0, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0288 : BasePool := (.node gPool5p19_pool19_part_0286
    gPool5p19_pool19_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0289 : BasePool := (.leaf ⟨((765, 5784, -2988), (6120,
    387,
    2316), (2220, -3060,
    -5355)), 0, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0290 : BasePool := (.leaf ⟨((-4515, 4572, 1296), (-1980,
    -3435, 5220), (4320, 3204,
    3747)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0291 : BasePool := (.node gPool5p19_pool19_part_0289
    gPool5p19_pool19_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0292 : BasePool := (.node gPool5p19_pool19_part_0288
    gPool5p19_pool19_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0293 : BasePool := (.leaf ⟨((-3645, 1560, -5220), (-1080,
    5949, 2532),
    (5340, 2268, -3051)), 0, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0294 : BasePool := (.leaf ⟨((6075, 2424, -432), (-1800,
    5157, 3624), (1680,
    -3240, 5445)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0295 : BasePool := (.node gPool5p19_pool19_part_0293
    gPool5p19_pool19_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0296 : BasePool := (.leaf ⟨((-3555, -5364, -1248),
    (-5460,
    3627, -36), (720,
    1020, -6435)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0297 : BasePool := (.leaf ⟨((3165, 432, 5724), (4320,
    4125,
    -2700), (-3780, 5076,
    1707)), 0, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0298 : BasePool := (.node gPool5p19_pool19_part_0296
    gPool5p19_pool19_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0299 : BasePool := (.node gPool5p19_pool19_part_0295
    gPool5p19_pool19_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0300 : BasePool := (.node gPool5p19_pool19_part_0292
    gPool5p19_pool19_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0301 : BasePool := (.leaf ⟨((-3645, 3624, 4068), (-3240,
    2493,
    -5124), (-4380, -4860, 405)), 0, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0302 : BasePool := (.leaf ⟨((-1415, 6070, -2030), (2770,
    2455,
    5410), (5770, 310, -3095)), 1, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0303 : BasePool := (.node gPool5p19_pool19_part_0301
    gPool5p19_pool19_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0304 : BasePool := (.leaf ⟨((-2855, 5830, 910), (-4030,
    -2665,
    4430), (4310, 1370, 4745)), 1, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0305 : BasePool := (.leaf ⟨((-4825, 4150, 1570), (4430,
    4375, 2050),
    (250, 2570, -6025)), 4, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0306 : BasePool := (.node gPool5p19_pool19_part_0304
    gPool5p19_pool19_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0307 : BasePool := (.node gPool5p19_pool19_part_0303
    gPool5p19_pool19_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0308 : BasePool := (.leaf ⟨((6295, -1030, -1510), (-370,
    4585, -4670), (1790, 4570, 4345)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0309 : BasePool := (.leaf ⟨((-1989, 6048, -1560), (-1248,
    -1989, -6120), (-6120, -1560, 1755)), 0, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0310 : BasePool := (.node gPool5p19_pool19_part_0308
    gPool5p19_pool19_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0311 : BasePool := (.leaf ⟨((-6525, -180, -600),
    (588, 405, -6516), (216, -6540, -387)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0312 : BasePool := (.leaf ⟨((-3285, -1020, -5580),
    (-5508,
    2115, 2856), (1356, 6120, -1917)), 0, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0313 : BasePool := (.node gPool5p19_pool19_part_0311
    gPool5p19_pool19_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0314 : BasePool := (.node gPool5p19_pool19_part_0310
    gPool5p19_pool19_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0315 : BasePool := (.node gPool5p19_pool19_part_0307
    gPool5p19_pool19_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0316 : BasePool := (.node gPool5p19_pool19_part_0300
    gPool5p19_pool19_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0317 : BasePool := (.node gPool5p19_pool19_part_0285
    gPool5p19_pool19_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0318 : BasePool := (.leaf ⟨((-2115, 3780, -4920), (5892,
    -405, -2844), (-1944, -5340, -3267)), 0, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0319 : BasePool := (.leaf ⟨((2709, -5940, -588), (-5460,
    -2205, -2880), (2412, 1680, -5859)), 0, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0320 : BasePool := (.node gPool5p19_pool19_part_0318
    gPool5p19_pool19_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0321 : BasePool := (.leaf ⟨((3141, 3600, 4488), (2640,
    -5445, 2520), (5112, 600, -4059)), 0, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0322 : BasePool := (.leaf ⟨((-3261, -3780, -4248), (4860,
    -4395, 180), (-2952, -3060, 4989)), 0, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0323 : BasePool := (.node gPool5p19_pool19_part_0321
    gPool5p19_pool19_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0324 : BasePool := (.node gPool5p19_pool19_part_0320
    gPool5p19_pool19_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0325 : BasePool := (.leaf ⟨((2667, -5940, -756), (-756,
    -1155, 6408), (-5940, -2520, -1155)), 0, 3,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0326 : BasePool := (.leaf ⟨((-5283, 2640, 2844), (3744,
    2205, 4908), (1020, 5580, -3285)), 0, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0327 : BasePool := (.node gPool5p19_pool19_part_0325
    gPool5p19_pool19_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0328 : BasePool := (.leaf ⟨((-2493, 4860, 3624), (5124,
    -405, 4068), (3240, 4380, -3645)), 0, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0329 : BasePool := (.leaf ⟨((4635, -1680, 4320), (2448,
    6075, -264), (-3936, 1800, 4923)), 0, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0330 : BasePool := (.node gPool5p19_pool19_part_0328
    gPool5p19_pool19_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0331 : BasePool := (.node gPool5p19_pool19_part_0327
    gPool5p19_pool19_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0332 : BasePool := (.node gPool5p19_pool19_part_0324
    gPool5p19_pool19_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0333 : BasePool := (.leaf ⟨((5949, -1080, -2532), (1560,
    -3645, 5220), (-2268, -5340,
    -3051)), 0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0334 : BasePool := (.leaf ⟨((6165, -1980, -1020), (1668,
    2115, 5976), (-1476, -5880,
    2493)), 0, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0335 : BasePool := (.node gPool5p19_pool19_part_0333
    gPool5p19_pool19_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0336 : BasePool := (.leaf ⟨((-5445, -600, -3600), (-2520,
    -4059, 4488), (-2640,
    5112, 3141)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0337 : BasePool := (.leaf ⟨((-6165, 1476, 1668), (1020,
    -2493, 5976), (1980, 5880,
    2115)), 0, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0338 : BasePool := (.node gPool5p19_pool19_part_0336
    gPool5p19_pool19_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0339 : BasePool := (.node gPool5p19_pool19_part_0335
    gPool5p19_pool19_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0340 : BasePool := (.leaf ⟨((-2205, 1236, -6048), (5940,
    -1323, -2436),
    (-1680, -6300, -675)), 0, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0341 : BasePool := (.leaf ⟨((5355, 60, -3780), (-3780,
    189,
    -5352), (60,
    6552, 189)), 0, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0342 : BasePool := (.node gPool5p19_pool19_part_0340
    gPool5p19_pool19_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0343 : BasePool := (.leaf ⟨((-5445, -1584, -3288),
    (-2640,
    5787, 1584), (2520,
    2640, -5445)), 0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0344 : BasePool := (.leaf ⟨((-4585, -4670, 370), (4570,
    -4345, 1790), (-1030, 1510,
    6295)), 4, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0345 : BasePool := (.node gPool5p19_pool19_part_0343
    gPool5p19_pool19_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0346 : BasePool := (.node gPool5p19_pool19_part_0342
    gPool5p19_pool19_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0347 : BasePool := (.node gPool5p19_pool19_part_0339
    gPool5p19_pool19_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0348 : BasePool := (.node gPool5p19_pool19_part_0332
    gPool5p19_pool19_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0349 : BasePool := (.leaf ⟨((5013, 1884, 3780), (-2340,
    -3645, 4920), (3516, -5112, -2115)), 0, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0350 : BasePool := (.leaf ⟨((4989, 3960, 1548), (1800,
    195,
    -6300), (-3852, 5220, -939)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0351 : BasePool := (.node gPool5p19_pool19_part_0349
    gPool5p19_pool19_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0352 : BasePool := (.leaf ⟨((-3435, -2988, -4716), (180,
    5475, -3600), (5580, -2016, -2787)), 0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0353 : BasePool := (.leaf ⟨((2115, -2856, 5508), (6120,
    1917,
    -1356), (-1020, 5580, 3285)), 0, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0354 : BasePool := (.node gPool5p19_pool19_part_0352
    gPool5p19_pool19_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0355 : BasePool := (.node gPool5p19_pool19_part_0351
    gPool5p19_pool19_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0356 : BasePool := (.leaf ⟨((5801, -982, -2890),
    (-3050, -1625, -5570), (118, 6274, -1895)), 1, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0357 : BasePool := (.leaf ⟨((-3065, -1370, -5630),
    (-5462, 2809, 2290), (1934, 5762, -2455)), 1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0358 : BasePool := (.node gPool5p19_pool19_part_0356
    gPool5p19_pool19_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0359 : BasePool := (.leaf ⟨((-185, 4270, -4970),
    (-5362, 2759, 2570), (3766, 4138, 3415)), 1, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0360 : BasePool := (.leaf ⟨((-6025, -2050, -1570),
    (-1742, 6169, -1370), (1906, -842, -6215)), 1, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0361 : BasePool := (.node gPool5p19_pool19_part_0359
    gPool5p19_pool19_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0362 : BasePool := (.node gPool5p19_pool19_part_0358
    gPool5p19_pool19_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0363 : BasePool := (.node gPool5p19_pool19_part_0355
    gPool5p19_pool19_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0364 : BasePool := (.leaf ⟨((-2407, 6074, 530), (-5626,
    -1993, -2710), (-2350, -1450, 5945)), 1, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0365 : BasePool := (.leaf ⟨((-1303, 4046, -4990), (-6146,
    697, 2170), (1870, 5110, 3655)), 1, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0366 : BasePool := (.node gPool5p19_pool19_part_0364
    gPool5p19_pool19_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0367 : BasePool := (.leaf ⟨((1433, -4306, 4730), (-3506,
    -4583, -3110), (5350, -1850, -3305)), 1, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0368 : BasePool := (.leaf ⟨((3815, 4670, 2570), (3566,
    -4585, 3038), (3962, -370, -5209)), 1, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0369 : BasePool := (.node gPool5p19_pool19_part_0367
    gPool5p19_pool19_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0370 : BasePool := (.node gPool5p19_pool19_part_0366
    gPool5p19_pool19_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0371 : BasePool := (.leaf ⟨((4985, -1030, 4130), (-3514,
    -4585, 3098), (2402, -4570, -4039)), 1, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0372 : BasePool := (.leaf ⟨((2585, -3730, 4730), (-4846,
    -4345, -778), (3578, -3190, -4471)), 1, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0373 : BasePool := (.node gPool5p19_pool19_part_0371
    gPool5p19_pool19_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0374 : BasePool := (.leaf ⟨((3689, -5110, 1802), (5398,
    3655, -686), (-470, 1870, 6265)), 1, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0375 : BasePool := (.leaf ⟨((3479, -610, 5522), (2978,
    5705,
    -1246), (-4690, 3170, 3305)), 1, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0376 : BasePool := (.node gPool5p19_pool19_part_0374
    gPool5p19_pool19_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0377 : BasePool := (.node gPool5p19_pool19_part_0373
    gPool5p19_pool19_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0378 : BasePool := (.node gPool5p19_pool19_part_0370
    gPool5p19_pool19_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0379 : BasePool := (.node gPool5p19_pool19_part_0363
    gPool5p19_pool19_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0380 : BasePool := (.node gPool5p19_pool19_part_0348
    gPool5p19_pool19_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0381 : BasePool := (.node gPool5p19_pool19_part_0317
    gPool5p19_pool19_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0382 : BasePool := (.leaf ⟨((55, 5770, -3110), (2074,
    2935,
    5482),
    (6218, -1030, -1801)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0383 : BasePool := (.leaf ⟨((-6055, -1030, -2290),
    (-2506,
    2855, 5342),
    (158, 5810, -3031)), 1, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0384 : BasePool := (.node gPool5p19_pool19_part_0382
    gPool5p19_pool19_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0385 : BasePool := (.leaf ⟨((-2791, -3130, -5038),
    (-2038,
    5735,
    -2434), (5570, 530, -3415)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0386 : BasePool := (.leaf ⟨((2711, 3410, 4898), (-4898,
    4345, -314),
    (-3410, -3530, 4345)), 1, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0387 : BasePool := (.node gPool5p19_pool19_part_0385
    gPool5p19_pool19_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0388 : BasePool := (.node gPool5p19_pool19_part_0384
    gPool5p19_pool19_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0389 : BasePool := (.leaf ⟨((6455, -1126, 182), (-1030,
    -5305, 3710), (-490, -3682, -5401)), 1, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0390 : BasePool := (.leaf ⟨((-3305, 4618, 3274), (-3110,
    -4649, 3418), (4730, 170, 4535)), 1, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0391 : BasePool := (.node gPool5p19_pool19_part_0389
    gPool5p19_pool19_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0392 : BasePool := (.leaf ⟨((-6295, -1210, 1370), (-1030,
    6407, 926), (-1510, 674, -6343)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0393 : BasePool := (.leaf ⟨((-5255, -3890, -470), (-3410,
    4153,
    3754), (-1930, 3254, -5353)), 1, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0394 : BasePool := (.node gPool5p19_pool19_part_0392
    gPool5p19_pool19_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0395 : BasePool := (.node gPool5p19_pool19_part_0391
    gPool5p19_pool19_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0396 : BasePool := (.node gPool5p19_pool19_part_0388
    gPool5p19_pool19_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0397 : BasePool := (.leaf ⟨((2455, -5042,
    3394), (5410, 3481, 1258), (-2770, 2330, 5465)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0398 : BasePool := (.leaf ⟨((-1945, 4790, -4030),
    (-5350, -3463, -1534), (-3250, 2834, 4937)), 1, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0399 : BasePool := (.node gPool5p19_pool19_part_0397
    gPool5p19_pool19_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0400 : BasePool := (.leaf ⟨((6025, 2578,
    -146), (2350, -5321, 3022), (1070, -2830, -5815)), 1, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0401 : BasePool := (.leaf ⟨((-1015, 6446,
    -622), (770, -505, -6490), (-6430, -1078, -679)), 1, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0402 : BasePool := (.node gPool5p19_pool19_part_0400
    gPool5p19_pool19_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0403 : BasePool := (.node gPool5p19_pool19_part_0399
    gPool5p19_pool19_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0404 : BasePool := (.leaf ⟨((-2455, -1546, -5878), (5770,
    -2585, -1730), (-1910, -5822, 2329)), 1, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0405 : BasePool := (.leaf ⟨((-55, 2750, -5950), (-5390,
    3367, 1606), (3730, 4906, 2233)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0406 : BasePool := (.node gPool5p19_pool19_part_0404
    gPool5p19_pool19_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0407 : BasePool := (.leaf ⟨((-4345, 3410, 3530), (-1070,
    3943, -5126), (-4790, -3974, -2057)), 1, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0408 : BasePool := (.leaf ⟨((695, -6250, 1850), (-6470,
    -887, -566), (790, -1766, -6263)), 1, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0409 : BasePool := (.node gPool5p19_pool19_part_0407
    gPool5p19_pool19_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0410 : BasePool := (.node gPool5p19_pool19_part_0406
    gPool5p19_pool19_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0411 : BasePool := (.node gPool5p19_pool19_part_0403
    gPool5p19_pool19_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0412 : BasePool := (.node gPool5p19_pool19_part_0396
    gPool5p19_pool19_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0413 : BasePool := (.leaf ⟨((-1225, 3566, -5362), (-1070,
    -5495, -3410), (-6350, 238,
    1609)), 1, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0414 : BasePool := (.leaf ⟨((185, 6398, -1414), (2030,
    1289,
    6098), (6230, -610, -1945)),
    1, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0415 : BasePool := (.node gPool5p19_pool19_part_0413
    gPool5p19_pool19_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0416 : BasePool := (.leaf ⟨((5815, 3022, -146), (-2830,
    5321, -2578), (-1070, 2350, 6025)),
    1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0417 : BasePool := (.leaf ⟨((-1945, 5210, 3470), (-5350,
    503, -3754), (-3250, -3946, 4103)), 1, 6,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0418 : BasePool := (.node gPool5p19_pool19_part_0416
    gPool5p19_pool19_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0419 : BasePool := (.node gPool5p19_pool19_part_0415
    gPool5p19_pool19_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0420 : BasePool := (.leaf ⟨((2695, 550, 5950), (-5830,
    1673,
    2486), (-1310, -6314, 1177)),
    1, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0421 : BasePool := (.leaf ⟨((-6055, -1450, -2050), (70,
    -5447, 3646), (-2510, 3346, 5047)), 1, 6,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0422 : BasePool := (.node gPool5p19_pool19_part_0420
    gPool5p19_pool19_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0423 : BasePool := (.leaf ⟨((-3415, -4138, -3766),
    (-2570,
    -2759, 5362), (-4970, 4270, -185)), 1,
    6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0424 : BasePool := (.leaf ⟨((-3305, -1010, -5570), (2350,
    5623, -2414), (5150, -3214, -2473)), 1, 6,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0425 : BasePool := (.node gPool5p19_pool19_part_0423
    gPool5p19_pool19_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0426 : BasePool := (.node gPool5p19_pool19_part_0422
    gPool5p19_pool19_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0427 : BasePool := (.node gPool5p19_pool19_part_0419
    gPool5p19_pool19_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0428 : BasePool := (.leaf ⟨((-2455, 5630, -2290), (-4990,
    -457, 4226), (3470,
    3326, 4457)), 1, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0429 : BasePool := (.leaf ⟨((5945, 2486, 1202), (-2570,
    6025, 250), (-1010, -698,
    6439)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0430 : BasePool := (.node gPool5p19_pool19_part_0428
    gPool5p19_pool19_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0431 : BasePool := (.leaf ⟨((4345, -3530, -3410), (4790,
    2057, 3974), (-1070,
    -5126, 3943)), 1, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0432 : BasePool := (.leaf ⟨((5945, 2750, -250), (2350,
    -4727, 3886), (1450, -3614,
    -5273)), 1, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0433 : BasePool := (.node gPool5p19_pool19_part_0431
    gPool5p19_pool19_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0434 : BasePool := (.node gPool5p19_pool19_part_0430
    gPool5p19_pool19_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0435 : BasePool := (.leaf ⟨((-5335, -3718, -826), (-2170,
    1799, 5918),
    (-3130, 5090, -2695)), 1, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0436 : BasePool := (.leaf ⟨((775, -6350, 1430), (-1762,
    -1591, -6110),
    (6266, 338, -1895)), 2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0437 : BasePool := (.node gPool5p19_pool19_part_0435
    gPool5p19_pool19_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0438 : BasePool := (.leaf ⟨((1721, 1778, 6070), (770,
    6185,
    -2030),
    (-6278, 1246, 1415)), 2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0439 : BasePool := (.leaf ⟨((6167, -2194, -350), (-1394,
    -3017, -5650),
    (1730, 5390, -3305)), 2, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0440 : BasePool := (.node gPool5p19_pool19_part_0438
    gPool5p19_pool19_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0441 : BasePool := (.node gPool5p19_pool19_part_0437
    gPool5p19_pool19_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0442 : BasePool := (.node gPool5p19_pool19_part_0434
    gPool5p19_pool19_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0443 : BasePool := (.node gPool5p19_pool19_part_0427
    gPool5p19_pool19_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0444 : BasePool := (.node gPool5p19_pool19_part_0412
    gPool5p19_pool19_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0445 : BasePool := (.leaf ⟨((-3449,
    5518, -790), (1010, -295, -6470), (-5482, -3526, -695)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0446 : BasePool := (.leaf ⟨((-5881, -2158,
    1930), (-2770, 5465, -2330), (-842, -2906, -5815)), 2, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0447 : BasePool := (.node gPool5p19_pool19_part_0445
    gPool5p19_pool19_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0448 : BasePool := (.leaf ⟨((-5671,
    1322, 3010), (-1030, 4985, -4130), (-3122, -4046, -4105)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0449 : BasePool := (.leaf ⟨((-3767,
    4594, -2770), (-3694, 233, 5410), (3890, 4670, 2455)), 2, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0450 : BasePool := (.node gPool5p19_pool19_part_0448
    gPool5p19_pool19_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0451 : BasePool := (.node gPool5p19_pool19_part_0447
    gPool5p19_pool19_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0452 : BasePool := (.leaf ⟨((-6329, 1678, -310), (-530,
    -3065, -5770), (-1622, -5546, 3095)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0453 : BasePool := (.leaf ⟨((5159, 1562, 3730), (2390,
    -6055, -770), (3262, 1966, -5335)), 2, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0454 : BasePool := (.node gPool5p19_pool19_part_0452
    gPool5p19_pool19_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0455 : BasePool := (.leaf ⟨((-6281, 1342, 1310), (1870,
    4135, 4730), (142, 4906, -4345)), 2, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0456 : BasePool := (.leaf ⟨((233,
    -5410, 3694), (4670, -2455, -3890), (4594, 2770, 3767)), 2, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0457 : BasePool := (.node gPool5p19_pool19_part_0455
    gPool5p19_pool19_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0458 : BasePool := (.node gPool5p19_pool19_part_0454
    gPool5p19_pool19_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0459 : BasePool := (.node gPool5p19_pool19_part_0451
    gPool5p19_pool19_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0460 : BasePool := (.leaf ⟨((1945, -2330, 5810), (2086,
    -5495, -2902), (5902, 2710, -889)), 2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0461 : BasePool := (.leaf ⟨((-2455, -1030, -5990),
    (-5914,
    1895, 2098), (1402, 6190, -1639)), 2, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0462 : BasePool := (.node gPool5p19_pool19_part_0460
    gPool5p19_pool19_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0463 : BasePool := (.leaf ⟨((1399, -4670, 4382), (1918,
    4585, 4274), (-6110, 370, 2345)), 2, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0464 : BasePool := (.leaf ⟨((-4471, -2350, -4178),
    (-4222,
    -775, 4954), (-2270, 6070, -985)), 2, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0465 : BasePool := (.node gPool5p19_pool19_part_0463
    gPool5p19_pool19_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0466 : BasePool := (.node gPool5p19_pool19_part_0462
    gPool5p19_pool19_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0467 : BasePool := (.leaf ⟨((-3913, 4430, -2834), (-3490,
    455, 5530), (3934, 4810, 2087)), 2, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0468 : BasePool := (.leaf ⟨((4327, 610, 4886), (-2030,
    -5705, 2510), (4486, -3170, -3577)), 2, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0469 : BasePool := (.node gPool5p19_pool19_part_0467
    gPool5p19_pool19_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0470 : BasePool := (.leaf ⟨((-2345, 3370, -5110), (-5606,
    1015, 3242), (2458, 5530, 2519)), 2, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0471 : BasePool := (.leaf ⟨((1511, -2170, 5998), (-602,
    -6185, -2086), (6350, -70, -1625)), 2, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0472 : BasePool := (.node gPool5p19_pool19_part_0470
    gPool5p19_pool19_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0473 : BasePool := (.node gPool5p19_pool19_part_0469
    gPool5p19_pool19_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0474 : BasePool := (.node gPool5p19_pool19_part_0466
    gPool5p19_pool19_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0475 : BasePool := (.node gPool5p19_pool19_part_0459
    gPool5p19_pool19_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0476 : BasePool := (.leaf ⟨((-5641, -3130, 1162), (-3338,
    5335, -1834), (-70, -2170,
    -6185)), 2, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0477 : BasePool := (.leaf ⟨((2087, -2050, 5866), (770,
    -6055, -2390), (6166, 1450,
    -1687)), 2, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0478 : BasePool := (.node gPool5p19_pool19_part_0476
    gPool5p19_pool19_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0479 : BasePool := (.leaf ⟨((1513, -1190, 6266), (6230,
    1655, -1190), (-1366,
    6230, 1513)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0480 : BasePool := (.leaf ⟨((1303, 1870, 6146), (4990,
    3655,
    -2170), (-4046, 5110,
    -697)), 2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0481 : BasePool := (.node gPool5p19_pool19_part_0479
    gPool5p19_pool19_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0482 : BasePool := (.node gPool5p19_pool19_part_0478
    gPool5p19_pool19_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0483 : BasePool := (.leaf ⟨((553, -6530, 146), (4690,
    295,
    -4570), (4546,
    490, 4697)), 2, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0484 : BasePool := (.leaf ⟨((-3481, -4510, -3242), (3758,
    905, -5294), (4090, -4670,
    2105)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0485 : BasePool := (.node gPool5p19_pool19_part_0483
    gPool5p19_pool19_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0486 : BasePool := (.leaf ⟨((2537, 350, 6034), (5810,
    -1945,
    -2330), (1666, 6250,
    -1063)), 2, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0487 : BasePool := (.leaf ⟨((6503, -610, -554), (-350,
    1945,
    -6250), (746, 6230, 1897)),
    2, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0488 : BasePool := (.node gPool5p19_pool19_part_0486
    gPool5p19_pool19_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0489 : BasePool := (.node gPool5p19_pool19_part_0485
    gPool5p19_pool19_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0490 : BasePool := (.node gPool5p19_pool19_part_0482
    gPool5p19_pool19_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0491 : BasePool := (.leaf ⟨((-5815, 2906, -842), (-2330,
    -5465, -2770),
    (-1930, -2158, 5881)), 2, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0492 : BasePool := (.leaf ⟨((1735, -302, 6314), (1070,
    -6439, -602), (6230,
    1190, -1655)), 2, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0493 : BasePool := (.node gPool5p19_pool19_part_0491
    gPool5p19_pool19_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0494 : BasePool := (.leaf ⟨((-5945, -734, -2662), (530,
    -6505, 610), (-2710,
    338, 5959)), 2, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0495 : BasePool := (.leaf ⟨((-2345, 6070, -790), (5110,
    2407, 3326), (3370, 574,
    -5593)), 2, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0496 : BasePool := (.node gPool5p19_pool19_part_0494
    gPool5p19_pool19_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0497 : BasePool := (.node gPool5p19_pool19_part_0493
    gPool5p19_pool19_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0498 : BasePool := (.leaf ⟨((-1895, 6190, -1030), (-5090,
    -887, 4034),
    (3670, 1966, 5063)), 2, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0499 : BasePool := (.leaf ⟨((-455, -1802, -6286), (-4810,
    4361, -902), (4430,
    4550, -1625)), 2, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0500 : BasePool := (.node gPool5p19_pool19_part_0498
    gPool5p19_pool19_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0501 : BasePool := (.leaf ⟨((-6055, 818, 2374), (-2510,
    -1799, -5782), (-70,
    -6250, 1975)), 2, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0502 : BasePool := (.leaf ⟨((-2455, 2666, -5462), (-6070,
    -775, 2350), (310, 5938,
    2759)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0503 : BasePool := (.node gPool5p19_pool19_part_0501
    gPool5p19_pool19_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0504 : BasePool := (.node gPool5p19_pool19_part_0500
    gPool5p19_pool19_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0505 : BasePool := (.node gPool5p19_pool19_part_0497
    gPool5p19_pool19_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0506 : BasePool := (.node gPool5p19_pool19_part_0490
    gPool5p19_pool19_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0507 : BasePool := (.node gPool5p19_pool19_part_0475
    gPool5p19_pool19_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0508 : BasePool := (.node gPool5p19_pool19_part_0444
    gPool5p19_pool19_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0509 : BasePool := (.node gPool5p19_pool19_part_0381
    gPool5p19_pool19_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p19_pool19_part_0510 : BasePool := (.node gPool5p19_pool19_part_0254
    gPool5p19_pool19_part_0509)

/-- Generated certificate root. -/
noncomputable def pool19 : BasePool := gPool5p19_pool19_part_0510

theorem pool19_ok : poolValid 19 23 dirs19 dirs23 pool19 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
