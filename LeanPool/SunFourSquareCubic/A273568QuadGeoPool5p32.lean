/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool5p32 case. -/
noncomputable abbrev gPool5p32_pool32Part0000 : BasePool := (.leaf ⟨((-2263, 2434, -5650), (4766,
    -3113, -3250), (-3890, -5230, -695)), 3, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0001 : BasePool := (.leaf ⟨((2297, 5854, 1850), (1346,
    1447,
    -6250), (-5990, 2570, -695)), 3, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0002 : BasePool := (.node gPool5p32_pool32Part0000
    gPool5p32_pool32Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0003 : BasePool := (.leaf ⟨((-1303, 4954, -4090), (5654,
    -1097, -3130), (-3050, -4150, -4055)), 3, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0004 : BasePool := (.leaf ⟨((425, 6250, -1930), (-4138,
    -1241, -4930), (-5066, 1538, 3865)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0005 : BasePool := (.node gPool5p32_pool32Part0003
    gPool5p32_pool32Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0006 : BasePool := (.node gPool5p32_pool32Part0002
    gPool5p32_pool32Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0007 : BasePool := (.leaf ⟨((-6025, 250,
    2570), (2582, 649, 5990), (-26, 6518, -695)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0008 : BasePool := (.leaf ⟨((4615, 1430, -4430),
    (4282, -3751, 3250), (-1826, -5182, -3575)), 3, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0009 : BasePool := (.node gPool5p32_pool32Part0007
    gPool5p32_pool32Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0010 : BasePool := (.leaf ⟨((-3095, 5546,
    -1622), (5770, 3065, -530), (310, -1678, -6329)), 3, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0011 : BasePool := (.leaf ⟨((-1945, -6098,
    -1414), (-610, -1289, 6398), (-6230, 2030, -185)), 3, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0012 : BasePool := (.node gPool5p32_pool32Part0010
    gPool5p32_pool32Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0013 : BasePool := (.node gPool5p32_pool32Part0009
    gPool5p32_pool32Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0014 : BasePool := (.node gPool5p32_pool32Part0006
    gPool5p32_pool32Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0015 : BasePool := (.leaf ⟨((3815, 2194, -4858), (5230,
    -2695, 2890), (-1030, -5558, -3319)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0016 : BasePool := (.leaf ⟨((905, 6442, 806), (6490,
    -919,
    58), (170, 790, -6505)), 3, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0017 : BasePool := (.node gPool5p32_pool32Part0015
    gPool5p32_pool32Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0018 : BasePool := (.leaf ⟨((4345, 314, -4898), (-3530,
    -4345, -3410), (-3410, 4898, -2711)), 3, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0019 : BasePool := (.leaf ⟨((3305, -4970, -2710), (4150,
    -7,
    5074), (-3850, -4274, 3143)), 3, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0020 : BasePool := (.node gPool5p32_pool32Part0018
    gPool5p32_pool32Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0021 : BasePool := (.node gPool5p32_pool32Part0017
    gPool5p32_pool32Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0022 : BasePool := (.leaf ⟨((-1895, -2098, 5914), (-6190,
    1639, -1402), (-1030, -5990, -2455)), 3, 6, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0023 : BasePool := (.leaf ⟨((-4265, 3746, -3278), (4430,
    4825, -250), (2270, -2378, -5671)), 3, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0024 : BasePool := (.node gPool5p32_pool32Part0022
    gPool5p32_pool32Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0025 : BasePool := (.leaf ⟨((215, 5542, 3494), (-1030,
    3481,
    -5458), (-6470, -370, 985)), 3, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0026 : BasePool := (.leaf ⟨((-5705, -3226, 118), (-2170,
    3655, -4990), (2390, -4382, -4249)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0027 : BasePool := (.node gPool5p32_pool32Part0025
    gPool5p32_pool32Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0028 : BasePool := (.node gPool5p32_pool32Part0024
    gPool5p32_pool32Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0029 : BasePool := (.node gPool5p32_pool32Part0021
    gPool5p32_pool32Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0030 : BasePool := (.node gPool5p32_pool32Part0014
    gPool5p32_pool32Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0031 : BasePool := (.leaf ⟨((775, -5938, -2666), (-2350,
    -2759, 5462), (-6070, 310,
    -2455)), 3, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0032 : BasePool := (.leaf ⟨((-2645, 460, 5980), (-3220,
    5405, -1840), (-5060, -3680,
    -1955)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0033 : BasePool := (.node gPool5p32_pool32Part0031
    gPool5p32_pool32Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0034 : BasePool := (.leaf ⟨((3197, -460, -5704), (-3404,
    -5405, -1472), (-4600,
    3680, -2875)), 1, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0035 : BasePool := (.leaf ⟨((-1045, 6308, -1444), (6460,
    931, -608), (-380, -1520,
    -6365)), 1, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0036 : BasePool := (.node gPool5p32_pool32Part0034
    gPool5p32_pool32Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0037 : BasePool := (.node gPool5p32_pool32Part0033
    gPool5p32_pool32Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0038 : BasePool := (.leaf ⟨((-5635, 920, -3220), (2024,
    5957, -1840),
    (2668, -2576, -5405)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0039 : BasePool := (.leaf ⟨((-5635, -3220, 920), (-2668,
    5405, 2576), (-2024,
    1840, -5957)), 1, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0040 : BasePool := (.node gPool5p32_pool32Part0038
    gPool5p32_pool32Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0041 : BasePool := (.leaf ⟨((-3555, 2220, 5040), (5460,
    2205, 2880), (-720,
    5760, -3045)), 0, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0042 : BasePool := (.leaf ⟨((-5355, -2220, 3060), (60,
    -5355, -3780), (3780, -3060,
    4395)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0043 : BasePool := (.node gPool5p32_pool32Part0041
    gPool5p32_pool32Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0044 : BasePool := (.node gPool5p32_pool32Part0040
    gPool5p32_pool32Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0045 : BasePool := (.node gPool5p32_pool32Part0037
    gPool5p32_pool32Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0046 : BasePool := (.leaf ⟨((-1955, 1840, 5980), (1840,
    -5819,
    2392), (5980, 2392, 1219)), 1, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0047 : BasePool := (.leaf ⟨((475, 1976, 6232), (-5320,
    -3515, 1520),
    (3800, -5168, 1349)), 3, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0048 : BasePool := (.node gPool5p32_pool32Part0046
    gPool5p32_pool32Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0049 : BasePool := (.leaf ⟨((5035, 2812, -3116), (-380,
    -4541,
    -4712), (-4180, 3800, -3325)), 1, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0050 : BasePool := (.leaf ⟨((5405, 2576, -2668), (1840,
    -5957,
    -2024), (-3220, 920, -5635)), 1, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0051 : BasePool := (.node gPool5p32_pool32Part0049
    gPool5p32_pool32Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0052 : BasePool := (.node gPool5p32_pool32Part0048
    gPool5p32_pool32Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0053 : BasePool := (.leaf ⟨((3173, -3040, 4864),
    (3040, 5605, 1520), (-4864, 1520, 4123)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0054 : BasePool := (.leaf ⟨((5339, 3800, 152), (-152,
    475, -6536), (-3800, 5320, 475)), 1, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0055 : BasePool := (.node gPool5p32_pool32Part0053
    gPool5p32_pool32Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0056 : BasePool := (.leaf ⟨((-1975, 6250, -70), (-1570,
    -425, 6350), (6050, 1930, 1625)), 3, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0057 : BasePool := (.leaf ⟨((5595, 1080, -3240), (-3240,
    3645,
    -4380), (1080, 5340, 3645)), 0, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0058 : BasePool := (.node gPool5p32_pool32Part0056
    gPool5p32_pool32Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0059 : BasePool := (.node gPool5p32_pool32Part0055
    gPool5p32_pool32Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0060 : BasePool := (.node gPool5p32_pool32Part0052
    gPool5p32_pool32Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0061 : BasePool := (.node gPool5p32_pool32Part0045
    gPool5p32_pool32Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0062 : BasePool := (.node gPool5p32_pool32Part0030
    gPool5p32_pool32Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0063 : BasePool := (.leaf ⟨((5305, 1030, -3710), (-2270,
    -4265, -4430), (-3110, 4870, -3095)), 1, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0064 : BasePool := (.leaf ⟨((4585, 370, -4670), (1030,
    6295,
    1510), (4570, -1790, 4345)), 1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0065 : BasePool := (.node gPool5p32_pool32Part0063
    gPool5p32_pool32Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0066 : BasePool := (.leaf ⟨((5379, -1260, -3528), (-1260,
    5205, -3780), (3528, 3780, 4029)), 0, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0067 : BasePool := (.leaf ⟨((405, -4380, -4860), (6540,
    405,
    180), (180, -4860, 4395)), 0, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0068 : BasePool := (.node gPool5p32_pool32Part0066
    gPool5p32_pool32Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0069 : BasePool := (.node gPool5p32_pool32Part0065
    gPool5p32_pool32Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0070 : BasePool := (.leaf ⟨((-5495, 3370, -1190), (-770,
    1015, 6430), (3490, 5530, -455)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0071 : BasePool := (.leaf ⟨((-1895, -5090, 3670), (2890,
    2695, 5230), (-5570, 3130, 1465)), 1, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0072 : BasePool := (.node gPool5p32_pool32Part0070
    gPool5p32_pool32Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0073 : BasePool := (.leaf ⟨((189, -5352, 3780), (6552,
    189,
    -60), (-60, 3780, 5355)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0074 : BasePool := (.leaf ⟨((-2235,
    -720, -6120), (4464, -4677, -1080), (-4248, -4536, 2085)), 0, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0075 : BasePool := (.node gPool5p32_pool32Part0073
    gPool5p32_pool32Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0076 : BasePool := (.node gPool5p32_pool32Part0072
    gPool5p32_pool32Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0077 : BasePool := (.node gPool5p32_pool32Part0069
    gPool5p32_pool32Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0078 : BasePool := (.leaf ⟨((1251, 6432, 180), (-432,
    -99,
    6540), (6420, -1260, 405)), 0, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0079 : BasePool := (.leaf ⟨((-3165, -1188, -5616), (3780,
    4395, -3060), (4320, -4716, -1437)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0080 : BasePool := (.node gPool5p32_pool32Part0078
    gPool5p32_pool32Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0081 : BasePool := (.leaf ⟨((-765, 1896, -6228), (1080,
    -6147, -2004), (-6420, -1260, 405)), 0, 6, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0082 : BasePool := (.leaf ⟨((1755, -4920, 3960), (-3960,
    -4059, -3288), (4920, -1512, -4059)), 0, 6, 19,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0083 : BasePool := (.node gPool5p32_pool32Part0081
    gPool5p32_pool32Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0084 : BasePool := (.node gPool5p32_pool32Part0080
    gPool5p32_pool32Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0085 : BasePool := (.leaf ⟨((3645, -2340, -4920), (-5220,
    195, -3960), (1560, 6120, -1755)),
    0, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0086 : BasePool := (.leaf ⟨((2115, -5880, 1980), (-4920,
    -315, 4320), (-3780, -2880, -4515)), 0, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0087 : BasePool := (.node gPool5p32_pool32Part0085
    gPool5p32_pool32Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0088 : BasePool := (.leaf ⟨((5035, -380, 4180), (-2204,
    -5795, 2128), (3572, -3040, -4579)), 1,
    2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0089 : BasePool := (.leaf ⟨((55, -1370, -6410), (4130,
    4985,
    -1030), (5090, -4030, 905)), 1, 0, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0090 : BasePool := (.node gPool5p32_pool32Part0088
    gPool5p32_pool32Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0091 : BasePool := (.node gPool5p32_pool32Part0087
    gPool5p32_pool32Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0092 : BasePool := (.node gPool5p32_pool32Part0084
    gPool5p32_pool32Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0093 : BasePool := (.node gPool5p32_pool32Part0077
    gPool5p32_pool32Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0094 : BasePool := (.leaf ⟨((-695, -2270, -6110), (6470,
    -985, -370), (-790,
    -6070, 2345)), 1, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0095 : BasePool := (.leaf ⟨((1015, 3370, 5530), (-770,
    -5495, 3490), (6430, -1190,
    -455)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0096 : BasePool := (.node gPool5p32_pool32Part0094
    gPool5p32_pool32Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0097 : BasePool := (.leaf ⟨((905, -1030, -6410), (4030,
    -4985, 1370), (-5090,
    -4130, -55)), 2, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0098 : BasePool := (.leaf ⟨((-3655, 2170, -4990), (-1570,
    5335, 3470), (5210, 3130,
    -2455)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0099 : BasePool := (.node gPool5p32_pool32Part0097
    gPool5p32_pool32Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0100 : BasePool := (.node gPool5p32_pool32Part0096
    gPool5p32_pool32Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0101 : BasePool := (.leaf ⟨((-3305, -1210, 5530), (-590,
    -6295, -1730),
    (5630, -1370, 3065)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0102 : BasePool := (.leaf ⟨((55, -250, 6550), (-2750,
    5945,
    250), (-5950,
    -2750, -55)), 3, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0103 : BasePool := (.node gPool5p32_pool32Part0101
    gPool5p32_pool32Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0104 : BasePool := (.leaf ⟨((4779, 972, -4380), (3828,
    -4221, 3240), (-2340,
    -4920, -3645)), 0, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0105 : BasePool := (.leaf ⟨((1707, -3780, 5076), (5724,
    3165, 432), (-2700, 4320,
    4125)), 0, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0106 : BasePool := (.node gPool5p32_pool32Part0104
    gPool5p32_pool32Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0107 : BasePool := (.node gPool5p32_pool32Part0103
    gPool5p32_pool32Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0108 : BasePool := (.node gPool5p32_pool32Part0100
    gPool5p32_pool32Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0109 : BasePool := (.leaf ⟨((-1125, -4320, 4800), (-1248,
    -4635,
    -4464), (6336, -1680, -27)), 0, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0110 : BasePool := (.leaf ⟨((195, -6120, -2340), (-6552,
    -195, -36),
    (-36, 2340, -6123)), 0, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0111 : BasePool := (.node gPool5p32_pool32Part0109
    gPool5p32_pool32Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0112 : BasePool := (.leaf ⟨((-1437, 4716, -4320), (-3060,
    -4395,
    -3780), (-5616, 1188, 3165)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0113 : BasePool := (.leaf ⟨((-2301, 5868, -1800), (-468,
    1749, 6300),
    (6120, 2340, -195)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0114 : BasePool := (.node gPool5p32_pool32Part0112
    gPool5p32_pool32Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0115 : BasePool := (.node gPool5p32_pool32Part0111
    gPool5p32_pool32Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0116 : BasePool := (.leaf ⟨((3285, -4908, 2844), (-5580,
    -2205, 2640), (-1020, -3744, -5283)), 0, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0117 : BasePool := (.leaf ⟨((-985, -2830, -5830), (-6382,
    -601, 1370), (-1126, 5882, -2665)), 1, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0118 : BasePool := (.node gPool5p32_pool32Part0116
    gPool5p32_pool32Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0119 : BasePool := (.leaf ⟨((-1673, -6314, 550), (-2486,
    1177, 5950), (-5830, 1310, -2695)), 1, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0120 : BasePool := (.leaf ⟨((-5431, 2042, 3050), (3670,
    2935,
    4570), (58, 5494, -3575)), 1, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0121 : BasePool := (.node gPool5p32_pool32Part0119
    gPool5p32_pool32Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0122 : BasePool := (.node gPool5p32_pool32Part0118
    gPool5p32_pool32Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0123 : BasePool := (.node gPool5p32_pool32Part0115
    gPool5p32_pool32Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0124 : BasePool := (.node gPool5p32_pool32Part0108
    gPool5p32_pool32Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0125 : BasePool := (.node gPool5p32_pool32Part0093
    gPool5p32_pool32Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0126 : BasePool := (.node gPool5p32_pool32Part0062
    gPool5p32_pool32Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0127 : BasePool := (.leaf ⟨((-5767, 194, 3110), (-3106,
    167,
    -5770), (-250, -6550, -55)), 1, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0128 : BasePool := (.leaf ⟨((-5801, 2290, -2018), (1282,
    -2105, -6074), (-2770, -5770, 1415)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0129 : BasePool := (.node gPool5p32_pool32Part0127
    gPool5p32_pool32Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0130 : BasePool := (.leaf ⟨((3767, -4906, -2170), (5306,
    3017, 2390), (-790, -3130, 5705)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0131 : BasePool := (.leaf ⟨((-4681, 1958, -4150), (3590,
    5255, -1570), (2858, -3394, -4825)), 1, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0132 : BasePool := (.node gPool5p32_pool32Part0130
    gPool5p32_pool32Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0133 : BasePool := (.node gPool5p32_pool32Part0129
    gPool5p32_pool32Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0134 : BasePool := (.leaf ⟨((919, 58, 6490), (-790,
    -6505,
    170), (6442, -806, -905)), 1, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0135 : BasePool := (.leaf ⟨((4345, -1070, -4790), (-3410,
    3943, -3974), (3530, 5126, 2057)), 1, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0136 : BasePool := (.node gPool5p32_pool32Part0134
    gPool5p32_pool32Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0137 : BasePool := (.leaf ⟨((-3095, 310, 5770), (4870,
    -3383, 2794), (3110, 5606, 1367)), 1, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0138 : BasePool := (.leaf ⟨((-4105, -3010, 4130), (3010,
    2857, 5074), (-4130, 5074, -407)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0139 : BasePool := (.node gPool5p32_pool32Part0137
    gPool5p32_pool32Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0140 : BasePool := (.node gPool5p32_pool32Part0136
    gPool5p32_pool32Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0141 : BasePool := (.node gPool5p32_pool32Part0133
    gPool5p32_pool32Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0142 : BasePool := (.leaf ⟨((2695, 4546, -3878), (4430,
    -4375, -2050), (-4010, -1778, -4871)), 1,
    6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0143 : BasePool := (.leaf ⟨((5431, 58, -3670), (3050,
    3575,
    4570), (2042, -5494, 2935)), 2, 1, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0144 : BasePool := (.node gPool5p32_pool32Part0142
    gPool5p32_pool32Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0145 : BasePool := (.leaf ⟨((2057, 5126, -3530), (3974,
    -3943, -3410), (-4790, -1070, -4345)), 2, 1,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0146 : BasePool := (.leaf ⟨((-1511, -3998, 4970), (-1490,
    -4745, -4270), (6202, -2114, 185)), 2, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0147 : BasePool := (.node gPool5p32_pool32Part0145
    gPool5p32_pool32Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0148 : BasePool := (.node gPool5p32_pool32Part0144
    gPool5p32_pool32Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0149 : BasePool := (.leaf ⟨((-3529, -1630, 5278), (1778,
    -6265, -746), (5230, 1030, 3815)),
    2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0150 : BasePool := (.leaf ⟨((-4535, -770, 4670), (2974,
    -5495, 1982), (3682, 3490, 4151)), 2, 2,
    19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0151 : BasePool := (.node gPool5p32_pool32Part0149
    gPool5p32_pool32Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0152 : BasePool := (.leaf ⟨((-2345, 6070, -790), (-4666,
    -1225, 4438), (3962, 2150, 4759)), 2, 3,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0153 : BasePool := (.leaf ⟨((-2743, 2450, -5426), (-1630,
    -6055, -1910), (-5726, 550, 3143)), 2, 3, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0154 : BasePool := (.node gPool5p32_pool32Part0152
    gPool5p32_pool32Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0155 : BasePool := (.node gPool5p32_pool32Part0151
    gPool5p32_pool32Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0156 : BasePool := (.node gPool5p32_pool32Part0148
    gPool5p32_pool32Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0157 : BasePool := (.node gPool5p32_pool32Part0141
    gPool5p32_pool32Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0158 : BasePool := (.leaf ⟨((2519, -142, -6050), (3470,
    -5335, 1570), (-4958,
    -3806, -1975)), 2, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0159 : BasePool := (.leaf ⟨((-937, 2966, 5770), (-3866,
    -4937, 1910), (5210, -3130,
    2455)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0160 : BasePool := (.node gPool5p32_pool32Part0158
    gPool5p32_pool32Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0161 : BasePool := (.leaf ⟨((-3305, -3110, 4730), (-1850,
    -4583, -4306), (5350,
    -3506, 1433)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0162 : BasePool := (.leaf ⟨((4249, 4382, -2390), (-4990,
    3655, -2170), (-118, 3226,
    5705)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0163 : BasePool := (.node gPool5p32_pool32Part0161
    gPool5p32_pool32Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0164 : BasePool := (.node gPool5p32_pool32Part0160
    gPool5p32_pool32Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0165 : BasePool := (.leaf ⟨((1063, -1666, 6250), (6034,
    2537, -350), (-2330,
    5810, 1945)), 3, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0166 : BasePool := (.leaf ⟨((5447, 3646, -70), (-3346,
    5047,
    2510), (1450, -2050,
    6055)), 3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0167 : BasePool := (.node gPool5p32_pool32Part0165
    gPool5p32_pool32Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0168 : BasePool := (.leaf ⟨((-455, 6110, -2330), (-658,
    2281, 6110), (6506, 658,
    455)), 3, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0169 : BasePool := (.leaf ⟨((-313, 2290, 6134), (6190,
    2105,
    -470), (-2134, 5770, -2263)),
    3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0170 : BasePool := (.node gPool5p32_pool32Part0168
    gPool5p32_pool32Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0171 : BasePool := (.node gPool5p32_pool32Part0167
    gPool5p32_pool32Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0172 : BasePool := (.node gPool5p32_pool32Part0164
    gPool5p32_pool32Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0173 : BasePool := (.leaf ⟨((55, 4130, -5090), (4306,
    3815,
    3142), (4942,
    -3370, -2681)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0174 : BasePool := (.leaf ⟨((-503, -1030, 6454), (-5830,
    -2855, -910), (2954,
    -5810, -697)), 3, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0175 : BasePool := (.node gPool5p32_pool32Part0173
    gPool5p32_pool32Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0176 : BasePool := (.leaf ⟨((-3065, 1370, -5630), (5462,
    2809, -2290),
    (1934, -5762, -2455)), 3, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0177 : BasePool := (.leaf ⟨((2105, -3338, 5234), (5990,
    -359, -2638), (1630,
    5630, 2935)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0178 : BasePool := (.node gPool5p32_pool32Part0176
    gPool5p32_pool32Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0179 : BasePool := (.node gPool5p32_pool32Part0175
    gPool5p32_pool32Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0180 : BasePool := (.leaf ⟨((-855, -1710, -6270), (-5130,
    -3705,
    1710), (-3990, 5130, -855)), 0, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0181 : BasePool := (.leaf ⟨((-5605, 3344, 608), (-1520,
    -3515, 5320),
    (3040, 4408, 3781)), 1, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0182 : BasePool := (.node gPool5p32_pool32Part0180
    gPool5p32_pool32Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0183 : BasePool := (.leaf ⟨((-295, 1010, 6470), (-490,
    6455,
    -1030),
    (-6530, -530, -215)), 1, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0184 : BasePool := (.leaf ⟨((6055, 550, -2450), (2450,
    -2695, 5450), (-550,
    -5950, -2695)), 1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0185 : BasePool := (.node gPool5p32_pool32Part0183
    gPool5p32_pool32Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0186 : BasePool := (.node gPool5p32_pool32Part0182
    gPool5p32_pool32Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0187 : BasePool := (.node gPool5p32_pool32Part0179
    gPool5p32_pool32Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0188 : BasePool := (.node gPool5p32_pool32Part0172
    gPool5p32_pool32Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0189 : BasePool := (.node gPool5p32_pool32Part0157
    gPool5p32_pool32Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0190 : BasePool := (.leaf ⟨((2455, -5990,
    1030), (-3890, -695, 5230), (-4670, -2570, -3815)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0191 : BasePool := (.leaf ⟨((-1175, 4570,
    -4550), (3250, -3575, -4430), (-5570, -3050, -1625)), 1, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0192 : BasePool := (.node gPool5p32_pool32Part0190
    gPool5p32_pool32Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0193 : BasePool := (.leaf ⟨((-2455,
    3470, 4990), (3130, 5335, -2170), (-5210, 1570, -3655)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0194 : BasePool := (.leaf ⟨((3051, 2268,
    -5340), (2532, -5949, -1080), (-5220, -1560, -3645)), 0, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0195 : BasePool := (.node gPool5p32_pool32Part0193
    gPool5p32_pool32Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0196 : BasePool := (.node gPool5p32_pool32Part0192
    gPool5p32_pool32Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0197 : BasePool := (.leaf ⟨((3645, -5220, -1560), (-2532,
    -3285, 5076), (-4824, -2220, -3843)), 0, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0198 : BasePool := (.leaf ⟨((6147, 2004, -1080), (1260,
    -405, 6420), (1896, -6228, -765)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0199 : BasePool := (.node gPool5p32_pool32Part0197
    gPool5p32_pool32Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0200 : BasePool := (.leaf ⟨((-1755, -1560, -6120), (6120,
    -1989, -1248), (-1560, -6048, 1989)), 0, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0201 : BasePool := (.leaf ⟨((5431, 58, 3670), (3050,
    3575,
    -4570), (-2042, 5494, 2935)), 1, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0202 : BasePool := (.node gPool5p32_pool32Part0200
    gPool5p32_pool32Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0203 : BasePool := (.node gPool5p32_pool32Part0199
    gPool5p32_pool32Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0204 : BasePool := (.node gPool5p32_pool32Part0196
    gPool5p32_pool32Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0205 : BasePool := (.leaf ⟨((-1559, -4262, -4730), (-250,
    -4825, 4430), (-6362, 1234, 985)), 1, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0206 : BasePool := (.leaf ⟨((-1219, 92, 6440), (4508,
    -4669,
    920), (4600, 4600, 805)), 1, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0207 : BasePool := (.node gPool5p32_pool32Part0205
    gPool5p32_pool32Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0208 : BasePool := (.leaf ⟨((-5605, 1520, -3040), (-3344,
    -3515, 4408), (-608, 5320, 3781)), 1, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0209 : BasePool := (.leaf ⟨((-2855, 4030, 4310), (-5830,
    -2665, -1370), (910, -4430, 4745)), 2, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0210 : BasePool := (.node gPool5p32_pool32Part0208
    gPool5p32_pool32Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0211 : BasePool := (.node gPool5p32_pool32Part0207
    gPool5p32_pool32Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0212 : BasePool := (.leaf ⟨((-3285, -2220, -5220),
    (-1020,
    6165, -1980), (5580, -180, -3435)), 0, 0, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0213 : BasePool := (.leaf ⟨((-5405, -1472, -3404), (3680,
    -2875, -4600), (-460, -5704, 3197)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0214 : BasePool := (.node gPool5p32_pool32Part0212
    gPool5p32_pool32Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0215 : BasePool := (.leaf ⟨((-3481, 5042, 2330), (5410,
    2455, 2770), (1258, 3394, -5465)), 1, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0216 : BasePool := (.leaf ⟨((-5909, -2660, -988), (-2812,
    5795, 1216), (380, 1520, -6365)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0217 : BasePool := (.node gPool5p32_pool32Part0215
    gPool5p32_pool32Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0218 : BasePool := (.node gPool5p32_pool32Part0214
    gPool5p32_pool32Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0219 : BasePool := (.node gPool5p32_pool32Part0211
    gPool5p32_pool32Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0220 : BasePool := (.node gPool5p32_pool32Part0204
    gPool5p32_pool32Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0221 : BasePool := (.leaf ⟨((5475, -180, -3600), (2988,
    -3435, 4716), (-2016, -5580,
    -2787)), 0, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0222 : BasePool := (.leaf ⟨((-5977, -2686, 170), (2686,
    -5927, 790), (-170, 790, 6505)),
    1, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0223 : BasePool := (.node gPool5p32_pool32Part0221
    gPool5p32_pool32Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0224 : BasePool := (.leaf ⟨((-5977, 86, 2690), (-2186,
    -3977, -4730), (1570, -5210, 3655)),
    1, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0225 : BasePool := (.leaf ⟨((-2345, -790, 6070), (-3962,
    -4759, -2150), (4666, -4438, 1225)), 3, 4,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0226 : BasePool := (.node gPool5p32_pool32Part0224
    gPool5p32_pool32Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0227 : BasePool := (.node gPool5p32_pool32Part0223
    gPool5p32_pool32Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0228 : BasePool := (.leaf ⟨((5795, -2660, 1520), (2812,
    5909, -380), (-1216, 988, 6365)),
    3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0229 : BasePool := (.leaf ⟨((405, 1260, -6420), (-3780,
    -5205, -1260), (-5340, 3780, 405)), 0, 0,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0230 : BasePool := (.node gPool5p32_pool32Part0228
    gPool5p32_pool32Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0231 : BasePool := (.leaf ⟨((1945, 2330, -5810), (3470,
    -5465, -1030), (-5210, -2770, -2855)), 3,
    0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0232 : BasePool := (.leaf ⟨((-6455, -530, -1010), (1030,
    -215, -6470), (490, -6530, 295)), 1, 0, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0233 : BasePool := (.node gPool5p32_pool32Part0231
    gPool5p32_pool32Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0234 : BasePool := (.node gPool5p32_pool32Part0230
    gPool5p32_pool32Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0235 : BasePool := (.node gPool5p32_pool32Part0227
    gPool5p32_pool32Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0236 : BasePool := (.leaf ⟨((6295, -370, -1790), (-1030,
    4585, -4570), (1510, 4670,
    4345)), 3, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0237 : BasePool := (.leaf ⟨((1755, -4920, -3960), (-5832,
    315, -2976), (2424, 4320,
    -4293)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0238 : BasePool := (.node gPool5p32_pool32Part0236
    gPool5p32_pool32Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0239 : BasePool := (.leaf ⟨((-3285, 1356, -5508), (5580,
    1917, -2856), (1020,
    -6120, -2115)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0240 : BasePool := (.leaf ⟨((-359, -3338, -5630), (-5990,
    -2105, 1630), (-2638,
    5234, -2935)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0241 : BasePool := (.node gPool5p32_pool32Part0239
    gPool5p32_pool32Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0242 : BasePool := (.node gPool5p32_pool32Part0238
    gPool5p32_pool32Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0243 : BasePool := (.leaf ⟨((-3865, 2786, 4502), (-4270,
    1655,
    -4690), (-3130, -5698, 839)), 1, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0244 : BasePool := (.leaf ⟨((3065, -3430, -4670), (-4298,
    -4889,
    770), (-3886, 2702, -4535)), 2, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0245 : BasePool := (.node gPool5p32_pool32Part0243
    gPool5p32_pool32Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0246 : BasePool := (.leaf ⟨((6265, 1214, 1498), (1630,
    -6055,
    -1910), (1030, 2198, -6089)), 3, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0247 : BasePool := (.leaf ⟨((-2455, 4174, 4418), (-4670,
    -4345,
    1510), (3890, -2582, 4601)), 3, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0248 : BasePool := (.node gPool5p32_pool32Part0246
    gPool5p32_pool32Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0249 : BasePool := (.node gPool5p32_pool32Part0245
    gPool5p32_pool32Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0250 : BasePool := (.node gPool5p32_pool32Part0242
    gPool5p32_pool32Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0251 : BasePool := (.node gPool5p32_pool32Part0235
    gPool5p32_pool32Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0252 : BasePool := (.node gPool5p32_pool32Part0220
    gPool5p32_pool32Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0253 : BasePool := (.node gPool5p32_pool32Part0189
    gPool5p32_pool32Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0254 : BasePool := (.node gPool5p32_pool32Part0126
    gPool5p32_pool32Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0255 : BasePool := (.leaf ⟨((-455, -4430, -4810), (2330,
    -4615, 4030), (-6110, -1430, 1895)), 2, 0, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0256 : BasePool := (.leaf ⟨((-6185, -2030, -770), (-2170,
    5705, 2390), (-70, 2510, -6055)), 1, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0257 : BasePool := (.node gPool5p32_pool32Part0255
    gPool5p32_pool32Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0258 : BasePool := (.leaf ⟨((-1175, -5570, 3250), (4550,
    1625, 4430), (-4570, 3050, 3575)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0259 : BasePool := (.leaf ⟨((55, -4130, 5090), (-1370,
    -4985, -4030), (6410, -1030, -905)), 2, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0260 : BasePool := (.node gPool5p32_pool32Part0258
    gPool5p32_pool32Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0261 : BasePool := (.node gPool5p32_pool32Part0257
    gPool5p32_pool32Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0262 : BasePool := (.leaf ⟨((1989, 6048, 1560), (1248,
    -1989, 6120), (6120, -1560, -1755)), 0, 4,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0263 : BasePool := (.leaf ⟨((-4125, -2700, 4320), (-2700,
    -3555, -4800), (4320, -4800, 1125)), 0, 0, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0264 : BasePool := (.node gPool5p32_pool32Part0262
    gPool5p32_pool32Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0265 : BasePool := (.leaf ⟨((2455, -3470, 4990), (3130,
    5335, 2170), (-5210, 1570, 3655)), 1, 0, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0266 : BasePool := (.leaf ⟨((4989, -1548, 3960), (3852,
    -939, -5220), (1800, 6300, 195)), 0, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0267 : BasePool := (.node gPool5p32_pool32Part0265
    gPool5p32_pool32Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0268 : BasePool := (.node gPool5p32_pool32Part0264
    gPool5p32_pool32Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0269 : BasePool := (.node gPool5p32_pool32Part0261
    gPool5p32_pool32Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0270 : BasePool := (.leaf ⟨((-1557, -3276, 5460), (-5460,
    -2205, -2880), (3276, -5232,
    -2205)), 0, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0271 : BasePool := (.leaf ⟨((-3429, -5328, 1680), (-4272,
    3771, 3240), (-3600, 600,
    -5445)), 0, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0272 : BasePool := (.node gPool5p32_pool32Part0270
    gPool5p32_pool32Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0273 : BasePool := (.leaf ⟨((-939, 3852, -5220), (1548,
    -4989, -3960), (-6300,
    -1800, -195)), 0, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0274 : BasePool := (.leaf ⟨((3555, 5460, -720), (-2700,
    981,
    -5892), (-4800, 3492,
    2781)), 0, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0275 : BasePool := (.node gPool5p32_pool32Part0273
    gPool5p32_pool32Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0276 : BasePool := (.node gPool5p32_pool32Part0272
    gPool5p32_pool32Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0277 : BasePool := (.leaf ⟨((-4937, -1910, -3866),
    (-3130,
    -2455, 5210),
    (-2966, 5770, 937)), 1, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0278 : BasePool := (.leaf ⟨((-3977, -4730, -2186), (5210,
    -3655, -1570), (-86,
    -2690, 5977)), 1, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0279 : BasePool := (.node gPool5p32_pool32Part0277
    gPool5p32_pool32Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0280 : BasePool := (.leaf ⟨((2473, -5990, -986), (6070,
    2455, 310), (86,
    -1030, 6473)), 1, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0281 : BasePool := (.leaf ⟨((-569, -4958, -4250), (1490,
    4055, -4930), (6358, -1394,
    775)), 1, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0282 : BasePool := (.node gPool5p32_pool32Part0280
    gPool5p32_pool32Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0283 : BasePool := (.node gPool5p32_pool32Part0279
    gPool5p32_pool32Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0284 : BasePool := (.node gPool5p32_pool32Part0276
    gPool5p32_pool32Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0285 : BasePool := (.node gPool5p32_pool32Part0269
    gPool5p32_pool32Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0286 : BasePool := (.leaf ⟨((-1015, 770, -6430), (2402,
    6089, 350), (6014, -2302, -1225)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0287 : BasePool := (.leaf ⟨((-5161, 3698, -1630), (590,
    3305,
    5630), (3998, 4286, -2935)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0288 : BasePool := (.node gPool5p32_pool32Part0286
    gPool5p32_pool32Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0289 : BasePool := (.leaf ⟨((-3991, -5062, 1190), (-2710,
    3305,
    4970), (-4438, 2534, -4105)), 1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0290 : BasePool := (.leaf ⟨((2233, 3094, 5330), (-806,
    5767,
    -3010),
    (-6110, 370, 2345)), 2, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0291 : BasePool := (.node gPool5p32_pool32Part0289
    gPool5p32_pool32Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0292 : BasePool := (.node gPool5p32_pool32Part0288
    gPool5p32_pool32Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0293 : BasePool := (.leaf ⟨((-1225, 5450, 3430), (-3578,
    -3479,
    4250), (5354, -1078, 3625)), 2, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0294 : BasePool := (.leaf ⟨((-4409, -3590, -3262),
    (-1238,
    5095,
    -3934), (4690, -2030, -4105)), 2, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0295 : BasePool := (.node gPool5p32_pool32Part0293
    gPool5p32_pool32Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0296 : BasePool := (.leaf ⟨((55, 3730, 5390), (974,
    -5335,
    3682), (6482, 770, -599)), 2, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0297 : BasePool := (.leaf ⟨((-1225, 6146, -1922), (-1070,
    1735, 6230),
    (6350, 1478, 679)), 2, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0298 : BasePool := (.node gPool5p32_pool32Part0296
    gPool5p32_pool32Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0299 : BasePool := (.node gPool5p32_pool32Part0295
    gPool5p32_pool32Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0300 : BasePool := (.node gPool5p32_pool32Part0292
    gPool5p32_pool32Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0301 : BasePool := (.leaf ⟨((-1895, -5090, -3670),
    (6190, -887, -1966), (1030, -4034, 5063)), 2, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0302 : BasePool := (.leaf ⟨((-1015, 6014, -2402),
    (-6430, -1225, -350), (-770, 2302, 6089)), 2, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0303 : BasePool := (.node gPool5p32_pool32Part0301
    gPool5p32_pool32Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0304 : BasePool := (.leaf ⟨((5353, 3254, 1930),
    (3754, -4153, -3410), (-470, 3890, -5255)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0305 : BasePool := (.leaf ⟨((-4055, -3130, 4090), (1766,
    -5735, -2638), (4838, -530, 4391)), 3, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0306 : BasePool := (.node gPool5p32_pool32Part0304
    gPool5p32_pool32Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0307 : BasePool := (.node gPool5p32_pool32Part0303
    gPool5p32_pool32Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0308 : BasePool := (.leaf ⟨((-3065, -5530,
    -1730), (-4474, 1015, 4682), (-3682, 3370, -4249)), 3, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0309 : BasePool := (.leaf ⟨((-2105, -5770,
    2290), (-6074, 1415, -2018), (1282, -2770, -5801)), 3, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0310 : BasePool := (.node gPool5p32_pool32Part0308
    gPool5p32_pool32Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0311 : BasePool := (.leaf ⟨((889,
    -5902, 2710), (5810, 1945, 2330), (-2902, 2086, 5495)), 3, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0312 : BasePool := (.leaf ⟨((5335, 974,
    3682), (-3730, 55, 5390), (770, -6482, 599)), 3, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0313 : BasePool := (.node gPool5p32_pool32Part0311
    gPool5p32_pool32Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0314 : BasePool := (.node gPool5p32_pool32Part0310
    gPool5p32_pool32Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0315 : BasePool := (.node gPool5p32_pool32Part0307
    gPool5p32_pool32Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0316 : BasePool := (.node gPool5p32_pool32Part0300
    gPool5p32_pool32Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0317 : BasePool := (.node gPool5p32_pool32Part0285
    gPool5p32_pool32Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0318 : BasePool := (.leaf ⟨((2455, 5762, -1934), (2290,
    -2809, -5462), (-5630, 1370, -3065)), 3, 5, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0319 : BasePool := (.leaf ⟨((3305, 4150, -3850), (1210,
    -4873, -4214), (-5530, 1414, -3223)), 3, 5, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0320 : BasePool := (.node gPool5p32_pool32Part0318
    gPool5p32_pool32Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0321 : BasePool := (.leaf ⟨((4117, -3220, -3956), (-644,
    4715, -4508), (5060, 3220, 2645)), 3, 3,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0322 : BasePool := (.leaf ⟨((695, -790, -6470), (6110,
    2345,
    370), (2270, -6070, 985)), 2, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0323 : BasePool := (.node gPool5p32_pool32Part0321
    gPool5p32_pool32Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0324 : BasePool := (.node gPool5p32_pool32Part0320
    gPool5p32_pool32Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0325 : BasePool := (.leaf ⟨((-3051, 5220, -2532), (-5340,
    -3645, -1080), (-2268, 1560, 5949)), 0,
    3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0326 : BasePool := (.leaf ⟨((4515, 4752, 36), (4320,
    -4125,
    2700), (1980, -1836, -5973)), 0, 5, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0327 : BasePool := (.node gPool5p32_pool32Part0325
    gPool5p32_pool32Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0328 : BasePool := (.leaf ⟨((3065, 4934, -3038), (3430,
    1225, 5450), (4670, -4138, -2009)), 2, 5, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0329 : BasePool := (.leaf ⟨((-4345, 1310, -4730), (4010,
    -2695, -4430), (-2830, -5830, 985)), 2, 0, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0330 : BasePool := (.node gPool5p32_pool32Part0328
    gPool5p32_pool32Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0331 : BasePool := (.node gPool5p32_pool32Part0327
    gPool5p32_pool32Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0332 : BasePool := (.node gPool5p32_pool32Part0324
    gPool5p32_pool32Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0333 : BasePool := (.leaf ⟨((4923, 264, -4320), (1800,
    -6075, 1680), (-3936, -2448,
    -4635)), 0, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0334 : BasePool := (.leaf ⟨((-4985, -2686, -3302),
    (-4030,
    4615, 2330), (1370, 3802,
    -5161)), 3, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0335 : BasePool := (.node gPool5p32_pool32Part0333
    gPool5p32_pool32Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0336 : BasePool := (.leaf ⟨((2205, -2640, -5580), (5760,
    -1251, 2868), (-2220,
    -5868, 1899)), 0, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0337 : BasePool := (.leaf ⟨((6055, 2290, 1030), (1910,
    -2455, -5770), (-1630, 5630,
    -2935)), 1, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0338 : BasePool := (.node gPool5p32_pool32Part0336
    gPool5p32_pool32Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0339 : BasePool := (.node gPool5p32_pool32Part0335
    gPool5p32_pool32Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0340 : BasePool := (.leaf ⟨((-1625, -4430, 4550), (3050,
    3575, 4570),
    (-5570, 3250, 1175)), 2, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0341 : BasePool := (.leaf ⟨((-775, -1430, 6350), (2350,
    -6025, -1070), (6070,
    2150, 1225)), 3, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0342 : BasePool := (.node gPool5p32_pool32Part0340
    gPool5p32_pool32Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0343 : BasePool := (.leaf ⟨((-4395, 180, 4860), (3060,
    -4989, 2952), (3780,
    4248, 3261)), 0, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0344 : BasePool := (.leaf ⟨((3065, -3430, 4670), (-4298,
    -4889, -770), (3886, -2702,
    -4535)), 1, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0345 : BasePool := (.node gPool5p32_pool32Part0343
    gPool5p32_pool32Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0346 : BasePool := (.node gPool5p32_pool32Part0342
    gPool5p32_pool32Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0347 : BasePool := (.node gPool5p32_pool32Part0339
    gPool5p32_pool32Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0348 : BasePool := (.node gPool5p32_pool32Part0332
    gPool5p32_pool32Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0349 : BasePool := (.leaf ⟨((377, 5714, -3190), (6386,
    377, 1430), (1430, -3190, -5545)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0350 : BasePool := (.leaf ⟨((-6455, 226, -1118), (-530,
    5095,
    4090), (1010, 4118, -4999)), 1, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0351 : BasePool := (.node gPool5p32_pool32Part0349
    gPool5p32_pool32Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0352 : BasePool := (.leaf ⟨((343, -5450, 3626), (4010,
    -2695,
    -4430), (5174, 2450, 3193)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0353 : BasePool := (.leaf ⟨((-2105, -470, 6190), (-1630,
    -6265,
    -1030), (5990, -1870, 1895)), 1, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0354 : BasePool := (.node gPool5p32_pool32Part0352
    gPool5p32_pool32Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0355 : BasePool := (.node gPool5p32_pool32Part0351
    gPool5p32_pool32Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0356 : BasePool := (.leaf ⟨((-2455, -5770, -1910),
    (5630, -2935, 1630), (-2290, -1030, 6055)), 2, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0357 : BasePool := (.leaf ⟨((-3575, -3250, -4430),
    (-4570, -1175, 4550), (-3050, 5570, -1625)), 3, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0358 : BasePool := (.node gPool5p32_pool32Part0356
    gPool5p32_pool32Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0359 : BasePool := (.leaf ⟨((-3045, -2880,
    5040), (4032, 3045, 4176), (-4176, 5040, 357)), 0, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0360 : BasePool := (.leaf ⟨((6525, 180, -600), (588,
    405, 6516), (216, -6540, 387)), 0, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0361 : BasePool := (.node gPool5p32_pool32Part0359
    gPool5p32_pool32Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0362 : BasePool := (.node gPool5p32_pool32Part0358
    gPool5p32_pool32Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0363 : BasePool := (.node gPool5p32_pool32Part0355
    gPool5p32_pool32Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0364 : BasePool := (.leaf ⟨((-2585, -1730,
    5770), (5822, -2329, 1910), (1546, 5878, 2455)), 1, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0365 : BasePool := (.leaf ⟨((1687, 5866, -2390),
    (6166, -2087, -770), (-1450, -2050, -6055)), 1, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0366 : BasePool := (.node gPool5p32_pool32Part0364
    gPool5p32_pool32Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0367 : BasePool := (.leaf ⟨((-775, 4250,
    -4930), (-442, 4919, 4310), (6494, 842, -295)), 1, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0368 : BasePool := (.leaf ⟨((-5767, 3110, 194),
    (250, 55, 6550), (3106, 5770, -167)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0369 : BasePool := (.node gPool5p32_pool32Part0367
    gPool5p32_pool32Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0370 : BasePool := (.node gPool5p32_pool32Part0366
    gPool5p32_pool32Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0371 : BasePool := (.leaf ⟨((-4985, -1370,
    4030), (-3302, 5161, -2330), (-2686, -3802, -4615)), 1, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0372 : BasePool := (.leaf ⟨((6185, -1162,
    -1834), (70, 5641, -3338), (2170, 3130, 5335)), 1, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0373 : BasePool := (.node gPool5p32_pool32Part0371
    gPool5p32_pool32Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0374 : BasePool := (.leaf ⟨((-3095, -2030,
    -5410), (-3214, 5705, -302), (4802, 2510, -3689)), 2, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0375 : BasePool := (.leaf ⟨((-569, 5830, 2942),
    (-6442, -985, 706), (1070, -2830, 5815)), 2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0376 : BasePool := (.node gPool5p32_pool32Part0374
    gPool5p32_pool32Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0377 : BasePool := (.node gPool5p32_pool32Part0373
    gPool5p32_pool32Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0378 : BasePool := (.node gPool5p32_pool32Part0370
    gPool5p32_pool32Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0379 : BasePool := (.node gPool5p32_pool32Part0363
    gPool5p32_pool32Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0380 : BasePool := (.node gPool5p32_pool32Part0348
    gPool5p32_pool32Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0381 : BasePool := (.node gPool5p32_pool32Part0317
    gPool5p32_pool32Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0382 : BasePool := (.leaf ⟨((-6025, 2350, 1070), (-862,
    -4391, 4790), (2434, 4262, 4345)), 3, 1,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0383 : BasePool := (.leaf ⟨((-4985, 1370, 4030), (3302,
    5161, 2330), (-2686, 3802, -4615)), 3, 1, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0384 : BasePool := (.node gPool5p32_pool32Part0382
    gPool5p32_pool32Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0385 : BasePool := (.leaf ⟨((-4759, -2150, 3962), (-4438,
    1225, -4666), (790, -6070, -2345)), 3, 3,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0386 : BasePool := (.leaf ⟨((2455, 1910, 5770), (5878,
    -2329, -1730), (1546, 5822, -2585)), 3, 4, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0387 : BasePool := (.node gPool5p32_pool32Part0385
    gPool5p32_pool32Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0388 : BasePool := (.node gPool5p32_pool32Part0384
    gPool5p32_pool32Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0389 : BasePool := (.leaf ⟨((-3611, 1840, 5152), (-1840,
    5405, -3220), (-5152, -3220,
    -2461)), 1, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0390 : BasePool := (.leaf ⟨((-675, 1680, -6300), (1680,
    -6075, -1800), (-6300, -1800,
    195)), 0, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0391 : BasePool := (.node gPool5p32_pool32Part0389
    gPool5p32_pool32Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0392 : BasePool := (.leaf ⟨((765, -1080, 6420), (-5448,
    -3645, 36), (3564, -5340,
    -1323)), 0, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0393 : BasePool := (.leaf ⟨((195, 2340, -6120), (36,
    -6123,
    -2340), (-6552, 36, -195)),
    0, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0394 : BasePool := (.node gPool5p32_pool32Part0392
    gPool5p32_pool32Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0395 : BasePool := (.node gPool5p32_pool32Part0391
    gPool5p32_pool32Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0396 : BasePool := (.node gPool5p32_pool32Part0388
    gPool5p32_pool32Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0397 : BasePool := (.leaf ⟨((2137, -1034, 6110), (1034,
    -6313, -1430),
    (6110, 1430, -1895)), 2, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0398 : BasePool := (.leaf ⟨((2695, -5090, -3130), (5918,
    1799, 2170), (-826,
    -3718, 5335)), 2, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0399 : BasePool := (.node gPool5p32_pool32Part0397
    gPool5p32_pool32Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0400 : BasePool := (.leaf ⟨((4535, -4670, 770), (-3886,
    -3065, 4298),
    (-2702, -3430, -4889)), 3, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0401 : BasePool := (.leaf ⟨((4055, -1766, 4838), (3130,
    5735, -530),
    (-4090, 2638, 4391)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0402 : BasePool := (.node gPool5p32_pool32Part0400
    gPool5p32_pool32Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0403 : BasePool := (.node gPool5p32_pool32Part0399
    gPool5p32_pool32Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0404 : BasePool := (.leaf ⟨((1955, 3680, 5060), (-1840,
    5405, -3220), (-5980, -460, 2645)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0405 : BasePool := (.leaf ⟨((-5635, 2024, 2668), (920,
    5957,
    -2576), (-3220, -1840, -5405)), 2, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0406 : BasePool := (.node gPool5p32_pool32Part0404
    gPool5p32_pool32Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0407 : BasePool := (.leaf ⟨((5255, 470, -3890), (1570,
    -6215, 1370), (-3590, -2030, -5095)), 2, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0408 : BasePool := (.leaf ⟨((6055, 70, -2510), (-1450,
    5447,
    -3346), (2050, 3646, 5047)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0409 : BasePool := (.node gPool5p32_pool32Part0407
    gPool5p32_pool32Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0410 : BasePool := (.node gPool5p32_pool32Part0406
    gPool5p32_pool32Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0411 : BasePool := (.node gPool5p32_pool32Part0403
    gPool5p32_pool32Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0412 : BasePool := (.node gPool5p32_pool32Part0396
    gPool5p32_pool32Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0413 : BasePool := (.leaf ⟨((6265,
    -1870, -470), (-1922, -5929, -2030), (154, 2078, -6215)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0414 : BasePool := (.leaf ⟨((1955, 5980,
    -1840), (-92, 1955, 6256), (6256, -1840, 667)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0415 : BasePool := (.node gPool5p32_pool32Part0413
    gPool5p32_pool32Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0416 : BasePool := (.leaf ⟨((-3655, 1570,
    5210), (2170, -5335, 3130), (4990, 3470, 2455)), 3, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0417 : BasePool := (.leaf ⟨((5085, -1680, -3780),
    (2016, 6237, -60), (3612, -1116, 5355)), 0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0418 : BasePool := (.node gPool5p32_pool32Part0416
    gPool5p32_pool32Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0419 : BasePool := (.node gPool5p32_pool32Part0415
    gPool5p32_pool32Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0420 : BasePool := (.leaf ⟨((-2875, -4600,
    3680), (5704, -3197, 460), (1472, 3404, 5405)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0421 : BasePool := (.leaf ⟨((3971, 1672, 4940),
    (-3800, -3325, 4180), (3572, -5396, -1045)), 3, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0422 : BasePool := (.node gPool5p32_pool32Part0420
    gPool5p32_pool32Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0423 : BasePool := (.leaf ⟨((475, -3800,
    -5320), (6232, -1349, 1520), (-1976, -5168, 3515)), 2, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0424 : BasePool := (.leaf ⟨((-2665, -5830,
    1370), (-4030, 2855, 4310), (-4430, 910, -4745)), 1, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0425 : BasePool := (.node gPool5p32_pool32Part0423
    gPool5p32_pool32Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0426 : BasePool := (.node gPool5p32_pool32Part0422
    gPool5p32_pool32Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0427 : BasePool := (.node gPool5p32_pool32Part0419
    gPool5p32_pool32Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0428 : BasePool := (.leaf ⟨((-3095, -3110, 4870), (-3710,
    5305, 1030), (-4430, -2270, -4265)), 1, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0429 : BasePool := (.leaf ⟨((3305, 350, -5650), (5350,
    1945,
    3250), (1850, -6250, 695)), 1, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0430 : BasePool := (.node gPool5p32_pool32Part0428
    gPool5p32_pool32Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0431 : BasePool := (.leaf ⟨((2787, 4716, -3600), (5580,
    -3435, -180), (-2016, -2988, -5475)), 0, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0432 : BasePool := (.leaf ⟨((-4059, -3960, 3288), (-4920,
    1755, -3960), (1512, -4920, -4059)), 0, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0433 : BasePool := (.node gPool5p32_pool32Part0431
    gPool5p32_pool32Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0434 : BasePool := (.node gPool5p32_pool32Part0430
    gPool5p32_pool32Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0435 : BasePool := (.leaf ⟨((5355, -3060, -2220), (-2220,
    -5661, 2448), (-3060, -1248, -5661)), 0,
    6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0436 : BasePool := (.leaf ⟨((-1367, 2794, 5770), (-5606,
    -3383, 310), (3110, -4870, 3095)), 1, 1, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0437 : BasePool := (.node gPool5p32_pool32Part0435
    gPool5p32_pool32Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0438 : BasePool := (.leaf ⟨((-185, -6230, -2030), (-6538,
    41, 470), (-434, 2038, -6215)), 1, 1, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0439 : BasePool := (.leaf ⟨((-5705, -3170, 610), (-2510,
    3577, -4886), (2030, -4486, -4327)), 1, 6, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0440 : BasePool := (.node gPool5p32_pool32Part0438
    gPool5p32_pool32Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0441 : BasePool := (.node gPool5p32_pool32Part0437
    gPool5p32_pool32Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0442 : BasePool := (.node gPool5p32_pool32Part0434
    gPool5p32_pool32Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0443 : BasePool := (.node gPool5p32_pool32Part0427
    gPool5p32_pool32Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0444 : BasePool := (.node gPool5p32_pool32Part0412
    gPool5p32_pool32Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0445 : BasePool := (.leaf ⟨((1897, 3430, -5254), (3590,
    -5095,
    -2030), (-5146, -2290, -3353)), 2, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0446 : BasePool := (.leaf ⟨((2777, 530, 5914), (-3890,
    5095,
    1370), (-4486, -4090, 2473)), 2, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0447 : BasePool := (.node gPool5p32_pool32Part0445
    gPool5p32_pool32Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0448 : BasePool := (.leaf ⟨((-2105, -4670, -4090),
    (-1630,
    4583, -4394), (5990, -394, -2633)), 2, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0449 : BasePool := (.leaf ⟨((-5705, 2510, -2030), (-302,
    3689,
    5410), (3214, 4802, -3095)), 3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0450 : BasePool := (.node gPool5p32_pool32Part0448
    gPool5p32_pool32Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0451 : BasePool := (.node gPool5p32_pool32Part0447
    gPool5p32_pool32Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0452 : BasePool := (.leaf ⟨((-1511, 6350, -602),
    (5998, 1625, 2086), (2170, -70, -6185)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0453 : BasePool := (.leaf ⟨((1639, -1402, 6190), (5990,
    2455, -1030), (-2098, 5914, 1895)), 3, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0454 : BasePool := (.node gPool5p32_pool32Part0452
    gPool5p32_pool32Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0455 : BasePool := (.leaf ⟨((-2455, -310, -6070),
    (-5410, 3095, 2030), (2770, 5770, -1415)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0456 : BasePool := (.leaf ⟨((1881, -1710, -6042), (6270,
    855, 1710), (342, -6270, 1881)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0457 : BasePool := (.node gPool5p32_pool32Part0455
    gPool5p32_pool32Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0458 : BasePool := (.node gPool5p32_pool32Part0454
    gPool5p32_pool32Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0459 : BasePool := (.node gPool5p32_pool32Part0451
    gPool5p32_pool32Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0460 : BasePool := (.leaf ⟨((-931, 608,
    -6460), (-1520, -6365, -380), (-6308, 1444, 1045)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0461 : BasePool := (.leaf ⟨((-2105, -1630,
    -5990), (470, 6265, -1870), (6190, -1030, -1895)), 3, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0462 : BasePool := (.node gPool5p32_pool32Part0460
    gPool5p32_pool32Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0463 : BasePool := (.leaf ⟨((-195,
    -2340, 6120), (5220, 3645, 1560), (-3960, 4920, 1755)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0464 : BasePool := (.leaf ⟨((-1993, -6074,
    -1450), (5626, -2407, 2350), (-2710, -530, 5945)), 3, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0465 : BasePool := (.node gPool5p32_pool32Part0463
    gPool5p32_pool32Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0466 : BasePool := (.node gPool5p32_pool32Part0462
    gPool5p32_pool32Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0467 : BasePool := (.leaf ⟨((2875, -3680, 4600), (-3680,
    2875, 4600), (-4600, -4600, -805)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0468 : BasePool := (.leaf ⟨((-1955, -5060, -3680),
    (-5980,
    2645, -460), (1840, 3220, -5405)), 1, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0469 : BasePool := (.node gPool5p32_pool32Part0467
    gPool5p32_pool32Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0470 : BasePool := (.leaf ⟨((855, -1710, 6270), (-6270,
    -1881, 342), (1710, -6042, -1881)), 0, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0471 : BasePool := (.leaf ⟨((855, 1710, -6270), (6270,
    -1881, 342), (-1710, -6042, -1881)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0472 : BasePool := (.node gPool5p32_pool32Part0470
    gPool5p32_pool32Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0473 : BasePool := (.node gPool5p32_pool32Part0469
    gPool5p32_pool32Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0474 : BasePool := (.node gPool5p32_pool32Part0466
    gPool5p32_pool32Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0475 : BasePool := (.node gPool5p32_pool32Part0459
    gPool5p32_pool32Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0476 : BasePool := (.leaf ⟨((2875, 3680, -4600), (3680,
    2875, 4600), (4600, -4600, -805)),
    4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0477 : BasePool := (.leaf ⟨((-1955, 5060, 3680), (5980,
    2645, -460), (-1840, 3220, -5405)), 4, 0,
    10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0478 : BasePool := (.node gPool5p32_pool32Part0476
    gPool5p32_pool32Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0479 : BasePool := (.leaf ⟨((3325, -3800, -4180), (-5320,
    -475, -3800), (1900, 5320, -3325)), 2,
    0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0480 : BasePool := (.leaf ⟨((-2645, 5060, 3220), (-3220,
    1771, -5428), (-5060, -3772, 1771)), 3, 6,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0481 : BasePool := (.node gPool5p32_pool32Part0479
    gPool5p32_pool32Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0482 : BasePool := (.node gPool5p32_pool32Part0478
    gPool5p32_pool32Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0483 : BasePool := (.leaf ⟨((6371, -460, 1472), (-460,
    5405,
    3680), (-1472, -3680,
    5221)), 1, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0484 : BasePool := (.leaf ⟨((-3611, 3680, 4048), (-3680,
    1955, -5060), (-4048, -5060,
    989)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0485 : BasePool := (.node gPool5p32_pool32Part0483
    gPool5p32_pool32Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0486 : BasePool := (.leaf ⟨((805, 920, -6440), (3128,
    5635,
    1196), (5704, -3220,
    253)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0487 : BasePool := (.leaf ⟨((1045, -4180, -4940), (-4940,
    2717, -3344), (4180, 4256,
    -2717)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0488 : BasePool := (.node gPool5p32_pool32Part0486
    gPool5p32_pool32Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0489 : BasePool := (.node gPool5p32_pool32Part0485
    gPool5p32_pool32Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0490 : BasePool := (.node gPool5p32_pool32Part0482
    gPool5p32_pool32Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0491 : BasePool := (.leaf ⟨((2645, -5060, -3220), (3956,
    4117,
    -3220), (4508, -644, 4715)), 3, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0492 : BasePool := (.leaf ⟨((1955, 1840, -5980), (1840,
    5819, 2392),
    (5980, -2392, 1219)), 3, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0493 : BasePool := (.node gPool5p32_pool32Part0491
    gPool5p32_pool32Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0494 : BasePool := (.leaf ⟨((-3325, -532, 5624), (1900,
    -6251, 532),
    (5320, 1900, 3325)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0495 : BasePool := (.leaf ⟨((-1045, -380, -6460), (-6460,
    -323, 1064), (-380,
    6536, -323)), 3, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0496 : BasePool := (.node gPool5p32_pool32Part0494
    gPool5p32_pool32Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0497 : BasePool := (.node gPool5p32_pool32Part0493
    gPool5p32_pool32Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0498 : BasePool := (.leaf ⟨((2645, 5612, 2116), (5980,
    -2645, -460),
    (460, 2116, -6187)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0499 : BasePool := (.leaf ⟨((1955, -1840, 5980), (-1840,
    5819, 2392), (-5980,
    -2392, 1219)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0500 : BasePool := (.node gPool5p32_pool32Part0498
    gPool5p32_pool32Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0501 : BasePool := (.leaf ⟨((2645, -3220, -5060), (5060,
    -1771, 3772),
    (-3220, -5428, 1771)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0502 : BasePool := (.leaf ⟨((6365, 380, 1520), (988,
    -5909,
    -2660), (1216,
    2812, -5795)), 1, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0503 : BasePool := (.node gPool5p32_pool32Part0501
    gPool5p32_pool32Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0504 : BasePool := (.node gPool5p32_pool32Part0500
    gPool5p32_pool32Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0505 : BasePool := (.node gPool5p32_pool32Part0497
    gPool5p32_pool32Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0506 : BasePool := (.node gPool5p32_pool32Part0490
    gPool5p32_pool32Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0507 : BasePool := (.node gPool5p32_pool32Part0475
    gPool5p32_pool32Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0508 : BasePool := (.node gPool5p32_pool32Part0444
    gPool5p32_pool32Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0509 : BasePool := (.node gPool5p32_pool32Part0381
    gPool5p32_pool32Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p32_pool32Part0510 : BasePool := (.node gPool5p32_pool32Part0254
    gPool5p32_pool32Part0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool5p32_pool32Part0510

theorem pool32_ok : poolValid 19 23 dirs19 dirs23 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
