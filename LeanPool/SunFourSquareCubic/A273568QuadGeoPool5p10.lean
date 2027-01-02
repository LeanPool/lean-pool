/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p10 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool10` for the quad geo pool5p10 case. -/
noncomputable abbrev gPool5p10_pool10Part0000 : BasePool := (.leaf ⟨((-4345, -3410, -3530), (1070,
    3943, -5126), (4790, -3974, -2057)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0001 : BasePool := (.leaf ⟨((-6055, 1450, 2050), (-70,
    -5447,
    3646), (2510, 3346, 5047)), 4, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0002 : BasePool := (.node gPool5p10_pool10Part0000
    gPool5p10_pool10Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0003 : BasePool := (.leaf ⟨((2695, -550, -5950), (5830,
    1673,
    2486), (1310, -6314, 1177)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0004 : BasePool := (.leaf ⟨((6215, -2078, 154), (2030,
    5929,
    -1922),
    (470, 1870, 6265)), 4, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0005 : BasePool := (.node gPool5p10_pool10Part0003
    gPool5p10_pool10Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0006 : BasePool := (.node gPool5p10_pool10Part0002
    gPool5p10_pool10Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0007 : BasePool := (.leaf ⟨((-1945, -5210, -3470), (5350,
    503,
    -3754), (3250, -3946, 4103)), 4, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0008 : BasePool := (.leaf ⟨((5815, -3022, 146), (2830,
    5321,
    -2578),
    (1070, 2350, 6025)), 4, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0009 : BasePool := (.node gPool5p10_pool10Part0007
    gPool5p10_pool10Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0010 : BasePool := (.leaf ⟨((185, -6398, 1414), (-2030,
    1289, 6098),
    (-6230, -610, -1945)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0011 : BasePool := (.leaf ⟨((-3305, 1010, 5570), (-2350,
    5623, -2414),
    (-5150, -3214, -2473)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0012 : BasePool := (.node gPool5p10_pool10Part0010
    gPool5p10_pool10Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0013 : BasePool := (.node gPool5p10_pool10Part0009
    gPool5p10_pool10Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0014 : BasePool := (.node gPool5p10_pool10Part0006
    gPool5p10_pool10Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0015 : BasePool := (.leaf ⟨((-3415, 4138, 3766),
    (2570, -2759, 5362), (4970, 4270, -185)), 4, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0016 : BasePool := (.leaf ⟨((3305, 4690, -3170), (-350,
    3833, 5306), (5650, -2506, 2183)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0017 : BasePool := (.node gPool5p10_pool10Part0015
    gPool5p10_pool10Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0018 : BasePool := (.leaf ⟨((5945, -2750, 250), (-2350,
    -4727, 3886), (-1450, -3614, -5273)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0019 : BasePool := (.leaf ⟨((4345, 3530, 3410), (-4790,
    2057,
    3974), (1070, -5126, 3943)), 4, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0020 : BasePool := (.node gPool5p10_pool10Part0018
    gPool5p10_pool10Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0021 : BasePool := (.node gPool5p10_pool10Part0017
    gPool5p10_pool10Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0022 : BasePool := (.leaf ⟨((5945, -2486, -1202),
    (2570, 6025, 250), (1010, -698, 6439)), 4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0023 : BasePool := (.leaf ⟨((-2455, -5630, 2290), (4990,
    -457, 4226), (-3470, 3326, 4457)), 4, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0024 : BasePool := (.node gPool5p10_pool10Part0022
    gPool5p10_pool10Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0025 : BasePool := (.leaf ⟨((-5335, 3718, 826), (2170,
    1799, 5918), (3130, 5090, -2695)), 4, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0026 : BasePool := (.leaf ⟨((805, -920, -6440), (6440,
    -805,
    920), (-920, -6440, 805)), 1, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0027 : BasePool := (.node gPool5p10_pool10Part0025
    gPool5p10_pool10Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0028 : BasePool := (.node gPool5p10_pool10Part0024
    gPool5p10_pool10Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0029 : BasePool := (.node gPool5p10_pool10Part0021
    gPool5p10_pool10Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0030 : BasePool := (.node gPool5p10_pool10Part0014
    gPool5p10_pool10Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0031 : BasePool := (.leaf ⟨((5175,
    -4002, 414), (-3450, -4761, -2898), (2070, 2070, -5865)), 0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0032 : BasePool := (.leaf ⟨((345, 2070,
    6210), (-6210, -1863, 966), (2070, -5934, 1863)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0033 : BasePool := (.node gPool5p10_pool10Part0031
    gPool5p10_pool10Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0034 : BasePool := (.leaf ⟨((-1863, 2070,
    5934), (-6210, 345, -2070), (-966, -6210, 1863)), 0, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0035 : BasePool := (.leaf ⟨((5175, 4002, -414),
    (3450, -4761, -2898), (-2070, 2070, -5865)), 0, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0036 : BasePool := (.node gPool5p10_pool10Part0034
    gPool5p10_pool10Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0037 : BasePool := (.node gPool5p10_pool10Part0033
    gPool5p10_pool10Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0038 : BasePool := (.leaf ⟨((1045,
    4180, -4940), (380, -5035, -4180), (-6460, 380, -1045)), 1, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0039 : BasePool := (.leaf ⟨((2875, -4600,
    3680), (4600, -805, -4600), (3680, 4600, 2875)), 4, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0040 : BasePool := (.node gPool5p10_pool10Part0038
    gPool5p10_pool10Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0041 : BasePool := (.leaf ⟨((1449, -5382,
    3450), (6210, 345, -2070), (1518, 3726, 5175)), 0, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0042 : BasePool := (.leaf ⟨((3705, -1710, -5130),
    (1710, -5529, 3078), (-5130, -3078, -2679)), 0, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0043 : BasePool := (.node gPool5p10_pool10Part0041
    gPool5p10_pool10Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0044 : BasePool := (.node gPool5p10_pool10Part0040
    gPool5p10_pool10Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0045 : BasePool := (.node gPool5p10_pool10Part0037
    gPool5p10_pool10Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0046 : BasePool := (.leaf ⟨((-1955, -5980, 1840), (-5980,
    1219, -2392), (1840, -2392, -5819)), 3, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0047 : BasePool := (.leaf ⟨((-3781, -5320, 608), (-4408,
    3515, 3344), (-3040, 1520, -5605)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0048 : BasePool := (.node gPool5p10_pool10Part0046
    gPool5p10_pool10Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0049 : BasePool := (.leaf ⟨((3435, -1980, 5220), (180,
    6165,
    2220), (-5580, -1020, 3285)), 0, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0050 : BasePool := (.leaf ⟨((1155, -3240, -5580), (-2520,
    -5445, 2640), (-5940, 1680, -2205)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0051 : BasePool := (.node gPool5p10_pool10Part0049
    gPool5p10_pool10Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0052 : BasePool := (.node gPool5p10_pool10Part0048
    gPool5p10_pool10Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0053 : BasePool := (.leaf ⟨((4985, 1370, -4030), (4130,
    -55,
    5090), (1030, -6410, -905)), 1, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0054 : BasePool := (.leaf ⟨((-775, -6350, -1430), (-6070,
    1225, -2150), (2350, 1070, -6025)), 4, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0055 : BasePool := (.node gPool5p10_pool10Part0053
    gPool5p10_pool10Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0056 : BasePool := (.leaf ⟨((3555, 720, -5460), (-4800,
    -2781, -3492), (-2700, 5892, -981)), 0, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0057 : BasePool := (.leaf ⟨((-775, 1430, 6350), (-2350,
    -6025, 1070), (6070, -2150, 1225)), 1, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0058 : BasePool := (.node gPool5p10_pool10Part0056
    gPool5p10_pool10Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0059 : BasePool := (.node gPool5p10_pool10Part0055
    gPool5p10_pool10Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0060 : BasePool := (.node gPool5p10_pool10Part0052
    gPool5p10_pool10Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0061 : BasePool := (.node gPool5p10_pool10Part0045
    gPool5p10_pool10Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0062 : BasePool := (.node gPool5p10_pool10Part0030
    gPool5p10_pool10Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0063 : BasePool := (.leaf ⟨((-1735, 4870, -4030), (1070,
    4345, 4790), (6230,
    610, -1945)), 3, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0064 : BasePool := (.leaf ⟨((477, -5040, 4164), (3936,
    3555,
    3852), (-5220, 2220,
    3285)), 0, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0065 : BasePool := (.node gPool5p10_pool10Part0063
    gPool5p10_pool10Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0066 : BasePool := (.leaf ⟨((315, 2880, -5880), (-1344,
    -5733, -2880), (-6408,
    1344, 315)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0067 : BasePool := (.leaf ⟨((2115, -5508, 2856), (-1020,
    -3285, -5580), (6120, 1356,
    -1917)), 0, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0068 : BasePool := (.node gPool5p10_pool10Part0066
    gPool5p10_pool10Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0069 : BasePool := (.node gPool5p10_pool10Part0065
    gPool5p10_pool10Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0070 : BasePool := (.leaf ⟨((315, -504, 6528), (5880,
    -2853,
    -504), (2880,
    5880, 315)), 0, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0071 : BasePool := (.leaf ⟨((-5445, -2520, 2640), (600,
    4059, 5112), (-3600, 4488,
    -3141)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0072 : BasePool := (.node gPool5p10_pool10Part0070
    gPool5p10_pool10Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0073 : BasePool := (.leaf ⟨((-5595, -3240, -1080),
    (-3240,
    5691, -288), (1080,
    288, -6459)), 0, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0074 : BasePool := (.leaf ⟨((5445, 600, -3600), (-600,
    6525,
    180), (3600, 180, 5475)),
    0, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0075 : BasePool := (.node gPool5p10_pool10Part0073
    gPool5p10_pool10Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0076 : BasePool := (.node gPool5p10_pool10Part0072
    gPool5p10_pool10Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0077 : BasePool := (.node gPool5p10_pool10Part0069
    gPool5p10_pool10Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0078 : BasePool := (.leaf ⟨((6165, 180, -2220), (-1980,
    3435, -5220), (1020,
    5580, 3285)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0079 : BasePool := (.leaf ⟨((405, 6540, 180), (-4380,
    405,
    -4860), (-4860, 180,
    4395)), 0, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0080 : BasePool := (.node gPool5p10_pool10Part0078
    gPool5p10_pool10Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0081 : BasePool := (.leaf ⟨((-6215, -1370, 1570), (2030,
    -5095, 3590), (470, 3890,
    5255)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0082 : BasePool := (.leaf ⟨((-3305, -3110, -4730), (5390,
    -55, -3730), (1730, -5770,
    2585)), 1, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0083 : BasePool := (.node gPool5p10_pool10Part0081
    gPool5p10_pool10Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0084 : BasePool := (.node gPool5p10_pool10Part0080
    gPool5p10_pool10Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0085 : BasePool := (.leaf ⟨((-5495, 770, 3490), (-3370,
    1015, -5530),
    (-1190, -6430, -455)), 3, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0086 : BasePool := (.leaf ⟨((-5255, -1930, 3410), (2830,
    -5815, 1070),
    (2710, 2330, 5495)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0087 : BasePool := (.node gPool5p10_pool10Part0085
    gPool5p10_pool10Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0088 : BasePool := (.leaf ⟨((-2403, 180, -6096), (-2004,
    6165, 972),
    (5760, 2220, -2205)), 0, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0089 : BasePool := (.leaf ⟨((-2493, 1020, -5976), (1476,
    -6165, -1668),
    (-5880, -1980, 2115)), 0, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0090 : BasePool := (.node gPool5p10_pool10Part0088
    gPool5p10_pool10Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0091 : BasePool := (.node gPool5p10_pool10Part0087
    gPool5p10_pool10Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0092 : BasePool := (.node gPool5p10_pool10Part0084
    gPool5p10_pool10Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0093 : BasePool := (.node gPool5p10_pool10Part0077
    gPool5p10_pool10Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0094 : BasePool := (.leaf ⟨((-2115, -1980,
    -5880), (1668, -6165, 1476), (-5976, -1020, 2493)), 0, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0095 : BasePool := (.leaf ⟨((-27, 6336, 1680),
    (4800, -1125, 4320), (4464, 1248, -4635)), 0, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0096 : BasePool := (.node gPool5p10_pool10Part0094
    gPool5p10_pool10Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0097 : BasePool := (.leaf ⟨((-2709, 2412,
    -5460), (-588, 5859, 2880), (5940, 1680, -2205)), 0, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0098 : BasePool := (.leaf ⟨((-315, 4920, -4320),
    (1224, 4293, 4800), (6432, -576, -1125)), 0, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0099 : BasePool := (.node gPool5p10_pool10Part0097
    gPool5p10_pool10Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0100 : BasePool := (.node gPool5p10_pool10Part0096
    gPool5p10_pool10Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0101 : BasePool := (.leaf ⟨((675, -6048,
    2436), (1680, -2205, -5940), (6300, 1236, 1323)), 0, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0102 : BasePool := (.leaf ⟨((6075, 264, -2448),
    (1800, -4923, 3936), (-1680, -4320, -4635)), 0, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0103 : BasePool := (.node gPool5p10_pool10Part0101
    gPool5p10_pool10Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0104 : BasePool := (.leaf ⟨((-2205, 2880,
    -5460), (1680, 5859, 2412), (5940, -588, -2709)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0105 : BasePool := (.leaf ⟨((765, 3564, 5448),
    (6420, -1323, -36), (1080, 5340, -3645)), 0, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0106 : BasePool := (.node gPool5p10_pool10Part0104
    gPool5p10_pool10Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0107 : BasePool := (.node gPool5p10_pool10Part0103
    gPool5p10_pool10Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0108 : BasePool := (.node gPool5p10_pool10Part0100
    gPool5p10_pool10Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0109 : BasePool := (.leaf ⟨((2115, -1668, -5976), (1980,
    6165, -1020), (5880, -1476, 2493)), 0, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0110 : BasePool := (.leaf ⟨((697, 910, 6454), (-5810,
    -2855,
    1030), (2954, -5830, 503)), 1, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0111 : BasePool := (.node gPool5p10_pool10Part0109
    gPool5p10_pool10Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0112 : BasePool := (.leaf ⟨((4039, 4570, -2402), (3098,
    -4585, -3514), (-4130, 1030, -4985)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0113 : BasePool := (.leaf ⟨((5671, -2270, -2378), (3278,
    4265, 3746), (250, -4430, 4825)), 1, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0114 : BasePool := (.node gPool5p10_pool10Part0112
    gPool5p10_pool10Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0115 : BasePool := (.node gPool5p10_pool10Part0111
    gPool5p10_pool10Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0116 : BasePool := (.leaf ⟨((-4745, 4270, -1490), (2114,
    185, -6202), (-3998, -4970, -1511)), 1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0117 : BasePool := (.leaf ⟨((41, 470, -6538), (2038,
    -6215,
    -434), (-6230, -2030, -185)), 1, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0118 : BasePool := (.node gPool5p10_pool10Part0116
    gPool5p10_pool10Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0119 : BasePool := (.leaf ⟨((-3655, 4730, 2690), (-2966,
    985, -5762), (-4562, -4430, 1591)), 1, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0120 : BasePool := (.leaf ⟨((-937, 2966, -5770), (-3866,
    -4937, -1910), (-5210, 3130, 2455)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0121 : BasePool := (.node gPool5p10_pool10Part0119
    gPool5p10_pool10Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0122 : BasePool := (.node gPool5p10_pool10Part0118
    gPool5p10_pool10Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0123 : BasePool := (.node gPool5p10_pool10Part0115
    gPool5p10_pool10Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0124 : BasePool := (.node gPool5p10_pool10Part0108
    gPool5p10_pool10Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0125 : BasePool := (.node gPool5p10_pool10Part0093
    gPool5p10_pool10Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0126 : BasePool := (.node gPool5p10_pool10Part0062
    gPool5p10_pool10Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0127 : BasePool := (.leaf ⟨((2119, -3842, 4870), (-4430,
    2665, 4030), (-4342,
    -4594, -1735)), 1, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0128 : BasePool := (.leaf ⟨((-5305, -2350, 3050), (2270,
    -6103, -754), (3110, 446,
    5753)), 1, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0129 : BasePool := (.node gPool5p10_pool10Part0127
    gPool5p10_pool10Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0130 : BasePool := (.leaf ⟨((55, 1594, 6358), (1370,
    6215,
    -1570), (-6410, 1342,
    -281)), 1, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0131 : BasePool := (.leaf ⟨((3865, 1414, -5102), (-3130,
    5705, -790), (4270, 2902, 4039)),
    1, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0132 : BasePool := (.node gPool5p10_pool10Part0130
    gPool5p10_pool10Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0133 : BasePool := (.node gPool5p10_pool10Part0129
    gPool5p10_pool10Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0134 : BasePool := (.leaf ⟨((2935, -3670, 4570), (5846,
    1465, -2578), (422, 5230,
    3929)), 3, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0135 : BasePool := (.leaf ⟨((-4039, 790, 5102), (2902,
    5705,
    1414), (-4270, 3130, -3865)),
    3, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0136 : BasePool := (.node gPool5p10_pool10Part0134
    gPool5p10_pool10Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0137 : BasePool := (.leaf ⟨((-1015, -5606, 3242), (3370,
    2345, 5110), (-5530, 2458, 2519)),
    3, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0138 : BasePool := (.leaf ⟨((3415, -2434, 5038), (-530,
    5735, 3130), (-5570, -2038, 2791)), 3, 5,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0139 : BasePool := (.node gPool5p10_pool10Part0137
    gPool5p10_pool10Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0140 : BasePool := (.node gPool5p10_pool10Part0136
    gPool5p10_pool10Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0141 : BasePool := (.node gPool5p10_pool10Part0133
    gPool5p10_pool10Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0142 : BasePool := (.leaf ⟨((5815, 842, -2906), (1930,
    -5881, 2158), (-2330,
    -2770, -5465)), 3, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0143 : BasePool := (.leaf ⟨((3655, 5294, 1258), (1570,
    425,
    -6350), (-5210, 3842,
    -1031)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0144 : BasePool := (.node gPool5p10_pool10Part0142
    gPool5p10_pool10Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0145 : BasePool := (.leaf ⟨((1895, 4810, -4030), (-4810,
    3817, 2294), (4030, 2294,
    4633)), 3, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0146 : BasePool := (.leaf ⟨((839, 4690, -4502), (-5698,
    -1655, -2786), (-3130, 4270,
    3865)), 4, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0147 : BasePool := (.node gPool5p10_pool10Part0145
    gPool5p10_pool10Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0148 : BasePool := (.node gPool5p10_pool10Part0144
    gPool5p10_pool10Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0149 : BasePool := (.leaf ⟨((649, -250, 6518), (2582,
    6025,
    -26), (-5990,
    2570, 695)), 4, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0150 : BasePool := (.leaf ⟨((6407, -926, 1030), (674,
    6343,
    1510), (-1210, -1370,
    6295)), 4, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0151 : BasePool := (.node gPool5p10_pool10Part0149
    gPool5p10_pool10Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0152 : BasePool := (.leaf ⟨((-6263, 134, -1930), (-1366,
    -4937, 4090), (-1370,
    4310, 4745)), 4, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0153 : BasePool := (.leaf ⟨((3815, 5278, -746), (5230,
    -3529, 1778), (1030, -1630,
    -6265)), 4, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0154 : BasePool := (.node gPool5p10_pool10Part0152
    gPool5p10_pool10Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0155 : BasePool := (.node gPool5p10_pool10Part0151
    gPool5p10_pool10Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0156 : BasePool := (.node gPool5p10_pool10Part0148
    gPool5p10_pool10Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0157 : BasePool := (.node gPool5p10_pool10Part0141
    gPool5p10_pool10Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0158 : BasePool := (.leaf ⟨((2935, -2074, -5482), (-5770,
    55, -3110), (1030, 6218, -1801)), 4, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0159 : BasePool := (.leaf ⟨((-4825, 2458, 3694), (-4150,
    -569,
    -5042), (-1570, -6050, 1975)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0160 : BasePool := (.node gPool5p10_pool10Part0158
    gPool5p10_pool10Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0161 : BasePool := (.leaf ⟨((6025, 1238, -2266), (-2150,
    5591, -2662), (1430, 3190, 5545)), 4, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0162 : BasePool := (.leaf ⟨((-3065, 2282, -5326), (5530,
    2951,
    -1918), (1730, -5390, -3305)), 4, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0163 : BasePool := (.node gPool5p10_pool10Part0161
    gPool5p10_pool10Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0164 : BasePool := (.node gPool5p10_pool10Part0160
    gPool5p10_pool10Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0165 : BasePool := (.leaf ⟨((425, 2206, -6158),
    (-1570, 6025, 2050), (6350, 1342, 919)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0166 : BasePool := (.leaf ⟨((1655, -602, -6314), (1190,
    6439, -302), (6230, -1070, 1735)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0167 : BasePool := (.node gPool5p10_pool10Part0165
    gPool5p10_pool10Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0168 : BasePool := (.leaf ⟨((-855, 1710, -6270), (5130,
    -3705, -1710), (-3990, -5130, -855)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0169 : BasePool := (.leaf ⟨((-3705, -5130, 1710), (-1710,
    -855, -6270), (5130, -3990, -855)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0170 : BasePool := (.node gPool5p10_pool10Part0168
    gPool5p10_pool10Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0171 : BasePool := (.node gPool5p10_pool10Part0167
    gPool5p10_pool10Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0172 : BasePool := (.node gPool5p10_pool10Part0164
    gPool5p10_pool10Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0173 : BasePool := (.leaf ⟨((5795, 380,
    -3040), (380, 6365, 1520), (3040, -1520, 5605)), 1, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0174 : BasePool := (.leaf ⟨((2875, 4600, -3680),
    (-4600, -805, -4600), (-3680, 4600, 2875)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0175 : BasePool := (.node gPool5p10_pool10Part0173
    gPool5p10_pool10Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0176 : BasePool := (.leaf ⟨((-5035, -4180, 380),
    (380, -1045, -6460), (4180, -4940, 1045)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0177 : BasePool := (.leaf ⟨((-1955, 5060, -3680), (-5060,
    989, 4048), (3680, 4048, 3611)), 3, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0178 : BasePool := (.node gPool5p10_pool10Part0176
    gPool5p10_pool10Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0179 : BasePool := (.node gPool5p10_pool10Part0175
    gPool5p10_pool10Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0180 : BasePool := (.leaf ⟨((2461, 3220, 5152),
    (3220, -5405, 1840), (5152, 1840, -3611)), 1, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0181 : BasePool := (.leaf ⟨((-695, -3890, 5230), (-5990,
    2455, 1030), (-2570, -4670, -3815)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0182 : BasePool := (.node gPool5p10_pool10Part0180
    gPool5p10_pool10Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0183 : BasePool := (.leaf ⟨((455, -6110, -2330),
    (-4810, -1895, 4030), (-4430, 1430, -4615)), 4, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0184 : BasePool := (.leaf ⟨((-6165, 1476, -1668),
    (1020, -2493, -5976), (-1980, -5880, 2115)), 0, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0185 : BasePool := (.node gPool5p10_pool10Part0183
    gPool5p10_pool10Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0186 : BasePool := (.node gPool5p10_pool10Part0182
    gPool5p10_pool10Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0187 : BasePool := (.node gPool5p10_pool10Part0179
    gPool5p10_pool10Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0188 : BasePool := (.node gPool5p10_pool10Part0172
    gPool5p10_pool10Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0189 : BasePool := (.node gPool5p10_pool10Part0157
    gPool5p10_pool10Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0190 : BasePool := (.leaf ⟨((3645, 5220, -1560), (2340,
    195,
    6120), (4920, -3960, -1755)), 0, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0191 : BasePool := (.leaf ⟨((-4375, -2050, 4430), (2570,
    -6025, -250), (4150, 1570, 4825)), 1, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0192 : BasePool := (.node gPool5p10_pool10Part0190
    gPool5p10_pool10Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0193 : BasePool := (.leaf ⟨((-3655, -5210, 1570), (-4990,
    2455, -3470), (2170, -3130, -5335)), 4, 0, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0194 : BasePool := (.leaf ⟨((-4055, 50, 5150), (-3050,
    -5305, -2350), (4150, -3850, 3305)), 4, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0195 : BasePool := (.node gPool5p10_pool10Part0193
    gPool5p10_pool10Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0196 : BasePool := (.node gPool5p10_pool10Part0192
    gPool5p10_pool10Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0197 : BasePool := (.leaf ⟨((-5355, -2220, -3060), (2988,
    765, -5784), (2316, -6120, 387)), 0, 3,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0198 : BasePool := (.leaf ⟨((2115, -5880, 1980), (72,
    2115,
    6204), (-6204, -1980, 747)), 0, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0199 : BasePool := (.node gPool5p10_pool10Part0197
    gPool5p10_pool10Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0200 : BasePool := (.leaf ⟨((2709, -5940, 588), (-5460,
    -2205, 2880), (-2412, -1680, -5859)), 0, 3, 19,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0201 : BasePool := (.leaf ⟨((6075, 1800, -1680), (2424,
    -5157, 3240), (-432, -3624, -5445)), 0, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0202 : BasePool := (.node gPool5p10_pool10Part0200
    gPool5p10_pool10Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0203 : BasePool := (.node gPool5p10_pool10Part0199
    gPool5p10_pool10Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0204 : BasePool := (.node gPool5p10_pool10Part0196
    gPool5p10_pool10Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0205 : BasePool := (.leaf ⟨((-6147, -504, 2220), (-600,
    6525, -180), (-2196, -372, -6165)),
    0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0206 : BasePool := (.leaf ⟨((27, -6336, 1680), (4800,
    -1125,
    -4320), (4464, 1248, 4635)), 0, 4, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0207 : BasePool := (.node gPool5p10_pool10Part0205
    gPool5p10_pool10Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0208 : BasePool := (.leaf ⟨((195, -3960, 5220), (-5544,
    -2883, -1980), (3492, -4356, -3435)), 0, 4,
    6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0209 : BasePool := (.leaf ⟨((675, 6300, 1680), (5124,
    -1557,
    3780), (4032, 924, -5085)), 0, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0210 : BasePool := (.node gPool5p10_pool10Part0208
    gPool5p10_pool10Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0211 : BasePool := (.node gPool5p10_pool10Part0207
    gPool5p10_pool10Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0212 : BasePool := (.leaf ⟨((3555, 4800, -2700), (720,
    2781,
    5892), (5460, -3492, 981)), 0, 6, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0213 : BasePool := (.leaf ⟨((765, -4716, 4488), (-2220,
    -4437, -4284), (6120, -1020, -2115)), 0, 6, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0214 : BasePool := (.node gPool5p10_pool10Part0212
    gPool5p10_pool10Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0215 : BasePool := (.leaf ⟨((1801, -3110, 5482), (6218,
    -55,
    -2074), (1030, 5770, 2935)), 1, 3, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0216 : BasePool := (.leaf ⟨((233, 6550, 106), (1370, 55,
    -6410), (-6406, 250, -1367)), 4, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0217 : BasePool := (.node gPool5p10_pool10Part0215
    gPool5p10_pool10Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0218 : BasePool := (.node gPool5p10_pool10Part0214
    gPool5p10_pool10Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0219 : BasePool := (.node gPool5p10_pool10Part0211
    gPool5p10_pool10Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0220 : BasePool := (.node gPool5p10_pool10Part0204
    gPool5p10_pool10Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0221 : BasePool := (.leaf ⟨((5767, -3106, -250), (194,
    -167,
    6550), (-3110, -5770,
    -55)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0222 : BasePool := (.leaf ⟨((-743, 6074, -2350), (-3274,
    -2393, -5150), (-5630, 590, 3305)),
    4, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0223 : BasePool := (.node gPool5p10_pool10Part0221
    gPool5p10_pool10Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0224 : BasePool := (.leaf ⟨((695, -2570, -5990), (6250,
    -1447, 1346), (-1850, -5854,
    2297)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0225 : BasePool := (.leaf ⟨((855, -6042, -2394), (5130,
    -855, 3990), (-3990, -2394, 4617)),
    0, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0226 : BasePool := (.node gPool5p10_pool10Part0224
    gPool5p10_pool10Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0227 : BasePool := (.node gPool5p10_pool10Part0223
    gPool5p10_pool10Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0228 : BasePool := (.leaf ⟨((3325, -1672, 5396), (3800,
    -3971, -3572), (4180, 4940,
    -1045)), 4, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0229 : BasePool := (.leaf ⟨((-3045, -5040, 2880), (720,
    -3555, -5460), (5760, -2220,
    2205)), 0, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0230 : BasePool := (.node gPool5p10_pool10Part0228
    gPool5p10_pool10Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0231 : BasePool := (.leaf ⟨((-6075, -1800, 1680), (-1800,
    195, -6300), (1680,
    -6300, -675)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0232 : BasePool := (.leaf ⟨((-6055, 70, 2510), (770,
    -6185,
    2030), (2390, 2170,
    5705)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0233 : BasePool := (.node gPool5p10_pool10Part0231
    gPool5p10_pool10Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0234 : BasePool := (.node gPool5p10_pool10Part0230
    gPool5p10_pool10Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0235 : BasePool := (.node gPool5p10_pool10Part0227
    gPool5p10_pool10Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0236 : BasePool := (.leaf ⟨((-1735, 4870, 4030), (1070,
    4345,
    -4790), (-6230, -610, -1945)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0237 : BasePool := (.leaf ⟨((2115, 2856, 5508), (-6120,
    1917, 1356),
    (-1020, -5580, 3285)), 0, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0238 : BasePool := (.node gPool5p10_pool10Part0236
    gPool5p10_pool10Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0239 : BasePool := (.leaf ⟨((3555, -720, 5460), (4800,
    -2781,
    -3492), (2700, 5892, -981)), 0, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0240 : BasePool := (.leaf ⟨((-6525, -504, 372), (-600,
    6147,
    -2196),
    (-180, -2220, -6165)), 0, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0241 : BasePool := (.node gPool5p10_pool10Part0239
    gPool5p10_pool10Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0242 : BasePool := (.node gPool5p10_pool10Part0238
    gPool5p10_pool10Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0243 : BasePool := (.leaf ⟨((-3285, 5508, 1356), (1020,
    2115,
    -6120), (-5580, -2856, -1917)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0244 : BasePool := (.leaf ⟨((-887, 610, 6466), (-610,
    -6505,
    530),
    (6466, -530, 937)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0245 : BasePool := (.node gPool5p10_pool10Part0243
    gPool5p10_pool10Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0246 : BasePool := (.leaf ⟨((-1465, -3670, -5230),
    (-5846,
    2935, -422),
    (2578, 4570, -3929)), 1, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0247 : BasePool := (.leaf ⟨((3625, -3430, -4250), (-5354,
    -1225, -3578),
    (1078, 5450, -3479)), 3, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0248 : BasePool := (.node gPool5p10_pool10Part0246
    gPool5p10_pool10Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0249 : BasePool := (.node gPool5p10_pool10Part0245
    gPool5p10_pool10Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0250 : BasePool := (.node gPool5p10_pool10Part0242
    gPool5p10_pool10Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0251 : BasePool := (.node gPool5p10_pool10Part0235
    gPool5p10_pool10Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0252 : BasePool := (.node gPool5p10_pool10Part0220
    gPool5p10_pool10Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0253 : BasePool := (.node gPool5p10_pool10Part0189
    gPool5p10_pool10Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0254 : BasePool := (.node gPool5p10_pool10Part0126
    gPool5p10_pool10Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0255 : BasePool := (.leaf ⟨((1511, -1490, 6202), (-3998,
    4745, 2114), (-4970, -4270, 185)), 4, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0256 : BasePool := (.leaf ⟨((2185, -6118, 874), (4370,
    2185,
    4370), (-4370, -874, 4807)), 3, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0257 : BasePool := (.node gPool5p10_pool10Part0255
    gPool5p10_pool10Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0258 : BasePool := (.leaf ⟨((855, -6042, 2394), (5130,
    -855,
    -3990), (3990, 2394, 4617)), 0, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0259 : BasePool := (.leaf ⟨((805,
    3128, -5704), (-920, -5635, -3220), (-6440, 1196, -253)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0260 : BasePool := (.node gPool5p10_pool10Part0258
    gPool5p10_pool10Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0261 : BasePool := (.node gPool5p10_pool10Part0257
    gPool5p10_pool10Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0262 : BasePool := (.leaf ⟨((345, -2070, -6210), (6210,
    -1863, 966), (-2070, -5934, 1863)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0263 : BasePool := (.leaf ⟨((475,
    6536, -152), (-5320, 475, 3800), (3800, -152, 5339)), 3, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0264 : BasePool := (.node gPool5p10_pool10Part0262
    gPool5p10_pool10Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0265 : BasePool := (.leaf ⟨((-5605,
    -1520, 3040), (1520, 4123, 4864), (-3040, 4864, -3173)), 4, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0266 : BasePool := (.leaf ⟨((855, 1710,
    6270), (6270, -1881, -342), (1710, 6042, -1881)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0267 : BasePool := (.node gPool5p10_pool10Part0265
    gPool5p10_pool10Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0268 : BasePool := (.node gPool5p10_pool10Part0264
    gPool5p10_pool10Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0269 : BasePool := (.node gPool5p10_pool10Part0261
    gPool5p10_pool10Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0270 : BasePool := (.leaf ⟨((-4163, 184, -5060), (-4600,
    -2875, 3680), (-2116, 5888, 1955)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0271 : BasePool := (.leaf ⟨((3325, 1672, -5396), (-3800,
    -3971, -3572), (-4180, 4940, -1045)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0272 : BasePool := (.node gPool5p10_pool10Part0270
    gPool5p10_pool10Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0273 : BasePool := (.leaf ⟨((-195, 6552, 36), (6120, 195,
    -2340), (-2340, -36, -6123)), 0, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0274 : BasePool := (.leaf ⟨((-2755, 2660, -5320), (-2660,
    -5795, -1520), (-5320, 1520, 3515)), 1, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0275 : BasePool := (.node gPool5p10_pool10Part0273
    gPool5p10_pool10Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0276 : BasePool := (.node gPool5p10_pool10Part0272
    gPool5p10_pool10Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0277 : BasePool := (.leaf ⟨((-4515, -3780, 2880), (1980,
    2115, 5880), (-4320, 4920, -315)), 0, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0278 : BasePool := (.leaf ⟨((-1225, -5450, 3430), (-6430,
    1225, -350), (-350, -3430, -5575)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0279 : BasePool := (.node gPool5p10_pool10Part0277
    gPool5p10_pool10Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0280 : BasePool := (.leaf ⟨((-2665, 4030, -4430), (-5830,
    -2855, 910), (-1370, 4310, 4745)), 4, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0281 : BasePool := (.leaf ⟨((2853, -504, 5880), (5880,
    -315,
    -2880), (504, 6528, 315)), 0, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0282 : BasePool := (.node gPool5p10_pool10Part0280
    gPool5p10_pool10Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0283 : BasePool := (.node gPool5p10_pool10Part0279
    gPool5p10_pool10Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0284 : BasePool := (.node gPool5p10_pool10Part0276
    gPool5p10_pool10Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0285 : BasePool := (.node gPool5p10_pool10Part0269
    gPool5p10_pool10Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0286 : BasePool := (.leaf ⟨((5085, -3612, -2016), (-3780,
    -5355, 60), (-1680, 1116, -6237)),
    0, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0287 : BasePool := (.leaf ⟨((765, 6228, -1896), (-6420,
    405,
    -1260), (-1080, 2004, 6147)), 0, 5,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0288 : BasePool := (.node gPool5p10_pool10Part0286
    gPool5p10_pool10Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0289 : BasePool := (.leaf ⟨((-405, -6540, 180), (-1260,
    -99,
    -6432), (6420, -432, -1251)), 0, 5,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0290 : BasePool := (.leaf ⟨((-3065, -5630, -1370),
    (-4702,
    1511, 4310), (-3386, 2998, -4745)), 1, 4, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0291 : BasePool := (.node gPool5p10_pool10Part0289
    gPool5p10_pool10Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0292 : BasePool := (.node gPool5p10_pool10Part0288
    gPool5p10_pool10Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0293 : BasePool := (.leaf ⟨((-1735, 4030, -4870), (4594,
    -2665, -3842), (-4342, -4430,
    -2119)), 3, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0294 : BasePool := (.leaf ⟨((6455, -182, -1126), (490,
    -5401, 3682), (-1030, -3710,
    -5305)), 3, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0295 : BasePool := (.node gPool5p10_pool10Part0293
    gPool5p10_pool10Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0296 : BasePool := (.leaf ⟨((3065, 5794, -58), (530,
    -215,
    6530), (5770, -3058,
    -569)), 3, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0297 : BasePool := (.leaf ⟨((4265, -842, -4906), (4870,
    -631, 4342), (-1030, -6470, 215)),
    3, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0298 : BasePool := (.node gPool5p10_pool10Part0296
    gPool5p10_pool10Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0299 : BasePool := (.node gPool5p10_pool10Part0295
    gPool5p10_pool10Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0300 : BasePool := (.node gPool5p10_pool10Part0292
    gPool5p10_pool10Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0301 : BasePool := (.leaf ⟨((1735, -4870, -4030), (-5626,
    -3095, 1318),
    (-2882, 3110, -4999)), 4, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0302 : BasePool := (.leaf ⟨((3065, -4670, 3430), (3886,
    4535, 2702), (-4298,
    770, 4889)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0303 : BasePool := (.node gPool5p10_pool10Part0301
    gPool5p10_pool10Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0304 : BasePool := (.leaf ⟨((2585, -6022, 146), (-5770,
    -2521, -1822), (1730,
    590, -6295)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0305 : BasePool := (.leaf ⟨((-455, -1802, 6286), (-4810,
    4361, 902), (-4430, -4550,
    -1625)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0306 : BasePool := (.node gPool5p10_pool10Part0304
    gPool5p10_pool10Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0307 : BasePool := (.node gPool5p10_pool10Part0303
    gPool5p10_pool10Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0308 : BasePool := (.leaf ⟨((-5575, -350, 3430), (-1778,
    5879, -2290),
    (-2954, -2878, -5095)), 4, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0309 : BasePool := (.leaf ⟨((2345, -6110, 370), (4382,
    1399,
    -4670), (4274,
    1918, 4585)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0310 : BasePool := (.node gPool5p10_pool10Part0308
    gPool5p10_pool10Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0311 : BasePool := (.leaf ⟨((2695, -5950, -550), (5230,
    2057, 3374), (-2890,
    -1826, 5593)), 4, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0312 : BasePool := (.leaf ⟨((-345, -6210, -2070), (-6210,
    -345, 2070), (-2070, 2070,
    -5865)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0313 : BasePool := (.node gPool5p10_pool10Part0311
    gPool5p10_pool10Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0314 : BasePool := (.node gPool5p10_pool10Part0310
    gPool5p10_pool10Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0315 : BasePool := (.node gPool5p10_pool10Part0307
    gPool5p10_pool10Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0316 : BasePool := (.node gPool5p10_pool10Part0300
    gPool5p10_pool10Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0317 : BasePool := (.node gPool5p10_pool10Part0285
    gPool5p10_pool10Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0318 : BasePool := (.leaf ⟨((-805, -4600, -4600),
    (4600, 2875, -3680), (4600, -3680, 2875)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0319 : BasePool := (.leaf ⟨((-805, 6440, 920), (-920,
    805, -6440), (-6440, -920, 805)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0320 : BasePool := (.node gPool5p10_pool10Part0318
    gPool5p10_pool10Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0321 : BasePool := (.leaf ⟨((5405, 3220, -1840), (-460,
    -2645, -5980), (-3680, 5060, -1955)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0322 : BasePool := (.leaf ⟨((-2755, -2660, 5320), (2660,
    -5795, -1520), (5320, 1520, 3515)), 4, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0323 : BasePool := (.node gPool5p10_pool10Part0321
    gPool5p10_pool10Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0324 : BasePool := (.node gPool5p10_pool10Part0320
    gPool5p10_pool10Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0325 : BasePool := (.leaf ⟨((-1863, -966,
    6210), (5934, 1863, 2070), (-2070, 6210, 345)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0326 : BasePool := (.leaf ⟨((345, -3726, -5382),
    (-2070, -5175, 3450), (-6210, 1518, -1449)), 0, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0327 : BasePool := (.node gPool5p10_pool10Part0325
    gPool5p10_pool10Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0328 : BasePool := (.leaf ⟨((345, -6210,
    2070), (2070, -1863, -5934), (6210, 966, 1863)), 0, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0329 : BasePool := (.leaf ⟨((855, 6270, -1710),
    (-6498, 855, -114), (114, 1710, 6327)), 0, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0330 : BasePool := (.node gPool5p10_pool10Part0328
    gPool5p10_pool10Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0331 : BasePool := (.node gPool5p10_pool10Part0327
    gPool5p10_pool10Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0332 : BasePool := (.node gPool5p10_pool10Part0324
    gPool5p10_pool10Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0333 : BasePool := (.leaf ⟨((1881,
    -1710, 6042), (6270, 855, -1710), (-342, 6270, 1881)), 0, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0334 : BasePool := (.leaf ⟨((3591, 3762,
    3990), (1938, 3591, -5130), (-5130, 3990, 855)), 0, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0335 : BasePool := (.node gPool5p10_pool10Part0333
    gPool5p10_pool10Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0336 : BasePool := (.leaf ⟨((2875, -3680,
    4600), (-1472, -5405, -3404), (5704, 460, -3197)), 1, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0337 : BasePool := (.leaf ⟨((-5175, -4002, -414),
    (3450, -4761, 2898), (-2070, 2070, 5865)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0338 : BasePool := (.node gPool5p10_pool10Part0336
    gPool5p10_pool10Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0339 : BasePool := (.node gPool5p10_pool10Part0335
    gPool5p10_pool10Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0340 : BasePool := (.leaf ⟨((-805, -5704,
    3128), (-6440, 253, -1196), (920, -3220, -5635)), 1, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0341 : BasePool := (.leaf ⟨((-2875, -1472, 5704),
    (-3680, 5405, -460), (-4600, -3404, -3197)), 4, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0342 : BasePool := (.node gPool5p10_pool10Part0340
    gPool5p10_pool10Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0343 : BasePool := (.leaf ⟨((-3197, -460,
    5704), (3404, -5405, 1472), (4600, 3680, 2875)), 3, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0344 : BasePool := (.leaf ⟨((-667, 1840, -6256),
    (6256, 1955, -92), (1840, -5980, -1955)), 3, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0345 : BasePool := (.node gPool5p10_pool10Part0343
    gPool5p10_pool10Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0346 : BasePool := (.node gPool5p10_pool10Part0342
    gPool5p10_pool10Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0347 : BasePool := (.node gPool5p10_pool10Part0339
    gPool5p10_pool10Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0348 : BasePool := (.node gPool5p10_pool10Part0332
    gPool5p10_pool10Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0349 : BasePool := (.leaf ⟨((5035, -2812, -3116), (380,
    -4541, 4712), (-4180, -3800, -3325)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0350 : BasePool := (.leaf ⟨((1219, -6440, -92), (4600,
    805,
    4600), (-4508, -920, 4669)), 1, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0351 : BasePool := (.node gPool5p10_pool10Part0349
    gPool5p10_pool10Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0352 : BasePool := (.leaf ⟨((3325, -1672, -5396), (3800,
    -3971, 3572), (-4180, -4940, -1045)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0353 : BasePool := (.leaf ⟨((855, -3990, 5130), (-5130,
    -3591, -1938), (3990, -3762, -3591)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0354 : BasePool := (.node gPool5p10_pool10Part0352
    gPool5p10_pool10Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0355 : BasePool := (.node gPool5p10_pool10Part0351
    gPool5p10_pool10Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0356 : BasePool := (.leaf ⟨((-2115, 1020, -6120), (-1020,
    -6435, -720), (-6120, 720, 2235)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0357 : BasePool := (.leaf ⟨((-3325, -5624, -532), (-5320,
    3325, -1900), (1900, -532, -6251)), 3, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0358 : BasePool := (.node gPool5p10_pool10Part0356
    gPool5p10_pool10Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0359 : BasePool := (.leaf ⟨((-2147, -6004, 1520), (-5396,
    2603, 2660), (-3040, -380, -5795)), 4, 4, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0360 : BasePool := (.leaf ⟨((4761, 2070, -4002), (-2898,
    5865, -414), (3450, 2070, 5175)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0361 : BasePool := (.node gPool5p10_pool10Part0359
    gPool5p10_pool10Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0362 : BasePool := (.node gPool5p10_pool10Part0358
    gPool5p10_pool10Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0363 : BasePool := (.node gPool5p10_pool10Part0355
    gPool5p10_pool10Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0364 : BasePool := (.leaf ⟨((-2085, 6120, 1080), (1080,
    -765, 6420), (6120, 2220, -765)), 0,
    0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0365 : BasePool := (.leaf ⟨((893, 5320, -3724), (5320,
    -2755, -2660), (-3724, -2660, -4693)), 3, 3, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0366 : BasePool := (.node gPool5p10_pool10Part0364
    gPool5p10_pool10Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0367 : BasePool := (.leaf ⟨((405, -6540, -180), (4380,
    405,
    -4860), (4860, 180, 4395)), 0, 0, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0368 : BasePool := (.leaf ⟨((-315, -5880, 2880), (4920,
    -2115, -3780), (4320, 1980, 4515)), 0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0369 : BasePool := (.node gPool5p10_pool10Part0367
    gPool5p10_pool10Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0370 : BasePool := (.node gPool5p10_pool10Part0366
    gPool5p10_pool10Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0371 : BasePool := (.leaf ⟨((-1755, 1560, -6120), (-4920,
    3645, 2340), (3960, 5220, 195)), 0, 0,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0372 : BasePool := (.leaf ⟨((-4395, -4860, -180), (-180,
    405, -6540), (4860, -4380, -405)), 0, 0, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0373 : BasePool := (.node gPool5p10_pool10Part0371
    gPool5p10_pool10Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0374 : BasePool := (.leaf ⟨((-323, -6460, -1064), (-380,
    -1045, 6460), (-6536, 380, -323)), 3, 2, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0375 : BasePool := (.leaf ⟨((-5095, 2030, 3590), (-1370,
    -6215, 1570), (3890, 470, 5255)), 1, 0, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0376 : BasePool := (.node gPool5p10_pool10Part0374
    gPool5p10_pool10Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0377 : BasePool := (.node gPool5p10_pool10Part0373
    gPool5p10_pool10Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0378 : BasePool := (.node gPool5p10_pool10Part0370
    gPool5p10_pool10Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0379 : BasePool := (.node gPool5p10_pool10Part0363
    gPool5p10_pool10Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0380 : BasePool := (.node gPool5p10_pool10Part0348
    gPool5p10_pool10Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0381 : BasePool := (.node gPool5p10_pool10Part0317
    gPool5p10_pool10Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0382 : BasePool := (.leaf ⟨((5255, 3410, -1930), (2710,
    -5495, -2330), (-2830, 1070, -5815)), 1, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0383 : BasePool := (.leaf ⟨((1465, 3130, -5570), (5230,
    2695,
    2890), (3670, -5090, -1895)), 1, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0384 : BasePool := (.node gPool5p10_pool10Part0382
    gPool5p10_pool10Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0385 : BasePool := (.leaf ⟨((-5095, -2030, 3590), (1370,
    -6215, -1570), (3890, -470, 5255)), 3, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0386 : BasePool := (.leaf ⟨((3865, -4270, -3130), (-1930,
    -4745, 4090), (-4930, -1490, -4055)), 4, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0387 : BasePool := (.node gPool5p10_pool10Part0385
    gPool5p10_pool10Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0388 : BasePool := (.node gPool5p10_pool10Part0384
    gPool5p10_pool10Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0389 : BasePool := (.leaf ⟨((5475, -180,
    3600), (-180, 6525, 600), (-3600, -600, 5445)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0390 : BasePool := (.leaf ⟨((-295, -4570, -4690),
    (4930, 2935, -3170), (4310, -3670, 3305)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0391 : BasePool := (.node gPool5p10_pool10Part0389
    gPool5p10_pool10Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0392 : BasePool := (.leaf ⟨((-5705, -790, 3130),
    (-610, 6505, 530), (-3170, 170, -5735)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0393 : BasePool := (.leaf ⟨((4345, 1070, -4790), (4870,
    -1735, 4030), (-610, -6230, -1945)), 3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0394 : BasePool := (.node gPool5p10_pool10Part0392
    gPool5p10_pool10Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0395 : BasePool := (.node gPool5p10_pool10Part0391
    gPool5p10_pool10Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0396 : BasePool := (.node gPool5p10_pool10Part0388
    gPool5p10_pool10Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0397 : BasePool := (.leaf ⟨((5095,
    3890, -1370), (3590, -5255, -1570), (-2030, 470, -6215)), 3, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0398 : BasePool := (.leaf ⟨((505, -6490,
    770), (-4510, -905, -4670), (4730, -170, -4535)), 4, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0399 : BasePool := (.node gPool5p10_pool10Part0397
    gPool5p10_pool10Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0400 : BasePool := (.leaf ⟨((2585, -1730,
    5770), (4730, -3305, -3110), (3730, 5390, -55)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0401 : BasePool := (.leaf ⟨((4105, -4690, 2030),
    (-1190, 1655, 6230), (-4970, -4270, 185)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0402 : BasePool := (.node gPool5p10_pool10Part0400
    gPool5p10_pool10Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0403 : BasePool := (.node gPool5p10_pool10Part0399
    gPool5p10_pool10Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0404 : BasePool := (.leaf ⟨((3305,
    -3170, 4690), (-3670, 2935, 4570), (-4310, -4930, -295)), 4, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0405 : BasePool := (.leaf ⟨((1465, 5570,
    -3130), (-3670, -1895, -5090), (-5230, 2890, 2695)), 4, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0406 : BasePool := (.node gPool5p10_pool10Part0404
    gPool5p10_pool10Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0407 : BasePool := (.leaf ⟨((-1251,
    -180, -6432), (6420, 405, -1260), (432, -6540, 99)), 0, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0408 : BasePool := (.leaf ⟨((-1155, -3240,
    5580), (3240, 4611, 3348), (-5580, 3348, 789)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0409 : BasePool := (.node gPool5p10_pool10Part0407
    gPool5p10_pool10Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0410 : BasePool := (.node gPool5p10_pool10Part0406
    gPool5p10_pool10Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0411 : BasePool := (.node gPool5p10_pool10Part0403
    gPool5p10_pool10Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0412 : BasePool := (.node gPool5p10_pool10Part0396
    gPool5p10_pool10Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0413 : BasePool := (.leaf ⟨((-2235, -5328, 3096), (-720,
    -3045, -5760), (6120, -2304, 453)), 0, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0414 : BasePool := (.leaf ⟨((-4515, 36, 4752), (1980,
    5973,
    1836), (-4320, 2700, -4125)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0415 : BasePool := (.node gPool5p10_pool10Part0413
    gPool5p10_pool10Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0416 : BasePool := (.leaf ⟨((3045, -4176, -4032), (-5040,
    357, -4176), (2880, 5040, -3045)), 0, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0417 : BasePool := (.leaf ⟨((5545, -3410, -770), (-3190,
    -4345, -3730), (1430, 3530, -5335)), 1, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0418 : BasePool := (.node gPool5p10_pool10Part0416
    gPool5p10_pool10Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0419 : BasePool := (.node gPool5p10_pool10Part0415
    gPool5p10_pool10Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0420 : BasePool := (.leaf ⟨((-1945, 4790, -4030), (-610,
    -4345, -4870), (-6230, -1070, 1735)), 1,
    0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0421 : BasePool := (.leaf ⟨((5815, 1070, 2830), (-2330,
    5495, 2710), (-1930, -3410, 5255)), 3, 0, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0422 : BasePool := (.node gPool5p10_pool10Part0420
    gPool5p10_pool10Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0423 : BasePool := (.leaf ⟨((985, -5830, 2830), (-4430,
    -2695, -4010), (4730, -1310, -4345)), 3, 0,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0424 : BasePool := (.leaf ⟨((5691, 3240, 288), (3240,
    -5595,
    -1080), (-288, 1080, -6459)), 0, 2, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0425 : BasePool := (.node gPool5p10_pool10Part0423
    gPool5p10_pool10Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0426 : BasePool := (.node gPool5p10_pool10Part0422
    gPool5p10_pool10Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0427 : BasePool := (.node gPool5p10_pool10Part0419
    gPool5p10_pool10Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0428 : BasePool := (.leaf ⟨((-3555, 720, 5460), (1248,
    6435,
    -36), (-5364, 1020,
    -3627)), 0, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0429 : BasePool := (.leaf ⟨((-2115, 6120, -1020), (4488,
    765, -4716), (-4284, -2220,
    -4437)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0430 : BasePool := (.node gPool5p10_pool10Part0428
    gPool5p10_pool10Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0431 : BasePool := (.leaf ⟨((3771, 3240, -4272), (600,
    -5445, -3600), (-5328,
    1680, -3429)), 0, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0432 : BasePool := (.leaf ⟨((1155, -2520, 5940), (-6408,
    -1155, 756), (756, -5940,
    -2667)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0433 : BasePool := (.node gPool5p10_pool10Part0431
    gPool5p10_pool10Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0434 : BasePool := (.node gPool5p10_pool10Part0430
    gPool5p10_pool10Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0435 : BasePool := (.leaf ⟨((2235, -720, -6120), (-5328,
    3045, -2304),
    (3096, 5760, 453)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0436 : BasePool := (.leaf ⟨((6123, -2340, -36), (-36,
    -195,
    6552), (-2340,
    -6120, -195)), 0, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0437 : BasePool := (.node gPool5p10_pool10Part0435
    gPool5p10_pool10Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0438 : BasePool := (.leaf ⟨((2787, -3600, 4716), (-2016,
    -5475, -2988),
    (5580, -180, -3435)), 0, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0439 : BasePool := (.leaf ⟨((195, -5220, -3960), (-3492,
    -3435, 4356),
    (-5544, 1980, -2883)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0440 : BasePool := (.node gPool5p10_pool10Part0438
    gPool5p10_pool10Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0441 : BasePool := (.node gPool5p10_pool10Part0437
    gPool5p10_pool10Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0442 : BasePool := (.node gPool5p10_pool10Part0434
    gPool5p10_pool10Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0443 : BasePool := (.node gPool5p10_pool10Part0427
    gPool5p10_pool10Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0444 : BasePool := (.node gPool5p10_pool10Part0412
    gPool5p10_pool10Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0445 : BasePool := (.leaf ⟨((6237,
    1680, -1116), (2016, -5085, 3612), (60, -3780, -5355)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0446 : BasePool := (.leaf ⟨((1899, 5580,
    2868), (2220, 2205, -5760), (-5868, 2640, -1251)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0447 : BasePool := (.node gPool5p10_pool10Part0445
    gPool5p10_pool10Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0448 : BasePool := (.leaf ⟨((477, 5220,
    -3936), (4164, -3285, -3852), (-5040, -2220, -3555)), 0, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0449 : BasePool := (.leaf ⟨((1251, 6420,
    432), (-180, -405, 6540), (6432, -1260, 99)), 0, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0450 : BasePool := (.node gPool5p10_pool10Part0448
    gPool5p10_pool10Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0451 : BasePool := (.node gPool5p10_pool10Part0447
    gPool5p10_pool10Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0452 : BasePool := (.leaf ⟨((4611,
    -3240, -3348), (3240, -1155, 5580), (-3348, -5580, 789)), 0, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0453 : BasePool := (.leaf ⟨((195, -6120,
    2340), (-6552, -195, 36), (36, -2340, -6123)), 0, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0454 : BasePool := (.node gPool5p10_pool10Part0452
    gPool5p10_pool10Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0455 : BasePool := (.leaf ⟨((-1155, 5940,
    -2520), (756, 2667, 5940), (6408, 756, -1155)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0456 : BasePool := (.leaf ⟨((1155, -3240, 5580),
    (-6264, -1923, 180), (1548, -5364, -3435)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0457 : BasePool := (.node gPool5p10_pool10Part0455
    gPool5p10_pool10Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0458 : BasePool := (.node gPool5p10_pool10Part0454
    gPool5p10_pool10Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0459 : BasePool := (.node gPool5p10_pool10Part0451
    gPool5p10_pool10Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0460 : BasePool := (.leaf ⟨((-1155, -756, -6408), (5940,
    -2667, -756), (-2520, -5940, 1155)), 0, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0461 : BasePool := (.leaf ⟨((3045, 5040, -2880), (-5040,
    3909, 1512), (2880, 1512, 5691)), 0, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0462 : BasePool := (.node gPool5p10_pool10Part0460
    gPool5p10_pool10Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0463 : BasePool := (.leaf ⟨((-195, -6300, -1800), (2340,
    -1749, 5868), (-6120, -468, 2301)), 0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0464 : BasePool := (.leaf ⟨((-195, 3960, -5220), (1800,
    -4989, -3852), (-6300, -1548, -939)), 0, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0465 : BasePool := (.node gPool5p10_pool10Part0463
    gPool5p10_pool10Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0466 : BasePool := (.node gPool5p10_pool10Part0462
    gPool5p10_pool10Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0467 : BasePool := (.leaf ⟨((-1155, -1548, -6264),
    (-5580,
    3435, 180), (3240, 5364, -1923)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0468 : BasePool := (.leaf ⟨((-1125, -6432, -576), (4320,
    -315, -4920), (4800, -1224, 4293)), 0, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0469 : BasePool := (.node gPool5p10_pool10Part0467
    gPool5p10_pool10Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0470 : BasePool := (.leaf ⟨((6435, 1188, 384), (1020,
    -6165,
    1980), (720, -1884, -6237)), 0, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0471 : BasePool := (.leaf ⟨((-3045, -5040, -2880),
    (-5040,
    3909, -1512), (2880, 1512, -5691)), 0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0472 : BasePool := (.node gPool5p10_pool10Part0470
    gPool5p10_pool10Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0473 : BasePool := (.node gPool5p10_pool10Part0469
    gPool5p10_pool10Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0474 : BasePool := (.node gPool5p10_pool10Part0466
    gPool5p10_pool10Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0475 : BasePool := (.node gPool5p10_pool10Part0459
    gPool5p10_pool10Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0476 : BasePool := (.leaf ⟨((6055, 70, -2510), (2374,
    1975,
    5782), (818, -6250,
    1799)), 1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0477 : BasePool := (.leaf ⟨((-3767, 790, -5306), (2170,
    -5705, -2390), (-4906, -3130,
    3017)), 1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0478 : BasePool := (.node gPool5p10_pool10Part0476
    gPool5p10_pool10Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0479 : BasePool := (.leaf ⟨((-3065, -1730, 5530), (-5326,
    3305, -1918), (-2282,
    -5390, -2951)), 1, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0480 : BasePool := (.leaf ⟨((-4279, -4510, 2078), (3278,
    -505, 5654), (-3730,
    4730, 2585)), 1, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0481 : BasePool := (.node gPool5p10_pool10Part0479
    gPool5p10_pool10Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0482 : BasePool := (.node gPool5p10_pool10Part0478
    gPool5p10_pool10Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0483 : BasePool := (.leaf ⟨((-6025, 1430, 2150), (-554,
    4615,
    -4622), (-2522, -4430, -4121)), 1, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0484 : BasePool := (.leaf ⟨((-6503, 610, -554), (350,
    -1945,
    -6250), (-746, -6230, 1897)), 1, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0485 : BasePool := (.node gPool5p10_pool10Part0483
    gPool5p10_pool10Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0486 : BasePool := (.leaf ⟨((-5641, -70, 3338), (1162,
    -6185, 1834), (3130, 2170, 5335)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0487 : BasePool := (.leaf ⟨((6265, 1030, 1630), (-746,
    -3815,
    5278), (1778, -5230, -3529)), 1, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0488 : BasePool := (.node gPool5p10_pool10Part0486
    gPool5p10_pool10Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0489 : BasePool := (.node gPool5p10_pool10Part0485
    gPool5p10_pool10Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0490 : BasePool := (.node gPool5p10_pool10Part0482
    gPool5p10_pool10Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0491 : BasePool := (.leaf ⟨((-4985, -1370,
    4030), (-1654, -5095, -3778), (3922, -3890, 3529)), 1, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0492 : BasePool := (.leaf ⟨((-1703, -6110,
    1654), (-5650, 695, -3250), (2854, -2270, -5447)), 1, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0493 : BasePool := (.node gPool5p10_pool10Part0491
    gPool5p10_pool10Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0494 : BasePool := (.leaf ⟨((-2263, 470,
    6134), (5770, -2105, 2290), (2134, 6190, 313)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0495 : BasePool := (.leaf ⟨((-2359, -2050, 5762),
    (4862, -4375, 434), (3710, 4430, 3095)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0496 : BasePool := (.node gPool5p10_pool10Part0494
    gPool5p10_pool10Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0497 : BasePool := (.node gPool5p10_pool10Part0493
    gPool5p10_pool10Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0498 : BasePool := (.leaf ⟨((-2935,
    -5770, -1030), (4682, -3001, 3470), (-3526, 818, 5465)), 1, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0499 : BasePool := (.leaf ⟨((2777, -4486,
    3890), (-5914, -2473, 1370), (530, -4090, -5095)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0500 : BasePool := (.node gPool5p10_pool10Part0498
    gPool5p10_pool10Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0501 : BasePool := (.leaf ⟨((-985,
    5762, 2966), (-4430, 1591, -4562), (-4730, -2690, 3655)), 1, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0502 : BasePool := (.leaf ⟨((2455, 6046,
    622), (3470, -1945, 5210), (4990, -1622, -3929)), 1, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0503 : BasePool := (.node gPool5p10_pool10Part0501
    gPool5p10_pool10Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0504 : BasePool := (.node gPool5p10_pool10Part0500
    gPool5p10_pool10Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0505 : BasePool := (.node gPool5p10_pool10Part0497
    gPool5p10_pool10Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0506 : BasePool := (.node gPool5p10_pool10Part0490
    gPool5p10_pool10Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0507 : BasePool := (.node gPool5p10_pool10Part0475
    gPool5p10_pool10Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0508 : BasePool := (.node gPool5p10_pool10Part0444
    gPool5p10_pool10Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0509 : BasePool := (.node gPool5p10_pool10Part0381
    gPool5p10_pool10Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p10_pool10Part0510 : BasePool := (.node gPool5p10_pool10Part0254
    gPool5p10_pool10Part0509)

/-- Generated certificate root. -/
noncomputable def pool10 : BasePool := gPool5p10_pool10Part0510

theorem pool10_ok : poolValid 19 23 dirs19 dirs23 pool10 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
