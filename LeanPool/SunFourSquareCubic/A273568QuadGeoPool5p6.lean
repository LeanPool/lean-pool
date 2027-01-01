/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p6 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool6` for the quad geo pool5p6 case. -/
noncomputable abbrev gPool5p6_pool6Part0000 : BasePool := (.leaf ⟨((-2205, -1680, 5940), (2640,
    5445, 2520), (-5580, 3240, -1155)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0001 : BasePool := (.leaf ⟨((-2585, -3730, 4730), (-5770,
    55,
    -3110), (1730, -5390, -3305)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0002 : BasePool := (.node gPool5p6_pool6Part0000
    gPool5p6_pool6Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0003 : BasePool := (.leaf ⟨((405, -5340, 3780), (-6420,
    405,
    1260), (-1260, -3780, -5205)), 0, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0004 : BasePool := (.leaf ⟨((3285, 1020, -5580), (-2220,
    6165,
    -180), (5220, 1980, 3435)), 0, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0005 : BasePool := (.node gPool5p6_pool6Part0003
    gPool5p6_pool6Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0006 : BasePool := (.node gPool5p6_pool6Part0002
    gPool5p6_pool6Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0007 : BasePool := (.leaf ⟨((1155, 2520, 5940), (-3240,
    5445, -1680), (-5580, -2640, 2205)), 0, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0008 : BasePool := (.leaf ⟨((5957, -2576, 920), (1840,
    5405,
    3220), (-2024, -2668, 5635)), 3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0009 : BasePool := (.node gPool5p6_pool6Part0007
    gPool5p6_pool6Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0010 : BasePool := (.leaf ⟨((-1045, 6308, 1444), (6460,
    931,
    608), (380, 1520, -6365)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0011 : BasePool := (.leaf ⟨((5735, -3130, 530), (-3170,
    -5705,
    610),
    (170, -790, -6505)), 1, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0012 : BasePool := (.node gPool5p6_pool6Part0010
    gPool5p6_pool6Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0013 : BasePool := (.node gPool5p6_pool6Part0009
    gPool5p6_pool6Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0014 : BasePool := (.node gPool5p6_pool6Part0006
    gPool5p6_pool6Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0015 : BasePool := (.leaf ⟨((4745, -910, 4430),
    (-4310, -2855, 4030), (1370, -5830, -2665)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0016 : BasePool := (.leaf ⟨((6025, 250, -2570),
    (1570, 4825, 4150), (2050, -4430, 4375)), 1, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0017 : BasePool := (.node gPool5p6_pool6Part0015
    gPool5p6_pool6Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0018 : BasePool := (.leaf ⟨((-5945, 2050, 1850),
    (-1450, -6055, 2050), (2350, 1450, 5945)), 2, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0019 : BasePool := (.leaf ⟨((-3575, 3050, 4570), (-4430,
    1625, -4550), (-3250, -5570, 1175)), 3, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0020 : BasePool := (.node gPool5p6_pool6Part0018
    gPool5p6_pool6Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0021 : BasePool := (.node gPool5p6_pool6Part0017
    gPool5p6_pool6Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0022 : BasePool := (.leaf ⟨((-55, -3110,
    -5770), (-5390, 3305, -1730), (3730, 4730, -2585)), 3, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0023 : BasePool := (.leaf ⟨((695, -2570, 5990),
    (-5230, -3815, -1030), (3890, -4670, -2455)), 3, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0024 : BasePool := (.node gPool5p6_pool6Part0022
    gPool5p6_pool6Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0025 : BasePool := (.leaf ⟨((4221, 972,
    4920), (3828, -4779, -2340), (3240, 4380, -3645)), 0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0026 : BasePool := (.leaf ⟨((2115, -6120,
    -1020), (-2856, -1917, 5580), (-5508, -1356, -3285)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0027 : BasePool := (.node gPool5p6_pool6Part0025
    gPool5p6_pool6Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0028 : BasePool := (.node gPool5p6_pool6Part0024
    gPool5p6_pool6Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0029 : BasePool := (.node gPool5p6_pool6Part0021
    gPool5p6_pool6Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0030 : BasePool := (.node gPool5p6_pool6Part0014
    gPool5p6_pool6Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0031 : BasePool := (.leaf ⟨((-5661, 2448, 2220), (-1248,
    -5661, 3060), (3060, 2220, 5355)), 0, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0032 : BasePool := (.leaf ⟨((6147, -2196, -600), (-2220,
    -6165, -180), (-504, 372, -6525)), 0, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0033 : BasePool := (.node gPool5p6_pool6Part0031
    gPool5p6_pool6Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0034 : BasePool := (.leaf ⟨((2115, 1980, -5880), (-6204,
    747,
    -1980), (72, 6204, 2115)), 0, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0035 : BasePool := (.leaf ⟨((387, -6516, -600), (-6540,
    -405,
    180), (-216, 588, -6525)), 0, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0036 : BasePool := (.node gPool5p6_pool6Part0034
    gPool5p6_pool6Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0037 : BasePool := (.node gPool5p6_pool6Part0033
    gPool5p6_pool6Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0038 : BasePool := (.leaf ⟨((315, 1224, -6432), (4920,
    -4293,
    -576), (-4320, -4800, -1125)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0039 : BasePool := (.leaf ⟨((-2205, 972, -6096), (-2220,
    -6165, -180), (-5760, 2004, 2403)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0040 : BasePool := (.node gPool5p6_pool6Part0038
    gPool5p6_pool6Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0041 : BasePool := (.leaf ⟨((-2645, 5060, -3220), (5980,
    1955,
    -1840), (-460, -3680, -5405)), 4, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0042 : BasePool := (.leaf ⟨((2679, -5130, 3078), (5130,
    3705,
    1710), (-3078, 1710, 5529)), 0, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0043 : BasePool := (.node gPool5p6_pool6Part0041
    gPool5p6_pool6Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0044 : BasePool := (.node gPool5p6_pool6Part0040
    gPool5p6_pool6Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0045 : BasePool := (.node gPool5p6_pool6Part0037
    gPool5p6_pool6Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0046 : BasePool := (.leaf ⟨((-5355, 3780, -60), (3060,
    4395,
    3780), (2220, 3060, -5355)), 0,
    0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0047 : BasePool := (.leaf ⟨((405, 6420, -1260), (5340, 405,
    3780), (3780, -1260, -5205)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0048 : BasePool := (.node gPool5p6_pool6Part0046
    gPool5p6_pool6Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0049 : BasePool := (.leaf ⟨((5445, -3240, 1680), (2520,
    1155,
    -5940), (2640, 5580, 2205)), 0, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0050 : BasePool := (.leaf ⟨((-2115, 6120, -1020), (6120,
    2235,
    720), (1020, -720, -6435)), 0, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0051 : BasePool := (.node gPool5p6_pool6Part0049
    gPool5p6_pool6Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0052 : BasePool := (.node gPool5p6_pool6Part0048
    gPool5p6_pool6Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0053 : BasePool := (.leaf ⟨((2205, 2640, -5580), (1680,
    5445,
    3240), (5940, -2520, 1155)), 0, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0054 : BasePool := (.leaf ⟨((1155, -5940, -2520), (5580,
    2205,
    -2640), (3240, -1680, 5445)), 0, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0055 : BasePool := (.node gPool5p6_pool6Part0053
    gPool5p6_pool6Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0056 : BasePool := (.leaf ⟨((5475, -3600, -180), (3600,
    5445,
    600), (-180, -600, 6525)), 0, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0057 : BasePool := (.leaf ⟨((405, -180, 6540), (4860, 4395,
    -180), (-4380, 4860, 405)), 0, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0058 : BasePool := (.node gPool5p6_pool6Part0056
    gPool5p6_pool6Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0059 : BasePool := (.node gPool5p6_pool6Part0055
    gPool5p6_pool6Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0060 : BasePool := (.node gPool5p6_pool6Part0052
    gPool5p6_pool6Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0061 : BasePool := (.node gPool5p6_pool6Part0045
    gPool5p6_pool6Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0062 : BasePool := (.node gPool5p6_pool6Part0030
    gPool5p6_pool6Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0063 : BasePool := (.leaf ⟨((5255, 3890, 470), (3590,
    -5095,
    2030), (1570, -1370,
    -6215)), 1, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0064 : BasePool := (.leaf ⟨((5705, 2390, -2170), (2510,
    -6055,
    -70), (-2030, -770, -6185)),
    1, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0065 : BasePool := (.node gPool5p6_pool6Part0063
    gPool5p6_pool6Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0066 : BasePool := (.leaf ⟨((2665, -1370, 5830), (-4430,
    -4745, 910), (4030, -4310, -2855)),
    1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0067 : BasePool := (.leaf ⟨((1415, -5770, 2770), (2030,
    3095,
    5410), (-6070, -310, 2455)), 2, 0,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0068 : BasePool := (.node gPool5p6_pool6Part0066
    gPool5p6_pool6Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0069 : BasePool := (.node gPool5p6_pool6Part0065
    gPool5p6_pool6Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0070 : BasePool := (.leaf ⟨((-905, -170, -6490), (4670,
    4535,
    -770), (4510, -4730,
    -505)), 2, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0071 : BasePool := (.leaf ⟨((2105, 4090, 4670), (2290,
    -5095,
    3430), (5770, 530, -3065)),
    3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0072 : BasePool := (.node gPool5p6_pool6Part0070
    gPool5p6_pool6Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0073 : BasePool := (.leaf ⟨((-6025, -2150, 1430), (1070,
    1225,
    6350), (-2350, 6070, -775)),
    3, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0074 : BasePool := (.leaf ⟨((3095, -2030, -5410), (-5770,
    -1415, -2770), (-310, 6070, -2455)), 3,
    0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0075 : BasePool := (.node gPool5p6_pool6Part0073
    gPool5p6_pool6Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0076 : BasePool := (.node gPool5p6_pool6Part0072
    gPool5p6_pool6Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0077 : BasePool := (.node gPool5p6_pool6Part0069
    gPool5p6_pool6Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0078 : BasePool := (.leaf ⟨((-985, -6470, 370), (2270,
    -695,
    -6110), (6070,
    -790, 2345)), 4, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0079 : BasePool := (.leaf ⟨((-215, 6470, -1030), (6530,
    295,
    490), (530, -1010,
    -6455)), 4, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0080 : BasePool := (.node gPool5p6_pool6Part0078
    gPool5p6_pool6Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0081 : BasePool := (.leaf ⟨((-5013, 3516, 2340), (3780,
    2115,
    4920), (1884, 5112,
    -3645)), 0, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0082 : BasePool := (.leaf ⟨((-3645, 5340, -1080), (36,
    1323,
    6420), (5448, 3564, -765)), 0,
    1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0083 : BasePool := (.node gPool5p6_pool6Part0081
    gPool5p6_pool6Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0084 : BasePool := (.node gPool5p6_pool6Part0080
    gPool5p6_pool6Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0085 : BasePool := (.leaf ⟨((-405, 4860, -4380), (5124,
    -2493,
    -3240), (-4068, -3624,
    -3645)), 0, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0086 : BasePool := (.leaf ⟨((477, -4164, -5040), (5220,
    3285,
    -2220), (3936, -3852,
    3555)), 0, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0087 : BasePool := (.node gPool5p6_pool6Part0085
    gPool5p6_pool6Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0088 : BasePool := (.leaf ⟨((-1323, 1236, -6300), (-5940,
    2205, 1680), (2436,
    6048, 675)), 0, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0089 : BasePool := (.leaf ⟨((4125, -4320, 2700), (-4752,
    -4515, 36), (1836, -1980,
    -5973)), 0, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0090 : BasePool := (.node gPool5p6_pool6Part0088
    gPool5p6_pool6Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0091 : BasePool := (.node gPool5p6_pool6Part0087
    gPool5p6_pool6Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0092 : BasePool := (.node gPool5p6_pool6Part0084
    gPool5p6_pool6Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0093 : BasePool := (.node gPool5p6_pool6Part0077
    gPool5p6_pool6Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0094 : BasePool := (.leaf ⟨((-5661, -2220, 2448), (-3060,
    5355, -2220), (-1248, -3060, -5661)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0095 : BasePool := (.leaf ⟨((-453, 6120, 2304), (-3096,
    -2235, 5328), (5760, -720, 3045)), 0, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0096 : BasePool := (.node gPool5p6_pool6Part0094
    gPool5p6_pool6Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0097 : BasePool := (.leaf ⟨((21, 2772, -5940), (-2772,
    -5379, -2520), (-5940, 2520, 1155)), 0, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0098 : BasePool := (.leaf ⟨((6525, 600, 180), (-504, 6147,
    -2220), (-372, 2196, 6165)), 0, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0099 : BasePool := (.node gPool5p6_pool6Part0097
    gPool5p6_pool6Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0100 : BasePool := (.node gPool5p6_pool6Part0096
    gPool5p6_pool6Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0101 : BasePool := (.leaf ⟨((-2085, -6120, -1080),
    (-5544, 1317, 3240), (-2808, 1944, -5595)), 0, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0102 : BasePool := (.leaf ⟨((-4515, 2268, -4176),
    (-3780, -5205, 1260), (-2880, 3276, 4893)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0103 : BasePool := (.node gPool5p6_pool6Part0101
    gPool5p6_pool6Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0104 : BasePool := (.leaf ⟨((405, 6420, 1260),
    (180, 1251, -6432), (-6540, 432, -99)), 0, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0105 : BasePool := (.leaf ⟨((-5445, -3600, 600), (2640,
    -3141, 5112), (-2520, 4488, 4059)), 0, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0106 : BasePool := (.node gPool5p6_pool6Part0104
    gPool5p6_pool6Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0107 : BasePool := (.node gPool5p6_pool6Part0103
    gPool5p6_pool6Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0108 : BasePool := (.node gPool5p6_pool6Part0100
    gPool5p6_pool6Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0109 : BasePool := (.leaf ⟨((-3435,
    -4716, -2988), (-5580, 2787, 2016), (-180, 3600, -5475)), 0, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0110 : BasePool := (.leaf ⟨((-195, -1800,
    -6300), (3960, 4989, -1548), (5220, -3852, 939)), 0, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0111 : BasePool := (.node gPool5p6_pool6Part0109
    gPool5p6_pool6Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0112 : BasePool := (.leaf ⟨((3165, -5616,
    -1188), (4320, 1437, 4716), (-3780, -3060, 4395)), 0, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0113 : BasePool := (.leaf ⟨((-2205, -5760,
    2220), (2640, 1251, 5868), (-5580, 2868, 1899)), 0, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0114 : BasePool := (.node gPool5p6_pool6Part0112
    gPool5p6_pool6Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0115 : BasePool := (.node gPool5p6_pool6Part0111
    gPool5p6_pool6Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0116 : BasePool := (.leaf ⟨((-405,
    6228, 2004), (-6420, -765, 1080), (1260, -1896, 6147)), 0, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0117 : BasePool := (.leaf ⟨((-1125, -6336,
    -1248), (4800, 27, -4464), (4320, -1680, 4635)), 0, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0118 : BasePool := (.node gPool5p6_pool6Part0116
    gPool5p6_pool6Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0119 : BasePool := (.leaf ⟨((-3285, 4164,
    3852), (5220, 477, 3936), (2220, 5040, -3555)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0120 : BasePool := (.leaf ⟨((-405, -180, -6540),
    (6420, 1251, -432), (1260, -6432, 99)), 0, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0121 : BasePool := (.node gPool5p6_pool6Part0119
    gPool5p6_pool6Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0122 : BasePool := (.node gPool5p6_pool6Part0118
    gPool5p6_pool6Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0123 : BasePool := (.node gPool5p6_pool6Part0115
    gPool5p6_pool6Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0124 : BasePool := (.node gPool5p6_pool6Part0108
    gPool5p6_pool6Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0125 : BasePool := (.node gPool5p6_pool6Part0093
    gPool5p6_pool6Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0126 : BasePool := (.node gPool5p6_pool6Part0062
    gPool5p6_pool6Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0127 : BasePool := (.leaf ⟨((-6525, 216, 588), (600, 387,
    6516), (180, 6540, -405)), 0, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0128 : BasePool := (.leaf ⟨((-6165, 1884, 1188), (1980,
    6237,
    384), (-1020, 720, -6435)), 0, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0129 : BasePool := (.node gPool5p6_pool6Part0127
    gPool5p6_pool6Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0130 : BasePool := (.leaf ⟨((-3645, 5448, 36), (1080, 765,
    -6420), (-5340, -3564, -1323)), 0, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0131 : BasePool := (.leaf ⟨((1755, -5832, -2424), (-4920,
    315,
    -4320), (3960, 2976, -4293)), 0, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0132 : BasePool := (.node gPool5p6_pool6Part0130
    gPool5p6_pool6Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0133 : BasePool := (.node gPool5p6_pool6Part0129
    gPool5p6_pool6Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0134 : BasePool := (.leaf ⟨((-4345, 4790, 1070), (4262,
    4391,
    -2350), (-2434, -862, -6025)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0135 : BasePool := (.leaf ⟨((-5305, 3710, -1030), (3682,
    5401,
    490), (1126, -182, -6455)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0136 : BasePool := (.node gPool5p6_pool6Part0134
    gPool5p6_pool6Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0137 : BasePool := (.leaf ⟨((-3031, 5342, -2290), (5810,
    2855,
    -1030), (158, -2506, -6055)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0138 : BasePool := (.leaf ⟨((-5305, 3110, 2270), (-1402,
    2039,
    -6070), (-3586, -5398, -985)), 1, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0139 : BasePool := (.node gPool5p6_pool6Part0137
    gPool5p6_pool6Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0140 : BasePool := (.node gPool5p6_pool6Part0136
    gPool5p6_pool6Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0141 : BasePool := (.node gPool5p6_pool6Part0133
    gPool5p6_pool6Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0142 : BasePool := (.leaf ⟨((295, 4690, 4570), (-1358,
    4519,
    -4550), (-6406, -742, 1175)), 1, 4, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0143 : BasePool := (.leaf ⟨((5815, 1930, -2330), (842,
    -5881,
    -2770), (-2906, 2158, -5465)), 1, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0144 : BasePool := (.node gPool5p6_pool6Part0142
    gPool5p6_pool6Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0145 : BasePool := (.leaf ⟨((1975, -4886, 3898), (70, 4105,
    5110), (-6250, -1498, 1289)), 1, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0146 : BasePool := (.leaf ⟨((-1241, -1538, -6250), (-4930,
    -3865, 1930), (-4138, 5066, -425)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0147 : BasePool := (.node gPool5p6_pool6Part0145
    gPool5p6_pool6Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0148 : BasePool := (.node gPool5p6_pool6Part0144
    gPool5p6_pool6Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0149 : BasePool := (.leaf ⟨((-313, 866, 6490), (6466, 1063,
    170), (-1030, 6410, -905)), 2, 1, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0150 : BasePool := (.leaf ⟨((1111, 2098, 6110), (-4430,
    -4265,
    2270), (4702, -4514, 695)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0151 : BasePool := (.node gPool5p6_pool6Part0149
    gPool5p6_pool6Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0152 : BasePool := (.leaf ⟨((-3913, -3490, 3934), (4430,
    455,
    4810), (-2834, 5530, 2087)), 2, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0153 : BasePool := (.leaf ⟨((5705, -2170, -2390), (3226,
    3655,
    4382), (-118, -4990, 4249)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0154 : BasePool := (.node gPool5p6_pool6Part0152
    gPool5p6_pool6Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0155 : BasePool := (.node gPool5p6_pool6Part0151
    gPool5p6_pool6Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0156 : BasePool := (.node gPool5p6_pool6Part0148
    gPool5p6_pool6Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0157 : BasePool := (.node gPool5p6_pool6Part0141
    gPool5p6_pool6Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0158 : BasePool := (.leaf ⟨((6089, 350, -2402), (2302,
    1225,
    6014), (770, -6430,
    1015)), 2, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0159 : BasePool := (.leaf ⟨((-215, -530, 6530), (-4558,
    -4681,
    -530), (4706, -4558,
    -215)), 2, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0160 : BasePool := (.node gPool5p6_pool6Part0158
    gPool5p6_pool6Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0161 : BasePool := (.leaf ⟨((6455, -490, 1030), (-182,
    5401,
    3710), (-1126, -3682,
    5305)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0162 : BasePool := (.leaf ⟨((4297, -446, -4930), (4846,
    -953,
    4310), (-1010, -6470, -295)),
    2, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0163 : BasePool := (.node gPool5p6_pool6Part0161
    gPool5p6_pool6Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0164 : BasePool := (.node gPool5p6_pool6Part0160
    gPool5p6_pool6Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0165 : BasePool := (.leaf ⟨((1399, 1918, 6110), (-4670,
    4585,
    -370), (-4382,
    -4274, 2345)), 2, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0166 : BasePool := (.leaf ⟨((-505, 3278, -5654), (-4510,
    -4279, -2078), (-4730,
    3730, 2585)), 2, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0167 : BasePool := (.node gPool5p6_pool6Part0165
    gPool5p6_pool6Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0168 : BasePool := (.leaf ⟨((-455, 6286, 1802), (-4430,
    -1625,
    4550), (4810,
    -902, 4361)), 2, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0169 : BasePool := (.leaf ⟨((-5255, 2710, -2830), (-3590,
    -1433, 5294), (1570, 5794,
    2633)), 2, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0170 : BasePool := (.node gPool5p6_pool6Part0168
    gPool5p6_pool6Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0171 : BasePool := (.node gPool5p6_pool6Part0167
    gPool5p6_pool6Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0172 : BasePool := (.node gPool5p6_pool6Part0164
    gPool5p6_pool6Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0173 : BasePool := (.leaf ⟨((-2105, 3242, -5294), (-4090,
    3481,
    3758), (4670, 4510, 905)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0174 : BasePool := (.leaf ⟨((5545, 1430, 3190), (3190, 377,
    -5714),
    (-1430, 6386, -377)), 3, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0175 : BasePool := (.node gPool5p6_pool6Part0173
    gPool5p6_pool6Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0176 : BasePool := (.leaf ⟨((-1337, -3850, -5134), (-1030,
    5305,
    -3710), (6334, 50, -1687)), 4, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0177 : BasePool := (.leaf ⟨((-2009, 4670, -4138), (-3038,
    3065, 4934),
    (5450, 3430, 1225)), 4, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0178 : BasePool := (.node gPool5p6_pool6Part0176
    gPool5p6_pool6Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0179 : BasePool := (.node gPool5p6_pool6Part0175
    gPool5p6_pool6Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0180 : BasePool := (.leaf ⟨((1175, -4550, 4570), (-5942,
    -2569, -1030), (2506, -3958, -4585)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0181 : BasePool := (.leaf ⟨((-1015, -4682, 4474), (3370,
    -4249, -3682), (5530, 1730, 3065)), 4, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0182 : BasePool := (.node gPool5p6_pool6Part0180
    gPool5p6_pool6Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0183 : BasePool := (.leaf ⟨((1735, 6314, 302), (6230,
    -1655, -1190), (-1070, 602, -6439)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0184 : BasePool := (.leaf ⟨((-5545, 2662, 2266), (-3190,
    -5591, -1238), (1430, -2150, 6025)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0185 : BasePool := (.node gPool5p6_pool6Part0183
    gPool5p6_pool6Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0186 : BasePool := (.node gPool5p6_pool6Part0182
    gPool5p6_pool6Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0187 : BasePool := (.node gPool5p6_pool6Part0179
    gPool5p6_pool6Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0188 : BasePool := (.node gPool5p6_pool6Part0172
    gPool5p6_pool6Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0189 : BasePool := (.node gPool5p6_pool6Part0157
    gPool5p6_pool6Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0190 : BasePool := (.leaf ⟨((-3655, 5110, 1870), (2170,
    -697,
    6146), (4990, 4046, -1303)), 4, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0191 : BasePool := (.leaf ⟨((-5865, -2070, -2070), (-2070,
    -345, 6210), (-2070, 6210, -345)), 0, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0192 : BasePool := (.node gPool5p6_pool6Part0190
    gPool5p6_pool6Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0193 : BasePool := (.leaf ⟨((2185, 4370, 4370), (874,
    -4807,
    4370), (6118, -874, -2185)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0194 : BasePool := (.leaf ⟨((-3705, 5130, -1710), (1710,
    -855,
    -6270), (-5130, -3990, -855)), 0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0195 : BasePool := (.node gPool5p6_pool6Part0193
    gPool5p6_pool6Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0196 : BasePool := (.node gPool5p6_pool6Part0192
    gPool5p6_pool6Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0197 : BasePool := (.leaf ⟨((1955, 1840, -5980), (3680,
    -5405,
    -460), (-5060, -3220, -2645)), 3, 0, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0198 : BasePool := (.leaf ⟨((5865, 2898, -414), (-2070,
    4761,
    4002), (2070, -3450, 5175)), 0, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0199 : BasePool := (.node gPool5p6_pool6Part0197
    gPool5p6_pool6Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0200 : BasePool := (.leaf ⟨((-2755, -5320, 2660), (-5320,
    3515, 1520), (-2660, -1520, -5795)), 1, 0, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0201 : BasePool := (.leaf ⟨((4503, 1710, 4446), (-4446,
    3705,
    3078), (-1710, -5130, 3705)), 0, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0202 : BasePool := (.node gPool5p6_pool6Part0200
    gPool5p6_pool6Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0203 : BasePool := (.node gPool5p6_pool6Part0199
    gPool5p6_pool6Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0204 : BasePool := (.node gPool5p6_pool6Part0196
    gPool5p6_pool6Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0205 : BasePool := (.leaf ⟨((2645, -460, 5980), (5980,
    -299,
    -2668), (460, 6532, 299)), 2,
    6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0206 : BasePool := (.leaf ⟨((3705, 5130, -1710), (-5130,
    2679,
    -3078), (-1710, 3078, 5529)), 0, 5, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0207 : BasePool := (.node gPool5p6_pool6Part0205
    gPool5p6_pool6Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0208 : BasePool := (.leaf ⟨((-4125, 2700, 4320), (2700,
    -3555,
    4800), (4320, 4800, 1125)), 0, 0, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0209 : BasePool := (.leaf ⟨((-475, 3800, -5320), (152,
    5339,
    3800), (6536, 152, -475)), 1, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0210 : BasePool := (.node gPool5p6_pool6Part0208
    gPool5p6_pool6Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0211 : BasePool := (.node gPool5p6_pool6Part0207
    gPool5p6_pool6Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0212 : BasePool := (.leaf ⟨((3325, 4712, 3116), (3800,
    -4541,
    2812), (4180, 380, -5035)), 4, 5, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0213 : BasePool := (.leaf ⟨((5795, -380, 3040), (2660,
    -2603,
    -5396), (1520, 6004, -2147)), 4, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0214 : BasePool := (.node gPool5p6_pool6Part0212
    gPool5p6_pool6Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0215 : BasePool := (.leaf ⟨((195, 6300, -1800), (6300,
    -675,
    -1680), (-1800, -1680, -6075)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0216 : BasePool := (.leaf ⟨((-3435, -5580, 180), (5220,
    -3285,
    -2220), (1980, -1020, 6165)), 0, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0217 : BasePool := (.node gPool5p6_pool6Part0215
    gPool5p6_pool6Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0218 : BasePool := (.node gPool5p6_pool6Part0214
    gPool5p6_pool6Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0219 : BasePool := (.node gPool5p6_pool6Part0211
    gPool5p6_pool6Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0220 : BasePool := (.node gPool5p6_pool6Part0204
    gPool5p6_pool6Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0221 : BasePool := (.leaf ⟨((5405, 1840, 3220), (-1840,
    -3611,
    5152), (3220, -5152,
    -2461)), 4, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0222 : BasePool := (.leaf ⟨((-1045, -4180, -4940), (-5396,
    3325, -1672), (3572, 3800,
    -3971)), 2, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0223 : BasePool := (.node gPool5p6_pool6Part0221
    gPool5p6_pool6Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0224 : BasePool := (.leaf ⟨((-475, 3800, 5320), (152, 5339,
    -3800), (-6536, -152,
    -475)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0225 : BasePool := (.leaf ⟨((5795, 380, 3040), (-2660,
    -2603,
    5396), (1520, -6004, -2147)),
    2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0226 : BasePool := (.node gPool5p6_pool6Part0224
    gPool5p6_pool6Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0227 : BasePool := (.node gPool5p6_pool6Part0223
    gPool5p6_pool6Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0228 : BasePool := (.leaf ⟨((3645, 5340, 1080), (-4380,
    3645,
    -3240), (-3240, 1080,
    5595)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0229 : BasePool := (.leaf ⟨((4515, 4320, 1980), (2880,
    -315,
    -5880), (-3780, 4920, -2115)),
    0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0230 : BasePool := (.node gPool5p6_pool6Part0228
    gPool5p6_pool6Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0231 : BasePool := (.leaf ⟨((3645, 1560, 5220), (-4920,
    -1755,
    3960), (2340, -6120, 195)),
    0, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0232 : BasePool := (.leaf ⟨((-6365, 1216, 988), (1520,
    5795,
    2660), (-380, 2812, -5909)), 1, 5, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0233 : BasePool := (.node gPool5p6_pool6Part0231
    gPool5p6_pool6Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0234 : BasePool := (.node gPool5p6_pool6Part0230
    gPool5p6_pool6Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0235 : BasePool := (.node gPool5p6_pool6Part0227
    gPool5p6_pool6Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0236 : BasePool := (.leaf ⟨((-6365, 380, 1520), (1444,
    -1045,
    6308), (608, 6460,
    931)), 4, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0237 : BasePool := (.leaf ⟨((3305, 2710, 4970), (-1010,
    5945,
    -2570), (-5570, 530, 3415)), 3,
    0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0238 : BasePool := (.node gPool5p6_pool6Part0236
    gPool5p6_pool6Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0239 : BasePool := (.leaf ⟨((2205, -2220, 5760), (-5580,
    1899,
    2868), (-2640, -5868, -1251)),
    0, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0240 : BasePool := (.leaf ⟨((-2115, -4920, 3780), (5880,
    -315,
    2880), (-1980, 4320, 4515)), 0, 0,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0241 : BasePool := (.node gPool5p6_pool6Part0239
    gPool5p6_pool6Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0242 : BasePool := (.node gPool5p6_pool6Part0238
    gPool5p6_pool6Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0243 : BasePool := (.leaf ⟨((5909, -2812, -380), (2660,
    5795,
    -1520), (988, 1216, 6365)),
    2, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0244 : BasePool := (.leaf ⟨((-2717, -4180, 4256), (4940,
    1045,
    4180), (-3344, 4940, 2717)), 4, 3, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0245 : BasePool := (.node gPool5p6_pool6Part0243
    gPool5p6_pool6Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0246 : BasePool := (.leaf ⟨((2105, 4670, -4090), (5770,
    -3065,
    -530), (-2290, -3430, -5095)), 1, 0,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0247 : BasePool := (.leaf ⟨((-3095, 4870, 3110), (-4430,
    -4265, 2270), (3710, -1030, 5305)), 2, 0, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0248 : BasePool := (.node gPool5p6_pool6Part0246
    gPool5p6_pool6Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0249 : BasePool := (.node gPool5p6_pool6Part0245
    gPool5p6_pool6Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0250 : BasePool := (.node gPool5p6_pool6Part0242
    gPool5p6_pool6Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0251 : BasePool := (.node gPool5p6_pool6Part0235
    gPool5p6_pool6Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0252 : BasePool := (.node gPool5p6_pool6Part0220
    gPool5p6_pool6Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0253 : BasePool := (.node gPool5p6_pool6Part0189
    gPool5p6_pool6Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0254 : BasePool := (.node gPool5p6_pool6Part0126
    gPool5p6_pool6Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0255 : BasePool := (.leaf ⟨((-985, -6470, -370),
    (2270, -695, 6110), (-6070, 790, 2345)), 3, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0256 : BasePool := (.leaf ⟨((-2455, -1910, -5770),
    (-2290, 6055, -1030), (5630, 1630, -2935)), 3, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0257 : BasePool := (.node gPool5p6_pool6Part0255
    gPool5p6_pool6Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0258 : BasePool := (.leaf ⟨((2455, -6070,
    -310), (2770, 1415, -5770), (5410, 2030, 3095)), 4, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0259 : BasePool := (.leaf ⟨((-3645, -4068,
    -3624), (-4380, -405, 4860), (-3240, 5124, -2493)), 0, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0260 : BasePool := (.node gPool5p6_pool6Part0258
    gPool5p6_pool6Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0261 : BasePool := (.node gPool5p6_pool6Part0257
    gPool5p6_pool6Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0262 : BasePool := (.leaf ⟨((-3435, 4572, 3204), (-1980,
    -4515, 4320), (5220, 1296, 3747)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0263 : BasePool := (.leaf ⟨((-6075, 1800, 1680), (1800,
    195,
    6300), (1680, 6300, -675)), 0, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0264 : BasePool := (.node gPool5p6_pool6Part0262
    gPool5p6_pool6Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0265 : BasePool := (.leaf ⟨((-1755, -6120, 1560), (3960,
    195,
    5220), (-4920, 2340, 3645)), 0, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0266 : BasePool := (.leaf ⟨((-5945, 2710, 530), (1010,
    3305,
    -5570), (-2570, -4970, -3415)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0267 : BasePool := (.node gPool5p6_pool6Part0265
    gPool5p6_pool6Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0268 : BasePool := (.node gPool5p6_pool6Part0264
    gPool5p6_pool6Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0269 : BasePool := (.node gPool5p6_pool6Part0261
    gPool5p6_pool6Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0270 : BasePool := (.leaf ⟨((1945, 4790, 4030), (610,
    -4345,
    4870), (6230, -1070, -1735)), 3, 0, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0271 : BasePool := (.leaf ⟨((-5095, -3590, -2030), (-3890,
    5255, 470), (1370, 1570, -6215)), 4, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0272 : BasePool := (.node gPool5p6_pool6Part0270
    gPool5p6_pool6Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0273 : BasePool := (.leaf ⟨((295, -490, 6530), (1010,
    -6455,
    -530), (6470, 1030, -215)), 4, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0274 : BasePool := (.leaf ⟨((-4131, -5040, 708), (-4800,
    3555,
    -2700), (1692, -2220, -5931)), 0, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0275 : BasePool := (.node gPool5p6_pool6Part0273
    gPool5p6_pool6Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0276 : BasePool := (.node gPool5p6_pool6Part0272
    gPool5p6_pool6Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0277 : BasePool := (.leaf ⟨((3435, -5580, -180), (-1548,
    -1155, 6264), (-5364, -3240, -1923)), 0,
    3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0278 : BasePool := (.leaf ⟨((5661, -1248, -3060), (2448,
    5661,
    2220), (2220, -3060, 5355)), 0, 4, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0279 : BasePool := (.node gPool5p6_pool6Part0277
    gPool5p6_pool6Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0280 : BasePool := (.leaf ⟨((-1251, -6432, 180), (432, 99,
    6540), (-6420, 1260, 405)), 0, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0281 : BasePool := (.leaf ⟨((-2205, -5760, -2220), (-6096,
    2403, -180), (972, 2004, -6165)), 0, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0282 : BasePool := (.node gPool5p6_pool6Part0280
    gPool5p6_pool6Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0283 : BasePool := (.node gPool5p6_pool6Part0279
    gPool5p6_pool6Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0284 : BasePool := (.node gPool5p6_pool6Part0276
    gPool5p6_pool6Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0285 : BasePool := (.node gPool5p6_pool6Part0269
    gPool5p6_pool6Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0286 : BasePool := (.leaf ⟨((-4923, -3936, 1800), (4320,
    -4635, 1680), (264, 2448,
    6075)), 0, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0287 : BasePool := (.leaf ⟨((-6165, 1188, 1884), (1020,
    6435,
    -720), (-1980, -384,
    -6237)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0288 : BasePool := (.node gPool5p6_pool6Part0286
    gPool5p6_pool6Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0289 : BasePool := (.leaf ⟨((-4515, -4176, -2268), (2880,
    -4893, 3276), (-3780,
    1260, 5205)), 0, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0290 : BasePool := (.leaf ⟨((-3645, -5340, 1080), (5220,
    -3051, 2532), (-1560, 2268,
    5949)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0291 : BasePool := (.node gPool5p6_pool6Part0289
    gPool5p6_pool6Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0292 : BasePool := (.node gPool5p6_pool6Part0288
    gPool5p6_pool6Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0293 : BasePool := (.leaf ⟨((-315, -1344, 6408), (2880,
    5733,
    1344),
    (-5880, 2880, 315)), 0, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0294 : BasePool := (.leaf ⟨((4125, -432, -5076), (4320,
    -3165,
    3780), (-2700,
    -5724, -1707)), 0, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0295 : BasePool := (.node gPool5p6_pool6Part0293
    gPool5p6_pool6Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0296 : BasePool := (.leaf ⟨((505, 4510, -4730), (-3278,
    4279,
    3730),
    (5654, 2078, 2585)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0297 : BasePool := (.leaf ⟨((2569, 3958, -4550), (1030,
    4585,
    4570), (5942,
    -2506, 1175)), 1, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0298 : BasePool := (.node gPool5p6_pool6Part0296
    gPool5p6_pool6Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0299 : BasePool := (.node gPool5p6_pool6Part0295
    gPool5p6_pool6Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0300 : BasePool := (.node gPool5p6_pool6Part0292
    gPool5p6_pool6Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0301 : BasePool := (.leaf ⟨((-6505, 170, 790), (806, 905,
    6442), (58, 6490, -919)), 2, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0302 : BasePool := (.leaf ⟨((-359, -3338, 5630), (-5990,
    -2105, -1630),
    (2638, -5234, -2935)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0303 : BasePool := (.node gPool5p6_pool6Part0301
    gPool5p6_pool6Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0304 : BasePool := (.leaf ⟨((1945, -4226, -4618), (4030,
    -2855,
    4310), (-4790, -4118, 1751)), 2, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0305 : BasePool := (.leaf ⟨((-1945, -5350, 3250), (5210,
    503,
    3946),
    (-3470, 3754, 4103)), 2, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0306 : BasePool := (.node gPool5p6_pool6Part0304
    gPool5p6_pool6Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0307 : BasePool := (.node gPool5p6_pool6Part0303
    gPool5p6_pool6Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0308 : BasePool := (.leaf ⟨((-5465, 3614, 202), (-3470,
    -5335, 1570), (1030, 1202, 6361)), 3, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0309 : BasePool := (.leaf ⟨((2695, 4430, -4010), (-2450,
    -3193,
    -5174), (-5450, 3626, 343)), 3, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0310 : BasePool := (.node gPool5p6_pool6Part0308
    gPool5p6_pool6Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0311 : BasePool := (.leaf ⟨((-839, -3130, -5698), (4502,
    3865,
    -2786), (4690, -4270, 1655)), 4, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0312 : BasePool := (.leaf ⟨((55, 974, 6482), (3730, -5335,
    770),
    (5390, 3682, -599)), 4, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0313 : BasePool := (.node gPool5p6_pool6Part0311
    gPool5p6_pool6Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0314 : BasePool := (.node gPool5p6_pool6Part0310
    gPool5p6_pool6Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0315 : BasePool := (.node gPool5p6_pool6Part0307
    gPool5p6_pool6Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0316 : BasePool := (.node gPool5p6_pool6Part0300
    gPool5p6_pool6Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0317 : BasePool := (.node gPool5p6_pool6Part0285
    gPool5p6_pool6Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0318 : BasePool := (.leaf ⟨((6295,
    -1030, -1510), (1210, 6407, 674), (1370, -926, 6343)), 4, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0319 : BasePool := (.leaf ⟨((-345, -2070,
    -6210), (-2070, -5865, 2070), (-6210, 2070, -345)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0320 : BasePool := (.node gPool5p6_pool6Part0318
    gPool5p6_pool6Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0321 : BasePool := (.leaf ⟨((-3705,
    -1710, -5130), (-5130, -855, 3990), (-1710, 6270, -855)), 0, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0322 : BasePool := (.leaf ⟨((-855, 3990,
    5130), (6270, -855, 1710), (1710, 5130, -3705)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0323 : BasePool := (.node gPool5p6_pool6Part0321
    gPool5p6_pool6Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0324 : BasePool := (.node gPool5p6_pool6Part0320
    gPool5p6_pool6Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0325 : BasePool := (.leaf ⟨((4715,
    -3220, -3220), (3220, 5635, -920), (3220, -920, 5635)), 1, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0326 : BasePool := (.leaf ⟨((5865, -2070,
    2070), (2898, 4761, -3450), (-414, 4002, 5175)), 0, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0327 : BasePool := (.node gPool5p6_pool6Part0325
    gPool5p6_pool6Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0328 : BasePool := (.leaf ⟨((-5865, 2070,
    -2070), (414, 5175, 4002), (2898, 3450, -4761)), 0, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0329 : BasePool := (.leaf ⟨((-3325, 5320, 1900),
    (-3800, -475, -5320), (-4180, -3800, 3325)), 4, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0330 : BasePool := (.node gPool5p6_pool6Part0328
    gPool5p6_pool6Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0331 : BasePool := (.node gPool5p6_pool6Part0327
    gPool5p6_pool6Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0332 : BasePool := (.node gPool5p6_pool6Part0324
    gPool5p6_pool6Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0333 : BasePool := (.leaf ⟨((-1863, 6210, 966), (-2070,
    345,
    -6210), (-5934, -2070, 1863)), 0, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0334 : BasePool := (.leaf ⟨((-1863, 5934, 2070), (-966,
    1863,
    -6210), (-6210, -2070, 345)), 0, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0335 : BasePool := (.node gPool5p6_pool6Part0333
    gPool5p6_pool6Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0336 : BasePool := (.leaf ⟨((3435, 1980, -5220), (-180,
    6165,
    2220), (5580, -1020, 3285)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0337 : BasePool := (.leaf ⟨((855,
    -114, 6498), (-1710, -6327, 114), (6270, -1710, -855)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0338 : BasePool := (.node gPool5p6_pool6Part0336
    gPool5p6_pool6Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0339 : BasePool := (.node gPool5p6_pool6Part0335
    gPool5p6_pool6Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0340 : BasePool := (.leaf ⟨((855, 114, -6498), (1710,
    -6327,
    114), (-6270, -1710, -855)), 0, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0341 : BasePool := (.leaf ⟨((-2115,
    -6120, 1020), (-6120, 2235, 720), (-1020, -720, -6435)), 0, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0342 : BasePool := (.node gPool5p6_pool6Part0340
    gPool5p6_pool6Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0343 : BasePool := (.leaf ⟨((-4117, 5060, 644), (-3956,
    -2645,
    -4508), (-3220, -3220, 4715)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0344 : BasePool := (.leaf ⟨((-2085, -6120, -1080), (-1080,
    -765, 6420), (-6120, 2220, -765)), 0, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0345 : BasePool := (.node gPool5p6_pool6Part0343
    gPool5p6_pool6Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0346 : BasePool := (.node gPool5p6_pool6Part0342
    gPool5p6_pool6Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0347 : BasePool := (.node gPool5p6_pool6Part0339
    gPool5p6_pool6Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0348 : BasePool := (.node gPool5p6_pool6Part0332
    gPool5p6_pool6Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0349 : BasePool := (.leaf ⟨((5405, -3220, -1840), (-3220,
    -2461, -5152), (1840, 5152,
    -3611)), 1, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0350 : BasePool := (.leaf ⟨((3591, 3990, 3762), (-5130,
    855,
    3990), (1938, -5130, 3591)),
    0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0351 : BasePool := (.node gPool5p6_pool6Part0349
    gPool5p6_pool6Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0352 : BasePool := (.leaf ⟨((1125, 4800, 4320), (4800,
    -3555,
    2700), (4320, 2700, -4125)),
    0, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0353 : BasePool := (.leaf ⟨((2461, -5152, -3220), (-5152,
    -3611, 1840), (-3220, 1840, -5405)), 4,
    1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0354 : BasePool := (.node gPool5p6_pool6Part0352
    gPool5p6_pool6Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0355 : BasePool := (.node gPool5p6_pool6Part0351
    gPool5p6_pool6Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0356 : BasePool := (.leaf ⟨((-3197, 460, -5704), (-3404,
    -5405, 1472), (-4600, 3680,
    2875)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0357 : BasePool := (.leaf ⟨((-5635, 3220, 920), (2668,
    5405,
    -2576), (-2024, -1840,
    -5957)), 3, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0358 : BasePool := (.node gPool5p6_pool6Part0356
    gPool5p6_pool6Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0359 : BasePool := (.leaf ⟨((-3611, -4048, 3680), (4048,
    989,
    5060), (-3680, 5060,
    1955)), 4, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0360 : BasePool := (.leaf ⟨((-3515, -5168, -1976), (1520,
    1349, -6232), (5320, -3800, 475)),
    1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0361 : BasePool := (.node gPool5p6_pool6Part0359
    gPool5p6_pool6Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0362 : BasePool := (.node gPool5p6_pool6Part0358
    gPool5p6_pool6Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0363 : BasePool := (.node gPool5p6_pool6Part0355
    gPool5p6_pool6Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0364 : BasePool := (.leaf ⟨((2205, 2640, 5580), (1680,
    5445,
    -3240),
    (-5940, 2520, 1155)), 0, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0365 : BasePool := (.leaf ⟨((195, 1800, 6300), (1800,
    -6075,
    1680), (6300,
    1680, -675)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0366 : BasePool := (.node gPool5p6_pool6Part0364
    gPool5p6_pool6Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0367 : BasePool := (.leaf ⟨((-4715, 4508, -644), (3220,
    2645,
    -5060), (-3220,
    -3956, -4117)), 3, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0368 : BasePool := (.leaf ⟨((5405, 460, -3680), (-460,
    -6371,
    -1472), (-3680, 1472,
    -5221)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0369 : BasePool := (.node gPool5p6_pool6Part0367
    gPool5p6_pool6Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0370 : BasePool := (.node gPool5p6_pool6Part0366
    gPool5p6_pool6Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0371 : BasePool := (.leaf ⟨((-3325, -3800, -4180), (1672,
    3971, -4940),
    (5396, -3572, -1045)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0372 : BasePool := (.leaf ⟨((-315, -4320, -4920), (-2880,
    4515, -3780),
    (5880, 1980, -2115)), 0, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0373 : BasePool := (.node gPool5p6_pool6Part0371
    gPool5p6_pool6Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0374 : BasePool := (.leaf ⟨((-2875, -3680, -4600), (5888,
    -1955,
    -2116), (-184, -5060, 4163)), 3, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0375 : BasePool := (.leaf ⟨((1955, 1840, 5980), (-6256,
    667,
    1840),
    (-92, -6256, 1955)), 4, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0376 : BasePool := (.node gPool5p6_pool6Part0374
    gPool5p6_pool6Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0377 : BasePool := (.node gPool5p6_pool6Part0373
    gPool5p6_pool6Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0378 : BasePool := (.node gPool5p6_pool6Part0370
    gPool5p6_pool6Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0379 : BasePool := (.node gPool5p6_pool6Part0363
    gPool5p6_pool6Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0380 : BasePool := (.node gPool5p6_pool6Part0348
    gPool5p6_pool6Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0381 : BasePool := (.node gPool5p6_pool6Part0317
    gPool5p6_pool6Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0382 : BasePool := (.leaf ⟨((6365, 380, -1520), (988,
    -5909,
    2660), (-1216, -2812, -5795)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0383 : BasePool := (.leaf ⟨((2261, 5852, 1900), (-2660,
    2755,
    -5320), (-5548, 1064, 3325)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0384 : BasePool := (.node gPool5p6_pool6Part0382
    gPool5p6_pool6Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0385 : BasePool := (.leaf ⟨((-6435, 720, -1020), (-720,
    2235,
    6120), (1020, 6120, -2115)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0386 : BasePool := (.leaf ⟨((-2115, -1020, -6120), (1020,
    -6435, 720), (-6120, -720, 2235)), 0, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0387 : BasePool := (.node gPool5p6_pool6Part0385
    gPool5p6_pool6Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0388 : BasePool := (.node gPool5p6_pool6Part0384
    gPool5p6_pool6Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0389 : BasePool := (.leaf ⟨((3173, -4864, -3040), (4864,
    4123,
    -1520), (3040, -1520, 5605)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0390 : BasePool := (.leaf ⟨((3781, -3040, 4408), (-608,
    -5605,
    -3344), (5320, 1520, -3515)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0391 : BasePool := (.node gPool5p6_pool6Part0389
    gPool5p6_pool6Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0392 : BasePool := (.leaf ⟨((4541, -4712, -380), (-3800,
    -3325, -4180), (2812, 3116, -5035)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0393 : BasePool := (.leaf ⟨((323, -380, -6536), (-6460,
    1045,
    -380), (1064, 6460, -323)), 4, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0394 : BasePool := (.node gPool5p6_pool6Part0392
    gPool5p6_pool6Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0395 : BasePool := (.node gPool5p6_pool6Part0391
    gPool5p6_pool6Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0396 : BasePool := (.node gPool5p6_pool6Part0388
    gPool5p6_pool6Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0397 : BasePool := (.leaf ⟨((6505, 790, 170), (610, -5705,
    3170), (530, -3130, -5735)), 2, 0, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0398 : BasePool := (.leaf ⟨((-905, -4510, -4670), (-6490,
    505,
    770), (-170, 4730, -4535)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0399 : BasePool := (.node gPool5p6_pool6Part0397
    gPool5p6_pool6Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0400 : BasePool := (.leaf ⟨((-4345, 610, 4870), (4790,
    1945,
    4030), (-1070, 6230, -1735)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0401 : BasePool := (.leaf ⟨((-2205, -2880, -5460), (5760,
    -3045, -720), (-2220, -5040, 3555)), 0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0402 : BasePool := (.node gPool5p6_pool6Part0400
    gPool5p6_pool6Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0403 : BasePool := (.node gPool5p6_pool6Part0399
    gPool5p6_pool6Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0404 : BasePool := (.leaf ⟨((4515, -3780, -2880), (-1980,
    2115, -5880), (4320, 4920, 315)), 0, 0,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0405 : BasePool := (.leaf ⟨((-4693, -2660, 3724), (2660,
    2755,
    5320), (-3724, 5320, -893)), 4, 3, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0406 : BasePool := (.node gPool5p6_pool6Part0404
    gPool5p6_pool6Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0407 : BasePool := (.leaf ⟨((3095, 4430, 3710), (-4870,
    4265,
    -1030), (-3110, -2270, 5305)), 1, 0,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0408 : BasePool := (.leaf ⟨((-695, -6470, -790), (-2270,
    985,
    -6070), (6110, -370, -2345)), 2, 0, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0409 : BasePool := (.node gPool5p6_pool6Part0407
    gPool5p6_pool6Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0410 : BasePool := (.node gPool5p6_pool6Part0406
    gPool5p6_pool6Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0411 : BasePool := (.node gPool5p6_pool6Part0403
    gPool5p6_pool6Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0412 : BasePool := (.node gPool5p6_pool6Part0396
    gPool5p6_pool6Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0413 : BasePool := (.leaf ⟨((4615, -2330, -4030), (4430,
    455,
    4810), (-1430,
    -6110, 1895)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0414 : BasePool := (.leaf ⟨((-4345, 1790, 4570), (1510,
    6295,
    -1030), (-4670, 370,
    -4585)), 2, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0415 : BasePool := (.node gPool5p6_pool6Part0413
    gPool5p6_pool6Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0416 : BasePool := (.leaf ⟨((-425, -1570, -6350), (6250,
    -1975, 70), (-1930,
    -6050, 1625)), 3, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0417 : BasePool := (.leaf ⟨((-1895, -4030, 4810), (-1430,
    -4615, -4430), (6110,
    -2330, 455)), 3, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0418 : BasePool := (.node gPool5p6_pool6Part0416
    gPool5p6_pool6Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0419 : BasePool := (.node gPool5p6_pool6Part0415
    gPool5p6_pool6Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0420 : BasePool := (.leaf ⟨((-2935, 1630, 5630), (-1030,
    6055,
    -2290), (-5770, -1910, -2455)), 3, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0421 : BasePool := (.leaf ⟨((1945, 3470, 5210), (-2330,
    5465,
    -2770), (-5810, -1030, 2855)), 4, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0422 : BasePool := (.node gPool5p6_pool6Part0420
    gPool5p6_pool6Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0423 : BasePool := (.leaf ⟨((6237, -384, 1980), (-720,
    -6435, 1020), (1884, -1188, -6165)), 0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0424 : BasePool := (.leaf ⟨((-453, -2304, -6120), (-5760,
    3045, -720), (3096, 5328, -2235)), 0, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0425 : BasePool := (.node gPool5p6_pool6Part0423
    gPool5p6_pool6Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0426 : BasePool := (.node gPool5p6_pool6Part0422
    gPool5p6_pool6Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0427 : BasePool := (.node gPool5p6_pool6Part0419
    gPool5p6_pool6Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0428 : BasePool := (.leaf ⟨((195,
    -5220, -3960), (-2340, 3645, -4920), (6120, 1560, -1755)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0429 : BasePool := (.leaf ⟨((-675,
    -6300, 1680), (-6300, 195, -1800), (1680, -1800, -6075)), 0, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0430 : BasePool := (.node gPool5p6_pool6Part0428
    gPool5p6_pool6Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0431 : BasePool := (.leaf ⟨((-5795, -380, 3040), (-2204,
    5035,
    -3572), (-2128, -4180, -4579)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0432 : BasePool := (.leaf ⟨((-1045, -4940, -4180), (-3572,
    3971, -3800), (5396, 1672, -3325)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0433 : BasePool := (.node gPool5p6_pool6Part0431
    gPool5p6_pool6Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0434 : BasePool := (.node gPool5p6_pool6Part0430
    gPool5p6_pool6Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0435 : BasePool := (.leaf ⟨((-3575, -3050, -4570), (4430,
    1625, -4550), (3250, -5570, 1175)), 2, 0, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0436 : BasePool := (.leaf ⟨((-5735, 3170, -170), (-3130,
    -5705, -790), (-530, -610, 6505)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0437 : BasePool := (.node gPool5p6_pool6Part0435
    gPool5p6_pool6Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0438 : BasePool := (.leaf ⟨((2105, -4670, -4090), (-5770,
    -3065, 530), (-2290, 3430, -5095)), 3, 0, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0439 : BasePool := (.leaf ⟨((-215, 6470, 1030), (6530, 295,
    -490), (-530, 1010, -6455)), 3, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0440 : BasePool := (.node gPool5p6_pool6Part0438
    gPool5p6_pool6Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0441 : BasePool := (.node gPool5p6_pool6Part0437
    gPool5p6_pool6Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0442 : BasePool := (.node gPool5p6_pool6Part0434
    gPool5p6_pool6Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0443 : BasePool := (.node gPool5p6_pool6Part0427
    gPool5p6_pool6Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0444 : BasePool := (.node gPool5p6_pool6Part0412
    gPool5p6_pool6Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0445 : BasePool := (.leaf ⟨((3305, 4150, 3850), (5150,
    -4055,
    -50), (2350,
    3050, -5305)), 4, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0446 : BasePool := (.leaf ⟨((-2301, -468, -6120), (5868,
    1749,
    -2340), (1800, -6300,
    -195)), 0, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0447 : BasePool := (.node gPool5p6_pool6Part0445
    gPool5p6_pool6Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0448 : BasePool := (.leaf ⟨((-1749, 5868, -2340), (-468,
    2301,
    6120), (6300, 1800,
    -195)), 0, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0449 : BasePool := (.leaf ⟨((-3285, -2220, 5220), (3852,
    3555,
    3936), (-4164, 5040, -477)),
    0, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0450 : BasePool := (.node gPool5p6_pool6Part0448
    gPool5p6_pool6Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0451 : BasePool := (.node gPool5p6_pool6Part0447
    gPool5p6_pool6Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0452 : BasePool := (.leaf ⟨((6237, 720, -1884), (-384,
    6435,
    1188), (1980, -1020,
    6165)), 0, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0453 : BasePool := (.leaf ⟨((3045, 2880, 5040), (2880,
    -5691,
    1512), (5040, 1512, -3909)),
    0, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0454 : BasePool := (.node gPool5p6_pool6Part0452
    gPool5p6_pool6Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0455 : BasePool := (.leaf ⟨((6435, -1248, -36), (-720,
    -3555,
    -5460), (1020, 5364, -3627)),
    0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0456 : BasePool := (.leaf ⟨((-3645, -3240, -4380), (4920,
    -4221, -972), (-2340, -3828, 4779)), 0,
    6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0457 : BasePool := (.node gPool5p6_pool6Part0455
    gPool5p6_pool6Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0458 : BasePool := (.node gPool5p6_pool6Part0454
    gPool5p6_pool6Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0459 : BasePool := (.node gPool5p6_pool6Part0451
    gPool5p6_pool6Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0460 : BasePool := (.leaf ⟨((405, 6516, -588), (-6540, 387,
    -216), (-180, 600,
    6525)), 0, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0461 : BasePool := (.leaf ⟨((-765, -6420, 1080), (2220,
    765,
    6120), (-6120, 1080, 2085)),
    0, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0462 : BasePool := (.node gPool5p6_pool6Part0460
    gPool5p6_pool6Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0463 : BasePool := (.leaf ⟨((-2935, -4570, -3670), (-4930,
    -295, 4310), (-3170, 4690,
    -3305)), 1, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0464 : BasePool := (.leaf ⟨((-1225, -6430, 350), (5450,
    -1225,
    -3430), (3430, -350, 5575)),
    1, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0465 : BasePool := (.node gPool5p6_pool6Part0463
    gPool5p6_pool6Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0466 : BasePool := (.node gPool5p6_pool6Part0462
    gPool5p6_pool6Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0467 : BasePool := (.leaf ⟨((6505, -530, -610), (-170,
    -5735,
    3170), (-790, -3130,
    -5705)), 2, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0468 : BasePool := (.leaf ⟨((1945, -4790, -4030), (-610,
    -4345, 4870), (-6230, -1070,
    -1735)), 2, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0469 : BasePool := (.node gPool5p6_pool6Part0467
    gPool5p6_pool6Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0470 : BasePool := (.leaf ⟨((2345, -5330, 3010), (-3370,
    -3815, -4130), (5110,
    -70, -4105)), 4, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0471 : BasePool := (.leaf ⟨((1415, -2030, 6070), (5770,
    3095,
    -310), (-2770, 5410,
    2455)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0472 : BasePool := (.node gPool5p6_pool6Part0470
    gPool5p6_pool6Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0473 : BasePool := (.node gPool5p6_pool6Part0469
    gPool5p6_pool6Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0474 : BasePool := (.node gPool5p6_pool6Part0466
    gPool5p6_pool6Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0475 : BasePool := (.node gPool5p6_pool6Part0459
    gPool5p6_pool6Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0476 : BasePool := (.leaf ⟨((-3865, 4930, 1930), (-3130,
    -4055, 4090), (4270, 1490, 4745)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0477 : BasePool := (.leaf ⟨((-3645, 2340, 4920), (1884,
    -5013,
    3780), (5112, 3516, 2115)), 0, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0478 : BasePool := (.node gPool5p6_pool6Part0476
    gPool5p6_pool6Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0479 : BasePool := (.leaf ⟨((2667, 756, -5940), (5940,
    -1155,
    2520), (-756, -6408, -1155)), 0, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0480 : BasePool := (.leaf ⟨((981, -3492, -5460), (-5892,
    -2781, 720),
    (-2700, 4800, -3555)), 0, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0481 : BasePool := (.node gPool5p6_pool6Part0479
    gPool5p6_pool6Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0482 : BasePool := (.node gPool5p6_pool6Part0478
    gPool5p6_pool6Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0483 : BasePool := (.leaf ⟨((3645, -3240, -4380), (-3624,
    2493, -4860), (4068, 5124, -405)), 0, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0484 : BasePool := (.leaf ⟨((765, 2220, 6120), (-4716,
    4437,
    -1020), (-4488, -4284, 2115)), 0, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0485 : BasePool := (.node gPool5p6_pool6Part0483
    gPool5p6_pool6Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0486 : BasePool := (.leaf ⟨((-2085, 6120, 1080), (5544,
    1317, 3240), (2808, 1944, -5595)), 0, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0487 : BasePool := (.leaf ⟨((477, 3936, -5220), (5040,
    -3555,
    -2220), (-4164, -3852, -3285)), 0, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0488 : BasePool := (.node gPool5p6_pool6Part0486
    gPool5p6_pool6Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0489 : BasePool := (.node gPool5p6_pool6Part0485
    gPool5p6_pool6Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0490 : BasePool := (.node gPool5p6_pool6Part0482
    gPool5p6_pool6Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0491 : BasePool := (.leaf ⟨((2787, 5580,
    2016), (4716, -3435, 2988), (3600, 180, -5475)), 0, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0492 : BasePool := (.leaf ⟨((3747, -5220, 1296),
    (-3204, -3435, -4572), (4320, 1980, -4515)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0493 : BasePool := (.node gPool5p6_pool6Part0491
    gPool5p6_pool6Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0494 : BasePool := (.leaf ⟨((-5949, 1560,
    2268), (1080, -3645, 5340), (2532, 5220, 3051)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0495 : BasePool := (.leaf ⟨((-4395, 3780, -3060),
    (-1188, 3165, 5616), (4716, 4320, -1437)), 0, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0496 : BasePool := (.node gPool5p6_pool6Part0494
    gPool5p6_pool6Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0497 : BasePool := (.node gPool5p6_pool6Part0493
    gPool5p6_pool6Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0498 : BasePool := (.leaf ⟨((3285,
    -5220, -2220), (-2532, -3645, 4824), (-5076, -1560, -3843)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0499 : BasePool := (.leaf ⟨((4515,
    -2880, -3780), (1008, -4515, 4644), (-4644, -3780, -2667)), 0, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0500 : BasePool := (.node gPool5p6_pool6Part0498
    gPool5p6_pool6Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0501 : BasePool := (.leaf ⟨((1707, -2700, -5724), (5076,
    4125,
    -432), (3780, -4320, 3165)), 0, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0502 : BasePool := (.leaf ⟨((-2493, -1020, 5976), (-1476,
    -6165, -1668), (5880, -1980, 2115)), 0, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0503 : BasePool := (.node gPool5p6_pool6Part0501
    gPool5p6_pool6Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0504 : BasePool := (.node gPool5p6_pool6Part0500
    gPool5p6_pool6Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0505 : BasePool := (.node gPool5p6_pool6Part0497
    gPool5p6_pool6Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0506 : BasePool := (.node gPool5p6_pool6Part0490
    gPool5p6_pool6Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0507 : BasePool := (.node gPool5p6_pool6Part0475
    gPool5p6_pool6Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0508 : BasePool := (.node gPool5p6_pool6Part0444
    gPool5p6_pool6Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0509 : BasePool := (.node gPool5p6_pool6Part0381
    gPool5p6_pool6Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p6_pool6Part0510 : BasePool := (.node gPool5p6_pool6Part0254
    gPool5p6_pool6Part0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool5p6_pool6Part0510

theorem pool6_ok : poolValid 19 23 dirs19 dirs23 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
