/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool5p59 case. -/
noncomputable abbrev gPool5p59_pool59Part0000 : BasePool := (.leaf ⟨((2359, 4862, -3710), (2050,
    -4375, -4430), (-5762, 434, -3095)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0001 : BasePool := (.leaf ⟨((-3143, -5074, 2710), (4274,
    7,
    4970), (-3850, 4150, 3305)), 3, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0002 : BasePool := (.node gPool5p59_pool59Part0000
    gPool5p59_pool59Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0003 : BasePool := (.leaf ⟨((2039, 1402, -6070), (-3110,
    -5305, -2270), (-5398, 3586, -985)), 3, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0004 : BasePool := (.leaf ⟨((-121, -3530, 5522), (-1622,
    -5335, -3446), (6350, -1430, -775)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0005 : BasePool := (.node gPool5p59_pool59Part0003
    gPool5p59_pool59Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0006 : BasePool := (.node gPool5p59_pool59Part0002
    gPool5p59_pool59Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0007 : BasePool := (.leaf ⟨((1975, -1570,
    -6050), (3806, 5335, -142), (4958, -3470, 2519)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0008 : BasePool := (.leaf ⟨((3449, -5570, 218),
    (1982, 1465, 6074), (-5210, -3130, 2455)), 3, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0009 : BasePool := (.node gPool5p59_pool59Part0007
    gPool5p59_pool59Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0010 : BasePool := (.leaf ⟨((1175, 4570, 4550),
    (6406, -295, -1358), (-742, 4690, -4519)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0011 : BasePool := (.leaf ⟨((2233, -3730, 4906), (-5950,
    55, 2750), (-1606, -5390, -3367)), 3, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0012 : BasePool := (.node gPool5p59_pool59Part0010
    gPool5p59_pool59Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0013 : BasePool := (.node gPool5p59_pool59Part0009
    gPool5p59_pool59Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0014 : BasePool := (.node gPool5p59_pool59Part0006
    gPool5p59_pool59Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0015 : BasePool := (.leaf ⟨((-4345,
    -2018, -4474), (-610, 6151, -2182), (4870, -1030, -4265)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0016 : BasePool := (.leaf ⟨((695, 5482,
    -3526), (-790, -3449, -5518), (-6470, 1010, 295)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0017 : BasePool := (.node gPool5p59_pool59Part0015
    gPool5p59_pool59Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0018 : BasePool := (.leaf ⟨((-3625, 1342,
    5294), (2350, 6119, 58), (-4930, 1930, -3865)), 3, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0019 : BasePool := (.leaf ⟨((71, -2522, -6050),
    (4090, 4745, -1930), (5122, -3754, 1625)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0020 : BasePool := (.node gPool5p59_pool59Part0018
    gPool5p59_pool59Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0021 : BasePool := (.node gPool5p59_pool59Part0017
    gPool5p59_pool59Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0022 : BasePool := (.leaf ⟨((5417, 2506,
    2710), (-3494, 5033, 2330), (-1190, -3370, 5495)), 4, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0023 : BasePool := (.leaf ⟨((-233, -4594, 4670),
    (3694, 3767, 3890), (-5410, 2770, 2455)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0024 : BasePool := (.node gPool5p59_pool59Part0022
    gPool5p59_pool59Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0025 : BasePool := (.leaf ⟨((-2473, -5714, 2050),
    (-5986, 1927, -1850), (1010, -2570, -5945)), 4, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0026 : BasePool := (.leaf ⟨((-743, -4774, 4430),
    (-3626, 4007, 3710), (-5410, -2030, -3095)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0027 : BasePool := (.node gPool5p59_pool59Part0025
    gPool5p59_pool59Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0028 : BasePool := (.node gPool5p59_pool59Part0024
    gPool5p59_pool59Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0029 : BasePool := (.node gPool5p59_pool59Part0021
    gPool5p59_pool59Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0030 : BasePool := (.node gPool5p59_pool59Part0014
    gPool5p59_pool59Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0031 : BasePool := (.leaf ⟨((-185, -4270, 4970), (2114,
    -4745, -3998), (6202, 1490, 1511)), 4, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0032 : BasePool := (.leaf ⟨((-3577, 3130, -4514), (-5450,
    -2695, 2450), (-686, 5090, 4073)), 4, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0033 : BasePool := (.node gPool5p59_pool59Part0031
    gPool5p59_pool59Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0034 : BasePool := (.leaf ⟨((3305, -3170, 4690), (5650,
    2183, -2506), (-350, 5306, 3833)), 4, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0035 : BasePool := (.leaf ⟨((4745, -4430, 910), (4270,
    4823,
    1214), (-1490, -286, 6377)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0036 : BasePool := (.node gPool5p59_pool59Part0034
    gPool5p59_pool59Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0037 : BasePool := (.node gPool5p59_pool59Part0033
    gPool5p59_pool59Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0038 : BasePool := (.leaf ⟨((-3625, 1078, -5354), (-4250,
    3479, 3578), (3430, 5450, -1225)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0039 : BasePool := (.leaf ⟨((3815, -746, 5278), (1030,
    -6265, -1630), (5230, 1778, -3529)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0040 : BasePool := (.node gPool5p59_pool59Part0038
    gPool5p59_pool59Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0041 : BasePool := (.leaf ⟨((3305, 2350, -5150), (5630,
    -743, 3274), (590, -6074, -2393)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0042 : BasePool := (.leaf ⟨((-295,
    -3074, 5782), (6530, 295, 490), (-490, 5782, 3049)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0043 : BasePool := (.node gPool5p59_pool59Part0041
    gPool5p59_pool59Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0044 : BasePool := (.node gPool5p59_pool59Part0040
    gPool5p59_pool59Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0045 : BasePool := (.node gPool5p59_pool59Part0037
    gPool5p59_pool59Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0046 : BasePool := (.leaf ⟨((695, 6250, -1850), (-2570,
    -1447, -5854), (-5990, 1346, 2297)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0047 : BasePool := (.leaf ⟨((-215, 1030, 6470), (-530,
    -6455, 1010), (6530, -490, 295)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0048 : BasePool := (.node gPool5p59_pool59Part0046
    gPool5p59_pool59Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0049 : BasePool := (.leaf ⟨((3843, -5076, -1560), (-2220,
    -3285, 5220), (-4824, -2532, -3645)), 0, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0050 : BasePool := (.leaf ⟨((-4087, 2834, -4270), (-2066,
    4087, 4690), (4690, 4270, -1655)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0051 : BasePool := (.node gPool5p59_pool59Part0049
    gPool5p59_pool59Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0052 : BasePool := (.node gPool5p59_pool59Part0048
    gPool5p59_pool59Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0053 : BasePool := (.leaf ⟨((-2585, 5770, -1730), (-1546,
    -2455, -5878), (-5822, -1910, 2329)), 1, 2, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0054 : BasePool := (.leaf ⟨((-5335, 770, -3730), (1966,
    6055, -1562), (3262, -2390, -5159)), 1, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0055 : BasePool := (.node gPool5p59_pool59Part0053
    gPool5p59_pool59Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0056 : BasePool := (.leaf ⟨((455, -4810, -4430), (-1802,
    -4361, 4550), (-6286, 902, -1625)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0057 : BasePool := (.leaf ⟨((2777, 3890, 4486), (530,
    -5095,
    4090), (5914, -1370, -2473)), 2, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0058 : BasePool := (.node gPool5p59_pool59Part0056
    gPool5p59_pool59Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0059 : BasePool := (.node gPool5p59_pool59Part0055
    gPool5p59_pool59Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0060 : BasePool := (.node gPool5p59_pool59Part0052
    gPool5p59_pool59Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0061 : BasePool := (.node gPool5p59_pool59Part0045
    gPool5p59_pool59Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0062 : BasePool := (.node gPool5p59_pool59Part0030
    gPool5p59_pool59Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0063 : BasePool := (.leaf ⟨((679, -1078, 6430), (6490,
    -505,
    -770), (622,
    6446, 1015)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0064 : BasePool := (.leaf ⟨((3767, -3694, -3890), (4594,
    -233, 4670), (-2770, -5410,
    2455)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0065 : BasePool := (.node gPool5p59_pool59Part0063
    gPool5p59_pool59Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0066 : BasePool := (.leaf ⟨((1559, -250, 6362), (4262,
    -4825, -1234), (4730, 4430,
    -985)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0067 : BasePool := (.leaf ⟨((-4345, 3190, -3730), (778,
    -4471, -4730), (-4846, -3578,
    2585)), 3, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0068 : BasePool := (.node gPool5p59_pool59Part0066
    gPool5p59_pool59Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0069 : BasePool := (.node gPool5p59_pool59Part0065
    gPool5p59_pool59Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0070 : BasePool := (.leaf ⟨((4117, -644, -5060), (-3220,
    4715, -3220),
    (3956, 4508, 2645)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0071 : BasePool := (.leaf ⟨((-1895, 3670, -5090), (-5570,
    1465, 3130), (2890,
    5230, 2695)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0072 : BasePool := (.node gPool5p59_pool59Part0070
    gPool5p59_pool59Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0073 : BasePool := (.leaf ⟨((3305, 3170, -4690), (-5650,
    2183, -2506), (350,
    5306, 3833)), 1, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0074 : BasePool := (.leaf ⟨((985, -2830, 5830), (706,
    -5815,
    -2942), (6442, 1070,
    -569)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0075 : BasePool := (.node gPool5p59_pool59Part0073
    gPool5p59_pool59Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0076 : BasePool := (.node gPool5p59_pool59Part0072
    gPool5p59_pool59Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0077 : BasePool := (.node gPool5p59_pool59Part0069
    gPool5p59_pool59Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0078 : BasePool := (.leaf ⟨((4345, -4670, 1510), (4570,
    4585,
    1030), (-1790, 370, 6295)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0079 : BasePool := (.leaf ⟨((-4873, -4150, -1414),
    (-1210,
    3305,
    -5530), (4214, -3850, -3223)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0080 : BasePool := (.node gPool5p59_pool59Part0078
    gPool5p59_pool59Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0081 : BasePool := (.leaf ⟨((4293, -2976, -3960), (4320,
    -315, 4920), (-2424, -5832, 1755)), 0, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0082 : BasePool := (.leaf ⟨((-5417, 394, 3670), (3194,
    3767,
    4310), (-1850, 5350, -3305)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0083 : BasePool := (.node gPool5p59_pool59Part0081
    gPool5p59_pool59Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0084 : BasePool := (.node gPool5p59_pool59Part0080
    gPool5p59_pool59Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0085 : BasePool := (.leaf ⟨((-4087, 4270, 2834),
    (4690, 1655, 4270), (2066, 4690, -4087)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0086 : BasePool := (.leaf ⟨((-3017, -4906, 3130),
    (-5306, 3767, 790), (-2390, -2170, -5705)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0087 : BasePool := (.node gPool5p59_pool59Part0085
    gPool5p59_pool59Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0088 : BasePool := (.leaf ⟨((4985, 1030, 4130),
    (4030, 905, -5090), (-1370, 6410, 55)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0089 : BasePool := (.leaf ⟨((-405, 2004, 6228), (-1260,
    -6147, 1896), (6420, -1080, 765)), 0, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0090 : BasePool := (.node gPool5p59_pool59Part0088
    gPool5p59_pool59Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0091 : BasePool := (.node gPool5p59_pool59Part0087
    gPool5p59_pool59Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0092 : BasePool := (.node gPool5p59_pool59Part0084
    gPool5p59_pool59Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0093 : BasePool := (.node gPool5p59_pool59Part0077
    gPool5p59_pool59Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0094 : BasePool := (.leaf ⟨((-2935, 1030, -5770), (1630,
    -6055, -1910), (-5630, -2290, 2455)), 3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0095 : BasePool := (.leaf ⟨((1975, 70, 6250), (-2374,
    -6055,
    818), (5782, -2510, -1799)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0096 : BasePool := (.node gPool5p59_pool59Part0094
    gPool5p59_pool59Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0097 : BasePool := (.leaf ⟨((2759, -4270, -4138), (5362,
    -185, 3766), (-2570, -4970, 3415)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0098 : BasePool := (.leaf ⟨((-6025, -1570, -2050),
    (-1906,
    6215, 842), (1742, 1370, -6169)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0099 : BasePool := (.node gPool5p59_pool59Part0097
    gPool5p59_pool59Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0100 : BasePool := (.node gPool5p59_pool59Part0096
    gPool5p59_pool59Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0101 : BasePool := (.leaf ⟨((-3689, -2510, -4802), (-302,
    -5705, 3214), (-5410, 2030, 3095)), 1, 2, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0102 : BasePool := (.leaf ⟨((-5495, 238, -3566), (-3410,
    1609, 5362), (1070, 6350, -1225)), 1, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0103 : BasePool := (.node gPool5p59_pool59Part0101
    gPool5p59_pool59Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0104 : BasePool := (.leaf ⟨((4055, -4150, 3050), (-3130,
    1097, 5654), (-4090, -4954, -1303)), 1, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0105 : BasePool := (.leaf ⟨((-1945, 1622, -6046), (5210,
    3929, -622), (3470, -4990, -2455)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0106 : BasePool := (.node gPool5p59_pool59Part0104
    gPool5p59_pool59Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0107 : BasePool := (.node gPool5p59_pool59Part0103
    gPool5p59_pool59Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0108 : BasePool := (.node gPool5p59_pool59Part0100
    gPool5p59_pool59Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0109 : BasePool := (.leaf ⟨((-5945, 2662, 734), (2710,
    5959,
    338), (-530, 610, -6505)), 2,
    6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0110 : BasePool := (.leaf ⟨((695, 1850, 6250), (5990,
    2297,
    -1346), (-2570, 5854, -1447)), 2, 6, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0111 : BasePool := (.node gPool5p59_pool59Part0109
    gPool5p59_pool59Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0112 : BasePool := (.leaf ⟨((4937, -134, 4310), (-1366,
    -6263, 1370), (4090, -1930, -4745)), 3, 1, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0113 : BasePool := (.leaf ⟨((-2087, -5530, 2834), (-4810,
    -455, -4430), (3934, -3490, -3913)), 4, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0114 : BasePool := (.node gPool5p59_pool59Part0112
    gPool5p59_pool59Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0115 : BasePool := (.node gPool5p59_pool59Part0111
    gPool5p59_pool59Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0116 : BasePool := (.leaf ⟨((425, 1570, -6350), (2206,
    -6025, -1342), (-6158, -2050, -919)), 4, 2,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0117 : BasePool := (.leaf ⟨((1897, -3430, -5254), (-3590,
    -5095, 2030), (-5146, 2290, -3353)), 4, 2, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0118 : BasePool := (.node gPool5p59_pool59Part0116
    gPool5p59_pool59Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0119 : BasePool := (.leaf ⟨((1945, -4618, 4226), (-4790,
    1751, 4118), (-4030, -4310, -2855)), 4, 5,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0120 : BasePool := (.leaf ⟨((-1625, -2086, -5998), (-70,
    -6185, 2170), (-6350, 602, 1511)), 4, 5, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0121 : BasePool := (.node gPool5p59_pool59Part0119
    gPool5p59_pool59Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0122 : BasePool := (.node gPool5p59_pool59Part0118
    gPool5p59_pool59Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0123 : BasePool := (.node gPool5p59_pool59Part0115
    gPool5p59_pool59Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0124 : BasePool := (.node gPool5p59_pool59Part0108
    gPool5p59_pool59Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0125 : BasePool := (.node gPool5p59_pool59Part0093
    gPool5p59_pool59Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0126 : BasePool := (.node gPool5p59_pool59Part0062
    gPool5p59_pool59Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0127 : BasePool := (.leaf ⟨((-1735, 4342, 4594), (-4870,
    2119, -3842), (-4030, -4430, 2665)), 4, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0128 : BasePool := (.leaf ⟨((-4715, -644, -4508), (-3220,
    -4117, 3956), (-3220, 5060, 2645)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0129 : BasePool := (.node gPool5p59_pool59Part0127
    gPool5p59_pool59Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0130 : BasePool := (.leaf ⟨((2345, -3370, 5110), (790,
    5593, 3326), (-6070, -574, 2407)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0131 : BasePool := (.leaf ⟨((-5353, 470, -3754), (-1930,
    5255,
    3410), (3254, 3890, -4153)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0132 : BasePool := (.node gPool5p59_pool59Part0130
    gPool5p59_pool59Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0133 : BasePool := (.node gPool5p59_pool59Part0129
    gPool5p59_pool59Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0134 : BasePool := (.leaf ⟨((6295, 1030, 1510), (1654,
    -905, -6278), (-778, 6410, -1129)), 1, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0135 : BasePool := (.leaf ⟨((4135, -2662, 4334), (4730,
    -41,
    -4538), (1870, 5990, 1895)), 4, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0136 : BasePool := (.node gPool5p59_pool59Part0134
    gPool5p59_pool59Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0137 : BasePool := (.leaf ⟨((5465, 3394, 1258), (2770,
    -2455,
    -5410), (-2330, 5042, -3481)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0138 : BasePool := (.leaf ⟨((2645, -5612, 2116), (-5980,
    -2645,
    460), (460, -2116, -6187)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0139 : BasePool := (.node gPool5p59_pool59Part0137
    gPool5p59_pool59Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0140 : BasePool := (.node gPool5p59_pool59Part0136
    gPool5p59_pool59Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0141 : BasePool := (.node gPool5p59_pool59Part0133
    gPool5p59_pool59Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0142 : BasePool := (.leaf ⟨((2345, 6110, -370),
    (-790, 695, 6470), (6070, -2270, 985)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0143 : BasePool := (.leaf ⟨((-5445, 2640, -2520), (3600,
    3141, -4488), (-600, -5112, -4059)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0144 : BasePool := (.node gPool5p59_pool59Part0142
    gPool5p59_pool59Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0145 : BasePool := (.leaf ⟨((2743, 1630, -5726),
    (2450, -6055, -550), (-5426, -1910, -3143)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0146 : BasePool := (.leaf ⟨((-4601, 1510, -4418),
    (2582, -4345, -4174), (-3890, -4670, 2455)), 1, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0147 : BasePool := (.node gPool5p59_pool59Part0145
    gPool5p59_pool59Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0148 : BasePool := (.node gPool5p59_pool59Part0144
    gPool5p59_pool59Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0149 : BasePool := (.leaf ⟨((-1063,
    6410, 866), (-170, -905, 6490), (6466, 1030, 313)), 1, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0150 : BasePool := (.leaf ⟨((-1897, -6250,
    -554), (6230, -1945, 610), (-746, -350, 6503)), 2, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0151 : BasePool := (.node gPool5p59_pool59Part0149
    gPool5p59_pool59Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0152 : BasePool := (.leaf ⟨((2441, -1210,
    5962), (1738, 6295, 566), (-5830, 1370, 2665)), 2, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0153 : BasePool := (.leaf ⟨((-1897, 6250, 554),
    (-6230, -1945, 610), (746, -350, 6503)), 3, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0154 : BasePool := (.node gPool5p59_pool59Part0152
    gPool5p59_pool59Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0155 : BasePool := (.node gPool5p59_pool59Part0151
    gPool5p59_pool59Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0156 : BasePool := (.node gPool5p59_pool59Part0148
    gPool5p59_pool59Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0157 : BasePool := (.node gPool5p59_pool59Part0141
    gPool5p59_pool59Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0158 : BasePool := (.leaf ⟨((-6055, 550, 2450), (1910,
    -3143, 5426), (1630, 5726, 2743)), 3, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0159 : BasePool := (.leaf ⟨((3305,
    -3170, -4690), (5650, 2183, 2506), (350, -5306, 3833)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0160 : BasePool := (.node gPool5p59_pool59Part0158
    gPool5p59_pool59Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0161 : BasePool := (.leaf ⟨((3815,
    4858, -2194), (1030, -3319, -5558), (-5230, 2890, -2695)), 3, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0162 : BasePool := (.leaf ⟨((55, 2750,
    5950), (5390, 3367, -1606), (-3730, 4906, -2233)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0163 : BasePool := (.node gPool5p59_pool59Part0161
    gPool5p59_pool59Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0164 : BasePool := (.node gPool5p59_pool59Part0160
    gPool5p59_pool59Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0165 : BasePool := (.leaf ⟨((4583, 1630, -4394), (-4670,
    2105, -4090), (394, 5990, 2633)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0166 : BasePool := (.leaf ⟨((-3689,
    2510, 4802), (302, -5705, 3214), (5410, 2030, 3095)), 4, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0167 : BasePool := (.node gPool5p59_pool59Part0165
    gPool5p59_pool59Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0168 : BasePool := (.leaf ⟨((2809,
    -2290, 5462), (-5762, -2455, 1934), (1370, -5630, -3065)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0169 : BasePool := (.leaf ⟨((3095,
    -4870, 3110), (5626, 1735, -2882), (1318, 4030, 4999)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0170 : BasePool := (.node gPool5p59_pool59Part0168
    gPool5p59_pool59Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0171 : BasePool := (.node gPool5p59_pool59Part0167
    gPool5p59_pool59Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0172 : BasePool := (.node gPool5p59_pool59Part0164
    gPool5p59_pool59Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0173 : BasePool := (.leaf ⟨((-2105, 4090, -4670), (-5990,
    -2633, 394), (-1630, 4394, 4583)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0174 : BasePool := (.leaf ⟨((1655, -4270, 4690), (-4690,
    -4087, -2066), (4270, -2834, -4087)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0175 : BasePool := (.node gPool5p59_pool59Part0173
    gPool5p59_pool59Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0176 : BasePool := (.leaf ⟨((-3577, -3130, 4514), (5450,
    -2695, 2450), (686, 5090, 4073)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0177 : BasePool := (.leaf ⟨((-3655, -4730, 2690), (5210,
    -3977, 86), (1570, 2186, 5977)), 3, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0178 : BasePool := (.node gPool5p59_pool59Part0176
    gPool5p59_pool59Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0179 : BasePool := (.node gPool5p59_pool59Part0175
    gPool5p59_pool59Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0180 : BasePool := (.leaf ⟨((-1063, -6410, -866), (170,
    -905, 6490), (-6466, 1030, 313)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0181 : BasePool := (.leaf ⟨((387, 216, 6540), (600,
    -6525,
    180), (6516, 588, -405)), 0, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0182 : BasePool := (.node gPool5p59_pool59Part0180
    gPool5p59_pool59Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0183 : BasePool := (.leaf ⟨((405, 180, -6540), (-588,
    -6525,
    -216), (-6516, 600, -387)), 0, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0184 : BasePool := (.leaf ⟨((1899,
    2868, -5580), (-5868, -1251, -2640), (-2220, 5760, 2205)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0185 : BasePool := (.node gPool5p59_pool59Part0183
    gPool5p59_pool59Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0186 : BasePool := (.node gPool5p59_pool59Part0182
    gPool5p59_pool59Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0187 : BasePool := (.node gPool5p59_pool59Part0179
    gPool5p59_pool59Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0188 : BasePool := (.node gPool5p59_pool59Part0172
    gPool5p59_pool59Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0189 : BasePool := (.node gPool5p59_pool59Part0157
    gPool5p59_pool59Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0190 : BasePool := (.leaf ⟨((-695, -790, 6470), (6110,
    -2345, 370), (2270, 6070, 985)), 4,
    0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0191 : BasePool := (.leaf ⟨((4125, -5076, 432), (2700,
    1707,
    -5724), (4320, 3780, 3165)), 0, 5, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0192 : BasePool := (.node gPool5p59_pool59Part0190
    gPool5p59_pool59Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0193 : BasePool := (.leaf ⟨((-6215, -1370, 1570), (-842,
    6169, 2050), (-1906, 1742, -6025)), 1, 1,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0194 : BasePool := (.leaf ⟨((4151, -3682, -3490), (-4670,
    -4535, -770), (-1982, 2974, -5495)), 1, 1, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0195 : BasePool := (.node gPool5p59_pool59Part0193
    gPool5p59_pool59Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0196 : BasePool := (.node gPool5p59_pool59Part0192
    gPool5p59_pool59Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0197 : BasePool := (.leaf ⟨((-569, -4250, -4958), (6358,
    775, -1394), (1490, -4930, 4055)),
    1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0198 : BasePool := (.leaf ⟨((6439, 250, -1202), (698,
    -6025,
    2486), (-1010, -2570, -5945)), 1, 3,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0199 : BasePool := (.node gPool5p59_pool59Part0197
    gPool5p59_pool59Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0200 : BasePool := (.leaf ⟨((1927, -4286, 4570), (4814,
    4073, 1790), (-4010, 2830, 4345)), 1, 4,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0201 : BasePool := (.leaf ⟨((-3929, 622, -5210), (-4990,
    -2455, 3470), (-1622, 6046, 1945)), 1, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0202 : BasePool := (.node gPool5p59_pool59Part0200
    gPool5p59_pool59Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0203 : BasePool := (.node gPool5p59_pool59Part0199
    gPool5p59_pool59Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0204 : BasePool := (.node gPool5p59_pool59Part0196
    gPool5p59_pool59Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0205 : BasePool := (.leaf ⟨((3577, -686, -5450), (4514,
    4073, 2450), (3130, -5090,
    2695)), 1, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0206 : BasePool := (.leaf ⟨((-5575, 1778, 2954), (-350,
    -5879, 2878), (3430, 2290, 5095)),
    1, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0207 : BasePool := (.node gPool5p59_pool59Part0205
    gPool5p59_pool59Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0208 : BasePool := (.leaf ⟨((3305, -5326, -1918), (-1730,
    -3065, 5530), (-5390, -2282,
    -2951)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0209 : BasePool := (.leaf ⟨((-4375, 4862, 434), (2050,
    2359,
    -5762), (-4430, -3710,
    -3095)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0210 : BasePool := (.node gPool5p59_pool59Part0208
    gPool5p59_pool59Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0211 : BasePool := (.node gPool5p59_pool59Part0207
    gPool5p59_pool59Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0212 : BasePool := (.leaf ⟨((-5305, 3110, 2270), (-3050,
    -5753, 754),
    (2350, -446, 6103)), 1, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0213 : BasePool := (.leaf ⟨((3481, 1258, -5410), (-2330,
    -5465, -2770),
    (-5042, 3394, -2455)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0214 : BasePool := (.node gPool5p59_pool59Part0212
    gPool5p59_pool59Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0215 : BasePool := (.leaf ⟨((1367, -2794, 5770), (-5606,
    -3383,
    -310), (3110, -4870, -3095)), 2, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0216 : BasePool := (.leaf ⟨((233, -106, 6550), (-6406,
    1367,
    250),
    (-1370, -6410, -55)), 2, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0217 : BasePool := (.node gPool5p59_pool59Part0215
    gPool5p59_pool59Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0218 : BasePool := (.node gPool5p59_pool59Part0214
    gPool5p59_pool59Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0219 : BasePool := (.node gPool5p59_pool59Part0211
    gPool5p59_pool59Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0220 : BasePool := (.node gPool5p59_pool59Part0204
    gPool5p59_pool59Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0221 : BasePool := (.leaf ⟨((-2455, -4990,
    -3470), (622, -3929, 5210), (-6046, 1622, 1945)), 2, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0222 : BasePool := (.leaf ⟨((-4151, -2918,
    -4150), (4970, -3415, -2570), (-1018, -4774, 4375)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0223 : BasePool := (.node gPool5p59_pool59Part0221
    gPool5p59_pool59Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0224 : BasePool := (.leaf ⟨((4999,
    -1118, -4090), (-1010, -6455, 530), (-4118, 226, -5095)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0225 : BasePool := (.leaf ⟨((-569,
    -5042, -4150), (-6050, 1975, -1570), (2458, 3694, -4825)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0226 : BasePool := (.node gPool5p59_pool59Part0224
    gPool5p59_pool59Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0227 : BasePool := (.node gPool5p59_pool59Part0223
    gPool5p59_pool59Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0228 : BasePool := (.leaf ⟨((2281, 658, 6110), (-6110,
    -455,
    2330), (658, -6506, 455)), 2, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0229 : BasePool := (.leaf ⟨((1177, -1310, 6314), (5950,
    2695, -550), (-2486, 5830, 1673)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0230 : BasePool := (.node gPool5p59_pool59Part0228
    gPool5p59_pool59Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0231 : BasePool := (.leaf ⟨((-185, -2030, 6230), (434,
    6215,
    2038), (-6538, 470, -41)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0232 : BasePool := (.leaf ⟨((-2519,
    5110, 3242), (-2458, 2345, -5606), (-5530, -3370, 1015)), 2, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0233 : BasePool := (.node gPool5p59_pool59Part0231
    gPool5p59_pool59Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0234 : BasePool := (.node gPool5p59_pool59Part0230
    gPool5p59_pool59Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0235 : BasePool := (.node gPool5p59_pool59Part0227
    gPool5p59_pool59Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0236 : BasePool := (.leaf ⟨((1015, -770, -6430), (2402,
    6089, -350), (6014, -2302, 1225)), 2, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0237 : BasePool := (.leaf ⟨((-1513, -1366, -6230),
    (-6266,
    1513, 1190), (1190, 6230, -1655)), 2, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0238 : BasePool := (.node gPool5p59_pool59Part0236
    gPool5p59_pool59Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0239 : BasePool := (.leaf ⟨((3815, -3370, -4130), (3142,
    -2681, 5090), (-4306, -4942, 55)), 2, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0240 : BasePool := (.leaf ⟨((-295, -490, -6530), (-5782,
    -3049, 490), (-3074, 5782, -295)), 2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0241 : BasePool := (.node gPool5p59_pool59Part0239
    gPool5p59_pool59Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0242 : BasePool := (.node gPool5p59_pool59Part0238
    gPool5p59_pool59Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0243 : BasePool := (.leaf ⟨((985, -4178, -4954), (2270,
    -4471, 4222), (-6070, -2350, 775)), 2, 5,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0244 : BasePool := (.leaf ⟨((4345, -2582, -4174), (-1510,
    4601, -4418), (4670, 3890, 2455)), 2, 6, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0245 : BasePool := (.node gPool5p59_pool59Part0243
    gPool5p59_pool59Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0246 : BasePool := (.leaf ⟨((905, 5090, 4030), (-4670,
    3337,
    -3166), (-4510, -2434, 4087)), 2, 6,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0247 : BasePool := (.leaf ⟨((6169, 1370, -1742), (842,
    -6215, -1906), (-2050, 1570, -6025)), 3, 3, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0248 : BasePool := (.node gPool5p59_pool59Part0246
    gPool5p59_pool59Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0249 : BasePool := (.node gPool5p59_pool59Part0245
    gPool5p59_pool59Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0250 : BasePool := (.node gPool5p59_pool59Part0242
    gPool5p59_pool59Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0251 : BasePool := (.node gPool5p59_pool59Part0235
    gPool5p59_pool59Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0252 : BasePool := (.node gPool5p59_pool59Part0220
    gPool5p59_pool59Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0253 : BasePool := (.node gPool5p59_pool59Part0189
    gPool5p59_pool59Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0254 : BasePool := (.node gPool5p59_pool59Part0126
    gPool5p59_pool59Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0255 : BasePool := (.leaf ⟨((-1433, -5350, -3506),
    (-4730, 3305, -3110), (4306, 1850, -4583)), 3, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0256 : BasePool := (.leaf ⟨((6343, -1510, -674), (1370,
    6295, -1210), (926, 1030, 6407)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0257 : BasePool := (.node gPool5p59_pool59Part0255
    gPool5p59_pool59Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0258 : BasePool := (.leaf ⟨((2569, 4550, 3958), (-5942,
    1175, 2506), (1030, -4570, 4585)), 3, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0259 : BasePool := (.leaf ⟨((5063, 1966, -3670), (-4034,
    887,
    -5090), (-1030, 6190, 1895)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0260 : BasePool := (.node gPool5p59_pool59Part0258
    gPool5p59_pool59Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0261 : BasePool := (.node gPool5p59_pool59Part0257
    gPool5p59_pool59Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0262 : BasePool := (.leaf ⟨((2297, -1346, 5990),
    (-5854, 1447, 2570), (-1850, -6250, -695)), 3, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0263 : BasePool := (.leaf ⟨((1063, -6034, -2330),
    (1666, 2537, -5810), (6250, 350, 1945)), 3, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0264 : BasePool := (.node gPool5p59_pool59Part0262
    gPool5p59_pool59Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0265 : BasePool := (.leaf ⟨((-4105, 1498, 4886),
    (-5110, -1289, -3898), (70, -6250, 1975)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0266 : BasePool := (.leaf ⟨((2665, 3842, 4594), (-4430,
    -2119, 4342), (4030, -4870, 1735)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0267 : BasePool := (.node gPool5p59_pool59Part0265
    gPool5p59_pool59Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0268 : BasePool := (.node gPool5p59_pool59Part0264
    gPool5p59_pool59Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0269 : BasePool := (.node gPool5p59_pool59Part0261
    gPool5p59_pool59Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0270 : BasePool := (.leaf ⟨((2935,
    -4570, -3670), (-422, 3929, -5230), (5846, 2578, 1465)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0271 : BasePool := (.leaf ⟨((-295, -1010,
    -6470), (-5518, -3449, 790), (-3526, 5482, -695)), 4, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0272 : BasePool := (.node gPool5p59_pool59Part0270
    gPool5p59_pool59Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0273 : BasePool := (.leaf ⟨((-4249, 118,
    4990), (-2390, 5705, -2170), (-4382, -3226, -3655)), 4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0274 : BasePool := (.leaf ⟨((-2633, -394,
    5990), (-4394, 4583, -1630), (-4090, -4670, -2105)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0275 : BasePool := (.node gPool5p59_pool59Part0273
    gPool5p59_pool59Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0276 : BasePool := (.node gPool5p59_pool59Part0272
    gPool5p59_pool59Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0277 : BasePool := (.leaf ⟨((-5207, 3974, -250), (-3526,
    -4793, -2750), (-1850, -2050, 5945)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0278 : BasePool := (.leaf ⟨((-1465, 5230, 3670), (-2578,
    -3929, 4570), (5846, -422, 2935)), 4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0279 : BasePool := (.node gPool5p59_pool59Part0277
    gPool5p59_pool59Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0280 : BasePool := (.leaf ⟨((-4585, 370, -4670), (3038,
    5209, -2570), (3566, -3962, -3815)), 4, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0281 : BasePool := (.leaf ⟨((-569, -3058, -5770), (-6530,
    215, 530), (-58, 5794, -3065)), 4, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0282 : BasePool := (.node gPool5p59_pool59Part0280
    gPool5p59_pool59Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0283 : BasePool := (.node gPool5p59_pool59Part0279
    gPool5p59_pool59Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0284 : BasePool := (.node gPool5p59_pool59Part0276
    gPool5p59_pool59Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0285 : BasePool := (.node gPool5p59_pool59Part0269
    gPool5p59_pool59Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0286 : BasePool := (.leaf ⟨((-4345, 610, 4870), (2018,
    6151,
    1030), (-4474, 2182, -4265)),
    4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0287 : BasePool := (.leaf ⟨((1735, 302, 6314), (-1070,
    -6439, 602), (6230, -1190, -1655)), 4, 6, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0288 : BasePool := (.node gPool5p59_pool59Part0286
    gPool5p59_pool59Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0289 : BasePool := (.leaf ⟨((-5305, 3586, 1402), (-2270,
    -985, -6070), (-3110, -5398, 2039)), 4, 6,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0290 : BasePool := (.leaf ⟨((-55, 3730, -5390), (-5950,
    2233, 1606), (2750, 4906, 3367)), 4, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0291 : BasePool := (.node gPool5p59_pool59Part0289
    gPool5p59_pool59Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0292 : BasePool := (.node gPool5p59_pool59Part0288
    gPool5p59_pool59Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0293 : BasePool := (.leaf ⟨((-1225, 6418, 526), (-350,
    -601,
    6518), (6430, 1190, 455)), 4, 6, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0294 : BasePool := (.leaf ⟨((-3305, 5062, -2534), (-2710,
    -3991, -4438), (-4970, -1190, 4105)), 1, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0295 : BasePool := (.node gPool5p59_pool59Part0293
    gPool5p59_pool59Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0296 : BasePool := (.leaf ⟨((215, 5794, 3058), (-530,
    3065,
    -5770), (-6530, -58, 569)), 4, 6, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0297 : BasePool := (.leaf ⟨((-2935, -5630, 1630), (5770,
    -2455, 1910), (-1030, 2290, 6055)), 4, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0298 : BasePool := (.node gPool5p59_pool59Part0296
    gPool5p59_pool59Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0299 : BasePool := (.node gPool5p59_pool59Part0295
    gPool5p59_pool59Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0300 : BasePool := (.node gPool5p59_pool59Part0292
    gPool5p59_pool59Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0301 : BasePool := (.leaf ⟨((5545, -770, -3410), (1694,
    6185, 1358), (3058, -2030,
    5431)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0302 : BasePool := (.leaf ⟨((3463, -4790, -2834), (-5350,
    -1945, -3250), (1534, 4030,
    -4937)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0303 : BasePool := (.node gPool5p59_pool59Part0301
    gPool5p59_pool59Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0304 : BasePool := (.leaf ⟨((-3001, 818, -5770), (3470,
    5465, -1030), (4682,
    -3526, -2935)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0305 : BasePool := (.leaf ⟨((1447, -1346, 6250), (-5854,
    2297, 1850), (-2570, -5990,
    -695)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0306 : BasePool := (.node gPool5p59_pool59Part0304
    gPool5p59_pool59Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0307 : BasePool := (.node gPool5p59_pool59Part0303
    gPool5p59_pool59Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0308 : BasePool := (.leaf ⟨((-4823, 286, 4430), (-1214,
    -6377, -910),
    (4270, -1490, 4745)), 2, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0309 : BasePool := (.leaf ⟨((2711, -4402, 4030), (-4030,
    -4615, -2330),
    (4402, -1514, -4615)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0310 : BasePool := (.node gPool5p59_pool59Part0308
    gPool5p59_pool59Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0311 : BasePool := (.leaf ⟨((-2473, 1370, 5914), (4090,
    5095, 530),
    (-4486, 3890, -2777)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0312 : BasePool := (.leaf ⟨((-6185, 70, -2170), (2086,
    -1625, -5998), (-602,
    -6350, 1511)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0313 : BasePool := (.node gPool5p59_pool59Part0311
    gPool5p59_pool59Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0314 : BasePool := (.node gPool5p59_pool59Part0310
    gPool5p59_pool59Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0315 : BasePool := (.node gPool5p59_pool59Part0307
    gPool5p59_pool59Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0316 : BasePool := (.node gPool5p59_pool59Part0300
    gPool5p59_pool59Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0317 : BasePool := (.node gPool5p59_pool59Part0285
    gPool5p59_pool59Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0318 : BasePool := (.leaf ⟨((-1895, -4030,
    4810), (-5746, -905, -3022), (2522, -5090, -3271)), 3, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0319 : BasePool := (.leaf ⟨((889, -2902,
    -5810), (2710, 5495, -2330), (5902, -2086, 1945)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0320 : BasePool := (.node gPool5p59_pool59Part0318
    gPool5p59_pool59Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0321 : BasePool := (.leaf ⟨((1465, 5570,
    -3130), (1982, -3449, -5210), (-6074, 218, -2455)), 4, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0322 : BasePool := (.leaf ⟨((4087, 2066,
    -4690), (2834, 4087, 4270), (4270, -4690, 1655)), 4, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0323 : BasePool := (.node gPool5p59_pool59Part0321
    gPool5p59_pool59Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0324 : BasePool := (.node gPool5p59_pool59Part0320
    gPool5p59_pool59Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0325 : BasePool := (.leaf ⟨((1625, -3050, -5570), (6298,
    1511, 1010), (814, -5602, 3305)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0326 : BasePool := (.leaf ⟨((4151,
    -2918, 4150), (4970, 3415, -2570), (-1018, 4774, 4375)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0327 : BasePool := (.node gPool5p59_pool59Part0325
    gPool5p59_pool59Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0328 : BasePool := (.leaf ⟨((1975,
    4958, 3806), (6050, -2519, 142), (1570, 3470, -5335)), 4, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0329 : BasePool := (.leaf ⟨((-1415, 2954,
    5678), (6070, -1225, 2150), (2030, 5722, -2471)), 4, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0330 : BasePool := (.node gPool5p59_pool59Part0328
    gPool5p59_pool59Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0331 : BasePool := (.node gPool5p59_pool59Part0327
    gPool5p59_pool59Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0332 : BasePool := (.node gPool5p59_pool59Part0324
    gPool5p59_pool59Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0333 : BasePool := (.leaf ⟨((1289, -1498, -6250), (-5110,
    -4105, -70), (-3898, 4886, -1975)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0334 : BasePool := (.leaf ⟨((-1225, 350, -6430), (2302,
    -6089, -770), (-6014, -2402, 1015)), 1, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0335 : BasePool := (.node gPool5p59_pool59Part0333
    gPool5p59_pool59Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0336 : BasePool := (.leaf ⟨((-3479, -3578, -4250), (5450,
    -1225, -3430), (1078, -5354, 3625)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0337 : BasePool := (.leaf ⟨((2743, -5426, 2450), (-5726,
    -3143, -550), (1630, -1910, -6055)), 2, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0338 : BasePool := (.node gPool5p59_pool59Part0336
    gPool5p59_pool59Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0339 : BasePool := (.node gPool5p59_pool59Part0335
    gPool5p59_pool59Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0340 : BasePool := (.leaf ⟨((-5945, -2350, -1450), (-530,
    -2407, 6074), (-2710, 5626, 1993)), 4, 5,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0341 : BasePool := (.leaf ⟨((6503, 746, 350), (-554,
    1897,
    6250), (610, -6230, 1945)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0342 : BasePool := (.node gPool5p59_pool59Part0340
    gPool5p59_pool59Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0343 : BasePool := (.leaf ⟨((4999, 4118, -1010), (-4090,
    5095, 530), (1118, 226, 6455)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0344 : BasePool := (.leaf ⟨((6055, -550, 2450), (-1030,
    -6377, 1114), (2290, -1414, -5977)), 4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0345 : BasePool := (.node gPool5p59_pool59Part0343
    gPool5p59_pool59Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0346 : BasePool := (.node gPool5p59_pool59Part0342
    gPool5p59_pool59Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0347 : BasePool := (.node gPool5p59_pool59Part0339
    gPool5p59_pool59Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0348 : BasePool := (.node gPool5p59_pool59Part0332
    gPool5p59_pool59Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0349 : BasePool := (.leaf ⟨((-55, -250, -6550), (6410,
    1367,
    -106), (1370, -6406,
    233)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0350 : BasePool := (.leaf ⟨((-6295, -1370, 1210), (1510,
    -6343, 674), (1030, 926, 6407)), 4,
    6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0351 : BasePool := (.node gPool5p59_pool59Part0349
    gPool5p59_pool59Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0352 : BasePool := (.leaf ⟨((3095, 2030, 5410), (3710,
    4007,
    -3626), (-4430, 4774, 743)), 2,
    6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0353 : BasePool := (.leaf ⟨((-2935, -2042, 5494), (-3670,
    5431, 58), (-4570, -3050, -3575)), 4, 5, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0354 : BasePool := (.node gPool5p59_pool59Part0352
    gPool5p59_pool59Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0355 : BasePool := (.node gPool5p59_pool59Part0351
    gPool5p59_pool59Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0356 : BasePool := (.leaf ⟨((-1625, -4550, -4430), (5570,
    1175, -3250), (3050, -4570, 3575)),
    1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0357 : BasePool := (.leaf ⟨((4437, 4284, -2220), (1020,
    2115, 6120), (4716, -4488, 765)), 0, 4, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0358 : BasePool := (.node gPool5p59_pool59Part0356
    gPool5p59_pool59Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0359 : BasePool := (.leaf ⟨((3065, 3038, 4934), (-4670,
    -2009, 4138), (3430, -5450, 1225)), 1, 5, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0360 : BasePool := (.leaf ⟨((5495, 1070, 3410), (770,
    5753,
    -3046), (-3490, 2954, 4697)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0361 : BasePool := (.node gPool5p59_pool59Part0359
    gPool5p59_pool59Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0362 : BasePool := (.node gPool5p59_pool59Part0358
    gPool5p59_pool59Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0363 : BasePool := (.node gPool5p59_pool59Part0355
    gPool5p59_pool59Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0364 : BasePool := (.leaf ⟨((-6295, 590, 1730), (-370,
    -6487, 866), (1790, 734, 6263)), 1,
    6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0365 : BasePool := (.leaf ⟨((-3929, 622, 5210), (-4990,
    -2455, -3470), (1622, -6046, 1945)), 2, 4, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0366 : BasePool := (.node gPool5p59_pool59Part0364
    gPool5p59_pool59Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0367 : BasePool := (.leaf ⟨((3223, -4214, -3850), (1414,
    4873, -4150), (5530, 1210, 3305)), 2, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0368 : BasePool := (.leaf ⟨((985, -370, 6470), (-5458,
    3481,
    1030), (-3494, -5542, 215)), 4, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0369 : BasePool := (.node gPool5p59_pool59Part0367
    gPool5p59_pool59Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0370 : BasePool := (.node gPool5p59_pool59Part0366
    gPool5p59_pool59Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0371 : BasePool := (.leaf ⟨((775, -4222, -4954), (-2350,
    4471, -4178), (6070, 2270, -985)), 4, 6,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0372 : BasePool := (.leaf ⟨((-55, 5950, -2750), (4130,
    2167,
    4606), (5090, -1694, -3767)), 4, 5, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0373 : BasePool := (.node gPool5p59_pool59Part0371
    gPool5p59_pool59Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0374 : BasePool := (.leaf ⟨((-3781, 608, -5320), (-3040,
    -5605, 1520), (-4408, 3344, 3515)), 1, 4,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0375 : BasePool := (.leaf ⟨((-4745, -1490, 4270), (-4090,
    4055, -3130), (-1930, -4930, -3865)), 1, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0376 : BasePool := (.node gPool5p59_pool59Part0374
    gPool5p59_pool59Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0377 : BasePool := (.node gPool5p59_pool59Part0373
    gPool5p59_pool59Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0378 : BasePool := (.node gPool5p59_pool59Part0370
    gPool5p59_pool59Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0379 : BasePool := (.node gPool5p59_pool59Part0363
    gPool5p59_pool59Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0380 : BasePool := (.node gPool5p59_pool59Part0348
    gPool5p59_pool59Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0381 : BasePool := (.node gPool5p59_pool59Part0317
    gPool5p59_pool59Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0382 : BasePool := (.leaf ⟨((-4105, -4970, 1190), (-2030,
    185, -6230), (4690, -4270, -1655)), 3, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0383 : BasePool := (.leaf ⟨((-4059, -4488, 2520), (-5112,
    3141, -2640), (600, -3600, -5445)), 0, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0384 : BasePool := (.node gPool5p59_pool59Part0382
    gPool5p59_pool59Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0385 : BasePool := (.leaf ⟨((-405, -2844, 5892), (5340,
    3267, 1944), (-3780, 4920, 2115)), 0, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0386 : BasePool := (.leaf ⟨((-185, 4270, -4970), (-2114,
    -4745,
    -3998), (-6202, 1490, 1511)), 1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0387 : BasePool := (.node gPool5p59_pool59Part0385
    gPool5p59_pool59Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0388 : BasePool := (.node gPool5p59_pool59Part0384
    gPool5p59_pool59Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0389 : BasePool := (.leaf ⟨((5417, -2506, -2710),
    (3494, 5033, 2330), (1190, -3370, 5495)), 1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0390 : BasePool := (.leaf ⟨((71, 2522, 6050), (-4090,
    4745, -1930), (-5122, -3754, 1625)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0391 : BasePool := (.node gPool5p59_pool59Part0389
    gPool5p59_pool59Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0392 : BasePool := (.leaf ⟨((-233, 4594, -4670),
    (-3694, 3767, 3890), (5410, 2770, 2455)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0393 : BasePool := (.leaf ⟨((-2473, 5714, -2050), (5986,
    1927, -1850), (-1010, -2570, -5945)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0394 : BasePool := (.node gPool5p59_pool59Part0392
    gPool5p59_pool59Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0395 : BasePool := (.node gPool5p59_pool59Part0391
    gPool5p59_pool59Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0396 : BasePool := (.node gPool5p59_pool59Part0388
    gPool5p59_pool59Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0397 : BasePool := (.leaf ⟨((-743,
    4774, -4430), (3626, 4007, 3710), (5410, -2030, -3095)), 1, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0398 : BasePool := (.leaf ⟨((4745, 4430,
    -910), (-4270, 4823, 1214), (1490, -286, 6377)), 1, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0399 : BasePool := (.node gPool5p59_pool59Part0397
    gPool5p59_pool59Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0400 : BasePool := (.leaf ⟨((3815, 746,
    -5278), (-1030, -6265, -1630), (-5230, 1778, -3529)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0401 : BasePool := (.leaf ⟨((-295, 3074,
    -5782), (-6530, 295, 490), (490, 5782, 3049)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0402 : BasePool := (.node gPool5p59_pool59Part0400
    gPool5p59_pool59Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0403 : BasePool := (.node gPool5p59_pool59Part0399
    gPool5p59_pool59Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0404 : BasePool := (.leaf ⟨((3449,
    5570, -218), (-1982, 1465, 6074), (5210, -3130, 2455)), 2, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0405 : BasePool := (.leaf ⟨((1175, -4570,
    -4550), (-6406, -295, -1358), (742, 4690, -4519)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0406 : BasePool := (.node gPool5p59_pool59Part0404
    gPool5p59_pool59Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0407 : BasePool := (.leaf ⟨((2233, 3730,
    -4906), (5950, 55, 2750), (1606, -5390, -3367)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0408 : BasePool := (.leaf ⟨((-121, 3530, -5522),
    (1622, -5335, -3446), (-6350, -1430, -775)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0409 : BasePool := (.node gPool5p59_pool59Part0407
    gPool5p59_pool59Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0410 : BasePool := (.node gPool5p59_pool59Part0406
    gPool5p59_pool59Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0411 : BasePool := (.node gPool5p59_pool59Part0403
    gPool5p59_pool59Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0412 : BasePool := (.node gPool5p59_pool59Part0396
    gPool5p59_pool59Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0413 : BasePool := (.leaf ⟨((-569, -4958, 4250), (1490,
    4055, 4930), (-6358, 1394, 775)), 2, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0414 : BasePool := (.leaf ⟨((-6503, -746, 350), (554,
    -1897,
    6250), (-610, 6230, 1945)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0415 : BasePool := (.node gPool5p59_pool59Part0413
    gPool5p59_pool59Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0416 : BasePool := (.leaf ⟨((3193, -5174, 2450), (-3626,
    343, 5450), (-4430, -4010, -2695)), 2, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0417 : BasePool := (.leaf ⟨((-1225, 2150, 6070), (5722,
    -2471, 2030), (2954, 5678, -1415)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0418 : BasePool := (.node gPool5p59_pool59Part0416
    gPool5p59_pool59Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0419 : BasePool := (.node gPool5p59_pool59Part0415
    gPool5p59_pool59Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0420 : BasePool := (.leaf ⟨((2359, -4862, 3710), (-2050,
    -4375, -4430), (5762, 434, -3095)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0421 : BasePool := (.leaf ⟨((-3815, 70, 5330), (-218,
    -6551,
    -70), (5326, -218, 3815)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0422 : BasePool := (.node gPool5p59_pool59Part0420
    gPool5p59_pool59Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0423 : BasePool := (.leaf ⟨((4937, -1366, 4090), (-134,
    -6263, -1930), (4310, 1370, -4745)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0424 : BasePool := (.leaf ⟨((-3143, 5074, -2710), (-4274,
    7,
    4970), (3850, 4150, 3305)), 2, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0425 : BasePool := (.node gPool5p59_pool59Part0423
    gPool5p59_pool59Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0426 : BasePool := (.node gPool5p59_pool59Part0422
    gPool5p59_pool59Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0427 : BasePool := (.node gPool5p59_pool59Part0419
    gPool5p59_pool59Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0428 : BasePool := (.leaf ⟨((2039, -1402, 6070), (3110,
    -5305, -2270), (5398, 3586, -985)), 2, 4,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0429 : BasePool := (.leaf ⟨((-4345, 2018, 4474), (610,
    6151,
    -2182), (-4870, -1030, -4265)), 2, 5, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0430 : BasePool := (.node gPool5p59_pool59Part0428
    gPool5p59_pool59Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0431 : BasePool := (.leaf ⟨((695, -5482, 3526), (790,
    -3449,
    -5518), (6470, 1010, 295)), 2, 6, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0432 : BasePool := (.leaf ⟨((-3625, -1342, -5294),
    (-2350,
    6119, 58), (4930, 1930, -3865)), 2, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0433 : BasePool := (.node gPool5p59_pool59Part0431
    gPool5p59_pool59Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0434 : BasePool := (.node gPool5p59_pool59Part0430
    gPool5p59_pool59Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0435 : BasePool := (.leaf ⟨((-2393, 590, -6074), (-5150,
    3305, 2350), (3274, 5630, -743)), 3, 2, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0436 : BasePool := (.leaf ⟨((4409, -4250, -2338), (-4838,
    -3625, -2534), (350, 3430, -5575)), 3, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0437 : BasePool := (.node gPool5p59_pool59Part0435
    gPool5p59_pool59Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0438 : BasePool := (.leaf ⟨((1511, -1010, -6298), (5602,
    3305, 814), (3050, -5570, 1625)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0439 : BasePool := (.leaf ⟨((-4249, -1730, 4682), (3682,
    3065, 4474), (-3370, 5530, -1015)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0440 : BasePool := (.node gPool5p59_pool59Part0438
    gPool5p59_pool59Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0441 : BasePool := (.node gPool5p59_pool59Part0437
    gPool5p59_pool59Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0442 : BasePool := (.node gPool5p59_pool59Part0434
    gPool5p59_pool59Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0443 : BasePool := (.node gPool5p59_pool59Part0427
    gPool5p59_pool59Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0444 : BasePool := (.node gPool5p59_pool59Part0412
    gPool5p59_pool59Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0445 : BasePool := (.leaf ⟨((-4409, 350, -4838), (-2338,
    5575, 2534), (4250,
    3430, -3625)), 3, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0446 : BasePool := (.leaf ⟨((4265, 2182, -4474), (1030,
    -6151, -2018), (-4870, 610,
    -4345)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0447 : BasePool := (.node gPool5p59_pool59Part0445
    gPool5p59_pool59Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0448 : BasePool := (.leaf ⟨((55, -250, 6550), (6410,
    -1367,
    -106), (1370, 6406,
    233)), 3, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0449 : BasePool := (.leaf ⟨((-905, -5746, 3022), (4030,
    1895, 4810), (-5090, 2522, 3271)),
    3, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0450 : BasePool := (.node gPool5p59_pool59Part0448
    gPool5p59_pool59Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0451 : BasePool := (.node gPool5p59_pool59Part0447
    gPool5p59_pool59Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0452 : BasePool := (.leaf ⟨((1415, -6074, 2018), (5770,
    2105, 2290), (-2770, 1282,
    5801)), 3, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0453 : BasePool := (.leaf ⟨((3305, -1730, 5390), (-350,
    6167, 2194), (-5650, -1394,
    3017)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0454 : BasePool := (.node gPool5p59_pool59Part0452
    gPool5p59_pool59Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0455 : BasePool := (.leaf ⟨((6055, 2510, 70), (-2050,
    5047,
    -3646), (-1450, 3346,
    5447)), 3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0456 : BasePool := (.leaf ⟨((1895, 1870, 5990), (-5570,
    3383, 706), (-2890, -5294, 2567)),
    3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0457 : BasePool := (.node gPool5p59_pool59Part0455
    gPool5p59_pool59Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0458 : BasePool := (.node gPool5p59_pool59Part0454
    gPool5p59_pool59Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0459 : BasePool := (.node gPool5p59_pool59Part0451
    gPool5p59_pool59Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0460 : BasePool := (.leaf ⟨((-4825, 3394, 2858), (-1570,
    -5255, 3590),
    (4150, 1958, 4681)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0461 : BasePool := (.leaf ⟨((4825, -2458, 3694), (4150,
    569,
    -5042), (1570,
    6050, 1975)), 3, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0462 : BasePool := (.node gPool5p59_pool59Part0460
    gPool5p59_pool59Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0463 : BasePool := (.leaf ⟨((-937, 5770, -2966), (5210,
    2455, 3130), (3866,
    -1910, -4937)), 4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0464 : BasePool := (.leaf ⟨((-1225, 3430, -5450), (4934,
    -3065, -3038), (-4138,
    -4670, -2009)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0465 : BasePool := (.node gPool5p59_pool59Part0463
    gPool5p59_pool59Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0466 : BasePool := (.node gPool5p59_pool59Part0462
    gPool5p59_pool59Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0467 : BasePool := (.leaf ⟨((2935, -4570, -3670), (-5494,
    -3575,
    58), (-2042, 3050, -5431)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0468 : BasePool := (.leaf ⟨((-4985, -4030, 1370), (2686,
    -4615, -3802),
    (3302, -2330, 5161)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0469 : BasePool := (.node gPool5p59_pool59Part0467
    gPool5p59_pool59Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0470 : BasePool := (.leaf ⟨((-937, -530, 6466), (-530,
    -6505, -610),
    (6466, -610, 887)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0471 : BasePool := (.leaf ⟨((5959, -610, -2662), (338,
    6505,
    -734), (2710, 530,
    5945)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0472 : BasePool := (.node gPool5p59_pool59Part0470
    gPool5p59_pool59Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0473 : BasePool := (.node gPool5p59_pool59Part0469
    gPool5p59_pool59Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0474 : BasePool := (.node gPool5p59_pool59Part0466
    gPool5p59_pool59Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0475 : BasePool := (.node gPool5p59_pool59Part0459
    gPool5p59_pool59Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0476 : BasePool := (.leaf ⟨((889, -2710, -5902), (-2902,
    -5495, 2086), (-5810, 2330, -1945)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0477 : BasePool := (.leaf ⟨((-6089, 350, 2402), (-2302,
    1225,
    -6014), (-770, -6430, -1015)), 4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0478 : BasePool := (.node gPool5p59_pool59Part0476
    gPool5p59_pool59Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0479 : BasePool := (.leaf ⟨((4823, 4270, -1214), (-4430,
    4745, -910), (286, 1490, 6377)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0480 : BasePool := (.leaf ⟨((-3913, 3934, 3490), (2834,
    -2087,
    5530), (4430, 4810, -455)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0481 : BasePool := (.node gPool5p59_pool59Part0479
    gPool5p59_pool59Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0482 : BasePool := (.node gPool5p59_pool59Part0478
    gPool5p59_pool59Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0483 : BasePool := (.leaf ⟨((-425, 6350, -1570), (-3842,
    1031, 5210), (5294, 1258, 3655)), 4, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0484 : BasePool := (.leaf ⟨((4391, 862, -4790), (2350,
    -6025,
    1070), (-4262, -2434, -4345)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0485 : BasePool := (.node gPool5p59_pool59Part0483
    gPool5p59_pool59Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0486 : BasePool := (.leaf ⟨((-4793, -3526, 2750), (3974,
    -5207, 250), (2050, 1850, 5945)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0487 : BasePool := (.leaf ⟨((-2345, -790, -6070), (-3962,
    -4759,
    2150), (-4666, 4438, 1225)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0488 : BasePool := (.node gPool5p59_pool59Part0486
    gPool5p59_pool59Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0489 : BasePool := (.node gPool5p59_pool59Part0485
    gPool5p59_pool59Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0490 : BasePool := (.node gPool5p59_pool59Part0482
    gPool5p59_pool59Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0491 : BasePool := (.leaf ⟨((-1289, -3898,
    -5110), (6250, -1975, -70), (-1498, -4886, 4105)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0492 : BasePool := (.leaf ⟨((5879, -2522,
    -1430), (1430, 5335, -3530), (2522, 2854, 5335)), 4, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0493 : BasePool := (.node gPool5p59_pool59Part0491
    gPool5p59_pool59Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0494 : BasePool := (.leaf ⟨((-2233, -806,
    -6110), (3094, -5767, -370), (-5330, -3010, 2345)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0495 : BasePool := (.leaf ⟨((281, 1342,
    -6410), (1570, 6215, 1370), (6358, -1594, -55)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0496 : BasePool := (.node gPool5p59_pool59Part0494
    gPool5p59_pool59Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0497 : BasePool := (.node gPool5p59_pool59Part0493
    gPool5p59_pool59Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0498 : BasePool := (.leaf ⟨((2473, 986, 5990), (86,
    -6473,
    1030), (6070, -310, -2455)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0499 : BasePool := (.leaf ⟨((3449,
    -1982, -5210), (5570, 1465, 3130), (218, -6074, 2455)), 4, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0500 : BasePool := (.node gPool5p59_pool59Part0498
    gPool5p59_pool59Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0501 : BasePool := (.leaf ⟨((695,
    -6470, 790), (6250, 887, 1766), (-1850, 566, 6263)), 4, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0502 : BasePool := (.leaf ⟨((55, -2074, 6218),
    (-5770, 2935, 1030), (-3110, -5482, -1801)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0503 : BasePool := (.node gPool5p59_pool59Part0501
    gPool5p59_pool59Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0504 : BasePool := (.node gPool5p59_pool59Part0500
    gPool5p59_pool59Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0505 : BasePool := (.node gPool5p59_pool59Part0497
    gPool5p59_pool59Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0506 : BasePool := (.node gPool5p59_pool59Part0490
    gPool5p59_pool59Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0507 : BasePool := (.node gPool5p59_pool59Part0475
    gPool5p59_pool59Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0508 : BasePool := (.node gPool5p59_pool59Part0444
    gPool5p59_pool59Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0509 : BasePool := (.node gPool5p59_pool59Part0381
    gPool5p59_pool59Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59Part0510 : BasePool := (.node gPool5p59_pool59Part0254
    gPool5p59_pool59Part0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool5p59_pool59Part0510

theorem pool59_ok : poolValid 19 23 dirs19 dirs23 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
