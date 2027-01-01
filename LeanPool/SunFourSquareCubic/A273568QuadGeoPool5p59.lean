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
noncomputable abbrev gPool5p59_pool59_part_0000 : BasePool := (.leaf ⟨((2359, 4862, -3710), (2050,
    -4375, -4430), (-5762, 434, -3095)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0001 : BasePool := (.leaf ⟨((-3143, -5074, 2710), (4274,
    7,
    4970), (-3850, 4150, 3305)), 3, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0002 : BasePool := (.node gPool5p59_pool59_part_0000
    gPool5p59_pool59_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0003 : BasePool := (.leaf ⟨((2039, 1402, -6070), (-3110,
    -5305, -2270), (-5398, 3586, -985)), 3, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0004 : BasePool := (.leaf ⟨((-121, -3530, 5522), (-1622,
    -5335, -3446), (6350, -1430, -775)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0005 : BasePool := (.node gPool5p59_pool59_part_0003
    gPool5p59_pool59_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0006 : BasePool := (.node gPool5p59_pool59_part_0002
    gPool5p59_pool59_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0007 : BasePool := (.leaf ⟨((1975, -1570,
    -6050), (3806, 5335, -142), (4958, -3470, 2519)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0008 : BasePool := (.leaf ⟨((3449, -5570, 218),
    (1982, 1465, 6074), (-5210, -3130, 2455)), 3, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0009 : BasePool := (.node gPool5p59_pool59_part_0007
    gPool5p59_pool59_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0010 : BasePool := (.leaf ⟨((1175, 4570, 4550),
    (6406, -295, -1358), (-742, 4690, -4519)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0011 : BasePool := (.leaf ⟨((2233, -3730, 4906), (-5950,
    55, 2750), (-1606, -5390, -3367)), 3, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0012 : BasePool := (.node gPool5p59_pool59_part_0010
    gPool5p59_pool59_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0013 : BasePool := (.node gPool5p59_pool59_part_0009
    gPool5p59_pool59_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0014 : BasePool := (.node gPool5p59_pool59_part_0006
    gPool5p59_pool59_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0015 : BasePool := (.leaf ⟨((-4345,
    -2018, -4474), (-610, 6151, -2182), (4870, -1030, -4265)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0016 : BasePool := (.leaf ⟨((695, 5482,
    -3526), (-790, -3449, -5518), (-6470, 1010, 295)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0017 : BasePool := (.node gPool5p59_pool59_part_0015
    gPool5p59_pool59_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0018 : BasePool := (.leaf ⟨((-3625, 1342,
    5294), (2350, 6119, 58), (-4930, 1930, -3865)), 3, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0019 : BasePool := (.leaf ⟨((71, -2522, -6050),
    (4090, 4745, -1930), (5122, -3754, 1625)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0020 : BasePool := (.node gPool5p59_pool59_part_0018
    gPool5p59_pool59_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0021 : BasePool := (.node gPool5p59_pool59_part_0017
    gPool5p59_pool59_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0022 : BasePool := (.leaf ⟨((5417, 2506,
    2710), (-3494, 5033, 2330), (-1190, -3370, 5495)), 4, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0023 : BasePool := (.leaf ⟨((-233, -4594, 4670),
    (3694, 3767, 3890), (-5410, 2770, 2455)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0024 : BasePool := (.node gPool5p59_pool59_part_0022
    gPool5p59_pool59_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0025 : BasePool := (.leaf ⟨((-2473, -5714, 2050),
    (-5986, 1927, -1850), (1010, -2570, -5945)), 4, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0026 : BasePool := (.leaf ⟨((-743, -4774, 4430),
    (-3626, 4007, 3710), (-5410, -2030, -3095)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0027 : BasePool := (.node gPool5p59_pool59_part_0025
    gPool5p59_pool59_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0028 : BasePool := (.node gPool5p59_pool59_part_0024
    gPool5p59_pool59_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0029 : BasePool := (.node gPool5p59_pool59_part_0021
    gPool5p59_pool59_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0030 : BasePool := (.node gPool5p59_pool59_part_0014
    gPool5p59_pool59_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0031 : BasePool := (.leaf ⟨((-185, -4270, 4970), (2114,
    -4745, -3998), (6202, 1490, 1511)), 4, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0032 : BasePool := (.leaf ⟨((-3577, 3130, -4514), (-5450,
    -2695, 2450), (-686, 5090, 4073)), 4, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0033 : BasePool := (.node gPool5p59_pool59_part_0031
    gPool5p59_pool59_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0034 : BasePool := (.leaf ⟨((3305, -3170, 4690), (5650,
    2183, -2506), (-350, 5306, 3833)), 4, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0035 : BasePool := (.leaf ⟨((4745, -4430, 910), (4270,
    4823,
    1214), (-1490, -286, 6377)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0036 : BasePool := (.node gPool5p59_pool59_part_0034
    gPool5p59_pool59_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0037 : BasePool := (.node gPool5p59_pool59_part_0033
    gPool5p59_pool59_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0038 : BasePool := (.leaf ⟨((-3625, 1078, -5354), (-4250,
    3479, 3578), (3430, 5450, -1225)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0039 : BasePool := (.leaf ⟨((3815, -746, 5278), (1030,
    -6265, -1630), (5230, 1778, -3529)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0040 : BasePool := (.node gPool5p59_pool59_part_0038
    gPool5p59_pool59_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0041 : BasePool := (.leaf ⟨((3305, 2350, -5150), (5630,
    -743, 3274), (590, -6074, -2393)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0042 : BasePool := (.leaf ⟨((-295,
    -3074, 5782), (6530, 295, 490), (-490, 5782, 3049)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0043 : BasePool := (.node gPool5p59_pool59_part_0041
    gPool5p59_pool59_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0044 : BasePool := (.node gPool5p59_pool59_part_0040
    gPool5p59_pool59_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0045 : BasePool := (.node gPool5p59_pool59_part_0037
    gPool5p59_pool59_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0046 : BasePool := (.leaf ⟨((695, 6250, -1850), (-2570,
    -1447, -5854), (-5990, 1346, 2297)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0047 : BasePool := (.leaf ⟨((-215, 1030, 6470), (-530,
    -6455, 1010), (6530, -490, 295)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0048 : BasePool := (.node gPool5p59_pool59_part_0046
    gPool5p59_pool59_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0049 : BasePool := (.leaf ⟨((3843, -5076, -1560), (-2220,
    -3285, 5220), (-4824, -2532, -3645)), 0, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0050 : BasePool := (.leaf ⟨((-4087, 2834, -4270), (-2066,
    4087, 4690), (4690, 4270, -1655)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0051 : BasePool := (.node gPool5p59_pool59_part_0049
    gPool5p59_pool59_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0052 : BasePool := (.node gPool5p59_pool59_part_0048
    gPool5p59_pool59_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0053 : BasePool := (.leaf ⟨((-2585, 5770, -1730), (-1546,
    -2455, -5878), (-5822, -1910, 2329)), 1, 2, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0054 : BasePool := (.leaf ⟨((-5335, 770, -3730), (1966,
    6055, -1562), (3262, -2390, -5159)), 1, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0055 : BasePool := (.node gPool5p59_pool59_part_0053
    gPool5p59_pool59_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0056 : BasePool := (.leaf ⟨((455, -4810, -4430), (-1802,
    -4361, 4550), (-6286, 902, -1625)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0057 : BasePool := (.leaf ⟨((2777, 3890, 4486), (530,
    -5095,
    4090), (5914, -1370, -2473)), 2, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0058 : BasePool := (.node gPool5p59_pool59_part_0056
    gPool5p59_pool59_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0059 : BasePool := (.node gPool5p59_pool59_part_0055
    gPool5p59_pool59_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0060 : BasePool := (.node gPool5p59_pool59_part_0052
    gPool5p59_pool59_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0061 : BasePool := (.node gPool5p59_pool59_part_0045
    gPool5p59_pool59_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0062 : BasePool := (.node gPool5p59_pool59_part_0030
    gPool5p59_pool59_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0063 : BasePool := (.leaf ⟨((679, -1078, 6430), (6490,
    -505,
    -770), (622,
    6446, 1015)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0064 : BasePool := (.leaf ⟨((3767, -3694, -3890), (4594,
    -233, 4670), (-2770, -5410,
    2455)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0065 : BasePool := (.node gPool5p59_pool59_part_0063
    gPool5p59_pool59_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0066 : BasePool := (.leaf ⟨((1559, -250, 6362), (4262,
    -4825, -1234), (4730, 4430,
    -985)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0067 : BasePool := (.leaf ⟨((-4345, 3190, -3730), (778,
    -4471, -4730), (-4846, -3578,
    2585)), 3, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0068 : BasePool := (.node gPool5p59_pool59_part_0066
    gPool5p59_pool59_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0069 : BasePool := (.node gPool5p59_pool59_part_0065
    gPool5p59_pool59_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0070 : BasePool := (.leaf ⟨((4117, -644, -5060), (-3220,
    4715, -3220),
    (3956, 4508, 2645)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0071 : BasePool := (.leaf ⟨((-1895, 3670, -5090), (-5570,
    1465, 3130), (2890,
    5230, 2695)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0072 : BasePool := (.node gPool5p59_pool59_part_0070
    gPool5p59_pool59_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0073 : BasePool := (.leaf ⟨((3305, 3170, -4690), (-5650,
    2183, -2506), (350,
    5306, 3833)), 1, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0074 : BasePool := (.leaf ⟨((985, -2830, 5830), (706,
    -5815,
    -2942), (6442, 1070,
    -569)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0075 : BasePool := (.node gPool5p59_pool59_part_0073
    gPool5p59_pool59_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0076 : BasePool := (.node gPool5p59_pool59_part_0072
    gPool5p59_pool59_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0077 : BasePool := (.node gPool5p59_pool59_part_0069
    gPool5p59_pool59_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0078 : BasePool := (.leaf ⟨((4345, -4670, 1510), (4570,
    4585,
    1030), (-1790, 370, 6295)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0079 : BasePool := (.leaf ⟨((-4873, -4150, -1414),
    (-1210,
    3305,
    -5530), (4214, -3850, -3223)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0080 : BasePool := (.node gPool5p59_pool59_part_0078
    gPool5p59_pool59_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0081 : BasePool := (.leaf ⟨((4293, -2976, -3960), (4320,
    -315, 4920), (-2424, -5832, 1755)), 0, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0082 : BasePool := (.leaf ⟨((-5417, 394, 3670), (3194,
    3767,
    4310), (-1850, 5350, -3305)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0083 : BasePool := (.node gPool5p59_pool59_part_0081
    gPool5p59_pool59_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0084 : BasePool := (.node gPool5p59_pool59_part_0080
    gPool5p59_pool59_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0085 : BasePool := (.leaf ⟨((-4087, 4270, 2834),
    (4690, 1655, 4270), (2066, 4690, -4087)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0086 : BasePool := (.leaf ⟨((-3017, -4906, 3130),
    (-5306, 3767, 790), (-2390, -2170, -5705)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0087 : BasePool := (.node gPool5p59_pool59_part_0085
    gPool5p59_pool59_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0088 : BasePool := (.leaf ⟨((4985, 1030, 4130),
    (4030, 905, -5090), (-1370, 6410, 55)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0089 : BasePool := (.leaf ⟨((-405, 2004, 6228), (-1260,
    -6147, 1896), (6420, -1080, 765)), 0, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0090 : BasePool := (.node gPool5p59_pool59_part_0088
    gPool5p59_pool59_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0091 : BasePool := (.node gPool5p59_pool59_part_0087
    gPool5p59_pool59_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0092 : BasePool := (.node gPool5p59_pool59_part_0084
    gPool5p59_pool59_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0093 : BasePool := (.node gPool5p59_pool59_part_0077
    gPool5p59_pool59_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0094 : BasePool := (.leaf ⟨((-2935, 1030, -5770), (1630,
    -6055, -1910), (-5630, -2290, 2455)), 3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0095 : BasePool := (.leaf ⟨((1975, 70, 6250), (-2374,
    -6055,
    818), (5782, -2510, -1799)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0096 : BasePool := (.node gPool5p59_pool59_part_0094
    gPool5p59_pool59_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0097 : BasePool := (.leaf ⟨((2759, -4270, -4138), (5362,
    -185, 3766), (-2570, -4970, 3415)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0098 : BasePool := (.leaf ⟨((-6025, -1570, -2050),
    (-1906,
    6215, 842), (1742, 1370, -6169)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0099 : BasePool := (.node gPool5p59_pool59_part_0097
    gPool5p59_pool59_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0100 : BasePool := (.node gPool5p59_pool59_part_0096
    gPool5p59_pool59_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0101 : BasePool := (.leaf ⟨((-3689, -2510, -4802), (-302,
    -5705, 3214), (-5410, 2030, 3095)), 1, 2, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0102 : BasePool := (.leaf ⟨((-5495, 238, -3566), (-3410,
    1609, 5362), (1070, 6350, -1225)), 1, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0103 : BasePool := (.node gPool5p59_pool59_part_0101
    gPool5p59_pool59_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0104 : BasePool := (.leaf ⟨((4055, -4150, 3050), (-3130,
    1097, 5654), (-4090, -4954, -1303)), 1, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0105 : BasePool := (.leaf ⟨((-1945, 1622, -6046), (5210,
    3929, -622), (3470, -4990, -2455)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0106 : BasePool := (.node gPool5p59_pool59_part_0104
    gPool5p59_pool59_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0107 : BasePool := (.node gPool5p59_pool59_part_0103
    gPool5p59_pool59_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0108 : BasePool := (.node gPool5p59_pool59_part_0100
    gPool5p59_pool59_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0109 : BasePool := (.leaf ⟨((-5945, 2662, 734), (2710,
    5959,
    338), (-530, 610, -6505)), 2,
    6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0110 : BasePool := (.leaf ⟨((695, 1850, 6250), (5990,
    2297,
    -1346), (-2570, 5854, -1447)), 2, 6, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0111 : BasePool := (.node gPool5p59_pool59_part_0109
    gPool5p59_pool59_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0112 : BasePool := (.leaf ⟨((4937, -134, 4310), (-1366,
    -6263, 1370), (4090, -1930, -4745)), 3, 1, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0113 : BasePool := (.leaf ⟨((-2087, -5530, 2834), (-4810,
    -455, -4430), (3934, -3490, -3913)), 4, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0114 : BasePool := (.node gPool5p59_pool59_part_0112
    gPool5p59_pool59_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0115 : BasePool := (.node gPool5p59_pool59_part_0111
    gPool5p59_pool59_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0116 : BasePool := (.leaf ⟨((425, 1570, -6350), (2206,
    -6025, -1342), (-6158, -2050, -919)), 4, 2,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0117 : BasePool := (.leaf ⟨((1897, -3430, -5254), (-3590,
    -5095, 2030), (-5146, 2290, -3353)), 4, 2, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0118 : BasePool := (.node gPool5p59_pool59_part_0116
    gPool5p59_pool59_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0119 : BasePool := (.leaf ⟨((1945, -4618, 4226), (-4790,
    1751, 4118), (-4030, -4310, -2855)), 4, 5,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0120 : BasePool := (.leaf ⟨((-1625, -2086, -5998), (-70,
    -6185, 2170), (-6350, 602, 1511)), 4, 5, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0121 : BasePool := (.node gPool5p59_pool59_part_0119
    gPool5p59_pool59_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0122 : BasePool := (.node gPool5p59_pool59_part_0118
    gPool5p59_pool59_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0123 : BasePool := (.node gPool5p59_pool59_part_0115
    gPool5p59_pool59_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0124 : BasePool := (.node gPool5p59_pool59_part_0108
    gPool5p59_pool59_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0125 : BasePool := (.node gPool5p59_pool59_part_0093
    gPool5p59_pool59_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0126 : BasePool := (.node gPool5p59_pool59_part_0062
    gPool5p59_pool59_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0127 : BasePool := (.leaf ⟨((-1735, 4342, 4594), (-4870,
    2119, -3842), (-4030, -4430, 2665)), 4, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0128 : BasePool := (.leaf ⟨((-4715, -644, -4508), (-3220,
    -4117, 3956), (-3220, 5060, 2645)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0129 : BasePool := (.node gPool5p59_pool59_part_0127
    gPool5p59_pool59_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0130 : BasePool := (.leaf ⟨((2345, -3370, 5110), (790,
    5593, 3326), (-6070, -574, 2407)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0131 : BasePool := (.leaf ⟨((-5353, 470, -3754), (-1930,
    5255,
    3410), (3254, 3890, -4153)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0132 : BasePool := (.node gPool5p59_pool59_part_0130
    gPool5p59_pool59_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0133 : BasePool := (.node gPool5p59_pool59_part_0129
    gPool5p59_pool59_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0134 : BasePool := (.leaf ⟨((6295, 1030, 1510), (1654,
    -905, -6278), (-778, 6410, -1129)), 1, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0135 : BasePool := (.leaf ⟨((4135, -2662, 4334), (4730,
    -41,
    -4538), (1870, 5990, 1895)), 4, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0136 : BasePool := (.node gPool5p59_pool59_part_0134
    gPool5p59_pool59_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0137 : BasePool := (.leaf ⟨((5465, 3394, 1258), (2770,
    -2455,
    -5410), (-2330, 5042, -3481)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0138 : BasePool := (.leaf ⟨((2645, -5612, 2116), (-5980,
    -2645,
    460), (460, -2116, -6187)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0139 : BasePool := (.node gPool5p59_pool59_part_0137
    gPool5p59_pool59_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0140 : BasePool := (.node gPool5p59_pool59_part_0136
    gPool5p59_pool59_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0141 : BasePool := (.node gPool5p59_pool59_part_0133
    gPool5p59_pool59_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0142 : BasePool := (.leaf ⟨((2345, 6110, -370),
    (-790, 695, 6470), (6070, -2270, 985)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0143 : BasePool := (.leaf ⟨((-5445, 2640, -2520), (3600,
    3141, -4488), (-600, -5112, -4059)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0144 : BasePool := (.node gPool5p59_pool59_part_0142
    gPool5p59_pool59_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0145 : BasePool := (.leaf ⟨((2743, 1630, -5726),
    (2450, -6055, -550), (-5426, -1910, -3143)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0146 : BasePool := (.leaf ⟨((-4601, 1510, -4418),
    (2582, -4345, -4174), (-3890, -4670, 2455)), 1, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0147 : BasePool := (.node gPool5p59_pool59_part_0145
    gPool5p59_pool59_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0148 : BasePool := (.node gPool5p59_pool59_part_0144
    gPool5p59_pool59_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0149 : BasePool := (.leaf ⟨((-1063,
    6410, 866), (-170, -905, 6490), (6466, 1030, 313)), 1, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0150 : BasePool := (.leaf ⟨((-1897, -6250,
    -554), (6230, -1945, 610), (-746, -350, 6503)), 2, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0151 : BasePool := (.node gPool5p59_pool59_part_0149
    gPool5p59_pool59_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0152 : BasePool := (.leaf ⟨((2441, -1210,
    5962), (1738, 6295, 566), (-5830, 1370, 2665)), 2, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0153 : BasePool := (.leaf ⟨((-1897, 6250, 554),
    (-6230, -1945, 610), (746, -350, 6503)), 3, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0154 : BasePool := (.node gPool5p59_pool59_part_0152
    gPool5p59_pool59_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0155 : BasePool := (.node gPool5p59_pool59_part_0151
    gPool5p59_pool59_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0156 : BasePool := (.node gPool5p59_pool59_part_0148
    gPool5p59_pool59_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0157 : BasePool := (.node gPool5p59_pool59_part_0141
    gPool5p59_pool59_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0158 : BasePool := (.leaf ⟨((-6055, 550, 2450), (1910,
    -3143, 5426), (1630, 5726, 2743)), 3, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0159 : BasePool := (.leaf ⟨((3305,
    -3170, -4690), (5650, 2183, 2506), (350, -5306, 3833)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0160 : BasePool := (.node gPool5p59_pool59_part_0158
    gPool5p59_pool59_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0161 : BasePool := (.leaf ⟨((3815,
    4858, -2194), (1030, -3319, -5558), (-5230, 2890, -2695)), 3, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0162 : BasePool := (.leaf ⟨((55, 2750,
    5950), (5390, 3367, -1606), (-3730, 4906, -2233)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0163 : BasePool := (.node gPool5p59_pool59_part_0161
    gPool5p59_pool59_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0164 : BasePool := (.node gPool5p59_pool59_part_0160
    gPool5p59_pool59_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0165 : BasePool := (.leaf ⟨((4583, 1630, -4394), (-4670,
    2105, -4090), (394, 5990, 2633)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0166 : BasePool := (.leaf ⟨((-3689,
    2510, 4802), (302, -5705, 3214), (5410, 2030, 3095)), 4, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0167 : BasePool := (.node gPool5p59_pool59_part_0165
    gPool5p59_pool59_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0168 : BasePool := (.leaf ⟨((2809,
    -2290, 5462), (-5762, -2455, 1934), (1370, -5630, -3065)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0169 : BasePool := (.leaf ⟨((3095,
    -4870, 3110), (5626, 1735, -2882), (1318, 4030, 4999)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0170 : BasePool := (.node gPool5p59_pool59_part_0168
    gPool5p59_pool59_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0171 : BasePool := (.node gPool5p59_pool59_part_0167
    gPool5p59_pool59_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0172 : BasePool := (.node gPool5p59_pool59_part_0164
    gPool5p59_pool59_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0173 : BasePool := (.leaf ⟨((-2105, 4090, -4670), (-5990,
    -2633, 394), (-1630, 4394, 4583)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0174 : BasePool := (.leaf ⟨((1655, -4270, 4690), (-4690,
    -4087, -2066), (4270, -2834, -4087)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0175 : BasePool := (.node gPool5p59_pool59_part_0173
    gPool5p59_pool59_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0176 : BasePool := (.leaf ⟨((-3577, -3130, 4514), (5450,
    -2695, 2450), (686, 5090, 4073)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0177 : BasePool := (.leaf ⟨((-3655, -4730, 2690), (5210,
    -3977, 86), (1570, 2186, 5977)), 3, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0178 : BasePool := (.node gPool5p59_pool59_part_0176
    gPool5p59_pool59_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0179 : BasePool := (.node gPool5p59_pool59_part_0175
    gPool5p59_pool59_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0180 : BasePool := (.leaf ⟨((-1063, -6410, -866), (170,
    -905, 6490), (-6466, 1030, 313)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0181 : BasePool := (.leaf ⟨((387, 216, 6540), (600,
    -6525,
    180), (6516, 588, -405)), 0, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0182 : BasePool := (.node gPool5p59_pool59_part_0180
    gPool5p59_pool59_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0183 : BasePool := (.leaf ⟨((405, 180, -6540), (-588,
    -6525,
    -216), (-6516, 600, -387)), 0, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0184 : BasePool := (.leaf ⟨((1899,
    2868, -5580), (-5868, -1251, -2640), (-2220, 5760, 2205)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0185 : BasePool := (.node gPool5p59_pool59_part_0183
    gPool5p59_pool59_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0186 : BasePool := (.node gPool5p59_pool59_part_0182
    gPool5p59_pool59_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0187 : BasePool := (.node gPool5p59_pool59_part_0179
    gPool5p59_pool59_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0188 : BasePool := (.node gPool5p59_pool59_part_0172
    gPool5p59_pool59_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0189 : BasePool := (.node gPool5p59_pool59_part_0157
    gPool5p59_pool59_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0190 : BasePool := (.leaf ⟨((-695, -790, 6470), (6110,
    -2345, 370), (2270, 6070, 985)), 4,
    0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0191 : BasePool := (.leaf ⟨((4125, -5076, 432), (2700,
    1707,
    -5724), (4320, 3780, 3165)), 0, 5, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0192 : BasePool := (.node gPool5p59_pool59_part_0190
    gPool5p59_pool59_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0193 : BasePool := (.leaf ⟨((-6215, -1370, 1570), (-842,
    6169, 2050), (-1906, 1742, -6025)), 1, 1,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0194 : BasePool := (.leaf ⟨((4151, -3682, -3490), (-4670,
    -4535, -770), (-1982, 2974, -5495)), 1, 1, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0195 : BasePool := (.node gPool5p59_pool59_part_0193
    gPool5p59_pool59_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0196 : BasePool := (.node gPool5p59_pool59_part_0192
    gPool5p59_pool59_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0197 : BasePool := (.leaf ⟨((-569, -4250, -4958), (6358,
    775, -1394), (1490, -4930, 4055)),
    1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0198 : BasePool := (.leaf ⟨((6439, 250, -1202), (698,
    -6025,
    2486), (-1010, -2570, -5945)), 1, 3,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0199 : BasePool := (.node gPool5p59_pool59_part_0197
    gPool5p59_pool59_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0200 : BasePool := (.leaf ⟨((1927, -4286, 4570), (4814,
    4073, 1790), (-4010, 2830, 4345)), 1, 4,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0201 : BasePool := (.leaf ⟨((-3929, 622, -5210), (-4990,
    -2455, 3470), (-1622, 6046, 1945)), 1, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0202 : BasePool := (.node gPool5p59_pool59_part_0200
    gPool5p59_pool59_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0203 : BasePool := (.node gPool5p59_pool59_part_0199
    gPool5p59_pool59_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0204 : BasePool := (.node gPool5p59_pool59_part_0196
    gPool5p59_pool59_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0205 : BasePool := (.leaf ⟨((3577, -686, -5450), (4514,
    4073, 2450), (3130, -5090,
    2695)), 1, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0206 : BasePool := (.leaf ⟨((-5575, 1778, 2954), (-350,
    -5879, 2878), (3430, 2290, 5095)),
    1, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0207 : BasePool := (.node gPool5p59_pool59_part_0205
    gPool5p59_pool59_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0208 : BasePool := (.leaf ⟨((3305, -5326, -1918), (-1730,
    -3065, 5530), (-5390, -2282,
    -2951)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0209 : BasePool := (.leaf ⟨((-4375, 4862, 434), (2050,
    2359,
    -5762), (-4430, -3710,
    -3095)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0210 : BasePool := (.node gPool5p59_pool59_part_0208
    gPool5p59_pool59_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0211 : BasePool := (.node gPool5p59_pool59_part_0207
    gPool5p59_pool59_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0212 : BasePool := (.leaf ⟨((-5305, 3110, 2270), (-3050,
    -5753, 754),
    (2350, -446, 6103)), 1, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0213 : BasePool := (.leaf ⟨((3481, 1258, -5410), (-2330,
    -5465, -2770),
    (-5042, 3394, -2455)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0214 : BasePool := (.node gPool5p59_pool59_part_0212
    gPool5p59_pool59_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0215 : BasePool := (.leaf ⟨((1367, -2794, 5770), (-5606,
    -3383,
    -310), (3110, -4870, -3095)), 2, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0216 : BasePool := (.leaf ⟨((233, -106, 6550), (-6406,
    1367,
    250),
    (-1370, -6410, -55)), 2, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0217 : BasePool := (.node gPool5p59_pool59_part_0215
    gPool5p59_pool59_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0218 : BasePool := (.node gPool5p59_pool59_part_0214
    gPool5p59_pool59_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0219 : BasePool := (.node gPool5p59_pool59_part_0211
    gPool5p59_pool59_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0220 : BasePool := (.node gPool5p59_pool59_part_0204
    gPool5p59_pool59_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0221 : BasePool := (.leaf ⟨((-2455, -4990,
    -3470), (622, -3929, 5210), (-6046, 1622, 1945)), 2, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0222 : BasePool := (.leaf ⟨((-4151, -2918,
    -4150), (4970, -3415, -2570), (-1018, -4774, 4375)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0223 : BasePool := (.node gPool5p59_pool59_part_0221
    gPool5p59_pool59_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0224 : BasePool := (.leaf ⟨((4999,
    -1118, -4090), (-1010, -6455, 530), (-4118, 226, -5095)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0225 : BasePool := (.leaf ⟨((-569,
    -5042, -4150), (-6050, 1975, -1570), (2458, 3694, -4825)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0226 : BasePool := (.node gPool5p59_pool59_part_0224
    gPool5p59_pool59_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0227 : BasePool := (.node gPool5p59_pool59_part_0223
    gPool5p59_pool59_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0228 : BasePool := (.leaf ⟨((2281, 658, 6110), (-6110,
    -455,
    2330), (658, -6506, 455)), 2, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0229 : BasePool := (.leaf ⟨((1177, -1310, 6314), (5950,
    2695, -550), (-2486, 5830, 1673)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0230 : BasePool := (.node gPool5p59_pool59_part_0228
    gPool5p59_pool59_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0231 : BasePool := (.leaf ⟨((-185, -2030, 6230), (434,
    6215,
    2038), (-6538, 470, -41)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0232 : BasePool := (.leaf ⟨((-2519,
    5110, 3242), (-2458, 2345, -5606), (-5530, -3370, 1015)), 2, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0233 : BasePool := (.node gPool5p59_pool59_part_0231
    gPool5p59_pool59_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0234 : BasePool := (.node gPool5p59_pool59_part_0230
    gPool5p59_pool59_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0235 : BasePool := (.node gPool5p59_pool59_part_0227
    gPool5p59_pool59_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0236 : BasePool := (.leaf ⟨((1015, -770, -6430), (2402,
    6089, -350), (6014, -2302, 1225)), 2, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0237 : BasePool := (.leaf ⟨((-1513, -1366, -6230),
    (-6266,
    1513, 1190), (1190, 6230, -1655)), 2, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0238 : BasePool := (.node gPool5p59_pool59_part_0236
    gPool5p59_pool59_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0239 : BasePool := (.leaf ⟨((3815, -3370, -4130), (3142,
    -2681, 5090), (-4306, -4942, 55)), 2, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0240 : BasePool := (.leaf ⟨((-295, -490, -6530), (-5782,
    -3049, 490), (-3074, 5782, -295)), 2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0241 : BasePool := (.node gPool5p59_pool59_part_0239
    gPool5p59_pool59_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0242 : BasePool := (.node gPool5p59_pool59_part_0238
    gPool5p59_pool59_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0243 : BasePool := (.leaf ⟨((985, -4178, -4954), (2270,
    -4471, 4222), (-6070, -2350, 775)), 2, 5,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0244 : BasePool := (.leaf ⟨((4345, -2582, -4174), (-1510,
    4601, -4418), (4670, 3890, 2455)), 2, 6, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0245 : BasePool := (.node gPool5p59_pool59_part_0243
    gPool5p59_pool59_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0246 : BasePool := (.leaf ⟨((905, 5090, 4030), (-4670,
    3337,
    -3166), (-4510, -2434, 4087)), 2, 6,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0247 : BasePool := (.leaf ⟨((6169, 1370, -1742), (842,
    -6215, -1906), (-2050, 1570, -6025)), 3, 3, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0248 : BasePool := (.node gPool5p59_pool59_part_0246
    gPool5p59_pool59_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0249 : BasePool := (.node gPool5p59_pool59_part_0245
    gPool5p59_pool59_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0250 : BasePool := (.node gPool5p59_pool59_part_0242
    gPool5p59_pool59_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0251 : BasePool := (.node gPool5p59_pool59_part_0235
    gPool5p59_pool59_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0252 : BasePool := (.node gPool5p59_pool59_part_0220
    gPool5p59_pool59_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0253 : BasePool := (.node gPool5p59_pool59_part_0189
    gPool5p59_pool59_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0254 : BasePool := (.node gPool5p59_pool59_part_0126
    gPool5p59_pool59_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0255 : BasePool := (.leaf ⟨((-1433, -5350, -3506),
    (-4730, 3305, -3110), (4306, 1850, -4583)), 3, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0256 : BasePool := (.leaf ⟨((6343, -1510, -674), (1370,
    6295, -1210), (926, 1030, 6407)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0257 : BasePool := (.node gPool5p59_pool59_part_0255
    gPool5p59_pool59_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0258 : BasePool := (.leaf ⟨((2569, 4550, 3958), (-5942,
    1175, 2506), (1030, -4570, 4585)), 3, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0259 : BasePool := (.leaf ⟨((5063, 1966, -3670), (-4034,
    887,
    -5090), (-1030, 6190, 1895)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0260 : BasePool := (.node gPool5p59_pool59_part_0258
    gPool5p59_pool59_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0261 : BasePool := (.node gPool5p59_pool59_part_0257
    gPool5p59_pool59_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0262 : BasePool := (.leaf ⟨((2297, -1346, 5990),
    (-5854, 1447, 2570), (-1850, -6250, -695)), 3, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0263 : BasePool := (.leaf ⟨((1063, -6034, -2330),
    (1666, 2537, -5810), (6250, 350, 1945)), 3, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0264 : BasePool := (.node gPool5p59_pool59_part_0262
    gPool5p59_pool59_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0265 : BasePool := (.leaf ⟨((-4105, 1498, 4886),
    (-5110, -1289, -3898), (70, -6250, 1975)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0266 : BasePool := (.leaf ⟨((2665, 3842, 4594), (-4430,
    -2119, 4342), (4030, -4870, 1735)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0267 : BasePool := (.node gPool5p59_pool59_part_0265
    gPool5p59_pool59_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0268 : BasePool := (.node gPool5p59_pool59_part_0264
    gPool5p59_pool59_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0269 : BasePool := (.node gPool5p59_pool59_part_0261
    gPool5p59_pool59_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0270 : BasePool := (.leaf ⟨((2935,
    -4570, -3670), (-422, 3929, -5230), (5846, 2578, 1465)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0271 : BasePool := (.leaf ⟨((-295, -1010,
    -6470), (-5518, -3449, 790), (-3526, 5482, -695)), 4, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0272 : BasePool := (.node gPool5p59_pool59_part_0270
    gPool5p59_pool59_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0273 : BasePool := (.leaf ⟨((-4249, 118,
    4990), (-2390, 5705, -2170), (-4382, -3226, -3655)), 4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0274 : BasePool := (.leaf ⟨((-2633, -394,
    5990), (-4394, 4583, -1630), (-4090, -4670, -2105)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0275 : BasePool := (.node gPool5p59_pool59_part_0273
    gPool5p59_pool59_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0276 : BasePool := (.node gPool5p59_pool59_part_0272
    gPool5p59_pool59_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0277 : BasePool := (.leaf ⟨((-5207, 3974, -250), (-3526,
    -4793, -2750), (-1850, -2050, 5945)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0278 : BasePool := (.leaf ⟨((-1465, 5230, 3670), (-2578,
    -3929, 4570), (5846, -422, 2935)), 4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0279 : BasePool := (.node gPool5p59_pool59_part_0277
    gPool5p59_pool59_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0280 : BasePool := (.leaf ⟨((-4585, 370, -4670), (3038,
    5209, -2570), (3566, -3962, -3815)), 4, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0281 : BasePool := (.leaf ⟨((-569, -3058, -5770), (-6530,
    215, 530), (-58, 5794, -3065)), 4, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0282 : BasePool := (.node gPool5p59_pool59_part_0280
    gPool5p59_pool59_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0283 : BasePool := (.node gPool5p59_pool59_part_0279
    gPool5p59_pool59_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0284 : BasePool := (.node gPool5p59_pool59_part_0276
    gPool5p59_pool59_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0285 : BasePool := (.node gPool5p59_pool59_part_0269
    gPool5p59_pool59_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0286 : BasePool := (.leaf ⟨((-4345, 610, 4870), (2018,
    6151,
    1030), (-4474, 2182, -4265)),
    4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0287 : BasePool := (.leaf ⟨((1735, 302, 6314), (-1070,
    -6439, 602), (6230, -1190, -1655)), 4, 6, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0288 : BasePool := (.node gPool5p59_pool59_part_0286
    gPool5p59_pool59_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0289 : BasePool := (.leaf ⟨((-5305, 3586, 1402), (-2270,
    -985, -6070), (-3110, -5398, 2039)), 4, 6,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0290 : BasePool := (.leaf ⟨((-55, 3730, -5390), (-5950,
    2233, 1606), (2750, 4906, 3367)), 4, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0291 : BasePool := (.node gPool5p59_pool59_part_0289
    gPool5p59_pool59_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0292 : BasePool := (.node gPool5p59_pool59_part_0288
    gPool5p59_pool59_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0293 : BasePool := (.leaf ⟨((-1225, 6418, 526), (-350,
    -601,
    6518), (6430, 1190, 455)), 4, 6, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0294 : BasePool := (.leaf ⟨((-3305, 5062, -2534), (-2710,
    -3991, -4438), (-4970, -1190, 4105)), 1, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0295 : BasePool := (.node gPool5p59_pool59_part_0293
    gPool5p59_pool59_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0296 : BasePool := (.leaf ⟨((215, 5794, 3058), (-530,
    3065,
    -5770), (-6530, -58, 569)), 4, 6, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0297 : BasePool := (.leaf ⟨((-2935, -5630, 1630), (5770,
    -2455, 1910), (-1030, 2290, 6055)), 4, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0298 : BasePool := (.node gPool5p59_pool59_part_0296
    gPool5p59_pool59_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0299 : BasePool := (.node gPool5p59_pool59_part_0295
    gPool5p59_pool59_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0300 : BasePool := (.node gPool5p59_pool59_part_0292
    gPool5p59_pool59_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0301 : BasePool := (.leaf ⟨((5545, -770, -3410), (1694,
    6185, 1358), (3058, -2030,
    5431)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0302 : BasePool := (.leaf ⟨((3463, -4790, -2834), (-5350,
    -1945, -3250), (1534, 4030,
    -4937)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0303 : BasePool := (.node gPool5p59_pool59_part_0301
    gPool5p59_pool59_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0304 : BasePool := (.leaf ⟨((-3001, 818, -5770), (3470,
    5465, -1030), (4682,
    -3526, -2935)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0305 : BasePool := (.leaf ⟨((1447, -1346, 6250), (-5854,
    2297, 1850), (-2570, -5990,
    -695)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0306 : BasePool := (.node gPool5p59_pool59_part_0304
    gPool5p59_pool59_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0307 : BasePool := (.node gPool5p59_pool59_part_0303
    gPool5p59_pool59_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0308 : BasePool := (.leaf ⟨((-4823, 286, 4430), (-1214,
    -6377, -910),
    (4270, -1490, 4745)), 2, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0309 : BasePool := (.leaf ⟨((2711, -4402, 4030), (-4030,
    -4615, -2330),
    (4402, -1514, -4615)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0310 : BasePool := (.node gPool5p59_pool59_part_0308
    gPool5p59_pool59_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0311 : BasePool := (.leaf ⟨((-2473, 1370, 5914), (4090,
    5095, 530),
    (-4486, 3890, -2777)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0312 : BasePool := (.leaf ⟨((-6185, 70, -2170), (2086,
    -1625, -5998), (-602,
    -6350, 1511)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0313 : BasePool := (.node gPool5p59_pool59_part_0311
    gPool5p59_pool59_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0314 : BasePool := (.node gPool5p59_pool59_part_0310
    gPool5p59_pool59_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0315 : BasePool := (.node gPool5p59_pool59_part_0307
    gPool5p59_pool59_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0316 : BasePool := (.node gPool5p59_pool59_part_0300
    gPool5p59_pool59_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0317 : BasePool := (.node gPool5p59_pool59_part_0285
    gPool5p59_pool59_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0318 : BasePool := (.leaf ⟨((-1895, -4030,
    4810), (-5746, -905, -3022), (2522, -5090, -3271)), 3, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0319 : BasePool := (.leaf ⟨((889, -2902,
    -5810), (2710, 5495, -2330), (5902, -2086, 1945)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0320 : BasePool := (.node gPool5p59_pool59_part_0318
    gPool5p59_pool59_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0321 : BasePool := (.leaf ⟨((1465, 5570,
    -3130), (1982, -3449, -5210), (-6074, 218, -2455)), 4, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0322 : BasePool := (.leaf ⟨((4087, 2066,
    -4690), (2834, 4087, 4270), (4270, -4690, 1655)), 4, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0323 : BasePool := (.node gPool5p59_pool59_part_0321
    gPool5p59_pool59_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0324 : BasePool := (.node gPool5p59_pool59_part_0320
    gPool5p59_pool59_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0325 : BasePool := (.leaf ⟨((1625, -3050, -5570), (6298,
    1511, 1010), (814, -5602, 3305)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0326 : BasePool := (.leaf ⟨((4151,
    -2918, 4150), (4970, 3415, -2570), (-1018, 4774, 4375)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0327 : BasePool := (.node gPool5p59_pool59_part_0325
    gPool5p59_pool59_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0328 : BasePool := (.leaf ⟨((1975,
    4958, 3806), (6050, -2519, 142), (1570, 3470, -5335)), 4, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0329 : BasePool := (.leaf ⟨((-1415, 2954,
    5678), (6070, -1225, 2150), (2030, 5722, -2471)), 4, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0330 : BasePool := (.node gPool5p59_pool59_part_0328
    gPool5p59_pool59_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0331 : BasePool := (.node gPool5p59_pool59_part_0327
    gPool5p59_pool59_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0332 : BasePool := (.node gPool5p59_pool59_part_0324
    gPool5p59_pool59_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0333 : BasePool := (.leaf ⟨((1289, -1498, -6250), (-5110,
    -4105, -70), (-3898, 4886, -1975)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0334 : BasePool := (.leaf ⟨((-1225, 350, -6430), (2302,
    -6089, -770), (-6014, -2402, 1015)), 1, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0335 : BasePool := (.node gPool5p59_pool59_part_0333
    gPool5p59_pool59_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0336 : BasePool := (.leaf ⟨((-3479, -3578, -4250), (5450,
    -1225, -3430), (1078, -5354, 3625)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0337 : BasePool := (.leaf ⟨((2743, -5426, 2450), (-5726,
    -3143, -550), (1630, -1910, -6055)), 2, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0338 : BasePool := (.node gPool5p59_pool59_part_0336
    gPool5p59_pool59_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0339 : BasePool := (.node gPool5p59_pool59_part_0335
    gPool5p59_pool59_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0340 : BasePool := (.leaf ⟨((-5945, -2350, -1450), (-530,
    -2407, 6074), (-2710, 5626, 1993)), 4, 5,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0341 : BasePool := (.leaf ⟨((6503, 746, 350), (-554,
    1897,
    6250), (610, -6230, 1945)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0342 : BasePool := (.node gPool5p59_pool59_part_0340
    gPool5p59_pool59_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0343 : BasePool := (.leaf ⟨((4999, 4118, -1010), (-4090,
    5095, 530), (1118, 226, 6455)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0344 : BasePool := (.leaf ⟨((6055, -550, 2450), (-1030,
    -6377, 1114), (2290, -1414, -5977)), 4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0345 : BasePool := (.node gPool5p59_pool59_part_0343
    gPool5p59_pool59_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0346 : BasePool := (.node gPool5p59_pool59_part_0342
    gPool5p59_pool59_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0347 : BasePool := (.node gPool5p59_pool59_part_0339
    gPool5p59_pool59_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0348 : BasePool := (.node gPool5p59_pool59_part_0332
    gPool5p59_pool59_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0349 : BasePool := (.leaf ⟨((-55, -250, -6550), (6410,
    1367,
    -106), (1370, -6406,
    233)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0350 : BasePool := (.leaf ⟨((-6295, -1370, 1210), (1510,
    -6343, 674), (1030, 926, 6407)), 4,
    6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0351 : BasePool := (.node gPool5p59_pool59_part_0349
    gPool5p59_pool59_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0352 : BasePool := (.leaf ⟨((3095, 2030, 5410), (3710,
    4007,
    -3626), (-4430, 4774, 743)), 2,
    6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0353 : BasePool := (.leaf ⟨((-2935, -2042, 5494), (-3670,
    5431, 58), (-4570, -3050, -3575)), 4, 5, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0354 : BasePool := (.node gPool5p59_pool59_part_0352
    gPool5p59_pool59_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0355 : BasePool := (.node gPool5p59_pool59_part_0351
    gPool5p59_pool59_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0356 : BasePool := (.leaf ⟨((-1625, -4550, -4430), (5570,
    1175, -3250), (3050, -4570, 3575)),
    1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0357 : BasePool := (.leaf ⟨((4437, 4284, -2220), (1020,
    2115, 6120), (4716, -4488, 765)), 0, 4, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0358 : BasePool := (.node gPool5p59_pool59_part_0356
    gPool5p59_pool59_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0359 : BasePool := (.leaf ⟨((3065, 3038, 4934), (-4670,
    -2009, 4138), (3430, -5450, 1225)), 1, 5, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0360 : BasePool := (.leaf ⟨((5495, 1070, 3410), (770,
    5753,
    -3046), (-3490, 2954, 4697)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0361 : BasePool := (.node gPool5p59_pool59_part_0359
    gPool5p59_pool59_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0362 : BasePool := (.node gPool5p59_pool59_part_0358
    gPool5p59_pool59_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0363 : BasePool := (.node gPool5p59_pool59_part_0355
    gPool5p59_pool59_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0364 : BasePool := (.leaf ⟨((-6295, 590, 1730), (-370,
    -6487, 866), (1790, 734, 6263)), 1,
    6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0365 : BasePool := (.leaf ⟨((-3929, 622, 5210), (-4990,
    -2455, -3470), (1622, -6046, 1945)), 2, 4, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0366 : BasePool := (.node gPool5p59_pool59_part_0364
    gPool5p59_pool59_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0367 : BasePool := (.leaf ⟨((3223, -4214, -3850), (1414,
    4873, -4150), (5530, 1210, 3305)), 2, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0368 : BasePool := (.leaf ⟨((985, -370, 6470), (-5458,
    3481,
    1030), (-3494, -5542, 215)), 4, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0369 : BasePool := (.node gPool5p59_pool59_part_0367
    gPool5p59_pool59_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0370 : BasePool := (.node gPool5p59_pool59_part_0366
    gPool5p59_pool59_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0371 : BasePool := (.leaf ⟨((775, -4222, -4954), (-2350,
    4471, -4178), (6070, 2270, -985)), 4, 6,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0372 : BasePool := (.leaf ⟨((-55, 5950, -2750), (4130,
    2167,
    4606), (5090, -1694, -3767)), 4, 5, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0373 : BasePool := (.node gPool5p59_pool59_part_0371
    gPool5p59_pool59_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0374 : BasePool := (.leaf ⟨((-3781, 608, -5320), (-3040,
    -5605, 1520), (-4408, 3344, 3515)), 1, 4,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0375 : BasePool := (.leaf ⟨((-4745, -1490, 4270), (-4090,
    4055, -3130), (-1930, -4930, -3865)), 1, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0376 : BasePool := (.node gPool5p59_pool59_part_0374
    gPool5p59_pool59_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0377 : BasePool := (.node gPool5p59_pool59_part_0373
    gPool5p59_pool59_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0378 : BasePool := (.node gPool5p59_pool59_part_0370
    gPool5p59_pool59_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0379 : BasePool := (.node gPool5p59_pool59_part_0363
    gPool5p59_pool59_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0380 : BasePool := (.node gPool5p59_pool59_part_0348
    gPool5p59_pool59_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0381 : BasePool := (.node gPool5p59_pool59_part_0317
    gPool5p59_pool59_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0382 : BasePool := (.leaf ⟨((-4105, -4970, 1190), (-2030,
    185, -6230), (4690, -4270, -1655)), 3, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0383 : BasePool := (.leaf ⟨((-4059, -4488, 2520), (-5112,
    3141, -2640), (600, -3600, -5445)), 0, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0384 : BasePool := (.node gPool5p59_pool59_part_0382
    gPool5p59_pool59_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0385 : BasePool := (.leaf ⟨((-405, -2844, 5892), (5340,
    3267, 1944), (-3780, 4920, 2115)), 0, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0386 : BasePool := (.leaf ⟨((-185, 4270, -4970), (-2114,
    -4745,
    -3998), (-6202, 1490, 1511)), 1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0387 : BasePool := (.node gPool5p59_pool59_part_0385
    gPool5p59_pool59_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0388 : BasePool := (.node gPool5p59_pool59_part_0384
    gPool5p59_pool59_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0389 : BasePool := (.leaf ⟨((5417, -2506, -2710),
    (3494, 5033, 2330), (1190, -3370, 5495)), 1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0390 : BasePool := (.leaf ⟨((71, 2522, 6050), (-4090,
    4745, -1930), (-5122, -3754, 1625)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0391 : BasePool := (.node gPool5p59_pool59_part_0389
    gPool5p59_pool59_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0392 : BasePool := (.leaf ⟨((-233, 4594, -4670),
    (-3694, 3767, 3890), (5410, 2770, 2455)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0393 : BasePool := (.leaf ⟨((-2473, 5714, -2050), (5986,
    1927, -1850), (-1010, -2570, -5945)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0394 : BasePool := (.node gPool5p59_pool59_part_0392
    gPool5p59_pool59_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0395 : BasePool := (.node gPool5p59_pool59_part_0391
    gPool5p59_pool59_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0396 : BasePool := (.node gPool5p59_pool59_part_0388
    gPool5p59_pool59_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0397 : BasePool := (.leaf ⟨((-743,
    4774, -4430), (3626, 4007, 3710), (5410, -2030, -3095)), 1, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0398 : BasePool := (.leaf ⟨((4745, 4430,
    -910), (-4270, 4823, 1214), (1490, -286, 6377)), 1, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0399 : BasePool := (.node gPool5p59_pool59_part_0397
    gPool5p59_pool59_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0400 : BasePool := (.leaf ⟨((3815, 746,
    -5278), (-1030, -6265, -1630), (-5230, 1778, -3529)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0401 : BasePool := (.leaf ⟨((-295, 3074,
    -5782), (-6530, 295, 490), (490, 5782, 3049)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0402 : BasePool := (.node gPool5p59_pool59_part_0400
    gPool5p59_pool59_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0403 : BasePool := (.node gPool5p59_pool59_part_0399
    gPool5p59_pool59_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0404 : BasePool := (.leaf ⟨((3449,
    5570, -218), (-1982, 1465, 6074), (5210, -3130, 2455)), 2, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0405 : BasePool := (.leaf ⟨((1175, -4570,
    -4550), (-6406, -295, -1358), (742, 4690, -4519)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0406 : BasePool := (.node gPool5p59_pool59_part_0404
    gPool5p59_pool59_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0407 : BasePool := (.leaf ⟨((2233, 3730,
    -4906), (5950, 55, 2750), (1606, -5390, -3367)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0408 : BasePool := (.leaf ⟨((-121, 3530, -5522),
    (1622, -5335, -3446), (-6350, -1430, -775)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0409 : BasePool := (.node gPool5p59_pool59_part_0407
    gPool5p59_pool59_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0410 : BasePool := (.node gPool5p59_pool59_part_0406
    gPool5p59_pool59_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0411 : BasePool := (.node gPool5p59_pool59_part_0403
    gPool5p59_pool59_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0412 : BasePool := (.node gPool5p59_pool59_part_0396
    gPool5p59_pool59_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0413 : BasePool := (.leaf ⟨((-569, -4958, 4250), (1490,
    4055, 4930), (-6358, 1394, 775)), 2, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0414 : BasePool := (.leaf ⟨((-6503, -746, 350), (554,
    -1897,
    6250), (-610, 6230, 1945)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0415 : BasePool := (.node gPool5p59_pool59_part_0413
    gPool5p59_pool59_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0416 : BasePool := (.leaf ⟨((3193, -5174, 2450), (-3626,
    343, 5450), (-4430, -4010, -2695)), 2, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0417 : BasePool := (.leaf ⟨((-1225, 2150, 6070), (5722,
    -2471, 2030), (2954, 5678, -1415)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0418 : BasePool := (.node gPool5p59_pool59_part_0416
    gPool5p59_pool59_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0419 : BasePool := (.node gPool5p59_pool59_part_0415
    gPool5p59_pool59_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0420 : BasePool := (.leaf ⟨((2359, -4862, 3710), (-2050,
    -4375, -4430), (5762, 434, -3095)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0421 : BasePool := (.leaf ⟨((-3815, 70, 5330), (-218,
    -6551,
    -70), (5326, -218, 3815)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0422 : BasePool := (.node gPool5p59_pool59_part_0420
    gPool5p59_pool59_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0423 : BasePool := (.leaf ⟨((4937, -1366, 4090), (-134,
    -6263, -1930), (4310, 1370, -4745)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0424 : BasePool := (.leaf ⟨((-3143, 5074, -2710), (-4274,
    7,
    4970), (3850, 4150, 3305)), 2, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0425 : BasePool := (.node gPool5p59_pool59_part_0423
    gPool5p59_pool59_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0426 : BasePool := (.node gPool5p59_pool59_part_0422
    gPool5p59_pool59_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0427 : BasePool := (.node gPool5p59_pool59_part_0419
    gPool5p59_pool59_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0428 : BasePool := (.leaf ⟨((2039, -1402, 6070), (3110,
    -5305, -2270), (5398, 3586, -985)), 2, 4,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0429 : BasePool := (.leaf ⟨((-4345, 2018, 4474), (610,
    6151,
    -2182), (-4870, -1030, -4265)), 2, 5, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0430 : BasePool := (.node gPool5p59_pool59_part_0428
    gPool5p59_pool59_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0431 : BasePool := (.leaf ⟨((695, -5482, 3526), (790,
    -3449,
    -5518), (6470, 1010, 295)), 2, 6, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0432 : BasePool := (.leaf ⟨((-3625, -1342, -5294),
    (-2350,
    6119, 58), (4930, 1930, -3865)), 2, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0433 : BasePool := (.node gPool5p59_pool59_part_0431
    gPool5p59_pool59_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0434 : BasePool := (.node gPool5p59_pool59_part_0430
    gPool5p59_pool59_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0435 : BasePool := (.leaf ⟨((-2393, 590, -6074), (-5150,
    3305, 2350), (3274, 5630, -743)), 3, 2, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0436 : BasePool := (.leaf ⟨((4409, -4250, -2338), (-4838,
    -3625, -2534), (350, 3430, -5575)), 3, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0437 : BasePool := (.node gPool5p59_pool59_part_0435
    gPool5p59_pool59_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0438 : BasePool := (.leaf ⟨((1511, -1010, -6298), (5602,
    3305, 814), (3050, -5570, 1625)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0439 : BasePool := (.leaf ⟨((-4249, -1730, 4682), (3682,
    3065, 4474), (-3370, 5530, -1015)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0440 : BasePool := (.node gPool5p59_pool59_part_0438
    gPool5p59_pool59_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0441 : BasePool := (.node gPool5p59_pool59_part_0437
    gPool5p59_pool59_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0442 : BasePool := (.node gPool5p59_pool59_part_0434
    gPool5p59_pool59_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0443 : BasePool := (.node gPool5p59_pool59_part_0427
    gPool5p59_pool59_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0444 : BasePool := (.node gPool5p59_pool59_part_0412
    gPool5p59_pool59_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0445 : BasePool := (.leaf ⟨((-4409, 350, -4838), (-2338,
    5575, 2534), (4250,
    3430, -3625)), 3, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0446 : BasePool := (.leaf ⟨((4265, 2182, -4474), (1030,
    -6151, -2018), (-4870, 610,
    -4345)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0447 : BasePool := (.node gPool5p59_pool59_part_0445
    gPool5p59_pool59_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0448 : BasePool := (.leaf ⟨((55, -250, 6550), (6410,
    -1367,
    -106), (1370, 6406,
    233)), 3, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0449 : BasePool := (.leaf ⟨((-905, -5746, 3022), (4030,
    1895, 4810), (-5090, 2522, 3271)),
    3, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0450 : BasePool := (.node gPool5p59_pool59_part_0448
    gPool5p59_pool59_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0451 : BasePool := (.node gPool5p59_pool59_part_0447
    gPool5p59_pool59_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0452 : BasePool := (.leaf ⟨((1415, -6074, 2018), (5770,
    2105, 2290), (-2770, 1282,
    5801)), 3, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0453 : BasePool := (.leaf ⟨((3305, -1730, 5390), (-350,
    6167, 2194), (-5650, -1394,
    3017)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0454 : BasePool := (.node gPool5p59_pool59_part_0452
    gPool5p59_pool59_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0455 : BasePool := (.leaf ⟨((6055, 2510, 70), (-2050,
    5047,
    -3646), (-1450, 3346,
    5447)), 3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0456 : BasePool := (.leaf ⟨((1895, 1870, 5990), (-5570,
    3383, 706), (-2890, -5294, 2567)),
    3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0457 : BasePool := (.node gPool5p59_pool59_part_0455
    gPool5p59_pool59_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0458 : BasePool := (.node gPool5p59_pool59_part_0454
    gPool5p59_pool59_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0459 : BasePool := (.node gPool5p59_pool59_part_0451
    gPool5p59_pool59_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0460 : BasePool := (.leaf ⟨((-4825, 3394, 2858), (-1570,
    -5255, 3590),
    (4150, 1958, 4681)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0461 : BasePool := (.leaf ⟨((4825, -2458, 3694), (4150,
    569,
    -5042), (1570,
    6050, 1975)), 3, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0462 : BasePool := (.node gPool5p59_pool59_part_0460
    gPool5p59_pool59_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0463 : BasePool := (.leaf ⟨((-937, 5770, -2966), (5210,
    2455, 3130), (3866,
    -1910, -4937)), 4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0464 : BasePool := (.leaf ⟨((-1225, 3430, -5450), (4934,
    -3065, -3038), (-4138,
    -4670, -2009)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0465 : BasePool := (.node gPool5p59_pool59_part_0463
    gPool5p59_pool59_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0466 : BasePool := (.node gPool5p59_pool59_part_0462
    gPool5p59_pool59_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0467 : BasePool := (.leaf ⟨((2935, -4570, -3670), (-5494,
    -3575,
    58), (-2042, 3050, -5431)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0468 : BasePool := (.leaf ⟨((-4985, -4030, 1370), (2686,
    -4615, -3802),
    (3302, -2330, 5161)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0469 : BasePool := (.node gPool5p59_pool59_part_0467
    gPool5p59_pool59_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0470 : BasePool := (.leaf ⟨((-937, -530, 6466), (-530,
    -6505, -610),
    (6466, -610, 887)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0471 : BasePool := (.leaf ⟨((5959, -610, -2662), (338,
    6505,
    -734), (2710, 530,
    5945)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0472 : BasePool := (.node gPool5p59_pool59_part_0470
    gPool5p59_pool59_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0473 : BasePool := (.node gPool5p59_pool59_part_0469
    gPool5p59_pool59_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0474 : BasePool := (.node gPool5p59_pool59_part_0466
    gPool5p59_pool59_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0475 : BasePool := (.node gPool5p59_pool59_part_0459
    gPool5p59_pool59_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0476 : BasePool := (.leaf ⟨((889, -2710, -5902), (-2902,
    -5495, 2086), (-5810, 2330, -1945)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0477 : BasePool := (.leaf ⟨((-6089, 350, 2402), (-2302,
    1225,
    -6014), (-770, -6430, -1015)), 4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0478 : BasePool := (.node gPool5p59_pool59_part_0476
    gPool5p59_pool59_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0479 : BasePool := (.leaf ⟨((4823, 4270, -1214), (-4430,
    4745, -910), (286, 1490, 6377)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0480 : BasePool := (.leaf ⟨((-3913, 3934, 3490), (2834,
    -2087,
    5530), (4430, 4810, -455)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0481 : BasePool := (.node gPool5p59_pool59_part_0479
    gPool5p59_pool59_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0482 : BasePool := (.node gPool5p59_pool59_part_0478
    gPool5p59_pool59_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0483 : BasePool := (.leaf ⟨((-425, 6350, -1570), (-3842,
    1031, 5210), (5294, 1258, 3655)), 4, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0484 : BasePool := (.leaf ⟨((4391, 862, -4790), (2350,
    -6025,
    1070), (-4262, -2434, -4345)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0485 : BasePool := (.node gPool5p59_pool59_part_0483
    gPool5p59_pool59_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0486 : BasePool := (.leaf ⟨((-4793, -3526, 2750), (3974,
    -5207, 250), (2050, 1850, 5945)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0487 : BasePool := (.leaf ⟨((-2345, -790, -6070), (-3962,
    -4759,
    2150), (-4666, 4438, 1225)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0488 : BasePool := (.node gPool5p59_pool59_part_0486
    gPool5p59_pool59_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0489 : BasePool := (.node gPool5p59_pool59_part_0485
    gPool5p59_pool59_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0490 : BasePool := (.node gPool5p59_pool59_part_0482
    gPool5p59_pool59_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0491 : BasePool := (.leaf ⟨((-1289, -3898,
    -5110), (6250, -1975, -70), (-1498, -4886, 4105)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0492 : BasePool := (.leaf ⟨((5879, -2522,
    -1430), (1430, 5335, -3530), (2522, 2854, 5335)), 4, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0493 : BasePool := (.node gPool5p59_pool59_part_0491
    gPool5p59_pool59_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0494 : BasePool := (.leaf ⟨((-2233, -806,
    -6110), (3094, -5767, -370), (-5330, -3010, 2345)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0495 : BasePool := (.leaf ⟨((281, 1342,
    -6410), (1570, 6215, 1370), (6358, -1594, -55)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0496 : BasePool := (.node gPool5p59_pool59_part_0494
    gPool5p59_pool59_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0497 : BasePool := (.node gPool5p59_pool59_part_0493
    gPool5p59_pool59_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0498 : BasePool := (.leaf ⟨((2473, 986, 5990), (86,
    -6473,
    1030), (6070, -310, -2455)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0499 : BasePool := (.leaf ⟨((3449,
    -1982, -5210), (5570, 1465, 3130), (218, -6074, 2455)), 4, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0500 : BasePool := (.node gPool5p59_pool59_part_0498
    gPool5p59_pool59_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0501 : BasePool := (.leaf ⟨((695,
    -6470, 790), (6250, 887, 1766), (-1850, 566, 6263)), 4, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0502 : BasePool := (.leaf ⟨((55, -2074, 6218),
    (-5770, 2935, 1030), (-3110, -5482, -1801)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0503 : BasePool := (.node gPool5p59_pool59_part_0501
    gPool5p59_pool59_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0504 : BasePool := (.node gPool5p59_pool59_part_0500
    gPool5p59_pool59_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0505 : BasePool := (.node gPool5p59_pool59_part_0497
    gPool5p59_pool59_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0506 : BasePool := (.node gPool5p59_pool59_part_0490
    gPool5p59_pool59_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0507 : BasePool := (.node gPool5p59_pool59_part_0475
    gPool5p59_pool59_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0508 : BasePool := (.node gPool5p59_pool59_part_0444
    gPool5p59_pool59_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0509 : BasePool := (.node gPool5p59_pool59_part_0381
    gPool5p59_pool59_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p59_pool59_part_0510 : BasePool := (.node gPool5p59_pool59_part_0254
    gPool5p59_pool59_part_0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool5p59_pool59_part_0510

theorem pool59_ok : poolValid 19 23 dirs19 dirs23 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
