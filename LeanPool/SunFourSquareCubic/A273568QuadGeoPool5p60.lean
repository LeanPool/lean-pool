/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool5p60 case. -/
noncomputable abbrev gPool5p60_pool60_part_0000 : BasePool := (.leaf ⟨((-1465, 202, -6386), (-3130,
    5689, 898), (5570, 3250, -1175)), 4, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0001 : BasePool := (.leaf ⟨((2455, 2666, 5462), (-6070,
    775,
    2350), (310, -5938, 2759)), 4, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0002 : BasePool := (.node gPool5p60_pool60_part_0000
    gPool5p60_pool60_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0003 : BasePool := (.leaf ⟨((4117, 644, 5060), (3220,
    4715,
    -3220), (-3956, 4508, 2645)), 4, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0004 : BasePool := (.leaf ⟨((4985, -1030, -4130), (-4030,
    905, -5090),
    (1370, 6410, 55)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0005 : BasePool := (.node gPool5p60_pool60_part_0003
    gPool5p60_pool60_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0006 : BasePool := (.node gPool5p60_pool60_part_0002
    gPool5p60_pool60_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0007 : BasePool := (.leaf ⟨((425, -1570, 6350), (-2206,
    -6025,
    -1342), (6158, -2050, -919)), 1, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0008 : BasePool := (.leaf ⟨((1897, 3430, 5254), (3590,
    -5095, 2030),
    (5146, 2290, -3353)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0009 : BasePool := (.node gPool5p60_pool60_part_0007
    gPool5p60_pool60_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0010 : BasePool := (.leaf ⟨((-1735, -4342, -4594), (4870,
    2119,
    -3842), (4030, -4430, 2665)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0011 : BasePool := (.leaf ⟨((4937, 134, -4310), (1366,
    -6263, 1370),
    (-4090, -1930, -4745)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0012 : BasePool := (.node gPool5p60_pool60_part_0010
    gPool5p60_pool60_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0013 : BasePool := (.node gPool5p60_pool60_part_0009
    gPool5p60_pool60_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0014 : BasePool := (.node gPool5p60_pool60_part_0006
    gPool5p60_pool60_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0015 : BasePool := (.leaf ⟨((-5945, -2662, -734),
    (-2710, 5959, 338), (530, 610, -6505)), 3, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0016 : BasePool := (.leaf ⟨((695, -1850, -6250), (-5990,
    2297, -1346), (2570, 5854, -1447)), 3, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0017 : BasePool := (.node gPool5p60_pool60_part_0015
    gPool5p60_pool60_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0018 : BasePool := (.leaf ⟨((-6025, 1570, 2050), (1906,
    6215, 842), (-1742, 1370, -6169)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0019 : BasePool := (.leaf ⟨((1975, -70, -6250), (2374,
    -6055,
    818), (-5782, -2510, -1799)), 4, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0020 : BasePool := (.node gPool5p60_pool60_part_0018
    gPool5p60_pool60_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0021 : BasePool := (.node gPool5p60_pool60_part_0017
    gPool5p60_pool60_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0022 : BasePool := (.leaf ⟨((2759, 4270, 4138),
    (-5362, -185, 3766), (2570, -4970, 3415)), 4, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0023 : BasePool := (.leaf ⟨((-1945, -1622, 6046),
    (-5210, 3929, -622), (-3470, -4990, -2455)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0024 : BasePool := (.node gPool5p60_pool60_part_0022
    gPool5p60_pool60_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0025 : BasePool := (.leaf ⟨((4135, 2662,
    -4334), (-4730, -41, -4538), (-1870, 5990, 1895)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0026 : BasePool := (.leaf ⟨((-4715, 644, 4508),
    (3220, -4117, 3956), (3220, 5060, 2645)), 4, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0027 : BasePool := (.node gPool5p60_pool60_part_0025
    gPool5p60_pool60_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0028 : BasePool := (.node gPool5p60_pool60_part_0024
    gPool5p60_pool60_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0029 : BasePool := (.node gPool5p60_pool60_part_0021
    gPool5p60_pool60_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0030 : BasePool := (.node gPool5p60_pool60_part_0014
    gPool5p60_pool60_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0031 : BasePool := (.leaf ⟨((2345, 3370, -5110), (-790,
    5593, 3326), (6070, -574, 2407)), 3, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0032 : BasePool := (.leaf ⟨((-4087, -2834, 4270), (2066,
    4087, 4690), (-4690, 4270, -1655)), 4, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0033 : BasePool := (.node gPool5p60_pool60_part_0031
    gPool5p60_pool60_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0034 : BasePool := (.leaf ⟨((5465, -3394, -1258), (-2770,
    -2455, -5410), (2330, 5042, -3481)), 1, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0035 : BasePool := (.leaf ⟨((-5353, -470, 3754), (1930,
    5255, 3410), (-3254, 3890, -4153)), 4, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0036 : BasePool := (.node gPool5p60_pool60_part_0034
    gPool5p60_pool60_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0037 : BasePool := (.node gPool5p60_pool60_part_0033
    gPool5p60_pool60_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0038 : BasePool := (.leaf ⟨((6295, -1030, -1510), (-1654,
    -905, -6278), (778, 6410, -1129)), 4, 3, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0039 : BasePool := (.leaf ⟨((2645, 5612, -2116), (5980,
    -2645, 460), (-460, -2116, -6187)), 1, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0040 : BasePool := (.node gPool5p60_pool60_part_0038
    gPool5p60_pool60_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0041 : BasePool := (.leaf ⟨((2345, -6110, 370), (790,
    695,
    6470), (-6070, -2270, 985)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0042 : BasePool := (.leaf ⟨((-5445, -2640, 2520), (-3600,
    3141, -4488), (600, -5112, -4059)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0043 : BasePool := (.node gPool5p60_pool60_part_0041
    gPool5p60_pool60_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0044 : BasePool := (.node gPool5p60_pool60_part_0040
    gPool5p60_pool60_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0045 : BasePool := (.node gPool5p60_pool60_part_0037
    gPool5p60_pool60_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0046 : BasePool := (.leaf ⟨((-6055, -550, -2450), (-1910,
    -3143, 5426), (-1630, 5726,
    2743)), 2, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0047 : BasePool := (.leaf ⟨((3305, 3170, 4690), (-5650,
    2183, 2506), (-350, -5306, 3833)),
    2, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0048 : BasePool := (.node gPool5p60_pool60_part_0046
    gPool5p60_pool60_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0049 : BasePool := (.leaf ⟨((3815, -4858, 2194), (-1030,
    -3319, -5558), (5230, 2890,
    -2695)), 2, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0050 : BasePool := (.leaf ⟨((55, -2750, -5950), (-5390,
    3367, -1606), (3730, 4906,
    -2233)), 2, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0051 : BasePool := (.node gPool5p60_pool60_part_0049
    gPool5p60_pool60_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0052 : BasePool := (.node gPool5p60_pool60_part_0048
    gPool5p60_pool60_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0053 : BasePool := (.leaf ⟨((2441, 1210, -5962), (-1738,
    6295, 566),
    (5830, 1370, 2665)), 3, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0054 : BasePool := (.leaf ⟨((2743, -1630, 5726), (-2450,
    -6055, -550), (5426,
    -1910, -3143)), 4, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0055 : BasePool := (.node gPool5p60_pool60_part_0053
    gPool5p60_pool60_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0056 : BasePool := (.leaf ⟨((-4601, -1510, 4418), (-2582,
    -4345, -4174),
    (3890, -4670, 2455)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0057 : BasePool := (.leaf ⟨((-3655, 4730, -2690), (-5210,
    -3977, 86), (-1570,
    2186, 5977)), 2, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0058 : BasePool := (.node gPool5p60_pool60_part_0056
    gPool5p60_pool60_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0059 : BasePool := (.node gPool5p60_pool60_part_0055
    gPool5p60_pool60_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0060 : BasePool := (.node gPool5p60_pool60_part_0052
    gPool5p60_pool60_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0061 : BasePool := (.node gPool5p60_pool60_part_0045
    gPool5p60_pool60_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0062 : BasePool := (.node gPool5p60_pool60_part_0030
    gPool5p60_pool60_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0063 : BasePool := (.leaf ⟨((-4873, 4150,
    1414), (1210, 3305, -5530), (-4214, -3850, -3223)), 4, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0064 : BasePool := (.leaf ⟨((3095, 4870,
    -3110), (-5626, 1735, -2882), (-1318, 4030, 4999)), 4, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0065 : BasePool := (.node gPool5p60_pool60_part_0063
    gPool5p60_pool60_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0066 : BasePool := (.leaf ⟨((2809,
    2290, -5462), (5762, -2455, 1934), (-1370, -5630, -3065)), 1, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0067 : BasePool := (.leaf ⟨((1655, 4270,
    -4690), (4690, -4087, -2066), (-4270, -2834, -4087)), 3, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0068 : BasePool := (.node gPool5p60_pool60_part_0066
    gPool5p60_pool60_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0069 : BasePool := (.node gPool5p60_pool60_part_0065
    gPool5p60_pool60_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0070 : BasePool := (.leaf ⟨((-2105, -4090, 4670), (5990,
    -2633, 394), (1630, 4394, 4583)), 4, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0071 : BasePool := (.leaf ⟨((3843,
    5076, 1560), (2220, -3285, 5220), (4824, -2532, -3645)), 0, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0072 : BasePool := (.node gPool5p60_pool60_part_0070
    gPool5p60_pool60_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0073 : BasePool := (.leaf ⟨((679,
    1078, -6430), (-6490, -505, -770), (-622, 6446, 1015)), 2, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0074 : BasePool := (.leaf ⟨((2777, -3890,
    -4486), (-530, -5095, 4090), (-5914, -1370, -2473)), 3, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0075 : BasePool := (.node gPool5p60_pool60_part_0073
    gPool5p60_pool60_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0076 : BasePool := (.node gPool5p60_pool60_part_0072
    gPool5p60_pool60_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0077 : BasePool := (.node gPool5p60_pool60_part_0069
    gPool5p60_pool60_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0078 : BasePool := (.leaf ⟨((455, 4810, 4430), (1802,
    -4361,
    4550), (6286, 902, -1625)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0079 : BasePool := (.leaf ⟨((-2585, -5770, 1730), (1546,
    -2455, -5878), (5822, -1910, 2329)), 4, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0080 : BasePool := (.node gPool5p60_pool60_part_0078
    gPool5p60_pool60_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0081 : BasePool := (.leaf ⟨((-5335, -770, 3730), (-1966,
    6055, -1562), (-3262, -2390, -5159)), 4, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0082 : BasePool := (.leaf ⟨((-1895, -3670, 5090), (5570,
    1465, 3130), (-2890, 5230, 2695)), 4, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0083 : BasePool := (.node gPool5p60_pool60_part_0081
    gPool5p60_pool60_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0084 : BasePool := (.node gPool5p60_pool60_part_0080
    gPool5p60_pool60_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0085 : BasePool := (.leaf ⟨((985, 2830, -5830), (-706,
    -5815, -2942), (-6442, 1070, -569)), 2, 3,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0086 : BasePool := (.leaf ⟨((1559, 250, -6362), (-4262,
    -4825, -1234), (-4730, 4430, -985)), 4, 3, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0087 : BasePool := (.node gPool5p60_pool60_part_0085
    gPool5p60_pool60_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0088 : BasePool := (.leaf ⟨((3767, 3694, 3890), (-4594,
    -233, 4670), (2770, -5410, 2455)), 3, 4, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0089 : BasePool := (.leaf ⟨((-4345, -3190, 3730), (-778,
    -4471, -4730), (4846, -3578, 2585)), 2, 4, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0090 : BasePool := (.node gPool5p60_pool60_part_0088
    gPool5p60_pool60_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0091 : BasePool := (.node gPool5p60_pool60_part_0087
    gPool5p60_pool60_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0092 : BasePool := (.node gPool5p60_pool60_part_0084
    gPool5p60_pool60_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0093 : BasePool := (.node gPool5p60_pool60_part_0077
    gPool5p60_pool60_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0094 : BasePool := (.leaf ⟨((4345, 4670, -1510), (-4570,
    4585, 1030), (1790,
    370, 6295)), 4, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0095 : BasePool := (.leaf ⟨((-3017, 4906, -3130), (5306,
    3767, 790), (2390, -2170,
    -5705)), 2, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0096 : BasePool := (.node gPool5p60_pool60_part_0094
    gPool5p60_pool60_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0097 : BasePool := (.leaf ⟨((-4087, -4270, -2834),
    (-4690,
    1655, 4270), (-2066,
    4690, -4087)), 2, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0098 : BasePool := (.leaf ⟨((4293, 2976, 3960), (-4320,
    -315, 4920), (2424, -5832,
    1755)), 0, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0099 : BasePool := (.node gPool5p60_pool60_part_0097
    gPool5p60_pool60_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0100 : BasePool := (.node gPool5p60_pool60_part_0096
    gPool5p60_pool60_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0101 : BasePool := (.leaf ⟨((-5417, -394, -3670), (-3194,
    3767, 4310),
    (1850, 5350, -3305)), 4, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0102 : BasePool := (.leaf ⟨((-5095, -3590, 2030), (-3890,
    5255, -470),
    (-1370, -1570, -6215)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0103 : BasePool := (.node gPool5p60_pool60_part_0101
    gPool5p60_pool60_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0104 : BasePool := (.leaf ⟨((-3555, -5460, -720), (5364,
    -3627,
    1020), (-1248, -36, 6435)), 0, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0105 : BasePool := (.leaf ⟨((-185, 4270, 4970), (-5362,
    2759, -2570),
    (-3766, -4138, 3415)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0106 : BasePool := (.node gPool5p60_pool60_part_0104
    gPool5p60_pool60_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0107 : BasePool := (.node gPool5p60_pool60_part_0103
    gPool5p60_pool60_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0108 : BasePool := (.node gPool5p60_pool60_part_0100
    gPool5p60_pool60_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0109 : BasePool := (.leaf ⟨((217, -770, 6506),
    (-3410, 5545, 770), (-5594, -3410, -217)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0110 : BasePool := (.leaf ⟨((-5767, -370, 3094), (-3010,
    2345, -5330), (-806, -6110, -2233)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0111 : BasePool := (.node gPool5p60_pool60_part_0109
    gPool5p60_pool60_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0112 : BasePool := (.leaf ⟨((2935, 4570, -3670), (5494,
    -3575, -58), (-2042, -3050, -5431)), 2, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0113 : BasePool := (.leaf ⟨((6265, 1030, -1630), (-746,
    -3815,
    -5278), (-1778, 5230, -3529)), 2, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0114 : BasePool := (.node gPool5p60_pool60_part_0112
    gPool5p60_pool60_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0115 : BasePool := (.node gPool5p60_pool60_part_0111
    gPool5p60_pool60_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0116 : BasePool := (.leaf ⟨((-3815, 3370, 4130),
    (-3254, -5495, 1478), (4222, -1190, 4871)), 2, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0117 : BasePool := (.leaf ⟨((-1465, -3670, 5230),
    (-5846, 2935, 422), (-2578, -4570, -3929)), 2, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0118 : BasePool := (.node gPool5p60_pool60_part_0116
    gPool5p60_pool60_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0119 : BasePool := (.leaf ⟨((-5161, -2710,
    2998), (502, -5255, -3886), (4010, -2830, 4345)), 2, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0120 : BasePool := (.leaf ⟨((-1625, -4430, 4550),
    (6286, -455, 1802), (-902, 4810, 4361)), 2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0121 : BasePool := (.node gPool5p60_pool60_part_0119
    gPool5p60_pool60_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0122 : BasePool := (.node gPool5p60_pool60_part_0118
    gPool5p60_pool60_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0123 : BasePool := (.node gPool5p60_pool60_part_0115
    gPool5p60_pool60_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0124 : BasePool := (.node gPool5p60_pool60_part_0108
    gPool5p60_pool60_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0125 : BasePool := (.node gPool5p60_pool60_part_0093
    gPool5p60_pool60_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0126 : BasePool := (.node gPool5p60_pool60_part_0062
    gPool5p60_pool60_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0127 : BasePool := (.leaf ⟨((1625, 5570, -3050), (814,
    -3305, -5602), (-6298, 1010, -1511)), 2, 3,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0128 : BasePool := (.leaf ⟨((985, 370, 6470), (1826,
    -6295,
    82), (6218, 1790, -1049)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0129 : BasePool := (.node gPool5p60_pool60_part_0127
    gPool5p60_pool60_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0130 : BasePool := (.leaf ⟨((-3991, -2710, 4438), (5062,
    -3305, 2534), (1190, 4970, 4105)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0131 : BasePool := (.leaf ⟨((-4409, 3262, 3590), (-4690,
    -4105, -2030), (1238, -3934, 5095)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0132 : BasePool := (.node gPool5p60_pool60_part_0130
    gPool5p60_pool60_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0133 : BasePool := (.node gPool5p60_pool60_part_0129
    gPool5p60_pool60_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0134 : BasePool := (.leaf ⟨((-3095, 1318, -5626), (3110,
    -4999, -2882), (-4870, -4030, 1735)), 2,
    5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0135 : BasePool := (.leaf ⟨((-2105, 1630, 5990), (4670,
    4583, 394), (-4090, 4394, -2633)), 2, 5, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0136 : BasePool := (.node gPool5p60_pool60_part_0134
    gPool5p60_pool60_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0137 : BasePool := (.leaf ⟨((-775, -442, -6494), (4250,
    4919, -842), (4930, -4310, -295)), 2, 6, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0138 : BasePool := (.leaf ⟨((-2105, -470, -6190), (-5770,
    -2263, 2134), (-2290, 6134, 313)), 2, 6, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0139 : BasePool := (.node gPool5p60_pool60_part_0137
    gPool5p60_pool60_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0140 : BasePool := (.node gPool5p60_pool60_part_0136
    gPool5p60_pool60_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0141 : BasePool := (.node gPool5p60_pool60_part_0133
    gPool5p60_pool60_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0142 : BasePool := (.leaf ⟨((1945, 1414, 6098), (6230,
    185,
    -2030), (-610, 6398,
    -1289)), 2, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0143 : BasePool := (.leaf ⟨((-4825, 250, 4430), (4262,
    -1559, 4730), (1234, 6362, 985)),
    3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0144 : BasePool := (.node gPool5p60_pool60_part_0142
    gPool5p60_pool60_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0145 : BasePool := (.leaf ⟨((5977, -1114, -2450), (1414,
    6377, 550), (2290, -1030, 6055)),
    3, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0146 : BasePool := (.leaf ⟨((1399, -5518, 3250), (-530,
    -3415, -5570), (6382, 926, -1175)), 3, 1,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0147 : BasePool := (.node gPool5p60_pool60_part_0145
    gPool5p60_pool60_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0148 : BasePool := (.node gPool5p60_pool60_part_0144
    gPool5p60_pool60_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0149 : BasePool := (.leaf ⟨((-1609, 238, 6350), (3410,
    -5495, 1070), (5362, 3566,
    1225)), 3, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0150 : BasePool := (.leaf ⟨((-71, -4090, 5122), (-2522,
    4745, 3754), (-6050, -1930,
    -1625)), 3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0151 : BasePool := (.node gPool5p60_pool60_part_0149
    gPool5p60_pool60_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0152 : BasePool := (.leaf ⟨((-3689, 470, 5398), (-1802,
    -6265, -686), (5110, -1870,
    3655)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0153 : BasePool := (.leaf ⟨((3943, 1070, -5126), (-3410,
    -4345, -3530), (-3974, 4790,
    -2057)), 3, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0154 : BasePool := (.node gPool5p60_pool60_part_0152
    gPool5p60_pool60_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0155 : BasePool := (.node gPool5p60_pool60_part_0151
    gPool5p60_pool60_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0156 : BasePool := (.node gPool5p60_pool60_part_0148
    gPool5p60_pool60_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0157 : BasePool := (.node gPool5p60_pool60_part_0141
    gPool5p60_pool60_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0158 : BasePool := (.leaf ⟨((5815, -1930, -2330), (2554,
    425, 6022), (-1622, -6250, 1129)), 3, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0159 : BasePool := (.leaf ⟨((2263, 3890, -4766), (-5650,
    -695,
    -3250), (-2434, 5230, 3113)), 3, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0160 : BasePool := (.node gPool5p60_pool60_part_0158
    gPool5p60_pool60_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0161 : BasePool := (.leaf ⟨((2935, -4570, 3670), (-5494,
    -3575, -58), (2042, -3050, -5431)), 3, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0162 : BasePool := (.leaf ⟨((377, 3190, 5714), (-1430,
    -5545,
    3190), (6386, -1430, 377)), 3, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0163 : BasePool := (.node gPool5p60_pool60_part_0161
    gPool5p60_pool60_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0164 : BasePool := (.node gPool5p60_pool60_part_0160
    gPool5p60_pool60_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0165 : BasePool := (.leaf ⟨((-3655, 1870, -5110),
    (686, 6265, 1802), (5398, 470, -3689)), 3, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0166 : BasePool := (.leaf ⟨((-3655, -4730, 2690), (2966,
    985, 5762), (-4562, 4430, 1591)), 3, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0167 : BasePool := (.node gPool5p60_pool60_part_0165
    gPool5p60_pool60_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0168 : BasePool := (.leaf ⟨((7, -4150, 5074), (4970,
    -3305, -2710), (4274, 3850, 3143)), 3, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0169 : BasePool := (.leaf ⟨((-697, 2170, 6146), (5110,
    -3655,
    1870), (4046, 4990, -1303)), 3, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0170 : BasePool := (.node gPool5p60_pool60_part_0168
    gPool5p60_pool60_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0171 : BasePool := (.node gPool5p60_pool60_part_0167
    gPool5p60_pool60_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0172 : BasePool := (.node gPool5p60_pool60_part_0164
    gPool5p60_pool60_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0173 : BasePool := (.leaf ⟨((4871, -1478,
    4130), (-1190, 5495, 3370), (-4222, -3254, 3815)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0174 : BasePool := (.leaf ⟨((2167, 1694, 5950),
    (4606, 3767, -2750), (-4130, 5090, 55)), 3, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0175 : BasePool := (.node gPool5p60_pool60_part_0173
    gPool5p60_pool60_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0176 : BasePool := (.leaf ⟨((-6295, -590, 1730),
    (-1822, 2521, -5770), (-146, -6022, -2585)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0177 : BasePool := (.leaf ⟨((3305, 2710, 4970),
    (-5062, 3991, 1190), (-2534, -4438, 4105)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0178 : BasePool := (.node gPool5p60_pool60_part_0176
    gPool5p60_pool60_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0179 : BasePool := (.node gPool5p60_pool60_part_0175
    gPool5p60_pool60_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0180 : BasePool := (.leaf ⟨((-3415,
    -530, 5570), (-5518, 1399, -3250), (-926, -6382, -1175)), 3, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0181 : BasePool := (.leaf ⟨((775, -1762,
    -6266), (-6350, -1591, -338), (-1430, 6110, -1895)), 3, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0182 : BasePool := (.node gPool5p60_pool60_part_0180
    gPool5p60_pool60_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0183 : BasePool := (.leaf ⟨((-6295, 82,
    1826), (-1790, 1049, -6218), (-370, -6470, -985)), 3, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0184 : BasePool := (.leaf ⟨((-2455, 5878,
    -1546), (1910, 2329, 5822), (5770, 1730, -2585)), 3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0185 : BasePool := (.node gPool5p60_pool60_part_0183
    gPool5p60_pool60_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0186 : BasePool := (.node gPool5p60_pool60_part_0182
    gPool5p60_pool60_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0187 : BasePool := (.node gPool5p60_pool60_part_0179
    gPool5p60_pool60_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0188 : BasePool := (.node gPool5p60_pool60_part_0172
    gPool5p60_pool60_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0189 : BasePool := (.node gPool5p60_pool60_part_0157
    gPool5p60_pool60_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0190 : BasePool := (.leaf ⟨((-1945, 5902, -2086), (5810,
    889, -2902), (-2330, -2710, -5495)), 3, 6,
    1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0191 : BasePool := (.leaf ⟨((1415, -3638, -5266), (5770,
    -1609, 2662), (-2770, -5210, 2855)), 3, 6, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0192 : BasePool := (.node gPool5p60_pool60_part_0190
    gPool5p60_pool60_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0193 : BasePool := (.leaf ⟨((-3065, 3386, 4702), (1370,
    -4745, 4310), (5630, 2998, 1511)), 3, 6, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0194 : BasePool := (.leaf ⟨((6025, -1070, -2350), (-2434,
    -4345, -4262), (-862, 4790, -4391)), 2, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0195 : BasePool := (.node gPool5p60_pool60_part_0193
    gPool5p60_pool60_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0196 : BasePool := (.node gPool5p60_pool60_part_0192
    gPool5p60_pool60_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0197 : BasePool := (.leaf ⟨((-3529, 3778, -4030), (-3890,
    -5095, -1370), (-3922, 1654,
    4985)), 3, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0198 : BasePool := (.leaf ⟨((-2585, 3730, 4730), (2078,
    -4279, 4510), (5654, 3278, 505)),
    2, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0199 : BasePool := (.node gPool5p60_pool60_part_0197
    gPool5p60_pool60_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0200 : BasePool := (.leaf ⟨((-6501, -720, 432), (-720,
    3045,
    -5760), (432, -5760, -3099)),
    0, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0201 : BasePool := (.leaf ⟨((-675, -1680, -6300), (4032,
    -5085, 924), (-5124, -3780, 1557)), 0, 3,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0202 : BasePool := (.node gPool5p60_pool60_part_0200
    gPool5p60_pool60_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0203 : BasePool := (.node gPool5p60_pool60_part_0199
    gPool5p60_pool60_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0204 : BasePool := (.node gPool5p60_pool60_part_0196
    gPool5p60_pool60_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0205 : BasePool := (.leaf ⟨((-5447, 2854, 2270), (1654,
    -1703, 6110), (3250,
    5650, 695)), 2, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0206 : BasePool := (.leaf ⟨((-1591, -1762, -6110),
    (-6350,
    775, 1430), (338, 6266,
    -1895)), 2, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0207 : BasePool := (.node gPool5p60_pool60_part_0205
    gPool5p60_pool60_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0208 : BasePool := (.leaf ⟨((5495, -238, -3566), (-3410,
    1609, -5362), (1070,
    6350, 1225)), 2, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0209 : BasePool := (.leaf ⟨((-2057, 3374, 5230), (1826,
    5593, -2890), (-5950, 550,
    -2695)), 3, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0210 : BasePool := (.node gPool5p60_pool60_part_0208
    gPool5p60_pool60_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0211 : BasePool := (.node gPool5p60_pool60_part_0207
    gPool5p60_pool60_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0212 : BasePool := (.leaf ⟨((-4601, 2582, -3890), (1510,
    -4345, -4670),
    (-4418, -4174, 2455)), 3, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0213 : BasePool := (.leaf ⟨((-5095, 3590, -2030), (3890,
    5255, -470), (1370,
    -1570, -6215)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0214 : BasePool := (.node gPool5p60_pool60_part_0212
    gPool5p60_pool60_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0215 : BasePool := (.leaf ⟨((3045, 5040, -2880), (-4176,
    -357, -5040),
    (-4032, 4176, 3045)), 0, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0216 : BasePool := (.leaf ⟨((775, 1762, 6266), (6350,
    -1591,
    -338), (1430,
    6110, -1895)), 2, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0217 : BasePool := (.node gPool5p60_pool60_part_0215
    gPool5p60_pool60_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0218 : BasePool := (.node gPool5p60_pool60_part_0214
    gPool5p60_pool60_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0219 : BasePool := (.node gPool5p60_pool60_part_0211
    gPool5p60_pool60_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0220 : BasePool := (.node gPool5p60_pool60_part_0204
    gPool5p60_pool60_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0221 : BasePool := (.leaf ⟨((3655, 2170, -4990),
    (-5110, -697, -4046), (-1870, 6146, 1303)), 2, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0222 : BasePool := (.leaf ⟨((2777, 5914, 530), (4486,
    -2473, 4090), (3890, -1370, -5095)), 3, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0223 : BasePool := (.node gPool5p60_pool60_part_0221
    gPool5p60_pool60_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0224 : BasePool := (.leaf ⟨((6237, 1884, -720),
    (-1980, 6165, -1020), (384, 1188, 6435)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0225 : BasePool := (.leaf ⟨((5161, 3802, 1370), (-2330,
    4615, -4030), (-3302, 2686, 4985)), 2, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0226 : BasePool := (.node gPool5p60_pool60_part_0224
    gPool5p60_pool60_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0227 : BasePool := (.node gPool5p60_pool60_part_0223
    gPool5p60_pool60_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0228 : BasePool := (.leaf ⟨((743, -3274,
    -5630), (-6074, -2393, 590), (-2350, 5150, -3305)), 2, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0229 : BasePool := (.leaf ⟨((-5545, 1694,
    3058), (770, 6185, -2030), (-3410, -1358, -5431)), 2, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0230 : BasePool := (.node gPool5p60_pool60_part_0228
    gPool5p60_pool60_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0231 : BasePool := (.leaf ⟨((5273, 3886,
    -250), (-3614, 4727, -2750), (-1450, 2350, 5945)), 3, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0232 : BasePool := (.leaf ⟨((-6215, 470, -2030),
    (2038, 41, -6230), (-434, -6538, -185)), 3, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0233 : BasePool := (.node gPool5p60_pool60_part_0231
    gPool5p60_pool60_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0234 : BasePool := (.node gPool5p60_pool60_part_0230
    gPool5p60_pool60_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0235 : BasePool := (.node gPool5p60_pool60_part_0227
    gPool5p60_pool60_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0236 : BasePool := (.leaf ⟨((2777,
    -5914, -530), (-4486, -2473, 4090), (-3890, -1370, -5095)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0237 : BasePool := (.leaf ⟨((-4825,
    -250, -4430), (-4262, -1559, 4730), (-1234, 6362, 985)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0238 : BasePool := (.node gPool5p60_pool60_part_0236
    gPool5p60_pool60_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0239 : BasePool := (.leaf ⟨((4395, -3060, -3780), (180,
    -4989, 4248), (-4860, -2952, -3261)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0240 : BasePool := (.leaf ⟨((195, -5544, -3492), (-3960,
    -2883, 4356), (-5220, 1980, -3435)), 0, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0241 : BasePool := (.node gPool5p60_pool60_part_0239
    gPool5p60_pool60_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0242 : BasePool := (.node gPool5p60_pool60_part_0238
    gPool5p60_pool60_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0243 : BasePool := (.leaf ⟨((-4601, -2582, 3890), (-1510,
    -4345, -4670), (4418, -4174, 2455)), 2, 4, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0244 : BasePool := (.leaf ⟨((-679, 1922, -6230), (6350,
    -1225, -1070), (-1478, -6146, -1735)), 2, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0245 : BasePool := (.node gPool5p60_pool60_part_0243
    gPool5p60_pool60_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0246 : BasePool := (.leaf ⟨((-3305, 5530, -1210), (-3850,
    -3223, -4214), (-4150, -1414, 4873)), 2, 5, 2,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0247 : BasePool := (.leaf ⟨((2105, -4090, -4670), (-5990,
    -2633, -394), (-1630, 4394, -4583)), 2, 5, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0248 : BasePool := (.node gPool5p60_pool60_part_0246
    gPool5p60_pool60_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0249 : BasePool := (.node gPool5p60_pool60_part_0245
    gPool5p60_pool60_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0250 : BasePool := (.node gPool5p60_pool60_part_0242
    gPool5p60_pool60_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0251 : BasePool := (.node gPool5p60_pool60_part_0235
    gPool5p60_pool60_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0252 : BasePool := (.node gPool5p60_pool60_part_0220
    gPool5p60_pool60_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0253 : BasePool := (.node gPool5p60_pool60_part_0189
    gPool5p60_pool60_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0254 : BasePool := (.node gPool5p60_pool60_part_0126
    gPool5p60_pool60_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0255 : BasePool := (.leaf ⟨((-1415, 1246, 6278),
    (-2030, -6185, 770), (6070, -1778, 1721)), 2, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0256 : BasePool := (.leaf ⟨((-1591, 1762, 6110), (6350,
    775, 1430), (-338, 6266, -1895)), 3, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0257 : BasePool := (.node gPool5p60_pool60_part_0255
    gPool5p60_pool60_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0258 : BasePool := (.leaf ⟨((-4601, 4418, 1510), (-3890,
    -2455, -4670), (-2582, -4174, 4345)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0259 : BasePool := (.leaf ⟨((3655, -2170, 4990), (5110,
    -697, -4046), (1870, 6146, 1303)), 3, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0260 : BasePool := (.node gPool5p60_pool60_part_0258
    gPool5p60_pool60_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0261 : BasePool := (.node gPool5p60_pool60_part_0257
    gPool5p60_pool60_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0262 : BasePool := (.leaf ⟨((-3815, 3254, 4222),
    (-3370, -5495, 1190), (4130, -1478, 4871)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0263 : BasePool := (.leaf ⟨((4345, -2998, 3886), (4010,
    5161, -502), (-2830, 2710, 5255)), 3, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0264 : BasePool := (.node gPool5p60_pool60_part_0262
    gPool5p60_pool60_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0265 : BasePool := (.leaf ⟨((-4105, -2534, -4438),
    (4970, -3305, -2710), (-1190, -5062, 3991)), 3, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0266 : BasePool := (.leaf ⟨((-233, 3694, -5410),
    (-4594, 3767, 2770), (4670, 3890, 2455)), 2, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0267 : BasePool := (.node gPool5p60_pool60_part_0265
    gPool5p60_pool60_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0268 : BasePool := (.node gPool5p60_pool60_part_0264
    gPool5p60_pool60_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0269 : BasePool := (.node gPool5p60_pool60_part_0261
    gPool5p60_pool60_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0270 : BasePool := (.leaf ⟨((4395, 3060, 3780), (-180,
    -4989, 4248), (4860, -2952, -3261)), 0, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0271 : BasePool := (.leaf ⟨((-2393, -3274, -5150), (6074,
    -743, -2350), (590, -5630, 3305)), 3, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0272 : BasePool := (.node gPool5p60_pool60_part_0270
    gPool5p60_pool60_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0273 : BasePool := (.leaf ⟨((407, -5074, -4130), (-5074,
    -2857, 3010), (-4130, 3010, -4105)), 2, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0274 : BasePool := (.leaf ⟨((-455, 4810, -4430), (6110,
    1895, 1430), (2330, -4030, -4615)), 1, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0275 : BasePool := (.node gPool5p60_pool60_part_0273
    gPool5p60_pool60_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0276 : BasePool := (.node gPool5p60_pool60_part_0272
    gPool5p60_pool60_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0277 : BasePool := (.leaf ⟨((-695, 5650, 3250), (-1850,
    -3305, 5350), (6250, -350, 1945)), 1, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0278 : BasePool := (.leaf ⟨((-695, -5650, -3250), (1850,
    -3305, 5350), (-6250, -350, 1945)), 4, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0279 : BasePool := (.node gPool5p60_pool60_part_0277
    gPool5p60_pool60_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0280 : BasePool := (.leaf ⟨((-1323, 36, 6420), (5340,
    3645,
    1080), (-3564, 5448, -765)), 0, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0281 : BasePool := (.leaf ⟨((-2205, -2220, 5760), (972,
    -6165, -2004), (6096, 180, 2403)), 0, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0282 : BasePool := (.node gPool5p60_pool60_part_0280
    gPool5p60_pool60_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0283 : BasePool := (.node gPool5p60_pool60_part_0279
    gPool5p60_pool60_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0284 : BasePool := (.node gPool5p60_pool60_part_0276
    gPool5p60_pool60_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0285 : BasePool := (.node gPool5p60_pool60_part_0269
    gPool5p60_pool60_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0286 : BasePool := (.leaf ⟨((-3481, -1258, -5410),
    (-2330,
    -5465, 2770), (-5042,
    3394, 2455)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0287 : BasePool := (.leaf ⟨((-3353, 5146, 2290), (5254,
    1897, 3430), (2030, 3590,
    -5095)), 1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0288 : BasePool := (.node gPool5p60_pool60_part_0286
    gPool5p60_pool60_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0289 : BasePool := (.leaf ⟨((-1175, 3250, -5570), (-898,
    -5689, -3130), (-6386,
    202, 1465)), 1, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0290 : BasePool := (.leaf ⟨((1367, 5606, 3110), (-2794,
    3383, -4870), (-5770, -310,
    3095)), 1, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0291 : BasePool := (.node gPool5p60_pool60_part_0289
    gPool5p60_pool60_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0292 : BasePool := (.node gPool5p60_pool60_part_0288
    gPool5p60_pool60_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0293 : BasePool := (.leaf ⟨((-6377, 1414, 550), (-1114,
    -5977, 2450),
    (1030, 2290, 6055)), 1, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0294 : BasePool := (.leaf ⟨((-6377, 1030, 1114), (550,
    6055,
    -2450), (-1414,
    -2290, -5977)), 1, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0295 : BasePool := (.node gPool5p60_pool60_part_0293
    gPool5p60_pool60_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0296 : BasePool := (.leaf ⟨((4103, 146, -5110), (-146,
    6553,
    70), (5110,
    70, 4105)), 1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0297 : BasePool := (.leaf ⟨((-695, -5990, -2570), (-6518,
    649, 250), (26, 2582, -6025)),
    1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0298 : BasePool := (.node gPool5p60_pool60_part_0296
    gPool5p60_pool60_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0299 : BasePool := (.node gPool5p60_pool60_part_0295
    gPool5p60_pool60_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0300 : BasePool := (.node gPool5p60_pool60_part_0292
    gPool5p60_pool60_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0301 : BasePool := (.leaf ⟨((-6025, -250, 2570), (-698,
    6439, -1010),
    (-2486, -1202, -5945)), 1, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0302 : BasePool := (.leaf ⟨((-6089, 1498, 1910), (-1030,
    -6265, 1630),
    (2198, 1214, 6055)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0303 : BasePool := (.node gPool5p60_pool60_part_0301
    gPool5p60_pool60_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0304 : BasePool := (.leaf ⟨((-4249, -3682, 3370), (-1730,
    -3065,
    -5530), (4682, -4474, 1015)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0305 : BasePool := (.leaf ⟨((2183, -2506, 5650), (-5306,
    -3833, 350),
    (3170, -4690, -3305)), 2, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0306 : BasePool := (.node gPool5p60_pool60_part_0304
    gPool5p60_pool60_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0307 : BasePool := (.node gPool5p60_pool60_part_0303
    gPool5p60_pool60_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0308 : BasePool := (.leaf ⟨((695, -790, -6470), (5482,
    -3449, 1010), (-3526, -5518, 295)), 2, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0309 : BasePool := (.leaf ⟨((4039, 2902, -4270), (790,
    -5705,
    -3130), (-5102, 1414, -3865)), 2, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0310 : BasePool := (.node gPool5p60_pool60_part_0308
    gPool5p60_pool60_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0311 : BasePool := (.leaf ⟨((-569, 2458, 6050), (4150,
    4825,
    -1570), (-5042, 3694, -1975)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0312 : BasePool := (.leaf ⟨((-4039, -4570, -2402), (3098,
    -4585,
    3514), (-4130, 1030, 4985)), 2, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0313 : BasePool := (.node gPool5p60_pool60_part_0311
    gPool5p60_pool60_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0314 : BasePool := (.node gPool5p60_pool60_part_0310
    gPool5p60_pool60_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0315 : BasePool := (.node gPool5p60_pool60_part_0307
    gPool5p60_pool60_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0316 : BasePool := (.node gPool5p60_pool60_part_0300
    gPool5p60_pool60_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0317 : BasePool := (.node gPool5p60_pool60_part_0285
    gPool5p60_pool60_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0318 : BasePool := (.leaf ⟨((-3481, -4090, -3758), (3242,
    2105, -5294), (4510, -4670, 905)), 2, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0319 : BasePool := (.leaf ⟨((377, -3190, -5714), (1430,
    -5545, 3190), (-6386, -1430, 377)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0320 : BasePool := (.node gPool5p60_pool60_part_0318
    gPool5p60_pool60_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0321 : BasePool := (.leaf ⟨((-4073, 2830, 4286), (1790,
    -4345, 4570), (4814, 4010, 1927)), 2, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0322 : BasePool := (.leaf ⟨((4585, 1030, -4570), (-3514,
    4985, -2402), (3098, 4130, 4039)), 2, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0323 : BasePool := (.node gPool5p60_pool60_part_0321
    gPool5p60_pool60_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0324 : BasePool := (.node gPool5p60_pool60_part_0320
    gPool5p60_pool60_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0325 : BasePool := (.leaf ⟨((-4135, -1870, -4730), (4334,
    1895, -4538), (2662, -5990, 41)), 2, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0326 : BasePool := (.leaf ⟨((-2057, -3374, -5230),
    (-1826,
    5593, -2890), (5950, 550, -2695)), 2, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0327 : BasePool := (.node gPool5p60_pool60_part_0325
    gPool5p60_pool60_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0328 : BasePool := (.leaf ⟨((-3337, -2434, -5090),
    (-3166,
    -4087, 4030), (-4670, 4510, 905)), 2, 4, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0329 : BasePool := (.leaf ⟨((3943, 526, 5210), (2974,
    5143,
    -2770), (-4310, 4030, 2855)), 2, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0330 : BasePool := (.node gPool5p60_pool60_part_0328
    gPool5p60_pool60_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0331 : BasePool := (.node gPool5p60_pool60_part_0327
    gPool5p60_pool60_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0332 : BasePool := (.node gPool5p60_pool60_part_0324
    gPool5p60_pool60_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0333 : BasePool := (.leaf ⟨((-3529, -3778, 4030), (3890,
    -5095, -1370), (3922, 1654, 4985)),
    2, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0334 : BasePool := (.leaf ⟨((-3655, 5210, 1570), (-4730,
    -3977, 2186), (2690, 86, 5977)), 2, 6, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0335 : BasePool := (.node gPool5p60_pool60_part_0333
    gPool5p60_pool60_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0336 : BasePool := (.leaf ⟨((905, -1030, -6410), (-6490,
    -313, -866), (-170, 6466, -1063)), 2, 6, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0337 : BasePool := (.leaf ⟨((-3383, 5606, 310), (-2794,
    -1367, -5770), (-4870, -3110, 3095)), 3, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0338 : BasePool := (.node gPool5p60_pool60_part_0336
    gPool5p60_pool60_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0339 : BasePool := (.node gPool5p60_pool60_part_0335
    gPool5p60_pool60_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0340 : BasePool := (.leaf ⟨((1447, 1346, 6250), (5854,
    2297,
    -1850), (-2570, 5990, -695)), 3, 1, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0341 : BasePool := (.leaf ⟨((2537, 1666, 5810), (-6034,
    1063, 2330), (-350, -6250, 1945)), 3, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0342 : BasePool := (.node gPool5p60_pool60_part_0340
    gPool5p60_pool60_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0343 : BasePool := (.leaf ⟨((4073, -1790, 4814), (2830,
    -4345, -4010), (4286, 4570, -1927)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0344 : BasePool := (.leaf ⟨((-775, 4930, 4250), (6494,
    295,
    842), (442, 4310, -4919)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0345 : BasePool := (.node gPool5p60_pool60_part_0343
    gPool5p60_pool60_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0346 : BasePool := (.node gPool5p60_pool60_part_0342
    gPool5p60_pool60_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0347 : BasePool := (.node gPool5p60_pool60_part_0339
    gPool5p60_pool60_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0348 : BasePool := (.node gPool5p60_pool60_part_0332
    gPool5p60_pool60_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0349 : BasePool := (.leaf ⟨((905, 1030, 6410), (6490,
    -313,
    -866), (170, 6466, -1063)), 3,
    6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0350 : BasePool := (.leaf ⟨((-1225, -3578, 5354), (-5450,
    3479, 1078), (-3430, -4250, -3625)), 3, 6,
    20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0351 : BasePool := (.node gPool5p60_pool60_part_0349
    gPool5p60_pool60_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0352 : BasePool := (.leaf ⟨((-3305, 3110, 4730), (4618,
    4649, 170), (-3274, 3418, -4535)), 4, 1,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0353 : BasePool := (.leaf ⟨((-407, -826, -6490), (-826,
    6457, -770), (6490, 770, -505)), 4, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0354 : BasePool := (.node gPool5p60_pool60_part_0352
    gPool5p60_pool60_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0355 : BasePool := (.node gPool5p60_pool60_part_0351
    gPool5p60_pool60_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0356 : BasePool := (.leaf ⟨((455, 3490, 5530), (5858,
    -2681,
    1210), (2906, 4858, -3305)), 4, 1, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0357 : BasePool := (.leaf ⟨((-2519, 4958, 3470), (-6050,
    -1975, -1570), (-142, -3806, 5335)), 4, 1, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0358 : BasePool := (.node gPool5p60_pool60_part_0356
    gPool5p60_pool60_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0359 : BasePool := (.leaf ⟨((-4583, 3506, 3110), (-4306,
    -1433, -4730), (-1850, -5350, 3305)), 4, 1,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0360 : BasePool := (.leaf ⟨((553, -4546, -4690), (146,
    -4697, 4570), (-6530, -490, -295)), 4, 1, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0361 : BasePool := (.node gPool5p60_pool60_part_0359
    gPool5p60_pool60_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0362 : BasePool := (.node gPool5p60_pool60_part_0358
    gPool5p60_pool60_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0363 : BasePool := (.node gPool5p60_pool60_part_0355
    gPool5p60_pool60_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0364 : BasePool := (.leaf ⟨((2759, -2570, 5362), (-4138,
    3415, 3766), (-4270, -4970,
    -185)), 4, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0365 : BasePool := (.leaf ⟨((-1975, 70, 6250), (4886,
    4105,
    1498), (-3898, 5110, -1289)),
    4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0366 : BasePool := (.node gPool5p60_pool60_part_0364
    gPool5p60_pool60_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0367 : BasePool := (.leaf ⟨((217, 770, 6506), (3410,
    5545,
    -770), (-5594, 3410, -217)), 4,
    2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0368 : BasePool := (.leaf ⟨((2521, -5770, -1822), (6022,
    2585, 146), (590, -1730, 6295)), 4, 2, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0369 : BasePool := (.node gPool5p60_pool60_part_0367
    gPool5p60_pool60_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0370 : BasePool := (.node gPool5p60_pool60_part_0366
    gPool5p60_pool60_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0371 : BasePool := (.leaf ⟨((5161, 1370, -3802), (-3302,
    4985, -2686), (2330, 4030, 4615)),
    4, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0372 : BasePool := (.leaf ⟨((-3529, 4030, 3778), (3922,
    4985, -1654), (-3890, 1370, -5095)), 4, 2,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0373 : BasePool := (.node gPool5p60_pool60_part_0371
    gPool5p60_pool60_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0374 : BasePool := (.leaf ⟨((167, 5770, 3106), (6550,
    -55,
    -250), (-194, 3110, -5767)), 4, 2,
    19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0375 : BasePool := (.leaf ⟨((5641, -3130, -1162), (3338,
    5335, 1834), (70, -2170, 6185)), 4, 2, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0376 : BasePool := (.node gPool5p60_pool60_part_0374
    gPool5p60_pool60_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0377 : BasePool := (.node gPool5p60_pool60_part_0373
    gPool5p60_pool60_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0378 : BasePool := (.node gPool5p60_pool60_part_0370
    gPool5p60_pool60_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0379 : BasePool := (.node gPool5p60_pool60_part_0363
    gPool5p60_pool60_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0380 : BasePool := (.node gPool5p60_pool60_part_0348
    gPool5p60_pool60_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0381 : BasePool := (.node gPool5p60_pool60_part_0317
    gPool5p60_pool60_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0382 : BasePool := (.leaf ⟨((-3353, -5146, -2290),
    (-5254,
    1897, 3430), (-2030, 3590, -5095)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0383 : BasePool := (.leaf ⟨((1639, 4298, 4670), (4150,
    -4375,
    2570), (4802, 2314, -3815)), 4, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0384 : BasePool := (.node gPool5p60_pool60_part_0382
    gPool5p60_pool60_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0385 : BasePool := (.leaf ⟨((1945, -610, 6230), (-6098,
    1289,
    2030), (-1414, -6398, -185)), 4, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0386 : BasePool := (.leaf ⟨((-3929, -2578, -4570), (5230,
    -1465,
    -3670), (422, -5846, 2935)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0387 : BasePool := (.node gPool5p60_pool60_part_0385
    gPool5p60_pool60_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0388 : BasePool := (.node gPool5p60_pool60_part_0384
    gPool5p60_pool60_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0389 : BasePool := (.leaf ⟨((-2455, 3394, -5042),
    (-2770, -5465, -2330), (-5410, 1258, 3481)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0390 : BasePool := (.leaf ⟨((1895, 4030, 4810),
    (-4030, 4633, -2294), (-4810, -2294, 3817)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0391 : BasePool := (.node gPool5p60_pool60_part_0389
    gPool5p60_pool60_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0392 : BasePool := (.leaf ⟨((6147, -2196,
    600), (-2220, -6165, 180), (504, -372, -6525)), 0, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0393 : BasePool := (.leaf ⟨((-3625, -4838, 2534),
    (-4250, 4409, 2338), (-3430, -350, -5575)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0394 : BasePool := (.node gPool5p60_pool60_part_0392
    gPool5p60_pool60_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0395 : BasePool := (.node gPool5p60_pool60_part_0391
    gPool5p60_pool60_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0396 : BasePool := (.node gPool5p60_pool60_part_0388
    gPool5p60_pool60_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0397 : BasePool := (.leaf ⟨((1945, -5210, 3470), (1622,
    3929, 4990), (-6046, -622, 2455)), 2, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0398 : BasePool := (.leaf ⟨((-3383, -5606, -310), (2794,
    -1367, -5770), (4870, -3110, 3095)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0399 : BasePool := (.node gPool5p60_pool60_part_0397
    gPool5p60_pool60_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0400 : BasePool := (.leaf ⟨((1945, -4790, -4030), (-4618,
    1751, -4310), (4226, 4118, -2855)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0401 : BasePool := (.leaf ⟨((-4745, -4310, 1370), (2998,
    -1511, 5630), (-3386, 4702, 3065)), 2, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0402 : BasePool := (.node gPool5p60_pool60_part_0400
    gPool5p60_pool60_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0403 : BasePool := (.node gPool5p60_pool60_part_0399
    gPool5p60_pool60_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0404 : BasePool := (.leaf ⟨((-4105, 2534, 4438), (-4970,
    -3305, -2710), (1190, -5062, 3991)), 2, 6,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0405 : BasePool := (.leaf ⟨((-3575, -302, 5486), (-3250,
    -5161, -2402), (4430, -4030, 2665)), 2, 6, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0406 : BasePool := (.node gPool5p60_pool60_part_0404
    gPool5p60_pool60_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0407 : BasePool := (.leaf ⟨((-5465, 1030, 3470), (2770,
    -2855, 5210), (2330, 5810, 1945)), 2, 0, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0408 : BasePool := (.leaf ⟨((-3815, 5230, 1030), (5278,
    3529, 1630), (746, 1778, -6265)), 1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0409 : BasePool := (.node gPool5p60_pool60_part_0407
    gPool5p60_pool60_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0410 : BasePool := (.node gPool5p60_pool60_part_0406
    gPool5p60_pool60_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0411 : BasePool := (.node gPool5p60_pool60_part_0403
    gPool5p60_pool60_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0412 : BasePool := (.node gPool5p60_pool60_part_0396
    gPool5p60_pool60_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0413 : BasePool := (.leaf ⟨((-1175, -3250, 5570), (898,
    -5689, -3130), (6386, 202,
    1465)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0414 : BasePool := (.leaf ⟨((-985, 3494, 5458), (6470,
    215,
    1030), (370, 5542, -3481)), 2,
    6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0415 : BasePool := (.node gPool5p60_pool60_part_0413
    gPool5p60_pool60_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0416 : BasePool := (.leaf ⟨((1591, 4562, 4430), (-2690,
    -3655, 4730), (5762, -2966, 985)), 4,
    4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0417 : BasePool := (.leaf ⟨((-3555, 5460, 720), (-5364,
    -3627, 1020), (1248, -36, 6435)), 0, 1, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0418 : BasePool := (.node gPool5p60_pool60_part_0416
    gPool5p60_pool60_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0419 : BasePool := (.node gPool5p60_pool60_part_0415
    gPool5p60_pool60_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0420 : BasePool := (.leaf ⟨((4871, 1478, -4130), (1190,
    5495, 3370), (4222, -3254, 3815)), 2,
    1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0421 : BasePool := (.leaf ⟨((-6295, 590, -1730), (1822,
    2521, -5770), (146, -6022, -2585)), 2, 1, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0422 : BasePool := (.node gPool5p60_pool60_part_0420
    gPool5p60_pool60_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0423 : BasePool := (.leaf ⟨((2167, -1694, -5950), (-4606,
    3767, -2750), (4130, 5090, 55)), 2, 1, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0424 : BasePool := (.leaf ⟨((-3415, 530, -5570), (5518,
    1399, -3250), (926, -6382, -1175)), 2, 1, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0425 : BasePool := (.node gPool5p60_pool60_part_0423
    gPool5p60_pool60_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0426 : BasePool := (.node gPool5p60_pool60_part_0422
    gPool5p60_pool60_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0427 : BasePool := (.node gPool5p60_pool60_part_0419
    gPool5p60_pool60_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0428 : BasePool := (.leaf ⟨((3305, -2710, -4970), (5062,
    3991, 1190), (2534, -4438,
    4105)), 2, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0429 : BasePool := (.leaf ⟨((-3655, 4730, -2690), (-2966,
    985, 5762), (4562, 4430, 1591)),
    2, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0430 : BasePool := (.node gPool5p60_pool60_part_0428
    gPool5p60_pool60_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0431 : BasePool := (.leaf ⟨((-3655, -1870, 5110), (-686,
    6265, 1802), (-5398, 470,
    -3689)), 2, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0432 : BasePool := (.leaf ⟨((7, 4150, -5074), (-4970,
    -3305,
    -2710), (-4274, 3850,
    3143)), 2, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0433 : BasePool := (.node gPool5p60_pool60_part_0431
    gPool5p60_pool60_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0434 : BasePool := (.node gPool5p60_pool60_part_0430
    gPool5p60_pool60_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0435 : BasePool := (.leaf ⟨((-697, -2170, -6146), (-5110,
    -3655, 1870),
    (-4046, 4990, -1303)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0436 : BasePool := (.leaf ⟨((-71, 4090, -5122), (2522,
    4745,
    3754), (6050,
    -1930, -1625)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0437 : BasePool := (.node gPool5p60_pool60_part_0435
    gPool5p60_pool60_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0438 : BasePool := (.leaf ⟨((-3689, -470, -5398), (1802,
    -6265, -686),
    (-5110, -1870, 3655)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0439 : BasePool := (.leaf ⟨((2263, -3890, 4766), (5650,
    -695, -3250),
    (2434, 5230, 3113)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0440 : BasePool := (.node gPool5p60_pool60_part_0438
    gPool5p60_pool60_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0441 : BasePool := (.node gPool5p60_pool60_part_0437
    gPool5p60_pool60_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0442 : BasePool := (.node gPool5p60_pool60_part_0434
    gPool5p60_pool60_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0443 : BasePool := (.node gPool5p60_pool60_part_0427
    gPool5p60_pool60_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0444 : BasePool := (.node gPool5p60_pool60_part_0412
    gPool5p60_pool60_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0445 : BasePool := (.leaf ⟨((5815,
    1930, 2330), (-2554, 425, 6022), (1622, -6250, 1129)), 2, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0446 : BasePool := (.leaf ⟨((3943, -1070,
    5126), (3410, -4345, -3530), (3974, 4790, -2057)), 2, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0447 : BasePool := (.node gPool5p60_pool60_part_0445
    gPool5p60_pool60_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0448 : BasePool := (.leaf ⟨((5977,
    1114, 2450), (-1414, 6377, 550), (-2290, -1030, 6055)), 2, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0449 : BasePool := (.leaf ⟨((-1609, -238,
    -6350), (-3410, -5495, 1070), (-5362, 3566, 1225)), 2, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0450 : BasePool := (.node gPool5p60_pool60_part_0448
    gPool5p60_pool60_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0451 : BasePool := (.node gPool5p60_pool60_part_0447
    gPool5p60_pool60_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0452 : BasePool := (.leaf ⟨((1399, 5518, -3250), (530,
    -3415, -5570), (-6382, 926, -1175)), 2, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0453 : BasePool := (.leaf ⟨((-6295, -82, -1826), (1790,
    1049, -6218), (370, -6470, -985)), 2, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0454 : BasePool := (.node gPool5p60_pool60_part_0452
    gPool5p60_pool60_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0455 : BasePool := (.leaf ⟨((-2455, -5878, 1546), (-1910,
    2329, 5822), (-5770, 1730, -2585)), 2, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0456 : BasePool := (.leaf ⟨((1415, 3638, 5266), (-5770,
    -1609, 2662), (2770, -5210, 2855)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0457 : BasePool := (.node gPool5p60_pool60_part_0455
    gPool5p60_pool60_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0458 : BasePool := (.node gPool5p60_pool60_part_0454
    gPool5p60_pool60_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0459 : BasePool := (.node gPool5p60_pool60_part_0451
    gPool5p60_pool60_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0460 : BasePool := (.leaf ⟨((-1945, -5902, 2086), (-5810,
    889, -2902), (2330, -2710, -5495)), 2, 6,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0461 : BasePool := (.leaf ⟨((-3065, -3386, -4702),
    (-1370,
    -4745, 4310), (-5630, 2998, 1511)), 2, 6, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0462 : BasePool := (.node gPool5p60_pool60_part_0460
    gPool5p60_pool60_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0463 : BasePool := (.leaf ⟨((-4409, -3262, -3590), (4690,
    -4105, -2030), (-1238, -3934, 5095)), 3, 1,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0464 : BasePool := (.leaf ⟨((1625, -5570, 3050), (-814,
    -3305, -5602), (6298, 1010, -1511)), 3, 2, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0465 : BasePool := (.node gPool5p60_pool60_part_0463
    gPool5p60_pool60_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0466 : BasePool := (.node gPool5p60_pool60_part_0462
    gPool5p60_pool60_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0467 : BasePool := (.leaf ⟨((-1625, 4430, -4550), (-6286,
    -455, 1802), (902, 4810, 4361)),
    3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0468 : BasePool := (.leaf ⟨((-5161, 2710, -2998), (-502,
    -5255, -3886), (-4010, -2830, 4345)), 3,
    2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0469 : BasePool := (.node gPool5p60_pool60_part_0467
    gPool5p60_pool60_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0470 : BasePool := (.leaf ⟨((985, -370, -6470), (-1826,
    -6295, 82), (-6218, 1790, -1049)), 3,
    2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0471 : BasePool := (.leaf ⟨((-3991, 2710, -4438), (-5062,
    -3305, 2534), (-1190, 4970, 4105)), 3, 2,
    20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0472 : BasePool := (.node gPool5p60_pool60_part_0470
    gPool5p60_pool60_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0473 : BasePool := (.node gPool5p60_pool60_part_0469
    gPool5p60_pool60_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0474 : BasePool := (.node gPool5p60_pool60_part_0466
    gPool5p60_pool60_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0475 : BasePool := (.node gPool5p60_pool60_part_0459
    gPool5p60_pool60_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0476 : BasePool := (.leaf ⟨((-5767, 370, -3094), (3010,
    2345, -5330),
    (806, -6110, -2233)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0477 : BasePool := (.leaf ⟨((217, 770, -6506), (3410,
    5545,
    770), (5594,
    -3410, -217)), 3, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0478 : BasePool := (.node gPool5p60_pool60_part_0476
    gPool5p60_pool60_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0479 : BasePool := (.leaf ⟨((-3815, -3370, -4130), (3254,
    -5495, 1478),
    (-4222, -1190, 4871)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0480 : BasePool := (.leaf ⟨((6265, -1030, 1630), (746,
    -3815, -5278), (1778,
    5230, -3529)), 3, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0481 : BasePool := (.node gPool5p60_pool60_part_0479
    gPool5p60_pool60_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0482 : BasePool := (.node gPool5p60_pool60_part_0478
    gPool5p60_pool60_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0483 : BasePool := (.leaf ⟨((-1465, 3670, -5230), (5846,
    2935, 422),
    (2578, -4570, -3929)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0484 : BasePool := (.leaf ⟨((-185, -4270, -4970), (5362,
    2759, -2570),
    (3766, -4138, 3415)), 3, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0485 : BasePool := (.node gPool5p60_pool60_part_0483
    gPool5p60_pool60_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0486 : BasePool := (.leaf ⟨((-2105, -1630, -5990),
    (-4670,
    4583, 394),
    (4090, 4394, -2633)), 3, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0487 : BasePool := (.leaf ⟨((-3095, -1318, 5626), (-3110,
    -4999, -2882),
    (4870, -4030, 1735)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0488 : BasePool := (.node gPool5p60_pool60_part_0486
    gPool5p60_pool60_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0489 : BasePool := (.node gPool5p60_pool60_part_0485
    gPool5p60_pool60_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0490 : BasePool := (.node gPool5p60_pool60_part_0482
    gPool5p60_pool60_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0491 : BasePool := (.leaf ⟨((-2105, 470, 6190),
    (5770, -2263, 2134), (2290, 6134, 313)), 3, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0492 : BasePool := (.leaf ⟨((-775, 442, 6494), (-4250,
    4919, -842), (-4930, -4310, -295)), 3, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0493 : BasePool := (.node gPool5p60_pool60_part_0491
    gPool5p60_pool60_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0494 : BasePool := (.leaf ⟨((1945, -1414, -6098),
    (-6230, 185, -2030), (610, 6398, -1289)), 3, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0495 : BasePool := (.leaf ⟨((3045, -5040, 2880), (4176,
    -357, -5040), (4032, 4176, 3045)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0496 : BasePool := (.node gPool5p60_pool60_part_0494
    gPool5p60_pool60_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0497 : BasePool := (.node gPool5p60_pool60_part_0493
    gPool5p60_pool60_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0498 : BasePool := (.leaf ⟨((-6215, -470, 2030),
    (-2038, 41, -6230), (434, -6538, -185)), 2, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0499 : BasePool := (.leaf ⟨((5161, -3802, -1370), (2330,
    4615, -4030), (3302, 2686, 4985)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0500 : BasePool := (.node gPool5p60_pool60_part_0498
    gPool5p60_pool60_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0501 : BasePool := (.leaf ⟨((743, 3274, 5630), (6074,
    -2393, 590), (2350, 5150, -3305)), 3, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0502 : BasePool := (.leaf ⟨((6237, -1884, 720), (1980,
    6165,
    -1020), (-384, 1188, 6435)), 0, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0503 : BasePool := (.node gPool5p60_pool60_part_0501
    gPool5p60_pool60_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0504 : BasePool := (.node gPool5p60_pool60_part_0500
    gPool5p60_pool60_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0505 : BasePool := (.node gPool5p60_pool60_part_0497
    gPool5p60_pool60_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0506 : BasePool := (.node gPool5p60_pool60_part_0490
    gPool5p60_pool60_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0507 : BasePool := (.node gPool5p60_pool60_part_0475
    gPool5p60_pool60_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0508 : BasePool := (.node gPool5p60_pool60_part_0444
    gPool5p60_pool60_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0509 : BasePool := (.node gPool5p60_pool60_part_0381
    gPool5p60_pool60_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p60_pool60_part_0510 : BasePool := (.node gPool5p60_pool60_part_0254
    gPool5p60_pool60_part_0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool5p60_pool60_part_0510

theorem pool60_ok : poolValid 19 23 dirs19 dirs23 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
