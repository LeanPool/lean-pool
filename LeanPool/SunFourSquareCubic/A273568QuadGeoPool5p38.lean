/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool5p38 case. -/
noncomputable abbrev gPool5p38_pool38_part_0000 : BasePool := (.leaf ⟨((-99, -1260, -6432), (-6540,
    -405, 180), (-432, 6420, -1251)), 0, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0001 : BasePool := (.leaf ⟨((-405, 4860, -4380), (-5340,
    -2781,
    -2592), (-3780, 3408, 4131)), 0, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0002 : BasePool := (.node gPool5p38_pool38_part_0000
    gPool5p38_pool38_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0003 : BasePool := (.leaf ⟨((5047, 2050, 3646), (-2510,
    6055, 70), (-3346, -1450, 5447)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0004 : BasePool := (.leaf ⟨((5209, -2570, -3038), (3962,
    3815,
    3566), (370, -4670, 4585)), 1, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0005 : BasePool := (.node gPool5p38_pool38_part_0003
    gPool5p38_pool38_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0006 : BasePool := (.node gPool5p38_pool38_part_0002
    gPool5p38_pool38_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0007 : BasePool := (.leaf ⟨((-695, 3250, 5650), (2270,
    5447, -2854), (-6110, 1654, -1703)), 1, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0008 : BasePool := (.leaf ⟨((55, -6410, -1370), (250,
    -1367,
    6406), (-6550, -106, 233)), 1, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0009 : BasePool := (.node gPool5p38_pool38_part_0007
    gPool5p38_pool38_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0010 : BasePool := (.leaf ⟨((-4745, -1490, 4270), (-910,
    6377,
    1214), (-4430, 286, -4823)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0011 : BasePool := (.leaf ⟨((2455, 1402, 5914), (-5990,
    1639, 2098),
    (-1030, -6190, 1895)), 1, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0012 : BasePool := (.node gPool5p38_pool38_part_0010
    gPool5p38_pool38_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0013 : BasePool := (.node gPool5p38_pool38_part_0009
    gPool5p38_pool38_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0014 : BasePool := (.node gPool5p38_pool38_part_0006
    gPool5p38_pool38_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0015 : BasePool := (.leaf ⟨((2455, 4990, -3470),
    (-5630, 457, -3326), (-2290, 4226, 4457)), 1, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0016 : BasePool := (.leaf ⟨((-4585, -1918, 4274),
    (4670, -1399, 4382), (-370, 6110, 2345)), 1, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0017 : BasePool := (.node gPool5p38_pool38_part_0015
    gPool5p38_pool38_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0018 : BasePool := (.leaf ⟨((-505, -4510, 4730),
    (-4510, -3193, -3526), (4730, -3526, -2857)), 1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0019 : BasePool := (.leaf ⟨((3815, 3566, 3962),
    (-4670, 4585, 370), (-2570, -3038, 5209)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0020 : BasePool := (.node gPool5p38_pool38_part_0018
    gPool5p38_pool38_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0021 : BasePool := (.node gPool5p38_pool38_part_0017
    gPool5p38_pool38_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0022 : BasePool := (.leaf ⟨((-4055,
    -1394, -4958), (4930, 775, -4250), (1490, -6358, 569)), 1, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0023 : BasePool := (.leaf ⟨((-2935, 3170,
    4930), (-5858, -1769, -2350), (194, -5458, 3625)), 2, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0024 : BasePool := (.node gPool5p38_pool38_part_0022
    gPool5p38_pool38_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0025 : BasePool := (.leaf ⟨((-1337,
    5134, -3850), (6334, 1687, 50), (1030, -3710, -5305)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0026 : BasePool := (.leaf ⟨((-841, 5762,
    3010), (-3010, 2345, -5330), (-5762, -2066, 2345)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0027 : BasePool := (.node gPool5p38_pool38_part_0025
    gPool5p38_pool38_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0028 : BasePool := (.node gPool5p38_pool38_part_0024
    gPool5p38_pool38_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0029 : BasePool := (.node gPool5p38_pool38_part_0021
    gPool5p38_pool38_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0030 : BasePool := (.node gPool5p38_pool38_part_0014
    gPool5p38_pool38_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0031 : BasePool := (.leaf ⟨((3689, 1802, 5110), (470,
    -6265,
    1870), (5398, -686, -3655)), 2, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0032 : BasePool := (.leaf ⟨((-343, 3626, -5450), (-5174,
    3193, 2450), (4010, 4430, 2695)), 2, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0033 : BasePool := (.node gPool5p38_pool38_part_0031
    gPool5p38_pool38_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0034 : BasePool := (.leaf ⟨((5593, -1826, -2890), (-3374,
    -2057, -5230), (550, 5950, -2695)), 2, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0035 : BasePool := (.leaf ⟨((-5161, -1630, -3698), (3998,
    -2935, -4286), (-590, -5630, 3305)), 2, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0036 : BasePool := (.node gPool5p38_pool38_part_0034
    gPool5p38_pool38_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0037 : BasePool := (.node gPool5p38_pool38_part_0033
    gPool5p38_pool38_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0038 : BasePool := (.leaf ⟨((2695, 5230, -2890), (2194,
    -3815, -4858), (-5558, 1030, -3319)), 2, 2,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0039 : BasePool := (.leaf ⟨((1415, -2770, 5770), (-5266,
    2855, 2662), (-3638, -5210, -1609)), 2, 2, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0040 : BasePool := (.node gPool5p38_pool38_part_0038
    gPool5p38_pool38_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0041 : BasePool := (.leaf ⟨((599, 5390, 3682), (6482,
    -55,
    -974), (-770, 3730, -5335)), 2, 2, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0042 : BasePool := (.leaf ⟨((5705, -1246, -2978), (3170,
    3305, 4690), (610, -5522, 3479)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0043 : BasePool := (.node gPool5p38_pool38_part_0041
    gPool5p38_pool38_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0044 : BasePool := (.node gPool5p38_pool38_part_0040
    gPool5p38_pool38_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0045 : BasePool := (.node gPool5p38_pool38_part_0037
    gPool5p38_pool38_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0046 : BasePool := (.leaf ⟨((4745, 2114, -3998), (-4270,
    185, -4970), (-1490, 6202, 1511)),
    2, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0047 : BasePool := (.leaf ⟨((2695, 550, -5950), (2890,
    5593,
    1826), (5230, -3374, 2057)), 2, 6, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0048 : BasePool := (.node gPool5p38_pool38_part_0046
    gPool5p38_pool38_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0049 : BasePool := (.leaf ⟨((-695, -3890, -5230), (-5650,
    -2263, 2434), (-3250, 4766, -3113)), 2, 6,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0050 : BasePool := (.leaf ⟨((1735, -4870, 4030), (-4342,
    2119, 4430), (-4594, -3842, -2665)), 3, 1, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0051 : BasePool := (.node gPool5p38_pool38_part_0049
    gPool5p38_pool38_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0052 : BasePool := (.node gPool5p38_pool38_part_0048
    gPool5p38_pool38_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0053 : BasePool := (.leaf ⟨((1625, -6050, -1930), (5122,
    71,
    4090), (-3754, -2522, 4745)),
    3, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0054 : BasePool := (.leaf ⟨((4615, -2686, 3802), (4030,
    4985, -1370), (-2330, 3302, 5161)), 3, 5,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0055 : BasePool := (.node gPool5p38_pool38_part_0053
    gPool5p38_pool38_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0056 : BasePool := (.leaf ⟨((5495, 2902, -2086), (2710,
    -889, 5902), (2330, -5810, -1945)), 3, 6,
    3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0057 : BasePool := (.leaf ⟨((3065, -3038, 4934), (4670,
    -2009, -4138), (3430, 5450, 1225)), 3, 6, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0058 : BasePool := (.node gPool5p38_pool38_part_0056
    gPool5p38_pool38_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0059 : BasePool := (.node gPool5p38_pool38_part_0055
    gPool5p38_pool38_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0060 : BasePool := (.node gPool5p38_pool38_part_0052
    gPool5p38_pool38_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0061 : BasePool := (.node gPool5p38_pool38_part_0045
    gPool5p38_pool38_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0062 : BasePool := (.node gPool5p38_pool38_part_0030
    gPool5p38_pool38_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0063 : BasePool := (.leaf ⟨((-5335, -2522, -2854),
    (-1430,
    5879,
    -2522), (3530, -1430, -5335)), 3, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0064 : BasePool := (.leaf ⟨((-4345, 2830, 4010), (-1790,
    4073,
    -4814), (-4570, -4286, -1927)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0065 : BasePool := (.node gPool5p38_pool38_part_0063
    gPool5p38_pool38_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0066 : BasePool := (.leaf ⟨((905, 3022, -5746), (5090,
    3271, 2522), (4030, -4810, -1895)), 3, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0067 : BasePool := (.leaf ⟨((295, -490, -6530), (4570,
    4697,
    -146), (4690, -4546, 553)), 3, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0068 : BasePool := (.node gPool5p38_pool38_part_0066
    gPool5p38_pool38_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0069 : BasePool := (.node gPool5p38_pool38_part_0065
    gPool5p38_pool38_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0070 : BasePool := (.leaf ⟨((-905, 170, 6490), (-6410,
    -1063, -866), (1030, -6466, 313)), 3, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0071 : BasePool := (.leaf ⟨((-1433, 3506, -5350), (-4306,
    -4583, -1850), (-4730, 3110, 3305)), 4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0072 : BasePool := (.node gPool5p38_pool38_part_0070
    gPool5p38_pool38_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0073 : BasePool := (.leaf ⟨((-1625, 5570, 3050),
    (-6274, -1895, 118), (982, -2890, 5801)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0074 : BasePool := (.leaf ⟨((2809, 1370, 5762), (5462,
    -3065, -1934), (2290, 5630, -2455)), 4, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0075 : BasePool := (.node gPool5p38_pool38_part_0073
    gPool5p38_pool38_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0076 : BasePool := (.node gPool5p38_pool38_part_0072
    gPool5p38_pool38_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0077 : BasePool := (.node gPool5p38_pool38_part_0069
    gPool5p38_pool38_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0078 : BasePool := (.leaf ⟨((937,
    5210, 3866), (-5770, 2455, -1910), (-2966, -3130, 4937)), 4, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0079 : BasePool := (.leaf ⟨((1225, 1070,
    6350), (-3566, 5495, -238), (-5362, -3410, 1609)), 4, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0080 : BasePool := (.node gPool5p38_pool38_part_0078
    gPool5p38_pool38_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0081 : BasePool := (.leaf ⟨((-3095,
    1622, 5546), (-310, -6329, 1678), (5770, 530, 3065)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0082 : BasePool := (.leaf ⟨((-1225, 2302,
    -6014), (-350, 6089, 2402), (6430, 770, -1015)), 4, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0083 : BasePool := (.node gPool5p38_pool38_part_0081
    gPool5p38_pool38_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0084 : BasePool := (.node gPool5p38_pool38_part_0080
    gPool5p38_pool38_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0085 : BasePool := (.leaf ⟨((-6055, -1630, 1910), (-1030,
    -2935, -5770), (2290, -5630, 2455)), 1, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0086 : BasePool := (.leaf ⟨((315, -4920, 4320), (-5832,
    1755, 2424), (-2976, -3960, -4293)), 0, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0087 : BasePool := (.node gPool5p38_pool38_part_0085
    gPool5p38_pool38_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0088 : BasePool := (.leaf ⟨((-6455, -1010, 530), (490,
    295,
    6530), (-1030, 6470, -215)), 2, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0089 : BasePool := (.leaf ⟨((4825, 4430, -250), (4150,
    -4375, 2570), (1570, -2050, -6025)), 4, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0090 : BasePool := (.node gPool5p38_pool38_part_0088
    gPool5p38_pool38_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0091 : BasePool := (.node gPool5p38_pool38_part_0087
    gPool5p38_pool38_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0092 : BasePool := (.node gPool5p38_pool38_part_0084
    gPool5p38_pool38_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0093 : BasePool := (.node gPool5p38_pool38_part_0077
    gPool5p38_pool38_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0094 : BasePool := (.leaf ⟨((939, -1548, 6300), (-3852,
    4989, 1800), (-5220, -3960, -195)),
    0, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0095 : BasePool := (.leaf ⟨((-4989, -1800, -3852),
    (-3960,
    -195, 5220), (-1548, 6300, -939)), 0, 2,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0096 : BasePool := (.node gPool5p38_pool38_part_0094
    gPool5p38_pool38_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0097 : BasePool := (.leaf ⟨((2183, -5650, -2506), (3170,
    3305, -4690), (5306, 350, 3833)), 1, 2,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0098 : BasePool := (.leaf ⟨((2665, 4594, -3842), (4030,
    1735, 4870), (4430, -4342, -2119)), 1, 6, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0099 : BasePool := (.node gPool5p38_pool38_part_0097
    gPool5p38_pool38_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0100 : BasePool := (.node gPool5p38_pool38_part_0096
    gPool5p38_pool38_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0101 : BasePool := (.leaf ⟨((-4297, -4846, -1010), (-446,
    -953, 6470), (-4930, 4310, 295)),
    2, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0102 : BasePool := (.leaf ⟨((-6025, 1430, -2150), (2266,
    5545, -2662), (1238, -3190, -5591)), 2, 2,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0103 : BasePool := (.node gPool5p38_pool38_part_0101
    gPool5p38_pool38_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0104 : BasePool := (.leaf ⟨((-5207, -1850, -3526), (-250,
    5945, -2750), (3974, -2050, -4793)),
    2, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0105 : BasePool := (.leaf ⟨((1895, 2522, 5746), (4810,
    3271,
    -3022), (-4030, 5090, -905)), 2, 5,
    2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0106 : BasePool := (.node gPool5p38_pool38_part_0104
    gPool5p38_pool38_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0107 : BasePool := (.node gPool5p38_pool38_part_0103
    gPool5p38_pool38_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0108 : BasePool := (.node gPool5p38_pool38_part_0100
    gPool5p38_pool38_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0109 : BasePool := (.leaf ⟨((2855, 4118, -4226), (-4310,
    -1751, -4618), (-4030,
    4790, 1945)), 2, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0110 : BasePool := (.leaf ⟨((1399, -1918, 6110), (4670,
    4585, 370), (-4382, 4274,
    2345)), 4, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0111 : BasePool := (.node gPool5p38_pool38_part_0109
    gPool5p38_pool38_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0112 : BasePool := (.leaf ⟨((295, 6470, 1010), (4310,
    -953,
    4846), (4930, 446,
    -4297)), 4, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0113 : BasePool := (.leaf ⟨((3325, -1900, 5320), (-5548,
    -2261, 2660), (1064, -5852,
    -2755)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0114 : BasePool := (.node gPool5p38_pool38_part_0112
    gPool5p38_pool38_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0115 : BasePool := (.node gPool5p38_pool38_part_0111
    gPool5p38_pool38_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0116 : BasePool := (.leaf ⟨((-4265, -4430, 2270), (4870,
    -3095, 3110),
    (-1030, 3710, 5305)), 2, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0117 : BasePool := (.leaf ⟨((2105, -1630, 5990), (470,
    -6265, -1870), (6190,
    1030, -1895)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0118 : BasePool := (.node gPool5p38_pool38_part_0116
    gPool5p38_pool38_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0119 : BasePool := (.leaf ⟨((-1895, -1870, -5990),
    (-1030,
    6265, -1630),
    (6190, 470, -2105)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0120 : BasePool := (.leaf ⟨((-455, 3490, 5530), (-1190,
    -5495, 3370), (6430,
    -770, 1015)), 1, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0121 : BasePool := (.node gPool5p38_pool38_part_0119
    gPool5p38_pool38_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0122 : BasePool := (.node gPool5p38_pool38_part_0118
    gPool5p38_pool38_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0123 : BasePool := (.node gPool5p38_pool38_part_0115
    gPool5p38_pool38_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0124 : BasePool := (.node gPool5p38_pool38_part_0108
    gPool5p38_pool38_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0125 : BasePool := (.node gPool5p38_pool38_part_0093
    gPool5p38_pool38_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0126 : BasePool := (.node gPool5p38_pool38_part_0062
    gPool5p38_pool38_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0127 : BasePool := (.leaf ⟨((-6185,
    -2030, 770), (-2170, 5705, -2390), (70, -2510, -6055)), 2, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0128 : BasePool := (.leaf ⟨((2455, -3130,
    -5210), (3470, 5335, -1570), (4990, -2170, 3655)), 3, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0129 : BasePool := (.node gPool5p38_pool38_part_0127
    gPool5p38_pool38_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0130 : BasePool := (.leaf ⟨((1989,
    -1248, -6120), (-6048, -1989, -1560), (-1560, 6120, -1755)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0131 : BasePool := (.leaf ⟨((939,
    -3852, -5220), (-1548, 4989, -3960), (6300, 1800, -195)), 0, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0132 : BasePool := (.node gPool5p38_pool38_part_0130
    gPool5p38_pool38_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0133 : BasePool := (.node gPool5p38_pool38_part_0129
    gPool5p38_pool38_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0134 : BasePool := (.leaf ⟨((3555, 3936, -3852), (-5040,
    477, -4164), (-2220, 5220, 3285)), 0, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0135 : BasePool := (.leaf ⟨((5305, 50, -3850), (-3050,
    4055,
    -4150), (2350, 5150, 3305)), 4, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0136 : BasePool := (.node gPool5p38_pool38_part_0134
    gPool5p38_pool38_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0137 : BasePool := (.leaf ⟨((2403, -180, -6096), (2004,
    -6165, 972), (-5760, -2220, -2205)), 0, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0138 : BasePool := (.leaf ⟨((-2301, 1800, -5868), (-6120,
    -195, 2340), (468, 6300, 1749)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0139 : BasePool := (.node gPool5p38_pool38_part_0137
    gPool5p38_pool38_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0140 : BasePool := (.node gPool5p38_pool38_part_0136
    gPool5p38_pool38_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0141 : BasePool := (.node gPool5p38_pool38_part_0133
    gPool5p38_pool38_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0142 : BasePool := (.leaf ⟨((765, -1080, -6420), (-5448,
    -3645, -36), (-3564, 5340, -1323)), 0, 3,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0143 : BasePool := (.leaf ⟨((5157, 3624, -1800), (-3240,
    5445, 1680), (2424, -432, 6075)), 0, 4, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0144 : BasePool := (.node gPool5p38_pool38_part_0142
    gPool5p38_pool38_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0145 : BasePool := (.leaf ⟨((-4395, -3996, 2772), (4860,
    -3747, 2304), (180, 3600, 5475)), 0, 5, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0146 : BasePool := (.leaf ⟨((-3435, -4356, 3492), (-1980,
    -2883, -5544), (5220, -3960, 195)), 0, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0147 : BasePool := (.node gPool5p38_pool38_part_0145
    gPool5p38_pool38_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0148 : BasePool := (.node gPool5p38_pool38_part_0144
    gPool5p38_pool38_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0149 : BasePool := (.leaf ⟨((5205, -1260, -3780), (-1260,
    5379, -3528), (3780, 3528, 4029)), 0, 5,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0150 : BasePool := (.leaf ⟨((-195, -5544, 3492), (3960,
    -2883, -4356), (5220, 1980, 3435)), 0, 6, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0151 : BasePool := (.node gPool5p38_pool38_part_0149
    gPool5p38_pool38_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0152 : BasePool := (.leaf ⟨((-1155, -5940, 2520), (5940,
    21,
    2772), (-2520, 2772, 5379)), 0, 6, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0153 : BasePool := (.leaf ⟨((6435, 1188, -384), (1020,
    -6165, -1980), (-720, 1884, -6237)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0154 : BasePool := (.node gPool5p38_pool38_part_0152
    gPool5p38_pool38_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0155 : BasePool := (.node gPool5p38_pool38_part_0151
    gPool5p38_pool38_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0156 : BasePool := (.node gPool5p38_pool38_part_0148
    gPool5p38_pool38_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0157 : BasePool := (.node gPool5p38_pool38_part_0141
    gPool5p38_pool38_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0158 : BasePool := (.leaf ⟨((1945, 2330, 5810), (3470,
    -5465, 1030), (5210, 2770,
    -2855)), 4, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0159 : BasePool := (.leaf ⟨((-2781, -720, 5892), (-4800,
    -3555, -2700), (3492, -5460,
    981)), 0, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0160 : BasePool := (.node gPool5p38_pool38_part_0158
    gPool5p38_pool38_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0161 : BasePool := (.leaf ⟨((3843, 2220, 4824), (5076,
    -3285, -2532), (1560, 5220,
    -3645)), 0, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0162 : BasePool := (.leaf ⟨((-1989, -1560, -6048),
    (-6120,
    1755, 1560), (1248, 6120,
    -1989)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0163 : BasePool := (.node gPool5p38_pool38_part_0161
    gPool5p38_pool38_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0164 : BasePool := (.node gPool5p38_pool38_part_0160
    gPool5p38_pool38_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0165 : BasePool := (.leaf ⟨((-1917, 2856, 5580), (-6120,
    -2115, -1020),
    (1356, -5508, 3285)), 0, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0166 : BasePool := (.leaf ⟨((-6165, 2004, 972), (180,
    -2403,
    6096), (2220,
    5760, 2205)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0167 : BasePool := (.node gPool5p38_pool38_part_0165
    gPool5p38_pool38_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0168 : BasePool := (.leaf ⟨((675, -4032, 5124), (-1680,
    -5085, -3780), (6300,
    -924, -1557)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0169 : BasePool := (.leaf ⟨((-2709, -2412, -5460), (588,
    5859, -2880), (5940, -1680,
    -2205)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0170 : BasePool := (.node gPool5p38_pool38_part_0168
    gPool5p38_pool38_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0171 : BasePool := (.node gPool5p38_pool38_part_0167
    gPool5p38_pool38_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0172 : BasePool := (.node gPool5p38_pool38_part_0164
    gPool5p38_pool38_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0173 : BasePool := (.leaf ⟨((4059, 600, -5112), (-2520,
    -5445,
    -2640), (-4488, 3600, -3141)), 0, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0174 : BasePool := (.leaf ⟨((2263, 2434, 5650), (-4766,
    -3113,
    3250), (3890, -5230, 695)), 1, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0175 : BasePool := (.node gPool5p38_pool38_part_0173
    gPool5p38_pool38_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0176 : BasePool := (.leaf ⟨((-2935, 3170, -4930), (-5858,
    -1769,
    2350), (-194, 5458, 3625)), 1, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0177 : BasePool := (.leaf ⟨((2137, -1034, -6110), (1034,
    -6313, 1430),
    (-6110, -1430, -1895)), 1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0178 : BasePool := (.node gPool5p38_pool38_part_0176
    gPool5p38_pool38_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0179 : BasePool := (.node gPool5p38_pool38_part_0175
    gPool5p38_pool38_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0180 : BasePool := (.leaf ⟨((3143, 4274, -3850), (-5074,
    -7, -4150), (-2710, 4970, 3305)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0181 : BasePool := (.leaf ⟨((455, 1190, -6430), (-6518,
    601,
    -350), (526, 6418, 1225)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0182 : BasePool := (.node gPool5p38_pool38_part_0180
    gPool5p38_pool38_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0183 : BasePool := (.leaf ⟨((1063, 6034, -2330), (-1666,
    2537,
    5810), (6250, -350, 1945)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0184 : BasePool := (.leaf ⟨((215, -1030, 6470), (5542,
    3481,
    370),
    (-3494, 5458, 985)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0185 : BasePool := (.node gPool5p38_pool38_part_0183
    gPool5p38_pool38_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0186 : BasePool := (.node gPool5p38_pool38_part_0182
    gPool5p38_pool38_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0187 : BasePool := (.node gPool5p38_pool38_part_0179
    gPool5p38_pool38_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0188 : BasePool := (.node gPool5p38_pool38_part_0172
    gPool5p38_pool38_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0189 : BasePool := (.node gPool5p38_pool38_part_0157
    gPool5p38_pool38_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0190 : BasePool := (.leaf ⟨((-2935,
    -4930, 3170), (194, -3625, -5458), (5858, -2350, 1769)), 1, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0191 : BasePool := (.leaf ⟨((2681, -1210,
    5858), (-4858, 3305, 2906), (-3490, -5530, 455)), 1, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0192 : BasePool := (.node gPool5p38_pool38_part_0190
    gPool5p38_pool38_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0193 : BasePool := (.leaf ⟨((-3449, 790,
    5518), (-5482, 695, -3526), (-1010, -6470, 295)), 1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0194 : BasePool := (.leaf ⟨((5929, 1870, -2078),
    (1922, -6265, -154), (-2030, -470, -6215)), 1, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0195 : BasePool := (.node gPool5p38_pool38_part_0193
    gPool5p38_pool38_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0196 : BasePool := (.node gPool5p38_pool38_part_0192
    gPool5p38_pool38_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0197 : BasePool := (.leaf ⟨((2263,
    -3890, -4766), (5650, -695, 3250), (-2434, -5230, 3113)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0198 : BasePool := (.leaf ⟨((407, 4130,
    -5074), (-4130, 4105, 3010), (5074, 3010, 2857)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0199 : BasePool := (.node gPool5p38_pool38_part_0197
    gPool5p38_pool38_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0200 : BasePool := (.leaf ⟨((-1927,
    1850, -5986), (-2570, -5945, -1010), (-5714, 2050, 2473)), 1, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0201 : BasePool := (.leaf ⟨((1927,
    -4010, -4814), (4570, 4345, -1790), (4286, -2830, 4073)), 1, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0202 : BasePool := (.node gPool5p38_pool38_part_0200
    gPool5p38_pool38_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0203 : BasePool := (.node gPool5p38_pool38_part_0199
    gPool5p38_pool38_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0204 : BasePool := (.node gPool5p38_pool38_part_0196
    gPool5p38_pool38_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0205 : BasePool := (.leaf ⟨((-5447, 1450, 3346), (70,
    6055,
    -2510), (-3646, -2050, -5047)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0206 : BasePool := (.leaf ⟨((-5161, -1630, 3698), (3998,
    -2935, 4286), (590, 5630, 3305)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0207 : BasePool := (.node gPool5p38_pool38_part_0205
    gPool5p38_pool38_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0208 : BasePool := (.leaf ⟨((2519, 6050, -142), (4958,
    -1975, 3806), (3470, -1570, -5335)), 1, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0209 : BasePool := (.leaf ⟨((-281, 1570, 6358), (1342,
    -6215, 1594), (6410, 1370, -55)), 1, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0210 : BasePool := (.node gPool5p38_pool38_part_0208
    gPool5p38_pool38_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0211 : BasePool := (.node gPool5p38_pool38_part_0207
    gPool5p38_pool38_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0212 : BasePool := (.leaf ⟨((4391, -2350, 4262), (-862,
    -6025, -2434), (4790, 1070, -4345)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0213 : BasePool := (.leaf ⟨((-1673, 5830, -2486), (-550,
    -2695, -5950), (-6314, -1310, 1177)), 1, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0214 : BasePool := (.node gPool5p38_pool38_part_0212
    gPool5p38_pool38_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0215 : BasePool := (.leaf ⟨((6025, -1430, -2150), (-2266,
    -5545, -2662), (-1238, 3190, -5591)), 1, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0216 : BasePool := (.leaf ⟨((4471, -2270, 4222), (4178,
    -985, -4954), (2350, 6070, 775)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0217 : BasePool := (.node gPool5p38_pool38_part_0215
    gPool5p38_pool38_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0218 : BasePool := (.node gPool5p38_pool38_part_0214
    gPool5p38_pool38_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0219 : BasePool := (.node gPool5p38_pool38_part_0211
    gPool5p38_pool38_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0220 : BasePool := (.node gPool5p38_pool38_part_0204
    gPool5p38_pool38_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0221 : BasePool := (.leaf ⟨((2537, 5810, -1666), (-350,
    1945, 6250), (6034, -2330,
    1063)), 1, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0222 : BasePool := (.leaf ⟨((3481, -3050, 4642), (-5258,
    -3575, 1594), (1790, -4570,
    -4345)), 1, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0223 : BasePool := (.node gPool5p38_pool38_part_0221
    gPool5p38_pool38_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0224 : BasePool := (.leaf ⟨((1175, -3250, 5570), (-6382,
    -1399, 530), (926,
    -5518, -3415)), 1, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0225 : BasePool := (.leaf ⟨((-601, -6382, 1370), (-2830,
    -985, -5830), (5882,
    -1126, -2665)), 1, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0226 : BasePool := (.node gPool5p38_pool38_part_0224
    gPool5p38_pool38_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0227 : BasePool := (.node gPool5p38_pool38_part_0223
    gPool5p38_pool38_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0228 : BasePool := (.leaf ⟨((-953, -446, -6470), (-4846,
    -4297,
    1010), (-4310, 4930, 295)), 1, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0229 : BasePool := (.leaf ⟨((3815, -3370, 4130), (3142,
    -2681, -5090),
    (4306, 4942, 55)), 1, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0230 : BasePool := (.node gPool5p38_pool38_part_0228
    gPool5p38_pool38_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0231 : BasePool := (.leaf ⟨((-6119, 1342, 1930), (-2350,
    -3625, -4930),
    (58, -5294, 3865)), 1, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0232 : BasePool := (.leaf ⟨((3031, -158, -5810), (-2290,
    -6055, -1030), (-5342,
    2506, -2855)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0233 : BasePool := (.node gPool5p38_pool38_part_0231
    gPool5p38_pool38_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0234 : BasePool := (.node gPool5p38_pool38_part_0230
    gPool5p38_pool38_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0235 : BasePool := (.node gPool5p38_pool38_part_0227
    gPool5p38_pool38_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0236 : BasePool := (.leaf ⟨((-4151, -1982, -4670),
    (-3490,
    5495, 770), (3682, 2974, -4535)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0237 : BasePool := (.leaf ⟨((-937, 3866, 5210), (-2966,
    -4937,
    3130), (5770, -1910, 2455)), 1, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0238 : BasePool := (.node gPool5p38_pool38_part_0236
    gPool5p38_pool38_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0239 : BasePool := (.leaf ⟨((-1895, 4810, 4030), (2522,
    -3271, 5090), (5746, 3022, -905)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0240 : BasePool := (.leaf ⟨((887, -1966, -6190), (4034,
    5063,
    -1030), (5090, -3670, 1895)), 1, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0241 : BasePool := (.node gPool5p38_pool38_part_0239
    gPool5p38_pool38_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0242 : BasePool := (.node gPool5p38_pool38_part_0238
    gPool5p38_pool38_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0243 : BasePool := (.leaf ⟨((2359, -4862, -3710),
    (-2050, -4375, 4430), (-5762, -434, -3095)), 1, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0244 : BasePool := (.leaf ⟨((1447, 5854, -2570),
    (1346, 2297, 5990), (6250, -1850, -695)), 1, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0245 : BasePool := (.node gPool5p38_pool38_part_0243
    gPool5p38_pool38_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0246 : BasePool := (.leaf ⟨((55, -1370, -6410),
    (-6550, 233, -106), (250, 6406, -1367)), 1, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0247 : BasePool := (.leaf ⟨((-3305, 1210, 5530), (4150,
    4873, 1414), (-3850, 4214, -3223)), 1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0248 : BasePool := (.node gPool5p38_pool38_part_0246
    gPool5p38_pool38_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0249 : BasePool := (.node gPool5p38_pool38_part_0245
    gPool5p38_pool38_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0250 : BasePool := (.node gPool5p38_pool38_part_0242
    gPool5p38_pool38_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0251 : BasePool := (.node gPool5p38_pool38_part_0235
    gPool5p38_pool38_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0252 : BasePool := (.node gPool5p38_pool38_part_0220
    gPool5p38_pool38_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0253 : BasePool := (.node gPool5p38_pool38_part_0189
    gPool5p38_pool38_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0254 : BasePool := (.node gPool5p38_pool38_part_0126
    gPool5p38_pool38_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0255 : BasePool := (.leaf ⟨((1975, -3806, -4958), (-1570,
    -5335, 3470), (-6050, 142, -2519)), 1, 5,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0256 : BasePool := (.leaf ⟨((455, 4430, -4810), (-3490,
    -3913, -3934), (-5530, 2834, 2087)), 1, 5, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0257 : BasePool := (.node gPool5p38_pool38_part_0255
    gPool5p38_pool38_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0258 : BasePool := (.leaf ⟨((1175, -898, 6386), (-3250,
    -5689, -202), (5570, -3130, -1465)), 1, 5,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0259 : BasePool := (.leaf ⟨((-1015, 3242, 5606), (-5530,
    2519, -2458), (-3370, -5110, 2345)), 1, 5, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0260 : BasePool := (.node gPool5p38_pool38_part_0258
    gPool5p38_pool38_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0261 : BasePool := (.node gPool5p38_pool38_part_0257
    gPool5p38_pool38_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0262 : BasePool := (.leaf ⟨((-905, 3022, 5746), (-5090,
    3271, -2522), (-4030, -4810, 1895)),
    1, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0263 : BasePool := (.leaf ⟨((-4985, -3302, 2686), (1370,
    -5161, -3802), (4030, -2330, 4615)), 1,
    6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0264 : BasePool := (.node gPool5p38_pool38_part_0262
    gPool5p38_pool38_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0265 : BasePool := (.leaf ⟨((-6055, 1214, 2198), (1630,
    6265, 1030), (-1910, 1498, -6089)), 1,
    6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0266 : BasePool := (.leaf ⟨((-5815, -2554, 1622), (1930,
    -425, 6250), (-2330, 6022, 1129)), 1, 6, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0267 : BasePool := (.node gPool5p38_pool38_part_0265
    gPool5p38_pool38_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0268 : BasePool := (.node gPool5p38_pool38_part_0264
    gPool5p38_pool38_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0269 : BasePool := (.node gPool5p38_pool38_part_0261
    gPool5p38_pool38_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0270 : BasePool := (.leaf ⟨((1175, 5942, -2506), (-4550,
    2569, 3958), (4570, 1030,
    4585)), 1, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0271 : BasePool := (.leaf ⟨((55, -6218, 2074), (3110,
    -1801,
    -5482), (5770, 1030, 2935)),
    1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0272 : BasePool := (.node gPool5p38_pool38_part_0270
    gPool5p38_pool38_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0273 : BasePool := (.leaf ⟨((2855, 5342, -2506), (5810,
    -3031, 158), (-1030, -2290,
    -6055)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0274 : BasePool := (.leaf ⟨((-905, -6278, 1654), (6410,
    -1129, -778), (1030, 1510, 6295)),
    1, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0275 : BasePool := (.node gPool5p38_pool38_part_0273
    gPool5p38_pool38_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0276 : BasePool := (.node gPool5p38_pool38_part_0272
    gPool5p38_pool38_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0277 : BasePool := (.leaf ⟨((1721, 6278, -770), (-6070,
    1415, -2030), (-1778,
    1246, 6185)), 2, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0278 : BasePool := (.leaf ⟨((-985, 2270, 6070), (4178,
    -4471, 2350), (4954, 4222,
    -775)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0279 : BasePool := (.node gPool5p38_pool38_part_0277
    gPool5p38_pool38_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0280 : BasePool := (.leaf ⟨((5959, 2662, -610), (2710,
    -5945, 530), (-338, -734,
    -6505)), 2, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0281 : BasePool := (.leaf ⟨((503, -3946, -5210), (3754,
    -4103, 3470), (-5350, -3250,
    1945)), 2, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0282 : BasePool := (.node gPool5p38_pool38_part_0280
    gPool5p38_pool38_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0283 : BasePool := (.node gPool5p38_pool38_part_0279
    gPool5p38_pool38_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0284 : BasePool := (.node gPool5p38_pool38_part_0276
    gPool5p38_pool38_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0285 : BasePool := (.node gPool5p38_pool38_part_0269
    gPool5p38_pool38_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0286 : BasePool := (.leaf ⟨((2263, -4766, 3890), (2434,
    -3113, -5230), (5650, 3250, 695)), 2, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0287 : BasePool := (.leaf ⟨((-5993, -1274, 2330), (-2374,
    -7,
    -6110), (1190, -6430, -455)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0288 : BasePool := (.node gPool5p38_pool38_part_0286
    gPool5p38_pool38_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0289 : BasePool := (.leaf ⟨((-4825, -4150, 1570), (2858,
    -4681, -3590), (3394, -1958, 5255)), 2, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0290 : BasePool := (.leaf ⟨((-4585, -1030, 4570), (-3958,
    -2569, -4550), (2506, -5942, 1175)), 2, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0291 : BasePool := (.node gPool5p38_pool38_part_0289
    gPool5p38_pool38_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0292 : BasePool := (.node gPool5p38_pool38_part_0288
    gPool5p38_pool38_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0293 : BasePool := (.leaf ⟨((-2567, 2890,
    5294), (-5990, -1895, -1870), (706, -5570, 3383)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0294 : BasePool := (.leaf ⟨((-2087, -770, -6166),
    (-2050, -6055, 1450), (-5866, 2390, 1687)), 2, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0295 : BasePool := (.node gPool5p38_pool38_part_0293
    gPool5p38_pool38_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0296 : BasePool := (.leaf ⟨((-503, 5350,
    -3754), (-5210, 1945, 3470), (3946, 3250, 4103)), 2, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0297 : BasePool := (.leaf ⟨((2263, -470, 6134),
    (5770, -2105, -2290), (2134, 6190, -313)), 2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0298 : BasePool := (.node gPool5p38_pool38_part_0296
    gPool5p38_pool38_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0299 : BasePool := (.node gPool5p38_pool38_part_0295
    gPool5p38_pool38_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0300 : BasePool := (.node gPool5p38_pool38_part_0292
    gPool5p38_pool38_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0301 : BasePool := (.leaf ⟨((1447, -2570, -5854), (6250,
    -695, 1850), (-1346, -5990, 2297)), 2, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0302 : BasePool := (.leaf ⟨((1289, -610, -6398), (-6098,
    1945, -1414), (2030, 6230, -185)), 2, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0303 : BasePool := (.node gPool5p38_pool38_part_0301
    gPool5p38_pool38_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0304 : BasePool := (.leaf ⟨((5335, 2170, -3130), (-1834,
    6185, 1162), (3338, -70, 5641)), 2, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0305 : BasePool := (.leaf ⟨((-5353,
    470, 3754), (-1930, 5255, -3410), (-3254, -3890, -4153)), 2, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0306 : BasePool := (.node gPool5p38_pool38_part_0304
    gPool5p38_pool38_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0307 : BasePool := (.node gPool5p38_pool38_part_0303
    gPool5p38_pool38_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0308 : BasePool := (.leaf ⟨((4601, -1510, -4418), (2582,
    -4345, 4174), (-3890, -4670, -2455)), 2, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0309 : BasePool := (.leaf ⟨((-6391, -910, 1138), (638,
    2855,
    5866), (-1310, 5830, -2695)), 2, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0310 : BasePool := (.node gPool5p38_pool38_part_0308
    gPool5p38_pool38_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0311 : BasePool := (.leaf ⟨((-3193, 4430, -3626), (-2450,
    2695, 5450), (5174, 4010, 343)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0312 : BasePool := (.leaf ⟨((3383,
    -1870, -5294), (5570, 1895, 2890), (706, -5990, 2567)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0313 : BasePool := (.node gPool5p38_pool38_part_0311
    gPool5p38_pool38_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0314 : BasePool := (.node gPool5p38_pool38_part_0310
    gPool5p38_pool38_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0315 : BasePool := (.node gPool5p38_pool38_part_0307
    gPool5p38_pool38_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0316 : BasePool := (.node gPool5p38_pool38_part_0300
    gPool5p38_pool38_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0317 : BasePool := (.node gPool5p38_pool38_part_0285
    gPool5p38_pool38_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0318 : BasePool := (.leaf ⟨((-569, -1490, -6358), (4958,
    4055, -1394), (4250, -4930, 775)),
    2, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0319 : BasePool := (.leaf ⟨((425, -1930, 6250), (5066,
    -3865, -1538), (4138, 4930, 1241)), 2, 3,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0320 : BasePool := (.node gPool5p38_pool38_part_0318
    gPool5p38_pool38_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0321 : BasePool := (.leaf ⟨((569, -4150, -5042), (2458,
    4825, -3694), (6050, -1570, 1975)), 2,
    3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0322 : BasePool := (.leaf ⟨((2473, -2414, 5570), (3214,
    5623, 1010), (-5150, 2350, 3305)), 2, 4, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0323 : BasePool := (.node gPool5p38_pool38_part_0321
    gPool5p38_pool38_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0324 : BasePool := (.node gPool5p38_pool38_part_0320
    gPool5p38_pool38_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0325 : BasePool := (.leaf ⟨((4727, 3614, -2750), (-3886,
    5273, 250), (2350, 1450, 5945)), 2,
    4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0326 : BasePool := (.leaf ⟨((3529, 5278, -1630), (-5230,
    3815, 1030), (1778, 746, 6265)), 2, 4, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0327 : BasePool := (.node gPool5p38_pool38_part_0325
    gPool5p38_pool38_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0328 : BasePool := (.leaf ⟨((-1367, 106, 6410), (6406,
    -233,
    1370), (250, 6550, -55)), 2, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0329 : BasePool := (.leaf ⟨((425, -6250, 1930), (-6022,
    -1129, -2330), (2554, -1622, -5815)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0330 : BasePool := (.node gPool5p38_pool38_part_0328
    gPool5p38_pool38_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0331 : BasePool := (.node gPool5p38_pool38_part_0327
    gPool5p38_pool38_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0332 : BasePool := (.node gPool5p38_pool38_part_0324
    gPool5p38_pool38_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0333 : BasePool := (.leaf ⟨((-1655, 4690, -4270), (5698,
    -839, -3130), (-2786, -4502,
    -3865)), 2, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0334 : BasePool := (.leaf ⟨((2777, -4486, -3890), (-5914,
    -2473, -1370), (-530, 4090,
    -5095)), 2, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0335 : BasePool := (.node gPool5p38_pool38_part_0333
    gPool5p38_pool38_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0336 : BasePool := (.leaf ⟨((937, -3866, 5210), (2966,
    4937,
    3130), (-5770, 1910,
    2455)), 2, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0337 : BasePool := (.leaf ⟨((1225, -6350, 1070), (5362,
    1609, 3410), (-3566, 238, 5495)),
    2, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0338 : BasePool := (.node gPool5p38_pool38_part_0336
    gPool5p38_pool38_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0339 : BasePool := (.node gPool5p38_pool38_part_0335
    gPool5p38_pool38_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0340 : BasePool := (.leaf ⟨((775, -4250, -4930), (-6358,
    569, -1490), (1394, 4958,
    -4055)), 2, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0341 : BasePool := (.leaf ⟨((-4745, 910, 4430), (-3682,
    2951, -4550), (-2626, -5782,
    -1625)), 2, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0342 : BasePool := (.node gPool5p38_pool38_part_0340
    gPool5p38_pool38_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0343 : BasePool := (.leaf ⟨((-4151, -1982, 4670), (-3490,
    5495, -770), (-3682,
    -2974, -4535)), 2, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0344 : BasePool := (.leaf ⟨((-3113, 2434, -5230), (-4766,
    2263, 3890), (3250, 5650,
    695)), 2, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0345 : BasePool := (.node gPool5p38_pool38_part_0343
    gPool5p38_pool38_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0346 : BasePool := (.node gPool5p38_pool38_part_0342
    gPool5p38_pool38_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0347 : BasePool := (.node gPool5p38_pool38_part_0339
    gPool5p38_pool38_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0348 : BasePool := (.node gPool5p38_pool38_part_0332
    gPool5p38_pool38_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0349 : BasePool := (.leaf ⟨((-4585, 3038, -3566), (-370,
    -5209, -3962), (-4670, -2570, 3815)), 2, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0350 : BasePool := (.leaf ⟨((-5095, 1238, 3934), (3590,
    4409,
    3262), (-2030, 4690, -4105)), 2, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0351 : BasePool := (.node gPool5p38_pool38_part_0349
    gPool5p38_pool38_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0352 : BasePool := (.leaf ⟨((-4345, -4642, 1594), (1790,
    -3481, -5258), (4570, -3050, 3575)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0353 : BasePool := (.leaf ⟨((-3095, 310, -5770), (4870,
    -3383,
    -2794), (-3110, -5606, 1367)), 2, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0354 : BasePool := (.node gPool5p38_pool38_part_0352
    gPool5p38_pool38_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0355 : BasePool := (.node gPool5p38_pool38_part_0351
    gPool5p38_pool38_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0356 : BasePool := (.leaf ⟨((-3305, 3670, 4310),
    (-1850, -5417, 3194), (5350, 394, 3767)), 2, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0357 : BasePool := (.leaf ⟨((6055, 2290, -1030), (-2450,
    5977, -1114), (550, 1414, 6377)), 2, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0358 : BasePool := (.node gPool5p38_pool38_part_0356
    gPool5p38_pool38_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0359 : BasePool := (.leaf ⟨((215, -4906, 4342), (1030,
    -4265, -4870), (6470, 842, 631)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0360 : BasePool := (.leaf ⟨((1625, -6298, 814), (-3050,
    -1511,
    -5602), (5570, 1010, -3305)), 2, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0361 : BasePool := (.node gPool5p38_pool38_part_0359
    gPool5p38_pool38_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0362 : BasePool := (.node gPool5p38_pool38_part_0358
    gPool5p38_pool38_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0363 : BasePool := (.node gPool5p38_pool38_part_0355
    gPool5p38_pool38_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0364 : BasePool := (.leaf ⟨((5495, 1070,
    -3410), (770, 5753, 3046), (3490, -2954, 4697)), 2, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0365 : BasePool := (.leaf ⟨((985, -1826, 6218),
    (-370, -6295, -1790), (6470, -82, -1049)), 2, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0366 : BasePool := (.node gPool5p38_pool38_part_0364
    gPool5p38_pool38_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0367 : BasePool := (.leaf ⟨((3383, 2794, -4870),
    (-5606, 1367, -3110), (-310, 5770, 3095)), 3, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0368 : BasePool := (.leaf ⟨((5321, 2578, -2830), (-2350,
    6025, 1070), (3022, 146, 5815)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0369 : BasePool := (.node gPool5p38_pool38_part_0367
    gPool5p38_pool38_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0370 : BasePool := (.node gPool5p38_pool38_part_0366
    gPool5p38_pool38_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0371 : BasePool := (.leaf ⟨((71, -2522, 6050),
    (4090, 4745, 1930), (-5122, 3754, 1625)), 3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0372 : BasePool := (.leaf ⟨((1415, 5770, -2770), (-3638,
    -1609, -5210), (-5266, 2662, 2855)), 3, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0373 : BasePool := (.node gPool5p38_pool38_part_0371
    gPool5p38_pool38_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0374 : BasePool := (.leaf ⟨((3415, 5570, -530), (5038,
    -2791, 3130), (2434, -2038, -5735)), 3, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0375 : BasePool := (.leaf ⟨((-1225, 3430, 5450), (4934,
    -3065,
    3038), (4138, 4670, -2009)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0376 : BasePool := (.node gPool5p38_pool38_part_0374
    gPool5p38_pool38_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0377 : BasePool := (.node gPool5p38_pool38_part_0373
    gPool5p38_pool38_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0378 : BasePool := (.node gPool5p38_pool38_part_0370
    gPool5p38_pool38_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0379 : BasePool := (.node gPool5p38_pool38_part_0363
    gPool5p38_pool38_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0380 : BasePool := (.node gPool5p38_pool38_part_0348
    gPool5p38_pool38_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0381 : BasePool := (.node gPool5p38_pool38_part_0317
    gPool5p38_pool38_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0382 : BasePool := (.leaf ⟨((-4361, -4810, -902), (-1802,
    455, 6286), (-4550, 4430, -1625)), 3, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0383 : BasePool := (.leaf ⟨((3383, 4870, -2794), (310,
    3095,
    5770), (5606, -3110, 1367)), 3, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0384 : BasePool := (.node gPool5p38_pool38_part_0382
    gPool5p38_pool38_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0385 : BasePool := (.leaf ⟨((985, 4430, -4730), (1234,
    -4825, -4262), (-6362, -250, -1559)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0386 : BasePool := (.leaf ⟨((-425, -1570, -6350), (-2206,
    6025, -1342), (6158, 2050, -919)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0387 : BasePool := (.node gPool5p38_pool38_part_0385
    gPool5p38_pool38_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0388 : BasePool := (.node gPool5p38_pool38_part_0384
    gPool5p38_pool38_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0389 : BasePool := (.leaf ⟨((3815, 70, 5330), (-5174,
    1625,
    3682), (-1282, -6350, 1001)), 3, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0390 : BasePool := (.leaf ⟨((-1015, 3370, -5530), (-5606,
    2345, 2458), (3242, 5110, 2519)), 3, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0391 : BasePool := (.node gPool5p38_pool38_part_0389
    gPool5p38_pool38_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0392 : BasePool := (.leaf ⟨((4345, 3530, -3410), (-314,
    -4345, -4898), (-4898, 3410, -2711)), 3, 3, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0393 : BasePool := (.leaf ⟨((569, 58, 6530), (-5770,
    -3065,
    530), (3058, -5794, -215)), 3, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0394 : BasePool := (.node gPool5p38_pool38_part_0392
    gPool5p38_pool38_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0395 : BasePool := (.node gPool5p38_pool38_part_0391
    gPool5p38_pool38_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0396 : BasePool := (.node gPool5p38_pool38_part_0388
    gPool5p38_pool38_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0397 : BasePool := (.leaf ⟨((-553, -146, 6530), (4546,
    4697,
    490), (-4690, 4570, -295)), 3,
    4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0398 : BasePool := (.leaf ⟨((-3017, -2194, -5390),
    (-1394,
    6167, -1730), (5650, 350, -3305)), 3, 4,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0399 : BasePool := (.node gPool5p38_pool38_part_0397
    gPool5p38_pool38_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0400 : BasePool := (.leaf ⟨((-4345, 1510, 4670), (2582,
    -4601, 3890), (4174, 4418, 2455)), 3, 4,
    19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0401 : BasePool := (.leaf ⟨((2345, -3962, -4666), (-790,
    4759, -4438), (6070, 2150, 1225)), 3, 5, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0402 : BasePool := (.node gPool5p38_pool38_part_0400
    gPool5p38_pool38_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0403 : BasePool := (.node gPool5p38_pool38_part_0399
    gPool5p38_pool38_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0404 : BasePool := (.leaf ⟨((-4745, -2626, 3682), (4430,
    -1625, 4550), (-910, 5782, 2951)),
    3, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0405 : BasePool := (.leaf ⟨((1945, -610, -6230), (-350,
    6503, -746), (6250, 554, 1897)), 3, 5, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0406 : BasePool := (.node gPool5p38_pool38_part_0404
    gPool5p38_pool38_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0407 : BasePool := (.leaf ⟨((-3305, -3850, 4150), (2710,
    3143, 5074), (-4970, 4274, 7)), 3, 5, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0408 : BasePool := (.leaf ⟨((-695, -3250, 5650), (5230,
    3113, 2434), (-3890, 4766, 2263)), 3, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0409 : BasePool := (.node gPool5p38_pool38_part_0407
    gPool5p38_pool38_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0410 : BasePool := (.node gPool5p38_pool38_part_0406
    gPool5p38_pool38_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0411 : BasePool := (.node gPool5p38_pool38_part_0403
    gPool5p38_pool38_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0412 : BasePool := (.node gPool5p38_pool38_part_0396
    gPool5p38_pool38_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0413 : BasePool := (.leaf ⟨((455, -2330, 6110), (-1190,
    5993, 2374), (-6430, -1274,
    -7)), 3, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0414 : BasePool := (.leaf ⟨((1735, 6314, -302), (6230,
    -1655, 1190), (1070, -602, -6439)), 3,
    6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0415 : BasePool := (.node gPool5p38_pool38_part_0413
    gPool5p38_pool38_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0416 : BasePool := (.leaf ⟨((1225, -2302, -6014), (350,
    -6089, 2402), (-6430, -770, -1015)), 3,
    6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0417 : BasePool := (.leaf ⟨((-3305, -2350, -5150), (1010,
    5623, -3214), (5570, -2414, -2473)), 3, 6, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0418 : BasePool := (.node gPool5p38_pool38_part_0416
    gPool5p38_pool38_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0419 : BasePool := (.node gPool5p38_pool38_part_0415
    gPool5p38_pool38_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0420 : BasePool := (.leaf ⟨((-1945, -3470, 5210), (3250,
    4103, 3946), (-5350, 3754, 503)), 3,
    6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0421 : BasePool := (.leaf ⟨((-1895, -2722, -5654), (5090,
    -4121, 278), (-3670, -4310, 3305)), 3, 6, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0422 : BasePool := (.node gPool5p38_pool38_part_0420
    gPool5p38_pool38_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0423 : BasePool := (.leaf ⟨((2935, -3526, -4682), (1030,
    5465, -3470), (5770, 818, 3001)), 3, 6, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0424 : BasePool := (.leaf ⟨((2855, 1030, 5810), (-5830,
    -503, 2954), (910, -6454, 697)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0425 : BasePool := (.node gPool5p38_pool38_part_0423
    gPool5p38_pool38_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0426 : BasePool := (.node gPool5p38_pool38_part_0422
    gPool5p38_pool38_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0427 : BasePool := (.node gPool5p38_pool38_part_0419
    gPool5p38_pool38_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0428 : BasePool := (.leaf ⟨((2455, 5462, -2666), (310,
    2759,
    5938), (6070, -2350, 775)), 3,
    6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0429 : BasePool := (.leaf ⟨((3815, -3962, 3566), (2570,
    5209, 3038), (-4670, -370, 4585)), 3, 6, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0430 : BasePool := (.node gPool5p38_pool38_part_0428
    gPool5p38_pool38_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0431 : BasePool := (.leaf ⟨((-5305, -2270, 3110), (-2350,
    6103, 446), (-3050, -754, -5753)), 3, 6,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0432 : BasePool := (.leaf ⟨((-5945, -2710, 530), (2662,
    -5959, -610), (734, -338, 6505)), 4, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0433 : BasePool := (.node gPool5p38_pool38_part_0431
    gPool5p38_pool38_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0434 : BasePool := (.node gPool5p38_pool38_part_0430
    gPool5p38_pool38_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0435 : BasePool := (.leaf ⟨((-3305, 1010, 5570), (-5602,
    -1511, -3050), (814, -6298, 1625)), 4, 1,
    9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0436 : BasePool := (.leaf ⟨((5159, 3262, -2390), (3730,
    -5335, 770), (-1562, -1966, -6055)), 4, 1, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0437 : BasePool := (.node gPool5p38_pool38_part_0435
    gPool5p38_pool38_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0438 : BasePool := (.leaf ⟨((-1415, -2770, -5770), (2018,
    -5801, 2290), (-6074, -1282, 2105)), 4, 1,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0439 : BasePool := (.leaf ⟨((167, 3106, 5770), (-194,
    -5767,
    3110), (6550, -250, -55)), 4, 1, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0440 : BasePool := (.node gPool5p38_pool38_part_0438
    gPool5p38_pool38_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0441 : BasePool := (.node gPool5p38_pool38_part_0437
    gPool5p38_pool38_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0442 : BasePool := (.node gPool5p38_pool38_part_0434
    gPool5p38_pool38_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0443 : BasePool := (.node gPool5p38_pool38_part_0427
    gPool5p38_pool38_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0444 : BasePool := (.node gPool5p38_pool38_part_0412
    gPool5p38_pool38_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0445 : BasePool := (.leaf ⟨((1927, -4570, 4286), (4010,
    4345, 2830),
    (-4814, 1790, 4073)), 4, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0446 : BasePool := (.leaf ⟨((1511, -1010, 6298), (5602,
    3305, -814), (-3050,
    5570, 1625)), 4, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0447 : BasePool := (.node gPool5p38_pool38_part_0445
    gPool5p38_pool38_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0448 : BasePool := (.leaf ⟨((-2105, 4670, -4090), (5294,
    -905, -3758),
    (-3242, -4510, -3481)), 4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0449 : BasePool := (.leaf ⟨((-6025, -1070, 2350), (-2434,
    4345, -4262),
    (-862, -4790, -4391)), 4, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0450 : BasePool := (.node gPool5p38_pool38_part_0448
    gPool5p38_pool38_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0451 : BasePool := (.node gPool5p38_pool38_part_0447
    gPool5p38_pool38_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0452 : BasePool := (.leaf ⟨((-2119, 4870, -3842), (4342,
    -1735, -4594), (-4430, -4030, -2665)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0453 : BasePool := (.leaf ⟨((-2857, 3010, 5074), (3010,
    -4105, 4130), (5074, 4130, 407)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0454 : BasePool := (.node gPool5p38_pool38_part_0452
    gPool5p38_pool38_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0455 : BasePool := (.leaf ⟨((-6025, -2570, 250), (2486,
    -5945, -1202), (698, -1010, 6439)), 4, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0456 : BasePool := (.leaf ⟨((2297, -1850, 5854), (-5990,
    695,
    2570), (-1346, -6250, -1447)), 4, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0457 : BasePool := (.node gPool5p38_pool38_part_0455
    gPool5p38_pool38_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0458 : BasePool := (.node gPool5p38_pool38_part_0454
    gPool5p38_pool38_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0459 : BasePool := (.node gPool5p38_pool38_part_0451
    gPool5p38_pool38_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0460 : BasePool := (.leaf ⟨((3943, 4310,
    -2974), (-5210, 2855, -2770), (-526, 4030, 5143)), 4, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0461 : BasePool := (.leaf ⟨((-1511, 3050,
    -5602), (-6298, -1625, 814), (-1010, 5570, 3305)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0462 : BasePool := (.node gPool5p38_pool38_part_0460
    gPool5p38_pool38_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0463 : BasePool := (.leaf ⟨((-3991, 2710,
    4438), (-5062, -3305, -2534), (1190, -4970, 4105)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0464 : BasePool := (.leaf ⟨((-4825, 1570,
    4150), (-3394, -5255, -1958), (2858, -3590, 4681)), 4, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0465 : BasePool := (.node gPool5p38_pool38_part_0463
    gPool5p38_pool38_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0466 : BasePool := (.node gPool5p38_pool38_part_0462
    gPool5p38_pool38_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0467 : BasePool := (.leaf ⟨((-4375, -4430, 2050), (-434,
    3095, 5762), (-4862, 3710, -2359)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0468 : BasePool := (.leaf ⟨((215, 1030, -6470), (4906,
    4265,
    842), (4342, -4870, -631)), 4, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0469 : BasePool := (.node gPool5p38_pool38_part_0467
    gPool5p38_pool38_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0470 : BasePool := (.leaf ⟨((3767, 3694, -3890), (-4594,
    -233, -4670), (-2770, 5410, 2455)), 4, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0471 : BasePool := (.leaf ⟨((3383, 706, -5570), (5294,
    -2567, 2890), (-1870, -5990, -1895)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0472 : BasePool := (.node gPool5p38_pool38_part_0470
    gPool5p38_pool38_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0473 : BasePool := (.node gPool5p38_pool38_part_0469
    gPool5p38_pool38_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0474 : BasePool := (.node gPool5p38_pool38_part_0466
    gPool5p38_pool38_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0475 : BasePool := (.node gPool5p38_pool38_part_0459
    gPool5p38_pool38_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0476 : BasePool := (.leaf ⟨((5143, -2974, -2770), (-526,
    3943, -5210), (4030, 4310, 2855)),
    4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0477 : BasePool := (.leaf ⟨((6215, -470, -2030), (2038,
    41,
    6230), (-434, -6538, 185)), 4, 4, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0478 : BasePool := (.node gPool5p38_pool38_part_0476
    gPool5p38_pool38_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0479 : BasePool := (.leaf ⟨((503, 3946, -5210), (-3754,
    -4103, -3470), (-5350, 3250, 1945)), 4, 4,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0480 : BasePool := (.leaf ⟨((4823, -1214, 4270), (-286,
    -6377, -1490), (4430, 910, -4745)), 4, 4, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0481 : BasePool := (.node gPool5p38_pool38_part_0479
    gPool5p38_pool38_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0482 : BasePool := (.node gPool5p38_pool38_part_0478
    gPool5p38_pool38_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0483 : BasePool := (.leaf ⟨((775, -2350, -6070), (-4222,
    4471, -2270), (4954, 4178, -985)),
    4, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0484 : BasePool := (.leaf ⟨((1975, 6050, -1570), (4958,
    -2519, -3470), (-3806, -142, -5335)), 4, 4,
    19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0485 : BasePool := (.node gPool5p38_pool38_part_0483
    gPool5p38_pool38_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0486 : BasePool := (.leaf ⟨((-5945, 1010, 2570), (-1202,
    -6439, -250), (2486, -698, 6025)), 4, 4,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0487 : BasePool := (.leaf ⟨((6103, 446, -2350), (754,
    5753,
    3050), (2270, -3110, 5305)), 4, 4, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0488 : BasePool := (.node gPool5p38_pool38_part_0486
    gPool5p38_pool38_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0489 : BasePool := (.node gPool5p38_pool38_part_0485
    gPool5p38_pool38_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0490 : BasePool := (.node gPool5p38_pool38_part_0482
    gPool5p38_pool38_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0491 : BasePool := (.leaf ⟨((-55, -5390, 3730), (2750,
    3367,
    4906), (-5950, 1606,
    2233)), 4, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0492 : BasePool := (.leaf ⟨((2855, -5210, 2770), (4310,
    3943, 2974), (-4030, 526, 5143)), 4,
    5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0493 : BasePool := (.node gPool5p38_pool38_part_0491
    gPool5p38_pool38_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0494 : BasePool := (.leaf ⟨((6055, -1030, -2290), (550,
    6377, -1414), (2450, 1114, 5977)), 4,
    5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0495 : BasePool := (.leaf ⟨((-5945, -2710, 530), (-1450,
    1993, -6074), (2350, -5626, -2407)), 4, 6, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0496 : BasePool := (.node gPool5p38_pool38_part_0494
    gPool5p38_pool38_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0497 : BasePool := (.node gPool5p38_pool38_part_0493
    gPool5p38_pool38_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0498 : BasePool := (.leaf ⟨((2695, 5558, -2194), (-2890,
    3319, 4858), (5230, -1030, 3815)),
    4, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0499 : BasePool := (.leaf ⟨((5255, 3814, 898), (-470,
    2105,
    -6190), (-3890, 4898, 1961)), 4, 6, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0500 : BasePool := (.node gPool5p38_pool38_part_0498
    gPool5p38_pool38_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0501 : BasePool := (.leaf ⟨((4615, 4622, 554), (-4430,
    4121,
    2522), (1430, -2150, 6025)), 4, 6, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0502 : BasePool := (.leaf ⟨((4265, -842, 4906), (4870,
    -631,
    -4342), (1030, 6470, 215)), 4, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0503 : BasePool := (.node gPool5p38_pool38_part_0501
    gPool5p38_pool38_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0504 : BasePool := (.node gPool5p38_pool38_part_0500
    gPool5p38_pool38_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0505 : BasePool := (.node gPool5p38_pool38_part_0497
    gPool5p38_pool38_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0506 : BasePool := (.node gPool5p38_pool38_part_0490
    gPool5p38_pool38_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0507 : BasePool := (.node gPool5p38_pool38_part_0475
    gPool5p38_pool38_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0508 : BasePool := (.node gPool5p38_pool38_part_0444
    gPool5p38_pool38_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0509 : BasePool := (.node gPool5p38_pool38_part_0381
    gPool5p38_pool38_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p38_pool38_part_0510 : BasePool := (.node gPool5p38_pool38_part_0254
    gPool5p38_pool38_part_0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool5p38_pool38_part_0510

theorem pool38_ok : poolValid 19 23 dirs19 dirs23 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
