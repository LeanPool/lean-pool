/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p55 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool55` for the quad geo pool5p55 case. -/
noncomputable abbrev gPool5p55_pool55_part_0000 : BasePool := (.leaf ⟨((695, -1850, 6250), (-5990,
    2297, 1346), (-2570, -5854, -1447)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0001 : BasePool := (.leaf ⟨((1895, -5570, 2890), (-1870,
    -3383, -5294), (5990, 706, -2567)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0002 : BasePool := (.node gPool5p55_pool55_part_0000
    gPool5p55_pool55_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0003 : BasePool := (.leaf ⟨((2455, -6070, -310), (5990,
    2473, -986), (1030, 86, 6473)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0004 : BasePool := (.leaf ⟨((-1945, 5350, 3250), (-5210,
    503,
    -3946), (-3470, -3754, 4103)), 4, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0005 : BasePool := (.node gPool5p55_pool55_part_0003
    gPool5p55_pool55_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0006 : BasePool := (.node gPool5p55_pool55_part_0002
    gPool5p55_pool55_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0007 : BasePool := (.leaf ⟨((985, 6218, 1826),
    (6470, -1049, 82), (370, 1790, -6295)), 4, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0008 : BasePool := (.leaf ⟨((-3815, -5230, -1030),
    (-2570,
    695, 5990), (-4670, 3890, -2455)), 4, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0009 : BasePool := (.node gPool5p55_pool55_part_0007
    gPool5p55_pool55_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0010 : BasePool := (.leaf ⟨((-3435, -3204, 4572), (5220,
    -3747, 1296), (1980, 4320, 4515)), 0, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0011 : BasePool := (.leaf ⟨((3843, -1560, -5076), (-4824,
    -3645,
    -2532), (-2220, 5220, -3285)), 0, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0012 : BasePool := (.node gPool5p55_pool55_part_0010
    gPool5p55_pool55_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0013 : BasePool := (.node gPool5p55_pool55_part_0009
    gPool5p55_pool55_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0014 : BasePool := (.node gPool5p55_pool55_part_0006
    gPool5p55_pool55_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0015 : BasePool := (.leaf ⟨((675, -4032,
    -5124), (-1680, -5085, 3780), (-6300, 924, -1557)), 0, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0016 : BasePool := (.leaf ⟨((4585, -4670,
    -370), (1918, 1399, 6110), (-4274, -4382, 2345)), 2, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0017 : BasePool := (.node gPool5p55_pool55_part_0015
    gPool5p55_pool55_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0018 : BasePool := (.leaf ⟨((679, 6430,
    -1078), (622, 1015, 6446), (6490, -770, -505)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0019 : BasePool := (.leaf ⟨((455, -4430, -4810),
    (6286, 1625, -902), (1802, -4550, 4361)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0020 : BasePool := (.node gPool5p55_pool55_part_0018
    gPool5p55_pool55_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0021 : BasePool := (.node gPool5p55_pool55_part_0017
    gPool5p55_pool55_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0022 : BasePool := (.leaf ⟨((-3383, -310,
    5606), (4870, 3095, 3110), (-2794, 5770, -1367)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0023 : BasePool := (.leaf ⟨((3095, 5770, 310),
    (5546, -3065, 1678), (1622, -530, -6329)), 4, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0024 : BasePool := (.node gPool5p55_pool55_part_0022
    gPool5p55_pool55_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0025 : BasePool := (.leaf ⟨((3767, -3890,
    -3694), (2770, -2455, 5410), (-4594, -4670, 233)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0026 : BasePool := (.leaf ⟨((-5465, -2770,
    2330), (-3394, 2455, -5042), (1258, -5410, -3481)), 4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0027 : BasePool := (.node gPool5p55_pool55_part_0025
    gPool5p55_pool55_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0028 : BasePool := (.node gPool5p55_pool55_part_0024
    gPool5p55_pool55_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0029 : BasePool := (.node gPool5p55_pool55_part_0021
    gPool5p55_pool55_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0030 : BasePool := (.node gPool5p55_pool55_part_0014
    gPool5p55_pool55_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0031 : BasePool := (.leaf ⟨((253, 5704, 3220), (-6440,
    805,
    -920), (-1196, -3128, 5635)), 1, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0032 : BasePool := (.leaf ⟨((-1559, -6362, 250), (4730,
    -985, 4430), (-4262, 1234, 4825)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0033 : BasePool := (.node gPool5p55_pool55_part_0031
    gPool5p55_pool55_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0034 : BasePool := (.leaf ⟨((-2359, -5762, -2050),
    (-3710,
    3095, -4430), (4862, -434, -4375)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0035 : BasePool := (.leaf ⟨((-981, 3492, -5460), (-5892,
    -2781, -720), (-2700, 4800, 3555)), 0, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0036 : BasePool := (.node gPool5p55_pool55_part_0034
    gPool5p55_pool55_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0037 : BasePool := (.node gPool5p55_pool55_part_0033
    gPool5p55_pool55_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0038 : BasePool := (.leaf ⟨((4985, -3514, 2402), (-1030,
    -4585, -4570), (4130, 3098, -4039)), 1, 6,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0039 : BasePool := (.leaf ⟨((-985, -5830, 2830), (-6442,
    569, -1070), (706, -2942, -5815)), 2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0040 : BasePool := (.node gPool5p55_pool55_part_0038
    gPool5p55_pool55_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0041 : BasePool := (.leaf ⟨((1225, 2150, -6070), (-5722,
    -2471, -2030), (-2954, 5678, 1415)), 4, 1, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0042 : BasePool := (.leaf ⟨((-1975, -6250, -70), (1570,
    -425, -6350), (6050, -1930, 1625)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0043 : BasePool := (.node gPool5p55_pool55_part_0041
    gPool5p55_pool55_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0044 : BasePool := (.node gPool5p55_pool55_part_0040
    gPool5p55_pool55_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0045 : BasePool := (.node gPool5p55_pool55_part_0037
    gPool5p55_pool55_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0046 : BasePool := (.leaf ⟨((4873, 1414, 4150), (4214,
    -3223, -3850), (1210, 5530, -3305)),
    1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0047 : BasePool := (.leaf ⟨((-5417, -1190, 3494), (2710,
    -5495, 2330), (2506, 3370, 5033)), 2, 2,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0048 : BasePool := (.node gPool5p55_pool55_part_0046
    gPool5p55_pool55_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0049 : BasePool := (.leaf ⟨((-3065, 5770, 530), (-58,
    569,
    -6530), (-5794, -3058, -215)), 2, 4,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0050 : BasePool := (.leaf ⟨((5207, 3526, 1850), (3974,
    -4793, -2050), (250, 2750, -5945)), 3, 1, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0051 : BasePool := (.node gPool5p55_pool55_part_0049
    gPool5p55_pool55_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0052 : BasePool := (.node gPool5p55_pool55_part_0048
    gPool5p55_pool55_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0053 : BasePool := (.leaf ⟨((4345, 3410, -3530), (1070,
    3943, 5126), (4790, -3974, 2057)), 3,
    6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0054 : BasePool := (.leaf ⟨((1625, -4430, -4550), (2626,
    4745, -3682), (5782, -910, 2951)), 4, 2, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0055 : BasePool := (.node gPool5p55_pool55_part_0053
    gPool5p55_pool55_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0056 : BasePool := (.leaf ⟨((1225, -6430, 350), (-526,
    -455,
    -6518), (6418, 1190, -601)), 4, 2, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0057 : BasePool := (.leaf ⟨((-3449, -5518, -790), (-1010,
    -295, 6470), (-5482, 3526, -695)), 4, 4, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0058 : BasePool := (.node gPool5p55_pool55_part_0056
    gPool5p55_pool55_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0059 : BasePool := (.node gPool5p55_pool55_part_0055
    gPool5p55_pool55_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0060 : BasePool := (.node gPool5p55_pool55_part_0052
    gPool5p55_pool55_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0061 : BasePool := (.node gPool5p55_pool55_part_0045
    gPool5p55_pool55_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0062 : BasePool := (.node gPool5p55_pool55_part_0030
    gPool5p55_pool55_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0063 : BasePool := (.leaf ⟨((5159, 2390, 3262), (1562,
    -6055, 1966),
    (3730, -770, -5335)), 2, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0064 : BasePool := (.leaf ⟨((-3165, -4320, 3780), (432,
    4125, 5076), (-5724,
    2700, -1707)), 0, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0065 : BasePool := (.node gPool5p55_pool55_part_0063
    gPool5p55_pool55_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0066 : BasePool := (.leaf ⟨((5417, -3670, -394), (1850,
    3305, -5350), (3194,
    4310, 3767)), 1, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0067 : BasePool := (.leaf ⟨((4087, -2834, -4270), (-2066,
    4087, -4690), (4690, 4270,
    1655)), 2, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0068 : BasePool := (.node gPool5p55_pool55_part_0066
    gPool5p55_pool55_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0069 : BasePool := (.node gPool5p55_pool55_part_0065
    gPool5p55_pool55_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0070 : BasePool := (.leaf ⟨((5209, -3962, -370), (2570,
    3815, -4670),
    (3038, 3566, 4585)), 2, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0071 : BasePool := (.leaf ⟨((-4697, -146, -4570), (4546,
    553, -4690), (490,
    -6530, -295)), 2, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0072 : BasePool := (.node gPool5p55_pool55_part_0070
    gPool5p55_pool55_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0073 : BasePool := (.leaf ⟨((1975, -3898, -4886), (6250,
    1289, 1498), (70,
    -5110, 4105)), 3, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0074 : BasePool := (.leaf ⟨((2645, -5980, 460), (-460,
    299,
    6532), (-5980, -2668,
    -299)), 2, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0075 : BasePool := (.node gPool5p55_pool55_part_0073
    gPool5p55_pool55_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0076 : BasePool := (.node gPool5p55_pool55_part_0072
    gPool5p55_pool55_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0077 : BasePool := (.node gPool5p55_pool55_part_0069
    gPool5p55_pool55_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0078 : BasePool := (.leaf ⟨((-1955, -92, -6256), (5980,
    -1955,
    -1840), (-1840, -6256, 667)), 2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0079 : BasePool := (.leaf ⟨((2645, 5980, -460), (460,
    299,
    6532),
    (5980, -2668, -299)), 3, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0080 : BasePool := (.node gPool5p55_pool55_part_0078
    gPool5p55_pool55_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0081 : BasePool := (.leaf ⟨((-1955, 92, 6256), (-5980,
    -1955, -1840),
    (1840, -6256, 667)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0082 : BasePool := (.leaf ⟨((-6251, 532, 1900), (-1900,
    -3325, -5320), (532,
    -5624, 3325)), 1, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0083 : BasePool := (.node gPool5p55_pool55_part_0081
    gPool5p55_pool55_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0084 : BasePool := (.node gPool5p55_pool55_part_0080
    gPool5p55_pool55_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0085 : BasePool := (.leaf ⟨((-5595, 3240, -1080), (3240,
    5691, 288),
    (1080, -288, -6459)), 0, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0086 : BasePool := (.leaf ⟨((3305, -5650, -350), (1850,
    695,
    6250), (-5350,
    -3250, 1945)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0087 : BasePool := (.node gPool5p55_pool55_part_0085
    gPool5p55_pool55_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0088 : BasePool := (.leaf ⟨((-3285, -2844, 4908), (1020,
    5283, 3744),
    (-5580, 2640, -2205)), 0, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0089 : BasePool := (.leaf ⟨((-3285, 2844, -4908), (-1020,
    5283, 3744), (5580,
    2640, -2205)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0090 : BasePool := (.node gPool5p55_pool55_part_0088
    gPool5p55_pool55_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0091 : BasePool := (.node gPool5p55_pool55_part_0087
    gPool5p55_pool55_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0092 : BasePool := (.node gPool5p55_pool55_part_0084
    gPool5p55_pool55_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0093 : BasePool := (.node gPool5p55_pool55_part_0077
    gPool5p55_pool55_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0094 : BasePool := (.leaf ⟨((-2205, -3276, 5232),
    (-5460, -1557, -3276), (2880, -5460, -2205)), 0, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0095 : BasePool := (.leaf ⟨((2743, -5726, 1630),
    (5426, 3143, 1910), (-2450, 550, 6055)), 1, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0096 : BasePool := (.node gPool5p55_pool55_part_0094
    gPool5p55_pool55_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0097 : BasePool := (.leaf ⟨((-3689, -4802, -2510),
    (5410, -3095, -2030), (302, -3214, 5705)), 1, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0098 : BasePool := (.leaf ⟨((455, 2906, 5858), (-5530,
    3305, -1210), (-3490, -4858, 2681)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0099 : BasePool := (.node gPool5p55_pool55_part_0097
    gPool5p55_pool55_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0100 : BasePool := (.node gPool5p55_pool55_part_0096
    gPool5p55_pool55_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0101 : BasePool := (.leaf ⟨((-1945, -6046,
    1622), (3470, -2455, -4990), (5210, -622, 3929)), 1, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0102 : BasePool := (.leaf ⟨((2695, 5950, 550),
    (-1310, 1177, -6314), (-5830, 2486, 1673)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0103 : BasePool := (.node gPool5p55_pool55_part_0101
    gPool5p55_pool55_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0104 : BasePool := (.leaf ⟨((455, 6518, -526),
    (1190, -601, -6418), (-6430, 350, -1225)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0105 : BasePool := (.leaf ⟨((4105, 4690, -2030), (-4690,
    2423, -3886), (-2030, 3886, 4873)), 1, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0106 : BasePool := (.node gPool5p55_pool55_part_0104
    gPool5p55_pool55_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0107 : BasePool := (.node gPool5p55_pool55_part_0103
    gPool5p55_pool55_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0108 : BasePool := (.node gPool5p55_pool55_part_0100
    gPool5p55_pool55_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0109 : BasePool := (.leaf ⟨((-6055,
    -1630, 1910), (-2450, 2743, -5426), (550, -5726, -3143)), 1, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0110 : BasePool := (.leaf ⟨((1897, -554,
    -6250), (-746, -6503, 350), (-6230, 610, -1945)), 2, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0111 : BasePool := (.node gPool5p55_pool55_part_0109
    gPool5p55_pool55_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0112 : BasePool := (.leaf ⟨((4615, -1514,
    -4402), (-2330, 4615, -4030), (4030, 4402, 2711)), 2, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0113 : BasePool := (.leaf ⟨((-55, -5950,
    -2750), (3730, 2233, -4906), (5390, -1606, 3367)), 2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0114 : BasePool := (.node gPool5p55_pool55_part_0112
    gPool5p55_pool55_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0115 : BasePool := (.node gPool5p55_pool55_part_0111
    gPool5p55_pool55_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0116 : BasePool := (.leaf ⟨((-6505, 338, -734), (-610,
    -5959, 2662), (-530, 2710, 5945)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0117 : BasePool := (.leaf ⟨((3065,
    -58, 5794), (5770, -569, -3058), (530, 6530, -215)), 2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0118 : BasePool := (.node gPool5p55_pool55_part_0116
    gPool5p55_pool55_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0119 : BasePool := (.leaf ⟨((-3655,
    4562, -2966), (-2690, 1591, 5762), (4730, 4430, 985)), 2, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0120 : BasePool := (.leaf ⟨((3415, 5038,
    -2434), (-5570, 2791, -2038), (-530, 3130, 5735)), 2, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0121 : BasePool := (.node gPool5p55_pool55_part_0119
    gPool5p55_pool55_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0122 : BasePool := (.node gPool5p55_pool55_part_0118
    gPool5p55_pool55_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0123 : BasePool := (.node gPool5p55_pool55_part_0115
    gPool5p55_pool55_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0124 : BasePool := (.node gPool5p55_pool55_part_0108
    gPool5p55_pool55_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0125 : BasePool := (.node gPool5p55_pool55_part_0093
    gPool5p55_pool55_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0126 : BasePool := (.node gPool5p55_pool55_part_0062
    gPool5p55_pool55_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0127 : BasePool := (.leaf ⟨((-985, -4730, 4430), (6362,
    -1559, -250), (1234, 4262, 4825)),
    3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0128 : BasePool := (.leaf ⟨((-3625, 2350, -4930), (-5458,
    -1769, 3170), (-194, 5858, 2935)), 3, 1,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0129 : BasePool := (.node gPool5p55_pool55_part_0127
    gPool5p55_pool55_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0130 : BasePool := (.leaf ⟨((-5161, 502, 4010), (2710,
    5255,
    2830), (-2998, 3886, -4345)), 3, 1,
    16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0131 : BasePool := (.leaf ⟨((2455, 5210, 3130), (-218,
    3449,
    -5570), (-6074, 1982, 1465)), 3, 4, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0132 : BasePool := (.node gPool5p55_pool55_part_0130
    gPool5p55_pool55_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0133 : BasePool := (.node gPool5p55_pool55_part_0129
    gPool5p55_pool55_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0134 : BasePool := (.leaf ⟨((1897, 554, 6250), (746,
    -6503,
    350), (6230, 610, -1945)), 3, 4,
    7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0135 : BasePool := (.leaf ⟨((2441, 5962, -1210), (5830,
    -2665, -1370), (-1738, -566, -6295)), 3, 4, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0136 : BasePool := (.node gPool5p55_pool55_part_0134
    gPool5p55_pool55_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0137 : BasePool := (.leaf ⟨((-295, 4570, -4690), (-490,
    -4697, -4546), (-6530, 146, 553)), 3, 5, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0138 : BasePool := (.leaf ⟨((5879, -1778, 2290), (-350,
    -5575, -3430), (2878, 2954, -5095)), 4, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0139 : BasePool := (.node gPool5p55_pool55_part_0137
    gPool5p55_pool55_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0140 : BasePool := (.node gPool5p55_pool55_part_0136
    gPool5p55_pool55_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0141 : BasePool := (.node gPool5p55_pool55_part_0133
    gPool5p55_pool55_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0142 : BasePool := (.leaf ⟨((-4583, 4394, -1630), (394,
    2633, 5990), (4670, 4090, -2105)),
    4, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0143 : BasePool := (.leaf ⟨((4375, -4150, 2570), (1018,
    4151, 4970), (-4774, -2918, 3415)), 4, 4,
    5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0144 : BasePool := (.node gPool5p55_pool55_part_0142
    gPool5p55_pool55_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0145 : BasePool := (.leaf ⟨((-3689, 4802, 2510), (-5410,
    -3095, -2030), (-302, -3214, 5705)), 4,
    4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0146 : BasePool := (.leaf ⟨((455, -6518, 526), (-1190,
    -601,
    -6418), (6430, 350, -1225)), 4, 5, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0147 : BasePool := (.node gPool5p55_pool55_part_0145
    gPool5p55_pool55_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0148 : BasePool := (.node gPool5p55_pool55_part_0144
    gPool5p55_pool55_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0149 : BasePool := (.leaf ⟨((775, -5522, 3446), (6350,
    -121,
    -1622), (1430, 3530, 5335)), 2,
    6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0150 : BasePool := (.leaf ⟨((-695, 6110, -2270), (5650,
    1703, 2854), (3250, -1654, -5447)), 3, 5, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0151 : BasePool := (.node gPool5p55_pool55_part_0149
    gPool5p55_pool55_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0152 : BasePool := (.leaf ⟨((3435, -3204, -4572), (-5220,
    -3747, -1296), (-1980, 4320, -4515)), 0, 5,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0153 : BasePool := (.leaf ⟨((-3095, -3110, 4870), (1318,
    4999, 4030), (-5626, 2882, -1735)), 1, 1, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0154 : BasePool := (.node gPool5p55_pool55_part_0152
    gPool5p55_pool55_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0155 : BasePool := (.node gPool5p55_pool55_part_0151
    gPool5p55_pool55_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0156 : BasePool := (.node gPool5p55_pool55_part_0148
    gPool5p55_pool55_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0157 : BasePool := (.node gPool5p55_pool55_part_0141
    gPool5p55_pool55_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0158 : BasePool := (.leaf ⟨((2105, 4670, -4090), (1630,
    -4583, -4394),
    (-5990, 394, -2633)), 1, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0159 : BasePool := (.leaf ⟨((2695, -2890, 5230), (-5558,
    -3319, 1030), (2194,
    -4858, -3815)), 3, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0160 : BasePool := (.node gPool5p55_pool55_part_0158
    gPool5p55_pool55_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0161 : BasePool := (.leaf ⟨((4615, 1514, 4402), (2330,
    4615,
    -4030),
    (-4030, 4402, 2711)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0162 : BasePool := (.leaf ⟨((-1655, -4690, 4270), (4270,
    -4087, -2834),
    (4690, 2066, 4087)), 3, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0163 : BasePool := (.node gPool5p55_pool55_part_0161
    gPool5p55_pool55_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0164 : BasePool := (.node gPool5p55_pool55_part_0160
    gPool5p55_pool55_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0165 : BasePool := (.leaf ⟨((-6251, -532, -1900), (1900,
    -3325, -5320), (-532, -5624, 3325)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0166 : BasePool := (.leaf ⟨((-2205, 3276, -5232), (5460,
    -1557, -3276), (-2880, -5460, -2205)), 0, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0167 : BasePool := (.node gPool5p55_pool55_part_0165
    gPool5p55_pool55_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0168 : BasePool := (.leaf ⟨((-5305, -50, -3850),
    (3710, 1687, -5134), (1030, -6334, -1337)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0169 : BasePool := (.leaf ⟨((-6055, 1630, -1910), (2450,
    2743, -5426), (-550, -5726, -3143)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0170 : BasePool := (.node gPool5p55_pool55_part_0168
    gPool5p55_pool55_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0171 : BasePool := (.node gPool5p55_pool55_part_0167
    gPool5p55_pool55_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0172 : BasePool := (.node gPool5p55_pool55_part_0164
    gPool5p55_pool55_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0173 : BasePool := (.leaf ⟨((-4825,
    -4150, -1570), (2858, -4681, 3590), (-3394, 1958, 5255)), 1, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0174 : BasePool := (.leaf ⟨((3655,
    -2690, 4730), (-1570, -5977, -2186), (5210, 86, -3977)), 2, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0175 : BasePool := (.node gPool5p55_pool55_part_0173
    gPool5p55_pool55_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0176 : BasePool := (.leaf ⟨((2755, -2660, 5320), (2660,
    -4693, -3724), (5320, 3724, -893)), 1, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0177 : BasePool := (.leaf ⟨((-4635, 2448, 3936), (1680,
    6075, -1800), (-4320, -264, -4923)), 0, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0178 : BasePool := (.node gPool5p55_pool55_part_0176
    gPool5p55_pool55_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0179 : BasePool := (.node gPool5p55_pool55_part_0175
    gPool5p55_pool55_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0180 : BasePool := (.leaf ⟨((189, 3780, 5352), (-60,
    5355,
    -3780), (-6552, 60, 189)), 0, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0181 : BasePool := (.leaf ⟨((-4635, -2448, -3936),
    (-1680,
    6075, -1800), (4320, -264, -4923)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0182 : BasePool := (.node gPool5p55_pool55_part_0180
    gPool5p55_pool55_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0183 : BasePool := (.leaf ⟨((5209, -3038, -2570), (-370,
    -4585, 4670), (-3962, -3566, -3815)), 1, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0184 : BasePool := (.leaf ⟨((4345, -4898, -314), (-3410,
    -2711, -4898), (3530, 3410, -4345)), 1, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0185 : BasePool := (.node gPool5p55_pool55_part_0183
    gPool5p55_pool55_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0186 : BasePool := (.node gPool5p55_pool55_part_0182
    gPool5p55_pool55_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0187 : BasePool := (.node gPool5p55_pool55_part_0179
    gPool5p55_pool55_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0188 : BasePool := (.node gPool5p55_pool55_part_0172
    gPool5p55_pool55_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0189 : BasePool := (.node gPool5p55_pool55_part_0157
    gPool5p55_pool55_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0190 : BasePool := (.leaf ⟨((5495, 3566, -238), (-1070,
    1225, -6350), (-3410,
    5362, 1609)), 1, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0191 : BasePool := (.leaf ⟨((-1031, -5210, 3842), (1258,
    3655, 5294), (-6350, 1570,
    425)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0192 : BasePool := (.node gPool5p55_pool55_part_0190
    gPool5p55_pool55_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0193 : BasePool := (.leaf ⟨((-2455, -5770, -1910), (5210,
    -937, -3866), (3130,
    -2966, 4937)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0194 : BasePool := (.leaf ⟨((695, 6250, 1850), (-2570,
    -1447, 5854), (5990, -1346,
    2297)), 3, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0195 : BasePool := (.node gPool5p55_pool55_part_0193
    gPool5p55_pool55_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0196 : BasePool := (.node gPool5p55_pool55_part_0192
    gPool5p55_pool55_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0197 : BasePool := (.leaf ⟨((-2087, 2834, -5530), (3934,
    -3913, -3490),
    (-4810, -4430, -455)), 4, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0198 : BasePool := (.leaf ⟨((-425, 6350, -1570), (-6158,
    -919, -2050),
    (-2206, 1342, 6025)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0199 : BasePool := (.node gPool5p55_pool55_part_0197
    gPool5p55_pool55_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0200 : BasePool := (.leaf ⟨((1897, -5254, -3430), (-5146,
    -3353,
    2290), (-3590, 2030, -5095)), 4, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0201 : BasePool := (.leaf ⟨((1945, 4226, -4618), (-4030,
    -2855,
    -4310), (-4790, 4118, 1751)), 4, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0202 : BasePool := (.node gPool5p55_pool55_part_0200
    gPool5p55_pool55_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0203 : BasePool := (.node gPool5p55_pool55_part_0199
    gPool5p55_pool55_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0204 : BasePool := (.node gPool5p55_pool55_part_0196
    gPool5p55_pool55_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0205 : BasePool := (.leaf ⟨((-4715, -4508,
    -644), (-3220, 2645, 5060), (-3220, 3956, -4117)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0206 : BasePool := (.leaf ⟨((2455, 6070, 310),
    (-5990, 2473, -986), (-1030, 86, 6473)), 1, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0207 : BasePool := (.node gPool5p55_pool55_part_0205
    gPool5p55_pool55_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0208 : BasePool := (.leaf ⟨((-2345, -5110, 3370),
    (6070, -2407, 574), (790, 3326, 5593)), 3, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0209 : BasePool := (.leaf ⟨((-985, 1826, 6218), (-370,
    -6295, 1790), (6470, -82, 1049)), 1, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0210 : BasePool := (.node gPool5p55_pool55_part_0208
    gPool5p55_pool55_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0211 : BasePool := (.node gPool5p55_pool55_part_0207
    gPool5p55_pool55_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0212 : BasePool := (.leaf ⟨((5465, 1258, 3394),
    (-2330, -3481, 5042), (2770, -5410, -2455)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0213 : BasePool := (.leaf ⟨((3141, 4488, 3600), (5112,
    -4059, 600), (2640, 2520, -5445)), 0, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0214 : BasePool := (.node gPool5p55_pool55_part_0212
    gPool5p55_pool55_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0215 : BasePool := (.leaf ⟨((323, -380, 6536), (-6460,
    1045, 380), (-1064, -6460, -323)), 3, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0216 : BasePool := (.leaf ⟨((4745, -4270, 1490), (-1930,
    -3865,
    -4930), (4090, 3130, -4055)), 1, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0217 : BasePool := (.node gPool5p55_pool55_part_0215
    gPool5p55_pool55_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0218 : BasePool := (.node gPool5p55_pool55_part_0214
    gPool5p55_pool55_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0219 : BasePool := (.node gPool5p55_pool55_part_0211
    gPool5p55_pool55_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0220 : BasePool := (.node gPool5p55_pool55_part_0204
    gPool5p55_pool55_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0221 : BasePool := (.leaf ⟨((215,
    6530, -530), (6470, -295, -1010), (-1030, -490, -6455)), 2, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0222 : BasePool := (.leaf ⟨((-695, 5230,
    3890), (-2570, -3815, 4670), (5990, -1030, 2455)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0223 : BasePool := (.node gPool5p55_pool55_part_0221
    gPool5p55_pool55_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0224 : BasePool := (.leaf ⟨((357,
    -4176, 5040), (-5040, 3045, 2880), (-4176, -4032, -3045)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0225 : BasePool := (.leaf ⟨((6055,
    -1030, 2290), (1630, -2935, -5630), (1910, 5770, -2455)), 3, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0226 : BasePool := (.node gPool5p55_pool55_part_0224
    gPool5p55_pool55_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0227 : BasePool := (.node gPool5p55_pool55_part_0223
    gPool5p55_pool55_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0228 : BasePool := (.leaf ⟨((3627, -1020, 5364), (-36,
    6435,
    1248), (-5460, -720, 3555)), 0, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0229 : BasePool := (.leaf ⟨((315, -2976, 5832), (-4320,
    4293, 2424), (-4920, -3960, -1755)), 0, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0230 : BasePool := (.node gPool5p55_pool55_part_0228
    gPool5p55_pool55_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0231 : BasePool := (.leaf ⟨((-5705, 3130, 790), (1414,
    3865,
    -5102), (-2902, -4270, -4039)), 1, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0232 : BasePool := (.leaf ⟨((-5417, 2710, 2506), (1190,
    5495, -3370), (-3494, -2330, -5033)), 1, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0233 : BasePool := (.node gPool5p55_pool55_part_0231
    gPool5p55_pool55_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0234 : BasePool := (.node gPool5p55_pool55_part_0230
    gPool5p55_pool55_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0235 : BasePool := (.node gPool5p55_pool55_part_0227
    gPool5p55_pool55_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0236 : BasePool := (.leaf ⟨((-5977, 2690, 86), (1570,
    3655,
    -5210), (-2186, -4730, -3977)), 1, 3,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0237 : BasePool := (.leaf ⟨((-233, -4670, 4594), (5410,
    2455, 2770), (-3694, 3890, 3767)), 1, 3, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0238 : BasePool := (.node gPool5p55_pool55_part_0236
    gPool5p55_pool55_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0239 : BasePool := (.leaf ⟨((4151, 4970, -1018), (-2918,
    3415, 4774), (4150, -2570, 4375)), 1, 3,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0240 : BasePool := (.leaf ⟨((-743, -4430, 4774), (5410,
    -3095, -2030), (3626, 3710, 4007)), 1, 3, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0241 : BasePool := (.node gPool5p55_pool55_part_0239
    gPool5p55_pool55_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0242 : BasePool := (.node gPool5p55_pool55_part_0238
    gPool5p55_pool55_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0243 : BasePool := (.leaf ⟨((5353, -1010, 3646), (530,
    6455,
    1010), (-3746, -530, 5353)), 1,
    3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0244 : BasePool := (.leaf ⟨((2473, 2050, -5714), (-1010,
    -5945, -2570), (-5986, 1850, -1927)), 1, 3,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0245 : BasePool := (.node gPool5p55_pool55_part_0243
    gPool5p55_pool55_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0246 : BasePool := (.leaf ⟨((-185, -4970, 4270), (-6202,
    1511, 1490), (-2114, -3998, -4745)), 1,
    4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0247 : BasePool := (.leaf ⟨((-281, 6358, 1570), (6410,
    -55,
    1370), (1342, 1594, -6215)), 1, 4, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0248 : BasePool := (.node gPool5p55_pool55_part_0246
    gPool5p55_pool55_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0249 : BasePool := (.node gPool5p55_pool55_part_0245
    gPool5p55_pool55_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0250 : BasePool := (.node gPool5p55_pool55_part_0242
    gPool5p55_pool55_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0251 : BasePool := (.node gPool5p55_pool55_part_0235
    gPool5p55_pool55_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0252 : BasePool := (.node gPool5p55_pool55_part_0220
    gPool5p55_pool55_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0253 : BasePool := (.node gPool5p55_pool55_part_0189
    gPool5p55_pool55_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0254 : BasePool := (.node gPool5p55_pool55_part_0126
    gPool5p55_pool55_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0255 : BasePool := (.leaf ⟨((55, 6550, 250), (1370,
    233, -6406), (-6410, 106, -1367)), 1, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0256 : BasePool := (.leaf ⟨((985, -6218, -1826), (-6470,
    -1049,
    82), (-370, 1790, -6295)), 1, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0257 : BasePool := (.node gPool5p55_pool55_part_0255
    gPool5p55_pool55_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0258 : BasePool := (.leaf ⟨((6055, -2510, -70), (-818,
    -1799,
    -6250), (2374, 5782, -1975)), 2, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0259 : BasePool := (.leaf ⟨((-2393, -6074, 590), (-3274,
    743, -5630),
    (5150, -2350, -3305)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0260 : BasePool := (.node gPool5p55_pool55_part_0258
    gPool5p55_pool55_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0261 : BasePool := (.node gPool5p55_pool55_part_0257
    gPool5p55_pool55_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0262 : BasePool := (.leaf ⟨((4409, -2338, -4250), (-350,
    5575, -3430), (4838, 2534, 3625)), 2, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0263 : BasePool := (.leaf ⟨((-1609, 3638, -5210), (-5770,
    1415,
    2770), (2662, 5266, 2855)), 2, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0264 : BasePool := (.node gPool5p55_pool55_part_0262
    gPool5p55_pool55_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0265 : BasePool := (.leaf ⟨((3065, 4670, 3430), (-3886,
    4535,
    -2702), (-4298, -770, 4889)), 2, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0266 : BasePool := (.leaf ⟨((1511, -6298, -1010), (3050,
    1625,
    -5570), (5602, 814, 3305)), 2, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0267 : BasePool := (.node gPool5p55_pool55_part_0265
    gPool5p55_pool55_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0268 : BasePool := (.node gPool5p55_pool55_part_0264
    gPool5p55_pool55_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0269 : BasePool := (.node gPool5p55_pool55_part_0261
    gPool5p55_pool55_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0270 : BasePool := (.leaf ⟨((-3943, 3974,
    -3410), (-5126, -2057, 3530), (1070, 4790, 4345)), 2, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0271 : BasePool := (.leaf ⟨((-2569, 5942, 1030),
    (4550, 1175, 4570), (3958, 2506, -4585)), 2, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0272 : BasePool := (.node gPool5p55_pool55_part_0270
    gPool5p55_pool55_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0273 : BasePool := (.leaf ⟨((-1687, -5134, -3710),
    (6334, -1337, -1030), (50, -3850, 5305)), 2, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0274 : BasePool := (.leaf ⟨((6169, -1742, 1370), (-2050,
    -6025, 1570), (842, -1906, -6215)), 2, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0275 : BasePool := (.node gPool5p55_pool55_part_0273
    gPool5p55_pool55_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0276 : BasePool := (.node gPool5p55_pool55_part_0272
    gPool5p55_pool55_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0277 : BasePool := (.leaf ⟨((4409, 4838, -350),
    (-4250, 3625, -3430), (-2338, 2534, 5575)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0278 : BasePool := (.leaf ⟨((-6055, -70, -2510),
    (-1450, 5447, 3346), (2050, 3646, -5047)), 2, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0279 : BasePool := (.node gPool5p55_pool55_part_0277
    gPool5p55_pool55_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0280 : BasePool := (.leaf ⟨((455, 5858, -2906),
    (-3490, 2681, 4858), (5530, 1210, 3305)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0281 : BasePool := (.leaf ⟨((3305, 5390, -1730), (-5650,
    3017, -1394), (-350, 2194, 6167)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0282 : BasePool := (.node gPool5p55_pool55_part_0280
    gPool5p55_pool55_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0283 : BasePool := (.node gPool5p55_pool55_part_0279
    gPool5p55_pool55_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0284 : BasePool := (.node gPool5p55_pool55_part_0276
    gPool5p55_pool55_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0285 : BasePool := (.node gPool5p55_pool55_part_0269
    gPool5p55_pool55_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0286 : BasePool := (.leaf ⟨((1895, 5990, 1870), (-2890,
    2567, -5294), (-5570, 706, 3383)), 2, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0287 : BasePool := (.leaf ⟨((4825,
    -2858, -3394), (-4150, -4681, -1958), (-1570, 3590, -5255)), 2, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0288 : BasePool := (.node gPool5p55_pool55_part_0286
    gPool5p55_pool55_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0289 : BasePool := (.leaf ⟨((455, 6506, 658), (-2330,
    -455,
    6110), (6110, -658, 2281)), 2, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0290 : BasePool := (.leaf ⟨((5305,
    -3110, 2270), (-3050, -5753, -754), (2350, -446, -6103)), 2, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0291 : BasePool := (.node gPool5p55_pool55_part_0289
    gPool5p55_pool55_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0292 : BasePool := (.node gPool5p55_pool55_part_0288
    gPool5p55_pool55_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0293 : BasePool := (.leaf ⟨((-1945, -3250, 5350), (3470,
    4103, 3754), (-5210, 3946, 503)), 2, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0294 : BasePool := (.leaf ⟨((-4985, 3922, -1654), (4030,
    3529, -3778), (-1370, -3890, -5095)), 2, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0295 : BasePool := (.node gPool5p55_pool55_part_0293
    gPool5p55_pool55_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0296 : BasePool := (.leaf ⟨((-1415, -2018, 6074), (-2770,
    5801, 1282), (-5770, -2290, -2105)), 2, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0297 : BasePool := (.leaf ⟨((-55, -6550, 250), (1370,
    233,
    6406), (-6410, 106, 1367)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0298 : BasePool := (.node gPool5p55_pool55_part_0296
    gPool5p55_pool55_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0299 : BasePool := (.node gPool5p55_pool55_part_0295
    gPool5p55_pool55_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0300 : BasePool := (.node gPool5p55_pool55_part_0292
    gPool5p55_pool55_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0301 : BasePool := (.leaf ⟨((-6265, 1922, 154), (-1870,
    -5929, -2078), (-470, -2030, 6215)), 2, 6,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0302 : BasePool := (.leaf ⟨((3449, -218, 5570), (5210,
    2455,
    -3130), (-1982, 6074, 1465)), 3, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0303 : BasePool := (.node gPool5p55_pool55_part_0301
    gPool5p55_pool55_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0304 : BasePool := (.leaf ⟨((4039, 5102, 790), (4270,
    -3865,
    3130), (2902, -1414, -5705)), 3, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0305 : BasePool := (.leaf ⟨((-3271, 3022, -4810), (5090,
    -905, -4030), (-2522, -5746, -1895)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0306 : BasePool := (.node gPool5p55_pool55_part_0304
    gPool5p55_pool55_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0307 : BasePool := (.node gPool5p55_pool55_part_0303
    gPool5p55_pool55_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0308 : BasePool := (.leaf ⟨((-1049, -82, -6470), (-1790,
    -6295, 370), (-6218, 1826, 985)), 3, 1,
    19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0309 : BasePool := (.leaf ⟨((-2233, 4906, -3730), (-1606,
    3367, 5390), (5950, 2750, 55)), 3, 1, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0310 : BasePool := (.node gPool5p55_pool55_part_0308
    gPool5p55_pool55_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0311 : BasePool := (.leaf ⟨((1063, 170, 6466), (6410,
    -905,
    -1030), (866, 6490, -313)), 3, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0312 : BasePool := (.leaf ⟨((2473, 5570, -2414), (-5150,
    3305, 2350), (3214, 1010, 5623)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0313 : BasePool := (.node gPool5p55_pool55_part_0311
    gPool5p55_pool55_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0314 : BasePool := (.node gPool5p55_pool55_part_0310
    gPool5p55_pool55_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0315 : BasePool := (.node gPool5p55_pool55_part_0307
    gPool5p55_pool55_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0316 : BasePool := (.node gPool5p55_pool55_part_0300
    gPool5p55_pool55_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0317 : BasePool := (.node gPool5p55_pool55_part_0285
    gPool5p55_pool55_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0318 : BasePool := (.leaf ⟨((-569, 4250, -4958), (-6358,
    775, 1394), (1490,
    4930, 4055)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0319 : BasePool := (.leaf ⟨((6503, -350, 746), (-610,
    1945,
    6230), (-554, -6250,
    1897)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0320 : BasePool := (.node gPool5p55_pool55_part_0318
    gPool5p55_pool55_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0321 : BasePool := (.leaf ⟨((-3575, 4430, 3250), (5486,
    2665, 2402), (302, 4030,
    -5161)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0322 : BasePool := (.leaf ⟨((1225, -6070, -2150), (-2954,
    1415, -5678), (5722, 2030,
    -2471)), 3, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0323 : BasePool := (.node gPool5p55_pool55_part_0321
    gPool5p55_pool55_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0324 : BasePool := (.node gPool5p55_pool55_part_0320
    gPool5p55_pool55_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0325 : BasePool := (.leaf ⟨((-2935, 1030, -5770), (3526,
    5465, -818),
    (4682, -3470, -3001)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0326 : BasePool := (.leaf ⟨((-6151, 610, -2182), (2018,
    4345, -4474), (1030,
    -4870, -4265)), 3, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0327 : BasePool := (.node gPool5p55_pool55_part_0325
    gPool5p55_pool55_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0328 : BasePool := (.leaf ⟨((2039, 6070, -1402), (5398,
    -985, 3586),
    (3110, -2270, -5305)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0329 : BasePool := (.leaf ⟨((-3143, -2710, 5074), (3850,
    3305, 4150),
    (-4274, 4970, 7)), 3, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0330 : BasePool := (.node gPool5p55_pool55_part_0328
    gPool5p55_pool55_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0331 : BasePool := (.node gPool5p55_pool55_part_0327
    gPool5p55_pool55_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0332 : BasePool := (.node gPool5p55_pool55_part_0324
    gPool5p55_pool55_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0333 : BasePool := (.leaf ⟨((3815, -5330, -70), (-5326,
    -3815, 218), (-218, -70, -6551)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0334 : BasePool := (.leaf ⟨((2359, 3710, -4862), (5762,
    -3095,
    434), (-2050, -4430, -4375)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0335 : BasePool := (.node gPool5p55_pool55_part_0333
    gPool5p55_pool55_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0336 : BasePool := (.leaf ⟨((5335, -3130, 2170), (-3338,
    -5641, 70), (1834, -1162, -6185)), 3, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0337 : BasePool := (.leaf ⟨((2087, 3934, -4810), (-2834,
    -3913,
    -4430), (-5530, 3490, 455)), 3, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0338 : BasePool := (.node gPool5p55_pool55_part_0336
    gPool5p55_pool55_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0339 : BasePool := (.node gPool5p55_pool55_part_0335
    gPool5p55_pool55_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0340 : BasePool := (.leaf ⟨((-1015, -2402, 6014),
    (-770, 6089, 2302), (-6430, -350, -1225)), 3, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0341 : BasePool := (.leaf ⟨((1975, 4958, -3806), (6050,
    -2519, -142), (-1570, -3470, -5335)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0342 : BasePool := (.node gPool5p55_pool55_part_0340
    gPool5p55_pool55_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0343 : BasePool := (.leaf ⟨((6055, -2506, -158),
    (-1030, -2855, 5810), (-2290, -5342, -3031)), 3, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0344 : BasePool := (.leaf ⟨((-3625, -5294, -1342),
    (4930, -3865, 1930), (-2350, 58, 6119)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0345 : BasePool := (.node gPool5p55_pool55_part_0343
    gPool5p55_pool55_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0346 : BasePool := (.node gPool5p55_pool55_part_0342
    gPool5p55_pool55_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0347 : BasePool := (.node gPool5p55_pool55_part_0339
    gPool5p55_pool55_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0348 : BasePool := (.node gPool5p55_pool55_part_0332
    gPool5p55_pool55_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0349 : BasePool := (.leaf ⟨((2455, 6074, -218), (3130,
    -1465, -5570), (-5210, 1982, -3449)), 3, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0350 : BasePool := (.leaf ⟨((4055, -5150, 50), (-50,
    -103,
    -6554), (5150, 4054, -103)), 3, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0351 : BasePool := (.node gPool5p55_pool55_part_0349
    gPool5p55_pool55_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0352 : BasePool := (.leaf ⟨((-5305, 3682, -1126), (3710,
    5401, 182), (1030, -490, -6455)), 3, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0353 : BasePool := (.leaf ⟨((-3305, 5630, -590), (-2350,
    -743, 6074), (5150, 3274, 2393)), 3, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0354 : BasePool := (.node gPool5p55_pool55_part_0352
    gPool5p55_pool55_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0355 : BasePool := (.node gPool5p55_pool55_part_0351
    gPool5p55_pool55_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0356 : BasePool := (.leaf ⟨((695, -5990, 2570), (-1850,
    2297, 5854), (-6250, -1346, -1447)), 3, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0357 : BasePool := (.leaf ⟨((-6055, 2374, 818), (-70,
    1975,
    -6250), (-2510, -5782, -1799)), 3, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0358 : BasePool := (.node gPool5p55_pool55_part_0356
    gPool5p55_pool55_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0359 : BasePool := (.leaf ⟨((5495, -2330, -2710), (3370,
    5033, 2506), (1190, -3494, 5417)), 3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0360 : BasePool := (.leaf ⟨((-4345, 4474, 2018), (-4870,
    -4265, -1030), (610, -2182, 6151)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0361 : BasePool := (.node gPool5p55_pool55_part_0359
    gPool5p55_pool55_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0362 : BasePool := (.node gPool5p55_pool55_part_0358
    gPool5p55_pool55_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0363 : BasePool := (.node gPool5p55_pool55_part_0355
    gPool5p55_pool55_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0364 : BasePool := (.leaf ⟨((3305, -4286, 3698), (5630,
    2935, -1630), (-590, 3998, 5161)),
    3, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0365 : BasePool := (.leaf ⟨((-5545, 3190, 1430), (1430,
    -377, 6386), (3190, 5714, -377)), 3, 6,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0366 : BasePool := (.node gPool5p55_pool55_part_0364
    gPool5p55_pool55_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0367 : BasePool := (.leaf ⟨((-2345, -6070, -790), (4666,
    -1225, -4438), (3962, -2150, 4759)), 4,
    3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0368 : BasePool := (.leaf ⟨((425, 1570, -6350), (-5294,
    -3655, -1258), (-3842, 5210, 1031)), 4, 3, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0369 : BasePool := (.node gPool5p55_pool55_part_0367
    gPool5p55_pool55_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0370 : BasePool := (.node gPool5p55_pool55_part_0366
    gPool5p55_pool55_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0371 : BasePool := (.leaf ⟨((5879, -1430, -2522), (-2522,
    -5335, -2854), (-1430, 3530,
    -5335)), 4, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0372 : BasePool := (.leaf ⟨((-281, 6410, -1342), (-6358,
    55,
    1594), (1570, 1370, 6215)),
    4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0373 : BasePool := (.node gPool5p55_pool55_part_0371
    gPool5p55_pool55_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0374 : BasePool := (.leaf ⟨((-3449, 5210, 1982), (-218,
    -2455, 6074), (5570, 3130, 1465)),
    4, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0375 : BasePool := (.leaf ⟨((-5063, 2834, 3050), (334,
    5063,
    -4150), (-4150, -3050, -4055)), 4, 4,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0376 : BasePool := (.node gPool5p55_pool55_part_0374
    gPool5p55_pool55_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0377 : BasePool := (.node gPool5p55_pool55_part_0373
    gPool5p55_pool55_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0378 : BasePool := (.node gPool5p55_pool55_part_0370
    gPool5p55_pool55_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0379 : BasePool := (.node gPool5p55_pool55_part_0363
    gPool5p55_pool55_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0380 : BasePool := (.node gPool5p55_pool55_part_0348
    gPool5p55_pool55_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0381 : BasePool := (.node gPool5p55_pool55_part_0317
    gPool5p55_pool55_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0382 : BasePool := (.leaf ⟨((2233, -3094, 5330), (806,
    5767, 3010), (-6110, -370, 2345)), 4, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0383 : BasePool := (.leaf ⟨((-889, 5902, 2710), (-5810,
    -1945,
    2330), (2902, -2086, 5495)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0384 : BasePool := (.node gPool5p55_pool55_part_0382
    gPool5p55_pool55_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0385 : BasePool := (.leaf ⟨((-5959, 2662, 610), (2710,
    5945,
    530), (-338, 734, -6505)), 4, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0386 : BasePool := (.leaf ⟨((6089, -2402, -350), (-770,
    -1015, -6430),
    (2302, 6014, -1225)), 4, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0387 : BasePool := (.node gPool5p55_pool55_part_0385
    gPool5p55_pool55_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0388 : BasePool := (.node gPool5p55_pool55_part_0384
    gPool5p55_pool55_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0389 : BasePool := (.leaf ⟨((-3577, 4486, -3170), (4886,
    4327, 610), (2510, -2030, -5705)), 4, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0390 : BasePool := (.leaf ⟨((2759, 5938, 310), (2350,
    -775,
    -6070), (-5462, 2666, -2455)), 4, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0391 : BasePool := (.node gPool5p55_pool55_part_0389
    gPool5p55_pool55_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0392 : BasePool := (.leaf ⟨((5591, -1238, 3190), (-2150,
    -6025, 1430), (2662, -2266, -5545)), 4, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0393 : BasePool := (.leaf ⟨((-1465, -6386, 202), (5570,
    -1175,
    3250), (-3130, 898, 5689)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0394 : BasePool := (.node gPool5p55_pool55_part_0392
    gPool5p55_pool55_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0395 : BasePool := (.node gPool5p55_pool55_part_0391
    gPool5p55_pool55_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0396 : BasePool := (.node gPool5p55_pool55_part_0388
    gPool5p55_pool55_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0397 : BasePool := (.leaf ⟨((2695, -2194, 5558),
    (5230, 3815, -1030), (-2890, 4858, 3319)), 4, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0398 : BasePool := (.leaf ⟨((-4585, -4274, 1918), (370,
    2345, 6110), (-4670, 4382, -1399)), 4, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0399 : BasePool := (.node gPool5p55_pool55_part_0397
    gPool5p55_pool55_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0400 : BasePool := (.leaf ⟨((3305, -4286, -3698),
    (5630, 2935, 1630), (590, -3998, 5161)), 4, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0401 : BasePool := (.leaf ⟨((-2455, -5462, -2666), (310,
    2759, -5938), (6070, -2350, -775)), 4, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0402 : BasePool := (.node gPool5p55_pool55_part_0400
    gPool5p55_pool55_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0403 : BasePool := (.node gPool5p55_pool55_part_0399
    gPool5p55_pool55_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0404 : BasePool := (.leaf ⟨((-1895, -3670,
    5090), (1030, 5063, 4034), (-6190, 1966, -887)), 4, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0405 : BasePool := (.leaf ⟨((695, 790, -6470),
    (-1850, 6263, 566), (6250, 1766, 887)), 4, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0406 : BasePool := (.node gPool5p55_pool55_part_0404
    gPool5p55_pool55_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0407 : BasePool := (.leaf ⟨((2755, 2660, -5320),
    (-2660, -4693, -3724), (-5320, 3724, -893)), 4, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0408 : BasePool := (.leaf ⟨((-981, -3492, 5460),
    (5892, -2781, -720), (2700, 4800, 3555)), 0, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0409 : BasePool := (.node gPool5p55_pool55_part_0407
    gPool5p55_pool55_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0410 : BasePool := (.node gPool5p55_pool55_part_0406
    gPool5p55_pool55_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0411 : BasePool := (.node gPool5p55_pool55_part_0403
    gPool5p55_pool55_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0412 : BasePool := (.node gPool5p55_pool55_part_0396
    gPool5p55_pool55_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0413 : BasePool := (.leaf ⟨((189, -3780, -5352), (60,
    5355,
    -3780), (6552, 60, 189)), 0, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0414 : BasePool := (.leaf ⟨((-425,
    -6350, 1570), (6158, -919, -2050), (2206, 1342, 6025)), 1, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0415 : BasePool := (.node gPool5p55_pool55_part_0413
    gPool5p55_pool55_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0416 : BasePool := (.leaf ⟨((-2441,
    1738, 5830), (1210, 6295, -1370), (-5962, 566, -2665)), 1, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0417 : BasePool := (.leaf ⟨((1897, 5254,
    3430), (5146, -3353, 2290), (3590, 2030, -5095)), 1, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0418 : BasePool := (.node gPool5p55_pool55_part_0416
    gPool5p55_pool55_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0419 : BasePool := (.node gPool5p55_pool55_part_0415
    gPool5p55_pool55_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0420 : BasePool := (.leaf ⟨((2935, -5630, 1630), (-2638,
    359, 5990), (-5234, -3338, -2105)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0421 : BasePool := (.leaf ⟨((-695, -6110, 2270), (-5650,
    1703, 2854), (-3250, -1654, -5447)), 2, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0422 : BasePool := (.node gPool5p55_pool55_part_0420
    gPool5p55_pool55_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0423 : BasePool := (.leaf ⟨((695, -6250, -1850), (2570,
    -1447, 5854), (-5990, -1346, 2297)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0424 : BasePool := (.leaf ⟨((-1031, 5210, -3842), (-1258,
    3655, 5294), (6350, 1570, 425)), 3, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0425 : BasePool := (.node gPool5p55_pool55_part_0423
    gPool5p55_pool55_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0426 : BasePool := (.node gPool5p55_pool55_part_0422
    gPool5p55_pool55_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0427 : BasePool := (.node gPool5p55_pool55_part_0419
    gPool5p55_pool55_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0428 : BasePool := (.leaf ⟨((4585, 4670, 370), (-1918,
    1399,
    6110), (4274, -4382, 2345)), 3,
    4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0429 : BasePool := (.leaf ⟨((-55, 4306, -4942), (4130,
    -3815, -3370), (-5090, -3142, -2681)), 3, 5, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0430 : BasePool := (.node gPool5p55_pool55_part_0428
    gPool5p55_pool55_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0431 : BasePool := (.leaf ⟨((-185, 6398, 1414), (-2030,
    1289, -6098), (-6230, -610, 1945)), 3, 5, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0432 : BasePool := (.leaf ⟨((-2455, 5770, 1910), (-5210,
    -937, -3866), (-3130, -2966, 4937)), 3, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0433 : BasePool := (.node gPool5p55_pool55_part_0431
    gPool5p55_pool55_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0434 : BasePool := (.node gPool5p55_pool55_part_0430
    gPool5p55_pool55_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0435 : BasePool := (.leaf ⟨((-4825, 4150, 1570), (-2858,
    -4681, 3590), (3394, 1958, 5255)),
    4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0436 : BasePool := (.leaf ⟨((5209, 3038, 2570), (370,
    -4585,
    4670), (3962, -3566, -3815)), 4, 4,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0437 : BasePool := (.node gPool5p55_pool55_part_0435
    gPool5p55_pool55_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0438 : BasePool := (.leaf ⟨((-1945, 6046, -1622), (-3470,
    -2455, -4990), (-5210, -622, 3929)),
    4, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0439 : BasePool := (.leaf ⟨((4345, 4898, 314), (3410,
    -2711,
    -4898), (-3530, 3410, -4345)), 4, 5,
    20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0440 : BasePool := (.node gPool5p55_pool55_part_0438
    gPool5p55_pool55_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0441 : BasePool := (.node gPool5p55_pool55_part_0437
    gPool5p55_pool55_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0442 : BasePool := (.node gPool5p55_pool55_part_0434
    gPool5p55_pool55_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0443 : BasePool := (.node gPool5p55_pool55_part_0427
    gPool5p55_pool55_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0444 : BasePool := (.node gPool5p55_pool55_part_0412
    gPool5p55_pool55_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0445 : BasePool := (.leaf ⟨((4985, 3514, -2402), (1030,
    -4585,
    -4570), (-4130, 3098, -4039)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0446 : BasePool := (.leaf ⟨((695, -2570, -5990), (-5230,
    -3815,
    1030), (-3890, 4670, -2455)), 4, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0447 : BasePool := (.node gPool5p55_pool55_part_0445
    gPool5p55_pool55_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0448 : BasePool := (.leaf ⟨((1415, -5678, -2954), (-2030,
    2471, -5722), (6070, 2150, -1225)), 4, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0449 : BasePool := (.leaf ⟨((3141, -4488, -3600), (-5112,
    -4059, 600), (-2640, 2520, -5445)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0450 : BasePool := (.node gPool5p55_pool55_part_0448
    gPool5p55_pool55_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0451 : BasePool := (.node gPool5p55_pool55_part_0447
    gPool5p55_pool55_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0452 : BasePool := (.leaf ⟨((5465, -1258,
    -3394), (2330, -3481, 5042), (-2770, -5410, -2455)), 1, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0453 : BasePool := (.leaf ⟨((-2345, 5110,
    -3370), (-6070, -2407, 574), (-790, 3326, 5593)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0454 : BasePool := (.node gPool5p55_pool55_part_0452
    gPool5p55_pool55_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0455 : BasePool := (.leaf ⟨((-985,
    -1826, -6218), (370, -6295, 1790), (-6470, -82, 1049)), 4, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0456 : BasePool := (.leaf ⟨((-4715, 4508,
    644), (3220, 2645, 5060), (3220, 3956, -4117)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0457 : BasePool := (.node gPool5p55_pool55_part_0455
    gPool5p55_pool55_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0458 : BasePool := (.node gPool5p55_pool55_part_0454
    gPool5p55_pool55_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0459 : BasePool := (.node gPool5p55_pool55_part_0451
    gPool5p55_pool55_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0460 : BasePool := (.leaf ⟨((-6503, -350, -746), (610,
    1945,
    -6230), (554, -6250, -1897)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0461 : BasePool := (.leaf ⟨((2455,
    -5210, -3130), (218, 3449, -5570), (6074, 1982, 1465)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0462 : BasePool := (.node gPool5p55_pool55_part_0460
    gPool5p55_pool55_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0463 : BasePool := (.leaf ⟨((2441,
    -5962, 1210), (-5830, -2665, -1370), (1738, -566, -6295)), 2, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0464 : BasePool := (.leaf ⟨((-5161,
    -502, -4010), (-2710, 5255, 2830), (2998, 3886, -4345)), 2, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0465 : BasePool := (.node gPool5p55_pool55_part_0463
    gPool5p55_pool55_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0466 : BasePool := (.node gPool5p55_pool55_part_0462
    gPool5p55_pool55_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0467 : BasePool := (.leaf ⟨((-3625, -2350, 4930), (5458,
    -1769, 3170), (194, 5858, 2935)), 2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0468 : BasePool := (.leaf ⟨((5209, 3962, 370), (-2570,
    3815,
    -4670), (-3038, 3566, 4585)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0469 : BasePool := (.node gPool5p55_pool55_part_0467
    gPool5p55_pool55_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0470 : BasePool := (.leaf ⟨((-55, 5950, 2750), (-3730,
    2233,
    -4906), (-5390, -1606, 3367)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0471 : BasePool := (.leaf ⟨((-6505, -338, 734), (610,
    -5959,
    2662), (530, 2710, 5945)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0472 : BasePool := (.node gPool5p55_pool55_part_0470
    gPool5p55_pool55_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0473 : BasePool := (.node gPool5p55_pool55_part_0469
    gPool5p55_pool55_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0474 : BasePool := (.node gPool5p55_pool55_part_0466
    gPool5p55_pool55_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0475 : BasePool := (.node gPool5p55_pool55_part_0459
    gPool5p55_pool55_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0476 : BasePool := (.leaf ⟨((-3655, -4562, 2966), (2690,
    1591, 5762), (-4730, 4430, 985)), 3, 6,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0477 : BasePool := (.leaf ⟨((3065, 58, -5794), (-5770,
    -569,
    -3058), (-530, 6530, -215)), 3, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0478 : BasePool := (.node gPool5p55_pool55_part_0476
    gPool5p55_pool55_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0479 : BasePool := (.leaf ⟨((3415, -5038, 2434), (5570,
    2791, -2038), (530, 3130, 5735)), 3, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0480 : BasePool := (.leaf ⟨((2743, 5726, -1630), (-5426,
    3143, 1910), (2450, 550, 6055)), 4, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0481 : BasePool := (.node gPool5p55_pool55_part_0479
    gPool5p55_pool55_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0482 : BasePool := (.node gPool5p55_pool55_part_0478
    gPool5p55_pool55_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0483 : BasePool := (.leaf ⟨((-4697, 146, 4570), (-4546,
    553,
    -4690), (-490, -6530, -295)), 3, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0484 : BasePool := (.leaf ⟨((3655, 2690, -4730), (1570,
    -5977, -2186), (-5210, 86, -3977)), 3, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0485 : BasePool := (.node gPool5p55_pool55_part_0483
    gPool5p55_pool55_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0486 : BasePool := (.leaf ⟨((4873, -1414, -4150), (-4214,
    -3223, -3850), (-1210, 5530, -3305)), 4, 4, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0487 : BasePool := (.leaf ⟨((-3095, 3110, -4870), (-1318,
    4999, 4030), (5626, 2882, -1735)), 4, 4, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0488 : BasePool := (.node gPool5p55_pool55_part_0486
    gPool5p55_pool55_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0489 : BasePool := (.node gPool5p55_pool55_part_0485
    gPool5p55_pool55_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0490 : BasePool := (.node gPool5p55_pool55_part_0482
    gPool5p55_pool55_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0491 : BasePool := (.leaf ⟨((3435, 3204, 4572), (5220,
    -3747, -1296), (1980, 4320,
    -4515)), 0, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0492 : BasePool := (.leaf ⟨((2695, 2890, -5230), (5558,
    -3319, 1030), (-2194, -4858,
    -3815)), 2, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0493 : BasePool := (.node gPool5p55_pool55_part_0491
    gPool5p55_pool55_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0494 : BasePool := (.leaf ⟨((-1655, 4690, -4270), (-4270,
    -4087, -2834), (-4690,
    2066, 4087)), 2, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0495 : BasePool := (.leaf ⟨((775, 5522, -3446), (-6350,
    -121, -1622), (-1430, 3530,
    5335)), 3, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0496 : BasePool := (.node gPool5p55_pool55_part_0494
    gPool5p55_pool55_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0497 : BasePool := (.node gPool5p55_pool55_part_0493
    gPool5p55_pool55_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0498 : BasePool := (.leaf ⟨((2105, -4670, 4090), (-1630,
    -4583, -4394),
    (5990, 394, -2633)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0499 : BasePool := (.leaf ⟨((-3449, 5518, 790), (1010,
    -295,
    6470), (5482,
    3526, -695)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0500 : BasePool := (.node gPool5p55_pool55_part_0498
    gPool5p55_pool55_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0501 : BasePool := (.leaf ⟨((1625, 4430, 4550), (-2626,
    4745, -3682),
    (-5782, -910, 2951)), 1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0502 : BasePool := (.leaf ⟨((1225, 6430, -350), (526,
    -455,
    -6518), (-6418,
    1190, -601)), 1, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0503 : BasePool := (.node gPool5p55_pool55_part_0501
    gPool5p55_pool55_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0504 : BasePool := (.node gPool5p55_pool55_part_0500
    gPool5p55_pool55_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0505 : BasePool := (.node gPool5p55_pool55_part_0497
    gPool5p55_pool55_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0506 : BasePool := (.node gPool5p55_pool55_part_0490
    gPool5p55_pool55_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0507 : BasePool := (.node gPool5p55_pool55_part_0475
    gPool5p55_pool55_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0508 : BasePool := (.node gPool5p55_pool55_part_0444
    gPool5p55_pool55_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0509 : BasePool := (.node gPool5p55_pool55_part_0381
    gPool5p55_pool55_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p55_pool55_part_0510 : BasePool := (.node gPool5p55_pool55_part_0254
    gPool5p55_pool55_part_0509)

/-- Generated certificate root. -/
noncomputable def pool55 : BasePool := gPool5p55_pool55_part_0510

theorem pool55_ok : poolValid 19 23 dirs19 dirs23 pool55 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
