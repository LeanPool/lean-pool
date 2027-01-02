/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p73 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool73` for the quad geo pool6p73 case. -/
noncomputable abbrev gPool6p73_pool73Part0000 : BasePool := (.leaf ⟨((-7735, 16, 2912), (-1040,
    -7735, -2720), (2720, -2912, 7241)), 3, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0001 : BasePool := (.leaf ⟨((-2135, -2728, 7504), (-1880,
    7721, 2272), (-7760, -1120, -2615)), 3, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0002 : BasePool := (.node gPool6p73_pool73Part0000
    gPool6p73_pool73Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0003 : BasePool := (.leaf ⟨((-2135, -5080, -6160),
    (-88, 6391, -5240), (7984, -1288, -1705)), 4, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0004 : BasePool := (.leaf ⟨((4553, 5104, -4640), (496,
    5303, 6320), (6880, -3760, 2615)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0005 : BasePool := (.node gPool6p73_pool73Part0003
    gPool6p73_pool73Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0006 : BasePool := (.node gPool6p73_pool73Part0002
    gPool6p73_pool73Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0007 : BasePool := (.leaf ⟨((-5575, -1700,
    5860), (3548, -7361, 1240), (4964, 3352, 5695)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0008 : BasePool := (.leaf ⟨((3881, 1408, -7160),
    (3520, -7465, 440), (-6392, -3256, -4105)), 4, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0009 : BasePool := (.node gPool6p73_pool73Part0007
    gPool6p73_pool73Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0010 : BasePool := (.leaf ⟨((-4609, 88,
    -6860), (2440, 7745, -1540), (6412, -2884, -4345)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0011 : BasePool := (.leaf ⟨((4417, 956, 6920),
    (-6844, 2233, 4060), (-1400, -7900, 1985)), 4, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0012 : BasePool := (.node gPool6p73_pool73Part0010
    gPool6p73_pool73Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0013 : BasePool := (.node gPool6p73_pool73Part0009
    gPool6p73_pool73Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0014 : BasePool := (.node gPool6p73_pool73Part0006
    gPool6p73_pool73Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0015 : BasePool := (.leaf ⟨((3583, -844, 7400), (5044,
    -5767, -3100), (5480, 5860, -1985)), 4, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0016 : BasePool := (.leaf ⟨((-7393, -2876, 2320), (-1124,
    -3193, -7540), (3520, -7060, 2465)), 4, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0017 : BasePool := (.node gPool6p73_pool73Part0015
    gPool6p73_pool73Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0018 : BasePool := (.leaf ⟨((-1351, 8068, 1180), (-2140,
    -1505, 7840), (7868, 976, 2335)), 4, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0019 : BasePool := (.leaf ⟨((377, 3364, 7540), (-5564,
    -5473, 2720), (6100, -5200, 2015)), 4, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0020 : BasePool := (.node gPool6p73_pool73Part0018
    gPool6p73_pool73Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0021 : BasePool := (.node gPool6p73_pool73Part0017
    gPool6p73_pool73Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0022 : BasePool := (.leaf ⟨((6751, -4768, 20), (-3760,
    -5345, -5060), (2932, 4124, -6535)), 4, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0023 : BasePool := (.leaf ⟨((-41, 5888, -5800), (-5120,
    4535, 4640), (6488, 3616, 3625)), 4, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0024 : BasePool := (.node gPool6p73_pool73Part0022
    gPool6p73_pool73Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0025 : BasePool := (.leaf ⟨((-2681, 7508, 2180), (-5740,
    -3455, 4840), (5308, 56, 6335)), 4, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0026 : BasePool := (.leaf ⟨((-3041, -2212, -7360),
    (-5380,
    6265, 340), (5488, 4916, -3745)), 4, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0027 : BasePool := (.node gPool6p73_pool73Part0025
    gPool6p73_pool73Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0028 : BasePool := (.node gPool6p73_pool73Part0024
    gPool6p73_pool73Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0029 : BasePool := (.node gPool6p73_pool73Part0021
    gPool6p73_pool73Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0030 : BasePool := (.node gPool6p73_pool73Part0014
    gPool6p73_pool73Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0031 : BasePool := (.leaf ⟨((6985, 848, -4336), (3280,
    4439,
    6152), (2960, -6920, 3415)), 4,
    5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0032 : BasePool := (.leaf ⟨((3625, -232, 7424), (-7400,
    599,
    3632), (-640, -8240, 55)), 4, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0033 : BasePool := (.node gPool6p73_pool73Part0031
    gPool6p73_pool73Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0034 : BasePool := (.leaf ⟨((5345, -2624, -5732), (-3760,
    4705, -5660), (5060, 6268, 1849)), 4, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0035 : BasePool := (.leaf ⟨((1415, 7876, 2068), (5060,
    -2495, 6040), (6380, 232, -5249)), 4, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0036 : BasePool := (.node gPool6p73_pool73Part0034
    gPool6p73_pool73Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0037 : BasePool := (.node gPool6p73_pool73Part0033
    gPool6p73_pool73Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0038 : BasePool := (.leaf ⟨((575, -4904, 6628), (-7640,
    -2815, -1420), (3100, -6028, -4729)), 4, 5, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0039 : BasePool := (.leaf ⟨((7585, -640, -3220), (-3280,
    -1823, -7364), (-140, 8036, -1927)), 4, 5, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0040 : BasePool := (.node gPool6p73_pool73Part0038
    gPool6p73_pool73Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0041 : BasePool := (.leaf ⟨((3265, 440, 7580), (-7400,
    -1663, 3284), (1700, -8084, -263)), 4, 6, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0042 : BasePool := (.leaf ⟨((-1495, -728, -8096), (-6440,
    5129, 728), (4960, 6440, -1495)), 4, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0043 : BasePool := (.node gPool6p73_pool73Part0041
    gPool6p73_pool73Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0044 : BasePool := (.node gPool6p73_pool73Part0040
    gPool6p73_pool73Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0045 : BasePool := (.node gPool6p73_pool73Part0037
    gPool6p73_pool73Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0046 : BasePool := (.leaf ⟨((-4535, -1312, -6784), (6880,
    -1609, -4288), (-640, -8000,
    1975)), 4, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0047 : BasePool := (.leaf ⟨((-1015, -1160, -8120), (8200,
    -343, -976), (-200, -8176,
    1193)), 4, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0048 : BasePool := (.node gPool6p73_pool73Part0046
    gPool6p73_pool73Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0049 : BasePool := (.leaf ⟨((4735, -1736, -6548), (5960,
    4865, 3020), (3220,
    -6452, 4039)), 1, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0050 : BasePool := (.leaf ⟨((-7735, 800, 2800), (2720,
    4823,
    6136), (-1040, 6664,
    -4777)), 2, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0051 : BasePool := (.node gPool6p73_pool73Part0049
    gPool6p73_pool73Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0052 : BasePool := (.node gPool6p73_pool73Part0048
    gPool6p73_pool73Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0053 : BasePool := (.leaf ⟨((3335, 7340, -1820), (-6380,
    1663, -4984),
    (-4060, 3416, 6337)), 2, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0054 : BasePool := (.leaf ⟨((5825, 4124, 4168), (-5860,
    4295, 3940), (-200,
    -5732, 5951)), 2, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0055 : BasePool := (.node gPool6p73_pool73Part0053
    gPool6p73_pool73Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0056 : BasePool := (.leaf ⟨((-6265, -3500, -4100),
    (-5260,
    2593, 5824),
    (-1180, 7024, -4193)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0057 : BasePool := (.leaf ⟨((6535, 2828, 4196), (-3020,
    7679, -472),
    (-4060, -1160, 7105)), 4, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0058 : BasePool := (.node gPool6p73_pool73Part0056
    gPool6p73_pool73Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0059 : BasePool := (.node gPool6p73_pool73Part0055
    gPool6p73_pool73Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0060 : BasePool := (.node gPool6p73_pool73Part0052
    gPool6p73_pool73Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0061 : BasePool := (.node gPool6p73_pool73Part0045
    gPool6p73_pool73Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0062 : BasePool := (.node gPool6p73_pool73Part0030
    gPool6p73_pool73Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0063 : BasePool := (.leaf ⟨((-4865,
    -5960, 3020), (-4120, -265, -7160), (5260, -5720, -2815)), 2, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0064 : BasePool := (.leaf ⟨((-7105,
    -3640, 2140), (1160, 2345, 7840), (-4060, 7040, -1505)), 2, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0065 : BasePool := (.node gPool6p73_pool73Part0063
    gPool6p73_pool73Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0066 : BasePool := (.leaf ⟨((3625, 5800, -4640), (-4952,
    -1961, -6320), (-5536, 5552, 2615)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0067 : BasePool := (.leaf ⟨((-6337, 1820, -4984), (4060,
    -3335, -6380), (-3416, -7340, 1663)), 1, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0068 : BasePool := (.node gPool6p73_pool73Part0066
    gPool6p73_pool73Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0069 : BasePool := (.node gPool6p73_pool73Part0065
    gPool6p73_pool73Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0070 : BasePool := (.leaf ⟨((-5281, -4192, -4780),
    (-6320,
    2785, 4540), (-692, 6556, -4985)), 1, 4, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0071 : BasePool := (.leaf ⟨((2975, 2300, -7360), (4508,
    -6919, -340), (-6256, -3892, -3745)), 1, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0072 : BasePool := (.node gPool6p73_pool73Part0070
    gPool6p73_pool73Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0073 : BasePool := (.leaf ⟨((-319, -8008, -2020), (8120,
    65,
    -1540), (1508, -2044, 7865)), 1, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0074 : BasePool := (.leaf ⟨((4735, -4820, -4760), (3500,
    6713, -3316), (5800, -116, 5887)), 1, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0075 : BasePool := (.node gPool6p73_pool73Part0073
    gPool6p73_pool73Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0076 : BasePool := (.node gPool6p73_pool73Part0072
    gPool6p73_pool73Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0077 : BasePool := (.node gPool6p73_pool73Part0069
    gPool6p73_pool73Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0078 : BasePool := (.leaf ⟨((1721, -7972, -1340), (3620,
    1985, -7160), (7228, 904, 3905)),
    2, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0079 : BasePool := (.leaf ⟨((-6017, -2156, 5240), (-4756,
    -2233, -6380), (3080, -7660, 385)), 2, 1,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0080 : BasePool := (.node gPool6p73_pool73Part0078
    gPool6p73_pool73Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0081 : BasePool := (.leaf ⟨((-1505, 4060, 7040), (4988,
    -5191, 4060), (6416, 4988, -1505)), 2,
    1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0082 : BasePool := (.leaf ⟨((1375, 400, -8140), (8128,
    -671,
    1340), (-596, -8228, -505)), 2, 1, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0083 : BasePool := (.node gPool6p73_pool73Part0081
    gPool6p73_pool73Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0084 : BasePool := (.node gPool6p73_pool73Part0080
    gPool6p73_pool73Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0085 : BasePool := (.leaf ⟨((1799, 2132, 7780), (8020,
    385,
    -1960), (-868, 7976, -1985)), 2,
    1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0086 : BasePool := (.leaf ⟨((-4025, -6500, 3140), (6748,
    -2111, 4280), (-2564, 4648, 6335)), 2, 1, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0087 : BasePool := (.node gPool6p73_pool73Part0085
    gPool6p73_pool73Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0088 : BasePool := (.leaf ⟨((-4183, -4144, 5800), (-3056,
    -5033, -5800), (6440, -5080, 1015)), 2, 1,
    20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0089 : BasePool := (.leaf ⟨((-7105, -2140, 3640), (-1508,
    -5369, -6100), (3944, -5908, 4225)), 2, 1, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0090 : BasePool := (.node gPool6p73_pool73Part0088
    gPool6p73_pool73Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0091 : BasePool := (.node gPool6p73_pool73Part0087
    gPool6p73_pool73Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0092 : BasePool := (.node gPool6p73_pool73Part0084
    gPool6p73_pool73Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0093 : BasePool := (.node gPool6p73_pool73Part0077
    gPool6p73_pool73Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0094 : BasePool := (.leaf ⟨((5897, -1000, 5704), (5720,
    -265, -5960), (904,
    8200, 503)), 2, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0095 : BasePool := (.leaf ⟨((-6713, -3500, -3316), (4820,
    -4735, -4760), (116, -5800,
    5887)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0096 : BasePool := (.node gPool6p73_pool73Part0094
    gPool6p73_pool73Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0097 : BasePool := (.leaf ⟨((5575, -140, -6100), (2156,
    7775, 1792), (5708, -2800,
    5281)), 2, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0098 : BasePool := (.leaf ⟨((511, -4280, 7052), (8248,
    385,
    -364), (-140, 7060, 4295)), 2,
    3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0099 : BasePool := (.node gPool6p73_pool73Part0097
    gPool6p73_pool73Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0100 : BasePool := (.node gPool6p73_pool73Part0096
    gPool6p73_pool73Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0101 : BasePool := (.leaf ⟨((-1751, 4768, -6520), (6880,
    -2615, -3760), (-4232,
    -6224, -3415)), 2, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0102 : BasePool := (.leaf ⟨((-6559, 2912, -4100), (-3280,
    -7585, -140), (-3812,
    1516, 7175)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0103 : BasePool := (.node gPool6p73_pool73Part0101
    gPool6p73_pool73Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0104 : BasePool := (.leaf ⟨((-8135, 580, 1340), (892,
    -4031,
    7160), (1156,
    7192, 3905)), 2, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0105 : BasePool := (.leaf ⟨((1537, -5516, 5960), (-5684,
    -5063, -3220), (5800, -3500,
    -4735)), 2, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0106 : BasePool := (.node gPool6p73_pool73Part0104
    gPool6p73_pool73Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0107 : BasePool := (.node gPool6p73_pool73Part0103
    gPool6p73_pool73Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0108 : BasePool := (.node gPool6p73_pool73Part0100
    gPool6p73_pool73Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0109 : BasePool := (.leaf ⟨((-1271, 3928, 7160), (1240,
    7255,
    -3760), (-8072, 496, -1705)), 2, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0110 : BasePool := (.leaf ⟨((-4511, -6752, -1540),
    (-4400,
    1375,
    6860), (-5348, 4564, -4345)), 2, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0111 : BasePool := (.node gPool6p73_pool73Part0109
    gPool6p73_pool73Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0112 : BasePool := (.leaf ⟨((-1535, 6580, 4760), (-6412,
    1991, -4820), (-4984, -4588, 4735)), 2, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0113 : BasePool := (.leaf ⟨((2335, -3760, -6980), (1856,
    -6815, 4292), (-7708, -2780, -1081)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0114 : BasePool := (.node gPool6p73_pool73Part0112
    gPool6p73_pool73Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0115 : BasePool := (.node gPool6p73_pool73Part0111
    gPool6p73_pool73Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0116 : BasePool := (.leaf ⟨((-4865, 1460,
    6520), (5684, -3335, 4988), (3512, 7420, 959)), 3, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0117 : BasePool := (.leaf ⟨((-5951, 200, -5732),
    (4168, 5825, -4124), (3940, -5860, -4295)), 3, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0118 : BasePool := (.node gPool6p73_pool73Part0116
    gPool6p73_pool73Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0119 : BasePool := (.leaf ⟨((5063, -3500,
    5516), (-3220, 4735, 5960), (-5684, -5800, 1537)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0120 : BasePool := (.leaf ⟨((4417, 3644,
    -5960), (2044, -7417, -3020), (-6680, 140, -4865)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0121 : BasePool := (.node gPool6p73_pool73Part0119
    gPool6p73_pool73Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0122 : BasePool := (.node gPool6p73_pool73Part0118
    gPool6p73_pool73Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0123 : BasePool := (.node gPool6p73_pool73Part0115
    gPool6p73_pool73Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0124 : BasePool := (.node gPool6p73_pool73Part0108
    gPool6p73_pool73Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0125 : BasePool := (.node gPool6p73_pool73Part0093
    gPool6p73_pool73Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0126 : BasePool := (.node gPool6p73_pool73Part0062
    gPool6p73_pool73Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0127 : BasePool := (.leaf ⟨((-4183, -6056, -3760), (344,
    4183, -7120), (7120, -3760,
    -1865)), 3, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0128 : BasePool := (.leaf ⟨((2057, 6376, 4840), (7976,
    -2057, -680), (680, 4840, -6665)),
    4, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0129 : BasePool := (.node gPool6p73_pool73Part0127
    gPool6p73_pool73Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0130 : BasePool := (.leaf ⟨((7393, 1124, -3520), (2876,
    3193, 7060), (2320, -7540, 2465)),
    4, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0131 : BasePool := (.leaf ⟨((3913, 6416, 3440), (16,
    -3913,
    7280), (7280, -3440, -1865)), 4, 4, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0132 : BasePool := (.node gPool6p73_pool73Part0130
    gPool6p73_pool73Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0133 : BasePool := (.node gPool6p73_pool73Part0129
    gPool6p73_pool73Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0134 : BasePool := (.leaf ⟨((-1985, -3100, 7400), (-3620,
    -6457, -3676), (7160, -4124,
    193)), 4, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0135 : BasePool := (.leaf ⟨((7277, -3914, 190), (-3686,
    -6973, -2470), (1330, 2090, -7885)),
    4, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0136 : BasePool := (.node gPool6p73_pool73Part0134
    gPool6p73_pool73Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0137 : BasePool := (.leaf ⟨((3837, 6966, 2250), (7290,
    -3405, -1890), (-666, 2862, -7725)),
    0, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0138 : BasePool := (.leaf ⟨((7965, 1590, -1530), (1530,
    -8109, -462), (-1590, 162, -8109)), 0, 5,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0139 : BasePool := (.node gPool6p73_pool73Part0137
    gPool6p73_pool73Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0140 : BasePool := (.node gPool6p73_pool73Part0136
    gPool6p73_pool73Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0141 : BasePool := (.node gPool6p73_pool73Part0133
    gPool6p73_pool73Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0142 : BasePool := (.leaf ⟨((4255, -4960, 5060), (368,
    6049,
    5620), (-7076,
    -2668, 3335)), 4, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0143 : BasePool := (.leaf ⟨((1505, -8060, -1040), (5668,
    1799, -5740), (5824, 332,
    5855)), 4, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0144 : BasePool := (.node gPool6p73_pool73Part0142
    gPool6p73_pool73Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0145 : BasePool := (.leaf ⟨((6815, 3620, -2960), (580,
    4537,
    6884), (4640, -5884,
    3487)), 2, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0146 : BasePool := (.leaf ⟨((-575, -8200, 860), (-1208,
    -769, -8140), (8156, -692,
    -1145)), 4, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0147 : BasePool := (.node gPool6p73_pool73Part0145
    gPool6p73_pool73Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0148 : BasePool := (.node gPool6p73_pool73Part0144
    gPool6p73_pool73Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0149 : BasePool := (.leaf ⟨((7777, -1564, -2320), (2564,
    6727, 4060),
    (1120, -4540, 6815)), 4, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0150 : BasePool := (.leaf ⟨((-2925, -5478, 5454), (-6390,
    4995, 1590), (-4350,
    -3654, -6003)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0151 : BasePool := (.node gPool6p73_pool73Part0149
    gPool6p73_pool73Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0152 : BasePool := (.leaf ⟨((5235, -270, -6390), (-4050,
    -6531, -3042),
    (-4950, 5058, -4269)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0153 : BasePool := (.leaf ⟨((6919, 3892, -2300), (340,
    3745,
    7360), (4508,
    -6256, 2975)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0154 : BasePool := (.node gPool6p73_pool73Part0152
    gPool6p73_pool73Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0155 : BasePool := (.node gPool6p73_pool73Part0151
    gPool6p73_pool73Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0156 : BasePool := (.node gPool6p73_pool73Part0148
    gPool6p73_pool73Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0157 : BasePool := (.node gPool6p73_pool73Part0141
    gPool6p73_pool73Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0158 : BasePool := (.leaf ⟨((-7745, 1540, -2440),
    (-892, 5369, 6220), (2744, 6092, -4865)), 2, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0159 : BasePool := (.leaf ⟨((7105, -1960, 3740), (2552,
    -3839, -6860), (3364, 7052, -2695)), 4, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0160 : BasePool := (.node gPool6p73_pool73Part0158
    gPool6p73_pool73Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0161 : BasePool := (.leaf ⟨((-2551, -5032, 6040),
    (-680, -6185, -5440), (7832, -2176, 1495)), 2, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0162 : BasePool := (.leaf ⟨((65, 5180, -6440), (-5572,
    -4729, -3860), (-6104, 4372, 3455)), 2, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0163 : BasePool := (.node gPool6p73_pool73Part0161
    gPool6p73_pool73Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0164 : BasePool := (.node gPool6p73_pool73Part0160
    gPool6p73_pool73Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0165 : BasePool := (.leaf ⟨((-671, -8228,
    400), (1340, -505, -8140), (8128, -596, 1375)), 1, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0166 : BasePool := (.leaf ⟨((5855, -1312, -5684),
    (1040, 8159, -812), (5740, -140, 5945)), 2, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0167 : BasePool := (.node gPool6p73_pool73Part0165
    gPool6p73_pool73Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0168 : BasePool := (.leaf ⟨((3745, -5684, -4688),
    (7340, 3335, 1820), (640, -4988, 6559)), 1, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0169 : BasePool := (.leaf ⟨((4169, -6208, 3520), (-3520,
    -5335, -5240), (6208, 1144, -5335)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0170 : BasePool := (.node gPool6p73_pool73Part0168
    gPool6p73_pool73Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0171 : BasePool := (.node gPool6p73_pool73Part0167
    gPool6p73_pool73Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0172 : BasePool := (.node gPool6p73_pool73Part0164
    gPool6p73_pool73Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0173 : BasePool := (.leaf ⟨((1081,
    7708, -2780), (6980, -2335, -3760), (-4292, -1856, -6815)), 1, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0174 : BasePool := (.leaf ⟨((1985,
    5480, -5860), (-7400, 3583, 844), (3100, 5044, 5767)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0175 : BasePool := (.node gPool6p73_pool73Part0173
    gPool6p73_pool73Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0176 : BasePool := (.leaf ⟨((-5447,
    6196, 500), (-1196, -1697, 8000), (6100, 5200, 2015)), 2, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0177 : BasePool := (.leaf ⟨((-1207, 2576,
    -7760), (-8176, -457, 1120), (-80, 7840, 2615)), 2, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0178 : BasePool := (.node gPool6p73_pool73Part0176
    gPool6p73_pool73Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0179 : BasePool := (.node gPool6p73_pool73Part0175
    gPool6p73_pool73Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0180 : BasePool := (.leaf ⟨((-7367, 3556, -1180), (-2044,
    -1633, 7840), (3140, 7280, 2335)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0181 : BasePool := (.leaf ⟨((-3935, -2720, 6740), (7120,
    97,
    4196), (-1460, 7804, 2297)), 2, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0182 : BasePool := (.node gPool6p73_pool73Part0180
    gPool6p73_pool73Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0183 : BasePool := (.leaf ⟨((-7465, 2552, 2464), (3080,
    7511, 1552), (-1760, 2320, -7735)), 2, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0184 : BasePool := (.leaf ⟨((-4423, 6964, 500), (-1964,
    -673, -8000), (-6700, -4400, 2015)), 3, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0185 : BasePool := (.node gPool6p73_pool73Part0183
    gPool6p73_pool73Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0186 : BasePool := (.node gPool6p73_pool73Part0182
    gPool6p73_pool73Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0187 : BasePool := (.node gPool6p73_pool73Part0179
    gPool6p73_pool73Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0188 : BasePool := (.node gPool6p73_pool73Part0172
    gPool6p73_pool73Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0189 : BasePool := (.node gPool6p73_pool73Part0157
    gPool6p73_pool73Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0190 : BasePool := (.leaf ⟨((-6665, -680, -4840), (-2008,
    -7081, 3760), (-4456, 4208,
    5545)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0191 : BasePool := (.leaf ⟨((-7127, 736, -4120), (-4064,
    727, 7160), (1000, 8200, -265)),
    2, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0192 : BasePool := (.node gPool6p73_pool73Part0190
    gPool6p73_pool73Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0193 : BasePool := (.leaf ⟨((-65, -8120, 1540), (280,
    1537,
    8116), (-8260, 116, 263)), 1,
    5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0194 : BasePool := (.leaf ⟨((-7175, -3364, 2348), (2140,
    -7105, -3640), (3500, -2552, 7039)), 4, 5,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0195 : BasePool := (.node gPool6p73_pool73Part0193
    gPool6p73_pool73Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0196 : BasePool := (.node gPool6p73_pool73Part0192
    gPool6p73_pool73Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0197 : BasePool := (.leaf ⟨((8163, -270, -1266), (834,
    -5085, 6462), (-990, -6510,
    -4995)), 0, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0198 : BasePool := (.leaf ⟨((2349, 3618, 7050), (1218,
    7101,
    -4050), (-7830, 2190, 1485)),
    0, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0199 : BasePool := (.node gPool6p73_pool73Part0197
    gPool6p73_pool73Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0200 : BasePool := (.leaf ⟨((-189, 4230, 7098), (7530,
    -2835, 1890), (3402, 6510, -3789)),
    0, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0201 : BasePool := (.leaf ⟨((673, -4400, 6964), (8000,
    2015,
    500), (-1964, 6700, 4423)), 1, 2, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0202 : BasePool := (.node gPool6p73_pool73Part0200
    gPool6p73_pool73Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0203 : BasePool := (.node gPool6p73_pool73Part0199
    gPool6p73_pool73Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0204 : BasePool := (.node gPool6p73_pool73Part0196
    gPool6p73_pool73Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0205 : BasePool := (.leaf ⟨((4553, -2320, -6496), (-6160,
    2135, -5080), (3104, 7640,
    -553)), 1, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0206 : BasePool := (.leaf ⟨((3497, 5480, -5104), (-2920,
    6185, 4640), (6896, -160, 4553)),
    1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0207 : BasePool := (.node gPool6p73_pool73Part0205
    gPool6p73_pool73Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0208 : BasePool := (.leaf ⟨((-2465, -7760, 1420), (7424,
    -2785, -2332), (2668, 580, 7801)),
    1, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0209 : BasePool := (.leaf ⟨((-2815, -5260, 5720), (-3916,
    6215, 3788), (-6712, -1420, -4609)), 1,
    3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0210 : BasePool := (.node gPool6p73_pool73Part0208
    gPool6p73_pool73Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0211 : BasePool := (.node gPool6p73_pool73Part0207
    gPool6p73_pool73Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0212 : BasePool := (.leaf ⟨((97, -2720, 7804), (7120,
    -3935,
    -1460), (4196, 6740,
    2297)), 1, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0213 : BasePool := (.leaf ⟨((3625, 5800, -4640), (3928,
    -5879, -4280), (-6304, -328,
    -5335)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0214 : BasePool := (.node gPool6p73_pool73Part0212
    gPool6p73_pool73Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0215 : BasePool := (.leaf ⟨((6625, 4900, 640), (-2692,
    2681,
    7340), (4144, -6092,
    3745)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0216 : BasePool := (.leaf ⟨((-7255, -1960, 3440), (-3752,
    1111, -7280), (1264, -7952,
    -1865)), 1, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0217 : BasePool := (.node gPool6p73_pool73Part0215
    gPool6p73_pool73Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0218 : BasePool := (.node gPool6p73_pool73Part0214
    gPool6p73_pool73Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0219 : BasePool := (.node gPool6p73_pool73Part0211
    gPool6p73_pool73Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0220 : BasePool := (.node gPool6p73_pool73Part0204
    gPool6p73_pool73Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0221 : BasePool := (.leaf ⟨((-5215, 5120, 3860), (5488,
    991, 6100), (3316, 6412, -4025)), 1, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0222 : BasePool := (.leaf ⟨((-1271, 3928, -7160), (1240,
    7255,
    3760), (8072, -496, -1705)), 1, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0223 : BasePool := (.node gPool6p73_pool73Part0221
    gPool6p73_pool73Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0224 : BasePool := (.leaf ⟨((2135, -6160, -5080), (-2320,
    4553, -6496), (7640, 3104, -553)), 1, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0225 : BasePool := (.leaf ⟨((-7745, -2876, 232), (-1660,
    4985,
    6380), (-2360, 5932, -5249)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0226 : BasePool := (.node gPool6p73_pool73Part0224
    gPool6p73_pool73Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0227 : BasePool := (.node gPool6p73_pool73Part0223
    gPool6p73_pool73Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0228 : BasePool := (.leaf ⟨((-2345, 1312, 7816),
    (-7840, 809, -2488), (-1160, -8120, 1015)), 1, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0229 : BasePool := (.leaf ⟨((7105, -1508, -3944),
    (3740, 5831, 4508), (1960, -5660, 5695)), 1, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0230 : BasePool := (.node gPool6p73_pool73Part0228
    gPool6p73_pool73Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0231 : BasePool := (.leaf ⟨((6905, -3052,
    -3364), (4340, 6239, 3248), (1340, -4480, 6815)), 1, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0232 : BasePool := (.leaf ⟨((673, 160, -8236),
    (-7760, 2785, -580), (2764, 7780, 377)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0233 : BasePool := (.node gPool6p73_pool73Part0231
    gPool6p73_pool73Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0234 : BasePool := (.node gPool6p73_pool73Part0230
    gPool6p73_pool73Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0235 : BasePool := (.node gPool6p73_pool73Part0227
    gPool6p73_pool73Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0236 : BasePool := (.leaf ⟨((3529,
    160, 7472), (-2272, 7895, 904), (-7120, -2440, 3415)), 2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0237 : BasePool := (.leaf ⟨((-1799, 1780,
    7868), (-6668, -4865, -424), (4540, -6440, 2495)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0238 : BasePool := (.node gPool6p73_pool73Part0236
    gPool6p73_pool73Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0239 : BasePool := (.leaf ⟨((-1705,
    5240, 6160), (7304, -1705, 3472), (3472, 6160, -4279)), 2, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0240 : BasePool := (.leaf ⟨((6719, -220,
    -4808), (-4708, 1415, -6644), (1000, 8140, 1025)), 2, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0241 : BasePool := (.node gPool6p73_pool73Part0239
    gPool6p73_pool73Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0242 : BasePool := (.node gPool6p73_pool73Part0238
    gPool6p73_pool73Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0243 : BasePool := (.leaf ⟨((-3655, -7060, 2260), (-116,
    -2465, -7888), (7412, -3520, 991)), 2, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0244 : BasePool := (.leaf ⟨((4409, 6980, 388), (3812,
    -2785,
    6784), (5860, -3440, -4705)), 2, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0245 : BasePool := (.node gPool6p73_pool73Part0243
    gPool6p73_pool73Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0246 : BasePool := (.leaf ⟨((3017, -6256, 4480), (5744,
    5033, 3160), (-5120, 1960, 6185)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0247 : BasePool := (.leaf ⟨((-959,
    -4988, -6520), (7420, -3335, 1460), (-3512, -5684, 4865)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0248 : BasePool := (.node gPool6p73_pool73Part0246
    gPool6p73_pool73Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0249 : BasePool := (.node gPool6p73_pool73Part0245
    gPool6p73_pool73Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0250 : BasePool := (.node gPool6p73_pool73Part0242
    gPool6p73_pool73Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0251 : BasePool := (.node gPool6p73_pool73Part0235
    gPool6p73_pool73Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0252 : BasePool := (.node gPool6p73_pool73Part0220
    gPool6p73_pool73Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0253 : BasePool := (.node gPool6p73_pool73Part0189
    gPool6p73_pool73Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0254 : BasePool := (.node gPool6p73_pool73Part0126
    gPool6p73_pool73Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0255 : BasePool := (.leaf ⟨((-1505, 2140, -7840), (8068,
    1351, -1180), (976,
    -7868, -2335)), 2, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0256 : BasePool := (.leaf ⟨((2465, 6380, -4640), (7052,
    -3961, -1700), (-3536,
    -3452, -6625)), 2, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0257 : BasePool := (.node gPool6p73_pool73Part0255
    gPool6p73_pool73Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0258 : BasePool := (.leaf ⟨((2465, 6380, -4640), (-3188,
    -3641, -6700),
    (-7216, 3788, 1375)), 2, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0259 : BasePool := (.leaf ⟨((-2233, -7756, 1780), (-4756,
    2783, 6160),
    (-6380, 640, -5215)), 2, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0260 : BasePool := (.node gPool6p73_pool73Part0258
    gPool6p73_pool73Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0261 : BasePool := (.node gPool6p73_pool73Part0257
    gPool6p73_pool73Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0262 : BasePool := (.leaf ⟨((185, 6020, -5660), (-7868,
    -1601, -1960), (-2524, 5432, 5695)), 2, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0263 : BasePool := (.leaf ⟨((-6185, 160, 5480), (-4640,
    -4553, -5104), (2920, -6896, 3497)), 2, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0264 : BasePool := (.node gPool6p73_pool73Part0262
    gPool6p73_pool73Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0265 : BasePool := (.leaf ⟨((-65, 8008, -2044),
    (-8120, 319, 1508), (1540, 2020, 7865)), 2, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0266 : BasePool := (.leaf ⟨((4535, 4640, -5120), (-4640,
    6583, 1856), (5120, 1856, 6217)), 2, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0267 : BasePool := (.node gPool6p73_pool73Part0265
    gPool6p73_pool73Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0268 : BasePool := (.node gPool6p73_pool73Part0264
    gPool6p73_pool73Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0269 : BasePool := (.node gPool6p73_pool73Part0261
    gPool6p73_pool73Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0270 : BasePool := (.leaf ⟨((7265, 3716,
    1312), (-3940, 6905, 2260), (-80, -2612, 7841)), 2, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0271 : BasePool := (.leaf ⟨((4105, -3160, -6440),
    (5464, 6185, 448), (4648, -4480, 5161)), 3, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0272 : BasePool := (.node gPool6p73_pool73Part0270
    gPool6p73_pool73Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0273 : BasePool := (.leaf ⟨((2233, 2156, 7660),
    (-4756, -6017, 3080), (6380, -5240, -385)), 3, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0274 : BasePool := (.leaf ⟨((-2015, 2720, 7540), (7312,
    3809, 580), (-3284, 6812, -3335)), 3, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0275 : BasePool := (.node gPool6p73_pool73Part0273
    gPool6p73_pool73Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0276 : BasePool := (.node gPool6p73_pool73Part0272
    gPool6p73_pool73Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0277 : BasePool := (.leaf ⟨((1495, -4960,
    -6440), (-1568, -6601, 4720), (-7976, 368, -2135)), 3, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0278 : BasePool := (.leaf ⟨((1609, -1312,
    -8000), (-6880, -4535, -640), (-4288, 6784, -1975)), 3, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0279 : BasePool := (.node gPool6p73_pool73Part0277
    gPool6p73_pool73Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0280 : BasePool := (.leaf ⟨((5855,
    -1040, -5740), (-1312, -8159, 140), (-5684, 812, -5945)), 3, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0281 : BasePool := (.leaf ⟨((-3415, 904,
    7472), (-2440, -7895, -160), (7120, -2272, 3529)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0282 : BasePool := (.node gPool6p73_pool73Part0280
    gPool6p73_pool73Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0283 : BasePool := (.node gPool6p73_pool73Part0279
    gPool6p73_pool73Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0284 : BasePool := (.node gPool6p73_pool73Part0276
    gPool6p73_pool73Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0285 : BasePool := (.node gPool6p73_pool73Part0269
    gPool6p73_pool73Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0286 : BasePool := (.leaf ⟨((4865, -3896, -5428), (1160,
    7105, -4060), (6580, 1628, 4729)), 3, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0287 : BasePool := (.leaf ⟨((-7255, 1264, 3752), (3440,
    -1865, 7280), (1960, 7952, 1111)), 3, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0288 : BasePool := (.node gPool6p73_pool73Part0286
    gPool6p73_pool73Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0289 : BasePool := (.leaf ⟨((-3455, 428, -7496), (4460,
    -6521, -2428), (-6040, -5060, 2495)), 3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0290 : BasePool := (.leaf ⟨((-6265, -4100, 3500), (-1180,
    -4193, -7024), (5260, -5824, 2593)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0291 : BasePool := (.node gPool6p73_pool73Part0289
    gPool6p73_pool73Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0292 : BasePool := (.node gPool6p73_pool73Part0288
    gPool6p73_pool73Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0293 : BasePool := (.leaf ⟨((-3905, -7192, 1156), (7160,
    -4031, -892), (1340, 580, 8135)), 3, 6, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0294 : BasePool := (.leaf ⟨((3335, -1460, -7420), (6380,
    4897, 1904), (4060, -6496, 3103)), 3, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0295 : BasePool := (.node gPool6p73_pool73Part0293
    gPool6p73_pool73Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0296 : BasePool := (.leaf ⟨((4705, -388, 6784), (5860,
    4409,
    -3812), (-3440, 6980, 2785)), 3, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0297 : BasePool := (.leaf ⟨((-343, -1160, 8176), (8200,
    -1015, 200), (976, 8120, 1193)), 4, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0298 : BasePool := (.node gPool6p73_pool73Part0296
    gPool6p73_pool73Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0299 : BasePool := (.node gPool6p73_pool73Part0295
    gPool6p73_pool73Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0300 : BasePool := (.node gPool6p73_pool73Part0292
    gPool6p73_pool73Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0301 : BasePool := (.leaf ⟨((-6905, 860, 4460), (-3676,
    -5825, -4568), (2668, -5800, 5249)), 4, 2,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0302 : BasePool := (.leaf ⟨((6625, -640, -4900), (-1424,
    -8095, -868), (-4732, 1540, -6599)), 4, 3, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0303 : BasePool := (.node gPool6p73_pool73Part0301
    gPool6p73_pool73Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0304 : BasePool := (.leaf ⟨((-575, 2360, -7900), (-7064,
    -4225, -748), (-4252, 6700, 2311)), 4, 3,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0305 : BasePool := (.leaf ⟨((-3487, 2020, 7216), (-5380,
    -6215, -860), (5216, -5060, 3937)), 4, 3, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0306 : BasePool := (.node gPool6p73_pool73Part0304
    gPool6p73_pool73Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0307 : BasePool := (.node gPool6p73_pool73Part0303
    gPool6p73_pool73Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0308 : BasePool := (.leaf ⟨((4031, -4808, 5380), (5800,
    5825, 860), (-4292, 3356, 6215)), 4,
    4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0309 : BasePool := (.leaf ⟨((5921, 4672, -3380), (3760,
    545,
    7340), (4372, -6796, -1735)), 4, 4, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0310 : BasePool := (.node gPool6p73_pool73Part0308
    gPool6p73_pool73Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0311 : BasePool := (.leaf ⟨((-8135, 20, 1460), (340,
    8063,
    1784), (-1420, 1816, -7937)), 4, 5, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0312 : BasePool := (.leaf ⟨((185, -4004, 7228), (8060,
    -1505, -1040), (1820, 7072, 3871)), 4, 5, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0313 : BasePool := (.node gPool6p73_pool73Part0311
    gPool6p73_pool73Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0314 : BasePool := (.node gPool6p73_pool73Part0310
    gPool6p73_pool73Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0315 : BasePool := (.node gPool6p73_pool73Part0307
    gPool6p73_pool73Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0316 : BasePool := (.node gPool6p73_pool73Part0300
    gPool6p73_pool73Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0317 : BasePool := (.node gPool6p73_pool73Part0285
    gPool6p73_pool73Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0318 : BasePool := (.leaf ⟨((7415, 1288, -3416), (3080,
    -6359,
    4288), (-1960, -5120, -6185)), 4, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0319 : BasePool := (.leaf ⟨((2015, 5200, 6100), (-2720,
    -5473,
    5564), (7540, -3364, 377)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0320 : BasePool := (.node gPool6p73_pool73Part0318
    gPool6p73_pool73Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0321 : BasePool := (.leaf ⟨((1535, 7756, -2408), (140,
    2425,
    7900), (8120, -1508, 319)), 4, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0322 : BasePool := (.leaf ⟨((6535, 4124, -2932), (5060,
    -5345, 3760),
    (-20, -4768, -6751)), 4, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0323 : BasePool := (.node gPool6p73_pool73Part0321
    gPool6p73_pool73Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0324 : BasePool := (.node gPool6p73_pool73Part0320
    gPool6p73_pool73Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0325 : BasePool := (.leaf ⟨((1865, 1264, -7952), (3440,
    7255,
    1960), (7280, -3752, 1111)), 4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0326 : BasePool := (.leaf ⟨((5191, 812, 6380), (4060,
    5945,
    -4060),
    (-4988, 5684, 3335)), 4, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0327 : BasePool := (.node gPool6p73_pool73Part0325
    gPool6p73_pool73Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0328 : BasePool := (.leaf ⟨((-1245, 5310, -6210), (-7326,
    -3507,
    -1530), (-3618, 5274, 5235)), 0, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0329 : BasePool := (.leaf ⟨((-2547, 2946, 7290), (-7470,
    1485,
    -3210), (-2454, -7578, 2205)), 0, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0330 : BasePool := (.node gPool6p73_pool73Part0328
    gPool6p73_pool73Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0331 : BasePool := (.node gPool6p73_pool73Part0327
    gPool6p73_pool73Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0332 : BasePool := (.node gPool6p73_pool73Part0324
    gPool6p73_pool73Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0333 : BasePool := (.leaf ⟨((-1663, 7400,
    3284), (-440, 3265, -7580), (-8084, -1700, -263)), 1, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0334 : BasePool := (.leaf ⟨((3385, 2092, -7244),
    (3380, -7519, -592), (-6740, -2720, -3935)), 1, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0335 : BasePool := (.node gPool6p73_pool73Part0333
    gPool6p73_pool73Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0336 : BasePool := (.leaf ⟨((-1535, 6412,
    4984), (6580, -1991, 4588), (4760, 4820, -4735)), 1, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0337 : BasePool := (.leaf ⟨((4553, -2320, 6496),
    (-6160, 2135, 5080), (-3104, -7640, -553)), 2, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0338 : BasePool := (.node gPool6p73_pool73Part0336
    gPool6p73_pool73Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0339 : BasePool := (.node gPool6p73_pool73Part0335
    gPool6p73_pool73Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0340 : BasePool := (.leaf ⟨((-3455,
    5740, -4840), (-7508, -2681, 2180), (-56, 5308, 6335)), 2, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0341 : BasePool := (.leaf ⟨((4183, -344,
    -7120), (6056, -4183, 3760), (-3760, -7120, -1865)), 2, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0342 : BasePool := (.node gPool6p73_pool73Part0340
    gPool6p73_pool73Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0343 : BasePool := (.leaf ⟨((-65,
    -7364, 3752), (-8260, 185, 220), (-280, -3748, -7361)), 2, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0344 : BasePool := (.leaf ⟨((-7225, 116,
    4012), (3860, 2465, 6880), (-1100, 7888, -2209)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0345 : BasePool := (.node gPool6p73_pool73Part0343
    gPool6p73_pool73Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0346 : BasePool := (.node gPool6p73_pool73Part0342
    gPool6p73_pool73Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0347 : BasePool := (.node gPool6p73_pool73Part0339
    gPool6p73_pool73Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0348 : BasePool := (.node gPool6p73_pool73Part0332
    gPool6p73_pool73Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0349 : BasePool := (.leaf ⟨((2015, 4400, 6700), (1760,
    6497,
    -4796), (-7820, 2596, 647)), 2, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0350 : BasePool := (.leaf ⟨((4025, 6412, -3316), (-6100,
    991, -5488), (-3860, 5120, 5215)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0351 : BasePool := (.node gPool6p73_pool73Part0349
    gPool6p73_pool73Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0352 : BasePool := (.leaf ⟨((2687, 4780, 6184), (20,
    6535,
    -5060), (-7816, 1660, 2113)), 4, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0353 : BasePool := (.leaf ⟨((-4673, 6440, -2236), (3640,
    65,
    -7420), (-5764, -5180, -2873)), 4, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0354 : BasePool := (.node gPool6p73_pool73Part0352
    gPool6p73_pool73Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0355 : BasePool := (.node gPool6p73_pool73Part0351
    gPool6p73_pool73Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0356 : BasePool := (.leaf ⟨((-8033, 1700, 944), (580,
    -1735,
    8060), (1856, 7900, 1567)), 4, 3, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0357 : BasePool := (.leaf ⟨((4703, -80, 6796), (3200,
    -7265,
    -2300), (5996, 3940, -4103)), 4, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0358 : BasePool := (.node gPool6p73_pool73Part0356
    gPool6p73_pool73Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0359 : BasePool := (.leaf ⟨((4553, -3104, 6160), (-6496,
    553, 5080), (-2320, -7640, -2135)), 4, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0360 : BasePool := (.leaf ⟨((-6185, -448, -5464), (-4480,
    5161, 4648), (3160, 6440, -4105)), 4, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0361 : BasePool := (.node gPool6p73_pool73Part0359
    gPool6p73_pool73Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0362 : BasePool := (.node gPool6p73_pool73Part0358
    gPool6p73_pool73Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0363 : BasePool := (.node gPool6p73_pool73Part0355
    gPool6p73_pool73Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0364 : BasePool := (.leaf ⟨((-3935, 6572, 3104), (-6220,
    -4871, 2428), (3760, -1180, 7265)),
    4, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0365 : BasePool := (.leaf ⟨((-7255, 2264, 3248), (1960,
    7945, -1160), (-3440, -248, -7511)), 1, 6,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0366 : BasePool := (.node gPool6p73_pool73Part0364
    gPool6p73_pool73Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0367 : BasePool := (.leaf ⟨((-4225, -6776, -2132),
    (-3640,
    -65, 7420), (-6100, 4732, -2951)), 4,
    6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0368 : BasePool := (.leaf ⟨((-5945, 812, 5684), (4060,
    -5191, 4988), (4060, 6380, 3335)), 4, 6, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0369 : BasePool := (.node gPool6p73_pool73Part0367
    gPool6p73_pool73Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0370 : BasePool := (.node gPool6p73_pool73Part0366
    gPool6p73_pool73Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0371 : BasePool := (.leaf ⟨((5369, 6220, -892), (6092,
    -4865, 2744), (1540, -2440, -7745)),
    3, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0372 : BasePool := (.leaf ⟨((-5447, -6100, 1196), (500,
    -2015, -8000), (6196, -5200, 1697)), 4, 3,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0373 : BasePool := (.node gPool6p73_pool73Part0371
    gPool6p73_pool73Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0374 : BasePool := (.leaf ⟨((3335, 7076, -2668), (7540,
    -3335, 580), (-580, -2668, -7801)), 1, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0375 : BasePool := (.leaf ⟨((2015, -8000, -500), (-8000,
    -1975, -640), (500, 640, -8225)), 4, 0, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0376 : BasePool := (.node gPool6p73_pool73Part0374
    gPool6p73_pool73Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0377 : BasePool := (.node gPool6p73_pool73Part0373
    gPool6p73_pool73Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0378 : BasePool := (.node gPool6p73_pool73Part0370
    gPool6p73_pool73Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0379 : BasePool := (.node gPool6p73_pool73Part0363
    gPool6p73_pool73Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0380 : BasePool := (.node gPool6p73_pool73Part0348
    gPool6p73_pool73Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0381 : BasePool := (.node gPool6p73_pool73Part0317
    gPool6p73_pool73Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0382 : BasePool := (.leaf ⟨((4871, -6220, -2428), (6572,
    3935, 3104), (-1180, -3760, 7265)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0383 : BasePool := (.leaf ⟨((4001, 20, 7232), (1268,
    8135,
    -724), (-7120, 1460, 3935)), 1, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0384 : BasePool := (.node gPool6p73_pool73Part0382
    gPool6p73_pool73Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0385 : BasePool := (.leaf ⟨((-1495, 7832, 2176), (6040,
    2551,
    -5032), (-5440, 680, -6185)), 2, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0386 : BasePool := (.leaf ⟨((-65, -8120, -1540), (280,
    1537,
    -8116),
    (8260, -116, 263)), 2, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0387 : BasePool := (.node gPool6p73_pool73Part0385
    gPool6p73_pool73Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0388 : BasePool := (.node gPool6p73_pool73Part0384
    gPool6p73_pool73Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0389 : BasePool := (.leaf ⟨((-3335, -5060, -5620), (580,
    5953,
    -5704), (7540, -2696, -2047)), 2, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0390 : BasePool := (.leaf ⟨((-2785, -7760, -580), (-7424,
    2465,
    2668), (-2332, 1420, -7801)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0391 : BasePool := (.node gPool6p73_pool73Part0389
    gPool6p73_pool73Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0392 : BasePool := (.leaf ⟨((1375, -6860, -4400), (-8140,
    -1375, -400), (-400, 4400, -6985)), 1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0393 : BasePool := (.leaf ⟨((-3415, 6920, 2960), (2440,
    -2057,
    7624), (7120, 4024, -1193)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0394 : BasePool := (.node gPool6p73_pool73Part0392
    gPool6p73_pool73Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0395 : BasePool := (.node gPool6p73_pool73Part0391
    gPool6p73_pool73Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0396 : BasePool := (.node gPool6p73_pool73Part0388
    gPool6p73_pool73Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0397 : BasePool := (.leaf ⟨((6535, 4036,
    3052), (-1540, 6335, -5080), (-4820, 3448, 5761)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0398 : BasePool := (.leaf ⟨((-7315, -3230,
    -2090), (-3230, 2717, 7106), (-2090, 7106, -3667)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0399 : BasePool := (.node gPool6p73_pool73Part0397
    gPool6p73_pool73Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0400 : BasePool := (.leaf ⟨((-1735,
    3380, 7340), (4372, -5921, 3760), (6796, 4672, -545)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0401 : BasePool := (.leaf ⟨((-2825, -7400,
    -2360), (5272, -3671, 5200), (-5704, 272, 5975)), 1, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0402 : BasePool := (.node gPool6p73_pool73Part0400
    gPool6p73_pool73Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0403 : BasePool := (.node gPool6p73_pool73Part0399
    gPool6p73_pool73Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0404 : BasePool := (.leaf ⟨((-265, 5720, -5960), (7592,
    2519, 2080), (3256, -5408, -5335)), 2, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0405 : BasePool := (.leaf ⟨((-8095, -640, 1540), (-1232,
    -2849, -7660), (1124, -7732, 2695)), 2, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0406 : BasePool := (.node gPool6p73_pool73Part0404
    gPool6p73_pool73Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0407 : BasePool := (.leaf ⟨((-319, 7192, -4060), (6920,
    -1985, -4060), (-4508, -3556, -5945)), 3, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0408 : BasePool := (.leaf ⟨((4295, 3940, -5860), (5732,
    -5951, 200), (-4124, -4168, -5825)), 3, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0409 : BasePool := (.node gPool6p73_pool73Part0407
    gPool6p73_pool73Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0410 : BasePool := (.node gPool6p73_pool73Part0406
    gPool6p73_pool73Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0411 : BasePool := (.node gPool6p73_pool73Part0403
    gPool6p73_pool73Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0412 : BasePool := (.node gPool6p73_pool73Part0396
    gPool6p73_pool73Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0413 : BasePool := (.leaf ⟨((-8159, 1040, 812), (-1312,
    -5855, -5684), (-140, -5740,
    5945)), 4, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0414 : BasePool := (.leaf ⟨((-1823, -3280, 7364), (-640,
    7585, 3220), (-8036, 140, -1927)),
    4, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0415 : BasePool := (.node gPool6p73_pool73Part0413
    gPool6p73_pool73Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0416 : BasePool := (.leaf ⟨((-5831, 1508, 5660), (-3740,
    -7105, -1960), (4508, -3944,
    5695)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0417 : BasePool := (.leaf ⟨((-5153, 6304, -1420), (-4304,
    -4703, -5260), (-4820, -2540,
    6215)), 2, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0418 : BasePool := (.node gPool6p73_pool73Part0416
    gPool6p73_pool73Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0419 : BasePool := (.node gPool6p73_pool73Part0415
    gPool6p73_pool73Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0420 : BasePool := (.leaf ⟨((-6919, -1420, 4292), (-2708,
    7585, -1856),
    (-3620, -2960, -6815)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0421 : BasePool := (.leaf ⟨((5975, 5200, 2360), (272,
    -3671,
    7400), (5704,
    -5272, -2825)), 3, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0422 : BasePool := (.node gPool6p73_pool73Part0420
    gPool6p73_pool73Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0423 : BasePool := (.leaf ⟨((1975, -7360, 3200), (1856,
    3625, 7192),
    (-7808, -1000, 2519)), 4, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0424 : BasePool := (.leaf ⟨((-2551, -7832, -680), (-6040,
    1495, 5440),
    (-5032, 2176, -6185)), 4, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0425 : BasePool := (.node gPool6p73_pool73Part0423
    gPool6p73_pool73Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0426 : BasePool := (.node gPool6p73_pool73Part0422
    gPool6p73_pool73Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0427 : BasePool := (.node gPool6p73_pool73Part0419
    gPool6p73_pool73Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0428 : BasePool := (.leaf ⟨((5953, -5704, -580),
    (2696, 2047, 7540), (-5060, -5620, 3335)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0429 : BasePool := (.leaf ⟨((265, -1336, 8152), (7160,
    4105, 440), (-4120, 7048, 1289)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0430 : BasePool := (.node gPool6p73_pool73Part0428
    gPool6p73_pool73Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0431 : BasePool := (.leaf ⟨((7097, -580, 4196), (-2780,
    -6815, 3760), (3196, -4640, -6047)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0432 : BasePool := (.leaf ⟨((-589, -2698, -7790), (8170,
    -1235,
    -190), (-1102, -7714, 2755)), 2, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0433 : BasePool := (.node gPool6p73_pool73Part0431
    gPool6p73_pool73Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0434 : BasePool := (.node gPool6p73_pool73Part0430
    gPool6p73_pool73Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0435 : BasePool := (.leaf ⟨((-1805, 3002, 7486),
    (-5510, -6061, 1102), (5890, -4750, 3325)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0436 : BasePool := (.leaf ⟨((-7225, 2500, 3140),
    (-1100, 4985, -6500), (-3860, -6100, -4025)), 3, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0437 : BasePool := (.node gPool6p73_pool73Part0435
    gPool6p73_pool73Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0438 : BasePool := (.leaf ⟨((6335, -2180,
    -4840), (-3140, -7615, -680), (-4280, 2360, -6665)), 3, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0439 : BasePool := (.leaf ⟨((4865, 2440,
    -6220), (-6520, 3415, -3760), (1460, 7120, 3935)), 3, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0440 : BasePool := (.node gPool6p73_pool73Part0438
    gPool6p73_pool73Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0441 : BasePool := (.node gPool6p73_pool73Part0437
    gPool6p73_pool73Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0442 : BasePool := (.node gPool6p73_pool73Part0434
    gPool6p73_pool73Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0443 : BasePool := (.node gPool6p73_pool73Part0427
    gPool6p73_pool73Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0444 : BasePool := (.node gPool6p73_pool73Part0412
    gPool6p73_pool73Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0445 : BasePool := (.leaf ⟨((-3501, 4182, -6210), (-2682,
    -7101, -3270), (-6990, 630, 4365)), 0, 1,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0446 : BasePool := (.leaf ⟨((7725, 2646, -1278), (-1350,
    3,
    -8154), (-2610, 7830, 435)), 0, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0447 : BasePool := (.node gPool6p73_pool73Part0445
    gPool6p73_pool73Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0448 : BasePool := (.leaf ⟨((-4509, 5862, -3690), (-6138,
    -1341, 5370), (3210, 5670, 5085)), 0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0449 : BasePool := (.leaf ⟨((-4991, -1388, 6440), (6100,
    -4025, 3860), (2488, 7084, 3455)), 2, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0450 : BasePool := (.node gPool6p73_pool73Part0448
    gPool6p73_pool73Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0451 : BasePool := (.node gPool6p73_pool73Part0447
    gPool6p73_pool73Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0452 : BasePool := (.leaf ⟨((-1697, 5200, -6196), (-8000,
    -2015, 500), (-1196, 6100, 5447)), 2, 2,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0453 : BasePool := (.leaf ⟨((3041, -5380, 5488), (-2212,
    -6265, -4916), (7360, 340, -3745)), 2, 2, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0454 : BasePool := (.node gPool6p73_pool73Part0452
    gPool6p73_pool73Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0455 : BasePool := (.leaf ⟨((8233, -680, -256), (-680,
    -6185, -5440), (256, 5440, -6217)), 2, 2, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0456 : BasePool := (.leaf ⟨((4865, 140, -6680), (-4876,
    -5575, -3668), (-4568, 6100, -3199)), 2, 2, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0457 : BasePool := (.node gPool6p73_pool73Part0455
    gPool6p73_pool73Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0458 : BasePool := (.node gPool6p73_pool73Part0454
    gPool6p73_pool73Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0459 : BasePool := (.node gPool6p73_pool73Part0451
    gPool6p73_pool73Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0460 : BasePool := (.leaf ⟨((7945, -1160, -1960), (2104,
    1015, 7928), (-872, -8120,
    1271)), 2, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0461 : BasePool := (.leaf ⟨((967, -4820, 6644), (6220,
    -3935, -3760), (5356, 5440, 3167)),
    2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0462 : BasePool := (.node gPool6p73_pool73Part0460
    gPool6p73_pool73Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0463 : BasePool := (.leaf ⟨((-7511, -1160, 3248), (3448,
    -2345, 7136), (-80, 7840, 2615)),
    2, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0464 : BasePool := (.leaf ⟨((-6089, 640, 5552), (-2048,
    -7895, -1336), (5200, -2360, 5975)), 2, 3,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0465 : BasePool := (.node gPool6p73_pool73Part0463
    gPool6p73_pool73Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0466 : BasePool := (.node gPool6p73_pool73Part0462
    gPool6p73_pool73Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0467 : BasePool := (.leaf ⟨((-6751, -2932, 3760), (-20,
    6535, 5060), (-4768, 4124,
    -5345)), 2, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0468 : BasePool := (.leaf ⟨((1015, -3944, -7192), (6440,
    -4105, 3160), (-5080, -5992,
    2569)), 2, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0469 : BasePool := (.node gPool6p73_pool73Part0467
    gPool6p73_pool73Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0470 : BasePool := (.leaf ⟨((-6815, -1856, 4292), (2960,
    -7585, 1420), (3620, 2708,
    6919)), 2, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0471 : BasePool := (.leaf ⟨((1415, -2068, 7876), (-6380,
    -5249, -232), (5060, -6040,
    -2495)), 2, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0472 : BasePool := (.node gPool6p73_pool73Part0470
    gPool6p73_pool73Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0473 : BasePool := (.node gPool6p73_pool73Part0469
    gPool6p73_pool73Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0474 : BasePool := (.node gPool6p73_pool73Part0466
    gPool6p73_pool73Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0475 : BasePool := (.node gPool6p73_pool73Part0459
    gPool6p73_pool73Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0476 : BasePool := (.leaf ⟨((-6905, 2836, 3548), (-2260,
    3455, -7160), (-3940, -6952, -2111)), 2, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0477 : BasePool := (.leaf ⟨((-7895, 1504, 1928), (-160,
    6185, -5480), (-2440, -5272, -5879)), 2, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0478 : BasePool := (.node gPool6p73_pool73Part0476
    gPool6p73_pool73Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0479 : BasePool := (.leaf ⟨((5335, 6208, -1144),
    (-3520, 4169, 6208), (5240, -3520, 5335)), 2, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0480 : BasePool := (.leaf ⟨((-4577, 164, 6880), (5764,
    -4423, 3940), (3760, 6980, 2335)), 3, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0481 : BasePool := (.node gPool6p73_pool73Part0479
    gPool6p73_pool73Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0482 : BasePool := (.node gPool6p73_pool73Part0478
    gPool6p73_pool73Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0483 : BasePool := (.leaf ⟨((-2401, -7868, 800),
    (7900, -2425, -140), (368, 724, 8225)), 3, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0484 : BasePool := (.leaf ⟨((-5281, 4192, -4780), (6320,
    2785, -4540), (-692, -6556, -4985)), 3, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0485 : BasePool := (.node gPool6p73_pool73Part0483
    gPool6p73_pool73Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0486 : BasePool := (.leaf ⟨((-5887, -4916, 3080),
    (-116, 4487, 6940), (-5800, 4900, -3265)), 3, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0487 : BasePool := (.leaf ⟨((1537, -7540, 3016), (3380,
    3385, 6740), (-7384, -20, 3713)), 3, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0488 : BasePool := (.node gPool6p73_pool73Part0486
    gPool6p73_pool73Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0489 : BasePool := (.node gPool6p73_pool73Part0485
    gPool6p73_pool73Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0490 : BasePool := (.node gPool6p73_pool73Part0482
    gPool6p73_pool73Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0491 : BasePool := (.leaf ⟨((-3103, 4060,
    -6496), (-7420, -3335, 1460), (-1904, 6380, 4897)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0492 : BasePool := (.leaf ⟨((967, -7540, 3244),
    (3860, -2465, -6880), (7244, 2320, 3233)), 3, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0493 : BasePool := (.node gPool6p73_pool73Part0491
    gPool6p73_pool73Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0494 : BasePool := (.leaf ⟨((-1985, -4060,
    -6920), (-3556, -5945, 4508), (-7192, 4060, -319)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0495 : BasePool := (.leaf ⟨((4823, -800,
    -6664), (-2720, -7735, -1040), (-6136, 2800, -4777)), 3, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0496 : BasePool := (.node gPool6p73_pool73Part0494
    gPool6p73_pool73Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0497 : BasePool := (.node gPool6p73_pool73Part0493
    gPool6p73_pool73Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0498 : BasePool := (.leaf ⟨((7265, 1180, -3760), (2428,
    4871, 6220), (3104, -6572, 3935)), 3, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0499 : BasePool := (.leaf ⟨((-2689, 3352, -7060), (-3160,
    -7295, -2260), (-7148, 1964, 3655)), 3, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0500 : BasePool := (.node gPool6p73_pool73Part0498
    gPool6p73_pool73Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0501 : BasePool := (.leaf ⟨((3625, -1000, 7360), (7192,
    2519, -3200), (-1856, 7808, 1975)), 3, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0502 : BasePool := (.leaf ⟨((-6215, 860, 5380), (5060,
    3937,
    5216), (-2020, 7216, -3487)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0503 : BasePool := (.node gPool6p73_pool73Part0501
    gPool6p73_pool73Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0504 : BasePool := (.node gPool6p73_pool73Part0500
    gPool6p73_pool73Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0505 : BasePool := (.node gPool6p73_pool73Part0497
    gPool6p73_pool73Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0506 : BasePool := (.node gPool6p73_pool73Part0490
    gPool6p73_pool73Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0507 : BasePool := (.node gPool6p73_pool73Part0475
    gPool6p73_pool73Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0508 : BasePool := (.node gPool6p73_pool73Part0444
    gPool6p73_pool73Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0509 : BasePool := (.node gPool6p73_pool73Part0381
    gPool6p73_pool73Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p73_pool73Part0510 : BasePool := (.node gPool6p73_pool73Part0254
    gPool6p73_pool73Part0509)

/-- Generated certificate root. -/
noncomputable def pool73 : BasePool := gPool6p73_pool73Part0510

theorem pool73_ok : poolValid 19 29 dirs19 dirs29 pool73 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
