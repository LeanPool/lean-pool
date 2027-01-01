/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p23 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool23` for the quad geo pool6p23 case. -/
noncomputable abbrev gPool6p23_pool23Part0000 : BasePool := (.leaf ⟨((-5085, -3210, -5670), (4122,
    -7155, 354), (-5046, -2610, 6003)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0001 : BasePool := (.leaf ⟨((-45, 5802, -5886), (4410,
    4995,
    4890), (6990, -3114, -3123)), 0, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0002 : BasePool := (.node gPool6p23_pool23Part0000
    gPool6p23_pool23Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0003 : BasePool := (.leaf ⟨((-6391, -1288, -5080),
    (-5240,
    1705, 6160), (88, 7984, -2135)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0004 : BasePool := (.leaf ⟨((-1889, 7648, 2500), (7120,
    2785,
    -3140), (-3748, 1436, -7225)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0005 : BasePool := (.node gPool6p23_pool23Part0003
    gPool6p23_pool23Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0006 : BasePool := (.node gPool6p23_pool23Part0002
    gPool6p23_pool23Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0007 : BasePool := (.leaf ⟨((3071, -7672, 140),
    (-6440, -2495, 4540), (-4172, -1796, -6905)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0008 : BasePool := (.leaf ⟨((-6913, -4084, -1960),
    (1484, 1337, -8020), (4280, -7060, -385)), 1, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0009 : BasePool := (.node gPool6p23_pool23Part0007
    gPool6p23_pool23Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0010 : BasePool := (.leaf ⟨((6391, 88, -5240),
    (5080, -2135, 6160), (-1288, -7984, -1705)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0011 : BasePool := (.leaf ⟨((4031, -7192, -580),
    (-1240, -1345, 8060), (-7108, -3844, -1735)), 1, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0012 : BasePool := (.node gPool6p23_pool23Part0010
    gPool6p23_pool23Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0013 : BasePool := (.node gPool6p23_pool23Part0009
    gPool6p23_pool23Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0014 : BasePool := (.node gPool6p23_pool23Part0006
    gPool6p23_pool23Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0015 : BasePool := (.leaf ⟨((-7807, 2324, 1400), (1876,
    1543, 7900), (1960, 7780, -1985)), 1, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0016 : BasePool := (.leaf ⟨((5663, -6016, -220), (-16,
    287,
    -8260), (6020, 5660, 185)), 1, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0017 : BasePool := (.node gPool6p23_pool23Part0015
    gPool6p23_pool23Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0018 : BasePool := (.leaf ⟨((2135, -4720, 6440), (368,
    -6601, -4960), (7976, 1568, -1495)), 1, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0019 : BasePool := (.leaf ⟨((-3335, 5620, -5060), (2668,
    6049, 4960), (7076, 368, -4255)), 1, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0020 : BasePool := (.node gPool6p23_pool23Part0018
    gPool6p23_pool23Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0021 : BasePool := (.node gPool6p23_pool23Part0017
    gPool6p23_pool23Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0022 : BasePool := (.leaf ⟨((-2785, 7760, -580), (7424,
    2465, -2668), (-2332, -1420, -7801)), 1, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0023 : BasePool := (.leaf ⟨((5825, -5860, 200), (4124,
    4295,
    5732), (-4168, -3940, 5951)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0024 : BasePool := (.node gPool6p23_pool23Part0022
    gPool6p23_pool23Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0025 : BasePool := (.leaf ⟨((7415, -3640, -280), (-2744,
    -5975, 5008), (-2408, -4400, -6569)), 1, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0026 : BasePool := (.leaf ⟨((2495, -6040, 5060), (-7496,
    -3455, -428), (2428, -4460, -6521)), 1, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0027 : BasePool := (.node gPool6p23_pool23Part0025
    gPool6p23_pool23Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0028 : BasePool := (.node gPool6p23_pool23Part0024
    gPool6p23_pool23Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0029 : BasePool := (.node gPool6p23_pool23Part0021
    gPool6p23_pool23Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0030 : BasePool := (.node gPool6p23_pool23Part0014
    gPool6p23_pool23Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0031 : BasePool := (.leaf ⟨((5249, -5800, -2668), (-4568,
    -5825, 3676), (-4460, -860,
    -6905)), 1, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0032 : BasePool := (.leaf ⟨((265, -7160, 4120), (1336,
    4105,
    7048), (-8152, 440, 1289)),
    1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0033 : BasePool := (.node gPool6p23_pool23Part0031
    gPool6p23_pool23Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0034 : BasePool := (.leaf ⟨((-7511, -1160, -3248), (248,
    -7945, 2264), (-3440, 1960,
    7255)), 1, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0035 : BasePool := (.leaf ⟨((7673, -1180, -2836), (2300,
    7265, 3200), (2036, -3760,
    7073)), 1, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0036 : BasePool := (.node gPool6p23_pool23Part0034
    gPool6p23_pool23Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0037 : BasePool := (.node gPool6p23_pool23Part0033
    gPool6p23_pool23Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0038 : BasePool := (.leaf ⟨((4873, -5240, -4136), (6280,
    5335, 640),
    (2264, -3520, 7127)), 1, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0039 : BasePool := (.leaf ⟨((-185, 8140, 1420), (-6740,
    673,
    -4736), (-4780,
    -1264, 6623)), 1, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0040 : BasePool := (.node gPool6p23_pool23Part0038
    gPool6p23_pool23Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0041 : BasePool := (.leaf ⟨((3905, -5368, -4924), (-5240,
    -5951, 2332),
    (-5060, 2020, -6215)), 1, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0042 : BasePool := (.leaf ⟨((-2615, 7840, -80), (-1120,
    -457, -8176),
    (-7760, -2576, 1207)), 1, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0043 : BasePool := (.node gPool6p23_pool23Part0041
    gPool6p23_pool23Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0044 : BasePool := (.node gPool6p23_pool23Part0040
    gPool6p23_pool23Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0045 : BasePool := (.node gPool6p23_pool23Part0037
    gPool6p23_pool23Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0046 : BasePool := (.leaf ⟨((-6215, -4292, -3356),
    (-5380, 4031, 4808), (-860, 5800, -5825)), 1, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0047 : BasePool := (.leaf ⟨((3335, -676, 7532), (4060,
    7105, -1160), (-6380, 4168, 3199)), 1, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0048 : BasePool := (.node gPool6p23_pool23Part0046
    gPool6p23_pool23Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0049 : BasePool := (.leaf ⟨((-7265, -3716, 1312),
    (-3940, 6905, -2260), (-80, -2612, -7841)), 1, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0050 : BasePool := (.leaf ⟨((-4985, 5860, -3020),
    (-2500, 1823, 7664), (6100, 5536, 673)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0051 : BasePool := (.node gPool6p23_pool23Part0049
    gPool6p23_pool23Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0052 : BasePool := (.node gPool6p23_pool23Part0048
    gPool6p23_pool23Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0053 : BasePool := (.leaf ⟨((8225, -16,
    812), (640, 5215, -6380), (-500, 6412, 5191)), 1, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0054 : BasePool := (.leaf ⟨((-7105, -1816, 3812),
    (-1160, -6335, -5180), (4060, -4988, 5191)), 1, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0055 : BasePool := (.node gPool6p23_pool23Part0053
    gPool6p23_pool23Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0056 : BasePool := (.leaf ⟨((-7415, -3080,
    1960), (3640, -5897, 4504), (-280, 4904, 6647)), 1, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0057 : BasePool := (.leaf ⟨((-8225, 592, 556),
    (-800, -6881, -4508), (140, -4540, 6905)), 1, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0058 : BasePool := (.node gPool6p23_pool23Part0056
    gPool6p23_pool23Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0059 : BasePool := (.node gPool6p23_pool23Part0055
    gPool6p23_pool23Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0060 : BasePool := (.node gPool6p23_pool23Part0052
    gPool6p23_pool23Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0061 : BasePool := (.node gPool6p23_pool23Part0045
    gPool6p23_pool23Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0062 : BasePool := (.node gPool6p23_pool23Part0030
    gPool6p23_pool23Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0063 : BasePool := (.leaf ⟨((545, -6388, 5216), (-7340,
    -2759, -2612), (3760, -4460, -5855)), 1, 5, 20,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0064 : BasePool := (.leaf ⟨((6815, 1856, 4292), (2960,
    -7585, -1420), (3620, 2708, -6919)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0065 : BasePool := (.node gPool6p23_pool23Part0063
    gPool6p23_pool23Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0066 : BasePool := (.leaf ⟨((-3455, 7192, -2156), (-4840,
    -319, 6692), (5740, 4060, 4345)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0067 : BasePool := (.leaf ⟨((-4985, -3380, -5660),
    (-1100,
    7423, -3464), (6500, -1336, -4927)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0068 : BasePool := (.node gPool6p23_pool23Part0066
    gPool6p23_pool23Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0069 : BasePool := (.node gPool6p23_pool23Part0065
    gPool6p23_pool23Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0070 : BasePool := (.leaf ⟨((-8135, 1396, -428), (-340,
    545,
    8240), (1420, 8128, -479)), 1, 6, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0071 : BasePool := (.leaf ⟨((1015, -7928, 2104), (8120,
    1271, 872), (-1160, 1960, 7945)), 1, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0072 : BasePool := (.node gPool6p23_pool23Part0070
    gPool6p23_pool23Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0073 : BasePool := (.leaf ⟨((8095, -848, -1436), (160,
    -6689, 4852), (-1660, -4780, -6535)), 1, 6, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0074 : BasePool := (.leaf ⟨((7745, 2744, -892), (2440,
    -4865, 6220), (1540, -6092, -5369)), 1, 6, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0075 : BasePool := (.node gPool6p23_pool23Part0073
    gPool6p23_pool23Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0076 : BasePool := (.node gPool6p23_pool23Part0072
    gPool6p23_pool23Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0077 : BasePool := (.node gPool6p23_pool23Part0069
    gPool6p23_pool23Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0078 : BasePool := (.leaf ⟨((-7735, 2720, 1040), (800,
    4823,
    -6664), (-2800, -6136,
    -4777)), 1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0079 : BasePool := (.leaf ⟨((7865, 692, 2444), (-20,
    7969,
    -2192), (-2540, 2080, 7585)),
    1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0080 : BasePool := (.node gPool6p23_pool23Part0078
    gPool6p23_pool23Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0081 : BasePool := (.leaf ⟨((3335, -4060, 6380), (-7420,
    -3103, 1904), (1460, -6496,
    -4897)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0082 : BasePool := (.leaf ⟨((1705, -8072, 496), (7160,
    1271,
    -3928), (3760, 1240, 7255)),
    1, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0083 : BasePool := (.node gPool6p23_pool23Part0081
    gPool6p23_pool23Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0084 : BasePool := (.node gPool6p23_pool23Part0080
    gPool6p23_pool23Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0085 : BasePool := (.leaf ⟨((6985, 3280, 2960), (848,
    4439,
    -6920), (-4336, 6152,
    3415)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0086 : BasePool := (.leaf ⟨((5887, -5684, 1160), (3916,
    5113, 5180), (-4280, -3140, 6335)),
    2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0087 : BasePool := (.node gPool6p23_pool23Part0085
    gPool6p23_pool23Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0088 : BasePool := (.leaf ⟨((7097, 4196, 580), (-3196,
    6047,
    -4640), (-2780, 3760, 6815)),
    2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0089 : BasePool := (.leaf ⟨((4985, 6380, 1660), (-5932,
    5249, -2360), (-2876, 232, 7745)), 2, 1, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0090 : BasePool := (.node gPool6p23_pool23Part0088
    gPool6p23_pool23Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0091 : BasePool := (.node gPool6p23_pool23Part0087
    gPool6p23_pool23Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0092 : BasePool := (.node gPool6p23_pool23Part0084
    gPool6p23_pool23Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0093 : BasePool := (.node gPool6p23_pool23Part0077
    gPool6p23_pool23Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0094 : BasePool := (.leaf ⟨((4025, -6100, -3860), (-6412,
    -991, -5120),
    (3316, 5488, -5215)), 2, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0095 : BasePool := (.leaf ⟨((-7175, -3500, -2140),
    (-2572,
    479, 7840),
    (-3196, 7472, -1505)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0096 : BasePool := (.node gPool6p23_pool23Part0094
    gPool6p23_pool23Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0097 : BasePool := (.leaf ⟨((5057, 476, 6520), (1124,
    8057,
    -1460),
    (-6440, 1780, 4865)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0098 : BasePool := (.leaf ⟨((4577, -5764, 3760), (164,
    -4423, -6980), (6880,
    3940, -2335)), 2, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0099 : BasePool := (.node gPool6p23_pool23Part0097
    gPool6p23_pool23Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0100 : BasePool := (.node gPool6p23_pool23Part0096
    gPool6p23_pool23Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0101 : BasePool := (.leaf ⟨((2687, -6184, 4780), (-7816,
    -2113,
    1660), (-20, -5060, -6535)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0102 : BasePool := (.leaf ⟨((8063, -1516, 1000), (1684,
    4537, -6700),
    (680, 6740, 4735)), 2, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0103 : BasePool := (.node gPool6p23_pool23Part0101
    gPool6p23_pool23Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0104 : BasePool := (.leaf ⟨((-7511, -3248, 1160), (80,
    2615,
    7840),
    (-3448, 7136, -2345)), 2, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0105 : BasePool := (.leaf ⟨((-2951, 4732, -6100), (-7420,
    65, 3640), (2132,
    6776, 4225)), 2, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0106 : BasePool := (.node gPool6p23_pool23Part0104
    gPool6p23_pool23Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0107 : BasePool := (.node gPool6p23_pool23Part0103
    gPool6p23_pool23Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0108 : BasePool := (.node gPool6p23_pool23Part0100
    gPool6p23_pool23Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0109 : BasePool := (.leaf ⟨((3745, -7340, -640), (-6092,
    -2681, -4900), (4144, 2692, -6625)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0110 : BasePool := (.leaf ⟨((-5975, -4400, -3640),
    (-1232,
    -4151, 7040), (-5576, 5632, 2345)), 2, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0111 : BasePool := (.node gPool6p23_pool23Part0109
    gPool6p23_pool23Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0112 : BasePool := (.leaf ⟨((511, -7052, 4280), (-140,
    -4295, -7060), (8248, 364, -385)), 2, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0113 : BasePool := (.leaf ⟨((-8033, -944, 1700), (1856,
    -1567,
    7900), (-580, 8060, 1735)), 2, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0114 : BasePool := (.node gPool6p23_pool23Part0112
    gPool6p23_pool23Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0115 : BasePool := (.node gPool6p23_pool23Part0111
    gPool6p23_pool23Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0116 : BasePool := (.leaf ⟨((5281, -692, 6320), (4780,
    -4985, -4540), (4192, 6556, -2785)), 2, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0117 : BasePool := (.leaf ⟨((-3079, 7580, -1172), (-6628,
    -3265, -3704), (-3860, -440, 7295)), 2, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0118 : BasePool := (.node gPool6p23_pool23Part0116
    gPool6p23_pool23Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0119 : BasePool := (.leaf ⟨((2057, -4840, 6376),
    (-680, -6665, -4840), (7976, 680, -2057)), 2, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0120 : BasePool := (.leaf ⟨((6313, -4400, -3016),
    (-3760, -6985, 2320), (-3784, -400, -7337)), 2, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0121 : BasePool := (.node gPool6p23_pool23Part0119
    gPool6p23_pool23Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0122 : BasePool := (.node gPool6p23_pool23Part0118
    gPool6p23_pool23Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0123 : BasePool := (.node gPool6p23_pool23Part0115
    gPool6p23_pool23Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0124 : BasePool := (.node gPool6p23_pool23Part0108
    gPool6p23_pool23Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0125 : BasePool := (.node gPool6p23_pool23Part0093
    gPool6p23_pool23Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0126 : BasePool := (.node gPool6p23_pool23Part0062
    gPool6p23_pool23Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0127 : BasePool := (.leaf ⟨((-577, 8060, -1736), (-8060,
    -185, 1820), (1736, 1820, 7873)), 2, 2, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0128 : BasePool := (.leaf ⟨((6239, -4480, 3052), (3248,
    6815, 3364), (-4340, -1340, 6905)), 2, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0129 : BasePool := (.node gPool6p23_pool23Part0127
    gPool6p23_pool23Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0130 : BasePool := (.leaf ⟨((-8119, -640, 1408), (-1408,
    -55, -8144), (640, -8240, -55)), 2, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0131 : BasePool := (.leaf ⟨((-4927, 5720, 3364), (1880,
    -2815, 7540), (6364, 5260, 377)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0132 : BasePool := (.node gPool6p23_pool23Part0130
    gPool6p23_pool23Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0133 : BasePool := (.node gPool6p23_pool23Part0129
    gPool6p23_pool23Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0134 : BasePool := (.leaf ⟨((-2759, 1660, -7612), (-412,
    -8095, -1616), (-7780, -160, 2785)), 2, 2, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0135 : BasePool := (.leaf ⟨((7361, -280, 3748), (3752,
    65,
    -7364), (220, 8260, 185)), 2, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0136 : BasePool := (.node gPool6p23_pool23Part0134
    gPool6p23_pool23Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0137 : BasePool := (.leaf ⟨((7105, -3740, -1960), (-3364,
    -2695, -7052), (2552, 6860, -3839)), 2, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0138 : BasePool := (.leaf ⟨((-4031, 5800, 4292), (5608,
    -575, 6044), (4540, 5860, -3655)), 2, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0139 : BasePool := (.node gPool6p23_pool23Part0137
    gPool6p23_pool23Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0140 : BasePool := (.node gPool6p23_pool23Part0136
    gPool6p23_pool23Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0141 : BasePool := (.node gPool6p23_pool23Part0133
    gPool6p23_pool23Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0142 : BasePool := (.leaf ⟨((-6215, 5260, -1420), (-3916,
    -2815, 6712), (3788, 5720, 4609)),
    2, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0143 : BasePool := (.leaf ⟨((7879, -1700, -1828), (-2428,
    -6625, -4304), (-580, 4640, -6815)), 2,
    2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0144 : BasePool := (.node gPool6p23_pool23Part0142
    gPool6p23_pool23Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0145 : BasePool := (.leaf ⟨((-5281, -2800, -5708), (1792,
    -7775, 2156), (-6100, 140, 5575)),
    2, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0146 : BasePool := (.leaf ⟨((6601, 4960, 368), (-1568,
    1495,
    7976), (4720, -6440, 2135)), 2, 2, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0147 : BasePool := (.node gPool6p23_pool23Part0145
    gPool6p23_pool23Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0148 : BasePool := (.node gPool6p23_pool23Part0144
    gPool6p23_pool23Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0149 : BasePool := (.leaf ⟨((6337, -1820, -4984), (4060,
    -3335, 6380), (-3416, -7340,
    -1663)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0150 : BasePool := (.leaf ⟨((-6337, -4060, -3416), (1820,
    3335, -7340), (4984, -6380,
    -1663)), 2, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0151 : BasePool := (.node gPool6p23_pool23Part0149
    gPool6p23_pool23Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0152 : BasePool := (.leaf ⟨((-6391, -5080, 1288), (-88,
    2135, 7984), (-5240, 6160,
    -1705)), 2, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0153 : BasePool := (.leaf ⟨((-5887, 1160, -5684), (-4280,
    -6335, 3140), (-3916, 5180,
    5113)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0154 : BasePool := (.node gPool6p23_pool23Part0152
    gPool6p23_pool23Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0155 : BasePool := (.node gPool6p23_pool23Part0151
    gPool6p23_pool23Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0156 : BasePool := (.node gPool6p23_pool23Part0148
    gPool6p23_pool23Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0157 : BasePool := (.node gPool6p23_pool23Part0141
    gPool6p23_pool23Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0158 : BasePool := (.leaf ⟨((377, -7540, 3364), (-6100,
    2015, 5200), (-5564, -2720, -5473)), 2, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0159 : BasePool := (.leaf ⟨((-7361, 1240, 3548), (3352,
    5695,
    4964), (-1700, 5860, -5575)), 2, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0160 : BasePool := (.node gPool6p23_pool23Part0158
    gPool6p23_pool23Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0161 : BasePool := (.leaf ⟨((6215, 860, 5380), (3356,
    5825,
    -4808), (-4292, 5800, 4031)), 2, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0162 : BasePool := (.leaf ⟨((5887, -4280, -3916), (1160,
    6335,
    -5180), (5684, 3140, 5113)), 2, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0163 : BasePool := (.node gPool6p23_pool23Part0161
    gPool6p23_pool23Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0164 : BasePool := (.node gPool6p23_pool23Part0160
    gPool6p23_pool23Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0165 : BasePool := (.leaf ⟨((-319, -4060, 7192),
    (-4508, -5945, -3556), (6920, -4060, -1985)), 2, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0166 : BasePool := (.leaf ⟨((4735, -6152, -2836),
    (6280, 2689, 4652), (-2540, -4820, 6215)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0167 : BasePool := (.node gPool6p23_pool23Part0165
    gPool6p23_pool23Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0168 : BasePool := (.leaf ⟨((-5545, 5456, -2792),
    (3760, 55, -7360), (-4840, -6208, -2519)), 2, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0169 : BasePool := (.leaf ⟨((-7735, -2320, -1760),
    (-2800, 4553, 6304), (-800, 6496, -5047)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0170 : BasePool := (.node gPool6p23_pool23Part0168
    gPool6p23_pool23Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0171 : BasePool := (.node gPool6p23_pool23Part0167
    gPool6p23_pool23Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0172 : BasePool := (.node gPool6p23_pool23Part0164
    gPool6p23_pool23Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0173 : BasePool := (.leaf ⟨((4865, 1160, 6580), (4120,
    5887,
    -4084), (-5260, 5684, 2887)), 2, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0174 : BasePool := (.leaf ⟨((-575,
    7972, -2104), (-7900, 71, 2428), (2360, 2180, 7615)), 2, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0175 : BasePool := (.node gPool6p23_pool23Part0173
    gPool6p23_pool23Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0176 : BasePool := (.leaf ⟨((-3415,
    2960, -6920), (7120, -1193, -4024), (-2440, -7624, -2057)), 2, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0177 : BasePool := (.leaf ⟨((7105, 472,
    4196), (-1160, -7679, 2828), (4060, -3020, -6535)), 2, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0178 : BasePool := (.node gPool6p23_pool23Part0176
    gPool6p23_pool23Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0179 : BasePool := (.node gPool6p23_pool23Part0175
    gPool6p23_pool23Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0180 : BasePool := (.leaf ⟨((-5825, 4168, 4124), (-200,
    -5951, 5732), (5860, 3940, 4295)), 2, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0181 : BasePool := (.leaf ⟨((-4865, 2956, -5992), (-5260,
    -6265, 1180), (-4120, 4508, 5569)), 2, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0182 : BasePool := (.node gPool6p23_pool23Part0180
    gPool6p23_pool23Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0183 : BasePool := (.leaf ⟨((6905, 1532, 4276), (-860,
    -7199, 3968), (4460, -3760, -5855)), 2, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0184 : BasePool := (.leaf ⟨((4105, -6392, -3256), (-7160,
    -3881, -1408), (-440, 3520, -7465)), 2, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0185 : BasePool := (.node gPool6p23_pool23Part0183
    gPool6p23_pool23Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0186 : BasePool := (.node gPool6p23_pool23Part0182
    gPool6p23_pool23Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0187 : BasePool := (.node gPool6p23_pool23Part0179
    gPool6p23_pool23Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0188 : BasePool := (.node gPool6p23_pool23Part0172
    gPool6p23_pool23Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0189 : BasePool := (.node gPool6p23_pool23Part0157
    gPool6p23_pool23Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0190 : BasePool := (.leaf ⟨((-2345, 7816, -1312), (-1160,
    1015, 8120), (7840,
    2488, 809)), 2, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0191 : BasePool := (.leaf ⟨((2425, -6404, 4628), (5860,
    4705, 3440), (-5300, 2272,
    5921)), 2, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0192 : BasePool := (.node gPool6p23_pool23Part0190
    gPool6p23_pool23Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0193 : BasePool := (.leaf ⟨((-5945, 3556, 4508), (4060,
    -1985, 6920), (4060, 7192,
    -319)), 2, 5, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0194 : BasePool := (.leaf ⟨((7615, 580, -3160), (-3140,
    -377, -7636), (-680, 8236, -127)),
    2, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0195 : BasePool := (.node gPool6p23_pool23Part0193
    gPool6p23_pool23Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0196 : BasePool := (.node gPool6p23_pool23Part0192
    gPool6p23_pool23Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0197 : BasePool := (.leaf ⟨((-4985, -6380, -1660),
    (-1100,
    -1247, 8096), (-6500,
    5104, -97)), 2, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0198 : BasePool := (.leaf ⟨((-6215, -3788, -3916),
    (-1420,
    -4609, 6712), (-5260, 5720,
    2815)), 2, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0199 : BasePool := (.node gPool6p23_pool23Part0197
    gPool6p23_pool23Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0200 : BasePool := (.leaf ⟨((4735, -1736, 6548), (5960,
    4865, -3020), (-3220, 6452,
    4039)), 2, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0201 : BasePool := (.leaf ⟨((-5215, 5996, 2272), (4340,
    1145, 6940), (4720, 5572, -3871)),
    2, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0202 : BasePool := (.node gPool6p23_pool23Part0200
    gPool6p23_pool23Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0203 : BasePool := (.node gPool6p23_pool23Part0199
    gPool6p23_pool23Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0204 : BasePool := (.node gPool6p23_pool23Part0196
    gPool6p23_pool23Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0205 : BasePool := (.leaf ⟨((5335, -5408, -3256), (2080,
    -2519, 7592),
    (-5960, -5720, -265)), 2, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0206 : BasePool := (.leaf ⟨((4865, -4120, 5260), (-1160,
    5887, 5684),
    (-6580, -4084, 2887)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0207 : BasePool := (.node gPool6p23_pool23Part0205
    gPool6p23_pool23Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0208 : BasePool := (.leaf ⟨((8135, 1340, 580), (1180,
    -7967,
    1856),
    (860, -1744, -8033)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0209 : BasePool := (.leaf ⟨((7585, 640, -3220), (3280,
    -1823, 7364), (-140,
    -8036, -1927)), 2, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0210 : BasePool := (.node gPool6p23_pool23Part0208
    gPool6p23_pool23Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0211 : BasePool := (.node gPool6p23_pool23Part0207
    gPool6p23_pool23Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0212 : BasePool := (.leaf ⟨((6985, 400, 4400), (-2960,
    -5687,
    5216), (3280, -5984, -4663)), 2, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0213 : BasePool := (.leaf ⟨((-505, 3812, -7316), (-6940,
    -4159,
    -1688), (-4460, 6040, 3455)), 2, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0214 : BasePool := (.node gPool6p23_pool23Part0212
    gPool6p23_pool23Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0215 : BasePool := (.leaf ⟨((-2335, 7280, -3140), (-7840,
    -1633, 2044), (1180, 3556, 7367)), 2, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0216 : BasePool := (.leaf ⟨((-6335, 5308, 56), (-2180,
    -2681,
    7508), (4840, 5740, 3455)), 2, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0217 : BasePool := (.node gPool6p23_pool23Part0215
    gPool6p23_pool23Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0218 : BasePool := (.node gPool6p23_pool23Part0214
    gPool6p23_pool23Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0219 : BasePool := (.node gPool6p23_pool23Part0211
    gPool6p23_pool23Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0220 : BasePool := (.node gPool6p23_pool23Part0204
    gPool6p23_pool23Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0221 : BasePool := (.leaf ⟨((8105,
    -88, -1616), (1240, 5641, 5912), (1040, -6040, 5545)), 2, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0222 : BasePool := (.leaf ⟨((2311, -4252,
    6700), (7900, 575, -2360), (748, 7064, 4225)), 3, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0223 : BasePool := (.node gPool6p23_pool23Part0221
    gPool6p23_pool23Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0224 : BasePool := (.leaf ⟨((-6665, 4280,
    -2360), (3448, 1289, -7400), (-3464, -6952, -2825)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0225 : BasePool := (.leaf ⟨((5249, -4568,
    4460), (-5800, -5825, 860), (2668, -3676, -6905)), 3, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0226 : BasePool := (.node gPool6p23_pool23Part0224
    gPool6p23_pool23Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0227 : BasePool := (.node gPool6p23_pool23Part0223
    gPool6p23_pool23Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0228 : BasePool := (.leaf ⟨((-3455, 7160, 2260), (-6952,
    -2111, -3940), (-2836, -3548, 6905)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0229 : BasePool := (.leaf ⟨((2785, -3520, 6940), (-5008,
    4831, 4460), (-5956, -5708, -505)), 3, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0230 : BasePool := (.node gPool6p23_pool23Part0228
    gPool6p23_pool23Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0231 : BasePool := (.leaf ⟨((6047, 3196, 4640), (-4196,
    7097, 580), (-3760, -2780, 6815)), 3, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0232 : BasePool := (.leaf ⟨((4927, -6364, -1880), (3364,
    377, 7540), (-5720, -5260, 2815)), 3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0233 : BasePool := (.node gPool6p23_pool23Part0231
    gPool6p23_pool23Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0234 : BasePool := (.node gPool6p23_pool23Part0230
    gPool6p23_pool23Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0235 : BasePool := (.node gPool6p23_pool23Part0227
    gPool6p23_pool23Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0236 : BasePool := (.leaf ⟨((3193, -4876, 5860), (6124,
    -2143, -5120), (4540, 6320, 2785)), 3, 1,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0237 : BasePool := (.leaf ⟨((7073, -2036, -3760), (-2836,
    -7673, -1180), (-3200, 2300, -7265)), 3, 1,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0238 : BasePool := (.node gPool6p23_pool23Part0236
    gPool6p23_pool23Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0239 : BasePool := (.leaf ⟨((-5641, -1688, -5800),
    (-2920,
    -6185, 4640), (-5288, 5216, 3625)),
    3, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0240 : BasePool := (.leaf ⟨((-5545, 4840, -3760), (-2792,
    2519, 7360), (5456, 6208, -55)), 3, 1,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0241 : BasePool := (.node gPool6p23_pool23Part0239
    gPool6p23_pool23Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0242 : BasePool := (.node gPool6p23_pool23Part0238
    gPool6p23_pool23Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0243 : BasePool := (.leaf ⟨((-5191, -4988, -4060),
    (-5180,
    6335, -1160), (3812, 1816,
    -7105)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0244 : BasePool := (.leaf ⟨((-6847, 904, -4540), (3896,
    5503, -4780), (2500, -6100,
    -4985)), 3, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0245 : BasePool := (.node gPool6p23_pool23Part0243
    gPool6p23_pool23Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0246 : BasePool := (.leaf ⟨((7097, 580, 4196), (2780,
    -6815,
    -3760), (3196, 4640,
    -6047)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0247 : BasePool := (.leaf ⟨((-6535, 1540, 4820), (-4036,
    -6335, -3448), (3052, -5080,
    5761)), 3, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0248 : BasePool := (.node gPool6p23_pool23Part0246
    gPool6p23_pool23Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0249 : BasePool := (.node gPool6p23_pool23Part0245
    gPool6p23_pool23Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0250 : BasePool := (.node gPool6p23_pool23Part0242
    gPool6p23_pool23Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0251 : BasePool := (.node gPool6p23_pool23Part0235
    gPool6p23_pool23Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0252 : BasePool := (.node gPool6p23_pool23Part0220
    gPool6p23_pool23Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0253 : BasePool := (.node gPool6p23_pool23Part0189
    gPool6p23_pool23Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0254 : BasePool := (.node gPool6p23_pool23Part0126
    gPool6p23_pool23Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0255 : BasePool := (.leaf ⟨((6457,
    -3100, -4124), (-3620, 1985, -7160), (3676, 7400, 193)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0256 : BasePool := (.leaf ⟨((599, -7400,
    3632), (-232, 3625, 7424), (-8240, -640, 55)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0257 : BasePool := (.node gPool6p23_pool23Part0255
    gPool6p23_pool23Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0258 : BasePool := (.leaf ⟨((7225, 3140,
    2500), (-3196, 7615, -328), (-2428, -680, 7871)), 3, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0259 : BasePool := (.leaf ⟨((7105, -4060, -1160),
    (676, 3335, -7532), (4168, 6380, 3199)), 3, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0260 : BasePool := (.node gPool6p23_pool23Part0258
    gPool6p23_pool23Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0261 : BasePool := (.node gPool6p23_pool23Part0257
    gPool6p23_pool23Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0262 : BasePool := (.leaf ⟨((641, 4780,
    -6712), (-8212, -185, -916), (-680, 6740, 4735)), 3, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0263 : BasePool := (.leaf ⟨((-3497, -2920, -6896),
    (-5480, 6185, 160), (5104, 4640, -4553)), 3, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0264 : BasePool := (.node gPool6p23_pool23Part0262
    gPool6p23_pool23Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0265 : BasePool := (.leaf ⟨((4729, 5180, 4372),
    (5572, 65, -6104), (-3860, 6440, -3455)), 3, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0266 : BasePool := (.leaf ⟨((4553, 6160, 3104), (2320,
    2135, -7640), (-6496, 5080, -553)), 3, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0267 : BasePool := (.node gPool6p23_pool23Part0265
    gPool6p23_pool23Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0268 : BasePool := (.node gPool6p23_pool23Part0264
    gPool6p23_pool23Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0269 : BasePool := (.node gPool6p23_pool23Part0261
    gPool6p23_pool23Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0270 : BasePool := (.leaf ⟨((-5249,
    -4780, -4232), (-2668, -3335, 7076), (-5800, 5860, 575)), 3, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0271 : BasePool := (.leaf ⟨((5641, -6040,
    88), (-5912, -5545, -1616), (1240, 1040, -8105)), 3, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0272 : BasePool := (.node gPool6p23_pool23Part0270
    gPool6p23_pool23Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0273 : BasePool := (.leaf ⟨((7199, 2320,
    3332), (-32, 6815, -4676), (-4060, 4060, 5945)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0274 : BasePool := (.leaf ⟨((5447, 6100, 1196),
    (500, -2015, 8000), (6196, -5200, -1697)), 3, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0275 : BasePool := (.node gPool6p23_pool23Part0273
    gPool6p23_pool23Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0276 : BasePool := (.node gPool6p23_pool23Part0272
    gPool6p23_pool23Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0277 : BasePool := (.leaf ⟨((-5369,
    -1540, -6092), (892, 7745, -2744), (6220, -2440, -4865)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0278 : BasePool := (.leaf ⟨((-7225,
    -3860, 1100), (3884, -7295, -88), (1012, 440, 8191)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0279 : BasePool := (.node gPool6p23_pool23Part0277
    gPool6p23_pool23Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0280 : BasePool := (.leaf ⟨((-7423,
    -2360, -2764), (2920, -7615, -1340), (-2164, -2180, 7673)), 3, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0281 : BasePool := (.leaf ⟨((-7519,
    -3380, -592), (-2092, 3385, 7244), (-2720, 6740, -3935)), 3, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0282 : BasePool := (.node gPool6p23_pool23Part0280
    gPool6p23_pool23Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0283 : BasePool := (.node gPool6p23_pool23Part0279
    gPool6p23_pool23Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0284 : BasePool := (.node gPool6p23_pool23Part0276
    gPool6p23_pool23Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0285 : BasePool := (.node gPool6p23_pool23Part0269
    gPool6p23_pool23Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0286 : BasePool := (.leaf ⟨((5921, -3440, 4628), (2272,
    -4705, -6404), (5300, 5860, -2425)), 3, 2,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0287 : BasePool := (.leaf ⟨((-2209, 6880, -4012), (-7888,
    -2465, 116), (-1100, 3860, 7225)), 3, 2, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0288 : BasePool := (.node gPool6p23_pool23Part0286
    gPool6p23_pool23Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0289 : BasePool := (.leaf ⟨((1495, -5440, 6040), (-2176,
    -6185, -5032), (7832, -680, -2551)), 3, 3,
    1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0290 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (-196,
    4345, 7028), (-4672, 5740, -3679)), 3, 3, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0291 : BasePool := (.node gPool6p23_pool23Part0289
    gPool6p23_pool23Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0292 : BasePool := (.node gPool6p23_pool23Part0288
    gPool6p23_pool23Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0293 : BasePool := (.leaf ⟨((7265, 3940, 80), (-3716,
    6905,
    -2612), (-1312, 2260, 7841)), 3,
    3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0294 : BasePool := (.leaf ⟨((7295, 3160, -2260), (-2824,
    7615, 1532), (2668, -580, 7801)), 3, 3, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0295 : BasePool := (.node gPool6p23_pool23Part0293
    gPool6p23_pool23Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0296 : BasePool := (.leaf ⟨((8033, -860, -1744), (-580,
    -8135, 1340), (-1856, -1180, -7967)), 3, 3,
    6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0297 : BasePool := (.leaf ⟨((-3593, 3080, -6776), (-3080,
    -7465, -1760), (-6776, 1760, 4393)), 3, 3, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0298 : BasePool := (.node gPool6p23_pool23Part0296
    gPool6p23_pool23Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0299 : BasePool := (.node gPool6p23_pool23Part0295
    gPool6p23_pool23Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0300 : BasePool := (.node gPool6p23_pool23Part0292
    gPool6p23_pool23Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0301 : BasePool := (.leaf ⟨((-5767, 5860, -844), (-3100,
    -1985, 7400), (5044, 5480,
    3583)), 3, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0302 : BasePool := (.leaf ⟨((6209, 5080, 1988), (5288,
    -4865, -4084), (-1340, 4340,
    -6905)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0303 : BasePool := (.node gPool6p23_pool23Part0301
    gPool6p23_pool23Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0304 : BasePool := (.leaf ⟨((7105, -1960, -3740), (3944,
    5695, 4508), (1508,
    -5660, 5831)), 3, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0305 : BasePool := (.leaf ⟨((-7871, 680, 2428), (328,
    -7615,
    3196), (2500, 3140,
    7225)), 3, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0306 : BasePool := (.node gPool6p23_pool23Part0304
    gPool6p23_pool23Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0307 : BasePool := (.node gPool6p23_pool23Part0303
    gPool6p23_pool23Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0308 : BasePool := (.leaf ⟨((71, -8060, -1828), (-5828,
    -1345, 5704),
    (-5860, 1240, -5695)), 3, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0309 : BasePool := (.leaf ⟨((6913, 3380, 3016), (-3380,
    185,
    7540), (3016,
    -7540, 1537)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0310 : BasePool := (.node gPool6p23_pool23Part0308
    gPool6p23_pool23Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0311 : BasePool := (.leaf ⟨((4535, -4640, 5120), (-3616,
    3625, 6488),
    (-5888, -5800, -41)), 3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0312 : BasePool := (.leaf ⟨((-7841, 80, -2612), (1312,
    7265,
    -3716), (2260,
    -3940, -6905)), 3, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0313 : BasePool := (.node gPool6p23_pool23Part0311
    gPool6p23_pool23Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0314 : BasePool := (.node gPool6p23_pool23Part0310
    gPool6p23_pool23Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0315 : BasePool := (.node gPool6p23_pool23Part0307
    gPool6p23_pool23Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0316 : BasePool := (.node gPool6p23_pool23Part0300
    gPool6p23_pool23Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0317 : BasePool := (.node gPool6p23_pool23Part0285
    gPool6p23_pool23Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0318 : BasePool := (.leaf ⟨((-5855, 1040,
    5740), (5824, 1505, 5668), (-332, 8060, -1799)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0319 : BasePool := (.leaf ⟨((-6913, -4280, 1484),
    (1960, -385, 8020), (-4084, 7060, 1337)), 3, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0320 : BasePool := (.node gPool6p23_pool23Part0318
    gPool6p23_pool23Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0321 : BasePool := (.leaf ⟨((-3655, 2260,
    -7060), (1964, -7295, -3352), (-7148, -3160, 2689)), 3, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0322 : BasePool := (.leaf ⟨((-5887, 5800,
    116), (-4760, -4735, -4820), (-3316, -3500, 6713)), 3, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0323 : BasePool := (.node gPool6p23_pool23Part0321
    gPool6p23_pool23Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0324 : BasePool := (.node gPool6p23_pool23Part0320
    gPool6p23_pool23Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0325 : BasePool := (.leaf ⟨((647, -4340, 7004), (-6220,
    -4865, -2440), (5404, -5080, -3647)), 3, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0326 : BasePool := (.leaf ⟨((-2047, 7540, 2696), (-5620,
    -3335, 5060), (5704, -580, 5953)), 3, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0327 : BasePool := (.node gPool6p23_pool23Part0325
    gPool6p23_pool23Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0328 : BasePool := (.leaf ⟨((4343, -6440, -2824), (1880,
    -2135, 7760), (-6776, -4720, 343)), 3, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0329 : BasePool := (.leaf ⟨((3335, -7340, 1820), (5684,
    3745, 4688), (-4988, -640, 6559)), 3, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0330 : BasePool := (.node gPool6p23_pool23Part0328
    gPool6p23_pool23Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0331 : BasePool := (.node gPool6p23_pool23Part0327
    gPool6p23_pool23Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0332 : BasePool := (.node gPool6p23_pool23Part0324
    gPool6p23_pool23Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0333 : BasePool := (.leaf ⟨((-185, -1420, 8140), (4780,
    6623, 1264), (-6740, 4736, 673)), 3, 5, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0334 : BasePool := (.leaf ⟨((6905, 2668, -3676), (4460,
    -5249, 4568), (-860, -5800, -5825)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0335 : BasePool := (.node gPool6p23_pool23Part0333
    gPool6p23_pool23Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0336 : BasePool := (.leaf ⟨((1975, -6784, 4288), (640,
    4535,
    6880), (-8000, -1312, 1609)), 3, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0337 : BasePool := (.leaf ⟨((4255, -7024, -932), (5440,
    3935, -4820), (4540, 1868, 6649)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0338 : BasePool := (.node gPool6p23_pool23Part0336
    gPool6p23_pool23Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0339 : BasePool := (.node gPool6p23_pool23Part0335
    gPool6p23_pool23Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0340 : BasePool := (.leaf ⟨((7175, 3196, -2572), (2140,
    1505, 7840), (3500, -7472, 479)), 3, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0341 : BasePool := (.leaf ⟨((-5575, 3772, 4796), (-1700,
    5279, -6128), (-5860, -5120, -2785)), 3, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0342 : BasePool := (.node gPool6p23_pool23Part0340
    gPool6p23_pool23Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0343 : BasePool := (.leaf ⟨((-7735, 2800, 800), (-1040,
    -4777, 6664), (2720, 6136, 4823)), 3, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0344 : BasePool := (.leaf ⟨((8135, 1156, -892), (-1340,
    3905, -7160), (-580, 7192, 4031)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0345 : BasePool := (.node gPool6p23_pool23Part0343
    gPool6p23_pool23Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0346 : BasePool := (.node gPool6p23_pool23Part0342
    gPool6p23_pool23Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0347 : BasePool := (.node gPool6p23_pool23Part0339
    gPool6p23_pool23Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0348 : BasePool := (.node gPool6p23_pool23Part0332
    gPool6p23_pool23Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0349 : BasePool := (.leaf ⟨((7295, -1964, -3352), (-2260,
    3655, -7060), (3160, 7148,
    2689)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0350 : BasePool := (.leaf ⟨((4865, 5080, 4340), (-2440,
    -3647, 7004), (6220, -5404, -647)),
    3, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0351 : BasePool := (.node gPool6p23_pool23Part0349
    gPool6p23_pool23Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0352 : BasePool := (.leaf ⟨((-2615, 3248, -7136), (-80,
    7511, 3448), (7840, 1160, -2345)),
    3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0353 : BasePool := (.leaf ⟨((-6985, -1616, 4112), (3760,
    1865, 7120), (-2320, 7888, -841)), 3, 5,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0354 : BasePool := (.node gPool6p23_pool23Part0352
    gPool6p23_pool23Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0355 : BasePool := (.node gPool6p23_pool23Part0351
    gPool6p23_pool23Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0356 : BasePool := (.leaf ⟨((6985, 848, 4336), (3280,
    4439,
    -6152), (-2960, 6920,
    3415)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0357 : BasePool := (.leaf ⟨((-2335, 1180, -7840), (-3140,
    7367, 2044), (7280, 3556,
    -1633)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0358 : BasePool := (.node gPool6p23_pool23Part0356
    gPool6p23_pool23Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0359 : BasePool := (.leaf ⟨((4985, -6548, 764), (3380,
    3361,
    6752), (-5660, -3760,
    4705)), 3, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0360 : BasePool := (.leaf ⟨((-6815, 2780, 3760), (580,
    7097,
    -4196), (-4640, -3196,
    -6047)), 3, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0361 : BasePool := (.node gPool6p23_pool23Part0359
    gPool6p23_pool23Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0362 : BasePool := (.node gPool6p23_pool23Part0358
    gPool6p23_pool23Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0363 : BasePool := (.node gPool6p23_pool23Part0355
    gPool6p23_pool23Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0364 : BasePool := (.leaf ⟨((-5975, 1232, -5576), (4400,
    -4151,
    -5632), (-3640, -7040, 2345)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0365 : BasePool := (.leaf ⟨((-3455, 7316, -1688), (4460,
    505, -6940),
    (-6040, -3812, -4159)), 3, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0366 : BasePool := (.node gPool6p23_pool23Part0364
    gPool6p23_pool23Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0367 : BasePool := (.leaf ⟨((6185, 5032, -2176), (-680,
    -2551,
    -7832), (-5440, 6040, -1495)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0368 : BasePool := (.leaf ⟨((7465, -3256, 1408), (440,
    4105,
    7160),
    (-3520, -6392, 3881)), 3, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0369 : BasePool := (.node gPool6p23_pool23Part0367
    gPool6p23_pool23Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0370 : BasePool := (.node gPool6p23_pool23Part0366
    gPool6p23_pool23Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0371 : BasePool := (.leaf ⟨((6985, -3280, -2960), (-4400,
    -4663, -5216), (400, 5984, -5687)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0372 : BasePool := (.leaf ⟨((-575, -2104, 7972), (2360,
    7615,
    2180), (-7900, 2428, 71)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0373 : BasePool := (.node gPool6p23_pool23Part0371
    gPool6p23_pool23Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0374 : BasePool := (.leaf ⟨((1865, -7280, 3440), (3440,
    3913,
    6416), (-7280, -16, 3913)), 3, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0375 : BasePool := (.leaf ⟨((7865, 1540, -2020), (-2020,
    7777, -1936),
    (1540, 2336, 7777)), 3, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0376 : BasePool := (.node gPool6p23_pool23Part0374
    gPool6p23_pool23Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0377 : BasePool := (.node gPool6p23_pool23Part0373
    gPool6p23_pool23Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0378 : BasePool := (.node gPool6p23_pool23Part0370
    gPool6p23_pool23Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0379 : BasePool := (.node gPool6p23_pool23Part0363
    gPool6p23_pool23Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0380 : BasePool := (.node gPool6p23_pool23Part0348
    gPool6p23_pool23Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0381 : BasePool := (.node gPool6p23_pool23Part0317
    gPool6p23_pool23Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0382 : BasePool := (.leaf ⟨((5215, -6412, 16), (6380,
    5191,
    812), (-640, -500, 8225)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0383 : BasePool := (.leaf ⟨((-5335,
    1912, -6016), (-6280, -809, 5312), (640, 8000, 1975)), 3, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0384 : BasePool := (.node gPool6p23_pool23Part0382
    gPool6p23_pool23Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0385 : BasePool := (.leaf ⟨((6905,
    -4508, -556), (4540, 6881, 592), (140, -800, 8225)), 3, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0386 : BasePool := (.leaf ⟨((385, 2132,
    -7976), (-8020, -1799, -868), (-1960, 7780, 1985)), 3, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0387 : BasePool := (.node gPool6p23_pool23Part0385
    gPool6p23_pool23Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0388 : BasePool := (.node gPool6p23_pool23Part0384
    gPool6p23_pool23Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0389 : BasePool := (.leaf ⟨((7745, 892, 2744), (-1540,
    -5369, 6092), (2440, -6220, -4865)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0390 : BasePool := (.leaf ⟨((2785, -4192, 6556), (6320,
    5281, 692), (-4540, 4780, 4985)), 3, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0391 : BasePool := (.node gPool6p23_pool23Part0389
    gPool6p23_pool23Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0392 : BasePool := (.leaf ⟨((3265, -4900, 5800), (6940,
    4487, -116), (-3080, 4916, 5887)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0393 : BasePool := (.leaf ⟨((-1145, 4196, -7028), (-6940,
    3265, 3080), (4340, 6328, 3071)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0394 : BasePool := (.node gPool6p23_pool23Part0392
    gPool6p23_pool23Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0395 : BasePool := (.node gPool6p23_pool23Part0391
    gPool6p23_pool23Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0396 : BasePool := (.node gPool6p23_pool23Part0388
    gPool6p23_pool23Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0397 : BasePool := (.leaf ⟨((-6335, 2564, 4648), (3140,
    -4025, 6500), (4280, 6748, 2111)), 3, 6,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0398 : BasePool := (.leaf ⟨((4865, -4340, -5080), (-6220,
    -647, -5404), (2440, 7004, -3647)), 3, 6, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0399 : BasePool := (.node gPool6p23_pool23Part0397
    gPool6p23_pool23Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0400 : BasePool := (.leaf ⟨((-7105, 1816, 3812), (1160,
    -6335, 5180), (4060, 4988, 5191)), 3, 6, 19,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0401 : BasePool := (.leaf ⟨((7673, -2036, -2300), (2836,
    7073, 3200), (1180, -3760, 7265)), 4, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0402 : BasePool := (.node gPool6p23_pool23Part0400
    gPool6p23_pool23Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0403 : BasePool := (.node gPool6p23_pool23Part0399
    gPool6p23_pool23Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0404 : BasePool := (.leaf ⟨((-343, 8176, -1160), (976,
    1193,
    8120), (8200, 200, -1015)), 4, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0405 : BasePool := (.leaf ⟨((-6751, 2932, 3760), (20,
    6535,
    -5060), (-4768, -4124, -5345)), 4, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0406 : BasePool := (.node gPool6p23_pool23Part0404
    gPool6p23_pool23Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0407 : BasePool := (.leaf ⟨((7745, 1660, -2360), (1028,
    4729, 6700), (2696, -6572, 4225)), 4, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0408 : BasePool := (.leaf ⟨((3335, 4780, 5860), (2668,
    5249,
    -5800), (-7076, 4232, 575)), 4, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0409 : BasePool := (.node gPool6p23_pool23Part0407
    gPool6p23_pool23Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0410 : BasePool := (.node gPool6p23_pool23Part0406
    gPool6p23_pool23Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0411 : BasePool := (.node gPool6p23_pool23Part0403
    gPool6p23_pool23Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0412 : BasePool := (.node gPool6p23_pool23Part0396
    gPool6p23_pool23Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0413 : BasePool := (.leaf ⟨((-8135, -580, 1340), (-892,
    -4031, -7160), (1156, -7192,
    3905)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0414 : BasePool := (.leaf ⟨((-4031, 4292, -5800), (5380,
    6215, 860), (4808, -3356, -5825)),
    4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0415 : BasePool := (.node gPool6p23_pool23Part0413
    gPool6p23_pool23Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0416 : BasePool := (.leaf ⟨((7081, 4208, 680), (3760,
    -5545,
    -4840), (-2008, 4456,
    -6665)), 4, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0417 : BasePool := (.leaf ⟨((-4151, 7040, 1232), (5632,
    2345, 5576), (4400, 3640,
    -5975)), 4, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0418 : BasePool := (.node gPool6p23_pool23Part0416
    gPool6p23_pool23Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0419 : BasePool := (.node gPool6p23_pool23Part0415
    gPool6p23_pool23Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0420 : BasePool := (.leaf ⟨((-5767, 3100, 5044), (-5860,
    -1985, -5480),
    (-844, -7400, 3583)), 4, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0421 : BasePool := (.leaf ⟨((-7865, -1540, -2020), (2044,
    65, -8008), (1508,
    -8120, 319)), 4, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0422 : BasePool := (.node gPool6p23_pool23Part0420
    gPool6p23_pool23Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0423 : BasePool := (.leaf ⟨((7105, 1160, -4060), (3896,
    -4865, 5428), (-1628,
    -6580, -4729)), 4, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0424 : BasePool := (.leaf ⟨((-7105, -3740, 1960), (-3364,
    2695, -7052), (2552,
    -6860, -3839)), 4, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0425 : BasePool := (.node gPool6p23_pool23Part0423
    gPool6p23_pool23Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0426 : BasePool := (.node gPool6p23_pool23Part0422
    gPool6p23_pool23Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0427 : BasePool := (.node gPool6p23_pool23Part0419
    gPool6p23_pool23Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0428 : BasePool := (.leaf ⟨((-6983, 4340, -844), (3860,
    5215, -5120), (-2156, -4720, -6433)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0429 : BasePool := (.leaf ⟨((2047, -7540, 2696), (-5620,
    -3335, -5060), (5704, -580, -5953)), 4, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0430 : BasePool := (.node gPool6p23_pool23Part0428
    gPool6p23_pool23Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0431 : BasePool := (.leaf ⟨((-4343, 6440, -2824),
    (1880, -2135, -7760), (-6776, -4720, -343)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0432 : BasePool := (.leaf ⟨((-7081, -680, -4208),
    (-2008, -6665, 4456), (-3760, 4840, 5545)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0433 : BasePool := (.node gPool6p23_pool23Part0431
    gPool6p23_pool23Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0434 : BasePool := (.node gPool6p23_pool23Part0430
    gPool6p23_pool23Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0435 : BasePool := (.leaf ⟨((5113,
    3140, 5684), (5180, -6335, -1160), (3916, 4280, -5887)), 4, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0436 : BasePool := (.leaf ⟨((-5545, 3760,
    4840), (-5456, -55, -6208), (-2792, -7360, 2519)), 4, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0437 : BasePool := (.node gPool6p23_pool23Part0435
    gPool6p23_pool23Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0438 : BasePool := (.leaf ⟨((-6625,
    -4640, -1700), (3536, -2465, -7052), (3452, -6380, 3961)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0439 : BasePool := (.leaf ⟨((3935,
    -6740, -2720), (-7244, -3385, -2092), (592, 3380, -7519)), 4, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0440 : BasePool := (.node gPool6p23_pool23Part0438
    gPool6p23_pool23Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0441 : BasePool := (.node gPool6p23_pool23Part0437
    gPool6p23_pool23Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0442 : BasePool := (.node gPool6p23_pool23Part0434
    gPool6p23_pool23Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0443 : BasePool := (.node gPool6p23_pool23Part0427
    gPool6p23_pool23Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0444 : BasePool := (.node gPool6p23_pool23Part0412
    gPool6p23_pool23Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0445 : BasePool := (.leaf ⟨((-3641, 6380, 3788), (-3188,
    2465, -7216), (-6700, -4640,
    1375)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0446 : BasePool := (.leaf ⟨((6919, 2300, -3892), (4508,
    -2975, 6256), (340, -7360, -3745)),
    4, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0447 : BasePool := (.node gPool6p23_pool23Part0445
    gPool6p23_pool23Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0448 : BasePool := (.leaf ⟨((8057, 1780, -476), (-1460,
    4865, -6520), (-1124, 6440, 5057)),
    4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0449 : BasePool := (.leaf ⟨((2345, -7040, 3640), (3776,
    -2345, -6968), (6968, 3640, 2551)), 4, 3,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0450 : BasePool := (.node gPool6p23_pool23Part0448
    gPool6p23_pool23Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0451 : BasePool := (.node gPool6p23_pool23Part0447
    gPool6p23_pool23Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0452 : BasePool := (.leaf ⟨((-7519, -2720, 2092), (592,
    3935, 7244), (-3380, 6740,
    -3385)), 4, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0453 : BasePool := (.leaf ⟨((7225, 3860, 1100), (-3884,
    7295, -88), (-1012, -440, 8191)),
    4, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0454 : BasePool := (.node gPool6p23_pool23Part0452
    gPool6p23_pool23Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0455 : BasePool := (.leaf ⟨((6313, -3760, -3784), (4400,
    6985, 400), (3016, -2320, 7337)),
    4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0456 : BasePool := (.leaf ⟨((-6521, 5060, 428), (-2428,
    -2495, -7496), (-4460, -6040, 3455)), 4, 3,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0457 : BasePool := (.node gPool6p23_pool23Part0455
    gPool6p23_pool23Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0458 : BasePool := (.node gPool6p23_pool23Part0454
    gPool6p23_pool23Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0459 : BasePool := (.node gPool6p23_pool23Part0451
    gPool6p23_pool23Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0460 : BasePool := (.leaf ⟨((-6815, 4640, -580), (-4304,
    -6625, -2428), (-1828,
    -1700, 7879)), 4, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0461 : BasePool := (.leaf ⟨((-3335, -580, -7540), (-5860,
    5407, 2176), (4780, 6224,
    -2593)), 4, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0462 : BasePool := (.node gPool6p23_pool23Part0460
    gPool6p23_pool23Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0463 : BasePool := (.leaf ⟨((-6185, 2720, 4760), (-2720,
    -7753, 896), (4760, -896,
    6697)), 4, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0464 : BasePool := (.leaf ⟨((2785, -5956, -5008), (-6940,
    505, -4460), (3520, 5708, -4831)),
    4, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0465 : BasePool := (.node gPool6p23_pool23Part0463
    gPool6p23_pool23Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0466 : BasePool := (.node gPool6p23_pool23Part0462
    gPool6p23_pool23Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0467 : BasePool := (.leaf ⟨((6625, -4144, -2692), (-640,
    3745, -7340), (4900, 6092,
    2681)), 4, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0468 : BasePool := (.leaf ⟨((-6185, 5216, 1688), (4640,
    3625, 5800), (2920, 5288, -5641)),
    4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0469 : BasePool := (.node gPool6p23_pool23Part0467
    gPool6p23_pool23Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0470 : BasePool := (.leaf ⟨((6535, 4196, 2828), (-4060,
    7105, -1160), (-3020, -472, 7679)),
    4, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0471 : BasePool := (.leaf ⟨((6265, 4100, 3500), (-5380,
    4417, 4456), (340, -5656, 6017)), 4, 5, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0472 : BasePool := (.node gPool6p23_pool23Part0470
    gPool6p23_pool23Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0473 : BasePool := (.node gPool6p23_pool23Part0469
    gPool6p23_pool23Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0474 : BasePool := (.node gPool6p23_pool23Part0466
    gPool6p23_pool23Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0475 : BasePool := (.node gPool6p23_pool23Part0459
    gPool6p23_pool23Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0476 : BasePool := (.leaf ⟨((6335, -4280, -3140), (1160,
    5887, -5684),
    (5180, 3916, 5113)), 4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0477 : BasePool := (.leaf ⟨((-5975, 272, -5704), (5200,
    3671, -5272), (2360,
    -7400, -2825)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0478 : BasePool := (.node gPool6p23_pool23Part0476
    gPool6p23_pool23Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0479 : BasePool := (.leaf ⟨((-4865, 4568, -4876), (-6680,
    -3199, 3668),
    (140, 6100, 5575)), 4, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0480 : BasePool := (.leaf ⟨((7255, -496, -3928), (3760,
    -1705, 7160), (-1240,
    -8072, -1271)), 4, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0481 : BasePool := (.node gPool6p23_pool23Part0479
    gPool6p23_pool23Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0482 : BasePool := (.node gPool6p23_pool23Part0478
    gPool6p23_pool23Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0483 : BasePool := (.leaf ⟨((6815, -4640, 580), (-2960,
    -3487,
    6884), (-3620, -5884, -4537)), 4, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0484 : BasePool := (.leaf ⟨((6665, 4456, 2008), (4840,
    -5545,
    -3760), (-680, 4208, -7081)), 4, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0485 : BasePool := (.node gPool6p23_pool23Part0483
    gPool6p23_pool23Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0486 : BasePool := (.leaf ⟨((6905, 2668, 3676), (4460,
    -5249, -4568), (860, 5800, -5825)), 4, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0487 : BasePool := (.leaf ⟨((-2345, 7136, -3448), (7840,
    2615,
    80), (1160, -3248, -7511)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0488 : BasePool := (.node gPool6p23_pool23Part0486
    gPool6p23_pool23Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0489 : BasePool := (.node gPool6p23_pool23Part0485
    gPool6p23_pool23Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0490 : BasePool := (.node gPool6p23_pool23Part0482
    gPool6p23_pool23Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0491 : BasePool := (.leaf ⟨((-7745, -232, 2876),
    (2360, -5249, 5932), (1660, 6380, 4985)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0492 : BasePool := (.leaf ⟨((-7265, 80, -3940), (-3200,
    4703, 5996), (2300, 6796, -4103)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0493 : BasePool := (.node gPool6p23_pool23Part0491
    gPool6p23_pool23Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0494 : BasePool := (.leaf ⟨((385, -7060, 4280), (-8020,
    -1337, -1484), (1960, -4084, -6913)), 4, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0495 : BasePool := (.leaf ⟨((-5335, 6304, 328), (4640,
    3625,
    5800), (4280, 3928, -5879)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0496 : BasePool := (.node gPool6p23_pool23Part0494
    gPool6p23_pool23Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0497 : BasePool := (.node gPool6p23_pool23Part0493
    gPool6p23_pool23Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0498 : BasePool := (.leaf ⟨((6665, -680, 4840), (4840,
    2057, -6376), (-680, 7976, 2057)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0499 : BasePool := (.leaf ⟨((3335, -7532, 676), (6380,
    3199,
    4168), (-4060, -1160, 7105)), 4, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0500 : BasePool := (.node gPool6p23_pool23Part0498
    gPool6p23_pool23Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0501 : BasePool := (.leaf ⟨((-5855, 5216, 2612), (3760,
    545,
    7340), (4460, 6388, -2759)), 4, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0502 : BasePool := (.leaf ⟨((-185, 7868, -2524), (6020,
    -1601,
    -5432), (-5660, -1960, -5695)), 4, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0503 : BasePool := (.node gPool6p23_pool23Part0501
    gPool6p23_pool23Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0504 : BasePool := (.node gPool6p23_pool23Part0500
    gPool6p23_pool23Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0505 : BasePool := (.node gPool6p23_pool23Part0497
    gPool6p23_pool23Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0506 : BasePool := (.node gPool6p23_pool23Part0490
    gPool6p23_pool23Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0507 : BasePool := (.node gPool6p23_pool23Part0475
    gPool6p23_pool23Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0508 : BasePool := (.node gPool6p23_pool23Part0444
    gPool6p23_pool23Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0509 : BasePool := (.node gPool6p23_pool23Part0381
    gPool6p23_pool23Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p23_pool23Part0510 : BasePool := (.node gPool6p23_pool23Part0254
    gPool6p23_pool23Part0509)

/-- Generated certificate root. -/
noncomputable def pool23 : BasePool := gPool6p23_pool23Part0510

theorem pool23_ok : poolValid 19 29 dirs19 dirs29 pool23 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
