/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool6p34 case. -/
noncomputable abbrev gPool6p34_pool34Part0000 : BasePool := (.leaf ⟨((-1145, 8140, -860), (-7636,
    -1375, -2848), (-2948, 400, 7711)), 1, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0001 : BasePool := (.leaf ⟨((-2785, -5860, 5120), (4796,
    -5575,
    -3772), (6128, 1700, 5279)), 1, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0002 : BasePool := (.node gPool6p34_pool34Part0000
    gPool6p34_pool34Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0003 : BasePool := (.leaf ⟨((-55, 8240, -640), (-8144,
    55,
    1408), (1408, 640, 8119)), 1, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0004 : BasePool := (.leaf ⟨((1289, 7400, -3448), (-6952,
    2825, 3464),
    (4280, 2360, 6665)), 1, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0005 : BasePool := (.node gPool6p34_pool34Part0003
    gPool6p34_pool34Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0006 : BasePool := (.node gPool6p34_pool34Part0002
    gPool6p34_pool34Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0007 : BasePool := (.leaf ⟨((2233, 4060, 6844), (-1340,
    -6815, 4480), (7844, -2320, -1183)), 1, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0008 : BasePool := (.leaf ⟨((-647, 6220, 5404), (4340,
    4865,
    -5080), (-7004, 2440, -3647)), 1, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0009 : BasePool := (.node gPool6p34_pool34Part0007
    gPool6p34_pool34Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0010 : BasePool := (.leaf ⟨((7609, -500, -3188), (212,
    8225, -784), (3220, 640, 7585)), 1, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0011 : BasePool := (.leaf ⟨((-7745, 2440, 1540), (2744,
    4865,
    6092), (892, 6220, -5369)), 1, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0012 : BasePool := (.node gPool6p34_pool34Part0010
    gPool6p34_pool34Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0013 : BasePool := (.node gPool6p34_pool34Part0009
    gPool6p34_pool34Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0014 : BasePool := (.node gPool6p34_pool34Part0006
    gPool6p34_pool34Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0015 : BasePool := (.leaf ⟨((5281, -6320,
    -692), (4192, 2785, 6556), (-4780, -4540, 4985)), 1, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0016 : BasePool := (.leaf ⟨((-2135, -7760,
    -1880), (7504, -2615, 2272), (-2728, -1120, 7721)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0017 : BasePool := (.node gPool6p34_pool34Part0015
    gPool6p34_pool34Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0018 : BasePool := (.leaf ⟨((5545,
    4840, 3760), (-4456, 6665, -2008), (-4208, -680, 7081)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0019 : BasePool := (.leaf ⟨((-2975, 7360,
    -2300), (-2576, 1375, 7732), (7268, 3500, 1799)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0020 : BasePool := (.node gPool6p34_pool34Part0018
    gPool6p34_pool34Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0021 : BasePool := (.node gPool6p34_pool34Part0017
    gPool6p34_pool34Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0022 : BasePool := (.leaf ⟨((6047, -3760, 4196), (4640,
    6815, -580), (-3196, 2780, 7097)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0023 : BasePool := (.leaf ⟨((1567, -8060, -944), (7900,
    1735, -1700), (1856, -580, 8033)), 1, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0024 : BasePool := (.node gPool6p34_pool34Part0022
    gPool6p34_pool34Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0025 : BasePool := (.leaf ⟨((3193, 7060, -2876), (-7540,
    2465, -2320), (-1124, 3520, 7393)), 1, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0026 : BasePool := (.leaf ⟨((-4087, 7160, 584), (-6520,
    -3415, -3760), (-3016, -2320, 7337)), 1, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0027 : BasePool := (.node gPool6p34_pool34Part0025
    gPool6p34_pool34Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0028 : BasePool := (.node gPool6p34_pool34Part0024
    gPool6p34_pool34Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0029 : BasePool := (.node gPool6p34_pool34Part0021
    gPool6p34_pool34Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0030 : BasePool := (.node gPool6p34_pool34Part0014
    gPool6p34_pool34Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0031 : BasePool := (.leaf ⟨((-4735, 4760, 4820), (4984,
    -1535, 6412), (4588, 6580, -1991)),
    1, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0032 : BasePool := (.leaf ⟨((3847, 6580, 3196), (6580,
    -1535, -4760), (-3196, 4760, -5953)), 1, 2,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0033 : BasePool := (.node gPool6p34_pool34Part0031
    gPool6p34_pool34Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0034 : BasePool := (.leaf ⟨((-4543, -4840, -4924), (5080,
    -6335, 1540), (-4676, -2180, 6457)),
    1, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0035 : BasePool := (.leaf ⟨((-1721, 7228, -3620), (-1340,
    -3905, -7160), (-7972, -904, 1985)), 1,
    4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0036 : BasePool := (.node gPool6p34_pool34Part0034
    gPool6p34_pool34Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0037 : BasePool := (.node gPool6p34_pool34Part0033
    gPool6p34_pool34Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0038 : BasePool := (.leaf ⟨((-5033, 4144, 5080), (-3056,
    4183, -6440), (-5800, -5800,
    -1015)), 1, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0039 : BasePool := (.leaf ⟨((-55, -7360, -3760), (-6208,
    2519, -4840), (5456, 2792,
    -5545)), 1, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0040 : BasePool := (.node gPool6p34_pool34Part0038
    gPool6p34_pool34Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0041 : BasePool := (.leaf ⟨((7673, -2764, 1340), (2164,
    7423, 2920), (-2180,
    -2360, 7615)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0042 : BasePool := (.leaf ⟨((1849, 7468, -3020), (2260,
    -3455, -7160), (-7732, 776,
    -2815)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0043 : BasePool := (.node gPool6p34_pool34Part0041
    gPool6p34_pool34Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0044 : BasePool := (.node gPool6p34_pool34Part0040
    gPool6p34_pool34Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0045 : BasePool := (.node gPool6p34_pool34Part0037
    gPool6p34_pool34Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0046 : BasePool := (.leaf ⟨((2401, -7868, -800), (-7900,
    -2425,
    140), (-368, 724, -8225)), 1, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0047 : BasePool := (.leaf ⟨((3233, -3244, -6880), (7244,
    -967, 3860),
    (-2320, -7540, 2465)), 1, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0048 : BasePool := (.node gPool6p34_pool34Part0046
    gPool6p34_pool34Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0049 : BasePool := (.leaf ⟨((385, 8020, 1960), (-2132,
    -1799,
    7780), (7976, -868, 1985)), 1, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0050 : BasePool := (.leaf ⟨((65, 5180, 6440), (-5572,
    -4729,
    3860),
    (6104, -4372, 3455)), 1, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0051 : BasePool := (.node gPool6p34_pool34Part0049
    gPool6p34_pool34Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0052 : BasePool := (.node gPool6p34_pool34Part0048
    gPool6p34_pool34Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0053 : BasePool := (.leaf ⟨((-3071, 6328, -4340), (-3080,
    3265, 6940), (7028, 4196, 1145)), 1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0054 : BasePool := (.leaf ⟨((-6335, 5080, 1540), (3448,
    5761,
    -4820), (-4036, -3052, -6535)), 1, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0055 : BasePool := (.node gPool6p34_pool34Part0053
    gPool6p34_pool34Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0056 : BasePool := (.leaf ⟨((1289, -6952, 4280), (-7400,
    -2825, -2360), (3448, -3464, -6665)), 1, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0057 : BasePool := (.leaf ⟨((4663, -5984, 3280), (-5216,
    -5687, -2960), (4400, -400, -6985)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0058 : BasePool := (.node gPool6p34_pool34Part0056
    gPool6p34_pool34Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0059 : BasePool := (.node gPool6p34_pool34Part0055
    gPool6p34_pool34Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0060 : BasePool := (.node gPool6p34_pool34Part0052
    gPool6p34_pool34Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0061 : BasePool := (.node gPool6p34_pool34Part0045
    gPool6p34_pool34Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0062 : BasePool := (.node gPool6p34_pool34Part0030
    gPool6p34_pool34Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0063 : BasePool := (.leaf ⟨((4673, -5764, -3640), (2236,
    -2873, 7420), (-6440, -5180, -65)), 1, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0064 : BasePool := (.leaf ⟨((7465, -3080, -1760), (3080,
    3593, 6776), (-1760, -6776, 4393)), 1, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0065 : BasePool := (.node gPool6p34_pool34Part0063
    gPool6p34_pool34Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0066 : BasePool := (.leaf ⟨((-2785, -5008, -5956),
    (-3520,
    -4831, 5708), (-6940, 4460, -505)), 1, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0067 : BasePool := (.leaf ⟨((3625, -7424, 232), (7360,
    3625,
    1000), (-1000, -232, 8201)), 1, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0068 : BasePool := (.node gPool6p34_pool34Part0066
    gPool6p34_pool34Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0069 : BasePool := (.node gPool6p34_pool34Part0065
    gPool6p34_pool34Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0070 : BasePool := (.leaf ⟨((-6625, 3536, 3452), (-4640,
    -2465, -6380), (-1700, -7052, 3961)), 1, 6, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0071 : BasePool := (.leaf ⟨((-2815, -7732, 776), (-3020,
    1849, 7468), (-7160, 2260, -3455)), 1, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0072 : BasePool := (.node gPool6p34_pool34Part0070
    gPool6p34_pool34Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0073 : BasePool := (.leaf ⟨((545, -6796, -4672), (-7340,
    1735, -3380), (3760, 4372, -5921)), 1, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0074 : BasePool := (.leaf ⟨((-6185, 3808, -3944), (2720,
    -3031, -7192), (-4760, -6680, 1015)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0075 : BasePool := (.node gPool6p34_pool34Part0073
    gPool6p34_pool34Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0076 : BasePool := (.node gPool6p34_pool34Part0072
    gPool6p34_pool34Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0077 : BasePool := (.node gPool6p34_pool34Part0069
    gPool6p34_pool34Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0078 : BasePool := (.leaf ⟨((-3655, 4292, 6044), (4540,
    -4031, 5608), (5860, 5800, -575)),
    1, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0079 : BasePool := (.leaf ⟨((5215, -4340, 4720), (3860,
    6983, 2156), (-5120, 844, 6433)), 1, 6, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0080 : BasePool := (.node gPool6p34_pool34Part0078
    gPool6p34_pool34Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0081 : BasePool := (.leaf ⟨((3625, 7192, -1856), (7400,
    -3319, 1592), (640, -2360, -7895)), 1, 6,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0082 : BasePool := (.leaf ⟨((545, 5216, -6388), (3760,
    -5855, -4460), (-7340, -2612, -2759)), 1, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0083 : BasePool := (.node gPool6p34_pool34Part0081
    gPool6p34_pool34Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0084 : BasePool := (.node gPool6p34_pool34Part0080
    gPool6p34_pool34Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0085 : BasePool := (.leaf ⟨((2015, 1760, 7820), (4400,
    6497,
    -2596), (-6700, 4796, 647)), 1,
    6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0086 : BasePool := (.leaf ⟨((-3713, -3884, -6280), (7316,
    -2887, -2540), (-1000, -6700, 4735)), 2, 1,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0087 : BasePool := (.node gPool6p34_pool34Part0085
    gPool6p34_pool34Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0088 : BasePool := (.leaf ⟨((7417, -3644, 140), (2044,
    4417,
    6680), (-3020, -5960, 4865)), 2, 1,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0089 : BasePool := (.leaf ⟨((3169, -4508, -6160), (7420,
    3385, 1340), (1792, -6044, 5345)), 2, 1, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0090 : BasePool := (.node gPool6p34_pool34Part0088
    gPool6p34_pool34Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0091 : BasePool := (.node gPool6p34_pool34Part0087
    gPool6p34_pool34Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0092 : BasePool := (.node gPool6p34_pool34Part0084
    gPool6p34_pool34Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0093 : BasePool := (.node gPool6p34_pool34Part0077
    gPool6p34_pool34Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0094 : BasePool := (.leaf ⟨((-6535, 3020, 4060), (2828,
    7679, -1160),
    (-4196, 472, -7105)), 2, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0095 : BasePool := (.leaf ⟨((-7337, 3784, -400), (3016,
    6313, 4400), (2320,
    3760, -6985)), 2, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0096 : BasePool := (.node gPool6p34_pool34Part0094
    gPool6p34_pool34Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0097 : BasePool := (.leaf ⟨((-5825, 5800, 860), (4568,
    5249,
    -4460), (-3676,
    -2668, -6905)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0098 : BasePool := (.leaf ⟨((-3071, -7028, 3080), (-4340,
    -1145, -6940), (6328,
    -4196, -3265)), 2, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0099 : BasePool := (.node gPool6p34_pool34Part0097
    gPool6p34_pool34Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0100 : BasePool := (.node gPool6p34_pool34Part0096
    gPool6p34_pool34Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0101 : BasePool := (.leaf ⟨((-5335, -6280, 640), (-1912,
    809,
    -8000), (6016, -5312, -1975)), 2, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0102 : BasePool := (.leaf ⟨((7895, -640, -2360), (2048,
    6089,
    5200), (1336, -5552, 5975)), 2, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0103 : BasePool := (.node gPool6p34_pool34Part0101
    gPool6p34_pool34Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0104 : BasePool := (.leaf ⟨((-2135, 4720, 6440), (368,
    -6601,
    4960), (7976, 1568, 1495)), 2, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0105 : BasePool := (.leaf ⟨((4871, -6220, 2428), (6572,
    3935, -3104),
    (1180, 3760, 7265)), 2, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0106 : BasePool := (.node gPool6p34_pool34Part0104
    gPool6p34_pool34Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0107 : BasePool := (.node gPool6p34_pool34Part0103
    gPool6p34_pool34Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0108 : BasePool := (.node gPool6p34_pool34Part0100
    gPool6p34_pool34Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0109 : BasePool := (.leaf ⟨((-505, -8140, -1340),
    (-596, 1375, -8128), (8228, -400, -671)), 2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0110 : BasePool := (.leaf ⟨((-3871, -6940, 2272), (-5572,
    1145, -5996), (4720, -4340, -5215)), 2, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0111 : BasePool := (.node gPool6p34_pool34Part0109
    gPool6p34_pool34Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0112 : BasePool := (.leaf ⟨((6623, -1420, -4736),
    (-4780, 185, -6740), (1264, 8140, -673)), 2, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0113 : BasePool := (.leaf ⟨((-3671, -7400, 272), (5272,
    -2825, -5704), (5200, -2360, 5975)), 2, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0114 : BasePool := (.node gPool6p34_pool34Part0112
    gPool6p34_pool34Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0115 : BasePool := (.node gPool6p34_pool34Part0111
    gPool6p34_pool34Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0116 : BasePool := (.leaf ⟨((-3937, 5060,
    -5216), (860, 6215, 5380), (7216, 2020, -3487)), 2, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0117 : BasePool := (.leaf ⟨((-5191, 500, 6412),
    (-812, -8225, -16), (6380, -640, 5215)), 2, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0118 : BasePool := (.node gPool6p34_pool34Part0116
    gPool6p34_pool34Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0119 : BasePool := (.leaf ⟨((-4193, -4100,
    -5824), (1180, 6265, -5260), (7024, -3500, -2593)), 2, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0120 : BasePool := (.leaf ⟨((-4279, -6160,
    3472), (3472, 1705, 7304), (-6160, 5240, 1705)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0121 : BasePool := (.node gPool6p34_pool34Part0119
    gPool6p34_pool34Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0122 : BasePool := (.node gPool6p34_pool34Part0118
    gPool6p34_pool34Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0123 : BasePool := (.node gPool6p34_pool34Part0115
    gPool6p34_pool34Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0124 : BasePool := (.node gPool6p34_pool34Part0108
    gPool6p34_pool34Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0125 : BasePool := (.node gPool6p34_pool34Part0093
    gPool6p34_pool34Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0126 : BasePool := (.node gPool6p34_pool34Part0062
    gPool6p34_pool34Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0127 : BasePool := (.leaf ⟨((5825, -5860, -200), (4124,
    4295, -5732), (4168, 3940, 5951)),
    2, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0128 : BasePool := (.leaf ⟨((-1927, -3220, -7364), (-140,
    7585, -3280), (8036, -640, -1823)), 2, 3,
    4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0129 : BasePool := (.node gPool6p34_pool34Part0127
    gPool6p34_pool34Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0130 : BasePool := (.leaf ⟨((-1799, 5740, -5668), (-332,
    -5855, -5824), (-8060, -1040, 1505)), 2,
    3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0131 : BasePool := (.leaf ⟨((6457, -3620, -3676), (3100,
    -1985, 7400), (-4124, -7160, -193)), 2, 3,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0132 : BasePool := (.node gPool6p34_pool34Part0130
    gPool6p34_pool34Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0133 : BasePool := (.node gPool6p34_pool34Part0129
    gPool6p34_pool34Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0134 : BasePool := (.leaf ⟨((-2887, 7316, -2540), (3884,
    3713, 6280), (6700, 1000,
    -4735)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0135 : BasePool := (.leaf ⟨((-4873, 2264, 6280), (-4136,
    -7127, -640), (5240, -3520,
    5335)), 2, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0136 : BasePool := (.node gPool6p34_pool34Part0134
    gPool6p34_pool34Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0137 : BasePool := (.leaf ⟨((-6017, 5656, -340), (4456,
    4417, -5380), (-3500,
    -4100, -6265)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0138 : BasePool := (.leaf ⟨((385, -6380, 5240), (-812,
    5191,
    6380), (-8216, -812,
    -385)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0139 : BasePool := (.node gPool6p34_pool34Part0137
    gPool6p34_pool34Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0140 : BasePool := (.node gPool6p34_pool34Part0136
    gPool6p34_pool34Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0141 : BasePool := (.node gPool6p34_pool34Part0133
    gPool6p34_pool34Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0142 : BasePool := (.leaf ⟨((4423, -1964, -6700), (6964,
    673,
    4400), (-500, -8000, 2015)), 2, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0143 : BasePool := (.leaf ⟨((-1567, 7556, -2960), (-7844,
    -2183,
    -1420), (-2080, 2540, 7585)), 2, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0144 : BasePool := (.node gPool6p34_pool34Part0142
    gPool6p34_pool34Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0145 : BasePool := (.leaf ⟨((4295, -7060, -140), (-6668,
    -4001, -2800), (2324, 1568, -7775)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0146 : BasePool := (.leaf ⟨((4103, 5996, 3940), (-6796,
    4703,
    -80), (-2300, -3200, 7265)), 2, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0147 : BasePool := (.node gPool6p34_pool34Part0145
    gPool6p34_pool34Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0148 : BasePool := (.node gPool6p34_pool34Part0144
    gPool6p34_pool34Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0149 : BasePool := (.leaf ⟨((4193, -5824, -4100),
    (-7024, -2593, -3500), (1180, 5260, -6265)), 2, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0150 : BasePool := (.leaf ⟨((2209, 7888, 1100),
    (-6880, 2465, -3860), (-4012, 116, 7225)), 2, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0151 : BasePool := (.node gPool6p34_pool34Part0149
    gPool6p34_pool34Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0152 : BasePool := (.leaf ⟨((-1985, -6920,
    -4060), (-7192, -319, 4060), (-3556, 4508, -5945)), 2, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0153 : BasePool := (.leaf ⟨((-1015, 8120,
    -1160), (2488, -809, -7840), (-7816, -1312, -2345)), 2, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0154 : BasePool := (.node gPool6p34_pool34Part0152
    gPool6p34_pool34Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0155 : BasePool := (.node gPool6p34_pool34Part0151
    gPool6p34_pool34Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0156 : BasePool := (.node gPool6p34_pool34Part0148
    gPool6p34_pool34Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0157 : BasePool := (.node gPool6p34_pool34Part0141
    gPool6p34_pool34Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0158 : BasePool := (.leaf ⟨((3881, -1408, -7160), (-3520,
    -7465, -440), (-6392, 3256, -4105)), 2, 4, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0159 : BasePool := (.leaf ⟨((2465, -2668, -7424), (1420,
    7801, -2332), (7760, -580, 2785)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0160 : BasePool := (.node gPool6p34_pool34Part0158
    gPool6p34_pool34Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0161 : BasePool := (.leaf ⟨((7225, -1436, -3748), (3140,
    -2785, 7120), (-2500, -7648, -1889)), 2, 5, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0162 : BasePool := (.leaf ⟨((1025, 6644, -4808), (-8140,
    1415, 220), (1000, 4708, 6719)), 2, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0163 : BasePool := (.node gPool6p34_pool34Part0161
    gPool6p34_pool34Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0164 : BasePool := (.node gPool6p34_pool34Part0160
    gPool6p34_pool34Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0165 : BasePool := (.leaf ⟨((3385, 7540, 20), (3380,
    -1537,
    7384), (6740, -3016, -3713)), 2, 5, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0166 : BasePool := (.leaf ⟨((-6815, 4060, -2320), (-1340,
    2233, 7844), (4480, 6844, -1183)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0167 : BasePool := (.node gPool6p34_pool34Part0165
    gPool6p34_pool34Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0168 : BasePool := (.leaf ⟨((4865, 6668, 424), (-1780,
    1799,
    -7868), (-6440, 4540, 2495)), 2, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0169 : BasePool := (.leaf ⟨((-5335, 5240, 3520), (6280,
    4873, 2264), (-640, 4136, -7127)), 2, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0170 : BasePool := (.node gPool6p34_pool34Part0168
    gPool6p34_pool34Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0171 : BasePool := (.node gPool6p34_pool34Part0167
    gPool6p34_pool34Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0172 : BasePool := (.node gPool6p34_pool34Part0164
    gPool6p34_pool34Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0173 : BasePool := (.leaf ⟨((-1975, -6976, -3968), (7360,
    55, -3760), (3200, -4432, 6199)),
    2, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0174 : BasePool := (.leaf ⟨((-2785, 7580, -1760), (6980,
    1607, -4124), (-3440, -2876, -6943)), 2,
    5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0175 : BasePool := (.node gPool6p34_pool34Part0173
    gPool6p34_pool34Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0176 : BasePool := (.leaf ⟨((-3625, -3616, -6488), (4640,
    4535, -5120), (5800, -5888, 41)),
    2, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0177 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (7420,
    3103, 1904), (-1460, 6496, -4897)), 2, 5,
    17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0178 : BasePool := (.node gPool6p34_pool34Part0176
    gPool6p34_pool34Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0179 : BasePool := (.node gPool6p34_pool34Part0175
    gPool6p34_pool34Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0180 : BasePool := (.leaf ⟨((3625, 7192, 1856), (7400,
    -3319, -1592), (-640, 2360,
    -7895)), 2, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0181 : BasePool := (.leaf ⟨((3385, -20, -7540), (-6740,
    -3713, -3016), (-3380, 7384,
    -1537)), 2, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0182 : BasePool := (.node gPool6p34_pool34Part0180
    gPool6p34_pool34Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0183 : BasePool := (.leaf ⟨((-3935, -7232, -724), (7120,
    -4001, 1268), (-1460, -20,
    8135)), 2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0184 : BasePool := (.leaf ⟨((4255, -6896, 1628), (-4960,
    -4255, -5060), (5060, 1628,
    -6329)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0185 : BasePool := (.node gPool6p34_pool34Part0183
    gPool6p34_pool34Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0186 : BasePool := (.node gPool6p34_pool34Part0182
    gPool6p34_pool34Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0187 : BasePool := (.node gPool6p34_pool34Part0179
    gPool6p34_pool34Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0188 : BasePool := (.node gPool6p34_pool34Part0172
    gPool6p34_pool34Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0189 : BasePool := (.node gPool6p34_pool34Part0157
    gPool6p34_pool34Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0190 : BasePool := (.leaf ⟨((2335, 7708, 1856),
    (-6980, 1081, 4292), (3760, -2780, 6815)), 2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0191 : BasePool := (.leaf ⟨((-6185, 4288, 3416), (-5120,
    -6359, -1288), (1960, -3080, 7415)), 2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0192 : BasePool := (.node gPool6p34_pool34Part0190
    gPool6p34_pool34Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0193 : BasePool := (.leaf ⟨((2465, -7540, 2320),
    (7060, 3193, 2876), (-3520, 1124, 7393)), 2, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0194 : BasePool := (.leaf ⟨((-7225, 2500, 3140), (3748,
    1889, 7120), (1436, 7648, -2785)), 3, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0195 : BasePool := (.node gPool6p34_pool34Part0193
    gPool6p34_pool34Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0196 : BasePool := (.node gPool6p34_pool34Part0192
    gPool6p34_pool34Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0197 : BasePool := (.leaf ⟨((-7735, 2320, 1760),
    (-1552, -7511, 3080), (2464, 2552, 7465)), 3, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0198 : BasePool := (.leaf ⟨((8095, -1540, 640), (-868,
    -6599, -4900), (1424, 4732, -6625)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0199 : BasePool := (.node gPool6p34_pool34Part0197
    gPool6p34_pool34Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0200 : BasePool := (.leaf ⟨((-4927, 3364, 5720),
    (6364, 377, 5260), (1880, 7540, -2815)), 3, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0201 : BasePool := (.leaf ⟨((385, 6380, -5240), (812,
    5191,
    6380), (8216, -812, -385)), 3, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0202 : BasePool := (.node gPool6p34_pool34Part0200
    gPool6p34_pool34Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0203 : BasePool := (.node gPool6p34_pool34Part0199
    gPool6p34_pool34Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0204 : BasePool := (.node gPool6p34_pool34Part0196
    gPool6p34_pool34Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0205 : BasePool := (.leaf ⟨((2873, 5764, 5180),
    (-2236, -4673, 6440), (7420, -3640, -65)), 3, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0206 : BasePool := (.leaf ⟨((-1705, 6160, 5240), (3472,
    -4279, 6160), (7304, 3472, -1705)), 3, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0207 : BasePool := (.node gPool6p34_pool34Part0205
    gPool6p34_pool34Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0208 : BasePool := (.leaf ⟨((5249, 5932, 2360),
    (-6380, 4985, 1660), (-232, -2876, 7745)), 3, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0209 : BasePool := (.leaf ⟨((1183, 7844, 2320), (6844,
    -2233, 4060), (4480, 1340, -6815)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0210 : BasePool := (.node gPool6p34_pool34Part0208
    gPool6p34_pool34Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0211 : BasePool := (.node gPool6p34_pool34Part0207
    gPool6p34_pool34Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0212 : BasePool := (.leaf ⟨((-3455, -6040,
    -4460), (-1688, -4159, 6940), (-7316, 3812, 505)), 3, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0213 : BasePool := (.leaf ⟨((-8033, 1856, 580),
    (1744, 7967, -1340), (-860, -1180, -8135)), 3, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0214 : BasePool := (.node gPool6p34_pool34Part0212
    gPool6p34_pool34Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0215 : BasePool := (.leaf ⟨((-3487, 5884,
    4640), (6884, 4537, -580), (-2960, 3620, -6815)), 3, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0216 : BasePool := (.leaf ⟨((-5575, 6100, 140),
    (-3668, -3199, -6680), (-4876, -4568, 4865)), 3, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0217 : BasePool := (.node gPool6p34_pool34Part0215
    gPool6p34_pool34Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0218 : BasePool := (.node gPool6p34_pool34Part0214
    gPool6p34_pool34Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0219 : BasePool := (.node gPool6p34_pool34Part0211
    gPool6p34_pool34Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0220 : BasePool := (.node gPool6p34_pool34Part0204
    gPool6p34_pool34Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0221 : BasePool := (.leaf ⟨((1927, 8036, -140), (7364,
    -1823, -3280), (-3220, 640, -7585)), 3, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0222 : BasePool := (.leaf ⟨((-3385, 7540, 20), (5524,
    2465,
    5632), (5132, 2320, -6049)), 3, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0223 : BasePool := (.node gPool6p34_pool34Part0221
    gPool6p34_pool34Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0224 : BasePool := (.leaf ⟨((505, 1340, 8140), (-2876,
    -7615, 1432), (7732, -2920, 1)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0225 : BasePool := (.leaf ⟨((-7865,
    2540, -20), (2444, 7585, 2192), (692, 2080, -7969)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0226 : BasePool := (.node gPool6p34_pool34Part0224
    gPool6p34_pool34Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0227 : BasePool := (.node gPool6p34_pool34Part0223
    gPool6p34_pool34Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0228 : BasePool := (.leaf ⟨((-4279, 6160, -3472), (-3472,
    1705, 7304), (6160, 5240, 1705)), 3, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0229 : BasePool := (.leaf ⟨((199,
    5060, 6532), (6532, 3905, -3224), (-5060, 5240, -3905)), 3, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0230 : BasePool := (.node gPool6p34_pool34Part0228
    gPool6p34_pool34Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0231 : BasePool := (.leaf ⟨((1537, -5800, -5684), (5960,
    4735, -3220), (5516, -3500, 5063)), 3, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0232 : BasePool := (.leaf ⟨((-7895, 2360, 640), (-1336,
    -5975, 5552), (2048, 5200, 6089)), 3, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0233 : BasePool := (.node gPool6p34_pool34Part0231
    gPool6p34_pool34Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0234 : BasePool := (.node gPool6p34_pool34Part0230
    gPool6p34_pool34Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0235 : BasePool := (.node gPool6p34_pool34Part0227
    gPool6p34_pool34Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0236 : BasePool := (.leaf ⟨((2297, -6740, 4196), (-1460,
    3935, 7120), (-7804, -2720, -97)), 3, 2,
    20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0237 : BasePool := (.leaf ⟨((6047, -4640, -3196), (3760,
    6815, -2780), (4196, 580, 7097)), 3, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0238 : BasePool := (.node gPool6p34_pool34Part0236
    gPool6p34_pool34Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0239 : BasePool := (.leaf ⟨((-193, -7400, -3676), (7160,
    -1985, 3620), (-4124, -3100, 6457)), 3, 3, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0240 : BasePool := (.leaf ⟨((65, -6440, 5180), (-6104,
    3455,
    4372), (-5572, -3860, -4729)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0241 : BasePool := (.node gPool6p34_pool34Part0239
    gPool6p34_pool34Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0242 : BasePool := (.node gPool6p34_pool34Part0238
    gPool6p34_pool34Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0243 : BasePool := (.leaf ⟨((-3671, 7400, -272), (-5272,
    -2825, -5704), (-5200, -2360, 5975)), 3,
    3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0244 : BasePool := (.leaf ⟨((5033, 5800, 3056), (-5080,
    1015, 6440), (4144, -5800, 4183)), 3, 3, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0245 : BasePool := (.node gPool6p34_pool34Part0243
    gPool6p34_pool34Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0246 : BasePool := (.leaf ⟨((-287, -8260, 16), (5660,
    -185,
    6020), (-6016, 220, 5663)), 3, 3, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0247 : BasePool := (.leaf ⟨((-5417, 4280, -4544), (-5960,
    -5335, 2080), (-1856, 4640, 6583)), 3, 3, 20,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0248 : BasePool := (.node gPool6p34_pool34Part0246
    gPool6p34_pool34Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0249 : BasePool := (.node gPool6p34_pool34Part0245
    gPool6p34_pool34Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0250 : BasePool := (.node gPool6p34_pool34Part0242
    gPool6p34_pool34Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0251 : BasePool := (.node gPool6p34_pool34Part0235
    gPool6p34_pool34Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0252 : BasePool := (.node gPool6p34_pool34Part0220
    gPool6p34_pool34Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0253 : BasePool := (.node gPool6p34_pool34Part0189
    gPool6p34_pool34Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0254 : BasePool := (.node gPool6p34_pool34Part0126
    gPool6p34_pool34Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0255 : BasePool := (.leaf ⟨((1015, 6680, -4760),
    (7192, -3031, -2720), (-3944, -3808, -6185)), 3, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0256 : BasePool := (.leaf ⟨((6199, -4432, -3200),
    (3760, -55, 7360), (-3968, -6976, 1975)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0257 : BasePool := (.node gPool6p34_pool34Part0255
    gPool6p34_pool34Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0258 : BasePool := (.leaf ⟨((5335, -2080, -5960),
    (5408, -2519, 5720), (-3256, -7592, -265)), 3, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0259 : BasePool := (.leaf ⟨((-5887, 3916, 4280),
    (5684, 5113, 3140), (-1160, 5180, -6335)), 3, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0260 : BasePool := (.node gPool6p34_pool34Part0258
    gPool6p34_pool34Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0261 : BasePool := (.node gPool6p34_pool34Part0257
    gPool6p34_pool34Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0262 : BasePool := (.leaf ⟨((65, -8120,
    -1540), (8008, -319, 2020), (-2044, -1508, 7865)), 3, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0263 : BasePool := (.leaf ⟨((4487, -116, -6940),
    (-4916, -5887, -3080), (-4900, 5800, -3265)), 3, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0264 : BasePool := (.node gPool6p34_pool34Part0262
    gPool6p34_pool34Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0265 : BasePool := (.leaf ⟨((5761, -3448,
    -4820), (-5080, -6335, -1540), (-3052, 4036, -6535)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0266 : BasePool := (.leaf ⟨((-5369, 6092,
    1540), (6220, 4865, 2440), (892, 2744, -7745)), 3, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0267 : BasePool := (.node gPool6p34_pool34Part0265
    gPool6p34_pool34Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0268 : BasePool := (.node gPool6p34_pool34Part0264
    gPool6p34_pool34Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0269 : BasePool := (.node gPool6p34_pool34Part0261
    gPool6p34_pool34Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0270 : BasePool := (.leaf ⟨((-6905, 140, 4540), (4172,
    -3071, 6440), (1796, 7672, 2495)), 3, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0271 : BasePool := (.leaf ⟨((1985,
    7780, -1960), (7900, -1543, 1876), (1400, -2324, -7807)), 3, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0272 : BasePool := (.node gPool6p34_pool34Part0270
    gPool6p34_pool34Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0273 : BasePool := (.leaf ⟨((7105, -3364, -2552), (-2140,
    -7175, 3500), (-3640, -2348, -7039)), 3, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0274 : BasePool := (.leaf ⟨((1025, -6644, 4808), (8140,
    1415, 220), (-1000, 4708, 6719)), 3, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0275 : BasePool := (.node gPool6p34_pool34Part0273
    gPool6p34_pool34Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0276 : BasePool := (.node gPool6p34_pool34Part0272
    gPool6p34_pool34Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0277 : BasePool := (.leaf ⟨((4225, 6776, -2132), (-3640,
    -65, -7420), (-6100, 4732, 2951)), 3, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0278 : BasePool := (.leaf ⟨((-4985, 5156, 4108), (5860,
    5825, -200), (-3020, 2792, -7169)), 3, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0279 : BasePool := (.node gPool6p34_pool34Part0277
    gPool6p34_pool34Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0280 : BasePool := (.leaf ⟨((-6815, 4388, -1616), (580,
    -2041, -7988), (-4640, -6700, 1375)), 3, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0281 : BasePool := (.leaf ⟨((-2425, -7868, -724), (7900,
    -2401, -368), (140, -800, 8225)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0282 : BasePool := (.node gPool6p34_pool34Part0280
    gPool6p34_pool34Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0283 : BasePool := (.node gPool6p34_pool34Part0279
    gPool6p34_pool34Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0284 : BasePool := (.node gPool6p34_pool34Part0276
    gPool6p34_pool34Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0285 : BasePool := (.node gPool6p34_pool34Part0269
    gPool6p34_pool34Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0286 : BasePool := (.leaf ⟨((-4985, 6500, -1100), (1660,
    -97, -8096), (-6380, -5104,
    -1247)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0287 : BasePool := (.leaf ⟨((4865, -6092, 2744), (-6220,
    -5369, -892), (2440, -1540,
    -7745)), 3, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0288 : BasePool := (.node gPool6p34_pool34Part0286
    gPool6p34_pool34Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0289 : BasePool := (.leaf ⟨((-5975, -5704, -272), (2360,
    -2825, 7400), (-5200,
    5272, 3671)), 3, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0290 : BasePool := (.leaf ⟨((6985, -400, -4400), (-2320,
    -7337, -3016), (-3760,
    3784, -6313)), 3, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0291 : BasePool := (.node gPool6p34_pool34Part0289
    gPool6p34_pool34Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0292 : BasePool := (.node gPool6p34_pool34Part0288
    gPool6p34_pool34Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0293 : BasePool := (.leaf ⟨((-7585, 2080, 2540), (2960,
    1567,
    7556), (1420, 7844, -2183)), 3, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0294 : BasePool := (.leaf ⟨((-2785, -7580, 1760), (-6980,
    1607,
    -4124), (3440, -2876, -6943)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0295 : BasePool := (.node gPool6p34_pool34Part0293
    gPool6p34_pool34Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0296 : BasePool := (.leaf ⟨((8105, -1616, -88), (1040,
    5545, -6040), (1240, 5912, 5641)), 3, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0297 : BasePool := (.leaf ⟨((-3335, -4060, -6380),
    (-7420,
    3103, 1904), (1460, 6496, -4897)), 3, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0298 : BasePool := (.node gPool6p34_pool34Part0296
    gPool6p34_pool34Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0299 : BasePool := (.node gPool6p34_pool34Part0295
    gPool6p34_pool34Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0300 : BasePool := (.node gPool6p34_pool34Part0292
    gPool6p34_pool34Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0301 : BasePool := (.leaf ⟨((-2815,
    -7640, -1420), (7160, -3137, 2684), (-3020, -316, 7687)), 3, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0302 : BasePool := (.leaf ⟨((-7415,
    2408, -2744), (280, 6569, 5008), (3640, 4400, -5975)), 3, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0303 : BasePool := (.node gPool6p34_pool34Part0301
    gPool6p34_pool34Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0304 : BasePool := (.leaf ⟨((4735,
    3500, 5800), (-3220, -5063, 5684), (5960, -5516, -1537)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0305 : BasePool := (.leaf ⟨((185, -6740,
    -4780), (8140, -673, 1264), (-1420, -4736, 6623)), 3, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0306 : BasePool := (.node gPool6p34_pool34Part0304
    gPool6p34_pool34Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0307 : BasePool := (.node gPool6p34_pool34Part0303
    gPool6p34_pool34Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0308 : BasePool := (.leaf ⟨((-4865, 5684, -3512), (1460,
    -3335, -7420), (-6520, -4988, 959)), 3, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0309 : BasePool := (.leaf ⟨((2015, 7312, 3284), (-2720,
    3809, -6812), (-7540, 580, 3335)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0310 : BasePool := (.node gPool6p34_pool34Part0308
    gPool6p34_pool34Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0311 : BasePool := (.leaf ⟨((2815, -1420, -7640), (3020,
    7687, -316), (7160, -2684, 3137)), 3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0312 : BasePool := (.leaf ⟨((575,
    -8168, 1124), (8200, 449, -932), (860, 1180, 8135)), 3, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0313 : BasePool := (.node gPool6p34_pool34Part0311
    gPool6p34_pool34Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0314 : BasePool := (.node gPool6p34_pool34Part0310
    gPool6p34_pool34Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0315 : BasePool := (.node gPool6p34_pool34Part0307
    gPool6p34_pool34Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0316 : BasePool := (.node gPool6p34_pool34Part0300
    gPool6p34_pool34Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0317 : BasePool := (.node gPool6p34_pool34Part0285
    gPool6p34_pool34Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0318 : BasePool := (.leaf ⟨((-2465, -5356, -5792),
    (-7540,
    -185, 3380), (-2320, 6292, -4831)), 3,
    6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0319 : BasePool := (.leaf ⟨((553, -6496, -5080), (-3104,
    4553, -6160), (7640, 2320, -2135)), 4, 1, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0320 : BasePool := (.node gPool6p34_pool34Part0318
    gPool6p34_pool34Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0321 : BasePool := (.leaf ⟨((7679, -2828, -1160), (-3020,
    -6535, -4060), (472, 4196, -7105)), 4, 1,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0322 : BasePool := (.leaf ⟨((-8135, 20, 1460), (1268,
    -4001,
    7120), (724, 7232, 3935)), 4, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0323 : BasePool := (.node gPool6p34_pool34Part0321
    gPool6p34_pool34Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0324 : BasePool := (.node gPool6p34_pool34Part0320
    gPool6p34_pool34Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0325 : BasePool := (.leaf ⟨((-1289, -8152, 440), (-4120,
    265, -7160), (7048, -1336, -4105)), 4, 1,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0326 : BasePool := (.leaf ⟨((-5057, 1124, 6440), (-476,
    8057, -1780), (-6520, -1460, -4865)), 4, 1, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0327 : BasePool := (.node gPool6p34_pool34Part0325
    gPool6p34_pool34Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0328 : BasePool := (.leaf ⟨((-1823, 8036, -640), (7364,
    1927, 3220), (3280, 140, -7585)), 4, 1, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0329 : BasePool := (.leaf ⟨((-5033, -4144, -5080), (3056,
    4183, -6440), (5800, -5800, -1015)), 4, 1, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0330 : BasePool := (.node gPool6p34_pool34Part0328
    gPool6p34_pool34Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0331 : BasePool := (.node gPool6p34_pool34Part0327
    gPool6p34_pool34Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0332 : BasePool := (.node gPool6p34_pool34Part0324
    gPool6p34_pool34Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0333 : BasePool := (.leaf ⟨((5897, -4904, -3080), (-4504,
    -6647, 1960), (-3640, 280,
    -7415)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0334 : BasePool := (.leaf ⟨((6049, -2668, -4960), (-5620,
    -3335, -5060), (-368, 7076,
    -4255)), 4, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0335 : BasePool := (.node gPool6p34_pool34Part0333
    gPool6p34_pool34Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0336 : BasePool := (.leaf ⟨((-3071, 4172, 6440), (140,
    -6905, 4540), (7672, 1796,
    2495)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0337 : BasePool := (.leaf ⟨((65, -5180, -6440), (5572,
    -4729, 3860), (-6104, -4372,
    3455)), 4, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0338 : BasePool := (.node gPool6p34_pool34Part0336
    gPool6p34_pool34Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0339 : BasePool := (.node gPool6p34_pool34Part0335
    gPool6p34_pool34Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0340 : BasePool := (.leaf ⟨((3455, 4840, 5740), (7192,
    -319,
    -4060),
    (-2156, 6692, -4345)), 4, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0341 : BasePool := (.leaf ⟨((-2689, -6152, -4820), (6280,
    -4735, 2540),
    (-4652, -2836, 6215)), 4, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0342 : BasePool := (.node gPool6p34_pool34Part0340
    gPool6p34_pool34Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0343 : BasePool := (.leaf ⟨((-7175, 140, 4100), (-4084,
    -1025,
    -7112), (388, -8200, 959)), 4, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0344 : BasePool := (.leaf ⟨((-1271, 8120, 872), (-7928,
    -1015, -2104),
    (-1960, -1160, 7945)), 4, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0345 : BasePool := (.node gPool6p34_pool34Part0343
    gPool6p34_pool34Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0346 : BasePool := (.node gPool6p34_pool34Part0342
    gPool6p34_pool34Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0347 : BasePool := (.node gPool6p34_pool34Part0339
    gPool6p34_pool34Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0348 : BasePool := (.node gPool6p34_pool34Part0332
    gPool6p34_pool34Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0349 : BasePool := (.leaf ⟨((6583, -2080,
    4544), (-4640, -5335, 4280), (1856, -5960, -5417)), 4, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0350 : BasePool := (.leaf ⟨((-2593, 4780,
    -6224), (7540, 3335, -580), (2176, -5860, -5407)), 4, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0351 : BasePool := (.node gPool6p34_pool34Part0349
    gPool6p34_pool34Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0352 : BasePool := (.leaf ⟨((4729,
    -4060, -5428), (-1628, -7105, 3896), (-6580, -1160, -4865)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0353 : BasePool := (.leaf ⟨((-503,
    -8200, -904), (5960, 265, -5720), (5704, -1000, 5897)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0354 : BasePool := (.node gPool6p34_pool34Part0352
    gPool6p34_pool34Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0355 : BasePool := (.node gPool6p34_pool34Part0351
    gPool6p34_pool34Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0356 : BasePool := (.leaf ⟨((2873, -5180, 5764), (-7420,
    -65, 3640), (-2236, -6440, -4673)), 4, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0357 : BasePool := (.leaf ⟨((5063, -3500, -5516), (-3220,
    4735, -5960), (5684, 5800, 1537)), 4, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0358 : BasePool := (.node gPool6p34_pool34Part0356
    gPool6p34_pool34Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0359 : BasePool := (.leaf ⟨((-3455, -4840, -5740), (-56,
    6335, -5308), (7508, -2180, -2681)), 4, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0360 : BasePool := (.leaf ⟨((-5887, 5800, -116), (3080,
    3265, 6940), (4916, 4900, -4487)), 4, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0361 : BasePool := (.node gPool6p34_pool34Part0359
    gPool6p34_pool34Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0362 : BasePool := (.node gPool6p34_pool34Part0358
    gPool6p34_pool34Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0363 : BasePool := (.node gPool6p34_pool34Part0355
    gPool6p34_pool34Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0364 : BasePool := (.leaf ⟨((4865, -140, -6680), (4876,
    -5575, 3668), (-4568, -6100,
    -3199)), 4, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0365 : BasePool := (.leaf ⟨((7199, -860, -3968), (1532,
    -6905, 4276), (-3760, -4460,
    -5855)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0366 : BasePool := (.node gPool6p34_pool34Part0364
    gPool6p34_pool34Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0367 : BasePool := (.leaf ⟨((-97, 7120, -4196), (-2720,
    3935, 6740), (7804, 1460,
    2297)), 4, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0368 : BasePool := (.leaf ⟨((-2785, 5860, -5120), (-4796,
    -5575, -3772), (-6128, 1700,
    5279)), 4, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0369 : BasePool := (.node gPool6p34_pool34Part0367
    gPool6p34_pool34Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0370 : BasePool := (.node gPool6p34_pool34Part0366
    gPool6p34_pool34Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0371 : BasePool := (.leaf ⟨((-2759, 4460, -6388), (2612,
    -5855, -5216),
    (-7340, -3760, 545)), 4, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0372 : BasePool := (.leaf ⟨((-3713, 6740, -3016), (20,
    3385,
    7540), (7384,
    3380, -1537)), 4, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0373 : BasePool := (.node gPool6p34_pool34Part0371
    gPool6p34_pool34Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0374 : BasePool := (.leaf ⟨((-2135, 7640, -2320), (-7336,
    -2825, -2552),
    (-3152, 1400, 7511)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0375 : BasePool := (.leaf ⟨((-4567, 6880, -344), (-6880,
    -4535, 640), (344,
    640, 8233)), 4, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0376 : BasePool := (.node gPool6p34_pool34Part0374
    gPool6p34_pool34Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0377 : BasePool := (.node gPool6p34_pool34Part0373
    gPool6p34_pool34Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0378 : BasePool := (.node gPool6p34_pool34Part0370
    gPool6p34_pool34Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0379 : BasePool := (.node gPool6p34_pool34Part0363
    gPool6p34_pool34Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0380 : BasePool := (.node gPool6p34_pool34Part0348
    gPool6p34_pool34Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0381 : BasePool := (.node gPool6p34_pool34Part0317
    gPool6p34_pool34Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0382 : BasePool := (.leaf ⟨((-2233,
    7900, -956), (4060, 1985, 6920), (6844, 1400, -4417)), 4, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0383 : BasePool := (.leaf ⟨((5335, 5960,
    -2080), (-3256, 265, -7592), (-5408, 5720, 2519)), 4, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0384 : BasePool := (.node gPool6p34_pool34Part0382
    gPool6p34_pool34Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0385 : BasePool := (.leaf ⟨((6881,
    -800, -4508), (592, 8225, -556), (4540, 140, 6905)), 4, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0386 : BasePool := (.leaf ⟨((833, 6856,
    4540), (3544, -4417, 6020), (7420, 1340, -3385)), 4, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0387 : BasePool := (.node gPool6p34_pool34Part0385
    gPool6p34_pool34Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0388 : BasePool := (.node gPool6p34_pool34Part0384
    gPool6p34_pool34Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0389 : BasePool := (.leaf ⟨((1975, 8000, -640), (-4288,
    1609, 6880), (6784, -1312, 4535)), 4, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0390 : BasePool := (.leaf ⟨((5473,
    -3364, -5200), (5564, -377, 6100), (-2720, -7540, 2015)), 4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0391 : BasePool := (.node gPool6p34_pool34Part0389
    gPool6p34_pool34Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0392 : BasePool := (.leaf ⟨((71,
    -5828, 5860), (-8060, -1345, -1240), (1828, -5704, -5695)), 4, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0393 : BasePool := (.leaf ⟨((4105,
    7160, 440), (6392, -3881, 3520), (3256, -1408, -7465)), 4, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0394 : BasePool := (.node gPool6p34_pool34Part0392
    gPool6p34_pool34Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0395 : BasePool := (.node gPool6p34_pool34Part0391
    gPool6p34_pool34Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0396 : BasePool := (.node gPool6p34_pool34Part0388
    gPool6p34_pool34Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0397 : BasePool := (.leaf ⟨((-5887, 3316, -4760), (116,
    -6713, -4820), (-5800, -3500, 4735)), 4, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0398 : BasePool := (.leaf ⟨((-4295, -3940, -5860), (5732,
    -5951, -200), (-4124, -4168, 5825)), 4, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0399 : BasePool := (.node gPool6p34_pool34Part0397
    gPool6p34_pool34Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0400 : BasePool := (.leaf ⟨((-1193, -8176, 200), (976,
    -343,
    -8200), (8120, -1160, 1015)), 4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0401 : BasePool := (.leaf ⟨((3847, -3196, -6580), (-3196,
    5953, -4760), (6580, 4760, 1535)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0402 : BasePool := (.node gPool6p34_pool34Part0400
    gPool6p34_pool34Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0403 : BasePool := (.node gPool6p34_pool34Part0399
    gPool6p34_pool34Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0404 : BasePool := (.leaf ⟨((-6815, 3620, 2960), (-4292,
    -6919, -1420), (1856, -2708, 7585)), 4, 4,
    14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0405 : BasePool := (.leaf ⟨((-4087, 3016, 6520), (-584,
    7337, -3760), (-7160, -2320, -3415)), 4, 4, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0406 : BasePool := (.node gPool6p34_pool34Part0404
    gPool6p34_pool34Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0407 : BasePool := (.leaf ⟨((-65, 8120, -1540), (8008,
    -319,
    -2020), (-2044, -1508, -7865)), 4, 4,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0408 : BasePool := (.leaf ⟨((7615, -3196, -328), (3140,
    7225, 2500), (-680, -2428, 7871)), 4, 5, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0409 : BasePool := (.node gPool6p34_pool34Part0407
    gPool6p34_pool34Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0410 : BasePool := (.node gPool6p34_pool34Part0406
    gPool6p34_pool34Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0411 : BasePool := (.node gPool6p34_pool34Part0403
    gPool6p34_pool34Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0412 : BasePool := (.node gPool6p34_pool34Part0396
    gPool6p34_pool34Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0413 : BasePool := (.leaf ⟨((3415, -2440, -7120), (-6920,
    2057, -4024),
    (2960, 7624, -1193)), 4, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0414 : BasePool := (.leaf ⟨((385, 812, 8216), (-6380,
    -5191,
    812), (5240,
    -6380, 385)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0415 : BasePool := (.node gPool6p34_pool34Part0413
    gPool6p34_pool34Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0416 : BasePool := (.leaf ⟨((-3415, -7472, 904), (-7120,
    3529, 2272), (-2440,
    160, -7895)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0417 : BasePool := (.leaf ⟨((4295, -4124, -5732), (5860,
    5825, 200), (3940, -4168,
    5951)), 4, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0418 : BasePool := (.node gPool6p34_pool34Part0416
    gPool6p34_pool34Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0419 : BasePool := (.node gPool6p34_pool34Part0415
    gPool6p34_pool34Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0420 : BasePool := (.leaf ⟨((-265, -7160, 4120), (8200,
    -727, -736), (1000,
    4064, 7127)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0421 : BasePool := (.leaf ⟨((4295, -5564, 4348), (3940,
    -2335, -6880), (5860, 5648,
    1439)), 4, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0422 : BasePool := (.node gPool6p34_pool34Part0420
    gPool6p34_pool34Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0423 : BasePool := (.leaf ⟨((1415, 8140, 220), (6380,
    -1247,
    5104), (5060, -704,
    -6497)), 4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0424 : BasePool := (.leaf ⟨((-5545, -6128, -104), (1040,
    -1079, 8128), (-6040, 5440,
    1495)), 4, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0425 : BasePool := (.node gPool6p34_pool34Part0423
    gPool6p34_pool34Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0426 : BasePool := (.node gPool6p34_pool34Part0422
    gPool6p34_pool34Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0427 : BasePool := (.node gPool6p34_pool34Part0419
    gPool6p34_pool34Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0428 : BasePool := (.leaf ⟨((-5855, 2612, 5216), (4460,
    -2759,
    6388), (3760, 7340, 545)), 4, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0429 : BasePool := (.leaf ⟨((-5215, -5996, 2272), (-4340,
    1145, -6940),
    (4720, -5572, -3871)), 4, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0430 : BasePool := (.node gPool6p34_pool34Part0428
    gPool6p34_pool34Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0431 : BasePool := (.leaf ⟨((2015, -2348, -7664), (-7820,
    -2311,
    -1348), (-1760, 7580, -2785)), 4, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0432 : BasePool := (.leaf ⟨((-5825, 4124, -4168), (5860,
    4295,
    -3940), (200, -5732, -5951)), 4, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0433 : BasePool := (.node gPool6p34_pool34Part0431
    gPool6p34_pool34Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0434 : BasePool := (.node gPool6p34_pool34Part0430
    gPool6p34_pool34Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0435 : BasePool := (.leaf ⟨((3415, 7160, -2320),
    (6520, -4087, -3016), (-3760, -584, -7337)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0436 : BasePool := (.leaf ⟨((6535, -3052, -4036),
    (4820, 5761, 3448), (1540, -5080, 6335)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0437 : BasePool := (.node gPool6p34_pool34Part0435
    gPool6p34_pool34Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0438 : BasePool := (.leaf ⟨((-2015, -6700, 4400),
    (-500, -4423, -6964), (8000, -1964, 673)), 4, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0439 : BasePool := (.leaf ⟨((1345, -3844, -7192),
    (8060, 1735, 580), (1240, -7108, 4031)), 4, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0440 : BasePool := (.node gPool6p34_pool34Part0438
    gPool6p34_pool34Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0441 : BasePool := (.node gPool6p34_pool34Part0437
    gPool6p34_pool34Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0442 : BasePool := (.node gPool6p34_pool34Part0434
    gPool6p34_pool34Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0443 : BasePool := (.node gPool6p34_pool34Part0427
    gPool6p34_pool34Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0444 : BasePool := (.node gPool6p34_pool34Part0412
    gPool6p34_pool34Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0445 : BasePool := (.leaf ⟨((5335, -1144, -6208), (5240,
    5335, 3520), (3520, -6208, 4169)), 4, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0446 : BasePool := (.leaf ⟨((3385, -4540, 6020), (7420,
    833,
    -3544), (1340, 6856, 4417)), 4, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0447 : BasePool := (.node gPool6p34_pool34Part0445
    gPool6p34_pool34Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0448 : BasePool := (.leaf ⟨((1375, 8144, 308), (7360,
    -1375,
    3500), (3500, -308, -7481)), 4, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0449 : BasePool := (.leaf ⟨((-5575,
    -4964, -3548), (5860, -5695, -1240), (-1700, -3352, 7361)), 4, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0450 : BasePool := (.node gPool6p34_pool34Part0448
    gPool6p34_pool34Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0451 : BasePool := (.node gPool6p34_pool34Part0447
    gPool6p34_pool34Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0452 : BasePool := (.leaf ⟨((65, -6104, 5572), (6440,
    -3455,
    -3860), (5180, 4372, 4729)), 4, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0453 : BasePool := (.leaf ⟨((4735, -6700, -1000), (-2540,
    -2887, 7316), (-6280, -3884, -3713)), 4, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0454 : BasePool := (.node gPool6p34_pool34Part0452
    gPool6p34_pool34Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0455 : BasePool := (.leaf ⟨((2015, -1760, -7820), (-4400,
    6497, -2596), (6700, 4796, 647)), 4, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0456 : BasePool := (.leaf ⟨((-2465, 5792, -5356), (2320,
    -4831, -6292), (-7540, -3380, -185)), 4, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0457 : BasePool := (.node gPool6p34_pool34Part0455
    gPool6p34_pool34Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0458 : BasePool := (.node gPool6p34_pool34Part0454
    gPool6p34_pool34Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0459 : BasePool := (.node gPool6p34_pool34Part0451
    gPool6p34_pool34Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0460 : BasePool := (.leaf ⟨((2425, 6404, 4628), (-5860,
    4705, -3440), (-5300, -2272, 5921)), 4, 6,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0461 : BasePool := (.leaf ⟨((-5215, 6304, -1172), (6160,
    5345, 1340), (1780, -28, -8071)), 4, 6, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0462 : BasePool := (.node gPool6p34_pool34Part0460
    gPool6p34_pool34Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0463 : BasePool := (.leaf ⟨((7395, -522, 3654), (-2610,
    -6525, 4350), (2610, -5046, -6003)), 0, 5,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0464 : BasePool := (.leaf ⟨((1827, -7830, 1914), (6786,
    435,
    -4698), (4350, 2610, 6525)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0465 : BasePool := (.node gPool6p34_pool34Part0463
    gPool6p34_pool34Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0466 : BasePool := (.node gPool6p34_pool34Part0462
    gPool6p34_pool34Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0467 : BasePool := (.leaf ⟨((1015, -5800, -5800), (-1160,
    -5887, 5684), (-8120, 116, -1537)), 4, 5,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0468 : BasePool := (.leaf ⟨((841, 7888, -2320), (2320,
    -2465, -7540), (-7888, 116, -2465)), 2, 1, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0469 : BasePool := (.node gPool6p34_pool34Part0467
    gPool6p34_pool34Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0470 : BasePool := (.leaf ⟨((5795, 5662, -1634), (5890,
    -5491, 1862), (190, -2470, -7885)), 4, 5, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0471 : BasePool := (.leaf ⟨((893, -8170, 874), (-6650,
    -1235, -4750), (4826, -190, -6707)), 2, 2, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0472 : BasePool := (.node gPool6p34_pool34Part0470
    gPool6p34_pool34Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0473 : BasePool := (.node gPool6p34_pool34Part0469
    gPool6p34_pool34Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0474 : BasePool := (.node gPool6p34_pool34Part0466
    gPool6p34_pool34Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0475 : BasePool := (.node gPool6p34_pool34Part0459
    gPool6p34_pool34Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0476 : BasePool := (.leaf ⟨((915, -4410, 6930), (8190,
    -45,
    -1110), (630,
    6990, 4365)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0477 : BasePool := (.leaf ⟨((-1985, 4060, 6920), (3620,
    6815, -2960), (-7160, 2320,
    -3415)), 2, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0478 : BasePool := (.node gPool6p34_pool34Part0476
    gPool6p34_pool34Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0479 : BasePool := (.leaf ⟨((4865, 140, -6680), (6580,
    -1535, 4760), (-1160,
    -8120, -1015)), 2, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0480 : BasePool := (.leaf ⟨((-2015, -7540, 2720), (7820,
    -2465, -1040), (1760,
    2320, 7735)), 4, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0481 : BasePool := (.node gPool6p34_pool34Part0479
    gPool6p34_pool34Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0482 : BasePool := (.node gPool6p34_pool34Part0478
    gPool6p34_pool34Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0483 : BasePool := (.leaf ⟨((2335, 6880, -3940), (7840,
    -2615, 80),
    (-1180, -3760, -7265)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0484 : BasePool := (.leaf ⟨((7615, 580, -3160), (1340,
    6815,
    4480), (2920,
    -4640, 6185)), 2, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0485 : BasePool := (.node gPool6p34_pool34Part0483
    gPool6p34_pool34Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0486 : BasePool := (.leaf ⟨((-5085, -2610, 5970), (2082,
    6525, 4626),
    (-6174, 4350, -3357)), 0, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0487 : BasePool := (.leaf ⟨((5085, -6510, -270), (-6462,
    -4995, -1266), (834,
    990, -8163)), 0, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0488 : BasePool := (.node gPool6p34_pool34Part0486
    gPool6p34_pool34Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0489 : BasePool := (.node gPool6p34_pool34Part0485
    gPool6p34_pool34Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0490 : BasePool := (.node gPool6p34_pool34Part0482
    gPool6p34_pool34Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0491 : BasePool := (.leaf ⟨((-3501, -6210, 4182), (-6990,
    4365, 630), (-2682, -3270, -7101)), 0, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0492 : BasePool := (.leaf ⟨((-2205, -6510, -4590), (3906,
    3267,
    -6510), (6942, -3906, 2205)), 0, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0493 : BasePool := (.node gPool6p34_pool34Part0491
    gPool6p34_pool34Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0494 : BasePool := (.leaf ⟨((6525, -1914, 4698), (4950,
    4077,
    -5214), (-1110, 6930, 4365)), 0, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0495 : BasePool := (.leaf ⟨((-4865, 5080, 4340), (-6440,
    -2135,
    -4720), (-1780, -6160, 5215)), 2, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0496 : BasePool := (.node gPool6p34_pool34Part0494
    gPool6p34_pool34Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0497 : BasePool := (.node gPool6p34_pool34Part0493
    gPool6p34_pool34Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0498 : BasePool := (.leaf ⟨((6815, 580, -4640),
    (-1340, -7615, -2920), (-4480, 3160, -6185)), 4, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0499 : BasePool := (.leaf ⟨((-6045, -4410, 3510),
    (-3114, -1677, -7470), (4698, -6786, -435)), 0, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0500 : BasePool := (.node gPool6p34_pool34Part0498
    gPool6p34_pool34Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0501 : BasePool := (.leaf ⟨((-1245, 7290,
    3690), (8154, 1347, 90), (-522, 3654, -7395)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0502 : BasePool := (.leaf ⟨((4509, -3210, -6138),
    (-3690, 5085, -5370), (5862, 5670, 1341)), 0, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0503 : BasePool := (.node gPool6p34_pool34Part0501
    gPool6p34_pool34Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0504 : BasePool := (.node gPool6p34_pool34Part0500
    gPool6p34_pool34Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0505 : BasePool := (.node gPool6p34_pool34Part0497
    gPool6p34_pool34Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0506 : BasePool := (.node gPool6p34_pool34Part0490
    gPool6p34_pool34Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0507 : BasePool := (.node gPool6p34_pool34Part0475
    gPool6p34_pool34Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0508 : BasePool := (.node gPool6p34_pool34Part0444
    gPool6p34_pool34Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0509 : BasePool := (.node gPool6p34_pool34Part0381
    gPool6p34_pool34Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p34_pool34Part0510 : BasePool := (.node gPool6p34_pool34Part0254
    gPool6p34_pool34Part0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool6p34_pool34Part0510

theorem pool34_ok : poolValid 19 29 dirs19 dirs29 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
