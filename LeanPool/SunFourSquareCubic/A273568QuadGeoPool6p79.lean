/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p79 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool79` for the quad geo pool6p79 case. -/
noncomputable abbrev gPool6p79_pool79_part_0000 : BasePool := (.leaf ⟨((-4509, 5862, 3690), (-6138,
    -1341, -5370), (-3210, -5670, 5085)), 0, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0001 : BasePool := (.leaf ⟨((4221, -6990, -1278), (-5310,
    -2115, -5970), (4722, 3870, -5571)), 0, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0002 : BasePool := (.node gPool6p79_pool79_part_0000
    gPool6p79_pool79_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0003 : BasePool := (.leaf ⟨((-1245, -8154, -522),
    (7290, -1347, 3654), (-3690, 90, 7395)), 0, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0004 : BasePool := (.leaf ⟨((4609, 2440, -6412), (-88,
    7745, 2884), (6860, -1540, 4345)), 2, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0005 : BasePool := (.node gPool6p79_pool79_part_0003
    gPool6p79_pool79_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0006 : BasePool := (.node gPool6p79_pool79_part_0002
    gPool6p79_pool79_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0007 : BasePool := (.leaf ⟨((377, -5260, 6364),
    (7540, 2815, 1880), (-3364, 5720, 4927)), 2, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0008 : BasePool := (.leaf ⟨((-5335, -640, 6280), (6016,
    1975, 5312), (-1912, 8000, -809)), 2, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0009 : BasePool := (.node gPool6p79_pool79_part_0007
    gPool6p79_pool79_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0010 : BasePool := (.leaf ⟨((-3233, 3244, -6880),
    (-7244, 967, 3860), (2320, 7540, 2465)), 2, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0011 : BasePool := (.leaf ⟨((3935, 2720, -6740), (-592,
    -7519, -3380), (-7244, 2092, -3385)), 2, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0012 : BasePool := (.node gPool6p79_pool79_part_0010
    gPool6p79_pool79_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0013 : BasePool := (.node gPool6p79_pool79_part_0009
    gPool6p79_pool79_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0014 : BasePool := (.node gPool6p79_pool79_part_0006
    gPool6p79_pool79_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0015 : BasePool := (.leaf ⟨((-3671,
    -272, 7400), (-5200, 5975, -2360), (-5272, -5704, -2825)), 2, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0016 : BasePool := (.leaf ⟨((-1495,
    8096, -728), (-4960, -1495, -6440), (-6440, -728, 5129)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0017 : BasePool := (.node gPool6p79_pool79_part_0015
    gPool6p79_pool79_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0018 : BasePool := (.leaf ⟨((2135, -7336, -3152), (7640,
    2825, -1400), (2320, -2552, 7511)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0019 : BasePool := (.leaf ⟨((4345, -5740, 4060), (7028,
    3679, -2320), (-196, 4672, 6815)), 3, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0020 : BasePool := (.node gPool6p79_pool79_part_0018
    gPool6p79_pool79_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0021 : BasePool := (.node gPool6p79_pool79_part_0017
    gPool6p79_pool79_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0022 : BasePool := (.leaf ⟨((-3167, -5356, 5440), (6644,
    967, 4820), (-3760, 6220, 3935)), 3, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0023 : BasePool := (.leaf ⟨((1799, -6668, -4540), (1780,
    4865, -6440), (7868, 424, 2495)), 3, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0024 : BasePool := (.node gPool6p79_pool79_part_0022
    gPool6p79_pool79_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0025 : BasePool := (.leaf ⟨((511, 140, 8248), (7052,
    -4295,
    -364), (4280, 7060, -385)), 3, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0026 : BasePool := (.leaf ⟨((319,
    6920, -4508), (-7192, -1985, -3556), (-4060, 4060, 5945)), 3, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0027 : BasePool := (.node gPool6p79_pool79_part_0025
    gPool6p79_pool79_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0028 : BasePool := (.node gPool6p79_pool79_part_0024
    gPool6p79_pool79_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0029 : BasePool := (.node gPool6p79_pool79_part_0021
    gPool6p79_pool79_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0030 : BasePool := (.node gPool6p79_pool79_part_0014
    gPool6p79_pool79_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0031 : BasePool := (.leaf ⟨((959, 8200, -388), (-7112,
    1025,
    4084), (4100, -140, 7175)), 3, 2, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0032 : BasePool := (.leaf ⟨((-2815, -7640, -1420),
    (-4904,
    575, 6628), (-6028, 3100, -4729)), 3, 2, 20,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0033 : BasePool := (.node gPool6p79_pool79_part_0031
    gPool6p79_pool79_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0034 : BasePool := (.leaf ⟨((2849, 640, -7732), (1232,
    8095,
    1124), (7660, -1540, 2695)), 3, 3, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0035 : BasePool := (.leaf ⟨((-1079, -8128, -1040), (5440,
    -1495, 6040), (-6128, 104, 5545)), 3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0036 : BasePool := (.node gPool6p79_pool79_part_0034
    gPool6p79_pool79_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0037 : BasePool := (.node gPool6p79_pool79_part_0033
    gPool6p79_pool79_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0038 : BasePool := (.leaf ⟨((-6559, -4688, 1820), (-640,
    3745, 7340), (-4988, 5684, -3335)), 3, 4,
    3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0039 : BasePool := (.leaf ⟨((5879, 3928, 4280), (5800,
    -3625, -4640), (-328, 6304, -5335)), 3, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0040 : BasePool := (.node gPool6p79_pool79_part_0038
    gPool6p79_pool79_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0041 : BasePool := (.leaf ⟨((1495, 728, -8096), (-6440,
    5129, -728), (4960, 6440, 1495)), 3, 5, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0042 : BasePool := (.leaf ⟨((-3335, 7076, 2668), (-5860,
    -575, -5800), (-4780, -4232, 5249)), 3, 5, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0043 : BasePool := (.node gPool6p79_pool79_part_0041
    gPool6p79_pool79_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0044 : BasePool := (.node gPool6p79_pool79_part_0040
    gPool6p79_pool79_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0045 : BasePool := (.node gPool6p79_pool79_part_0037
    gPool6p79_pool79_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0046 : BasePool := (.leaf ⟨((-4865, -4876, -4568), (140,
    5575, -6100), (6680, -3668,
    -3199)), 3, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0047 : BasePool := (.leaf ⟨((5545, 2792, -5456), (4840,
    2519, 6208), (3760, -7360, 55)),
    3, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0048 : BasePool := (.node gPool6p79_pool79_part_0046
    gPool6p79_pool79_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0049 : BasePool := (.leaf ⟨((-5345, -28, 6304), (-1340,
    -8071, -1172), (6160, -1780,
    5215)), 3, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0050 : BasePool := (.leaf ⟨((-6215, -1420, 5260), (-4820,
    5153, -4304), (-2540, -6304,
    -4703)), 3, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0051 : BasePool := (.node gPool6p79_pool79_part_0049
    gPool6p79_pool79_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0052 : BasePool := (.node gPool6p79_pool79_part_0048
    gPool6p79_pool79_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0053 : BasePool := (.leaf ⟨((-193, 3676, -7400), (4124,
    6457, 3100),
    (7160, -3620, -1985)), 4, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0054 : BasePool := (.leaf ⟨((-841, 7312, 3760), (2320,
    -3415, 7160), (7888,
    1784, -1705)), 4, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0055 : BasePool := (.node gPool6p79_pool79_part_0053
    gPool6p79_pool79_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0056 : BasePool := (.leaf ⟨((-7097, -3196, 2780), (-4196,
    6047, -3760),
    (-580, -4640, -6815)), 4, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0057 : BasePool := (.leaf ⟨((1271, -8072, 1240), (-7160,
    -1705, -3760),
    (3928, -496, -7255)), 4, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0058 : BasePool := (.node gPool6p79_pool79_part_0056
    gPool6p79_pool79_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0059 : BasePool := (.node gPool6p79_pool79_part_0055
    gPool6p79_pool79_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0060 : BasePool := (.node gPool6p79_pool79_part_0052
    gPool6p79_pool79_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0061 : BasePool := (.node gPool6p79_pool79_part_0045
    gPool6p79_pool79_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0062 : BasePool := (.node gPool6p79_pool79_part_0030
    gPool6p79_pool79_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0063 : BasePool := (.leaf ⟨((2209,
    1100, -7888), (-4012, 7225, -116), (6880, 3860, 2465)), 4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0064 : BasePool := (.leaf ⟨((-3455, 7160,
    -2260), (776, 2815, 7732), (7468, 3020, -1849)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0065 : BasePool := (.node gPool6p79_pool79_part_0063
    gPool6p79_pool79_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0066 : BasePool := (.leaf ⟨((-8071, -1340,
    -1172), (-28, -5345, 6304), (-1780, 6160, 5215)), 4, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0067 : BasePool := (.leaf ⟨((505, -6940, 4460),
    (-3812, -4159, -6040), (7316, -1688, -3455)), 4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0068 : BasePool := (.node gPool6p79_pool79_part_0066
    gPool6p79_pool79_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0069 : BasePool := (.node gPool6p79_pool79_part_0065
    gPool6p79_pool79_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0070 : BasePool := (.leaf ⟨((-2615,
    -6880, -3760), (-4768, -1751, 6520), (-6224, 4232, -3415)), 4, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0071 : BasePool := (.leaf ⟨((1735,
    -6796, -4372), (7340, -545, 3760), (-3380, -4672, 5921)), 4, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0072 : BasePool := (.node gPool6p79_pool79_part_0070
    gPool6p79_pool79_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0073 : BasePool := (.leaf ⟨((-7895, -1336, 2048), (-2360,
    5975, -5200), (-640, -5552, -6089)), 4, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0074 : BasePool := (.leaf ⟨((-2135, -7504, -2728), (7760,
    -2615, 1120), (-1880, -2272, 7721)), 4, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0075 : BasePool := (.node gPool6p79_pool79_part_0073
    gPool6p79_pool79_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0076 : BasePool := (.node gPool6p79_pool79_part_0072
    gPool6p79_pool79_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0077 : BasePool := (.node gPool6p79_pool79_part_0069
    gPool6p79_pool79_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0078 : BasePool := (.leaf ⟨((5975, 5704, -272), (-2360,
    2825, 7400), (5200, -5272, 3671)), 4, 6,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0079 : BasePool := (.leaf ⟨((-5047, 800, 6496), (-1760,
    7735, -2320), (-6304, -2800, -4553)), 2, 3, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0080 : BasePool := (.node gPool6p79_pool79_part_0078
    gPool6p79_pool79_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0081 : BasePool := (.leaf ⟨((1799, 6668, 4540), (-1780,
    4865, -6440), (-7868, 424, 2495)), 2, 4, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0082 : BasePool := (.leaf ⟨((-3335, -2668, -7076),
    (-4780,
    -5249, 4232), (-5860, 5800, 575)), 3, 6, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0083 : BasePool := (.node gPool6p79_pool79_part_0081
    gPool6p79_pool79_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0084 : BasePool := (.node gPool6p79_pool79_part_0080
    gPool6p79_pool79_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0085 : BasePool := (.leaf ⟨((-809, -6280, 5312), (1912,
    -5335, -6016), (8000, 640, 1975)), 4,
    3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0086 : BasePool := (.leaf ⟨((-1567, 2080, -7844), (2960,
    7585, 1420), (7556, -2540, -2183)), 4, 3, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0087 : BasePool := (.node gPool6p79_pool79_part_0085
    gPool6p79_pool79_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0088 : BasePool := (.leaf ⟨((-1543, 2324, 7780), (-1876,
    -7807, 1960), (7900, -1400, 1985)), 2, 4,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0089 : BasePool := (.leaf ⟨((2785, 160, -7780), (-1616,
    8095, -412), (7612, 1660, 2759)), 2, 3, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0090 : BasePool := (.node gPool6p79_pool79_part_0088
    gPool6p79_pool79_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0091 : BasePool := (.node gPool6p79_pool79_part_0087
    gPool6p79_pool79_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0092 : BasePool := (.node gPool6p79_pool79_part_0084
    gPool6p79_pool79_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0093 : BasePool := (.node gPool6p79_pool79_part_0077
    gPool6p79_pool79_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0094 : BasePool := (.leaf ⟨((-1823, 2500, 7664), (5860,
    -4985, 3020), (5536,
    6100, -673)), 2, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0095 : BasePool := (.leaf ⟨((-4039, 3220, 6452), (-6548,
    -4735, -1736), (3020,
    -5960, 4865)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0096 : BasePool := (.node gPool6p79_pool79_part_0094
    gPool6p79_pool79_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0097 : BasePool := (.leaf ⟨((-6433, -2156, -4720), (-844,
    -6983, 4340),
    (-5120, 3860, 5215)), 3, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0098 : BasePool := (.leaf ⟨((1345, -3844, 7192), (8060,
    1735, -580), (-1240,
    7108, 4031)), 3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0099 : BasePool := (.node gPool6p79_pool79_part_0097
    gPool6p79_pool79_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0100 : BasePool := (.node gPool6p79_pool79_part_0096
    gPool6p79_pool79_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0101 : BasePool := (.leaf ⟨((-5545, -1040, 6040), (1616,
    -8105, 88),
    (5912, 1240, 5641)), 4, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0102 : BasePool := (.leaf ⟨((7895, -2360, 640), (-1336,
    -5975, -5552), (2048,
    5200, -6089)), 4, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0103 : BasePool := (.node gPool6p79_pool79_part_0101
    gPool6p79_pool79_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0104 : BasePool := (.leaf ⟨((2973, 630, 7686), (-7686,
    915,
    2898), (-630,
    -8190, 915)), 0, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0105 : BasePool := (.leaf ⟨((-1849, -3020, 7468), (-7732,
    2815, -776), (-2260, -7160,
    -3455)), 4, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0106 : BasePool := (.node gPool6p79_pool79_part_0104
    gPool6p79_pool79_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0107 : BasePool := (.node gPool6p79_pool79_part_0103
    gPool6p79_pool79_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0108 : BasePool := (.node gPool6p79_pool79_part_0100
    gPool6p79_pool79_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0109 : BasePool := (.leaf ⟨((6905, 4340, -1340), (-4084,
    4865,
    -5288), (-1988, 5080, 6209)), 2, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0110 : BasePool := (.leaf ⟨((-2057, 6376, -4840), (-7976,
    -2057,
    680), (-680, 4840, 6665)), 2, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0111 : BasePool := (.node gPool6p79_pool79_part_0109
    gPool6p79_pool79_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0112 : BasePool := (.leaf ⟨((4735, 916, -6712), (-6740,
    -185,
    -4780), (-680, 8212, 641)), 2, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0113 : BasePool := (.leaf ⟨((-5215, 6380, 640), (-1780,
    -2233, 7756),
    (6160, 4756, 2783)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0114 : BasePool := (.node gPool6p79_pool79_part_0112
    gPool6p79_pool79_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0115 : BasePool := (.node gPool6p79_pool79_part_0111
    gPool6p79_pool79_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0116 : BasePool := (.leaf ⟨((-3961, -1700, -7052), (3452,
    6625, -3536), (6380, -4640, -2465)), 4, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0117 : BasePool := (.leaf ⟨((-1505, -5824, 5668), (-1040,
    5855, 5740), (-8060, 332, -1799)), 3, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0118 : BasePool := (.node gPool6p79_pool79_part_0116
    gPool6p79_pool79_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0119 : BasePool := (.leaf ⟨((1975, -4288, 6784), (8000,
    1609, -1312), (-640, 6880, 4535)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0120 : BasePool := (.leaf ⟨((599, -3632, 7400), (-8240,
    -55,
    640), (-232, -7424, -3625)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0121 : BasePool := (.node gPool6p79_pool79_part_0119
    gPool6p79_pool79_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0122 : BasePool := (.node gPool6p79_pool79_part_0118
    gPool6p79_pool79_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0123 : BasePool := (.node gPool6p79_pool79_part_0115
    gPool6p79_pool79_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0124 : BasePool := (.node gPool6p79_pool79_part_0108
    gPool6p79_pool79_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0125 : BasePool := (.node gPool6p79_pool79_part_0093
    gPool6p79_pool79_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0126 : BasePool := (.node gPool6p79_pool79_part_0062
    gPool6p79_pool79_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0127 : BasePool := (.leaf ⟨((-3319, -2360, 7192), (1592,
    -7895, -1856), (7400, 640, 3625)), 4, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0128 : BasePool := (.leaf ⟨((3655, -4540, 5860), (4292,
    -4031, -5800), (6044, 5608, 575)), 3, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0129 : BasePool := (.node gPool6p79_pool79_part_0127
    gPool6p79_pool79_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0130 : BasePool := (.leaf ⟨((-1823, -5860, -5536), (2500,
    4985, -6100), (7664, -3020, 673)), 4, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0131 : BasePool := (.leaf ⟨((967, -5356, -6220), (6644,
    -3167, 3760), (-4820, -5440, 3935)), 4, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0132 : BasePool := (.node gPool6p79_pool79_part_0130
    gPool6p79_pool79_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0133 : BasePool := (.node gPool6p79_pool79_part_0129
    gPool6p79_pool79_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0134 : BasePool := (.leaf ⟨((7155, -4122, -354), (3210,
    5085, 5670), (-2610, -5046, 6003)), 0, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0135 : BasePool := (.leaf ⟨((3625, 4640, 5800), (5216,
    -6185, 1688), (5288, 2920, -5641)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0136 : BasePool := (.node gPool6p79_pool79_part_0134
    gPool6p79_pool79_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0137 : BasePool := (.leaf ⟨((-5663, 6020, 16), (-220,
    -185,
    -8260), (-6016, -5660, 287)), 3, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0138 : BasePool := (.leaf ⟨((-5879, 4280, 3928), (-328,
    5335, -6304), (-5800, -4640, -3625)), 3, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0139 : BasePool := (.node gPool6p79_pool79_part_0137
    gPool6p79_pool79_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0140 : BasePool := (.node gPool6p79_pool79_part_0136
    gPool6p79_pool79_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0141 : BasePool := (.node gPool6p79_pool79_part_0133
    gPool6p79_pool79_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0142 : BasePool := (.leaf ⟨((2519, -5720, 5408), (7592,
    265,
    -3256), (2080, 5960, 5335)), 3, 3, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0143 : BasePool := (.leaf ⟨((3265, 7400, -1700), (-440,
    -1663, -8084), (-7580, 3284, -263)), 3, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0144 : BasePool := (.node gPool6p79_pool79_part_0142
    gPool6p79_pool79_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0145 : BasePool := (.leaf ⟨((5945, -5684, 812), (5740,
    5855,
    -1040), (140, 1312, 8159)), 3, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0146 : BasePool := (.leaf ⟨((7367, -3140, 2044), (1180,
    -2335, -7840), (3556, 7280, -1633)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0147 : BasePool := (.node gPool6p79_pool79_part_0145
    gPool6p79_pool79_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0148 : BasePool := (.node gPool6p79_pool79_part_0144
    gPool6p79_pool79_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0149 : BasePool := (.leaf ⟨((3335, -6812, -3284), (-580,
    -3809, 7312), (-7540, -2720, -2015)), 4,
    6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0150 : BasePool := (.leaf ⟨((-2815, 6028, -4904), (-1420,
    4729, 6628), (7640, 3100, -575)), 4, 6, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0151 : BasePool := (.node gPool6p79_pool79_part_0149
    gPool6p79_pool79_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0152 : BasePool := (.leaf ⟨((-1351, 1180, -8068), (-7868,
    -2335, 976), (-2140, 7840, 1505)), 3, 2,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0153 : BasePool := (.leaf ⟨((2681, 4900, -6092), (2692,
    -6625, -4144), (-7340, -640, -3745)), 4, 2, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0154 : BasePool := (.node gPool6p79_pool79_part_0152
    gPool6p79_pool79_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0155 : BasePool := (.node gPool6p79_pool79_part_0151
    gPool6p79_pool79_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0156 : BasePool := (.node gPool6p79_pool79_part_0148
    gPool6p79_pool79_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0157 : BasePool := (.node gPool6p79_pool79_part_0141
    gPool6p79_pool79_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0158 : BasePool := (.leaf ⟨((265, 8200, -1000), (-7160,
    727,
    4064), (4120,
    736, 7127)), 2, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0159 : BasePool := (.leaf ⟨((-6045, 4698, -3114), (3510,
    -435, -7470), (-4410, -6786,
    -1677)), 0, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0160 : BasePool := (.node gPool6p79_pool79_part_0158
    gPool6p79_pool79_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0161 : BasePool := (.leaf ⟨((-4673, -6440, -2236),
    (-3640,
    65, 7420), (-5764,
    5180, -2873)), 2, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0162 : BasePool := (.leaf ⟨((2615, 4640, -6320), (-5536,
    -3625, -4952), (-5552, 5800,
    1961)), 2, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0163 : BasePool := (.node gPool6p79_pool79_part_0161
    gPool6p79_pool79_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0164 : BasePool := (.node gPool6p79_pool79_part_0160
    gPool6p79_pool79_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0165 : BasePool := (.leaf ⟨((3655, 5860, -4540), (-6044,
    -575, -5608),
    (-4292, 5800, 4031)), 2, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0166 : BasePool := (.leaf ⟨((-553, 3104, -7640), (-6496,
    4553, 2320), (5080,
    6160, 2135)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0167 : BasePool := (.node gPool6p79_pool79_part_0165
    gPool6p79_pool79_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0168 : BasePool := (.leaf ⟨((-6623, 1264, -4780), (-4736,
    673, 6740), (1420,
    8140, 185)), 2, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0169 : BasePool := (.leaf ⟨((1985, 3620, -7160), (-7972,
    1721, -1340), (904, 7228,
    3905)), 2, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0170 : BasePool := (.node gPool6p79_pool79_part_0168
    gPool6p79_pool79_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0171 : BasePool := (.node gPool6p79_pool79_part_0167
    gPool6p79_pool79_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0172 : BasePool := (.node gPool6p79_pool79_part_0164
    gPool6p79_pool79_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0173 : BasePool := (.leaf ⟨((6905, -3364, 3052), (1340,
    6815,
    4480), (-4340, -3248, 6239)), 2, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0174 : BasePool := (.leaf ⟨((479, -3500, 7472), (2572,
    7175,
    3196),
    (-7840, 2140, 1505)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0175 : BasePool := (.node gPool6p79_pool79_part_0173
    gPool6p79_pool79_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0176 : BasePool := (.leaf ⟨((7801, -2260, -1532), (2668,
    7295, 2824),
    (580, -3160, 7615)), 3, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0177 : BasePool := (.leaf ⟨((-2233, -1340, 7844), (4060,
    6815, 2320), (-6844,
    4480, -1183)), 3, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0178 : BasePool := (.node gPool6p79_pool79_part_0176
    gPool6p79_pool79_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0179 : BasePool := (.node gPool6p79_pool79_part_0175
    gPool6p79_pool79_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0180 : BasePool := (.leaf ⟨((4039, 6548, -3020), (3220,
    -4735,
    -5960), (-6452, 1736, -4865)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0181 : BasePool := (.leaf ⟨((-8095, 868, 1424), (-1540,
    -6599,
    -4732), (640, -4900, 6625)), 3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0182 : BasePool := (.node gPool6p79_pool79_part_0180
    gPool6p79_pool79_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0183 : BasePool := (.leaf ⟨((7615, -2824, -1532), (3160,
    7295,
    2260), (580, -2668, 7801)), 3, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0184 : BasePool := (.leaf ⟨((3335, -7532, -676), (6380,
    3199, -4168),
    (4060, 1160, 7105)), 3, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0185 : BasePool := (.node gPool6p79_pool79_part_0183
    gPool6p79_pool79_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0186 : BasePool := (.node gPool6p79_pool79_part_0182
    gPool6p79_pool79_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0187 : BasePool := (.node gPool6p79_pool79_part_0179
    gPool6p79_pool79_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0188 : BasePool := (.node gPool6p79_pool79_part_0172
    gPool6p79_pool79_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0189 : BasePool := (.node gPool6p79_pool79_part_0157
    gPool6p79_pool79_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0190 : BasePool := (.leaf ⟨((7415,
    -3416, -1288), (-1960, -6185, 5120), (-3080, -4288, -6359)), 3, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0191 : BasePool := (.leaf ⟨((5945,
    -812, 5684), (5740, 641, -5912), (140, 8200, 1025)), 3, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0192 : BasePool := (.node gPool6p79_pool79_part_0190
    gPool6p79_pool79_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0193 : BasePool := (.leaf ⟨((6625,
    -4732, -1424), (4900, 6599, 868), (640, -1540, 8095)), 3, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0194 : BasePool := (.leaf ⟨((-1015, -8120,
    1160), (200, -1193, -8176), (8200, -976, 343)), 3, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0195 : BasePool := (.node gPool6p79_pool79_part_0193
    gPool6p79_pool79_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0196 : BasePool := (.node gPool6p79_pool79_part_0192
    gPool6p79_pool79_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0197 : BasePool := (.leaf ⟨((1927,
    140, 8036), (3220, -7585, -640), (7364, 3280, -1823)), 4, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0198 : BasePool := (.leaf ⟨((-3713, -6280,
    3884), (1000, -4735, -6700), (7316, -2540, 2887)), 4, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0199 : BasePool := (.node gPool6p79_pool79_part_0197
    gPool6p79_pool79_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0200 : BasePool := (.leaf ⟨((-505,
    -4460, 6940), (-7316, 3455, 1688), (-3812, -6040, -4159)), 4, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0201 : BasePool := (.leaf ⟨((6215, -860,
    5380), (-3356, 5825, 4808), (-4292, -5800, 4031)), 4, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0202 : BasePool := (.node gPool6p79_pool79_part_0200
    gPool6p79_pool79_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0203 : BasePool := (.node gPool6p79_pool79_part_0199
    gPool6p79_pool79_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0204 : BasePool := (.node gPool6p79_pool79_part_0196
    gPool6p79_pool79_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0205 : BasePool := (.leaf ⟨((-3335, 5060, -5620), (7076,
    4255, -368), (2668, -4960, -6049)), 4, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0206 : BasePool := (.leaf ⟨((-6985, 3280, -2960), (-848,
    4439, 6920), (4336, 6152, -3415)), 4, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0207 : BasePool := (.node gPool6p79_pool79_part_0205
    gPool6p79_pool79_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0208 : BasePool := (.leaf ⟨((1985, 7192, 3556), (-6920,
    -319, 4508), (4060, -4060, 5945)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0209 : BasePool := (.leaf ⟨((-3385, -5132, 5524), (-20,
    -6049, -5632), (7540, -2320, 2465)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0210 : BasePool := (.node gPool6p79_pool79_part_0208
    gPool6p79_pool79_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0211 : BasePool := (.node gPool6p79_pool79_part_0207
    gPool6p79_pool79_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0212 : BasePool := (.leaf ⟨((2815, 4904, -6028), (7640,
    -575, 3100), (1420, -6628, -4729)), 4, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0213 : BasePool := (.leaf ⟨((5855, -5684, 1312), (5740,
    5945, 140), (-1040, 812, 8159)), 4, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0214 : BasePool := (.node gPool6p79_pool79_part_0212
    gPool6p79_pool79_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0215 : BasePool := (.leaf ⟨((-4865, 1160, -6580), (-4120,
    5887, 4084), (5260, 5684, -2887)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0216 : BasePool := (.leaf ⟨((-7865, 1508, -2044), (2020,
    -319, -8008), (-1540, -8120, -65)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0217 : BasePool := (.node gPool6p79_pool79_part_0215
    gPool6p79_pool79_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0218 : BasePool := (.node gPool6p79_pool79_part_0214
    gPool6p79_pool79_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0219 : BasePool := (.node gPool6p79_pool79_part_0211
    gPool6p79_pool79_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0220 : BasePool := (.node gPool6p79_pool79_part_0204
    gPool6p79_pool79_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0221 : BasePool := (.leaf ⟨((-1145, 8140, 860), (-7636,
    -1375, 2848), (2948, -400, 7711)),
    2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0222 : BasePool := (.leaf ⟨((-4295, 5860, -3940), (4348,
    -1439, -6880), (-5564, -5648, -2335)), 2,
    4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0223 : BasePool := (.node gPool6p79_pool79_part_0221
    gPool6p79_pool79_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0224 : BasePool := (.leaf ⟨((-1015, -4760, 6680), (3944,
    -6185, -3808), (7192, 2720, 3031)),
    3, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0225 : BasePool := (.leaf ⟨((7423, -2920, 2164), (-2360,
    -7615, -2180), (2764, 1340, -7673)), 3, 2,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0226 : BasePool := (.node gPool6p79_pool79_part_0224
    gPool6p79_pool79_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0227 : BasePool := (.node gPool6p79_pool79_part_0223
    gPool6p79_pool79_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0228 : BasePool := (.leaf ⟨((1495, -5440, -6040), (-2176,
    -6185, 5032), (-7832, 680,
    -2551)), 4, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0229 : BasePool := (.leaf ⟨((-7105, 3640, 2140), (-3944,
    -4225, -5908), (-1508, -6100,
    5369)), 4, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0230 : BasePool := (.node gPool6p79_pool79_part_0228
    gPool6p79_pool79_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0231 : BasePool := (.leaf ⟨((1345, 5828, -5704), (8060,
    -71,
    1828), (1240, -5860,
    -5695)), 4, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0232 : BasePool := (.leaf ⟨((-1735, 3844, 7108), (8060,
    1345, 1240), (-580, 7192, -4031)),
    4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0233 : BasePool := (.node gPool6p79_pool79_part_0231
    gPool6p79_pool79_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0234 : BasePool := (.node gPool6p79_pool79_part_0230
    gPool6p79_pool79_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0235 : BasePool := (.node gPool6p79_pool79_part_0227
    gPool6p79_pool79_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0236 : BasePool := (.leaf ⟨((7965, 1098, -1914), (-1590,
    -2115, -7830),
    (-1530, 7914, -1827)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0237 : BasePool := (.leaf ⟨((-1505, 8060, -1040), (-4004,
    185, 7228), (7072,
    1820, 3871)), 3, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0238 : BasePool := (.node gPool6p79_pool79_part_0236
    gPool6p79_pool79_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0239 : BasePool := (.leaf ⟨((2465, -3860, -6880), (116,
    7225, -4012), (7888,
    1100, 2209)), 3, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0240 : BasePool := (.leaf ⟨((2015, 6700, -4400), (6100,
    -4225, -3640), (-5200,
    -2360, -5975)), 4, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0241 : BasePool := (.node gPool6p79_pool79_part_0239
    gPool6p79_pool79_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0242 : BasePool := (.node gPool6p79_pool79_part_0238
    gPool6p79_pool79_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0243 : BasePool := (.leaf ⟨((3885, -5670, 4590), (5670,
    5619,
    2142), (-4590, 2142, 6531)), 0, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0244 : BasePool := (.leaf ⟨((4865, 5260, 4120), (-6580,
    2887, 4084),
    (1160, -5684, 5887)), 4, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0245 : BasePool := (.node gPool6p79_pool79_part_0243
    gPool6p79_pool79_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0246 : BasePool := (.leaf ⟨((-7711, 2848, 860), (-400,
    1375,
    -8140),
    (-2948, -7636, -1145)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0247 : BasePool := (.leaf ⟨((-3745, 5684, -4688), (-7340,
    -3335, 1820),
    (-640, 4988, 6559)), 2, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0248 : BasePool := (.node gPool6p79_pool79_part_0246
    gPool6p79_pool79_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0249 : BasePool := (.node gPool6p79_pool79_part_0245
    gPool6p79_pool79_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0250 : BasePool := (.node gPool6p79_pool79_part_0242
    gPool6p79_pool79_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0251 : BasePool := (.node gPool6p79_pool79_part_0235
    gPool6p79_pool79_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0252 : BasePool := (.node gPool6p79_pool79_part_0220
    gPool6p79_pool79_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0253 : BasePool := (.node gPool6p79_pool79_part_0189
    gPool6p79_pool79_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0254 : BasePool := (.node gPool6p79_pool79_part_0126
    gPool6p79_pool79_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0255 : BasePool := (.leaf ⟨((-1079, -1040, -8128), (6128,
    -5545, -104), (-5440, -6040, 1495)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0256 : BasePool := (.leaf ⟨((4609, 88, 6860), (2440,
    -7745,
    -1540), (6412, 2884, -4345)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0257 : BasePool := (.node gPool6p79_pool79_part_0255
    gPool6p79_pool79_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0258 : BasePool := (.leaf ⟨((5335, 4640, -4280), (-2080,
    6583, 4544), (5960, -1856, 5417)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0259 : BasePool := (.leaf ⟨((-1607, 2876, 7580), (-4124,
    -6943, 1760), (6980, -3440, 2785)), 4, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0260 : BasePool := (.node gPool6p79_pool79_part_0258
    gPool6p79_pool79_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0261 : BasePool := (.node gPool6p79_pool79_part_0257
    gPool6p79_pool79_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0262 : BasePool := (.leaf ⟨((4255, 368, 7076), (4960,
    -6049,
    -2668), (5060, 5620, -3335)), 4, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0263 : BasePool := (.leaf ⟨((-5879, -4280, -3928), (328,
    5335, -6304), (5800, -4640, -3625)), 2, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0264 : BasePool := (.node gPool6p79_pool79_part_0262
    gPool6p79_pool79_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0265 : BasePool := (.leaf ⟨((8033, 580, 1856), (-860,
    8135,
    1180), (-1744, -1340, 7967)), 3, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0266 : BasePool := (.leaf ⟨((5503, 4780, 3896), (-6100,
    4985, 2500), (-904, -4540, 6847)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0267 : BasePool := (.node gPool6p79_pool79_part_0265
    gPool6p79_pool79_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0268 : BasePool := (.node gPool6p79_pool79_part_0264
    gPool6p79_pool79_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0269 : BasePool := (.node gPool6p79_pool79_part_0261
    gPool6p79_pool79_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0270 : BasePool := (.leaf ⟨((4439, -3280, -6152), (-848,
    6985, -4336), (6920, 2960, 3415)),
    2, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0271 : BasePool := (.leaf ⟨((-4025, 3860, -6100), (7084,
    3455, -2488), (1388, -6440, -4991)), 4, 2,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0272 : BasePool := (.node gPool6p79_pool79_part_0270
    gPool6p79_pool79_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0273 : BasePool := (.leaf ⟨((-5447, 500, -6196), (6100,
    2015, -5200), (1196, -8000, -1697)), 4, 2,
    2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0274 : BasePool := (.leaf ⟨((-5887, 5800, -116), (-4760,
    -4735, 4820), (3316, 3500, 6713)), 4, 2, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0275 : BasePool := (.node gPool6p79_pool79_part_0273
    gPool6p79_pool79_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0276 : BasePool := (.node gPool6p79_pool79_part_0272
    gPool6p79_pool79_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0277 : BasePool := (.leaf ⟨((-1735, 7900, -1700), (8060,
    1567, -944), (-580, -1856, -8033)),
    4, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0278 : BasePool := (.leaf ⟨((3839, -7052, -1960), (-6860,
    -2695, -3740), (2552, 3364, -7105)), 3,
    4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0279 : BasePool := (.node gPool6p79_pool79_part_0277
    gPool6p79_pool79_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0280 : BasePool := (.leaf ⟨((3455, -1688, 7316), (6040,
    -4159, -3812), (4460, 6940, -505)),
    3, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0281 : BasePool := (.leaf ⟨((-185, 7540, -3380), (1820,
    3335, 7340), (8060, -580, -1735)), 1, 0,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0282 : BasePool := (.node gPool6p79_pool79_part_0280
    gPool6p79_pool79_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0283 : BasePool := (.node gPool6p79_pool79_part_0279
    gPool6p79_pool79_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0284 : BasePool := (.node gPool6p79_pool79_part_0276
    gPool6p79_pool79_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0285 : BasePool := (.node gPool6p79_pool79_part_0269
    gPool6p79_pool79_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0286 : BasePool := (.leaf ⟨((-3335, 7420, -1460), (-4988,
    -959, 6520),
    (5684, 3512, 4865)), 1, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0287 : BasePool := (.leaf ⟨((-1697, -1196, -8000), (6196,
    -5447, -500),
    (-5200, -6100, 2015)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0288 : BasePool := (.node gPool6p79_pool79_part_0286
    gPool6p79_pool79_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0289 : BasePool := (.leaf ⟨((7753, -896, -2720), (-896,
    6697,
    -4760), (2720, 4760, 6185)), 1, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0290 : BasePool := (.leaf ⟨((5945, 140, -5740), (5684,
    1025,
    5912),
    (812, -8200, 641)), 1, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0291 : BasePool := (.node gPool6p79_pool79_part_0289
    gPool6p79_pool79_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0292 : BasePool := (.node gPool6p79_pool79_part_0288
    gPool6p79_pool79_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0293 : BasePool := (.leaf ⟨((-1537, -7540, -3016), (3380,
    -3385, 6740), (-7384, 20, 3713)), 1, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0294 : BasePool := (.leaf ⟨((3641, 7412, -340), (340,
    -545,
    -8240), (-7412, 3616, -545)), 1, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0295 : BasePool := (.node gPool6p79_pool79_part_0293
    gPool6p79_pool79_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0296 : BasePool := (.leaf ⟨((3199, -7532, -1160), (-6380,
    -3335, 4060), (-4168, -676, -7105)), 1, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0297 : BasePool := (.leaf ⟨((673, 6964, 4400), (1964,
    -4423,
    6700), (8000, 500, -2015)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0298 : BasePool := (.node gPool6p79_pool79_part_0296
    gPool6p79_pool79_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0299 : BasePool := (.node gPool6p79_pool79_part_0295
    gPool6p79_pool79_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0300 : BasePool := (.node gPool6p79_pool79_part_0292
    gPool6p79_pool79_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0301 : BasePool := (.leaf ⟨((4705, -5660,
    -3760), (-6268, -1849, -5060), (2624, 5732, -5345)), 2, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0302 : BasePool := (.leaf ⟨((343, 2824,
    7760), (6776, 4343, -1880), (-4720, 6440, -2135)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0303 : BasePool := (.node gPool6p79_pool79_part_0301
    gPool6p79_pool79_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0304 : BasePool := (.leaf ⟨((1823,
    8036, 640), (7364, -1927, 3220), (3280, -140, -7585)), 2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0305 : BasePool := (.leaf ⟨((-2465, 1420,
    7760), (2668, 7801, -580), (-7424, 2332, -2785)), 2, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0306 : BasePool := (.node gPool6p79_pool79_part_0304
    gPool6p79_pool79_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0307 : BasePool := (.node gPool6p79_pool79_part_0303
    gPool6p79_pool79_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0308 : BasePool := (.leaf ⟨((4553, -5104, -4640), (-496,
    5303, -6320), (6880, 3760, 2615)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0309 : BasePool := (.leaf ⟨((8033, -1744, -860), (-1856,
    -7967, -1180), (-580, 1340, -8135)), 2, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0310 : BasePool := (.node gPool6p79_pool79_part_0308
    gPool6p79_pool79_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0311 : BasePool := (.leaf ⟨((2519, 7808, 1000), (3200,
    -1975, 7360), (7192, -1856, -3625)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0312 : BasePool := (.leaf ⟨((-2785, 5860, 5120), (-4796,
    -5575, 3772), (6128, -1700, 5279)), 3, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0313 : BasePool := (.node gPool6p79_pool79_part_0311
    gPool6p79_pool79_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0314 : BasePool := (.node gPool6p79_pool79_part_0310
    gPool6p79_pool79_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0315 : BasePool := (.node gPool6p79_pool79_part_0307
    gPool6p79_pool79_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0316 : BasePool := (.node gPool6p79_pool79_part_0300
    gPool6p79_pool79_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0317 : BasePool := (.node gPool6p79_pool79_part_0285
    gPool6p79_pool79_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0318 : BasePool := (.leaf ⟨((3529, -7120, 2272), (-7472,
    -3415, 904), (160, -2440,
    -7895)), 3, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0319 : BasePool := (.leaf ⟨((-841, 7888, -2320), (3760,
    -1705, -7160), (-7312, -1784,
    -3415)), 3, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0320 : BasePool := (.node gPool6p79_pool79_part_0318
    gPool6p79_pool79_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0321 : BasePool := (.leaf ⟨((2465, -7820, 1040), (6380,
    2617, 4556), (-4640,
    -556, 6817)), 3, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0322 : BasePool := (.leaf ⟨((7199, -3968, -860), (-3760,
    -5855, -4460), (1532, 4276,
    -6905)), 4, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0323 : BasePool := (.node gPool6p79_pool79_part_0321
    gPool6p79_pool79_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0324 : BasePool := (.node gPool6p79_pool79_part_0320
    gPool6p79_pool79_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0325 : BasePool := (.leaf ⟨((6913, -3016, 3380), (-3016,
    1537, 7540),
    (-3380, -7540, 185)), 4, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0326 : BasePool := (.leaf ⟨((-6847, 904, 4540), (3896,
    5503,
    4780), (-2500,
    6100, -4985)), 4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0327 : BasePool := (.node gPool6p79_pool79_part_0325
    gPool6p79_pool79_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0328 : BasePool := (.leaf ⟨((3193, -5860, -4876), (-4540,
    2785, -6320),
    (6124, 5120, -2143)), 4, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0329 : BasePool := (.leaf ⟨((-2695, -5828, -5204), (3740,
    3871, -6272),
    (6860, -4400, 1375)), 4, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0330 : BasePool := (.node gPool6p79_pool79_part_0328
    gPool6p79_pool79_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0331 : BasePool := (.node gPool6p79_pool79_part_0327
    gPool6p79_pool79_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0332 : BasePool := (.node gPool6p79_pool79_part_0324
    gPool6p79_pool79_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0333 : BasePool := (.leaf ⟨((-4031, -4292, -5800),
    (-5380, 6215, -860), (4808, 3356, -5825)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0334 : BasePool := (.leaf ⟨((4729, 1028, 6700), (-1660,
    -7745, 2360), (6572, -2696, -4225)), 3, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0335 : BasePool := (.node gPool6p79_pool79_part_0333
    gPool6p79_pool79_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0336 : BasePool := (.leaf ⟨((7105, 1160, 4060), (472,
    7679, -3020), (-4196, 2828, 6535)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0337 : BasePool := (.leaf ⟨((7105, 4196, -472), (4060,
    -6535,
    3020), (1160, -2828, -7679)), 4, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0338 : BasePool := (.node gPool6p79_pool79_part_0336
    gPool6p79_pool79_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0339 : BasePool := (.node gPool6p79_pool79_part_0335
    gPool6p79_pool79_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0340 : BasePool := (.leaf ⟨((-1015, -5800, 5800),
    (6680, 2807, 3976), (-4760, 5176, 4343)), 2, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0341 : BasePool := (.leaf ⟨((8033, -860, 1744), (-580,
    -8135, -1340), (1856, 1180, -7967)), 4, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0342 : BasePool := (.node gPool6p79_pool79_part_0340
    gPool6p79_pool79_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0343 : BasePool := (.leaf ⟨((-575, -5860, 5800),
    (-6044, -3655, -4292), (5608, -4540, -4031)), 3, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0344 : BasePool := (.leaf ⟨((-3641, 3788, -6380),
    (6700, -1375, -4640), (-3188, -7216, -2465)), 3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0345 : BasePool := (.node gPool6p79_pool79_part_0343
    gPool6p79_pool79_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0346 : BasePool := (.node gPool6p79_pool79_part_0342
    gPool6p79_pool79_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0347 : BasePool := (.node gPool6p79_pool79_part_0339
    gPool6p79_pool79_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0348 : BasePool := (.node gPool6p79_pool79_part_0332
    gPool6p79_pool79_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0349 : BasePool := (.leaf ⟨((5191, 812, -6380), (500,
    -8225,
    -640), (-6412, 16, -5215)), 3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0350 : BasePool := (.leaf ⟨((-265, -5960, -5720), (3256,
    -5335, 5408), (-7592, -2080, 2519)), 4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0351 : BasePool := (.node gPool6p79_pool79_part_0349
    gPool6p79_pool79_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0352 : BasePool := (.leaf ⟨((7415, 1960, -3080), (-3416,
    6185, -4288), (1288, 5120, 6359)), 4, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0353 : BasePool := (.leaf ⟨((-385, 1960, -8020), (3080,
    -7415, -1960), (-7660, -3080, -385)), 3, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0354 : BasePool := (.node gPool6p79_pool79_part_0352
    gPool6p79_pool79_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0355 : BasePool := (.node gPool6p79_pool79_part_0351
    gPool6p79_pool79_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0356 : BasePool := (.leaf ⟨((2335, 6980, -3760), (7708,
    -1081, 2780), (1856, -4292, -6815)), 4, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0357 : BasePool := (.leaf ⟨((-2755, -5510, 5510), (-6346,
    -1805, -4978), (4522, -5890, -3629)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0358 : BasePool := (.node gPool6p79_pool79_part_0356
    gPool6p79_pool79_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0359 : BasePool := (.leaf ⟨((5945, -5740, -140), (-4060,
    -4345, 5740), (-4060, -4060, -5945)), 2, 0, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0360 : BasePool := (.leaf ⟨((1015, 200, -8200), (5800,
    5825,
    860), (5800, -5860, 575)), 4, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0361 : BasePool := (.node gPool6p79_pool79_part_0359
    gPool6p79_pool79_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0362 : BasePool := (.node gPool6p79_pool79_part_0358
    gPool6p79_pool79_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0363 : BasePool := (.node gPool6p79_pool79_part_0355
    gPool6p79_pool79_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0364 : BasePool := (.leaf ⟨((1725, 6390, -4950), (-2502,
    5235, 5886), (7686, 270, 3027)), 0,
    3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0365 : BasePool := (.leaf ⟨((-7155, 4134, 162), (-3510,
    -6237, 4134), (2190, 3510, 7155)), 0, 5, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0366 : BasePool := (.node gPool6p79_pool79_part_0364
    gPool6p79_pool79_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0367 : BasePool := (.leaf ⟨((-319, 2408, -7900), (-8120,
    -1535, -140), (-1508, 7756, 2425)), 1, 1,
    3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0368 : BasePool := (.leaf ⟨((-2057, -7976, -680), (-6376,
    2057, -4840), (4840, -680, -6665)), 1, 1, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0369 : BasePool := (.node gPool6p79_pool79_part_0367
    gPool6p79_pool79_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0370 : BasePool := (.node gPool6p79_pool79_part_0366
    gPool6p79_pool79_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0371 : BasePool := (.leaf ⟨((7687, -2684, 1420), (316,
    -3137, -7640), (3020, 7160, -2815)),
    1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0372 : BasePool := (.leaf ⟨((3455, -6952, -2836), (-7160,
    -2111, -3548), (2260, 3940, -6905)), 1,
    5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0373 : BasePool := (.node gPool6p79_pool79_part_0371
    gPool6p79_pool79_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0374 : BasePool := (.leaf ⟨((-6815, 3760, -2780), (-4640,
    -6047, 3196), (-580, 4196, 7097)),
    1, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0375 : BasePool := (.leaf ⟨((-265, -8200, -1000), (-5960,
    -503, 5704), (-5720, 904, -5897)), 1, 6,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0376 : BasePool := (.node gPool6p79_pool79_part_0374
    gPool6p79_pool79_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0377 : BasePool := (.node gPool6p79_pool79_part_0373
    gPool6p79_pool79_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0378 : BasePool := (.node gPool6p79_pool79_part_0370
    gPool6p79_pool79_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0379 : BasePool := (.node gPool6p79_pool79_part_0363
    gPool6p79_pool79_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0380 : BasePool := (.node gPool6p79_pool79_part_0348
    gPool6p79_pool79_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0381 : BasePool := (.node gPool6p79_pool79_part_0317
    gPool6p79_pool79_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0382 : BasePool := (.leaf ⟨((5975, -5704, 272), (2360,
    2825, 7400), (-5200, -5272, 3671)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0383 : BasePool := (.leaf ⟨((553, 5080, -6496), (-7640,
    -2135,
    -2320), (-3104, 6160, 4553)), 2, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0384 : BasePool := (.node gPool6p79_pool79_part_0382
    gPool6p79_pool79_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0385 : BasePool := (.leaf ⟨((-4985, 5860, 3020), (-5156,
    -5825, 2792), (4108, -200, 7169)), 2, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0386 : BasePool := (.leaf ⟨((7585, -2912, -1516), (3280,
    6559,
    3812), (-140, -4100, 7175)), 2, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0387 : BasePool := (.node gPool6p79_pool79_part_0385
    gPool6p79_pool79_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0388 : BasePool := (.node gPool6p79_pool79_part_0384
    gPool6p79_pool79_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0389 : BasePool := (.leaf ⟨((-2335, -7840, 1180),
    (7280, -1633, 3556), (-3140, 2044, 7367)), 2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0390 : BasePool := (.leaf ⟨((1345, 7192, -3844), (-1240,
    4031, 7108), (8060, -580, 1735)), 2, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0391 : BasePool := (.node gPool6p79_pool79_part_0389
    gPool6p79_pool79_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0392 : BasePool := (.leaf ⟨((-7265, 3940, 80), (-2300,
    -4103, -6796), (-3200, -5996, 4703)), 2, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0393 : BasePool := (.leaf ⟨((185, -6292, 5356), (3380,
    -4831,
    -5792), (7540, 2320, 2465)), 2, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0394 : BasePool := (.node gPool6p79_pool79_part_0392
    gPool6p79_pool79_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0395 : BasePool := (.node gPool6p79_pool79_part_0391
    gPool6p79_pool79_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0396 : BasePool := (.node gPool6p79_pool79_part_0388
    gPool6p79_pool79_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0397 : BasePool := (.leaf ⟨((6185, -5120,
    -1960), (-4288, -6359, 3080), (-3416, -1288, -7415)), 3, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0398 : BasePool := (.leaf ⟨((7105, -4060,
    -1160), (-3812, -5191, -5180), (1816, 4988, -6335)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0399 : BasePool := (.node gPool6p79_pool79_part_0397
    gPool6p79_pool79_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0400 : BasePool := (.leaf ⟨((2519,
    -7808, -1000), (-3200, -1975, 7360), (-7192, -1856, -3625)), 3, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0401 : BasePool := (.leaf ⟨((-2783,
    -6160, 4756), (-640, 5215, 6380), (-7756, 1780, -2233)), 3, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0402 : BasePool := (.node gPool6p79_pool79_part_0400
    gPool6p79_pool79_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0403 : BasePool := (.node gPool6p79_pool79_part_0399
    gPool6p79_pool79_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0404 : BasePool := (.leaf ⟨((7745, -2360, -1660), (2696,
    4225, 6572), (-1028, -6700, 4729)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0405 : BasePool := (.leaf ⟨((185, -6740, -4780), (-916,
    4735, -6712), (8212, 680, -641)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0406 : BasePool := (.node gPool6p79_pool79_part_0404
    gPool6p79_pool79_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0407 : BasePool := (.leaf ⟨((-55, 4432, -6976), (3760,
    -6199, -3968), (-7360, -3200, -1975)), 3, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0408 : BasePool := (.leaf ⟨((4105, -4648, 5464), (6440,
    5161, -448), (-3160, 4480, 6185)), 3, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0409 : BasePool := (.node gPool6p79_pool79_part_0407
    gPool6p79_pool79_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0410 : BasePool := (.node gPool6p79_pool79_part_0406
    gPool6p79_pool79_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0411 : BasePool := (.node gPool6p79_pool79_part_0403
    gPool6p79_pool79_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0412 : BasePool := (.node gPool6p79_pool79_part_0396
    gPool6p79_pool79_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0413 : BasePool := (.leaf ⟨((809, 1312, -8120), (-7840,
    -2345, -1160), (-2488, 7816, 1015)),
    4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0414 : BasePool := (.leaf ⟨((-2041, -4388, 6700), (-580,
    -6815, -4640), (7988, -1616, 1375)), 4, 1,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0415 : BasePool := (.node gPool6p79_pool79_part_0413
    gPool6p79_pool79_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0416 : BasePool := (.leaf ⟨((-1535, -6580, 4760), (6412,
    1991, 4820), (-4984, 4588, 4735)), 4,
    1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0417 : BasePool := (.leaf ⟨((193, 7160, 4124), (-7400,
    1985,
    -3100), (-3676, -3620, 6457)), 4, 2, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0418 : BasePool := (.node gPool6p79_pool79_part_0416
    gPool6p79_pool79_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0419 : BasePool := (.node gPool6p79_pool79_part_0415
    gPool6p79_pool79_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0420 : BasePool := (.leaf ⟨((-5129, 6440, 728), (-728,
    -1495, 8096), (6440, 4960, 1495)), 4,
    2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0421 : BasePool := (.leaf ⟨((3463, -4900, 5684), (4900,
    -3265, -5800), (5684, 5800, 1537)), 4, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0422 : BasePool := (.node gPool6p79_pool79_part_0420
    gPool6p79_pool79_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0423 : BasePool := (.leaf ⟨((185, 8260, 220), (7364, -65,
    -3752), (-3748, 280, -7361)), 4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0424 : BasePool := (.leaf ⟨((5855, 5740, -1040), (-5684,
    5945, 812), (1312, 140, 8159)), 4, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0425 : BasePool := (.node gPool6p79_pool79_part_0423
    gPool6p79_pool79_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0426 : BasePool := (.node gPool6p79_pool79_part_0422
    gPool6p79_pool79_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0427 : BasePool := (.node gPool6p79_pool79_part_0419
    gPool6p79_pool79_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0428 : BasePool := (.leaf ⟨((-5153, 4820, 4304), (-1420,
    -6215, 5260), (6304, 2540, 4703)), 4, 3,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0429 : BasePool := (.leaf ⟨((4735, -2836, 6152), (-2540,
    6215, 4820), (-6280, -4652, 2689)), 4, 5, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0430 : BasePool := (.node gPool6p79_pool79_part_0428
    gPool6p79_pool79_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0431 : BasePool := (.leaf ⟨((2785, -6940, -3520), (3140,
    4423, -6236), (7120, 764, 4127)), 4, 5, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0432 : BasePool := (.leaf ⟨((-3905, -7228, -904), (-1340,
    1721, -7972), (7160, -3620, -1985)), 4, 5, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0433 : BasePool := (.node gPool6p79_pool79_part_0431
    gPool6p79_pool79_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0434 : BasePool := (.node gPool6p79_pool79_part_0430
    gPool6p79_pool79_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0435 : BasePool := (.leaf ⟨((3745, -5488, 4916), (-7360,
    -3041, 2212), (340, -5380, -6265)),
    4, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0436 : BasePool := (.leaf ⟨((2785, 1436, -7648), (3140,
    7225, 2500), (7120, -3748, 1889)), 4, 6,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0437 : BasePool := (.node gPool6p79_pool79_part_0435
    gPool6p79_pool79_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0438 : BasePool := (.leaf ⟨((-6215, 3356, 4292), (860,
    -5825, 5800), (5380, 4808, 4031)), 4, 6, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0439 : BasePool := (.leaf ⟨((-8095, 868, -1424), (-1540,
    -6599, 4732), (-640, 4900, 6625)), 4, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0440 : BasePool := (.node gPool6p79_pool79_part_0438
    gPool6p79_pool79_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0441 : BasePool := (.node gPool6p79_pool79_part_0437
    gPool6p79_pool79_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0442 : BasePool := (.node gPool6p79_pool79_part_0434
    gPool6p79_pool79_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0443 : BasePool := (.node gPool6p79_pool79_part_0427
    gPool6p79_pool79_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0444 : BasePool := (.node gPool6p79_pool79_part_0412
    gPool6p79_pool79_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0445 : BasePool := (.leaf ⟨((-6215, -3356, -4292), (-860,
    -5825, 5800),
    (-5380, 4808, 4031)), 1, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0446 : BasePool := (.leaf ⟨((4927, -3464, 5660), (-1336,
    -7423, -3380), (6500,
    1100, -4985)), 2, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0447 : BasePool := (.node gPool6p79_pool79_part_0445
    gPool6p79_pool79_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0448 : BasePool := (.leaf ⟨((-5335, 5240, 3520), (-1144,
    -5335, 6208), (6208,
    3520, 4169)), 2, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0449 : BasePool := (.leaf ⟨((-6185, 4480, -3160), (-5120,
    -3017, 5744), (1960, 6256,
    5033)), 2, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0450 : BasePool := (.node gPool6p79_pool79_part_0448
    gPool6p79_pool79_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0451 : BasePool := (.node gPool6p79_pool79_part_0447
    gPool6p79_pool79_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0452 : BasePool := (.leaf ⟨((-5113, 3916, -5180), (5684,
    5887, -1160),
    (3140, -4280, -6335)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0453 : BasePool := (.leaf ⟨((2689, -6280, 4652), (-6152,
    -4735, -2836),
    (4820, -2540, -6215)), 4, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0454 : BasePool := (.node gPool6p79_pool79_part_0452
    gPool6p79_pool79_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0455 : BasePool := (.leaf ⟨((6985, 3280, -2960), (4400,
    -4663,
    5216), (400, -5984, -5687)), 1, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0456 : BasePool := (.leaf ⟨((1015, -7192, 3944), (5080,
    -2569, -5992),
    (6440, 3160, 4105)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0457 : BasePool := (.node gPool6p79_pool79_part_0455
    gPool6p79_pool79_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0458 : BasePool := (.node gPool6p79_pool79_part_0454
    gPool6p79_pool79_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0459 : BasePool := (.node gPool6p79_pool79_part_0451
    gPool6p79_pool79_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0460 : BasePool := (.leaf ⟨((-1145, -860, -8140),
    (2948, -7711, 400), (-7636, -2848, 1375)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0461 : BasePool := (.leaf ⟨((-4345, 5348, 4564), (1540,
    -4511, 6752), (6860, 4400, 1375)), 2, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0462 : BasePool := (.node gPool6p79_pool79_part_0460
    gPool6p79_pool79_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0463 : BasePool := (.leaf ⟨((3935, -7120, -1460), (2720,
    -97, 7804), (-6740, -4196, 2297)), 2, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0464 : BasePool := (.leaf ⟨((5945, 812, -5684), (-5740,
    641,
    -5912), (-140, 8200, 1025)), 2, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0465 : BasePool := (.node gPool6p79_pool79_part_0463
    gPool6p79_pool79_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0466 : BasePool := (.node gPool6p79_pool79_part_0462
    gPool6p79_pool79_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0467 : BasePool := (.leaf ⟨((6985, -3280, 2960),
    (-4400, -4663, 5216), (-400, -5984, -5687)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0468 : BasePool := (.leaf ⟨((1735, -7340, 3380), (-580,
    3335, 7540), (-8060, -1820, 185)), 2, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0469 : BasePool := (.node gPool6p79_pool79_part_0467
    gPool6p79_pool79_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0470 : BasePool := (.leaf ⟨((7423, 2164, -2920), (-2764,
    7673, -1340), (2360, 2180, 7615)), 2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0471 : BasePool := (.leaf ⟨((-2233, 1340, -7844), (-4060,
    6815,
    2320), (6844, 4480, -1183)), 2, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0472 : BasePool := (.node gPool6p79_pool79_part_0470
    gPool6p79_pool79_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0473 : BasePool := (.node gPool6p79_pool79_part_0469
    gPool6p79_pool79_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0474 : BasePool := (.node gPool6p79_pool79_part_0466
    gPool6p79_pool79_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0475 : BasePool := (.node gPool6p79_pool79_part_0459
    gPool6p79_pool79_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0476 : BasePool := (.leaf ⟨((6457,
    -4924, 1540), (4676, 4543, -5080), (2180, 4840, 6335)), 3, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0477 : BasePool := (.leaf ⟨((-1543, -2324,
    -7780), (1876, -7807, 1960), (-7900, -1400, 1985)), 3, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0478 : BasePool := (.node gPool6p79_pool79_part_0476
    gPool6p79_pool79_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0479 : BasePool := (.leaf ⟨((-265,
    4120, 7160), (1000, 7127, -4064), (-8200, 736, -727)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0480 : BasePool := (.leaf ⟨((5113, 5180,
    -3916), (3140, -6335, -4280), (-5684, 1160, -5887)), 4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0481 : BasePool := (.node gPool6p79_pool79_part_0479
    gPool6p79_pool79_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0482 : BasePool := (.node gPool6p79_pool79_part_0478
    gPool6p79_pool79_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0483 : BasePool := (.leaf ⟨((-1567, -2960, -7556),
    (-2080,
    7585, -2540), (7844, 1420, -2183)), 4, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0484 : BasePool := (.leaf ⟨((6215, 1420, 5260), (4820,
    -5153, -4304), (2540, 6304, -4703)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0485 : BasePool := (.node gPool6p79_pool79_part_0483
    gPool6p79_pool79_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0486 : BasePool := (.leaf ⟨((-3583, -5044, 5480), (844,
    5767, 5860), (-7400, 3100, -1985)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0487 : BasePool := (.leaf ⟨((7155, -4014, -1002), (-2190,
    -5373, 5886), (-3510, -4830, -5715)), 0, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0488 : BasePool := (.node gPool6p79_pool79_part_0486
    gPool6p79_pool79_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0489 : BasePool := (.node gPool6p79_pool79_part_0485
    gPool6p79_pool79_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0490 : BasePool := (.node gPool6p79_pool79_part_0482
    gPool6p79_pool79_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0491 : BasePool := (.leaf ⟨((4577, -5764, -3760), (164,
    -4423, 6980), (-6880, -3940, -2335)), 1, 1,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0492 : BasePool := (.leaf ⟨((6559, -4688, -1820), (-640,
    -3745, 7340), (-4988, -5684, -3335)), 1, 1, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0493 : BasePool := (.node gPool6p79_pool79_part_0491
    gPool6p79_pool79_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0494 : BasePool := (.leaf ⟨((127, -8264, -20), (-7864,
    -127,
    2540), (-2540, -20, -7865)), 1, 1, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0495 : BasePool := (.leaf ⟨((6583, -1856, -4640), (-1856,
    6217, -5120), (4640, 5120, 4535)), 1, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0496 : BasePool := (.node gPool6p79_pool79_part_0494
    gPool6p79_pool79_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0497 : BasePool := (.node gPool6p79_pool79_part_0493
    gPool6p79_pool79_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0498 : BasePool := (.leaf ⟨((2849, -640, -7732), (-1232,
    8095, -1124), (7660, 1540, 2695)), 1, 3,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0499 : BasePool := (.leaf ⟨((4865, -5260, -4120), (2956,
    6265, -4508), (5992, 1180, 5569)), 1, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0500 : BasePool := (.node gPool6p79_pool79_part_0498
    gPool6p79_pool79_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0501 : BasePool := (.leaf ⟨((1799, 6668, -4540), (-1780,
    4865, 6440), (7868, -424, 2495)), 1, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0502 : BasePool := (.leaf ⟨((-7337, 3016, 2320), (-3784,
    -6313, -3760), (400, -4400, 6985)), 1, 4, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0503 : BasePool := (.node gPool6p79_pool79_part_0501
    gPool6p79_pool79_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0504 : BasePool := (.node gPool6p79_pool79_part_0500
    gPool6p79_pool79_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0505 : BasePool := (.node gPool6p79_pool79_part_0497
    gPool6p79_pool79_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0506 : BasePool := (.node gPool6p79_pool79_part_0490
    gPool6p79_pool79_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0507 : BasePool := (.node gPool6p79_pool79_part_0475
    gPool6p79_pool79_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0508 : BasePool := (.node gPool6p79_pool79_part_0444
    gPool6p79_pool79_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0509 : BasePool := (.node gPool6p79_pool79_part_0381
    gPool6p79_pool79_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p79_pool79_part_0510 : BasePool := (.node gPool6p79_pool79_part_0254
    gPool6p79_pool79_part_0509)

/-- Generated certificate root. -/
noncomputable def pool79 : BasePool := gPool6p79_pool79_part_0510

theorem pool79_ok : poolValid 19 29 dirs19 dirs29 pool79 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
