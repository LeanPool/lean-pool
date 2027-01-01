/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p86 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool86` for the quad geo pool6p86 case. -/
noncomputable abbrev gPool6p86_pool86_part_0000 : BasePool := (.leaf ⟨((-2681, 7508, -2180), (-5740,
    -3455, -4840), (-5308, -56, 6335)), 3, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0001 : BasePool := (.leaf ⟨((-287, -6016, 5660), (-16,
    -5663,
    -6020), (8260, -220, 185)), 4, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0002 : BasePool := (.node gPool6p86_pool86_part_0000
    gPool6p86_pool86_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0003 : BasePool := (.leaf ⟨((8105, -1240, -1040), (1576,
    7255,
    3632), (368, -3760, 7351)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0004 : BasePool := (.leaf ⟨((2569, 3160, -7192), (5992,
    4105, 3944),
    (5080, -6440, -1015)), 2, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0005 : BasePool := (.node gPool6p86_pool86_part_0003
    gPool6p86_pool86_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0006 : BasePool := (.node gPool6p86_pool86_part_0002
    gPool6p86_pool86_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0007 : BasePool := (.leaf ⟨((7871, 2500, -328), (2428,
    -7225, 3196), (680, -3140, -7615)), 3, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0008 : BasePool := (.leaf ⟨((2135, 2320, 7640), (6160,
    4553,
    -3104), (-5080, 6496, -553)), 3, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0009 : BasePool := (.node gPool6p86_pool86_part_0007
    gPool6p86_pool86_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0010 : BasePool := (.leaf ⟨((-1505, 6416, -4988), (-7040,
    1505, 4060), (4060, 4988, 5191)), 3, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0011 : BasePool := (.leaf ⟨((2825, 7400, -2360), (-5272,
    3671,
    5200), (5704, -272, 5975)), 2, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0012 : BasePool := (.node gPool6p86_pool86_part_0010
    gPool6p86_pool86_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0013 : BasePool := (.node gPool6p86_pool86_part_0009
    gPool6p86_pool86_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0014 : BasePool := (.node gPool6p86_pool86_part_0006
    gPool6p86_pool86_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0015 : BasePool := (.leaf ⟨((5663, 220,
    -6016), (6020, -185, 5660), (16, -8260, -287)), 3, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0016 : BasePool := (.leaf ⟨((1247, 704, 8140),
    (5104, -6497, -220), (6380, 5060, -1415)), 2, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0017 : BasePool := (.node gPool6p86_pool86_part_0015
    gPool6p86_pool86_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0018 : BasePool := (.leaf ⟨((-7511, 2552,
    2320), (1400, -2825, 7640), (3152, 7336, 2135)), 3, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0019 : BasePool := (.leaf ⟨((3679, -4672, -5740),
    (-2320, -6815, 4060), (-7028, -196, -4345)), 4, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0020 : BasePool := (.node gPool6p86_pool86_part_0018
    gPool6p86_pool86_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0021 : BasePool := (.node gPool6p86_pool86_part_0017
    gPool6p86_pool86_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0022 : BasePool := (.leaf ⟨((-5191,
    -3812, -5180), (-4060, 7105, -1160), (4988, 1816, -6335)), 4, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0023 : BasePool := (.leaf ⟨((1505,
    -7840, -2140), (-7472, -479, -3500), (3196, 2572, -7175)), 1, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0024 : BasePool := (.node gPool6p86_pool86_part_0022
    gPool6p86_pool86_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0025 : BasePool := (.leaf ⟨((1145, 8156, 692), (-860,
    -575,
    8200), (8140, -1208, 769)), 1, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0026 : BasePool := (.leaf ⟨((-7511,
    -3248, -1160), (-3440, 7255, 1960), (248, 2264, -7945)), 1, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0027 : BasePool := (.node gPool6p86_pool86_part_0025
    gPool6p86_pool86_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0028 : BasePool := (.node gPool6p86_pool86_part_0024
    gPool6p86_pool86_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0029 : BasePool := (.node gPool6p86_pool86_part_0021
    gPool6p86_pool86_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0030 : BasePool := (.node gPool6p86_pool86_part_0014
    gPool6p86_pool86_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0031 : BasePool := (.leaf ⟨((5855, 4460, -3760), (-2612,
    -2759, -7340), (-5216, 6388, -545)), 1, 4,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0032 : BasePool := (.leaf ⟨((3335, 6812, 3284), (580,
    -3809,
    7312), (7540, -2720, -2015)), 1, 6, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0033 : BasePool := (.node gPool6p86_pool86_part_0031
    gPool6p86_pool86_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0034 : BasePool := (.leaf ⟨((6185, -2176, -5032), (-5440,
    -1495, -6040), (680, 7832, -2551)), 1, 6,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0035 : BasePool := (.leaf ⟨((1343, 1700, -7976), (7900,
    1735, 1700), (2024, -7900, -1343)), 2, 2, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0036 : BasePool := (.node gPool6p86_pool86_part_0034
    gPool6p86_pool86_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0037 : BasePool := (.node gPool6p86_pool86_part_0033
    gPool6p86_pool86_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0038 : BasePool := (.leaf ⟨((-8033, -1856, -580), (-944,
    1567, 8060), (-1700, 7900, -1735)),
    2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0039 : BasePool := (.leaf ⟨((-2465, -7060, 3520), (116,
    3655, 7412), (-7888, 2260, -991)), 3, 3,
    3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0040 : BasePool := (.node gPool6p86_pool86_part_0038
    gPool6p86_pool86_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0041 : BasePool := (.leaf ⟨((6049, -4960, 2668), (-368,
    -4255, -7076), (5620, 5060, -3335)), 3,
    3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0042 : BasePool := (.leaf ⟨((2887, 7316, 2540), (3884,
    -3713, 6280), (6700, -1000, -4735)), 4, 1, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0043 : BasePool := (.node gPool6p86_pool86_part_0041
    gPool6p86_pool86_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0044 : BasePool := (.node gPool6p86_pool86_part_0040
    gPool6p86_pool86_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0045 : BasePool := (.node gPool6p86_pool86_part_0037
    gPool6p86_pool86_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0046 : BasePool := (.leaf ⟨((-4031, -7108, -1240), (-580,
    1735, -8060), (7192, -3844,
    -1345)), 4, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0047 : BasePool := (.leaf ⟨((-71, -5860, 5828), (1828,
    -5695, -5704), (8060, 1240,
    1345)), 4, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0048 : BasePool := (.node gPool6p86_pool86_part_0046
    gPool6p86_pool86_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0049 : BasePool := (.leaf ⟨((-4609, 1420, 6712), (3788,
    -6215, 3916), (5720, 5260,
    2815)), 4, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0050 : BasePool := (.leaf ⟨((-3335, -7420, 1460), (4988,
    -959, 6520), (-5684, 3512,
    4865)), 4, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0051 : BasePool := (.node gPool6p86_pool86_part_0049
    gPool6p86_pool86_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0052 : BasePool := (.node gPool6p86_pool86_part_0048
    gPool6p86_pool86_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0053 : BasePool := (.leaf ⟨((1725, 2610, 7650), (-8082,
    435,
    1674), (126,
    -7830, 2643)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0054 : BasePool := (.leaf ⟨((6215, -2020, -5060), (2332,
    -5951, 5240), (-4924,
    -5368, -3905)), 2, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0055 : BasePool := (.node gPool6p86_pool86_part_0053
    gPool6p86_pool86_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0056 : BasePool := (.leaf ⟨((-1207, 8176, 80), (-2576,
    -457,
    7840), (7760,
    1120, 2615)), 3, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0057 : BasePool := (.leaf ⟨((-6017, -4456, 3500), (-5656,
    4417, -4100), (340, -5380,
    -6265)), 4, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0058 : BasePool := (.node gPool6p86_pool86_part_0056
    gPool6p86_pool86_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0059 : BasePool := (.node gPool6p86_pool86_part_0055
    gPool6p86_pool86_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0060 : BasePool := (.node gPool6p86_pool86_part_0052
    gPool6p86_pool86_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0061 : BasePool := (.node gPool6p86_pool86_part_0045
    gPool6p86_pool86_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0062 : BasePool := (.node gPool6p86_pool86_part_0030
    gPool6p86_pool86_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0063 : BasePool := (.leaf ⟨((-5345, 1340, -6160),
    (6044, 3385, -4508), (1792, -7420, -3169)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0064 : BasePool := (.leaf ⟨((-671, -8128, -1340),
    (-400, 1375, -8140), (8228, -596, -505)), 3, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0065 : BasePool := (.node gPool6p86_pool86_part_0063
    gPool6p86_pool86_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0066 : BasePool := (.leaf ⟨((-1271, -1240,
    8072), (3928, -7255, -496), (7160, 3760, 1705)), 4, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0067 : BasePool := (.leaf ⟨((3625, -232, -7424),
    (-1000, -8201, -232), (-7360, 1000, -3625)), 3, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0068 : BasePool := (.node gPool6p86_pool86_part_0066
    gPool6p86_pool86_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0069 : BasePool := (.node gPool6p86_pool86_part_0065
    gPool6p86_pool86_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0070 : BasePool := (.leaf ⟨((-8071,
    1172, 1340), (-1780, -5215, -6160), (-28, -6304, 5345)), 1, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0071 : BasePool := (.leaf ⟨((6215, 860,
    -5380), (3356, 5825, 4808), (4292, -5800, 4031)), 1, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0072 : BasePool := (.node gPool6p86_pool86_part_0070
    gPool6p86_pool86_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0073 : BasePool := (.leaf ⟨((7801, 2668,
    -580), (1420, -2465, 7760), (2332, -7424, -2785)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0074 : BasePool := (.leaf ⟨((1351, 8068, -1180),
    (-2140, 1505, 7840), (7868, -976, 2335)), 2, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0075 : BasePool := (.node gPool6p86_pool86_part_0073
    gPool6p86_pool86_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0076 : BasePool := (.node gPool6p86_pool86_part_0072
    gPool6p86_pool86_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0077 : BasePool := (.node gPool6p86_pool86_part_0069
    gPool6p86_pool86_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0078 : BasePool := (.leaf ⟨((-1207, -2576, -7760), (8176,
    -457, -1120), (-80, -7840, 2615)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0079 : BasePool := (.leaf ⟨((7199, 3968, 860), (3760,
    -5855,
    -4460), (-1532, 4276, -6905)), 1, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0080 : BasePool := (.node gPool6p86_pool86_part_0078
    gPool6p86_pool86_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0081 : BasePool := (.leaf ⟨((6535, -4060, -3020), (1540,
    -3103, 7504), (-4820, -6496, -1697)), 3, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0082 : BasePool := (.leaf ⟨((-2887, 6580, 4084), (5260,
    4865, -4120), (-5684, 1160, -5887)), 4, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0083 : BasePool := (.node gPool6p86_pool86_part_0081
    gPool6p86_pool86_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0084 : BasePool := (.node gPool6p86_pool86_part_0080
    gPool6p86_pool86_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0085 : BasePool := (.leaf ⟨((-2495, -7868, 424), (4540,
    -1799, -6668), (6440, -1780, 4865)), 1, 6,
    4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0086 : BasePool := (.leaf ⟨((4543, -4676, 5080), (4924,
    6457, 1540), (-4840, 2180, 6335)), 1, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0087 : BasePool := (.node gPool6p86_pool86_part_0085
    gPool6p86_pool86_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0088 : BasePool := (.leaf ⟨((-5897, 4504, 3640), (-4904,
    -6647, 280), (3080, -1960, 7415)), 1, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0089 : BasePool := (.leaf ⟨((-575, -2360, 7900), (2104,
    7615, 2428), (-7972, 2180, 71)), 1, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0090 : BasePool := (.node gPool6p86_pool86_part_0088
    gPool6p86_pool86_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0091 : BasePool := (.node gPool6p86_pool86_part_0087
    gPool6p86_pool86_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0092 : BasePool := (.node gPool6p86_pool86_part_0084
    gPool6p86_pool86_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0093 : BasePool := (.node gPool6p86_pool86_part_0077
    gPool6p86_pool86_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0094 : BasePool := (.leaf ⟨((-7295, -3860, -440), (3884,
    -7225, -1012), (88, -1100,
    8191)), 1, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0095 : BasePool := (.leaf ⟨((55, 1408, -8144), (640,
    8119,
    1408), (8240, -640, -55)), 1,
    6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0096 : BasePool := (.node gPool6p86_pool86_part_0094
    gPool6p86_pool86_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0097 : BasePool := (.leaf ⟨((6313, 3184, 4280), (4784,
    -6313, -2360), (2360, 4280, -6665)), 2,
    1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0098 : BasePool := (.leaf ⟨((-2807, 5800, -5176), (-6680,
    1015, 4760), (3976, 5800, 4343)), 2, 2, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0099 : BasePool := (.node gPool6p86_pool86_part_0097
    gPool6p86_pool86_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0100 : BasePool := (.node gPool6p86_pool86_part_0096
    gPool6p86_pool86_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0101 : BasePool := (.leaf ⟨((-1193, 7624, 2960), (4024,
    -2057, 6920), (7120, 2440, -3415)),
    2, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0102 : BasePool := (.leaf ⟨((553, 6496, -5080), (3104,
    4553,
    6160), (7640, -2320, -2135)), 2, 4, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0103 : BasePool := (.node gPool6p86_pool86_part_0101
    gPool6p86_pool86_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0104 : BasePool := (.leaf ⟨((5695, -1240, 5860), (3352,
    7361, -1700), (-4964, 3548, 5575)), 3, 1, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0105 : BasePool := (.leaf ⟨((8095, -160, 1660), (1616,
    2785,
    -7612), (-412, 7780, 2759)), 3, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0106 : BasePool := (.node gPool6p86_pool86_part_0104
    gPool6p86_pool86_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0107 : BasePool := (.node gPool6p86_pool86_part_0103
    gPool6p86_pool86_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0108 : BasePool := (.node gPool6p86_pool86_part_0100
    gPool6p86_pool86_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0109 : BasePool := (.leaf ⟨((4543, 4676, 5080), (-4924,
    6457, -1540), (-4840, -2180, 6335)),
    3, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0110 : BasePool := (.leaf ⟨((5161, -4648, 4480), (6440,
    4105, -3160), (-448, 5464, 6185)), 3, 4, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0111 : BasePool := (.node gPool6p86_pool86_part_0109
    gPool6p86_pool86_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0112 : BasePool := (.leaf ⟨((545, 6796, -4672), (7340,
    1735,
    3380), (3760, -4372, -5921)), 3, 5, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0113 : BasePool := (.leaf ⟨((-2495, 7868, 424), (-4540,
    -1799, 6668), (6440, 1780, 4865)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0114 : BasePool := (.node gPool6p86_pool86_part_0112
    gPool6p86_pool86_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0115 : BasePool := (.node gPool6p86_pool86_part_0111
    gPool6p86_pool86_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0116 : BasePool := (.leaf ⟨((7255, -3760, -1240), (-496,
    1705, -8072), (3928, 7160, 1271)), 4, 3,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0117 : BasePool := (.leaf ⟨((-6815, -580, 4640), (-4388,
    -2041, -6700), (1616, -7988, 1375)), 4, 4, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0118 : BasePool := (.node gPool6p86_pool86_part_0116
    gPool6p86_pool86_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0119 : BasePool := (.leaf ⟨((-5335, 2080, -5960), (-5408,
    2519, 5720), (3256, 7592, -265)), 4, 4,
    20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0120 : BasePool := (.leaf ⟨((-2519, 2792, -7360), (-4840,
    5545, 3760), (6208, 5456, -55)), 4, 4, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0121 : BasePool := (.node gPool6p86_pool86_part_0119
    gPool6p86_pool86_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0122 : BasePool := (.node gPool6p86_pool86_part_0118
    gPool6p86_pool86_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0123 : BasePool := (.node gPool6p86_pool86_part_0115
    gPool6p86_pool86_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0124 : BasePool := (.node gPool6p86_pool86_part_0108
    gPool6p86_pool86_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0125 : BasePool := (.node gPool6p86_pool86_part_0093
    gPool6p86_pool86_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0126 : BasePool := (.node gPool6p86_pool86_part_0062
    gPool6p86_pool86_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0127 : BasePool := (.leaf ⟨((-2425, 7756, -1508), (-140,
    1535, 8120), (7900, 2408, -319)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0128 : BasePool := (.leaf ⟨((-7105, 4168, 676), (1160,
    3199,
    -7532), (-4060, -6380, -3335)), 4, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0129 : BasePool := (.node gPool6p86_pool86_part_0127
    gPool6p86_pool86_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0130 : BasePool := (.leaf ⟨((991, -6100, 5488), (6412,
    4025, 3316), (-5120, 3860, 5215)), 3, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0131 : BasePool := (.leaf ⟨((-6815, -3364, -3248), (4540,
    -3385,
    -6020), (1120, -6748, 4639)), 3, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0132 : BasePool := (.node gPool6p86_pool86_part_0130
    gPool6p86_pool86_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0133 : BasePool := (.node gPool6p86_pool86_part_0129
    gPool6p86_pool86_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0134 : BasePool := (.leaf ⟨((-4663, -4400, -5216),
    (-3280, 6985, -2960), (5984, 400, -5687)), 4, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0135 : BasePool := (.leaf ⟨((5503, -4780, -3896), (6100,
    4985, 2500), (904, -4540, 6847)), 3, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0136 : BasePool := (.node gPool6p86_pool86_part_0134
    gPool6p86_pool86_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0137 : BasePool := (.leaf ⟨((505, -3812, -7316), (-6940,
    -4159, 1688), (-4460, 6040, -3455)), 1, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0138 : BasePool := (.leaf ⟨((-2569, 7192, -3160), (-5080,
    1015, 6440), (5992, 3944, 4105)), 3, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0139 : BasePool := (.node gPool6p86_pool86_part_0137
    gPool6p86_pool86_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0140 : BasePool := (.node gPool6p86_pool86_part_0136
    gPool6p86_pool86_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0141 : BasePool := (.node gPool6p86_pool86_part_0133
    gPool6p86_pool86_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0142 : BasePool := (.leaf ⟨((-6881,
    -4508, -800), (4540, -6905, -140), (-592, -556, 8225)), 1, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0143 : BasePool := (.leaf ⟨((5417, 4280,
    4544), (5960, -5335, -2080), (1856, 4640, -6583)), 1, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0144 : BasePool := (.node gPool6p86_pool86_part_0142
    gPool6p86_pool86_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0145 : BasePool := (.leaf ⟨((6905,
    1532, -4276), (-860, -7199, -3968), (-4460, 3760, -5855)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0146 : BasePool := (.leaf ⟨((-2975,
    -2300, -7360), (-7268, -1799, 3500), (-2576, 7732, -1375)), 2, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0147 : BasePool := (.node gPool6p86_pool86_part_0145
    gPool6p86_pool86_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0148 : BasePool := (.node gPool6p86_pool86_part_0144
    gPool6p86_pool86_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0149 : BasePool := (.leaf ⟨((8225, 812, 16), (-500, 5191,
    -6412), (-640, 6380, 5215)), 2, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0150 : BasePool := (.leaf ⟨((6905, 4540, 140), (4508,
    -6881,
    800), (556, -592, -8225)), 3, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0151 : BasePool := (.node gPool6p86_pool86_part_0149
    gPool6p86_pool86_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0152 : BasePool := (.leaf ⟨((-343, -1160, -8176), (8200,
    -1015, -200), (-976, -8120, 1193)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0153 : BasePool := (.leaf ⟨((-4985, -5860, -3020), (5156,
    -5825, 2792), (-4108, -200, 7169)), 3, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0154 : BasePool := (.node gPool6p86_pool86_part_0152
    gPool6p86_pool86_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0155 : BasePool := (.node gPool6p86_pool86_part_0151
    gPool6p86_pool86_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0156 : BasePool := (.node gPool6p86_pool86_part_0148
    gPool6p86_pool86_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0157 : BasePool := (.node gPool6p86_pool86_part_0141
    gPool6p86_pool86_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0158 : BasePool := (.leaf ⟨((6919, -3892, -2300), (-340,
    3745, -7360), (4508, 6256, 2975)),
    3, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0159 : BasePool := (.leaf ⟨((2345, 3640, 7040), (-6968,
    -2551, 3640), (3776, -6968, 2345)), 3, 4, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0160 : BasePool := (.node gPool6p86_pool86_part_0158
    gPool6p86_pool86_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0161 : BasePool := (.leaf ⟨((-7265, -3940, -80), (2300,
    -4103, -6796), (3200, -5996, 4703)), 3, 6,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0162 : BasePool := (.leaf ⟨((-4345, -7028, -196), (5740,
    -3679, 4672), (-4060, 2320, 6815)), 3, 6, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0163 : BasePool := (.node gPool6p86_pool86_part_0161
    gPool6p86_pool86_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0164 : BasePool := (.node gPool6p86_pool86_part_0160
    gPool6p86_pool86_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0165 : BasePool := (.leaf ⟨((-4345, -6860, 1540), (-6412,
    4609, 2440), (-2884, 88, -7745)),
    4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0166 : BasePool := (.leaf ⟨((-2617, -4556, -6380), (-556,
    6817, -4640), (7820, -1040, -2465)), 4,
    1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0167 : BasePool := (.node gPool6p86_pool86_part_0165
    gPool6p86_pool86_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0168 : BasePool := (.leaf ⟨((-2873, -2236, -7420), (5764,
    4673, -3640), (5180, -6440, -65)),
    4, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0169 : BasePool := (.leaf ⟨((7255, -1240, -3760), (-3928,
    -1271, -7160), (496, 8072, -1705)), 4,
    4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0170 : BasePool := (.node gPool6p86_pool86_part_0168
    gPool6p86_pool86_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0171 : BasePool := (.node gPool6p86_pool86_part_0167
    gPool6p86_pool86_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0172 : BasePool := (.node gPool6p86_pool86_part_0164
    gPool6p86_pool86_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0173 : BasePool := (.leaf ⟨((2615, 3760, 6880), (6320,
    -5303, 496), (4640,
    5104, -4553)), 4, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0174 : BasePool := (.leaf ⟨((-2465, -7540, -2320),
    (-7060,
    3193, -2876), (3520,
    1124, -7393)), 4, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0175 : BasePool := (.node gPool6p86_pool86_part_0173
    gPool6p86_pool86_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0176 : BasePool := (.leaf ⟨((6239, -4480, -3052), (3248,
    6815, -3364),
    (4340, 1340, 6905)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0177 : BasePool := (.leaf ⟨((-1975, -7360, 3200), (-6976,
    -55, -4432), (3968,
    -3760, -6199)), 1, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0178 : BasePool := (.node gPool6p86_pool86_part_0176
    gPool6p86_pool86_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0179 : BasePool := (.node gPool6p86_pool86_part_0175
    gPool6p86_pool86_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0180 : BasePool := (.leaf ⟨((6359, -1288, -5120), (3080,
    7415,
    1960), (4288, -3416, 6185)), 2, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0181 : BasePool := (.leaf ⟨((6881, -4540, 592), (4508,
    6905,
    556),
    (-800, -140, 8225)), 2, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0182 : BasePool := (.node gPool6p86_pool86_part_0180
    gPool6p86_pool86_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0183 : BasePool := (.leaf ⟨((5161, 4480, -4648), (448,
    -6185, -5464),
    (-6440, 3160, -4105)), 2, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0184 : BasePool := (.leaf ⟨((7615, 2104, -2428), (2360,
    575,
    7900), (2180,
    -7972, -71)), 2, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0185 : BasePool := (.node gPool6p86_pool86_part_0183
    gPool6p86_pool86_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0186 : BasePool := (.node gPool6p86_pool86_part_0182
    gPool6p86_pool86_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0187 : BasePool := (.node gPool6p86_pool86_part_0179
    gPool6p86_pool86_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0188 : BasePool := (.node gPool6p86_pool86_part_0172
    gPool6p86_pool86_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0189 : BasePool := (.node gPool6p86_pool86_part_0157
    gPool6p86_pool86_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0190 : BasePool := (.leaf ⟨((545, -4672,
    6796), (3760, -5921, -4372), (7340, 3380, 1735)), 2, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0191 : BasePool := (.leaf ⟨((-3455, -2260, -7160),
    (2836, 6905, -3548), (6952, -3940, -2111)), 3, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0192 : BasePool := (.node gPool6p86_pool86_part_0190
    gPool6p86_pool86_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0193 : BasePool := (.leaf ⟨((4865, -1736,
    -6452), (5960, 4735, 3220), (3020, -6548, 4039)), 4, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0194 : BasePool := (.leaf ⟨((2825, -5272,
    -5704), (7400, 3671, 272), (2360, -5200, 5975)), 1, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0195 : BasePool := (.node gPool6p86_pool86_part_0193
    gPool6p86_pool86_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0196 : BasePool := (.node gPool6p86_pool86_part_0192
    gPool6p86_pool86_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0197 : BasePool := (.leaf ⟨((4537,
    1516, 6740), (-1684, 8063, -680), (-6700, -1000, 4735)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0198 : BasePool := (.leaf ⟨((-2057, 7624,
    -2440), (-4024, 1193, 7120), (6920, 2960, 3415)), 2, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0199 : BasePool := (.node gPool6p86_pool86_part_0197
    gPool6p86_pool86_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0200 : BasePool := (.leaf ⟨((-1799, 8020,
    -868), (-2132, 385, 7976), (7780, 1960, 1985)), 2, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0201 : BasePool := (.leaf ⟨((1735, 1700, -7900),
    (580, 8033, 1856), (8060, -944, 1567)), 4, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0202 : BasePool := (.node gPool6p86_pool86_part_0200
    gPool6p86_pool86_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0203 : BasePool := (.node gPool6p86_pool86_part_0199
    gPool6p86_pool86_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0204 : BasePool := (.node gPool6p86_pool86_part_0196
    gPool6p86_pool86_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0205 : BasePool := (.leaf ⟨((4417,
    5656, -4100), (4456, -6017, -3500), (-5380, -340, -6265)), 1, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0206 : BasePool := (.leaf ⟨((-2335,
    976, 7868), (7840, 1505, 2140), (-1180, 8068, -1351)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0207 : BasePool := (.node gPool6p86_pool86_part_0205
    gPool6p86_pool86_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0208 : BasePool := (.leaf ⟨((4735,
    -916, 6712), (6740, -185, -4780), (680, 8212, 641)), 3, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0209 : BasePool := (.leaf ⟨((1015, 7192,
    -3944), (-5080, -2569, -5992), (-6440, 3160, 4105)), 1, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0210 : BasePool := (.node gPool6p86_pool86_part_0208
    gPool6p86_pool86_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0211 : BasePool := (.node gPool6p86_pool86_part_0207
    gPool6p86_pool86_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0212 : BasePool := (.leaf ⟨((7225, -3884, 1012), (3860,
    7295, 440), (-1100, 88, 8191)), 1, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0213 : BasePool := (.leaf ⟨((1271,
    -1960, -7928), (-872, 7945, -2104), (8120, 1160, 1015)), 2, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0214 : BasePool := (.node gPool6p86_pool86_part_0212
    gPool6p86_pool86_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0215 : BasePool := (.leaf ⟨((1375,
    7216, 3788), (-4640, -2465, 6380), (6700, -3188, 3641)), 2, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0216 : BasePool := (.leaf ⟨((-4865, 6440,
    1780), (6520, 5057, -476), (-1460, 1124, -8057)), 3, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0217 : BasePool := (.node gPool6p86_pool86_part_0215
    gPool6p86_pool86_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0218 : BasePool := (.node gPool6p86_pool86_part_0214
    gPool6p86_pool86_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0219 : BasePool := (.node gPool6p86_pool86_part_0211
    gPool6p86_pool86_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0220 : BasePool := (.node gPool6p86_pool86_part_0204
    gPool6p86_pool86_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0221 : BasePool := (.leaf ⟨((3415, 6224, -4232), (-3760,
    -2615, -6880), (-6520, 4768, 1751)), 3, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0222 : BasePool := (.leaf ⟨((4985, 1100, 6500), (-3380,
    7423, 1336), (-5660, -3464, 4927)), 1, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0223 : BasePool := (.node gPool6p86_pool86_part_0221
    gPool6p86_pool86_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0224 : BasePool := (.leaf ⟨((6535, 4060, 3020), (-1540,
    -3103, 7504), (4820, -6496, -1697)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0225 : BasePool := (.leaf ⟨((-6143, 3380, -4376), (-5300,
    -1735, 6100), (1576, 7340, 3457)), 3, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0226 : BasePool := (.node gPool6p86_pool86_part_0224
    gPool6p86_pool86_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0227 : BasePool := (.node gPool6p86_pool86_part_0223
    gPool6p86_pool86_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0228 : BasePool := (.leaf ⟨((-5887, 4084, -4120), (5684,
    2887, -5260), (-1160, -6580, -4865)), 3,
    1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0229 : BasePool := (.leaf ⟨((-4535, -4640, -5120),
    (-4640,
    6583, -1856), (5120, 1856, -6217)), 1, 5,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0230 : BasePool := (.node gPool6p86_pool86_part_0228
    gPool6p86_pool86_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0231 : BasePool := (.leaf ⟨((-4865, -3512, -5684),
    (-6520,
    959, 4988), (-1460, 7420, -3335)), 1,
    6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0232 : BasePool := (.leaf ⟨((-2785, -3140, -7120), (6940,
    -4423, -764), (-3520, -6236, 4127)), 3, 5,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0233 : BasePool := (.node gPool6p86_pool86_part_0231
    gPool6p86_pool86_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0234 : BasePool := (.node gPool6p86_pool86_part_0230
    gPool6p86_pool86_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0235 : BasePool := (.node gPool6p86_pool86_part_0227
    gPool6p86_pool86_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0236 : BasePool := (.leaf ⟨((185, 6292, -5356), (-3380,
    -4831, -5792), (-7540,
    2320, 2465)), 3, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0237 : BasePool := (.leaf ⟨((-4025, 6500, 3140), (-572,
    -3871, 7280), (7196, 3328,
    2335)), 4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0238 : BasePool := (.node gPool6p86_pool86_part_0236
    gPool6p86_pool86_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0239 : BasePool := (.leaf ⟨((-4279, 6160, 3472), (-3472,
    1705, -7304), (-6160,
    -5240, 1705)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0240 : BasePool := (.leaf ⟨((6185, 160, -5480), (-1504,
    -7895, -1928), (-5272, 2440,
    -5879)), 4, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0241 : BasePool := (.node gPool6p86_pool86_part_0239
    gPool6p86_pool86_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0242 : BasePool := (.node gPool6p86_pool86_part_0238
    gPool6p86_pool86_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0243 : BasePool := (.leaf ⟨((6905, -1340, -4340), (1988,
    -6209, 5080),
    (-4084, -5288, -4865)), 4, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0244 : BasePool := (.leaf ⟨((5761, -3448, 4820), (-5080,
    -6335, 1540),
    (3052, -4036, -6535)), 4, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0245 : BasePool := (.node gPool6p86_pool86_part_0243
    gPool6p86_pool86_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0246 : BasePool := (.leaf ⟨((-5335, 6280, 640), (1912,
    809,
    8000),
    (6016, 5312, -1975)), 4, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0247 : BasePool := (.leaf ⟨((-2873, 2236, 7420), (-5764,
    4673, -3640),
    (-5180, -6440, -65)), 1, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0248 : BasePool := (.node gPool6p86_pool86_part_0246
    gPool6p86_pool86_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0249 : BasePool := (.node gPool6p86_pool86_part_0245
    gPool6p86_pool86_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0250 : BasePool := (.node gPool6p86_pool86_part_0242
    gPool6p86_pool86_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0251 : BasePool := (.node gPool6p86_pool86_part_0235
    gPool6p86_pool86_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0252 : BasePool := (.node gPool6p86_pool86_part_0220
    gPool6p86_pool86_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0253 : BasePool := (.node gPool6p86_pool86_part_0189
    gPool6p86_pool86_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0254 : BasePool := (.node gPool6p86_pool86_part_0126
    gPool6p86_pool86_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0255 : BasePool := (.leaf ⟨((-5897, 3640, 4504), (-3080,
    -7415, 1960), (4904, -280, 6647)), 1, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0256 : BasePool := (.leaf ⟨((-3839, -2552, 6860), (1960,
    7105, 3740), (-7052, 3364, -2695)), 2, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0257 : BasePool := (.node gPool6p86_pool86_part_0255
    gPool6p86_pool86_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0258 : BasePool := (.leaf ⟨((-1961, -6320, 4952), (5552,
    2615, 5536), (-5800, 4640, 3625)), 2, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0259 : BasePool := (.leaf ⟨((3937, -860, -7216), (-5060,
    -6215, -2020), (-5216, 5380, -3487)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0260 : BasePool := (.node gPool6p86_pool86_part_0258
    gPool6p86_pool86_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0261 : BasePool := (.node gPool6p86_pool86_part_0257
    gPool6p86_pool86_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0262 : BasePool := (.leaf ⟨((6559, 640, 4988), (-4688,
    3745,
    5684), (-1820, -7340, 3335)), 2, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0263 : BasePool := (.leaf ⟨((-7511, -2552, -2320),
    (-1400,
    -2825, 7640), (-3152, 7336, 2135)), 2, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0264 : BasePool := (.node gPool6p86_pool86_part_0262
    gPool6p86_pool86_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0265 : BasePool := (.leaf ⟨((6209, 5288, -1340), (-5080,
    4865, -4340), (-1988, 4084, 6905)), 2, 4, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0266 : BasePool := (.leaf ⟨((-4865, -4568, -4876), (6680,
    -3199, -3668), (140, -6100, 5575)), 2, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0267 : BasePool := (.node gPool6p86_pool86_part_0265
    gPool6p86_pool86_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0268 : BasePool := (.node gPool6p86_pool86_part_0264
    gPool6p86_pool86_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0269 : BasePool := (.node gPool6p86_pool86_part_0261
    gPool6p86_pool86_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0270 : BasePool := (.leaf ⟨((-4105, 3160, 6440), (5992,
    -2569, 5080), (3944, 7192,
    -1015)), 3, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0271 : BasePool := (.leaf ⟨((-6209, 1988, 5080), (1340,
    -6905, 4340), (5288, 4084, 4865)),
    3, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0272 : BasePool := (.node gPool6p86_pool86_part_0270
    gPool6p86_pool86_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0273 : BasePool := (.leaf ⟨((6817, 4640, 556), (-1040,
    2465,
    -7820), (-4556, 6380, 2617)),
    3, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0274 : BasePool := (.leaf ⟨((-4831, -4460, -5008),
    (-5708,
    -505, 5956), (-3520, 6940, -2785)), 3, 2,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0275 : BasePool := (.node gPool6p86_pool86_part_0273
    gPool6p86_pool86_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0276 : BasePool := (.node gPool6p86_pool86_part_0272
    gPool6p86_pool86_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0277 : BasePool := (.leaf ⟨((-8225, -640, -500), (-784,
    7585, 3188), (212, 3220, -7609)),
    3, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0278 : BasePool := (.leaf ⟨((-8135, 1460, -20), (724,
    3935,
    -7232), (-1268, -7120, -4001)), 3, 3,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0279 : BasePool := (.node gPool6p86_pool86_part_0277
    gPool6p86_pool86_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0280 : BasePool := (.leaf ⟨((553, -5080, 6496), (7640,
    -2135, -2320), (3104, 6160, 4553)), 3, 3,
    6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0281 : BasePool := (.leaf ⟨((4537, 6884, 580), (5884,
    -3487,
    -4640), (-3620, 2960, -6815)), 3, 4, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0282 : BasePool := (.node gPool6p86_pool86_part_0280
    gPool6p86_pool86_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0283 : BasePool := (.node gPool6p86_pool86_part_0279
    gPool6p86_pool86_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0284 : BasePool := (.node gPool6p86_pool86_part_0276
    gPool6p86_pool86_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0285 : BasePool := (.node gPool6p86_pool86_part_0269
    gPool6p86_pool86_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0286 : BasePool := (.leaf ⟨((6265, -2212, -4916), (-5380,
    -3041, -5488),
    (-340, 7360, -3745)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0287 : BasePool := (.leaf ⟨((7585, 3188, 784), (-3220,
    7609,
    212), (-640,
    -500, 8225)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0288 : BasePool := (.node gPool6p86_pool86_part_0286
    gPool6p86_pool86_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0289 : BasePool := (.leaf ⟨((-7265, 3200, -2300), (3760,
    7073, -2036), (1180,
    -2836, -7673)), 3, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0290 : BasePool := (.leaf ⟨((7105, 2552, 3364), (1960,
    3839,
    -7052), (-3740, 6860,
    2695)), 3, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0291 : BasePool := (.node gPool6p86_pool86_part_0289
    gPool6p86_pool86_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0292 : BasePool := (.node gPool6p86_pool86_part_0288
    gPool6p86_pool86_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0293 : BasePool := (.leaf ⟨((-4345, -6692, 2156), (4060,
    -319, 7192),
    (-5740, 4840, 3455)), 3, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0294 : BasePool := (.leaf ⟨((2519, 7192, -3200), (-1000,
    3625, 7360), (7808,
    -1856, 1975)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0295 : BasePool := (.node gPool6p86_pool86_part_0293
    gPool6p86_pool86_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0296 : BasePool := (.leaf ⟨((-8263, -140, -116), (140,
    -1535, -8120), (116,
    -8120, 1537)), 4, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0297 : BasePool := (.leaf ⟨((3031, 6680, -3808), (-7192,
    1015, -3944), (-2720, 4760,
    6185)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0298 : BasePool := (.node gPool6p86_pool86_part_0296
    gPool6p86_pool86_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0299 : BasePool := (.node gPool6p86_pool86_part_0295
    gPool6p86_pool86_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0300 : BasePool := (.node gPool6p86_pool86_part_0292
    gPool6p86_pool86_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0301 : BasePool := (.leaf ⟨((-6185, 4640, -2920), (-5216,
    -3625,
    5288), (1688, 5800, 5641)), 4, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0302 : BasePool := (.leaf ⟨((-6815, 4640, -580), (1616,
    1375, -7988),
    (-4388, -6700, -2041)), 4, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0303 : BasePool := (.node gPool6p86_pool86_part_0301
    gPool6p86_pool86_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0304 : BasePool := (.leaf ⟨((6535, -4060, 3020), (1540,
    -3103,
    -7504), (4820, 6496, -1697)), 4, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0305 : BasePool := (.leaf ⟨((-3625, 3928, 6304), (-5800,
    -5879, 328),
    (4640, -4280, 5335)), 4, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0306 : BasePool := (.node gPool6p86_pool86_part_0304
    gPool6p86_pool86_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0307 : BasePool := (.node gPool6p86_pool86_part_0303
    gPool6p86_pool86_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0308 : BasePool := (.leaf ⟨((-5945, 4676, 3332), (4060,
    6815,
    -2320), (-4060, -32, -7199)), 4, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0309 : BasePool := (.leaf ⟨((-7937, -1460, 1784), (-1420,
    8135, 340),
    (-1816, 20, -8063)), 2, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0310 : BasePool := (.node gPool6p86_pool86_part_0308
    gPool6p86_pool86_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0311 : BasePool := (.leaf ⟨((-7777, -2020, 1936), (1540,
    -7865,
    -2020), (2336, -1540, 7777)), 2, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0312 : BasePool := (.leaf ⟨((-7865, 2020, -1540), (1540,
    7777, 2336),
    (2020, 1936, -7777)), 2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0313 : BasePool := (.node gPool6p86_pool86_part_0311
    gPool6p86_pool86_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0314 : BasePool := (.node gPool6p86_pool86_part_0310
    gPool6p86_pool86_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0315 : BasePool := (.node gPool6p86_pool86_part_0307
    gPool6p86_pool86_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0316 : BasePool := (.node gPool6p86_pool86_part_0300
    gPool6p86_pool86_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0317 : BasePool := (.node gPool6p86_pool86_part_0285
    gPool6p86_pool86_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0318 : BasePool := (.leaf ⟨((6919,
    3892, 2300), (340, 3745, -7360), (-4508, 6256, 2975)), 2, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0319 : BasePool := (.leaf ⟨((-479, -8128,
    -1420), (8240, -545, 340), (-428, -1396, 8135)), 4, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0320 : BasePool := (.node gPool6p86_pool86_part_0318
    gPool6p86_pool86_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0321 : BasePool := (.leaf ⟨((-841, -7888,
    2320), (-3760, -1705, -7160), (7312, -1784, -3415)), 2, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0322 : BasePool := (.leaf ⟨((127, -20,
    -8264), (2540, 7865, 20), (7864, -2540, 127)), 1, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0323 : BasePool := (.node gPool6p86_pool86_part_0321
    gPool6p86_pool86_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0324 : BasePool := (.node gPool6p86_pool86_part_0320
    gPool6p86_pool86_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0325 : BasePool := (.leaf ⟨((-2015,
    -1760, 7820), (7664, -2785, 1348), (2348, 7580, 2311)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0326 : BasePool := (.leaf ⟨((-6815, -3248,
    -3364), (-1120, -4639, 6748), (-4540, 6020, 3385)), 2, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0327 : BasePool := (.node gPool6p86_pool86_part_0325
    gPool6p86_pool86_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0328 : BasePool := (.leaf ⟨((2465,
    -7052, -3536), (6380, 3961, -3452), (4640, -1700, 6625)), 4, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0329 : BasePool := (.leaf ⟨((6457, 4924,
    -1540), (-4676, 4543, -5080), (-2180, 4840, 6335)), 2, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0330 : BasePool := (.node gPool6p86_pool86_part_0328
    gPool6p86_pool86_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0331 : BasePool := (.node gPool6p86_pool86_part_0327
    gPool6p86_pool86_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0332 : BasePool := (.node gPool6p86_pool86_part_0324
    gPool6p86_pool86_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0333 : BasePool := (.leaf ⟨((-6817, -4556, -1040), (-556,
    2617, -7820), (4640, -6380, -2465)), 4, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0334 : BasePool := (.leaf ⟨((-3871, 7280, 572), (-3328,
    -2335, 7196), (6500, 3140, 4025)), 1, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0335 : BasePool := (.node gPool6p86_pool86_part_0333
    gPool6p86_pool86_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0336 : BasePool := (.leaf ⟨((-1697, 7504, -3020), (-6496,
    -3103, -4060), (-4820, 1540, 6535)), 1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0337 : BasePool := (.leaf ⟨((5975, 4400, -3640), (-5008,
    6569, -280), (2744, 2408, 7415)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0338 : BasePool := (.node gPool6p86_pool86_part_0336
    gPool6p86_pool86_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0339 : BasePool := (.node gPool6p86_pool86_part_0335
    gPool6p86_pool86_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0340 : BasePool := (.leaf ⟨((-2551, -5032, -6040), (-680,
    -6185, 5440), (-7832, 2176, 1495)), 1, 4,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0341 : BasePool := (.leaf ⟨((-4865, -5684, -3512),
    (-1460,
    -3335, 7420), (-6520, 4988, 959)), 1, 5, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0342 : BasePool := (.node gPool6p86_pool86_part_0340
    gPool6p86_pool86_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0343 : BasePool := (.leaf ⟨((185, 6020, 5660), (-220,
    5663,
    -6016), (-8260, -16, 287)), 1, 5, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0344 : BasePool := (.leaf ⟨((7225, -116, 4012), (3860,
    2465,
    -6880), (-1100, 7888, 2209)), 1, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0345 : BasePool := (.node gPool6p86_pool86_part_0343
    gPool6p86_pool86_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0346 : BasePool := (.node gPool6p86_pool86_part_0342
    gPool6p86_pool86_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0347 : BasePool := (.node gPool6p86_pool86_part_0339
    gPool6p86_pool86_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0348 : BasePool := (.node gPool6p86_pool86_part_0332
    gPool6p86_pool86_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0349 : BasePool := (.leaf ⟨((-5975, -5576, -1232),
    (-3640,
    2345, 7040), (-4400, 5632,
    -4151)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0350 : BasePool := (.leaf ⟨((-3487, -7216, 2020), (5216,
    -3937, -5060), (5380, -860,
    6215)), 2, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0351 : BasePool := (.node gPool6p86_pool86_part_0349
    gPool6p86_pool86_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0352 : BasePool := (.leaf ⟨((185, 4004, 7228), (-8060,
    -1505, 1040), (1820, -7072,
    3871)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0353 : BasePool := (.leaf ⟨((5975, -4400, -3640), (5008,
    6569, 280), (2744, -2408, 7415)),
    3, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0354 : BasePool := (.node gPool6p86_pool86_part_0352
    gPool6p86_pool86_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0355 : BasePool := (.node gPool6p86_pool86_part_0351
    gPool6p86_pool86_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0356 : BasePool := (.leaf ⟨((-2785, 6940, -3520), (-5956,
    505, 5708), (5008, 4460,
    4831)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0357 : BasePool := (.leaf ⟨((673, -6964, -4400), (-1964,
    -4423, 6700), (-8000, 500,
    -2015)), 3, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0358 : BasePool := (.node gPool6p86_pool86_part_0356
    gPool6p86_pool86_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0359 : BasePool := (.leaf ⟨((1271, -7928, -1960), (-8120,
    -1015, -1160), (872,
    2104, -7945)), 3, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0360 : BasePool := (.leaf ⟨((7585, 2912, 1516), (-3280,
    6559, 3812), (140, -4100,
    7175)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0361 : BasePool := (.node gPool6p86_pool86_part_0359
    gPool6p86_pool86_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0362 : BasePool := (.node gPool6p86_pool86_part_0358
    gPool6p86_pool86_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0363 : BasePool := (.node gPool6p86_pool86_part_0355
    gPool6p86_pool86_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0364 : BasePool := (.leaf ⟨((265, -8200, 1000), (7160,
    727,
    4064),
    (-4120, 736, 7127)), 3, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0365 : BasePool := (.leaf ⟨((-2887, 6700, -3884), (-2540,
    -4735, -6280),
    (-7316, -1000, 3713)), 4, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0366 : BasePool := (.node gPool6p86_pool86_part_0364
    gPool6p86_pool86_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0367 : BasePool := (.leaf ⟨((-2057, 7976, 680), (6376,
    2057,
    -4840), (-4840, -680, -6665)), 4, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0368 : BasePool := (.leaf ⟨((5281, 692, 6320), (-4780,
    -4985, 4540),
    (4192, -6556, -2785)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0369 : BasePool := (.node gPool6p86_pool86_part_0367
    gPool6p86_pool86_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0370 : BasePool := (.node gPool6p86_pool86_part_0366
    gPool6p86_pool86_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0371 : BasePool := (.leaf ⟨((-7465, -1760, -3080),
    (-1760,
    -4393, 6776), (-3080, 6776, 3593)), 4, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0372 : BasePool := (.leaf ⟨((4985, 2500, 6100), (5860,
    1823,
    -5536), (-3020, 7664, -673)), 4, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0373 : BasePool := (.node gPool6p86_pool86_part_0371
    gPool6p86_pool86_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0374 : BasePool := (.leaf ⟨((2465, 7216, -3188), (4640,
    1375, 6700), (6380, -3788, -3641)), 4, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0375 : BasePool := (.leaf ⟨((2569, 7192, 3160), (5080,
    1015,
    -6440), (-5992, 3944, -4105)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0376 : BasePool := (.node gPool6p86_pool86_part_0374
    gPool6p86_pool86_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0377 : BasePool := (.node gPool6p86_pool86_part_0373
    gPool6p86_pool86_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0378 : BasePool := (.node gPool6p86_pool86_part_0370
    gPool6p86_pool86_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0379 : BasePool := (.node gPool6p86_pool86_part_0363
    gPool6p86_pool86_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0380 : BasePool := (.node gPool6p86_pool86_part_0348
    gPool6p86_pool86_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0381 : BasePool := (.node gPool6p86_pool86_part_0317
    gPool6p86_pool86_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0382 : BasePool := (.leaf ⟨((8225, -556, -592), (-140,
    -6905, 4540), (-800, -4508, -6881)), 1, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0383 : BasePool := (.leaf ⟨((-3905, -7228, 904), (-1340,
    1721, 7972), (-7160, 3620, -1985)), 3, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0384 : BasePool := (.node gPool6p86_pool86_part_0382
    gPool6p86_pool86_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0385 : BasePool := (.leaf ⟨((8135, -1180, -860), (1340,
    7967, 1744), (580, -1856, 8033)), 2, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0386 : BasePool := (.leaf ⟨((1375, 5204, -6272), (-6860,
    -2695, -3740), (-4400, 5828, 3871)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0387 : BasePool := (.node gPool6p86_pool86_part_0385
    gPool6p86_pool86_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0388 : BasePool := (.node gPool6p86_pool86_part_0384
    gPool6p86_pool86_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0389 : BasePool := (.leaf ⟨((-1535, -4984, 6412), (-4760,
    -4735, -4820), (6580, -4588, -1991)), 3, 6, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0390 : BasePool := (.leaf ⟨((7423, 2360, -2764), (-2920,
    7615, -1340), (2164, 2180, 7673)), 4, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0391 : BasePool := (.node gPool6p86_pool86_part_0389
    gPool6p86_pool86_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0392 : BasePool := (.leaf ⟨((1375, -6272, -5204), (-4400,
    3871, -5828), (6860, 3740, -2695)), 1, 6, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0393 : BasePool := (.leaf ⟨((3935, 7244, 592), (6740,
    -3385,
    -3380), (-2720, 2092, -7519)), 2, 5, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0394 : BasePool := (.node gPool6p86_pool86_part_0392
    gPool6p86_pool86_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0395 : BasePool := (.node gPool6p86_pool86_part_0391
    gPool6p86_pool86_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0396 : BasePool := (.node gPool6p86_pool86_part_0388
    gPool6p86_pool86_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0397 : BasePool := (.leaf ⟨((3335, 6380, 4060), (7340,
    -1663, -3416), (-1820, 4984,
    -6337)), 2, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0398 : BasePool := (.leaf ⟨((-3871, -4400, 5828), (-6272,
    -1375, -5204), (3740, -6860,
    -2695)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0399 : BasePool := (.node gPool6p86_pool86_part_0397
    gPool6p86_pool86_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0400 : BasePool := (.leaf ⟨((5975, -1232, -5576), (-4400,
    4151, -5632), (3640,
    7040, 2345)), 4, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0401 : BasePool := (.leaf ⟨((-6983, -2156, -3860), (844,
    6433, -5120), (4340, -4720,
    -5215)), 1, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0402 : BasePool := (.node gPool6p86_pool86_part_0400
    gPool6p86_pool86_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0403 : BasePool := (.node gPool6p86_pool86_part_0399
    gPool6p86_pool86_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0404 : BasePool := (.leaf ⟨((3655, 5860, 4540), (2428,
    -5729, 5440), (7004,
    -1072, -4255)), 1, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0405 : BasePool := (.leaf ⟨((-4703, 6304, 2540), (-4304,
    -5153, 4820), (5260,
    1420, 6215)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0406 : BasePool := (.node gPool6p86_pool86_part_0404
    gPool6p86_pool86_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0407 : BasePool := (.leaf ⟨((-4735, -5960, -3220), (1736,
    -4865, 6452),
    (-6548, 3020, 4039)), 3, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0408 : BasePool := (.leaf ⟨((-6559, -4988, -640), (1820,
    -3335, 7340),
    (-4688, 5684, 3745)), 3, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0409 : BasePool := (.node gPool6p86_pool86_part_0407
    gPool6p86_pool86_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0410 : BasePool := (.node gPool6p86_pool86_part_0406
    gPool6p86_pool86_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0411 : BasePool := (.node gPool6p86_pool86_part_0403
    gPool6p86_pool86_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0412 : BasePool := (.node gPool6p86_pool86_part_0396
    gPool6p86_pool86_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0413 : BasePool := (.leaf ⟨((2465, -3536,
    -7052), (4640, 6625, -1700), (6380, -3452, 3961)), 4, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0414 : BasePool := (.leaf ⟨((-673, 4400, 6964),
    (8000, 2015, -500), (-1964, 6700, -4423)), 2, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0415 : BasePool := (.node gPool6p86_pool86_part_0413
    gPool6p86_pool86_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0416 : BasePool := (.leaf ⟨((7367, 3140, -2044),
    (-1180, -2335, -7840), (-3556, 7280, -1633)), 1, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0417 : BasePool := (.leaf ⟨((2689, 6280, -4652),
    (6152, -4735, -2836), (-4820, -2540, -6215)), 1, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0418 : BasePool := (.node gPool6p86_pool86_part_0416
    gPool6p86_pool86_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0419 : BasePool := (.node gPool6p86_pool86_part_0415
    gPool6p86_pool86_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0420 : BasePool := (.leaf ⟨((-6983,
    -3860, -2156), (4340, -5215, -4720), (844, -5120, 6433)), 1, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0421 : BasePool := (.leaf ⟨((8057, 1460,
    1124), (-1780, 4865, 6440), (476, -6520, 5057)), 1, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0422 : BasePool := (.node gPool6p86_pool86_part_0420
    gPool6p86_pool86_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0423 : BasePool := (.leaf ⟨((-2785,
    -2332, 7424), (580, 7801, 2668), (-7760, 1420, -2465)), 1, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0424 : BasePool := (.leaf ⟨((1025, 5684,
    5912), (140, 5945, -5740), (-8200, 812, 641)), 1, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0425 : BasePool := (.node gPool6p86_pool86_part_0423
    gPool6p86_pool86_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0426 : BasePool := (.node gPool6p86_pool86_part_0422
    gPool6p86_pool86_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0427 : BasePool := (.node gPool6p86_pool86_part_0419
    gPool6p86_pool86_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0428 : BasePool := (.leaf ⟨((2785, 6940, 3520), (-3140,
    4423, -6236), (-7120, 764, 4127)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0429 : BasePool := (.leaf ⟨((-377, 2764, -7780), (-8236,
    -673, 160), (-580, 7760, 2785)), 2, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0430 : BasePool := (.node gPool6p86_pool86_part_0428
    gPool6p86_pool86_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0431 : BasePool := (.leaf ⟨((-1015, 8120, -1160), (-200,
    -1193, -8176), (-8200, -976, 343)), 2, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0432 : BasePool := (.leaf ⟨((-4039, -6452, -3220),
    (-3020,
    4865, -5960), (6548, -1736, -4735)), 3, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0433 : BasePool := (.node gPool6p86_pool86_part_0431
    gPool6p86_pool86_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0434 : BasePool := (.node gPool6p86_pool86_part_0430
    gPool6p86_pool86_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0435 : BasePool := (.leaf ⟨((3193, -7540, -1124), (7060,
    2465, 3520), (-2876, -2320, 7393)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0436 : BasePool := (.leaf ⟨((-5447, -6196, 500), (1196,
    -1697, -8000), (6100, -5200, 2015)), 4, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0437 : BasePool := (.node gPool6p86_pool86_part_0435
    gPool6p86_pool86_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0438 : BasePool := (.leaf ⟨((673, -5536, -6100), (7664,
    -1823, 2500), (-3020, -5860, 4985)), 4, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0439 : BasePool := (.leaf ⟨((199, 5060, -6532), (6532,
    3905,
    3224), (5060, -5240, -3905)), 4, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0440 : BasePool := (.node gPool6p86_pool86_part_0438
    gPool6p86_pool86_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0441 : BasePool := (.node gPool6p86_pool86_part_0437
    gPool6p86_pool86_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0442 : BasePool := (.node gPool6p86_pool86_part_0434
    gPool6p86_pool86_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0443 : BasePool := (.node gPool6p86_pool86_part_0427
    gPool6p86_pool86_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0444 : BasePool := (.node gPool6p86_pool86_part_0412
    gPool6p86_pool86_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0445 : BasePool := (.leaf ⟨((1505, 3196, -7472), (-2140,
    -7175, -3500),
    (-7840, 2572, -479)), 4, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0446 : BasePool := (.leaf ⟨((1345, -5704, 5828), (1240,
    -5695, -5860), (8060,
    1828, -71)), 4, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0447 : BasePool := (.node gPool6p86_pool86_part_0445
    gPool6p86_pool86_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0448 : BasePool := (.leaf ⟨((385, -3244, 7592), (-7660,
    2695, 1540), (-3080,
    -7108, -2881)), 4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0449 : BasePool := (.leaf ⟨((4865, -2440, -6220), (-2744,
    -7745, 892), (-6092, 1540,
    -5369)), 1, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0450 : BasePool := (.node gPool6p86_pool86_part_0448
    gPool6p86_pool86_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0451 : BasePool := (.node gPool6p86_pool86_part_0447
    gPool6p86_pool86_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0452 : BasePool := (.leaf ⟨((-385, -6380, -5240), (812,
    5191, -6380),
    (8216, -812, 385)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0453 : BasePool := (.leaf ⟨((2113, 6184, -5060), (-7816,
    2687, 20), (1660, 4780,
    6535)), 1, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0454 : BasePool := (.node gPool6p86_pool86_part_0452
    gPool6p86_pool86_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0455 : BasePool := (.leaf ⟨((-7105, 3812, -1816), (4060,
    5191, -4988), (-1160,
    -5180, -6335)), 1, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0456 : BasePool := (.leaf ⟨((3913, -3440, 6416), (7280,
    1865, -3440), (-16, 7280,
    3913)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0457 : BasePool := (.node gPool6p86_pool86_part_0455
    gPool6p86_pool86_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0458 : BasePool := (.node gPool6p86_pool86_part_0454
    gPool6p86_pool86_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0459 : BasePool := (.node gPool6p86_pool86_part_0451
    gPool6p86_pool86_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0460 : BasePool := (.leaf ⟨((-6625, 2428, -4304), (1700,
    7879,
    1828), (4640, 580, -6815)), 4, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0461 : BasePool := (.leaf ⟨((5545, -2792, 5456), (-4840,
    2519, 6208),
    (-3760, -7360, 55)), 2, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0462 : BasePool := (.node gPool6p86_pool86_part_0460
    gPool6p86_pool86_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0463 : BasePool := (.leaf ⟨((-193, 7400, -3676), (-7160,
    -1985,
    -3620), (-4124, 3100, 6457)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0464 : BasePool := (.leaf ⟨((-263, -3284, 7580), (-8084,
    1663, 440),
    (-1700, -7400, -3265)), 2, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0465 : BasePool := (.node gPool6p86_pool86_part_0463
    gPool6p86_pool86_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0466 : BasePool := (.node gPool6p86_pool86_part_0462
    gPool6p86_pool86_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0467 : BasePool := (.leaf ⟨((-2519, -7592, -2080), (5720,
    -265, -5960), (5408, -3256, 5335)), 2, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0468 : BasePool := (.leaf ⟨((2015, -5200, 6100), (2720,
    -5473,
    -5564), (7540, 3364, 377)), 2, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0469 : BasePool := (.node gPool6p86_pool86_part_0467
    gPool6p86_pool86_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0470 : BasePool := (.leaf ⟨((-6335, 1540, -5080), (-2180,
    6457,
    4676), (4840, 4924, -4543)), 2, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0471 : BasePool := (.leaf ⟨((1375, -7988, 1616), (-6700,
    -2041,
    -4388), (4640, -580, -6815)), 2, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0472 : BasePool := (.node gPool6p86_pool86_part_0470
    gPool6p86_pool86_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0473 : BasePool := (.node gPool6p86_pool86_part_0469
    gPool6p86_pool86_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0474 : BasePool := (.node gPool6p86_pool86_part_0466
    gPool6p86_pool86_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0475 : BasePool := (.node gPool6p86_pool86_part_0459
    gPool6p86_pool86_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0476 : BasePool := (.leaf ⟨((6457,
    -1540, 4924), (-2180, 6335, 4840), (-4676, -5080, 4543)), 3, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0477 : BasePool := (.leaf ⟨((-2825,
    -7336, -2552), (7640, -2135, -2320), (1400, -3152, 7511)), 3, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0478 : BasePool := (.node gPool6p86_pool86_part_0476
    gPool6p86_pool86_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0479 : BasePool := (.leaf ⟨((3625, -6304, -3928), (4640,
    5335, -4280), (5800, -328, 5879)), 4, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0480 : BasePool := (.leaf ⟨((-4535, -3616, 5888), (4640,
    3625, 5800), (-5120, 6488, 41)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0481 : BasePool := (.node gPool6p86_pool86_part_0479
    gPool6p86_pool86_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0482 : BasePool := (.node gPool6p86_pool86_part_0478
    gPool6p86_pool86_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0483 : BasePool := (.leaf ⟨((7105, -472, 4196), (1160,
    -7679, -2828), (4060, 3020, -6535)), 4, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0484 : BasePool := (.leaf ⟨((1697, -5200, -6196), (8000,
    2015, 500), (1196, -6100, 5447)), 1, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0485 : BasePool := (.node gPool6p86_pool86_part_0483
    gPool6p86_pool86_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0486 : BasePool := (.leaf ⟨((3385, -6740, 3380), (-20,
    -3713, -7384), (7540, 3016, -1537)), 2, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0487 : BasePool := (.leaf ⟨((4985, -2500, 6100), (4540,
    6847, -904), (-4780, 3896, 5503)), 2, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0488 : BasePool := (.node gPool6p86_pool86_part_0486
    gPool6p86_pool86_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0489 : BasePool := (.node gPool6p86_pool86_part_0485
    gPool6p86_pool86_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0490 : BasePool := (.node gPool6p86_pool86_part_0482
    gPool6p86_pool86_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0491 : BasePool := (.leaf ⟨((-4553, -6880, -496), (-4640,
    2615, 6320), (-5104, 3760, -5303)), 4, 3,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0492 : BasePool := (.leaf ⟨((-991, 2260, 7888), (-7412,
    -3655, 116), (3520, -7060, 2465)), 4, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0493 : BasePool := (.node gPool6p86_pool86_part_0491
    gPool6p86_pool86_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0494 : BasePool := (.leaf ⟨((263, 3284, 7580), (-8084,
    1663,
    -440), (-1700, -7400, 3265)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0495 : BasePool := (.leaf ⟨((4105, 7048, -1336), (440,
    1289,
    8152), (7160, -4120, 265)), 2, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0496 : BasePool := (.node gPool6p86_pool86_part_0494
    gPool6p86_pool86_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0497 : BasePool := (.node gPool6p86_pool86_part_0493
    gPool6p86_pool86_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0498 : BasePool := (.leaf ⟨((7295, 3352, -1964), (-3160,
    2689, -7148), (-2260, 7060, 3655)), 4, 5, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0499 : BasePool := (.leaf ⟨((2335, -6980, 3760), (-7708,
    -1081, 2780), (-1856, -4292, -6815)), 1, 4, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0500 : BasePool := (.node gPool6p86_pool86_part_0498
    gPool6p86_pool86_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0501 : BasePool := (.leaf ⟨((4831, -5708, 3520), (4460,
    -505, -6940), (5008, 5956, 2785)), 1, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0502 : BasePool := (.leaf ⟨((7295, -3352, 1964), (3160,
    2689, -7148), (2260, 7060, 3655)), 1, 5, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0503 : BasePool := (.node gPool6p86_pool86_part_0501
    gPool6p86_pool86_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0504 : BasePool := (.node gPool6p86_pool86_part_0500
    gPool6p86_pool86_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0505 : BasePool := (.node gPool6p86_pool86_part_0497
    gPool6p86_pool86_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0506 : BasePool := (.node gPool6p86_pool86_part_0490
    gPool6p86_pool86_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0507 : BasePool := (.node gPool6p86_pool86_part_0475
    gPool6p86_pool86_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0508 : BasePool := (.node gPool6p86_pool86_part_0444
    gPool6p86_pool86_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0509 : BasePool := (.node gPool6p86_pool86_part_0381
    gPool6p86_pool86_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p86_pool86_part_0510 : BasePool := (.node gPool6p86_pool86_part_0254
    gPool6p86_pool86_part_0509)

/-- Generated certificate root. -/
noncomputable def pool86 : BasePool := gPool6p86_pool86_part_0510

theorem pool86_ok : poolValid 19 29 dirs19 dirs29 pool86 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
