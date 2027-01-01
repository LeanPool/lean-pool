/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p56 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool56` for the quad geo pool6p56 case. -/
noncomputable abbrev gPool6p56_pool56_part_0000 : BasePool := (.leaf ⟨((4729, -5428, -4060), (-6580,
    -4865, -1160), (-1628, 3896, -7105)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0001 : BasePool := (.leaf ⟨((-7337, -3016, -2320), (584,
    4087, -7160), (3760, -6520, -3415)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0002 : BasePool := (.node gPool6p56_pool56_part_0000
    gPool6p56_pool56_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0003 : BasePool := (.leaf ⟨((8159, 1312, -140), (1040,
    -5855, 5740), (812, -5684, -5945)), 4, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0004 : BasePool := (.leaf ⟨((-7511, -3448, 80), (1160,
    -2345,
    7840), (-3248, 7136, 2615)), 4, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0005 : BasePool := (.node gPool6p56_pool56_part_0003
    gPool6p56_pool56_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0006 : BasePool := (.node gPool6p56_pool56_part_0002
    gPool6p56_pool56_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0007 : BasePool := (.leaf ⟨((7367, 3556, 1180),
    (-2044, 1633, 7840), (3140, -7280, 2335)), 4, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0008 : BasePool := (.leaf ⟨((-5335, -5240, 3520),
    (1144, -5335, -6208), (6208, -3520, 4169)), 4, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0009 : BasePool := (.node gPool6p56_pool56_part_0007
    gPool6p56_pool56_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0010 : BasePool := (.leaf ⟨((1543, -7900,
    -1876), (-7780, -1985, 1960), (-2324, 1400, -7807)), 4, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0011 : BasePool := (.leaf ⟨((7969, -2080,
    692), (-2192, -7585, 2444), (20, -2540, -7865)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0012 : BasePool := (.node gPool6p56_pool56_part_0010
    gPool6p56_pool56_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0013 : BasePool := (.node gPool6p56_pool56_part_0009
    gPool6p56_pool56_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0014 : BasePool := (.node gPool6p56_pool56_part_0006
    gPool6p56_pool56_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0015 : BasePool := (.leaf ⟨((-1961, 6320, 4952), (-5552,
    2615, -5536), (-5800, -4640, 3625)), 4, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0016 : BasePool := (.leaf ⟨((-7367, -1180, -3556), (3140,
    2335, -7280), (2044, -7840, -1633)), 4, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0017 : BasePool := (.node gPool6p56_pool56_part_0015
    gPool6p56_pool56_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0018 : BasePool := (.leaf ⟨((-6719, -220, 4808), (-4708,
    -1415, -6644), (1000, -8140, 1025)), 4, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0019 : BasePool := (.leaf ⟨((8159, -140, 1312), (812,
    -5945,
    -5684), (1040, 5740, -5855)), 4, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0020 : BasePool := (.node gPool6p56_pool56_part_0018
    gPool6p56_pool56_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0021 : BasePool := (.node gPool6p56_pool56_part_0017
    gPool6p56_pool56_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0022 : BasePool := (.leaf ⟨((7337, 2320, 3016), (-3760,
    3415, 6520), (584, -7160, 4087)), 4, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0023 : BasePool := (.leaf ⟨((-6433, 4720, -2156), (-5120,
    -5215, 3860), (844, 4340, 6983)), 4, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0024 : BasePool := (.node gPool6p56_pool56_part_0022
    gPool6p56_pool56_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0025 : BasePool := (.leaf ⟨((5161, -4480, -4648), (-448,
    -6185, 5464), (-6440, -3160, -4105)), 4, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0026 : BasePool := (.leaf ⟨((4417, -5380, -4456), (4100,
    6265, -3500), (5656, -340, 6017)), 4, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0027 : BasePool := (.node gPool6p56_pool56_part_0025
    gPool6p56_pool56_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0028 : BasePool := (.node gPool6p56_pool56_part_0024
    gPool6p56_pool56_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0029 : BasePool := (.node gPool6p56_pool56_part_0021
    gPool6p56_pool56_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0030 : BasePool := (.node gPool6p56_pool56_part_0014
    gPool6p56_pool56_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0031 : BasePool := (.leaf ⟨((4423, -3940, -5764), (6980,
    2335, 3760), (-164, -6880,
    4577)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0032 : BasePool := (.leaf ⟨((2209, -6880, -4012), (-7888,
    -2465, -116), (-1100, 3860,
    -7225)), 4, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0033 : BasePool := (.node gPool6p56_pool56_part_0031
    gPool6p56_pool56_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0034 : BasePool := (.leaf ⟨((4417, -4456, -5380), (-5656,
    -6017, 340), (-4100,
    3500, -6265)), 4, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0035 : BasePool := (.leaf ⟨((4865, -3020, -5960), (-6452,
    -4039, -3220), (-1736,
    6548, -4735)), 4, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0036 : BasePool := (.node gPool6p56_pool56_part_0034
    gPool6p56_pool56_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0037 : BasePool := (.node gPool6p56_pool56_part_0033
    gPool6p56_pool56_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0038 : BasePool := (.leaf ⟨((7199, -1532, 3760), (-860,
    6905, 4460),
    (-3968, -4276, 5855)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0039 : BasePool := (.leaf ⟨((-6433, -2156, 4720), (-844,
    -6983, -4340),
    (5120, -3860, 5215)), 4, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0040 : BasePool := (.node gPool6p56_pool56_part_0038
    gPool6p56_pool56_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0041 : BasePool := (.leaf ⟨((5161, -4648, -4480), (6440,
    4105, 3160),
    (448, -5464, 6185)), 4, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0042 : BasePool := (.leaf ⟨((-4423, 5764, 3940), (-164,
    4577, -6880), (-6980,
    -3760, -2335)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0043 : BasePool := (.node gPool6p56_pool56_part_0041
    gPool6p56_pool56_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0044 : BasePool := (.node gPool6p56_pool56_part_0040
    gPool6p56_pool56_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0045 : BasePool := (.node gPool6p56_pool56_part_0037
    gPool6p56_pool56_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0046 : BasePool := (.leaf ⟨((-2135, 1880, 7760), (-2728,
    -7721, 1120), (7504, -2272, 2615)), 4, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0047 : BasePool := (.leaf ⟨((-647, -5404, -6220), (-7004,
    3647, -2440), (4340, 5080, -4865)), 4, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0048 : BasePool := (.node gPool6p56_pool56_part_0046
    gPool6p56_pool56_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0049 : BasePool := (.leaf ⟨((-1015, 8200, -200), (8120,
    1033, 1144), (1160, -56, -8183)), 4, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0050 : BasePool := (.leaf ⟨((-3935, 7232, -724), (-7120,
    -4001,
    -1268), (-1460, 20, 8135)), 4, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0051 : BasePool := (.node gPool6p56_pool56_part_0049
    gPool6p56_pool56_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0052 : BasePool := (.node gPool6p56_pool56_part_0048
    gPool6p56_pool56_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0053 : BasePool := (.leaf ⟨((4105, -5992, 3944), (3160,
    -2569, -7192), (6440, 5080, 1015)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0054 : BasePool := (.leaf ⟨((2615, -7760, 1120), (-80,
    -1207,
    -8176), (7840, 2576, -457)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0055 : BasePool := (.node gPool6p56_pool56_part_0053
    gPool6p56_pool56_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0056 : BasePool := (.leaf ⟨((3335, -7556, -308), (-4060,
    -1505, -7040), (6380, 2992, -4319)), 4, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0057 : BasePool := (.leaf ⟨((3385, -7540, 20), (-3380,
    -1537,
    -7384), (6740, 3016, -3713)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0058 : BasePool := (.node gPool6p56_pool56_part_0056
    gPool6p56_pool56_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0059 : BasePool := (.node gPool6p56_pool56_part_0055
    gPool6p56_pool56_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0060 : BasePool := (.node gPool6p56_pool56_part_0052
    gPool6p56_pool56_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0061 : BasePool := (.node gPool6p56_pool56_part_0045
    gPool6p56_pool56_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0062 : BasePool := (.node gPool6p56_pool56_part_0030
    gPool6p56_pool56_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0063 : BasePool := (.leaf ⟨((-5545, 4456, -4208), (-4840,
    -6665, -680), (-3760, 2008, 7081)), 4, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0064 : BasePool := (.leaf ⟨((-8135, 1268, -724), (-20,
    4001,
    7232), (1460, 7120, -3935)), 4, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0065 : BasePool := (.node gPool6p56_pool56_part_0063
    gPool6p56_pool56_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0066 : BasePool := (.leaf ⟨((-2495, 7496, -2428), (6040,
    3455, 4460), (5060, -428, -6521)), 4, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0067 : BasePool := (.leaf ⟨((4985, -3020, 5860), (6100,
    -673, -5536), (2500, 7664, 1823)), 4, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0068 : BasePool := (.node gPool6p56_pool56_part_0066
    gPool6p56_pool56_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0069 : BasePool := (.node gPool6p56_pool56_part_0065
    gPool6p56_pool56_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0070 : BasePool := (.leaf ⟨((-7105, 1160, 4060), (2552,
    7511, 2320), (-3364, 3248, -6815)), 2, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0071 : BasePool := (.leaf ⟨((3135, 3420, -6840), (3420,
    -7239, -2052), (-6840, -2052, -4161)), 0, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0072 : BasePool := (.node gPool6p56_pool56_part_0070
    gPool6p56_pool56_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0073 : BasePool := (.leaf ⟨((-2785, 7780, -160), (5860,
    1985, -5480), (-5120, -1960, -6185)), 3, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0074 : BasePool := (.leaf ⟨((99, 6618, 4950), (-1782,
    4851,
    -6450), (-8070, -990, 1485)), 0, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0075 : BasePool := (.node gPool6p56_pool56_part_0073
    gPool6p56_pool56_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0076 : BasePool := (.node gPool6p56_pool56_part_0072
    gPool6p56_pool56_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0077 : BasePool := (.node gPool6p56_pool56_part_0069
    gPool6p56_pool56_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0078 : BasePool := (.leaf ⟨((-3935, 4820, 5440), (6740,
    4735, 680), (-2720, 4760, -6185)),
    3, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0079 : BasePool := (.leaf ⟨((-7415, 3080, 1960), (1960,
    -385, 8020), (3080, 7660, -385)), 3, 0,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0080 : BasePool := (.node gPool6p56_pool56_part_0078
    gPool6p56_pool56_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0081 : BasePool := (.leaf ⟨((2835, 7530, -1890), (7434,
    -3213, -1650), (-2238, -1134, -7875)),
    0, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0082 : BasePool := (.leaf ⟨((5139, 5310, 3702), (5970,
    -5715, -90), (2502, 2730, -7389)), 0, 2, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0083 : BasePool := (.node gPool6p56_pool56_part_0081
    gPool6p56_pool56_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0084 : BasePool := (.node gPool6p56_pool56_part_0080
    gPool6p56_pool56_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0085 : BasePool := (.leaf ⟨((6861, 2610, -3798), (3870,
    435,
    7290), (2502, -7830, -861)), 0,
    3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0086 : BasePool := (.leaf ⟨((7533, -1590, 3006), (2106,
    -3555, -7158), (2670, 7290, -2835)), 0, 3, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0087 : BasePool := (.node gPool6p56_pool56_part_0085
    gPool6p56_pool56_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0088 : BasePool := (.leaf ⟨((7395, -2610, -2610), (-3006,
    -867, -7650), (2142, 7794, -1725)), 0, 4,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0089 : BasePool := (.leaf ⟨((6435, -1386, -4998), (-2730,
    -7677, -1386), (-4410, 2730, -6435)), 0, 5, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0090 : BasePool := (.node gPool6p56_pool56_part_0088
    gPool6p56_pool56_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0091 : BasePool := (.node gPool6p56_pool56_part_0087
    gPool6p56_pool56_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0092 : BasePool := (.node gPool6p56_pool56_part_0084
    gPool6p56_pool56_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0093 : BasePool := (.node gPool6p56_pool56_part_0077
    gPool6p56_pool56_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0094 : BasePool := (.leaf ⟨((-6583, 1856, -4640), (-1856,
    6217, 5120),
    (4640, 5120, -4535)), 2, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0095 : BasePool := (.leaf ⟨((-7127, 640, 4136), (-3520,
    -5335, -5240),
    (2264, -6280, 4873)), 2, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0096 : BasePool := (.node gPool6p56_pool56_part_0094
    gPool6p56_pool56_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0097 : BasePool := (.leaf ⟨((-1849, -2260, 7732), (-7468,
    3455,
    -776), (-3020, -7160, -2815)), 2, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0098 : BasePool := (.leaf ⟨((-3103, -1540, 7504), (4060,
    6535,
    3020), (-6496, 4820, -1697)), 2, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0099 : BasePool := (.node gPool6p56_pool56_part_0097
    gPool6p56_pool56_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0100 : BasePool := (.node gPool6p56_pool56_part_0096
    gPool6p56_pool56_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0101 : BasePool := (.leaf ⟨((-3881, -6392, -3520),
    (-7160, 4105, 440), (1408, 3256, -7465)), 2, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0102 : BasePool := (.leaf ⟨((-4225, 2132, -6776), (6100,
    -2951, -4732), (-3640, -7420, -65)), 2, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0103 : BasePool := (.node gPool6p56_pool56_part_0101
    gPool6p56_pool56_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0104 : BasePool := (.leaf ⟨((-5345, 1792, 6044),
    (6160, 3169, 4508), (-1340, 7420, -3385)), 2, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0105 : BasePool := (.leaf ⟨((-5855, -2612, 5216),
    (-4460, -2759, -6388), (3760, -7340, 545)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0106 : BasePool := (.node gPool6p56_pool56_part_0104
    gPool6p56_pool56_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0107 : BasePool := (.node gPool6p56_pool56_part_0103
    gPool6p56_pool56_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0108 : BasePool := (.node gPool6p56_pool56_part_0100
    gPool6p56_pool56_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0109 : BasePool := (.leaf ⟨((5215, 4720, 4340), (-5120,
    6433, -844), (-3860, -2156, 6983)), 2, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0110 : BasePool := (.leaf ⟨((7873, 1820, -1736), (-1820,
    185, -8060), (-1736, 8060, 577)), 3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0111 : BasePool := (.node gPool6p56_pool56_part_0109
    gPool6p56_pool56_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0112 : BasePool := (.leaf ⟨((6583, 4640, -1856), (-4640,
    4535, -5120), (-1856, 5120, 6217)), 3, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0113 : BasePool := (.leaf ⟨((-3881, -3520, -6392), (1408,
    -7465, 3256), (-7160, 440, 4105)), 3, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0114 : BasePool := (.node gPool6p56_pool56_part_0112
    gPool6p56_pool56_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0115 : BasePool := (.node gPool6p56_pool56_part_0111
    gPool6p56_pool56_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0116 : BasePool := (.leaf ⟨((-7127, 4136, 640), (-2264,
    -4873, 6280), (3520, 5240, 5335)), 3, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0117 : BasePool := (.leaf ⟨((1849, -7732, 2260), (-3020,
    -2815, -7160), (7468, 776, -3455)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0118 : BasePool := (.node gPool6p56_pool56_part_0116
    gPool6p56_pool56_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0119 : BasePool := (.leaf ⟨((-3103, 7504, -1540), (6496,
    1697, -4820), (-4060, -3020, -6535)), 3, 4, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0120 : BasePool := (.leaf ⟨((-5345, 6044, 1792), (-1340,
    -3385, 7420), (6160, 4508, 3169)), 3, 5, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0121 : BasePool := (.node gPool6p56_pool56_part_0119
    gPool6p56_pool56_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0122 : BasePool := (.node gPool6p56_pool56_part_0118
    gPool6p56_pool56_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0123 : BasePool := (.node gPool6p56_pool56_part_0115
    gPool6p56_pool56_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0124 : BasePool := (.node gPool6p56_pool56_part_0108
    gPool6p56_pool56_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0125 : BasePool := (.node gPool6p56_pool56_part_0093
    gPool6p56_pool56_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0126 : BasePool := (.node gPool6p56_pool56_part_0062
    gPool6p56_pool56_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0127 : BasePool := (.leaf ⟨((-5855, 5216, -2612), (3760,
    545, -7340), (-4460, -6388, -2759)), 3, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0128 : BasePool := (.leaf ⟨((3335, -308, 7556), (6380,
    -4319,
    -2992), (4060, 7040, -1505)), 3, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0129 : BasePool := (.node gPool6p56_pool56_part_0127
    gPool6p56_pool56_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0130 : BasePool := (.leaf ⟨((4729, 6572, -1660), (-6700,
    4225, -2360), (-1028, 2696, 7745)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0131 : BasePool := (.leaf ⟨((1537, -7384, 3380), (-3016,
    -3713,
    -6740), (7540, 20, -3385)), 4, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0132 : BasePool := (.node gPool6p56_pool56_part_0130
    gPool6p56_pool56_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0133 : BasePool := (.node gPool6p56_pool56_part_0129
    gPool6p56_pool56_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0134 : BasePool := (.leaf ⟨((6847, 3896, -2500), (904,
    -5503, -6100), (-4540, 4780, -4985)), 4, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0135 : BasePool := (.leaf ⟨((1537, 3380, -7384), (7540,
    -3385, 20), (-3016, -6740, -3713)), 4, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0136 : BasePool := (.node gPool6p56_pool56_part_0134
    gPool6p56_pool56_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0137 : BasePool := (.leaf ⟨((4729, -1660, 6572),
    (-1028, 7745, 2696), (-6700, -2360, 4225)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0138 : BasePool := (.leaf ⟨((4553, -4640, 5104), (160,
    6185, 5480), (-6896, -2920, 3497)), 4, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0139 : BasePool := (.node gPool6p56_pool56_part_0137
    gPool6p56_pool56_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0140 : BasePool := (.node gPool6p56_pool56_part_0136
    gPool6p56_pool56_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0141 : BasePool := (.node gPool6p56_pool56_part_0133
    gPool6p56_pool56_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0142 : BasePool := (.leaf ⟨((3647,
    2440, -7004), (-5080, -4865, -4340), (-5404, 6220, -647)), 4, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0143 : BasePool := (.leaf ⟨((5249,
    2668, 5800), (4460, -6905, -860), (4568, 3676, -5825)), 4, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0144 : BasePool := (.node gPool6p56_pool56_part_0142
    gPool6p56_pool56_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0145 : BasePool := (.leaf ⟨((-3455,
    7496, 428), (6040, 2495, 5060), (4460, 2428, -6521)), 4, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0146 : BasePool := (.leaf ⟨((3455, -428,
    -7496), (-4460, 6521, -2428), (6040, 5060, 2495)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0147 : BasePool := (.node gPool6p56_pool56_part_0145
    gPool6p56_pool56_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0148 : BasePool := (.node gPool6p56_pool56_part_0144
    gPool6p56_pool56_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0149 : BasePool := (.leaf ⟨((5215, 6380, -640), (1780,
    -2233, -7756), (-6160, 4756, -2783)), 4, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0150 : BasePool := (.leaf ⟨((-3385, -6740, -3380), (-20,
    3713, -7384), (7540, -3016, -1537)), 4, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0151 : BasePool := (.node gPool6p56_pool56_part_0149
    gPool6p56_pool56_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0152 : BasePool := (.leaf ⟨((6815, 3364, -3248), (4060,
    -7105, 1160), (-2320, -2552, -7511)), 4, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0153 : BasePool := (.leaf ⟨((2755, 190, 7790), (-1102,
    8189,
    190), (-7714, -1102, 2755)), 2, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0154 : BasePool := (.node gPool6p56_pool56_part_0152
    gPool6p56_pool56_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0155 : BasePool := (.node gPool6p56_pool56_part_0151
    gPool6p56_pool56_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0156 : BasePool := (.node gPool6p56_pool56_part_0148
    gPool6p56_pool56_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0157 : BasePool := (.node gPool6p56_pool56_part_0141
    gPool6p56_pool56_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0158 : BasePool := (.leaf ⟨((-377, -7540, 3364), (580,
    3335,
    7540), (-8236, 580, 377)), 3,
    2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0159 : BasePool := (.leaf ⟨((-435, -3870, 7290), (7830,
    2115, 1590), (-2610, 6990, 3555)), 0, 0, 10,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0160 : BasePool := (.node gPool6p56_pool56_part_0158
    gPool6p56_pool56_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0161 : BasePool := (.leaf ⟨((-6815, -3760, -2780),
    (-2320,
    6985, -3760), (4060, -2320, -6815)), 3,
    0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0162 : BasePool := (.leaf ⟨((-4865, -5260, 4120), (-3020,
    -2815, -7160), (5960, -5720, -265)), 3, 0,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0163 : BasePool := (.node gPool6p56_pool56_part_0161
    gPool6p56_pool56_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0164 : BasePool := (.node gPool6p56_pool56_part_0160
    gPool6p56_pool56_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0165 : BasePool := (.leaf ⟨((-5715, -90, -5970), (-2730,
    7389, 2502), (5310, 3702,
    -5139)), 0, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0166 : BasePool := (.leaf ⟨((-2205, 2454, -7578), (-7290,
    2547, 2946), (3210, 7470,
    1485)), 0, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0167 : BasePool := (.node gPool6p56_pool56_part_0165
    gPool6p56_pool56_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0168 : BasePool := (.leaf ⟨((8095, -1616, -412), (160,
    2785,
    -7780), (1660, 7612,
    2759)), 2, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0169 : BasePool := (.leaf ⟨((-4705, 6268, 2624), (5660,
    1849, 5732), (3760, 5060, -5345)),
    3, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0170 : BasePool := (.node gPool6p56_pool56_part_0168
    gPool6p56_pool56_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0171 : BasePool := (.node gPool6p56_pool56_part_0167
    gPool6p56_pool56_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0172 : BasePool := (.node gPool6p56_pool56_part_0164
    gPool6p56_pool56_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0173 : BasePool := (.leaf ⟨((-1375, 6700, -4640), (3788,
    -3641, -6380),
    (-7216, -3188, -2465)), 4, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0174 : BasePool := (.leaf ⟨((-6525, 2610, 4350), (-4350,
    -6525, -2610),
    (2610, -4350, 6525)), 0, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0175 : BasePool := (.node gPool6p56_pool56_part_0173
    gPool6p56_pool56_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0176 : BasePool := (.leaf ⟨((1247, -6380, 5104), (6380,
    -2465,
    -4640), (5104, 4640, 4553)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0177 : BasePool := (.leaf ⟨((1247, 5104, -6380), (-5104,
    -4553, -4640),
    (-6380, 4640, 2465)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0178 : BasePool := (.node gPool6p56_pool56_part_0176
    gPool6p56_pool56_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0179 : BasePool := (.node gPool6p56_pool56_part_0175
    gPool6p56_pool56_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0180 : BasePool := (.leaf ⟨((6003, -5046, -2610), (4350,
    6525,
    -2610), (3654, 522, 7395)), 0, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0181 : BasePool := (.leaf ⟨((-1985, -3100, 7400), (-7900,
    -575, -2360),
    (1400, -7640, -2825)), 4, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0182 : BasePool := (.node gPool6p56_pool56_part_0180
    gPool6p56_pool56_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0183 : BasePool := (.leaf ⟨((1485, -8130, -90), (8070,
    1485,
    -990),
    (990, 90, 8205)), 0, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0184 : BasePool := (.leaf ⟨((1015, -8200, -200), (5800,
    575,
    5860), (-5800, -860,
    5825)), 3, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0185 : BasePool := (.node gPool6p56_pool56_part_0183
    gPool6p56_pool56_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0186 : BasePool := (.node gPool6p56_pool56_part_0182
    gPool6p56_pool56_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0187 : BasePool := (.node gPool6p56_pool56_part_0179
    gPool6p56_pool56_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0188 : BasePool := (.node gPool6p56_pool56_part_0172
    gPool6p56_pool56_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0189 : BasePool := (.node gPool6p56_pool56_part_0157
    gPool6p56_pool56_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0190 : BasePool := (.leaf ⟨((99, -8070, 1782),
    (4950, 1485, 6450), (-6618, 990, 4851)), 0, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0191 : BasePool := (.leaf ⟨((4025, -3860, -6100), (-3316,
    5215, -5488), (6412, 5120, 991)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0192 : BasePool := (.node gPool6p56_pool56_part_0190
    gPool6p56_pool56_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0193 : BasePool := (.leaf ⟨((3335, -1820, -7340), (4988,
    6559, 640), (5684, -4688, 3745)), 4, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0194 : BasePool := (.leaf ⟨((-8225, 140, 800), (-556,
    -6905,
    -4508), (592, -4540, 6881)), 4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0195 : BasePool := (.node gPool6p56_pool56_part_0193
    gPool6p56_pool56_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0196 : BasePool := (.node gPool6p56_pool56_part_0192
    gPool6p56_pool56_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0197 : BasePool := (.leaf ⟨((-3335, 7340, 1820),
    (5684, 3745, -4688), (-4988, -640, -6559)), 4, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0198 : BasePool := (.leaf ⟨((-6647, -280, 4904),
    (1960, 7415, 3080), (-4504, 3640, -5897)), 4, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0199 : BasePool := (.node gPool6p56_pool56_part_0197
    gPool6p56_pool56_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0200 : BasePool := (.leaf ⟨((3169, -6160, 4508),
    (-1792, -5345, -6044), (7420, 1340, -3385)), 4, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0201 : BasePool := (.leaf ⟨((3169, 4508, -6160),
    (-7420, 3385, -1340), (1792, 6044, 5345)), 4, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0202 : BasePool := (.node gPool6p56_pool56_part_0200
    gPool6p56_pool56_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0203 : BasePool := (.node gPool6p56_pool56_part_0199
    gPool6p56_pool56_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0204 : BasePool := (.node gPool6p56_pool56_part_0196
    gPool6p56_pool56_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0205 : BasePool := (.leaf ⟨((2755, 7790, -190), (7714,
    -2755, -1102), (-1102, 190, -8189)), 4, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0206 : BasePool := (.leaf ⟨((-5191, 6380, -812), (-812,
    385,
    8216), (6380, 5240, 385)), 2, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0207 : BasePool := (.node gPool6p56_pool56_part_0205
    gPool6p56_pool56_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0208 : BasePool := (.leaf ⟨((-3871, 6940, 2272), (5572,
    1145, 5996), (4720, 4340, -5215)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0209 : BasePool := (.leaf ⟨((-3839, 5300, 5048), (4852,
    -2425, 6236), (5480, 5860, -1985)), 4, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0210 : BasePool := (.node gPool6p56_pool56_part_0208
    gPool6p56_pool56_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0211 : BasePool := (.node gPool6p56_pool56_part_0207
    gPool6p56_pool56_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0212 : BasePool := (.leaf ⟨((-1495, 6040, 5440), (104,
    5545,
    -6128), (-8128, -1040, -1079)), 4, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0213 : BasePool := (.leaf ⟨((-1, 2920, 7732), (-1432,
    7615,
    -2876), (-8140, -1340, 505)), 4, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0214 : BasePool := (.node gPool6p56_pool56_part_0212
    gPool6p56_pool56_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0215 : BasePool := (.leaf ⟨((-5695, 5860, 1240), (1828,
    71,
    8060), (5704, 5828, -1345)), 4, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0216 : BasePool := (.leaf ⟨((-6815, -1120, -4540), (2320,
    -7777, -1564), (-4060, -2564, 6727)), 4, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0217 : BasePool := (.node gPool6p56_pool56_part_0215
    gPool6p56_pool56_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0218 : BasePool := (.node gPool6p56_pool56_part_0214
    gPool6p56_pool56_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0219 : BasePool := (.node gPool6p56_pool56_part_0211
    gPool6p56_pool56_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0220 : BasePool := (.node gPool6p56_pool56_part_0204
    gPool6p56_pool56_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0221 : BasePool := (.leaf ⟨((319, 7192, -4060), (-8120,
    1015, 1160), (1508, 3944,
    7105)), 2, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0222 : BasePool := (.leaf ⟨((-265, 5960, -5720), (4120,
    -4865, -5260), (-7160, -3020,
    -2815)), 2, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0223 : BasePool := (.node gPool6p56_pool56_part_0221
    gPool6p56_pool56_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0224 : BasePool := (.leaf ⟨((2785, -4540, 6320), (580,
    6815,
    4640), (-7760, -1120,
    2615)), 4, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0225 : BasePool := (.leaf ⟨((-6045, 1674, 5382), (3510,
    7293, 1674), (-4410, 3510,
    -6045)), 0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0226 : BasePool := (.node gPool6p56_pool56_part_0224
    gPool6p56_pool56_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0227 : BasePool := (.node gPool6p56_pool56_part_0223
    gPool6p56_pool56_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0228 : BasePool := (.leaf ⟨((-435, -4698, 6786), (7290,
    -3405, -1890),
    (3870, 5886, 4323)), 0, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0229 : BasePool := (.leaf ⟨((3935, -7120, -1460), (7232,
    4001, -20), (724,
    -1268, 8135)), 2, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0230 : BasePool := (.node gPool6p56_pool56_part_0228
    gPool6p56_pool56_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0231 : BasePool := (.leaf ⟨((185, 8140, -1420), (-6476,
    1025, 5032), (5132,
    1000, 6401)), 3, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0232 : BasePool := (.leaf ⟨((5191, 812, -6380), (-6380,
    -385, -5240), (-812, 8216,
    385)), 3, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0233 : BasePool := (.node gPool6p56_pool56_part_0231
    gPool6p56_pool56_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0234 : BasePool := (.node gPool6p56_pool56_part_0230
    gPool6p56_pool56_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0235 : BasePool := (.node gPool6p56_pool56_part_0227
    gPool6p56_pool56_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0236 : BasePool := (.leaf ⟨((-1495, 5440, 6040), (-8128,
    -1079,
    -1040), (104, -6128, 5545)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0237 : BasePool := (.leaf ⟨((-1, 7732, 2920), (-8140,
    505,
    -1340),
    (-1432, -2876, 7615)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0238 : BasePool := (.node gPool6p56_pool56_part_0236
    gPool6p56_pool56_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0239 : BasePool := (.leaf ⟨((-3871, 2272, 6940), (4720,
    -5215,
    4340), (5572, 5996, 1145)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0240 : BasePool := (.leaf ⟨((377, 7636, -3140), (8236,
    -127,
    680),
    (580, -3160, -7615)), 4, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0241 : BasePool := (.node gPool6p56_pool56_part_0239
    gPool6p56_pool56_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0242 : BasePool := (.node gPool6p56_pool56_part_0238
    gPool6p56_pool56_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0243 : BasePool := (.leaf ⟨((6815, 4540, 1120), (-4060,
    6727, -2564), (-2320, 1564, 7777)), 4, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0244 : BasePool := (.leaf ⟨((-5149, -6118, -2090), (5510,
    -2755, -5510), (3382, -4826, 5795)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0245 : BasePool := (.node gPool6p56_pool56_part_0243
    gPool6p56_pool56_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0246 : BasePool := (.leaf ⟨((2755, 7790, 190), (5510,
    -1805, -5890), (-5510, 2090, -5795)), 3, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0247 : BasePool := (.leaf ⟨((65, -7420, 3640), (8260,
    -65,
    -280), (280, 3640, 7415)), 2, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0248 : BasePool := (.node gPool6p56_pool56_part_0246
    gPool6p56_pool56_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0249 : BasePool := (.node gPool6p56_pool56_part_0245
    gPool6p56_pool56_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0250 : BasePool := (.node gPool6p56_pool56_part_0242
    gPool6p56_pool56_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0251 : BasePool := (.node gPool6p56_pool56_part_0235
    gPool6p56_pool56_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0252 : BasePool := (.node gPool6p56_pool56_part_0220
    gPool6p56_pool56_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0253 : BasePool := (.node gPool6p56_pool56_part_0189
    gPool6p56_pool56_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0254 : BasePool := (.node gPool6p56_pool56_part_0126
    gPool6p56_pool56_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0255 : BasePool := (.leaf ⟨((505, 8140, 1340), (6940,
    -1145,
    4340), (4460, 860, -6905)), 2, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0256 : BasePool := (.leaf ⟨((-575, -8200, -860), (-5800,
    1015, -5800), (5860, 200, -5825)), 3, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0257 : BasePool := (.node gPool6p56_pool56_part_0255
    gPool6p56_pool56_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0258 : BasePool := (.leaf ⟨((2547, 7746, 1350), (6030,
    -2835, 4890), (5046, -522, -6525)), 0, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0259 : BasePool := (.leaf ⟨((-1053, 2946, 7650), (-8190,
    -45, -1110), (-354, -7722, 2925)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0260 : BasePool := (.node gPool6p56_pool56_part_0258
    gPool6p56_pool56_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0261 : BasePool := (.node gPool6p56_pool56_part_0257
    gPool6p56_pool56_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0262 : BasePool := (.leaf ⟨((-2547, -1350, -7746),
    (-5046,
    6525, 522), (6030, 4890, -2835)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0263 : BasePool := (.leaf ⟨((6909, -4230, 1638), (-4410,
    -5565, 4230), (-1062, -4410, -6909)), 0, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0264 : BasePool := (.node gPool6p56_pool56_part_0262
    gPool6p56_pool56_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0265 : BasePool := (.leaf ⟨((3385, 7420, 1340), (-4508,
    3169, -6160), (-6044, 1792, 5345)), 2, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0266 : BasePool := (.leaf ⟨((-2311, 7900, -748), (-4252,
    -575, 7064), (6700, 2360, 4225)), 3, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0267 : BasePool := (.node gPool6p56_pool56_part_0265
    gPool6p56_pool56_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0268 : BasePool := (.node gPool6p56_pool56_part_0264
    gPool6p56_pool56_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0269 : BasePool := (.node gPool6p56_pool56_part_0261
    gPool6p56_pool56_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0270 : BasePool := (.leaf ⟨((1849, 5660, -5732), (6268,
    -4705, -2624), (-5060, -3760,
    -5345)), 3, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0271 : BasePool := (.leaf ⟨((3385, 1340, 7420), (-6044,
    5345, 1792), (-4508, -6160,
    3169)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0272 : BasePool := (.node gPool6p56_pool56_part_0270
    gPool6p56_pool56_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0273 : BasePool := (.leaf ⟨((-3335, -580, -7540), (-2948,
    -7489, 1880), (-6964,
    3448, 2815)), 4, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0274 : BasePool := (.leaf ⟨((-4295, -3940, -5860),
    (-5564,
    -2335, 5648), (-4348, 6880,
    -1439)), 4, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0275 : BasePool := (.node gPool6p56_pool56_part_0273
    gPool6p56_pool56_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0276 : BasePool := (.node gPool6p56_pool56_part_0272
    gPool6p56_pool56_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0277 : BasePool := (.leaf ⟨((-4553, -160, 6896), (4640,
    -6185, 2920),
    (5104, 5480, 3497)), 4, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0278 : BasePool := (.leaf ⟨((3655, -5860, -4540), (6044,
    -575, 5608), (-4292,
    -5800, 4031)), 4, 3, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0279 : BasePool := (.node gPool6p56_pool56_part_0277
    gPool6p56_pool56_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0280 : BasePool := (.leaf ⟨((3655, -4540, -5860), (4292,
    -4031, 5800),
    (-6044, -5608, 575)), 4, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0281 : BasePool := (.leaf ⟨((3583, 844, 7400), (-5044,
    -5767, 3100), (5480,
    -5860, -1985)), 2, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0282 : BasePool := (.node gPool6p56_pool56_part_0280
    gPool6p56_pool56_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0283 : BasePool := (.node gPool6p56_pool56_part_0279
    gPool6p56_pool56_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0284 : BasePool := (.node gPool6p56_pool56_part_0276
    gPool6p56_pool56_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0285 : BasePool := (.node gPool6p56_pool56_part_0269
    gPool6p56_pool56_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0286 : BasePool := (.leaf ⟨((2205, -6510, -4590),
    (3210, 5085, -5670), (7290, -270, 3885)), 0, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0287 : BasePool := (.leaf ⟨((1015, -8120, 1160), (-5800,
    -1537, -5684), (5800, -116, -5887)), 2, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0288 : BasePool := (.node gPool6p56_pool56_part_0286
    gPool6p56_pool56_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0289 : BasePool := (.leaf ⟨((5795, -2090, 5510),
    (-3686, -7315, 1102), (4598, -3230, -6061)), 3, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0290 : BasePool := (.leaf ⟨((-6815, -1120, 4540),
    (-4640, 2615, -6320), (-580, -7760, -2785)), 3, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0291 : BasePool := (.node gPool6p56_pool56_part_0289
    gPool6p56_pool56_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0292 : BasePool := (.node gPool6p56_pool56_part_0288
    gPool6p56_pool56_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0293 : BasePool := (.leaf ⟨((-819,
    -1242, -8130), (7158, -4131, -90), (-4050, -7050, 1485)), 0, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0294 : BasePool := (.leaf ⟨((-99, -8070,
    -1782), (-4950, 1485, -6450), (6618, 990, -4851)), 0, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0295 : BasePool := (.node gPool6p56_pool56_part_0293
    gPool6p56_pool56_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0296 : BasePool := (.leaf ⟨((2547, 6030,
    5046), (7746, -2835, -522), (1350, 4890, -6525)), 0, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0297 : BasePool := (.leaf ⟨((2349, -2610, -7482),
    (-6510, -5085, -270), (-4518, 5970, -3501)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0298 : BasePool := (.node gPool6p56_pool56_part_0296
    gPool6p56_pool56_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0299 : BasePool := (.node gPool6p56_pool56_part_0295
    gPool6p56_pool56_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0300 : BasePool := (.node gPool6p56_pool56_part_0292
    gPool6p56_pool56_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0301 : BasePool := (.leaf ⟨((3789, -6510, -3402), (1890,
    -2835, 7530), (-7098, -4230, 189)), 0, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0302 : BasePool := (.leaf ⟨((-1485, 8130, -90), (5634,
    963,
    -5970), (-5862, -1134, -5715)), 0, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0303 : BasePool := (.node gPool6p56_pool56_part_0301
    gPool6p56_pool56_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0304 : BasePool := (.leaf ⟨((-479, -1420, 8128), (428,
    -8135, -1396), (8240, 340, 545)), 3, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0305 : BasePool := (.leaf ⟨((4001,
    2800, 6668), (-1568, 7775, -2324), (-7060, -140, 4295)), 3, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0306 : BasePool := (.node gPool6p56_pool56_part_0304
    gPool6p56_pool56_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0307 : BasePool := (.node gPool6p56_pool56_part_0303
    gPool6p56_pool56_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0308 : BasePool := (.leaf ⟨((-6559, 3280, 3812), (-2912,
    -7585, 1516), (4100, -140, 7175)), 3, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0309 : BasePool := (.leaf ⟨((5953, 4760, 3196), (-4760,
    1535, 6580), (3196, -6580, 3847)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0310 : BasePool := (.node gPool6p56_pool56_part_0308
    gPool6p56_pool56_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0311 : BasePool := (.leaf ⟨((2465, 5524, -5632), (7540,
    -3385, -20), (-2320, -5132, -6049)), 3, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0312 : BasePool := (.leaf ⟨((5975, -2744, -5008), (3640,
    7415, 280), (4400, -2408, 6569)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0313 : BasePool := (.node gPool6p56_pool56_part_0311
    gPool6p56_pool56_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0314 : BasePool := (.node gPool6p56_pool56_part_0310
    gPool6p56_pool56_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0315 : BasePool := (.node gPool6p56_pool56_part_0307
    gPool6p56_pool56_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0316 : BasePool := (.node gPool6p56_pool56_part_0300
    gPool6p56_pool56_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0317 : BasePool := (.node gPool6p56_pool56_part_0285
    gPool6p56_pool56_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0318 : BasePool := (.leaf ⟨((-4831, 6292, 2320), (-3380,
    185, -7540), (-5792, -5356,
    2465)), 4, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0319 : BasePool := (.leaf ⟨((7937, -1460, -1784), (1420,
    8135, -340), (1816, 20, 8063)), 4,
    2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0320 : BasePool := (.node gPool6p56_pool56_part_0318
    gPool6p56_pool56_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0321 : BasePool := (.leaf ⟨((-65, -280, -8260), (-3752,
    7361, -220), (7364, 3748, -185)), 4,
    4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0322 : BasePool := (.leaf ⟨((-1505, -2992, 7556), (-7040,
    4319, 308), (-4060, -6380, -3335)), 4, 6,
    20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0323 : BasePool := (.node gPool6p56_pool56_part_0321
    gPool6p56_pool56_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0324 : BasePool := (.node gPool6p56_pool56_part_0320
    gPool6p56_pool56_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0325 : BasePool := (.leaf ⟨((-435, -7830, 2610), (6786,
    -1827, -4350), (4698, 1914,
    6525)), 0, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0326 : BasePool := (.leaf ⟨((-545, -340, 8240), (-7340,
    -3745, -640), (3760, -7360, -55)),
    4, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0327 : BasePool := (.node gPool6p56_pool56_part_0325
    gPool6p56_pool56_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0328 : BasePool := (.leaf ⟨((3745, -340, 7360), (-7340,
    545,
    3760), (-640, -8240, -55)), 3,
    0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0329 : BasePool := (.leaf ⟨((-641, 680, 8212), (-6712,
    4735,
    -916), (-4780, -6740, 185)), 3, 2, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0330 : BasePool := (.node gPool6p56_pool56_part_0328
    gPool6p56_pool56_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0331 : BasePool := (.node gPool6p56_pool56_part_0327
    gPool6p56_pool56_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0332 : BasePool := (.node gPool6p56_pool56_part_0324
    gPool6p56_pool56_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0333 : BasePool := (.leaf ⟨((319, 4508, 6920), (-4060,
    -5945, 4060), (7192, -3556,
    1985)), 4, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0334 : BasePool := (.leaf ⟨((435, -7830, -2610), (2610,
    -2349, 7482), (-7830, -1218,
    2349)), 0, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0335 : BasePool := (.node gPool6p56_pool56_part_0333
    gPool6p56_pool56_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0336 : BasePool := (.leaf ⟨((-2135, 5080, -6160), (88,
    6391,
    5240), (7984, 1288,
    -1705)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0337 : BasePool := (.leaf ⟨((4031, 5380, 4808), (4292,
    -6215, 3356), (5800, 860, -5825)),
    3, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0338 : BasePool := (.node gPool6p56_pool56_part_0336
    gPool6p56_pool56_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0339 : BasePool := (.node gPool6p56_pool56_part_0335
    gPool6p56_pool56_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0340 : BasePool := (.leaf ⟨((6061, -4598, 3230), (5510,
    5795, -2090), (-1102, 3686,
    7315)), 2, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0341 : BasePool := (.leaf ⟨((-4365, -6210, -3270), (3690,
    1245, -7290), (5970, -5310,
    2115)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0342 : BasePool := (.node gPool6p56_pool56_part_0340
    gPool6p56_pool56_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0343 : BasePool := (.leaf ⟨((-1025, 140, 8200), (-8140,
    -1025, -1000), (1000,
    -8200, 265)), 3, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0344 : BasePool := (.leaf ⟨((99, 6618, -4950), (-1782,
    4851,
    6450), (8070, 990,
    1485)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0345 : BasePool := (.node gPool6p56_pool56_part_0343
    gPool6p56_pool56_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0346 : BasePool := (.node gPool6p56_pool56_part_0342
    gPool6p56_pool56_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0347 : BasePool := (.node gPool6p56_pool56_part_0339
    gPool6p56_pool56_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0348 : BasePool := (.node gPool6p56_pool56_part_0332
    gPool6p56_pool56_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0349 : BasePool := (.leaf ⟨((-479, 8128, -1420), (-8240,
    -545, -340), (-428, 1396, 8135)), 2, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0350 : BasePool := (.leaf ⟨((-4001, -6668, -2800),
    (-7060,
    4295,
    -140), (1568, 2324, -7775)), 2, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0351 : BasePool := (.node gPool6p56_pool56_part_0349
    gPool6p56_pool56_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0352 : BasePool := (.leaf ⟨((-6559, 3812, 3280), (4100,
    7175,
    -140), (-2912, 1516, -7585)), 2, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0353 : BasePool := (.leaf ⟨((5953, 3196, 4760), (3196,
    3847,
    -6580),
    (-4760, 6580, 1535)), 2, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0354 : BasePool := (.node gPool6p56_pool56_part_0352
    gPool6p56_pool56_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0355 : BasePool := (.node gPool6p56_pool56_part_0351
    gPool6p56_pool56_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0356 : BasePool := (.leaf ⟨((2465, -5632, 5524), (-2320,
    -6049, -5132), (7540, -20, -3385)), 2, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0357 : BasePool := (.leaf ⟨((6265, -3500, 4100), (-340,
    6017,
    5656), (-5380, -4456, 4417)), 2, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0358 : BasePool := (.node gPool6p56_pool56_part_0356
    gPool6p56_pool56_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0359 : BasePool := (.leaf ⟨((575, 7736, -2852), (7640,
    575,
    3100), (3100, -2852, -7111)), 2, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0360 : BasePool := (.leaf ⟨((-3385, 4540, 6020), (7420,
    833,
    3544),
    (1340, 6856, -4417)), 3, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0361 : BasePool := (.node gPool6p56_pool56_part_0359
    gPool6p56_pool56_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0362 : BasePool := (.node gPool6p56_pool56_part_0358
    gPool6p56_pool56_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0363 : BasePool := (.node gPool6p56_pool56_part_0355
    gPool6p56_pool56_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0364 : BasePool := (.leaf ⟨((-6815, -4540, -1120),
    (3364, -3385, -6748), (3248, -6020, 4639)), 4, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0365 : BasePool := (.leaf ⟨((4831, -2320, -6292),
    (-5792, 2465, -5356), (3380, 7540, -185)), 4, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0366 : BasePool := (.node gPool6p56_pool56_part_0364
    gPool6p56_pool56_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0367 : BasePool := (.leaf ⟨((5897, 904, -5720),
    (5704, 503, 5960), (1000, -8200, -265)), 4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0368 : BasePool := (.leaf ⟨((5887, -116, -5800), (5684,
    -1537, 5800), (-1160, -8120, -1015)), 2, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0369 : BasePool := (.node gPool6p56_pool56_part_0367
    gPool6p56_pool56_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0370 : BasePool := (.node gPool6p56_pool56_part_0366
    gPool6p56_pool56_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0371 : BasePool := (.leaf ⟨((641, -8212,
    -680), (-4780, 185, -6740), (6712, 916, -4735)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0372 : BasePool := (.leaf ⟨((1415, -8140, 220),
    (-220, 185, 8260), (-8140, -1420, -185)), 2, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0373 : BasePool := (.node gPool6p56_pool56_part_0371
    gPool6p56_pool56_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0374 : BasePool := (.leaf ⟨((-2615, -6880,
    3760), (-7840, 2335, -1180), (-80, -3940, -7265)), 3, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0375 : BasePool := (.leaf ⟨((4031, 4808, 5380),
    (-5800, 5825, -860), (-4292, -3356, 6215)), 2, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0376 : BasePool := (.node gPool6p56_pool56_part_0374
    gPool6p56_pool56_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0377 : BasePool := (.node gPool6p56_pool56_part_0373
    gPool6p56_pool56_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0378 : BasePool := (.node gPool6p56_pool56_part_0370
    gPool6p56_pool56_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0379 : BasePool := (.node gPool6p56_pool56_part_0363
    gPool6p56_pool56_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0380 : BasePool := (.node gPool6p56_pool56_part_0348
    gPool6p56_pool56_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0381 : BasePool := (.node gPool6p56_pool56_part_0317
    gPool6p56_pool56_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0382 : BasePool := (.leaf ⟨((-2135, -6160, 5080), (7984,
    -1705, 1288), (88, 5240, 6391)), 3, 3, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0383 : BasePool := (.leaf ⟨((-319, -2408, -7900), (8120,
    -1535, 140), (-1508, -7756, 2425)), 3, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0384 : BasePool := (.node gPool6p56_pool56_part_0382
    gPool6p56_pool56_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0385 : BasePool := (.leaf ⟨((7395, -522, -3654), (-2610,
    -6525, -4350), (-2610, 5046, -6003)), 0, 6, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0386 : BasePool := (.leaf ⟨((8151, 1368, 0), (-1368,
    8151,
    0), (0, 0, 8265)), 0, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0387 : BasePool := (.node gPool6p56_pool56_part_0385
    gPool6p56_pool56_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0388 : BasePool := (.node gPool6p56_pool56_part_0384
    gPool6p56_pool56_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0389 : BasePool := (.leaf ⟨((6003, 5046, 2610), (-4350,
    6525, -2610), (-3654, 522, 7395)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0390 : BasePool := (.leaf ⟨((3335, 7540, 580), (580, 377,
    -8236), (-7540, 3364, -377)), 4, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0391 : BasePool := (.node gPool6p56_pool56_part_0389
    gPool6p56_pool56_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0392 : BasePool := (.leaf ⟨((-7885, -2090, -1330), (874,
    1805, -8018), (2318, -7790, -1501)), 3, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0393 : BasePool := (.leaf ⟨((5795, -4978, 3154), (-190,
    -4579, -6878), (5890, 4750, -3325)), 2, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0394 : BasePool := (.node gPool6p56_pool56_part_0392
    gPool6p56_pool56_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0395 : BasePool := (.node gPool6p56_pool56_part_0391
    gPool6p56_pool56_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0396 : BasePool := (.node gPool6p56_pool56_part_0388
    gPool6p56_pool56_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0397 : BasePool := (.leaf ⟨((7775, -2800, 140), (-2800,
    -7735, 800), (-140, -800, -8225)), 1, 0,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0398 : BasePool := (.leaf ⟨((-1505, -7040, 4060), (-7840,
    2345, 1160), (-2140, -3640, -7105)), 1, 0, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0399 : BasePool := (.node gPool6p56_pool56_part_0397
    gPool6p56_pool56_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0400 : BasePool := (.leaf ⟨((-3265, -7580, -440), (-6940,
    2785, 3520), (-3080, 1760, -7465)), 4, 0,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0401 : BasePool := (.leaf ⟨((-8205, -990, -90), (-846,
    7347,
    -3690), (522, -3654, -7395)), 0, 1, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0402 : BasePool := (.node gPool6p56_pool56_part_0400
    gPool6p56_pool56_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0403 : BasePool := (.node gPool6p56_pool56_part_0399
    gPool6p56_pool56_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0404 : BasePool := (.leaf ⟨((6625, 640, 4900), (4640,
    -3625,
    -5800), (1700, 7400, -3265)),
    1, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0405 : BasePool := (.leaf ⟨((575, -3100, 7640), (7900,
    -1985, -1400), (2360, 7400, 2825)), 1, 0,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0406 : BasePool := (.node gPool6p56_pool56_part_0404
    gPool6p56_pool56_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0407 : BasePool := (.leaf ⟨((-2465, 2320, 7540), (1040,
    -7735, 2720), (7820, 1760, 2015)), 1, 0,
    18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0408 : BasePool := (.leaf ⟨((-7615, 2920, -1340), (-3160,
    -6185, 4480), (580, 4640, 6815)), 4, 0, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0409 : BasePool := (.node gPool6p56_pool56_part_0407
    gPool6p56_pool56_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0410 : BasePool := (.node gPool6p56_pool56_part_0406
    gPool6p56_pool56_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0411 : BasePool := (.node gPool6p56_pool56_part_0403
    gPool6p56_pool56_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0412 : BasePool := (.node gPool6p56_pool56_part_0396
    gPool6p56_pool56_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0413 : BasePool := (.leaf ⟨((3837, 7290, 666), (6966,
    -3405,
    -2862), (-2250,
    1890, -7725)), 0, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0414 : BasePool := (.leaf ⟨((867, -7650, 3006), (-7794,
    -1725, -2142), (2610, -2610,
    -7395)), 0, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0415 : BasePool := (.node gPool6p56_pool56_part_0413
    gPool6p56_pool56_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0416 : BasePool := (.leaf ⟨((-7101, 2190, 3618), (4050,
    1485, 7050), (1218, 7830,
    -2349)), 0, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0417 : BasePool := (.leaf ⟨((-8259, 270, 162), (-270,
    -3885,
    -7290), (-162, -7290, 3891)),
    0, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0418 : BasePool := (.node gPool6p56_pool56_part_0416
    gPool6p56_pool56_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0419 : BasePool := (.node gPool6p56_pool56_part_0415
    gPool6p56_pool56_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0420 : BasePool := (.leaf ⟨((6265, 340, -5380), (-1180,
    8135, -860), (5260, 1420,
    6215)), 2, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0421 : BasePool := (.leaf ⟨((-4295, -7060, -140), (-5860,
    3655, -4540), (3940, -2260,
    -6905)), 3, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0422 : BasePool := (.node gPool6p56_pool56_part_0420
    gPool6p56_pool56_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0423 : BasePool := (.leaf ⟨((-6381, -1758, -4950),
    (-4158,
    -3069, 6450), (-3210,
    7470, 1485)), 0, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0424 : BasePool := (.leaf ⟨((-6093, 4410, 3426), (4026,
    -45,
    7218), (3870, 6990,
    -2115)), 0, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0425 : BasePool := (.node gPool6p56_pool56_part_0423
    gPool6p56_pool56_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0426 : BasePool := (.node gPool6p56_pool56_part_0422
    gPool6p56_pool56_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0427 : BasePool := (.node gPool6p56_pool56_part_0419
    gPool6p56_pool56_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0428 : BasePool := (.leaf ⟨((-7875, 1890, 1650), (-2238,
    -2835,
    -7434), (-1134, -7530, 3213)), 0, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0429 : BasePool := (.leaf ⟨((-3501, 270, 7482), (-5970,
    -5085,
    -2610), (4518, -6510, 2349)), 0, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0430 : BasePool := (.node gPool6p56_pool56_part_0428
    gPool6p56_pool56_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0431 : BasePool := (.leaf ⟨((-3267, -6510, -3906), (3906,
    2205, -6942), (6510, -4590, 2205)), 0, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0432 : BasePool := (.leaf ⟨((-8205, 90, -990), (-522,
    -7395,
    3654), (-846, 3690, 7347)), 0, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0433 : BasePool := (.node gPool6p56_pool56_part_0431
    gPool6p56_pool56_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0434 : BasePool := (.node gPool6p56_pool56_part_0430
    gPool6p56_pool56_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0435 : BasePool := (.leaf ⟨((-8259, 270, -162), (-270,
    -3885, 7290), (162, 7290, 3891)), 0, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0436 : BasePool := (.leaf ⟨((6909, -1062, 4410), (1638,
    -6909,
    -4230), (4230, 4410, -5565)), 0, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0437 : BasePool := (.node gPool6p56_pool56_part_0435
    gPool6p56_pool56_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0438 : BasePool := (.leaf ⟨((7155, 3210, 2610), (-1494,
    6867, -4350), (-3858, 3294, 6525)), 0, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0439 : BasePool := (.leaf ⟨((-2205, -6510, 4590), (3906,
    3267,
    6510), (-6942, 3906, 2205)), 0, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0440 : BasePool := (.node gPool6p56_pool56_part_0438
    gPool6p56_pool56_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0441 : BasePool := (.node gPool6p56_pool56_part_0437
    gPool6p56_pool56_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0442 : BasePool := (.node gPool6p56_pool56_part_0434
    gPool6p56_pool56_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0443 : BasePool := (.node gPool6p56_pool56_part_0427
    gPool6p56_pool56_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0444 : BasePool := (.node gPool6p56_pool56_part_0412
    gPool6p56_pool56_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0445 : BasePool := (.leaf ⟨((7895, -2440, 160), (-2360,
    -7745, -1660), (640, 1540, -8095)), 2, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0446 : BasePool := (.leaf ⟨((5215, 1780, -6160), (-4340,
    -4865, -5080), (-4720, 6440, -2135)), 2, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0447 : BasePool := (.node gPool6p56_pool56_part_0445
    gPool6p56_pool56_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0448 : BasePool := (.leaf ⟨((-7101, -2190, -3618),
    (-4050,
    1485, 7050), (-1218, 7830, -2349)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0449 : BasePool := (.leaf ⟨((5407, -6224, 580), (2176,
    2593,
    7540), (-5860, -4780, 3335)), 1, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0450 : BasePool := (.node gPool6p56_pool56_part_0448
    gPool6p56_pool56_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0451 : BasePool := (.node gPool6p56_pool56_part_0447
    gPool6p56_pool56_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0452 : BasePool := (.leaf ⟨((-3103, -7504, -1540),
    (-6496,
    1697, 4820), (-4060, 3020, -6535)), 1, 1, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0453 : BasePool := (.leaf ⟨((7711, 2848, -860), (400,
    1375,
    8140), (2948, -7636, 1145)), 1, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0454 : BasePool := (.node gPool6p56_pool56_part_0452
    gPool6p56_pool56_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0455 : BasePool := (.leaf ⟨((6497, 4796, 1760), (2596,
    -647,
    -7820), (-4400, 6700, -2015)), 1, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0456 : BasePool := (.leaf ⟨((-5369, 5908, 2140), (6100,
    4225, 3640), (1508, 3944, -7105)), 1, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0457 : BasePool := (.node gPool6p56_pool56_part_0455
    gPool6p56_pool56_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0458 : BasePool := (.node gPool6p56_pool56_part_0454
    gPool6p56_pool56_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0459 : BasePool := (.node gPool6p56_pool56_part_0451
    gPool6p56_pool56_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0460 : BasePool := (.leaf ⟨((-7465, -3520, 440), (-1408,
    3881, 7160), (-3256, 6392, -4105)),
    1, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0461 : BasePool := (.leaf ⟨((5407, 580, -6224), (5860,
    -3335, 4780), (-2176, -7540, -2593)), 1, 2,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0462 : BasePool := (.node gPool6p56_pool56_part_0460
    gPool6p56_pool56_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0463 : BasePool := (.leaf ⟨((-4031, -7160, 892), (7192,
    -3905, 1156), (-580, 1340, 8135)), 1, 2,
    7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0464 : BasePool := (.leaf ⟨((-7465, 440, -3520), (3256,
    4105, -6392), (1408, -7160, -3881)), 1, 2, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0465 : BasePool := (.node gPool6p56_pool56_part_0463
    gPool6p56_pool56_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0466 : BasePool := (.node gPool6p56_pool56_part_0462
    gPool6p56_pool56_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0467 : BasePool := (.leaf ⟨((5921, 5300, -2272), (-4628,
    2425, -6404), (-3440, 5860, 4705)),
    1, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0468 : BasePool := (.leaf ⟨((-7735, 1040, 2720), (-16,
    -7735, 2912), (2912, 2720, 7241)), 1, 2,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0469 : BasePool := (.node gPool6p56_pool56_part_0467
    gPool6p56_pool56_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0470 : BasePool := (.leaf ⟨((2111, 7160, 3548), (-6952,
    3455, -2836), (-3940, -2260, 6905)), 1,
    2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0471 : BasePool := (.leaf ⟨((5641, 1240, -5912), (-88,
    8105,
    1616), (6040, -1040, 5545)), 1, 2, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0472 : BasePool := (.node gPool6p56_pool56_part_0470
    gPool6p56_pool56_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0473 : BasePool := (.node gPool6p56_pool56_part_0469
    gPool6p56_pool56_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0474 : BasePool := (.node gPool6p56_pool56_part_0466
    gPool6p56_pool56_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0475 : BasePool := (.node gPool6p56_pool56_part_0459
    gPool6p56_pool56_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0476 : BasePool := (.leaf ⟨((-6559, 4100, 2912), (3812,
    7175, -1516), (-3280,
    140, -7585)), 1, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0477 : BasePool := (.leaf ⟨((7679, 1160, 2828), (-472,
    -7105, 4196), (3020, -4060,
    -6535)), 1, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0478 : BasePool := (.node gPool6p56_pool56_part_0476
    gPool6p56_pool56_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0479 : BasePool := (.leaf ⟨((3529, 160, -7472), (-2272,
    7895, -904), (7120, 2440,
    3415)), 1, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0480 : BasePool := (.leaf ⟨((3017, -4480, -6256), (5120,
    6185, -1960), (5744, -3160, 5033)),
    1, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0481 : BasePool := (.node gPool6p56_pool56_part_0479
    gPool6p56_pool56_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0482 : BasePool := (.node gPool6p56_pool56_part_0478
    gPool6p56_pool56_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0483 : BasePool := (.leaf ⟨((5825, 860, -5800), (3356,
    6215,
    4292), (4808, -5380,
    4031)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0484 : BasePool := (.leaf ⟨((-5473, 2720, 5564), (-5200,
    2015, -6100), (-3364, -7540,
    377)), 1, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0485 : BasePool := (.node gPool6p56_pool56_part_0483
    gPool6p56_pool56_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0486 : BasePool := (.leaf ⟨((4927, 6364, -1880), (-3364,
    377, -7540), (-5720, 5260,
    2815)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0487 : BasePool := (.leaf ⟨((-5473, 5564, 2720), (-3364,
    377, -7540), (-5200, -6100,
    2015)), 1, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0488 : BasePool := (.node gPool6p56_pool56_part_0486
    gPool6p56_pool56_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0489 : BasePool := (.node gPool6p56_pool56_part_0485
    gPool6p56_pool56_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0490 : BasePool := (.node gPool6p56_pool56_part_0482
    gPool6p56_pool56_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0491 : BasePool := (.leaf ⟨((55, -8240, 640), (-3632,
    -599,
    -7400), (7424, -232, -3625)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0492 : BasePool := (.leaf ⟨((-3713, -7316, 1000), (3884,
    -2887,
    -6700), (6280, -2540, 4735)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0493 : BasePool := (.node gPool6p56_pool56_part_0491
    gPool6p56_pool56_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0494 : BasePool := (.leaf ⟨((4511, 6752, -1540), (-4400,
    1375, -6860), (-5348, 4564, 4345)), 1, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0495 : BasePool := (.leaf ⟨((-6457, 4676, 2180), (-4924,
    -4543, -4840), (-1540, -5080, 6335)), 1, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0496 : BasePool := (.node gPool6p56_pool56_part_0494
    gPool6p56_pool56_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0497 : BasePool := (.node gPool6p56_pool56_part_0493
    gPool6p56_pool56_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0498 : BasePool := (.leaf ⟨((1079, 6128,
    -5440), (-1040, 5545, 6040), (8128, -104, 1495)), 1, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0499 : BasePool := (.leaf ⟨((7415, -3640, -280),
    (-3080, -5897, -4904), (1960, 4504, -6647)), 1, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0500 : BasePool := (.node gPool6p56_pool56_part_0498
    gPool6p56_pool56_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0501 : BasePool := (.leaf ⟨((-5215, -1780,
    -6160), (6380, -2233, -4756), (-640, -7756, 2783)), 1, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0502 : BasePool := (.leaf ⟨((6727, -2564,
    -4060), (-1564, -7777, 2320), (-4540, -1120, -6815)), 2, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0503 : BasePool := (.node gPool6p56_pool56_part_0501
    gPool6p56_pool56_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0504 : BasePool := (.node gPool6p56_pool56_part_0500
    gPool6p56_pool56_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0505 : BasePool := (.node gPool6p56_pool56_part_0497
    gPool6p56_pool56_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0506 : BasePool := (.node gPool6p56_pool56_part_0490
    gPool6p56_pool56_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0507 : BasePool := (.node gPool6p56_pool56_part_0475
    gPool6p56_pool56_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0508 : BasePool := (.node gPool6p56_pool56_part_0444
    gPool6p56_pool56_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0509 : BasePool := (.node gPool6p56_pool56_part_0381
    gPool6p56_pool56_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p56_pool56_part_0510 : BasePool := (.node gPool6p56_pool56_part_0254
    gPool6p56_pool56_part_0509)

/-- Generated certificate root. -/
noncomputable def pool56 : BasePool := gPool6p56_pool56_part_0510

theorem pool56_ok : poolValid 19 29 dirs19 dirs29 pool56 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
