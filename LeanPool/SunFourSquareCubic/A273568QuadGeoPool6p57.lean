/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p57 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool57` for the quad geo pool6p57 case. -/
noncomputable abbrev gPool6p57_pool57Part0000 : BasePool := (.leaf ⟨((8191, 88, 1100), (440, 7295,
    -3860), (-1012, 3884, 7225)), 2, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0001 : BasePool := (.leaf ⟨((2593, 5824, -5260), (-7024,
    4193, 1180),
    (3500, 4100, 6265)), 2, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0002 : BasePool := (.node gPool6p57_pool57Part0000
    gPool6p57_pool57Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0003 : BasePool := (.leaf ⟨((-3199, 4568, 6100), (6680,
    4865, -140),
    (-3668, 4876, -5575)), 2, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0004 : BasePool := (.leaf ⟨((-6919, 4508, 340), (2300,
    2975,
    7360), (3892,
    6256, -3745)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0005 : BasePool := (.node gPool6p57_pool57Part0003
    gPool6p57_pool57Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0006 : BasePool := (.node gPool6p57_pool57Part0002
    gPool6p57_pool57Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0007 : BasePool := (.leaf ⟨((-6521, -428, 5060), (-4460,
    -3455,
    -6040), (2428, -7496, 2495)), 2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0008 : BasePool := (.leaf ⟨((-8071, -28, 1780), (-1340,
    -5345,
    -6160), (1172, -6304, 5215)), 2, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0009 : BasePool := (.node gPool6p57_pool57Part0007
    gPool6p57_pool57Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0010 : BasePool := (.leaf ⟨((-4417, -5656, -4100), (4456,
    -6017, 3500), (-5380, -340, 6265)), 2, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0011 : BasePool := (.leaf ⟨((1081, -6980, 4292), (7708,
    2335,
    1856), (-2780, 3760, 6815)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0012 : BasePool := (.node gPool6p57_pool57Part0010
    gPool6p57_pool57Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0013 : BasePool := (.node gPool6p57_pool57Part0009
    gPool6p57_pool57Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0014 : BasePool := (.node gPool6p57_pool57Part0006
    gPool6p57_pool57Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0015 : BasePool := (.leaf ⟨((3905, 7160,
    -1340), (904, -1985, -7972), (-7228, 3620, -1721)), 2, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0016 : BasePool := (.leaf ⟨((2695, 1540,
    -7660), (1124, -8095, -1232), (-7732, -640, -2849)), 2, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0017 : BasePool := (.node gPool6p57_pool57Part0015
    gPool6p57_pool57Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0018 : BasePool := (.leaf ⟨((-7465,
    1760, -3080), (-2464, -7735, 1552), (-2552, 2320, 7511)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0019 : BasePool := (.leaf ⟨((-6919, 3620,
    -2708), (4292, 6815, -1856), (1420, -2960, -7585)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0020 : BasePool := (.node gPool6p57_pool57Part0018
    gPool6p57_pool57Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0021 : BasePool := (.node gPool6p57_pool57Part0017
    gPool6p57_pool57Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0022 : BasePool := (.leaf ⟨((6751, -20, -4768), (2932,
    6535,
    4124), (3760, -5060, 5345)), 2, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0023 : BasePool := (.leaf ⟨((2569,
    5080, -5992), (7192, 1015, 3944), (3160, -6440, -4105)), 2, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0024 : BasePool := (.node gPool6p57_pool57Part0022
    gPool6p57_pool57Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0025 : BasePool := (.leaf ⟨((-3497, -5480, -5104), (2920,
    -6185, 4640), (-6896, 160, 4553)), 2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0026 : BasePool := (.leaf ⟨((5569, 4120, 4508), (-5992,
    4865, 2956), (-1180, -5260, 6265)), 2, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0027 : BasePool := (.node gPool6p57_pool57Part0025
    gPool6p57_pool57Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0028 : BasePool := (.node gPool6p57_pool57Part0024
    gPool6p57_pool57Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0029 : BasePool := (.node gPool6p57_pool57Part0021
    gPool6p57_pool57Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0030 : BasePool := (.node gPool6p57_pool57Part0014
    gPool6p57_pool57Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0031 : BasePool := (.leaf ⟨((7721, 1880, 2272), (2728,
    -2135, -7504), (-1120, 7760, -2615)),
    2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0032 : BasePool := (.leaf ⟨((-7711, 2948, 400), (-860,
    -1145, -8140), (-2848, -7636, 1375)), 2, 4,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0033 : BasePool := (.node gPool6p57_pool57Part0031
    gPool6p57_pool57Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0034 : BasePool := (.leaf ⟨((-2695, -1540, 7660), (-7108,
    -2881, -3080), (3244, -7592, -385)), 2,
    4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0035 : BasePool := (.leaf ⟨((2113, 7816, -1660), (-6184,
    2687, 4780), (5060, 20, 6535)), 2, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0036 : BasePool := (.node gPool6p57_pool57Part0034
    gPool6p57_pool57Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0037 : BasePool := (.node gPool6p57_pool57Part0033
    gPool6p57_pool57Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0038 : BasePool := (.leaf ⟨((7673, -2164, -2180), (-2764,
    -7423, -2360), (-1340, 2920,
    -7615)), 2, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0039 : BasePool := (.leaf ⟨((-4025, -6500, 3140), (572,
    -3871, -7280), (7196, -3328,
    2335)), 2, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0040 : BasePool := (.node gPool6p57_pool57Part0038
    gPool6p57_pool57Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0041 : BasePool := (.leaf ⟨((-4735, -4588, 4984), (4820,
    1991, 6412), (-4760,
    6580, 1535)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0042 : BasePool := (.leaf ⟨((-5825, -3356, 4808), (-860,
    -6215, -5380), (5800, -4292,
    4031)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0043 : BasePool := (.node gPool6p57_pool57Part0041
    gPool6p57_pool57Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0044 : BasePool := (.node gPool6p57_pool57Part0040
    gPool6p57_pool57Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0045 : BasePool := (.node gPool6p57_pool57Part0037
    gPool6p57_pool57Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0046 : BasePool := (.leaf ⟨((3745, 3892, -6256), (-340,
    -6919,
    -4508), (-7360, 2300, -2975)), 2, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0047 : BasePool := (.leaf ⟨((3361, 6548, 3760), (3380,
    -4985,
    5660), (6752, -764, -4705)), 3, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0048 : BasePool := (.node gPool6p57_pool57Part0046
    gPool6p57_pool57Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0049 : BasePool := (.leaf ⟨((2681, 5308, -5740), (-2180,
    6335,
    4840), (7508, -56, 3455)), 3, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0050 : BasePool := (.leaf ⟨((-3415, -6920, 2960), (-6152,
    4439, 3280),
    (-4336, -848, -6985)), 3, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0051 : BasePool := (.node gPool6p57_pool57Part0049
    gPool6p57_pool57Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0052 : BasePool := (.node gPool6p57_pool57Part0048
    gPool6p57_pool57Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0053 : BasePool := (.leaf ⟨((-71, -2428, 7900), (2180,
    7615,
    2360), (-7972, 2104, 575)), 3, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0054 : BasePool := (.leaf ⟨((-8135, -1180, -860), (-932,
    449, 8200),
    (-1124, 8168, -575)), 3, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0055 : BasePool := (.node gPool6p57_pool57Part0053
    gPool6p57_pool57Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0056 : BasePool := (.leaf ⟨((7673, 2164, 2180), (2764,
    -7423,
    -2360), (1340, 2920, -7615)), 3, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0057 : BasePool := (.leaf ⟨((-673, -7664, 3020), (-5536,
    -1823,
    -5860), (6100, -2500, -4985)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0058 : BasePool := (.node gPool6p57_pool57Part0056
    gPool6p57_pool57Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0059 : BasePool := (.node gPool6p57_pool57Part0055
    gPool6p57_pool57Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0060 : BasePool := (.node gPool6p57_pool57Part0052
    gPool6p57_pool57Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0061 : BasePool := (.node gPool6p57_pool57Part0045
    gPool6p57_pool57Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0062 : BasePool := (.node gPool6p57_pool57Part0030
    gPool6p57_pool57Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0063 : BasePool := (.leaf ⟨((-7081, -4208, 680), (-3760,
    5545, -4840), (2008, -4456, -6665)), 3, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0064 : BasePool := (.leaf ⟨((7415, -3080, -1960), (1288,
    6359, -5120), (3416, 4288, 6185)), 3, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0065 : BasePool := (.node gPool6p57_pool57Part0063
    gPool6p57_pool57Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0066 : BasePool := (.leaf ⟨((1991, 4588, -6580), (-4820,
    -4735, -4760), (-6412, 4984, 1535)), 3, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0067 : BasePool := (.leaf ⟨((-385, 8020, -1960), (-2132,
    1799, 7780), (7976, 868, 1985)), 3, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0068 : BasePool := (.node gPool6p57_pool57Part0066
    gPool6p57_pool57Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0069 : BasePool := (.node gPool6p57_pool57Part0065
    gPool6p57_pool57Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0070 : BasePool := (.leaf ⟨((-4985, -4780, 4540), (692,
    5281, 6320), (-6556, 4192, -2785)), 3, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0071 : BasePool := (.leaf ⟨((3319, 1592, -7400), (2360,
    -7895, -640), (-7192, -1856, -3625)), 3, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0072 : BasePool := (.node gPool6p57_pool57Part0070
    gPool6p57_pool57Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0073 : BasePool := (.leaf ⟨((4865, 6220, -2440), (6092,
    -5369, -1540), (-2744, -892, -7745)), 3, 1, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0074 : BasePool := (.leaf ⟨((4105, 440, -7160), (-3256,
    7465, -1408), (6392, 3520, 3881)), 3, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0075 : BasePool := (.node gPool6p57_pool57Part0073
    gPool6p57_pool57Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0076 : BasePool := (.node gPool6p57_pool57Part0072
    gPool6p57_pool57Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0077 : BasePool := (.node gPool6p57_pool57Part0069
    gPool6p57_pool57Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0078 : BasePool := (.leaf ⟨((6521, -5060, 428), (2428,
    2495,
    -7496), (4460, 6040, 3455)), 3,
    2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0079 : BasePool := (.leaf ⟨((8071, -1780, 28), (1172,
    5215,
    -6304), (1340, 6160, 5345)), 3, 2, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0080 : BasePool := (.node gPool6p57_pool57Part0078
    gPool6p57_pool57Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0081 : BasePool := (.leaf ⟨((3871, 3740, -6272), (-5828,
    -2695, -5204), (-4400, 6860, 1375)), 3, 2,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0082 : BasePool := (.leaf ⟨((7735, 1760, 2320), (-2464,
    7465, 2552), (-1552, -3080, 7511)), 3, 3, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0083 : BasePool := (.node gPool6p57_pool57Part0081
    gPool6p57_pool57Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0084 : BasePool := (.node gPool6p57_pool57Part0080
    gPool6p57_pool57Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0085 : BasePool := (.leaf ⟨((-5113, -5180, -3916), (3140,
    -6335, 4280), (-5684, 1160, 5887)),
    3, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0086 : BasePool := (.leaf ⟨((-8063, 680, 1684), (1000,
    -4735, 6700), (1516, 6740, 4537)), 3, 3, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0087 : BasePool := (.node gPool6p57_pool57Part0085
    gPool6p57_pool57Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0088 : BasePool := (.leaf ⟨((6985, -3760, 2320), (1616,
    -1865, -7888), (4112, 7120, -841)), 3, 3,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0089 : BasePool := (.leaf ⟨((3335, 5860, -4780), (-7076,
    575, -4232), (-2668, 5800, 5249)), 3, 3, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0090 : BasePool := (.node gPool6p57_pool57Part0088
    gPool6p57_pool57Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0091 : BasePool := (.node gPool6p57_pool57Part0087
    gPool6p57_pool57Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0092 : BasePool := (.node gPool6p57_pool57Part0084
    gPool6p57_pool57Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0093 : BasePool := (.node gPool6p57_pool57Part0077
    gPool6p57_pool57Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0094 : BasePool := (.leaf ⟨((-2615, -7840, -80), (1120,
    -457, 8176), (-7760,
    2576, 1207)), 3, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0095 : BasePool := (.leaf ⟨((-6625, 4144, -2692), (640,
    -3745, -7340), (-4900, -6092,
    2681)), 3, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0096 : BasePool := (.node gPool6p57_pool57Part0094
    gPool6p57_pool57Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0097 : BasePool := (.leaf ⟨((-3655, -7148, 1964), (7060,
    -2689, 3352), (-2260,
    3160, 7295)), 3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0098 : BasePool := (.leaf ⟨((-4535, -6880, 640), (6880,
    -4567, -344), (640, 344,
    8233)), 3, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0099 : BasePool := (.node gPool6p57_pool57Part0097
    gPool6p57_pool57Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0100 : BasePool := (.node gPool6p57_pool57Part0096
    gPool6p57_pool57Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0101 : BasePool := (.leaf ⟨((-6815, -3364, -3248), (1340,
    -6905, 4340),
    (-4480, 3052, 6239)), 3, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0102 : BasePool := (.leaf ⟨((-4225, -6572, 2696), (-6700,
    4729, 1028),
    (-2360, -1660, -7745)), 3, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0103 : BasePool := (.node gPool6p57_pool57Part0101
    gPool6p57_pool57Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0104 : BasePool := (.leaf ⟨((-5695, -5432, -2524),
    (-1960,
    -1601,
    7868), (-5660, 6020, -185)), 3, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0105 : BasePool := (.leaf ⟨((-4705, 2272, 6404), (-3440,
    5921, -4628),
    (-5860, -5300, -2425)), 3, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0106 : BasePool := (.node gPool6p57_pool57Part0104
    gPool6p57_pool57Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0107 : BasePool := (.node gPool6p57_pool57Part0103
    gPool6p57_pool57Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0108 : BasePool := (.node gPool6p57_pool57Part0100
    gPool6p57_pool57Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0109 : BasePool := (.leaf ⟨((-97, -8096, 1660),
    (-5104, -1247, -6380), (6500, -1100, -4985)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0110 : BasePool := (.leaf ⟨((-4151, 1232, 7040),
    (4400, -5975, 3640), (5632, 5576, 2345)), 4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0111 : BasePool := (.node gPool6p57_pool57Part0109
    gPool6p57_pool57Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0112 : BasePool := (.leaf ⟨((809, 1912, -8000),
    (6280, -5335, -640), (-5312, -6016, -1975)), 4, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0113 : BasePool := (.leaf ⟨((-7879, 2428, 580),
    (1700, 6625, -4640), (-1828, -4304, -6815)), 4, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0114 : BasePool := (.node gPool6p57_pool57Part0112
    gPool6p57_pool57Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0115 : BasePool := (.node gPool6p57_pool57Part0111
    gPool6p57_pool57Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0116 : BasePool := (.leaf ⟨((-1439,
    -5860, 5648), (-4348, -4295, -5564), (6880, -3940, -2335)), 4, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0117 : BasePool := (.leaf ⟨((5033,
    5080, 4144), (5800, -1015, -5800), (-3056, 6440, -4183)), 4, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0118 : BasePool := (.node gPool6p57_pool57Part0116
    gPool6p57_pool57Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0119 : BasePool := (.leaf ⟨((-991, -5120, 6412), (5488,
    -5215, -3316), (6100, 3860, 4025)), 4, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0120 : BasePool := (.leaf ⟨((4991, 6100, 2488), (1388,
    -4025, 7084), (6440, -3860, -3455)), 4, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0121 : BasePool := (.node gPool6p57_pool57Part0119
    gPool6p57_pool57Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0122 : BasePool := (.node gPool6p57_pool57Part0118
    gPool6p57_pool57Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0123 : BasePool := (.node gPool6p57_pool57Part0115
    gPool6p57_pool57Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0124 : BasePool := (.node gPool6p57_pool57Part0108
    gPool6p57_pool57Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0125 : BasePool := (.node gPool6p57_pool57Part0093
    gPool6p57_pool57Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0126 : BasePool := (.node gPool6p57_pool57Part0062
    gPool6p57_pool57Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0127 : BasePool := (.leaf ⟨((-4703, 3200, 5996), (-80,
    7265,
    -3940), (-6796,
    -2300, -4103)), 4, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0128 : BasePool := (.leaf ⟨((1633, 7280, -3556), (-7840,
    2335, 1180), (2044, 3140,
    7367)), 4, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0129 : BasePool := (.node gPool6p57_pool57Part0127
    gPool6p57_pool57Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0130 : BasePool := (.leaf ⟨((2785, 3140, -7120), (-1436,
    -7225, -3748), (-7648,
    2500, -1889)), 4, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0131 : BasePool := (.leaf ⟨((-3913, -7280, 16), (3440,
    -1865, -7280), (6416, -3440,
    3913)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0132 : BasePool := (.node gPool6p57_pool57Part0130
    gPool6p57_pool57Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0133 : BasePool := (.node gPool6p57_pool57Part0129
    gPool6p57_pool57Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0134 : BasePool := (.leaf ⟨((-5641, 2920, -5288), (1688,
    -6185, -5216),
    (-5800, -4640, 3625)), 4, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0135 : BasePool := (.leaf ⟨((8183, -200, 1144), (1160,
    1015,
    -8120), (56,
    8200, 1033)), 4, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0136 : BasePool := (.node gPool6p57_pool57Part0134
    gPool6p57_pool57Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0137 : BasePool := (.leaf ⟨((2951, 7420, -2132), (-4732,
    -65, -6776),
    (-6100, 3640, 4225)), 4, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0138 : BasePool := (.leaf ⟨((-7969, -20, -2192), (692,
    -7865, -2444),
    (-2080, -2540, 7585)), 4, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0139 : BasePool := (.node gPool6p57_pool57Part0137
    gPool6p57_pool57Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0140 : BasePool := (.node gPool6p57_pool57Part0136
    gPool6p57_pool57Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0141 : BasePool := (.node gPool6p57_pool57Part0133
    gPool6p57_pool57Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0142 : BasePool := (.leaf ⟨((5345, 6160, -1340),
    (6304, -5215, 1172), (28, -1780, -8071)), 4, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0143 : BasePool := (.leaf ⟨((-7481, 3500, 308), (308,
    1375, -8144), (-3500, -7360, -1375)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0144 : BasePool := (.node gPool6p57_pool57Part0142
    gPool6p57_pool57Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0145 : BasePool := (.leaf ⟨((-841, -4112, 7120),
    (-2320, 6985, 3760), (-7888, -1616, -1865)), 4, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0146 : BasePool := (.leaf ⟨((8057, -476, 1780), (1124,
    -5057, -6440), (1460, 6520, -4865)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0147 : BasePool := (.node gPool6p57_pool57Part0145
    gPool6p57_pool57Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0148 : BasePool := (.node gPool6p57_pool57Part0144
    gPool6p57_pool57Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0149 : BasePool := (.leaf ⟨((-4567, -344,
    6880), (-344, -8233, -640), (6880, -640, 4535)), 4, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0150 : BasePool := (.leaf ⟨((-2689, 3352, 7060),
    (-3160, -7295, 2260), (7148, -1964, 3655)), 4, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0151 : BasePool := (.node gPool6p57_pool57Part0149
    gPool6p57_pool57Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0152 : BasePool := (.leaf ⟨((-5825, -5800,
    860), (-4568, 5249, 4460), (-3676, 2668, -6905)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0153 : BasePool := (.leaf ⟨((3625, 7400, -640),
    (-232, -599, -8240), (-7424, 3632, -55)), 4, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0154 : BasePool := (.node gPool6p57_pool57Part0152
    gPool6p57_pool57Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0155 : BasePool := (.node gPool6p57_pool57Part0151
    gPool6p57_pool57Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0156 : BasePool := (.node gPool6p57_pool57Part0148
    gPool6p57_pool57Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0157 : BasePool := (.node gPool6p57_pool57Part0141
    gPool6p57_pool57Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0158 : BasePool := (.leaf ⟨((7609, 3188, 500), (3220,
    -7585,
    -640), (212, 784, -8225)), 4, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0159 : BasePool := (.leaf ⟨((7105, -3364, 2552), (-2140,
    -7175, -3500), (3640, 2348, -7039)), 4, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0160 : BasePool := (.node gPool6p57_pool57Part0158
    gPool6p57_pool57Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0161 : BasePool := (.leaf ⟨((7615, -580, -3160), (3140,
    -377, 7636), (-680, -8236, -127)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0162 : BasePool := (.leaf ⟨((-2495, -7672, 1796), (-6440,
    3071, 4172), (-4540, -140, -6905)), 4, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0163 : BasePool := (.node gPool6p57_pool57Part0161
    gPool6p57_pool57Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0164 : BasePool := (.node gPool6p57_pool57Part0160
    gPool6p57_pool57Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0165 : BasePool := (.leaf ⟨((1015, 8120, 1160), (-7192,
    319,
    4060), (3944, -1508, 7105)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0166 : BasePool := (.leaf ⟨((5085, -3690, -5370), (2610,
    7395, -2610), (5970, -90, 5715)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0167 : BasePool := (.node gPool6p57_pool57Part0165
    gPool6p57_pool57Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0168 : BasePool := (.leaf ⟨((893, 8170, 874), (6650,
    -1235,
    4750), (4826, 190, -6707)), 4, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0169 : BasePool := (.leaf ⟨((435, -7830, 2610), (7470,
    1485,
    3210), (-3510, 2190, 7155)), 0, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0170 : BasePool := (.node gPool6p57_pool57Part0168
    gPool6p57_pool57Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0171 : BasePool := (.node gPool6p57_pool57Part0167
    gPool6p57_pool57Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0172 : BasePool := (.node gPool6p57_pool57Part0164
    gPool6p57_pool57Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0173 : BasePool := (.leaf ⟨((1805, 7790, -2090), (-8018,
    1501, -1330), (-874, 2318, 7885)), 2, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0174 : BasePool := (.leaf ⟨((-6985, -400, -4400), (-4400,
    1375, 6860), (400, 8140, -1375)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0175 : BasePool := (.node gPool6p57_pool57Part0173
    gPool6p57_pool57Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0176 : BasePool := (.leaf ⟨((99, 6282, -5370), (7482,
    -2349,
    -2610), (-3510, -4830, -5715)), 0, 1, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0177 : BasePool := (.leaf ⟨((4077, 4950, -5214), (-1914,
    6525, 4698), (6930, -1110, 4365)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0178 : BasePool := (.node gPool6p57_pool57Part0176
    gPool6p57_pool57Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0179 : BasePool := (.node gPool6p57_pool57Part0175
    gPool6p57_pool57Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0180 : BasePool := (.leaf ⟨((2925, 6390, -4350), (5478,
    -4995, -3654), (-5454, -1590, -6003)), 0,
    3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0181 : BasePool := (.leaf ⟨((-7775, -140, 2800), (-140,
    -8225, -800), (2800, -800, 7735)), 1, 0, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0182 : BasePool := (.node gPool6p57_pool57Part0180
    gPool6p57_pool57Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0183 : BasePool := (.leaf ⟨((-1415, -5060, 6380), (6380,
    3335, 4060), (-5060, 5620, 3335)), 2, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0184 : BasePool := (.leaf ⟨((5695, 5660, -1960), (5860,
    -4705, 3440), (1240, -3760, -7255)), 4, 0, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0185 : BasePool := (.node gPool6p57_pool57Part0183
    gPool6p57_pool57Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0186 : BasePool := (.node gPool6p57_pool57Part0182
    gPool6p57_pool57Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0187 : BasePool := (.node gPool6p57_pool57Part0179
    gPool6p57_pool57Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0188 : BasePool := (.node gPool6p57_pool57Part0172
    gPool6p57_pool57Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0189 : BasePool := (.node gPool6p57_pool57Part0157
    gPool6p57_pool57Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0190 : BasePool := (.leaf ⟨((819, 4410, 6942), (2730,
    6435,
    -4410),
    (-7758, 2730, -819)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0191 : BasePool := (.leaf ⟨((-1985, 7900, -1400), (-3100,
    575, 7640), (7400,
    2360, 2825)), 1, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0192 : BasePool := (.node gPool6p57_pool57Part0190
    gPool6p57_pool57Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0193 : BasePool := (.leaf ⟨((-4735, -2540, -6280), (3220,
    -7585, 640),
    (-5960, -2080, 5335)), 3, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0194 : BasePool := (.leaf ⟨((-7587, -3270, 234), (666,
    -2115, -7962),
    (3210, -7290, 2205)), 0, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0195 : BasePool := (.node gPool6p57_pool57Part0193
    gPool6p57_pool57Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0196 : BasePool := (.node gPool6p57_pool57Part0192
    gPool6p57_pool57Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0197 : BasePool := (.leaf ⟨((3789, -1890, -7098), (6510,
    -2835, 4230), (-3402, -7530, 189)), 0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0198 : BasePool := (.leaf ⟨((819, -2730, -7758), (4410,
    -6435,
    2730), (-6942, -4410, 819)), 0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0199 : BasePool := (.node gPool6p57_pool57Part0197
    gPool6p57_pool57Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0200 : BasePool := (.leaf ⟨((-6531, -4050, 3042), (-270,
    5235, 6390), (-5058, 4950, -4269)), 0, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0201 : BasePool := (.leaf ⟨((6525, 2610, -4350), (3102,
    3555,
    6786), (4014, -6990, 1827)), 0, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0202 : BasePool := (.node gPool6p57_pool57Part0200
    gPool6p57_pool57Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0203 : BasePool := (.node gPool6p57_pool57Part0199
    gPool6p57_pool57Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0204 : BasePool := (.node gPool6p57_pool57Part0196
    gPool6p57_pool57Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0205 : BasePool := (.leaf ⟨((-4001, -1268,
    7120), (-20, -8135, -1460), (7232, -724, 3935)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0206 : BasePool := (.leaf ⟨((-4423, -6964, 500),
    (1964, -673, 8000), (-6700, 4400, 2015)), 1, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0207 : BasePool := (.node gPool6p57_pool57Part0205
    gPool6p57_pool57Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0208 : BasePool := (.leaf ⟨((-479, -3500, -7472),
    (-2572, 7175, -3196), (7840, 2140, -1505)), 1, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0209 : BasePool := (.leaf ⟨((6199, -3200, 4432), (3968,
    -1975, -6976), (3760, 7360, 55)), 1, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0210 : BasePool := (.node gPool6p57_pool57Part0208
    gPool6p57_pool57Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0211 : BasePool := (.node gPool6p57_pool57Part0207
    gPool6p57_pool57Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0212 : BasePool := (.leaf ⟨((-7511, -1160,
    -3248), (3448, -2345, -7136), (80, -7840, 2615)), 1, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0213 : BasePool := (.leaf ⟨((2807, -3976, 6680),
    (-5176, 4343, 4760), (-5800, -5800, -1015)), 1, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0214 : BasePool := (.node gPool6p57_pool57Part0212
    gPool6p57_pool57Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0215 : BasePool := (.leaf ⟨((-7465, -3520,
    -440), (-1408, 3881, -7160), (3256, -6392, -4105)), 2, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0216 : BasePool := (.leaf ⟨((-647, -4796,
    -6700), (-2596, 6497, -4400), (7820, 1760, -2015)), 2, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0217 : BasePool := (.node gPool6p57_pool57Part0215
    gPool6p57_pool57Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0218 : BasePool := (.node gPool6p57_pool57Part0214
    gPool6p57_pool57Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0219 : BasePool := (.node gPool6p57_pool57Part0211
    gPool6p57_pool57Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0220 : BasePool := (.node gPool6p57_pool57Part0204
    gPool6p57_pool57Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0221 : BasePool := (.leaf ⟨((2887, 5260, 5684), (6580,
    -4865, 1160), (4084, 4120, -5887)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0222 : BasePool := (.leaf ⟨((2785, -4796, 6128), (5860,
    5575, 1700), (-5120, 3772, 5279)), 2, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0223 : BasePool := (.node gPool6p57_pool57Part0221
    gPool6p57_pool57Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0224 : BasePool := (.leaf ⟨((7937, 1816, -1420), (-1784,
    8063, 340), (1460, -20, 8135)), 3, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0225 : BasePool := (.leaf ⟨((-4417, -956, 6920), (6844,
    -2233, 4060), (1400, 7900, 1985)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0226 : BasePool := (.node gPool6p57_pool57Part0224
    gPool6p57_pool57Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0227 : BasePool := (.node gPool6p57_pool57Part0223
    gPool6p57_pool57Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0228 : BasePool := (.leaf ⟨((-7225, -1100, 3860), (4012,
    -2209, 6880), (116, 7888, 2465)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0229 : BasePool := (.leaf ⟨((-673, -7760, -2764), (-160,
    2785, -7780), (8236, -580, -377)), 3, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0230 : BasePool := (.node gPool6p57_pool57Part0228
    gPool6p57_pool57Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0231 : BasePool := (.leaf ⟨((-809, -6280, -5312), (1912,
    -5335, 6016), (-8000, -640, 1975)), 3, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0232 : BasePool := (.leaf ⟨((8183, -56, -1160), (-1144,
    1033, -8120), (200, 8200, 1015)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0233 : BasePool := (.node gPool6p57_pool57Part0231
    gPool6p57_pool57Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0234 : BasePool := (.node gPool6p57_pool57Part0230
    gPool6p57_pool57Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0235 : BasePool := (.node gPool6p57_pool57Part0227
    gPool6p57_pool57Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0236 : BasePool := (.leaf ⟨((2615, 7840, -80), (7136,
    -2345,
    3448), (3248, -1160, -7511)), 4, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0237 : BasePool := (.leaf ⟨((7585, 140, -3280), (1516,
    7175,
    3812), (2912, -4100, 6559)), 4, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0238 : BasePool := (.node gPool6p57_pool57Part0236
    gPool6p57_pool57Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0239 : BasePool := (.leaf ⟨((1991, -4820, 6412), (4588,
    -4735, -4984), (6580, 4760, 1535)), 4, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0240 : BasePool := (.leaf ⟨((-7967, 1856, -1180), (1744,
    8033, 860), (1340, 580, -8135)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0241 : BasePool := (.node gPool6p57_pool57Part0239
    gPool6p57_pool57Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0242 : BasePool := (.node gPool6p57_pool57Part0238
    gPool6p57_pool57Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0243 : BasePool := (.leaf ⟨((-4735, -3500, 5800), (-4820,
    6713, 116), (-4760, -3316, -5887)), 4, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0244 : BasePool := (.leaf ⟨((-2349, -7830, 1218), (2610,
    435, 7830), (-7482, 2610, 2349)), 0, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0245 : BasePool := (.node gPool6p57_pool57Part0243
    gPool6p57_pool57Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0246 : BasePool := (.leaf ⟨((1235, -4750, -6650), (190,
    -6707, 4826), (-8170, -874, -893)), 2, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0247 : BasePool := (.leaf ⟨((-6905, 1340, -4340), (-4460,
    -505, 6940), (860, 8140, 1145)), 3, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0248 : BasePool := (.node gPool6p57_pool57Part0246
    gPool6p57_pool57Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0249 : BasePool := (.node gPool6p57_pool57Part0245
    gPool6p57_pool57Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0250 : BasePool := (.node gPool6p57_pool57Part0242
    gPool6p57_pool57Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0251 : BasePool := (.node gPool6p57_pool57Part0235
    gPool6p57_pool57Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0252 : BasePool := (.node gPool6p57_pool57Part0220
    gPool6p57_pool57Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0253 : BasePool := (.node gPool6p57_pool57Part0189
    gPool6p57_pool57Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0254 : BasePool := (.node gPool6p57_pool57Part0126
    gPool6p57_pool57Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0255 : BasePool := (.leaf ⟨((3935, -2720, 6740), (5440,
    6185, -680),
    (-4820, 4760, 4735)), 3, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0256 : BasePool := (.leaf ⟨((-4851, 6450, 1782), (-990,
    1485, -8070),
    (-6618, -4950, -99)), 0, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0257 : BasePool := (.node gPool6p57_pool57Part0255
    gPool6p57_pool57Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0258 : BasePool := (.leaf ⟨((1799, -5740, -5668), (332,
    5855,
    -5824), (8060, 1040, 1505)), 1, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0259 : BasePool := (.leaf ⟨((-3455, 3860, -6440), (7084,
    4025, -1388),
    (2488, -6100, -4991)), 3, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0260 : BasePool := (.node gPool6p57_pool57Part0258
    gPool6p57_pool57Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0261 : BasePool := (.node gPool6p57_pool57Part0257
    gPool6p57_pool57Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0262 : BasePool := (.leaf ⟨((3385, -7420, -1340), (4540,
    833, 6856), (-6020, -3544, 4417)), 3, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0263 : BasePool := (.leaf ⟨((6905, -4460, -860), (4276,
    5855,
    3968), (-1532, -3760, 7199)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0264 : BasePool := (.node gPool6p57_pool57Part0262
    gPool6p57_pool57Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0265 : BasePool := (.leaf ⟨((2755, 1102, 7714), (-5510,
    6061, 1102), (-5510, -5510, 2755)), 1, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0266 : BasePool := (.leaf ⟨((-1235, 2470, -7790), (-190,
    -7885,
    -2470), (-8170, -190, 1235)), 1, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0267 : BasePool := (.node gPool6p57_pool57Part0265
    gPool6p57_pool57Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0268 : BasePool := (.node gPool6p57_pool57Part0264
    gPool6p57_pool57Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0269 : BasePool := (.node gPool6p57_pool57Part0261
    gPool6p57_pool57Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0270 : BasePool := (.leaf ⟨((-435, 7830,
    -2610), (-6786, -1827, -4350), (-4698, 1914, 6525)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0271 : BasePool := (.leaf ⟨((-3885, -7290,
    -270), (4590, -2205, -6510), (5670, -3210, 5085)), 0, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0272 : BasePool := (.node gPool6p57_pool57Part0270
    gPool6p57_pool57Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0273 : BasePool := (.leaf ⟨((2785,
    7580, -1760), (-6940, 3265, 3080), (3520, 440, 7465)), 3, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0274 : BasePool := (.leaf ⟨((-65, -1540,
    8120), (-5180, 6335, 1160), (-6440, -5080, -1015)), 4, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0275 : BasePool := (.node gPool6p57_pool57Part0273
    gPool6p57_pool57Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0276 : BasePool := (.node gPool6p57_pool57Part0272
    gPool6p57_pool57Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0277 : BasePool := (.leaf ⟨((5715, -4830, -3510), (-2610,
    2349, -7482), (5370, 6282, 99)), 0, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0278 : BasePool := (.leaf ⟨((2717,
    -3230, -7106), (-3230, -7315, 2090), (-7106, 2090, -3667)), 4, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0279 : BasePool := (.node gPool6p57_pool57Part0277
    gPool6p57_pool57Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0280 : BasePool := (.leaf ⟨((5215, -6160, 1780), (-4720,
    -2135, 6440), (-4340, -5080, -4865)), 3, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0281 : BasePool := (.leaf ⟨((-1975, 640, -8000), (-640,
    -8225, -500), (-8000, 500, 2015)), 4, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0282 : BasePool := (.node gPool6p57_pool57Part0280
    gPool6p57_pool57Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0283 : BasePool := (.node gPool6p57_pool57Part0279
    gPool6p57_pool57Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0284 : BasePool := (.node gPool6p57_pool57Part0276
    gPool6p57_pool57Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0285 : BasePool := (.node gPool6p57_pool57Part0269
    gPool6p57_pool57Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0286 : BasePool := (.leaf ⟨((-7465, -440, 3520), (3080,
    3265, 6940), (-1760, 7580, -2785)),
    4, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0287 : BasePool := (.leaf ⟨((2925, -1110, -7650), (7722,
    45,
    2946), (-354, -8190, 1053)), 0, 2,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0288 : BasePool := (.node gPool6p57_pool57Part0286
    gPool6p57_pool57Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0289 : BasePool := (.leaf ⟨((3501, -270, 7482), (-5970,
    -5085, 2610), (4518, -6510, -2349)), 0,
    3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0290 : BasePool := (.leaf ⟨((-3267, 6510, 3906), (-3906,
    2205, -6942), (-6510, -4590, 2205)), 0, 3, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0291 : BasePool := (.node gPool6p57_pool57Part0289
    gPool6p57_pool57Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0292 : BasePool := (.node gPool6p57_pool57Part0288
    gPool6p57_pool57Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0293 : BasePool := (.leaf ⟨((-7725, -2862, 666), (-1890,
    3405, -7290), (2250, -6966,
    -3837)), 0, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0294 : BasePool := (.leaf ⟨((-647, -2596, -7820), (-4796,
    6497, -1760), (6700, 4400,
    -2015)), 3, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0295 : BasePool := (.node gPool6p57_pool57Part0293
    gPool6p57_pool57Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0296 : BasePool := (.leaf ⟨((-1351, 2140, 7868), (-8068,
    -1505, -976), (1180,
    -7840, 2335)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0297 : BasePool := (.leaf ⟨((-3017, 5120, -5744), (4480,
    6185, 3160), (6256, -1960,
    -5033)), 3, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0298 : BasePool := (.node gPool6p57_pool57Part0296
    gPool6p57_pool57Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0299 : BasePool := (.node gPool6p57_pool57Part0295
    gPool6p57_pool57Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0300 : BasePool := (.node gPool6p57_pool57Part0292
    gPool6p57_pool57Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0301 : BasePool := (.leaf ⟨((-5687, 2960, 5216), (-400,
    6985,
    -4400), (-5984, -3280, -4663)), 4, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0302 : BasePool := (.leaf ⟨((3591, 3420, -6612), (-5700,
    5985, 0),
    (4788, 4560, 4959)), 0, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0303 : BasePool := (.node gPool6p57_pool57Part0301
    gPool6p57_pool57Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0304 : BasePool := (.leaf ⟨((-6707, -4826, -190), (-874,
    893, 8170),
    (-4750, 6650, -1235)), 2, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0305 : BasePool := (.leaf ⟨((855, -4560, -6840), (-2736,
    6327, -4560),
    (7752, 2736, -855)), 0, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0306 : BasePool := (.node gPool6p57_pool57Part0304
    gPool6p57_pool57Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0307 : BasePool := (.node gPool6p57_pool57Part0303
    gPool6p57_pool57Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0308 : BasePool := (.leaf ⟨((3335, 6380, -4060), (-5060,
    -1415, -6380), (-5620, 5060, 3335)), 1, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0309 : BasePool := (.leaf ⟨((7615, 3160, -580), (-2920,
    6185,
    -4640), (-1340, 4480, 6815)), 2, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0310 : BasePool := (.node gPool6p57_pool57Part0308
    gPool6p57_pool57Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0311 : BasePool := (.leaf ⟨((3385, 1340, -7420), (20,
    -8135,
    -1460), (-7540, 580, -3335)), 4, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0312 : BasePool := (.leaf ⟨((3169, 7420, 1792), (4508,
    -3385, 6044),
    (6160, -1340, -5345)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0313 : BasePool := (.node gPool6p57_pool57Part0311
    gPool6p57_pool57Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0314 : BasePool := (.node gPool6p57_pool57Part0310
    gPool6p57_pool57Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0315 : BasePool := (.node gPool6p57_pool57Part0307
    gPool6p57_pool57Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0316 : BasePool := (.node gPool6p57_pool57Part0300
    gPool6p57_pool57Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0317 : BasePool := (.node gPool6p57_pool57Part0285
    gPool6p57_pool57Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0318 : BasePool := (.leaf ⟨((1289,
    4120, -7048), (-8152, 265, -1336), (-440, 7160, 4105)), 3, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0319 : BasePool := (.leaf ⟨((5129, -1400,
    -6328), (-6328, -2825, -4504), (-1400, 7640, -2825)), 3, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0320 : BasePool := (.node gPool6p57_pool57Part0318
    gPool6p57_pool57Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0321 : BasePool := (.leaf ⟨((5491,
    5662, 2470), (5890, -5795, 190), (1862, 1634, -7885)), 1, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0322 : BasePool := (.leaf ⟨((-5335, 4280,
    -4640), (5240, -385, -6380), (-3520, -7060, -2465)), 2, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0323 : BasePool := (.node gPool6p57_pool57Part0321
    gPool6p57_pool57Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0324 : BasePool := (.node gPool6p57_pool57Part0320
    gPool6p57_pool57Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0325 : BasePool := (.leaf ⟨((-6535, 5060, -20), (4820,
    6215,
    -2540), (-1540, -2020, -7865)), 2, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0326 : BasePool := (.leaf ⟨((-7875, 1134, 2238), (-1650,
    3213, -7434), (-1890, -7530, -2835)), 0, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0327 : BasePool := (.node gPool6p57_pool57Part0325
    gPool6p57_pool57Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0328 : BasePool := (.leaf ⟨((65, 6440, 5180), (6104,
    3455,
    -4372), (-5572, 3860, -4729)), 1, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0329 : BasePool := (.leaf ⟨((-5249, 6380, 232), (2668,
    2465,
    -7424), (-5800, -4640, -3625)), 3, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0330 : BasePool := (.node gPool6p57_pool57Part0328
    gPool6p57_pool57Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0331 : BasePool := (.node gPool6p57_pool57Part0327
    gPool6p57_pool57Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0332 : BasePool := (.node gPool6p57_pool57Part0324
    gPool6p57_pool57Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0333 : BasePool := (.leaf ⟨((3335, 580, -7540), (2668,
    -7801, 580), (-7076, -2668, -3335)), 3, 1,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0334 : BasePool := (.leaf ⟨((265, -1000, -8200), (-8200,
    -1025, -140), (-1000, 8140, -1025)), 4, 0, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0335 : BasePool := (.node gPool6p57_pool57Part0333
    gPool6p57_pool57Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0336 : BasePool := (.leaf ⟨((-7465, 1760, -3080), (3520,
    2785, -6940), (-440, -7580, -3265)), 2, 0,
    6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0337 : BasePool := (.leaf ⟨((-4735, -1000, 6700), (-5800,
    -3625, -4640), (3500, -7360, 1375)), 2, 0, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0338 : BasePool := (.node gPool6p57_pool57Part0336
    gPool6p57_pool57Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0339 : BasePool := (.node gPool6p57_pool57Part0335
    gPool6p57_pool57Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0340 : BasePool := (.leaf ⟨((-2785, 5860, -5120), (-7780,
    -1985, 1960), (160, 5480, 6185)),
    4, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0341 : BasePool := (.leaf ⟨((-5335, 6280, 640), (5960,
    4735,
    3220), (2080, 2540, -7585)), 4, 0, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0342 : BasePool := (.node gPool6p57_pool57Part0340
    gPool6p57_pool57Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0343 : BasePool := (.leaf ⟨((-8109, -462, -1530), (162,
    -8109, 1590), (-1590, 1530, 7965)), 0, 1,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0344 : BasePool := (.leaf ⟨((4345, -6860, -1540), (-1540,
    -2695, 7660), (-6860, -3740, -2695)), 2, 0,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0345 : BasePool := (.node gPool6p57_pool57Part0343
    gPool6p57_pool57Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0346 : BasePool := (.node gPool6p57_pool57Part0342
    gPool6p57_pool57Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0347 : BasePool := (.node gPool6p57_pool57Part0339
    gPool6p57_pool57Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0348 : BasePool := (.node gPool6p57_pool57Part0332
    gPool6p57_pool57Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0349 : BasePool := (.leaf ⟨((-2465, 3860, 6880), (-6380,
    -5215, 640),
    (4640, -5120, 4535)), 3, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0350 : BasePool := (.leaf ⟨((-2349, 4830, -6282), (-2610,
    5715, 5370),
    (7482, 3510, -99)), 0, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0351 : BasePool := (.node gPool6p57_pool57Part0349
    gPool6p57_pool57Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0352 : BasePool := (.leaf ⟨((2349, -4830, -6282), (2610,
    -5715, 5370),
    (-7482, -3510, -99)), 0, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0353 : BasePool := (.leaf ⟨((6525, -4626, -2082), (4350,
    3357, 6174), (-2610,
    -5970, 5085)), 0, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0354 : BasePool := (.node gPool6p57_pool57Part0352
    gPool6p57_pool57Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0355 : BasePool := (.node gPool6p57_pool57Part0351
    gPool6p57_pool57Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0356 : BasePool := (.leaf ⟨((-6649, 1868, 4540), (4820,
    3935, 5440),
    (-932, 7024, -4255)), 2, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0357 : BasePool := (.leaf ⟨((-6815, -3620, 2960), (4292,
    -6919, 1420), (1856,
    2708, 7585)), 2, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0358 : BasePool := (.node gPool6p57_pool57Part0356
    gPool6p57_pool57Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0359 : BasePool := (.leaf ⟨((-4703, 5260, 4304), (-2540,
    -6215, 4820),
    (6304, 1420, 5153)), 2, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0360 : BasePool := (.leaf ⟨((-7721, 2728, -1120), (-1880,
    -2135, 7760), (2272,
    7504, 2615)), 2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0361 : BasePool := (.node gPool6p57_pool57Part0359
    gPool6p57_pool57Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0362 : BasePool := (.node gPool6p57_pool57Part0358
    gPool6p57_pool57Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0363 : BasePool := (.node gPool6p57_pool57Part0355
    gPool6p57_pool57Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0364 : BasePool := (.leaf ⟨((-185, -5132, 6476), (-1420,
    6401, 5032), (-8140, -1000, -1025)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0365 : BasePool := (.leaf ⟨((3415, 6520, -3760), (-7160,
    4087, 584), (2320, 3016, 7337)), 2, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0366 : BasePool := (.node gPool6p57_pool57Part0364
    gPool6p57_pool57Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0367 : BasePool := (.leaf ⟨((769, 692, 8200), (-8140,
    -1145, 860), (1208, -8156, 575)), 3, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0368 : BasePool := (.leaf ⟨((6401, 1420, -5032), (-5132,
    185,
    -6476), (-1000, 8140, 1025)), 3, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0369 : BasePool := (.node gPool6p57_pool57Part0367
    gPool6p57_pool57Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0370 : BasePool := (.node gPool6p57_pool57Part0366
    gPool6p57_pool57Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0371 : BasePool := (.leaf ⟨((6329, -5060, 1628),
    (-1628, -4255, -6896), (5060, 4960, -4255)), 3, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0372 : BasePool := (.leaf ⟨((-7039, -2552, -3500),
    (-3640, 7105, 2140), (2348, 3364, -7175)), 4, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0373 : BasePool := (.node gPool6p57_pool57Part0371
    gPool6p57_pool57Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0374 : BasePool := (.leaf ⟨((1439, 4348, 6880),
    (-5860, -4295, 3940), (5648, -5564, 2335)), 4, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0375 : BasePool := (.leaf ⟨((5503, -904, -6100),
    (3896, 6847, 2500), (4780, -4540, 4985)), 4, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0376 : BasePool := (.node gPool6p57_pool57Part0374
    gPool6p57_pool57Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0377 : BasePool := (.node gPool6p57_pool57Part0373
    gPool6p57_pool57Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0378 : BasePool := (.node gPool6p57_pool57Part0370
    gPool6p57_pool57Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0379 : BasePool := (.node gPool6p57_pool57Part0363
    gPool6p57_pool57Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0380 : BasePool := (.node gPool6p57_pool57Part0348
    gPool6p57_pool57Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0381 : BasePool := (.node gPool6p57_pool57Part0317
    gPool6p57_pool57Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0382 : BasePool := (.leaf ⟨((1537, -116, 8120), (-5684,
    5887, 1160), (-5800, -5800, 1015)), 2, 4,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0383 : BasePool := (.leaf ⟨((-3625, 4640, 5800), (640,
    6625,
    -4900), (-7400, -1700, -3265)), 2, 0, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0384 : BasePool := (.node gPool6p57_pool57Part0382
    gPool6p57_pool57Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0385 : BasePool := (.leaf ⟨((-2695, 7660, -1540), (-3740,
    -2695, -6860), (-6860, -1540, 4345)), 3,
    0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0386 : BasePool := (.leaf ⟨((-435, 3510, 7470), (-2610,
    -7155, 3210), (7830, -2190, 1485)), 0, 0, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0387 : BasePool := (.node gPool6p57_pool57Part0385
    gPool6p57_pool57Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0388 : BasePool := (.node gPool6p57_pool57Part0384
    gPool6p57_pool57Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0389 : BasePool := (.leaf ⟨((-435, -3510, -7470), (2610,
    -7155, 3210), (-7830, -2190,
    1485)), 0, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0390 : BasePool := (.leaf ⟨((-7295, -440, 3860), (-3160,
    -4105, -6440), (2260, -7160,
    3455)), 2, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0391 : BasePool := (.node gPool6p57_pool57Part0389
    gPool6p57_pool57Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0392 : BasePool := (.leaf ⟨((-265, -1000, 8200), (-5720,
    -5897, -904), (5960,
    -5704, -503)), 2, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0393 : BasePool := (.leaf ⟨((5215, -640, -6380), (16,
    8225,
    -812), (6412, 500,
    5191)), 3, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0394 : BasePool := (.node gPool6p57_pool57Part0392
    gPool6p57_pool57Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0395 : BasePool := (.node gPool6p57_pool57Part0391
    gPool6p57_pool57Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0396 : BasePool := (.node gPool6p57_pool57Part0388
    gPool6p57_pool57Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0397 : BasePool := (.leaf ⟨((-8135, -340, 1420), (1180,
    -6265,
    5260), (860, 5380, 6215)), 3, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0398 : BasePool := (.leaf ⟨((435, 7830, 2610), (-3870,
    -2115, 6990),
    (7290, -1590, 3555)), 0, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0399 : BasePool := (.node gPool6p57_pool57Part0397
    gPool6p57_pool57Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0400 : BasePool := (.leaf ⟨((7969, -692, -2080), (-20,
    -7865, 2540),
    (-2192, -2444, -7585)), 2, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0401 : BasePool := (.leaf ⟨((2135, -7976, 368), (6440,
    1495,
    -4960), (4720,
    1568, 6601)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0402 : BasePool := (.node gPool6p57_pool57Part0400
    gPool6p57_pool57Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0403 : BasePool := (.node gPool6p57_pool57Part0399
    gPool6p57_pool57Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0404 : BasePool := (.leaf ⟨((505, -8140, -1340), (-6940,
    -1145, 4340),
    (-4460, 860, -6905)), 3, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0405 : BasePool := (.leaf ⟨((-377, 8236, -580), (3364,
    -377,
    -7540), (-7540,
    -580, -3335)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0406 : BasePool := (.node gPool6p57_pool57Part0404
    gPool6p57_pool57Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0407 : BasePool := (.leaf ⟨((-2785, -7580, -1760), (6940,
    -3265, 3080),
    (-3520, -440, 7465)), 4, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0408 : BasePool := (.leaf ⟨((3405, -5886, 4698), (-1890,
    4323, 6786),
    (-7290, -3870, 435)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0409 : BasePool := (.node gPool6p57_pool57Part0407
    gPool6p57_pool57Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0410 : BasePool := (.node gPool6p57_pool57Part0406
    gPool6p57_pool57Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0411 : BasePool := (.node gPool6p57_pool57Part0403
    gPool6p57_pool57Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0412 : BasePool := (.node gPool6p57_pool57Part0396
    gPool6p57_pool57Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0413 : BasePool := (.leaf ⟨((-545, 340,
    -8240), (7340, -3745, -640), (-3760, -7360, -55)), 1, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0414 : BasePool := (.leaf ⟨((55, 640, -8240),
    (7360, 3745, 340), (3760, -7340, -545)), 1, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0415 : BasePool := (.node gPool6p57_pool57Part0413
    gPool6p57_pool57Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0416 : BasePool := (.leaf ⟨((7735, -1760, -2320),
    (-2720, -2015, -7540), (1040, 7820, -2465)), 2, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0417 : BasePool := (.leaf ⟨((-3625, -1000, 7360),
    (5800, 4735, 3500), (-4640, 6700, -1375)), 2, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0418 : BasePool := (.node gPool6p57_pool57Part0416
    gPool6p57_pool57Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0419 : BasePool := (.node gPool6p57_pool57Part0415
    gPool6p57_pool57Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0420 : BasePool := (.leaf ⟨((3335,
    -1820, 7340), (-7540, -185, 3380), (-580, -8060, -1735)), 3, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0421 : BasePool := (.leaf ⟨((3335,
    -6380, 4060), (5060, -1415, -6380), (5620, 5060, 3335)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0422 : BasePool := (.node gPool6p57_pool57Part0420
    gPool6p57_pool57Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0423 : BasePool := (.leaf ⟨((6525,
    4890, 1350), (522, -2835, 7746), (5046, -6030, -2547)), 0, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0424 : BasePool := (.leaf ⟨((5879, 4280,
    -3928), (328, 5335, 6304), (5800, -4640, 3625)), 1, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0425 : BasePool := (.node gPool6p57_pool57Part0423
    gPool6p57_pool57Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0426 : BasePool := (.node gPool6p57_pool57Part0422
    gPool6p57_pool57Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0427 : BasePool := (.node gPool6p57_pool57Part0419
    gPool6p57_pool57Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0428 : BasePool := (.leaf ⟨((65, -7420, 3640), (-4732,
    2951,
    6100), (-6776, -2132, -4225)), 2, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0429 : BasePool := (.leaf ⟨((-2617, 4556, -6380), (556,
    6817, 4640), (7820, 1040, -2465)), 2, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0430 : BasePool := (.node gPool6p57_pool57Part0428
    gPool6p57_pool57Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0431 : BasePool := (.leaf ⟨((127, 20, -8264), (-2540,
    7865,
    -20), (7864, 2540, 127)), 3, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0432 : BasePool := (.leaf ⟨((1015, 6440,
    5080), (-5800, 4183, -4144), (-5800, -3056, 5033)), 3, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0433 : BasePool := (.node gPool6p57_pool57Part0431
    gPool6p57_pool57Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0434 : BasePool := (.node gPool6p57_pool57Part0430
    gPool6p57_pool57Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0435 : BasePool := (.leaf ⟨((3415, 7160, 2320), (6520,
    -4087, 3016), (3760, 584, -7337)), 3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0436 : BasePool := (.leaf ⟨((7871,
    328, 2500), (-680, -7615, 3140), (2428, -3196, -7225)), 4, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0437 : BasePool := (.node gPool6p57_pool57Part0435
    gPool6p57_pool57Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0438 : BasePool := (.leaf ⟨((6599,
    4732, 1540), (-4900, 6625, 640), (-868, -1424, 8095)), 4, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0439 : BasePool := (.leaf ⟨((65, -6440,
    -5180), (-6104, 3455, -4372), (5572, 3860, -4729)), 4, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0440 : BasePool := (.node gPool6p57_pool57Part0438
    gPool6p57_pool57Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0441 : BasePool := (.node gPool6p57_pool57Part0437
    gPool6p57_pool57Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0442 : BasePool := (.node gPool6p57_pool57Part0434
    gPool6p57_pool57Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0443 : BasePool := (.node gPool6p57_pool57Part0427
    gPool6p57_pool57Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0444 : BasePool := (.node gPool6p57_pool57Part0412
    gPool6p57_pool57Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0445 : BasePool := (.leaf ⟨((4705, 5660, -3760), (6268,
    -1849, 5060), (2624, -5732, -5345)), 4, 4,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0446 : BasePool := (.leaf ⟨((1271, -7928, 1960), (-8120,
    -1015, 1160), (-872, -2104, -7945)), 4, 4, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0447 : BasePool := (.node gPool6p57_pool57Part0445
    gPool6p57_pool57Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0448 : BasePool := (.leaf ⟨((3385, 1340, -7420), (6020,
    4417, 3544), (4540, -6856, 833)), 4, 6, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0449 : BasePool := (.leaf ⟨((7155, 3210, -2610), (-2190,
    -1485, -7830), (-3510, 7470, -435)), 0, 0, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0450 : BasePool := (.node gPool6p57_pool57Part0448
    gPool6p57_pool57Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0451 : BasePool := (.node gPool6p57_pool57Part0447
    gPool6p57_pool57Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0452 : BasePool := (.leaf ⟨((-4995, -6510, 990), (-6462,
    5085, 834), (-1266, -270, -8163)),
    0, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0453 : BasePool := (.leaf ⟨((6625, -1700, 4640), (-2428,
    -7879, 580), (4304, -1828, -6815)), 2, 1,
    19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0454 : BasePool := (.node gPool6p57_pool57Part0452
    gPool6p57_pool57Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0455 : BasePool := (.leaf ⟨((-4423, 6964, -500), (-1964,
    -673, 8000), (6700, 4400, 2015)), 4, 4,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0456 : BasePool := (.leaf ⟨((-6049, -20, -5632), (-5132,
    -3385, 5524), (-2320, 7540, 2465)), 3, 2, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0457 : BasePool := (.node gPool6p57_pool57Part0455
    gPool6p57_pool57Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0458 : BasePool := (.node gPool6p57_pool57Part0454
    gPool6p57_pool57Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0459 : BasePool := (.node gPool6p57_pool57Part0451
    gPool6p57_pool57Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0460 : BasePool := (.leaf ⟨((5613, -2250, 5634), (-2934,
    -7725, -162), (5310, -1890,
    -6045)), 0, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0461 : BasePool := (.leaf ⟨((1495, -6440, 4960), (7976,
    2135, 368), (-1568, 4720, 6601)),
    1, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0462 : BasePool := (.node gPool6p57_pool57Part0460
    gPool6p57_pool57Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0463 : BasePool := (.leaf ⟨((-3415, 6920, -2960), (2440,
    -2057, -7624), (-7120, -4024,
    -1193)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0464 : BasePool := (.leaf ⟨((2495, 232, -7876), (-6040,
    -5249, -2068), (-5060, 6380,
    -1415)), 3, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0465 : BasePool := (.node gPool6p57_pool57Part0463
    gPool6p57_pool57Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0466 : BasePool := (.node gPool6p57_pool57Part0462
    gPool6p57_pool57Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0467 : BasePool := (.leaf ⟨((5975, 5200, -2360), (272,
    -3671, -7400),
    (-5704, 5272, -2825)), 4, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0468 : BasePool := (.leaf ⟨((6061, 1102, -5510), (-4750,
    -3325, -5890),
    (-3002, 7486, -1805)), 1, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0469 : BasePool := (.node gPool6p57_pool57Part0467
    gPool6p57_pool57Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0470 : BasePool := (.leaf ⟨((-3455, 5740, 4840), (-4460,
    -5855,
    3760), (6040, -1040, 5545)), 1, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0471 : BasePool := (.leaf ⟨((-2643, -1674, -7650), (7830,
    -435,
    -2610), (126, -8082, 1725)), 0, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0472 : BasePool := (.node gPool6p57_pool57Part0470
    gPool6p57_pool57Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0473 : BasePool := (.node gPool6p57_pool57Part0469
    gPool6p57_pool57Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0474 : BasePool := (.node gPool6p57_pool57Part0466
    gPool6p57_pool57Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0475 : BasePool := (.node gPool6p57_pool57Part0459
    gPool6p57_pool57Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0476 : BasePool := (.leaf ⟨((3699,
    1590, -7218), (7290, -2115, 3270), (-1218, -7830, -2349)), 0, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0477 : BasePool := (.leaf ⟨((-3405,
    -2862, 6966), (1890, -7725, -2250), (7290, 666, 3837)), 0, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0478 : BasePool := (.node gPool6p57_pool57Part0476
    gPool6p57_pool57Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0479 : BasePool := (.leaf ⟨((-7337, 3784, 400), (3016,
    6313,
    -4400), (-2320, -3760, -6985)), 1, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0480 : BasePool := (.leaf ⟨((-6919, -340, 4508), (3892,
    3745, 6256), (-2300, 7360, -2975)), 1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0481 : BasePool := (.node gPool6p57_pool57Part0479
    gPool6p57_pool57Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0482 : BasePool := (.node gPool6p57_pool57Part0478
    gPool6p57_pool57Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0483 : BasePool := (.leaf ⟨((-3905, -5060, -5240), (4924,
    -6215, 2332), (-5368, -2020, 5951)), 1, 2, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0484 : BasePool := (.leaf ⟨((5303, -3760, -5104), (6320,
    2615, 4640), (-496, -6880, 4553)), 1, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0485 : BasePool := (.node gPool6p57_pool57Part0483
    gPool6p57_pool57Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0486 : BasePool := (.leaf ⟨((-7511, 2320, -2552), (-1552,
    -7735, -2464), (-3080, -1760, 7465)), 1, 3, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0487 : BasePool := (.leaf ⟨((-6719, 220, -4808), (4708,
    -1415, -6644), (-1000, -8140, 1025)), 1, 3, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0488 : BasePool := (.node gPool6p57_pool57Part0486
    gPool6p57_pool57Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0489 : BasePool := (.node gPool6p57_pool57Part0485
    gPool6p57_pool57Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0490 : BasePool := (.node gPool6p57_pool57Part0482
    gPool6p57_pool57Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0491 : BasePool := (.leaf ⟨((-7615, 2180, 2360), (-1340,
    -7673, 2764), (2920, 2164,
    7423)), 1, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0492 : BasePool := (.leaf ⟨((6185, -5440, -680), (-5440,
    -6217, 256), (-680, 256, -8233)),
    2, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0493 : BasePool := (.node gPool6p57_pool57Part0491
    gPool6p57_pool57Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0494 : BasePool := (.leaf ⟨((2113, 5060, 6184), (1660,
    -6535, 4780), (7816, 20, -2687)),
    3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0495 : BasePool := (.leaf ⟨((-4735, 2836, 6152), (2540,
    -6215, 4820), (6280, 4652, 2689)), 3, 6,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0496 : BasePool := (.node gPool6p57_pool57Part0494
    gPool6p57_pool57Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0497 : BasePool := (.node gPool6p57_pool57Part0493
    gPool6p57_pool57Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0498 : BasePool := (.leaf ⟨((3935, 6220, -3760), (4820,
    967,
    6644), (5440, -5356, -3167)),
    3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0499 : BasePool := (.leaf ⟨((65, 8260, -280), (1540, 263,
    8116), (8120, -116, -1537)), 3, 6, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0500 : BasePool := (.node gPool6p57_pool57Part0498
    gPool6p57_pool57Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0501 : BasePool := (.leaf ⟨((-2785, -1760, 7580), (-3440,
    -6943, -2876), (6980, -4124, 1607)), 3, 6,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0502 : BasePool := (.leaf ⟨((-6649, -4820, -932), (-1868,
    3935, -7024), (4540, -5440, -4255)), 4, 2, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0503 : BasePool := (.node gPool6p57_pool57Part0501
    gPool6p57_pool57Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0504 : BasePool := (.node gPool6p57_pool57Part0500
    gPool6p57_pool57Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0505 : BasePool := (.node gPool6p57_pool57Part0497
    gPool6p57_pool57Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0506 : BasePool := (.node gPool6p57_pool57Part0490
    gPool6p57_pool57Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0507 : BasePool := (.node gPool6p57_pool57Part0475
    gPool6p57_pool57Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0508 : BasePool := (.node gPool6p57_pool57Part0444
    gPool6p57_pool57Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0509 : BasePool := (.node gPool6p57_pool57Part0381
    gPool6p57_pool57Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p57_pool57Part0510 : BasePool := (.node gPool6p57_pool57Part0254
    gPool6p57_pool57Part0509)

/-- Generated certificate root. -/
noncomputable def pool57 : BasePool := gPool6p57_pool57Part0510

theorem pool57_ok : poolValid 19 29 dirs19 dirs29 pool57 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
