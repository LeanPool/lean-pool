/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p87 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool87` for the quad geo pool6p87 case. -/
noncomputable abbrev gPool6p87_pool87Part0000 : BasePool := (.leaf ⟨((4865, -6520, 1460), (6440,
    5057, 1124), (-1780, 476, 8057)), 1, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0001 : BasePool := (.leaf ⟨((-3641, -6700, -3188),
    (-3788,
    -1375, 7216), (-6380, 4640, -2465)), 3, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0002 : BasePool := (.node gPool6p87_pool87Part0000
    gPool6p87_pool87Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0003 : BasePool := (.leaf ⟨((-6535, 4060, 3020),
    (4196, 7105, -472), (-2828, 1160, -7679)), 3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0004 : BasePool := (.leaf ⟨((7039, -3640, -2348), (2552,
    7105, -3364), (3500, 2140, 7175)), 3, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0005 : BasePool := (.node gPool6p87_pool87Part0003
    gPool6p87_pool87Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0006 : BasePool := (.node gPool6p87_pool87Part0002
    gPool6p87_pool87Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0007 : BasePool := (.leaf ⟨((4609, 3788, 5720),
    (-1420, -6215, 5260), (6712, -3916, -2815)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0008 : BasePool := (.leaf ⟨((-7865, -1508, 2044),
    (-2020, -319, -8008), (1540, -8120, -65)), 1, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0009 : BasePool := (.node gPool6p87_pool87Part0007
    gPool6p87_pool87Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0010 : BasePool := (.leaf ⟨((2335, 1180, -7840),
    (7868, -1351, 2140), (-976, -8068, -1505)), 2, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0011 : BasePool := (.leaf ⟨((-6185, 2920, 4640),
    (-5480, -3497, -5104), (160, -6896, 4553)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0012 : BasePool := (.node gPool6p87_pool87Part0010
    gPool6p87_pool87Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0013 : BasePool := (.node gPool6p87_pool87Part0009
    gPool6p87_pool87Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0014 : BasePool := (.node gPool6p87_pool87Part0006
    gPool6p87_pool87Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0015 : BasePool := (.leaf ⟨((1985, -5860, -5480), (3100,
    5767, -5044), (7400, -844, 3583)), 2, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0016 : BasePool := (.leaf ⟨((6215, -5060, -2020), (-4924,
    -3905, -5368), (2332, 5240, -5951)), 3, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0017 : BasePool := (.node gPool6p87_pool87Part0015
    gPool6p87_pool87Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0018 : BasePool := (.leaf ⟨((-3265, -6628, -3704),
    (-7580,
    3079, 1172), (440, 3860, -7295)), 2, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0019 : BasePool := (.leaf ⟨((-4423, -6980, -164), (3940,
    -2335, -6880), (5764, -3760, 4577)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0020 : BasePool := (.node gPool6p87_pool87Part0018
    gPool6p87_pool87Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0021 : BasePool := (.node gPool6p87_pool87Part0017
    gPool6p87_pool87Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0022 : BasePool := (.leaf ⟨((5249, -2360, 5932), (232,
    7745,
    2876), (-6380, -1660, 4985)), 4, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0023 : BasePool := (.leaf ⟨((6265, -340, 5380), (3500,
    -6017, -4456), (4100, 5656, -4417)), 3, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0024 : BasePool := (.node gPool6p87_pool87Part0022
    gPool6p87_pool87Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0025 : BasePool := (.leaf ⟨((5545, -1040, 6040), (6128,
    1079, -5440), (-104, 8128, 1495)), 1, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0026 : BasePool := (.leaf ⟨((-2519, -2792, 7360), (4840,
    5545, 3760), (-6208, 5456, -55)), 1, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0027 : BasePool := (.node gPool6p87_pool87Part0025
    gPool6p87_pool87Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0028 : BasePool := (.node gPool6p87_pool87Part0024
    gPool6p87_pool87Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0029 : BasePool := (.node gPool6p87_pool87Part0021
    gPool6p87_pool87Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0030 : BasePool := (.node gPool6p87_pool87Part0014
    gPool6p87_pool87Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0031 : BasePool := (.leaf ⟨((-1025, -140, 8200), (5684,
    5945, 812), (-5912, 5740, -641)), 1,
    2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0032 : BasePool := (.leaf ⟨((-6913, 3380, -3016), (3380,
    185, -7540), (-3016, -7540, -1537)), 1, 3,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0033 : BasePool := (.node gPool6p87_pool87Part0031
    gPool6p87_pool87Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0034 : BasePool := (.leaf ⟨((-7871, 2428, -680), (2500,
    7225, -3140), (-328, -3196, -7615)), 1,
    4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0035 : BasePool := (.leaf ⟨((-3679, 7028, 2320), (-5740,
    -4345, 4060), (4672, 196, 6815)), 2, 1, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0036 : BasePool := (.node gPool6p87_pool87Part0034
    gPool6p87_pool87Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0037 : BasePool := (.node gPool6p87_pool87Part0033
    gPool6p87_pool87Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0038 : BasePool := (.leaf ⟨((-6017, 340, -5656), (3500,
    -6265, -4100), (-4456, -5380, 4417)),
    2, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0039 : BasePool := (.leaf ⟨((-3625, 7400, 640), (-7192,
    -3319, -2360), (-1856, -1592, 7895)), 2, 4,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0040 : BasePool := (.node gPool6p87_pool87Part0038
    gPool6p87_pool87Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0041 : BasePool := (.leaf ⟨((-4609, 1420, -6712), (3788,
    -6215, -3916), (-5720, -5260, 2815)),
    3, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0042 : BasePool := (.leaf ⟨((-3625, 7360, 1000), (-7424,
    -3625, -232), (232, -1000, 8201)), 4, 2,
    11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0043 : BasePool := (.node gPool6p87_pool87Part0041
    gPool6p87_pool87Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0044 : BasePool := (.node gPool6p87_pool87Part0040
    gPool6p87_pool87Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0045 : BasePool := (.node gPool6p87_pool87Part0037
    gPool6p87_pool87Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0046 : BasePool := (.leaf ⟨((-2785, -5120, 5860), (6128,
    -5279, -1700), (4796,
    3772, 5575)), 4, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0047 : BasePool := (.leaf ⟨((3233, -6100, 4544), (5300,
    -1735, -6100), (5456, 5300,
    3233)), 1, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0048 : BasePool := (.node gPool6p87_pool87Part0046
    gPool6p87_pool87Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0049 : BasePool := (.leaf ⟨((7937, -1784, 1460), (1816,
    8063, -20), (-1420, 340,
    8135)), 3, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0050 : BasePool := (.leaf ⟨((4183, 6440, -3056), (-5800,
    1015, -5800), (-4144, 5080,
    5033)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0051 : BasePool := (.node gPool6p87_pool87Part0049
    gPool6p87_pool87Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0052 : BasePool := (.node gPool6p87_pool87Part0048
    gPool6p87_pool87Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0053 : BasePool := (.leaf ⟨((-7895, 2272, 904), (-160,
    -3529, 7472), (2440,
    7120, 3415)), 1, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0054 : BasePool := (.leaf ⟨((1537, 8120, -116), (-8120,
    1535, -140), (-116, 140,
    8263)), 3, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0055 : BasePool := (.node gPool6p87_pool87Part0053
    gPool6p87_pool87Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0056 : BasePool := (.leaf ⟨((1375, 7360, -3500), (-8144,
    1375, -308), (308, 3500,
    7481)), 1, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0057 : BasePool := (.leaf ⟨((1735, 7108, 3844), (-580,
    4031,
    -7192), (-8060, 1240, 1345)),
    1, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0058 : BasePool := (.node gPool6p87_pool87Part0056
    gPool6p87_pool87Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0059 : BasePool := (.node gPool6p87_pool87Part0055
    gPool6p87_pool87Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0060 : BasePool := (.node gPool6p87_pool87Part0052
    gPool6p87_pool87Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0061 : BasePool := (.node gPool6p87_pool87Part0045
    gPool6p87_pool87Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0062 : BasePool := (.node gPool6p87_pool87Part0030
    gPool6p87_pool87Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0063 : BasePool := (.leaf ⟨((-6625, 3452, 3536), (-1700,
    3961, -7052), (-4640, -6380, -2465)), 1, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0064 : BasePool := (.leaf ⟨((1375, -5204, -6272), (6860,
    -2695, 3740), (-4400, -5828, 3871)), 1, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0065 : BasePool := (.node gPool6p87_pool87Part0063
    gPool6p87_pool87Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0066 : BasePool := (.leaf ⟨((-7175, 4084, 388), (140,
    1025, -8200), (-4100, -7112, -959)), 1, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0067 : BasePool := (.leaf ⟨((-5975, -5200, -2360), (5552,
    -6089, -640), (-1336, -2048, 7895)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0068 : BasePool := (.node gPool6p87_pool87Part0066
    gPool6p87_pool87Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0069 : BasePool := (.node gPool6p87_pool87Part0065
    gPool6p87_pool87Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0070 : BasePool := (.leaf ⟨((2785, -6556,
    4192), (4540, 4985, 4780), (-6320, 692, 5281)), 3, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0071 : BasePool := (.leaf ⟨((7865, -1508, -2044),
    (-2020, 319, -8008), (1540, 8120, -65)), 3, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0072 : BasePool := (.node gPool6p87_pool87Part0070
    gPool6p87_pool87Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0073 : BasePool := (.leaf ⟨((2785, -5860, -5120),
    (4540, -3193, 6124), (-6320, -4876, 2143)), 3, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0074 : BasePool := (.leaf ⟨((-185, -8140, 1420), (6740,
    673, 4736), (-4780, 1264, 6623)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0075 : BasePool := (.node gPool6p87_pool87Part0073
    gPool6p87_pool87Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0076 : BasePool := (.node gPool6p87_pool87Part0072
    gPool6p87_pool87Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0077 : BasePool := (.node gPool6p87_pool87Part0069
    gPool6p87_pool87Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0078 : BasePool := (.leaf ⟨((-4927, 5720,
    -3364), (1880, -2815, -7540), (-6364, -5260, 377)), 1, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0079 : BasePool := (.leaf ⟨((-2345, -6968,
    -3776), (3640, 2551, -6968), (7040, -3640, 2345)), 1, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0080 : BasePool := (.node gPool6p87_pool87Part0078
    gPool6p87_pool87Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0081 : BasePool := (.leaf ⟨((3213,
    1650, 7434), (-1134, -7875, 2238), (7530, -1890, -2835)), 0, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0082 : BasePool := (.leaf ⟨((-385, -1960,
    -8020), (7976, 1985, -868), (2132, -7780, 1799)), 1, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0083 : BasePool := (.node gPool6p87_pool87Part0081
    gPool6p87_pool87Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0084 : BasePool := (.node gPool6p87_pool87Part0080
    gPool6p87_pool87Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0085 : BasePool := (.leaf ⟨((1975, -7360, -3200), (1856,
    3625, -7192), (7808, 1000, 2519)), 3, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0086 : BasePool := (.leaf ⟨((1537, -5800, -5684), (5800,
    -3265, 4900), (-5684, -4900, 3463)), 3, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0087 : BasePool := (.node gPool6p87_pool87Part0085
    gPool6p87_pool87Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0088 : BasePool := (.leaf ⟨((5887, 5684, -1160), (4084,
    -2887, 6580), (4120, -5260, -4865)), 3, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0089 : BasePool := (.leaf ⟨((505, 8228, -596), (-1340,
    671,
    8128), (8140, -400, 1375)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0090 : BasePool := (.node gPool6p87_pool87Part0088
    gPool6p87_pool87Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0091 : BasePool := (.node gPool6p87_pool87Part0087
    gPool6p87_pool87Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0092 : BasePool := (.node gPool6p87_pool87Part0084
    gPool6p87_pool87Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0093 : BasePool := (.node gPool6p87_pool87Part0077
    gPool6p87_pool87Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0094 : BasePool := (.leaf ⟨((7295, 3352, 1964), (-3160,
    2689, 7148), (2260, -7060, 3655)), 3, 6,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0095 : BasePool := (.leaf ⟨((967, -6220, -5356), (4820,
    -3935, 5440), (-6644, -3760, 3167)), 4, 3, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0096 : BasePool := (.node gPool6p87_pool87Part0094
    gPool6p87_pool87Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0097 : BasePool := (.leaf ⟨((4577, 5764, 3760), (-164,
    -4423, 6980), (6880, -3940, -2335)), 4, 4, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0098 : BasePool := (.leaf ⟨((4735, -6740, -680), (6700,
    4537, 1684), (-1000, -1516, 8063)), 1, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0099 : BasePool := (.node gPool6p87_pool87Part0097
    gPool6p87_pool87Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0100 : BasePool := (.node gPool6p87_pool87Part0096
    gPool6p87_pool87Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0101 : BasePool := (.leaf ⟨((2425, 140, 7900), (724,
    8225,
    -368), (-7868, 800, 2401)), 3, 2, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0102 : BasePool := (.leaf ⟨((1705, -6160, -5240), (-7984,
    -2135, -88), (-1288, 5080, -6391)), 3, 3, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0103 : BasePool := (.node gPool6p87_pool87Part0101
    gPool6p87_pool87Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0104 : BasePool := (.leaf ⟨((1991, 6580, 4588), (6412,
    1535,
    -4984), (-4820, 4760, -4735)), 4, 2,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0105 : BasePool := (.leaf ⟨((-6143, -3380, 4376), (5300,
    -1735, 6100), (-1576, 7340, 3457)), 2, 2, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0106 : BasePool := (.node gPool6p87_pool87Part0104
    gPool6p87_pool87Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0107 : BasePool := (.node gPool6p87_pool87Part0103
    gPool6p87_pool87Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0108 : BasePool := (.node gPool6p87_pool87Part0100
    gPool6p87_pool87Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0109 : BasePool := (.leaf ⟨((4105, 4648, -5464), (-6440,
    5161, -448), (3160, 4480,
    6185)), 2, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0110 : BasePool := (.leaf ⟨((-2689, 6280, 4652), (6152,
    4735, -2836), (-4820, 2540,
    -6215)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0111 : BasePool := (.node gPool6p87_pool87Part0109
    gPool6p87_pool87Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0112 : BasePool := (.leaf ⟨((2887, 3884, -6700), (7316,
    -3713, 1000), (-2540,
    -6280, -4735)), 4, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0113 : BasePool := (.leaf ⟨((-6359, -1288, 5120), (3080,
    -7415, 1960), (4288,
    3416, 6185)), 4, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0114 : BasePool := (.node gPool6p87_pool87Part0112
    gPool6p87_pool87Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0115 : BasePool := (.node gPool6p87_pool87Part0111
    gPool6p87_pool87Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0116 : BasePool := (.leaf ⟨((3455, 6952, 2836), (7160,
    -2111,
    -3548), (-2260, 3940, -6905)), 4, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0117 : BasePool := (.leaf ⟨((505, 6940, -4460), (5956,
    2785,
    5008),
    (5708, -3520, -4831)), 1, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0118 : BasePool := (.node gPool6p87_pool87Part0116
    gPool6p87_pool87Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0119 : BasePool := (.leaf ⟨((1183, -6844, -4480), (7844,
    2233,
    -1340), (2320, -4060, 6815)), 4, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0120 : BasePool := (.leaf ⟨((4535, -5120, -4640), (5120,
    6217,
    -1856), (4640, -1856, 6583)), 4, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0121 : BasePool := (.node gPool6p87_pool87Part0119
    gPool6p87_pool87Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0122 : BasePool := (.node gPool6p87_pool87Part0118
    gPool6p87_pool87Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0123 : BasePool := (.node gPool6p87_pool87Part0115
    gPool6p87_pool87Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0124 : BasePool := (.node gPool6p87_pool87Part0108
    gPool6p87_pool87Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0125 : BasePool := (.node gPool6p87_pool87Part0093
    gPool6p87_pool87Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0126 : BasePool := (.node gPool6p87_pool87Part0062
    gPool6p87_pool87Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0127 : BasePool := (.leaf ⟨((-2465, 6880, 3860), (-7888,
    -2209, -1100), (116, -4012, 7225)), 2, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0128 : BasePool := (.leaf ⟨((-1247, 8140, 704), (-6380,
    -1415, 5060), (5104, 220, 6497)), 2, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0129 : BasePool := (.node gPool6p87_pool87Part0127
    gPool6p87_pool87Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0130 : BasePool := (.leaf ⟨((5687, 5984, 400), (5216,
    -4663,
    -4400), (-2960, 3280, -6985)), 2, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0131 : BasePool := (.leaf ⟨((-6815, 2320, -4060), (4480,
    1183, -6844), (-1340, -7844, -2233)), 2, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0132 : BasePool := (.node gPool6p87_pool87Part0130
    gPool6p87_pool87Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0133 : BasePool := (.node gPool6p87_pool87Part0129
    gPool6p87_pool87Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0134 : BasePool := (.leaf ⟨((-8135, -340, -1420), (1396,
    545, -8128), (428, -8240, -479)), 4, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0135 : BasePool := (.leaf ⟨((2465, 6380, -4640), (7820,
    -2617, 556), (-1040, -4556, -6817)), 2, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0136 : BasePool := (.node gPool6p87_pool87Part0134
    gPool6p87_pool87Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0137 : BasePool := (.leaf ⟨((-5729, 2428, -5440), (5860,
    3655, -4540), (1072, -7004, -4255)), 2, 1, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0138 : BasePool := (.leaf ⟨((7465, -1760, 3080), (-1760,
    4393, 6776), (-3080, -6776, 3593)), 2, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0139 : BasePool := (.node gPool6p87_pool87Part0137
    gPool6p87_pool87Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0140 : BasePool := (.node gPool6p87_pool87Part0136
    gPool6p87_pool87Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0141 : BasePool := (.node gPool6p87_pool87Part0133
    gPool6p87_pool87Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0142 : BasePool := (.leaf ⟨((-5345, 28, -6304), (1340,
    -8071, -1172), (-6160, -1780, 5215)),
    2, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0143 : BasePool := (.leaf ⟨((185, -220, -8260), (-3748,
    7361, -280), (7364, 3752, 65)), 1, 1, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0144 : BasePool := (.node gPool6p87_pool87Part0142
    gPool6p87_pool87Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0145 : BasePool := (.leaf ⟨((-5417, -4544, -4280),
    (-1856,
    6583, -4640), (5960, -2080, -5335)), 1,
    4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0146 : BasePool := (.leaf ⟨((-4865, -3512, 5684), (-6520,
    959, -4988), (1460, -7420, -3335)), 2, 5,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0147 : BasePool := (.node gPool6p87_pool87Part0145
    gPool6p87_pool87Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0148 : BasePool := (.node gPool6p87_pool87Part0144
    gPool6p87_pool87Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0149 : BasePool := (.leaf ⟨((-1375, 8140, -400), (-7636,
    -1145, 2948), (2848, 860,
    7711)), 3, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0150 : BasePool := (.leaf ⟨((2783, 4756, -6160), (7756,
    -2233, 1780), (-640, -6380,
    -5215)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0151 : BasePool := (.node gPool6p87_pool87Part0149
    gPool6p87_pool87Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0152 : BasePool := (.leaf ⟨((1505, 3196, 7472), (-2140,
    -7175, 3500), (7840,
    -2572, -479)), 3, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0153 : BasePool := (.leaf ⟨((-2345, -1312, 7816), (7840,
    809, 2488), (-1160, 8120,
    1015)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0154 : BasePool := (.node gPool6p87_pool87Part0152
    gPool6p87_pool87Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0155 : BasePool := (.node gPool6p87_pool87Part0151
    gPool6p87_pool87Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0156 : BasePool := (.node gPool6p87_pool87Part0148
    gPool6p87_pool87Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0157 : BasePool := (.node gPool6p87_pool87Part0141
    gPool6p87_pool87Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0158 : BasePool := (.leaf ⟨((-4705, 3760, -5660), (6752,
    3361, -3380), (764, -6548, -4985)), 4, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0159 : BasePool := (.leaf ⟨((4609, 5720, 3788), (-6712,
    2815,
    3916), (1420, -5260, 6215)), 4, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0160 : BasePool := (.node gPool6p87_pool87Part0158
    gPool6p87_pool87Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0161 : BasePool := (.leaf ⟨((4225, -5908, 3944), (6100,
    5369,
    1508), (-3640, 2140, 7105)), 4, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0162 : BasePool := (.leaf ⟨((65, 1540, -8120), (-2044,
    -7865, -1508),
    (-8008, 2020, 319)), 4, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0163 : BasePool := (.node gPool6p87_pool87Part0161
    gPool6p87_pool87Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0164 : BasePool := (.node gPool6p87_pool87Part0160
    gPool6p87_pool87Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0165 : BasePool := (.leaf ⟨((673, -4736, -6740), (1264,
    -6623,
    4780), (-8140, -1420, 185)), 1, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0166 : BasePool := (.leaf ⟨((1495, 5440, 6040), (2176,
    -6185, 5032),
    (7832, 680, -2551)), 1, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0167 : BasePool := (.node gPool6p87_pool87Part0165
    gPool6p87_pool87Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0168 : BasePool := (.leaf ⟨((5281, 2800, -5708), (1792,
    -7775, -2156),
    (-6100, 140, -5575)), 1, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0169 : BasePool := (.leaf ⟨((-4735, 680, 6740), (1000,
    -8063, 1516), (6700,
    1684, 4537)), 1, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0170 : BasePool := (.node gPool6p87_pool87Part0168
    gPool6p87_pool87Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0171 : BasePool := (.node gPool6p87_pool87Part0167
    gPool6p87_pool87Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0172 : BasePool := (.node gPool6p87_pool87Part0164
    gPool6p87_pool87Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0173 : BasePool := (.leaf ⟨((-8023, 440, 1936), (440,
    -7465,
    3520), (1936, 3520, 7223)), 2, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0174 : BasePool := (.leaf ⟨((-6089, -640, 5552), (2048,
    -7895, 1336),
    (5200, 2360, 5975)), 4, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0175 : BasePool := (.node gPool6p87_pool87Part0173
    gPool6p87_pool87Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0176 : BasePool := (.leaf ⟨((4553, 496, 6880), (-5104,
    -5303, 3760),
    (4640, -6320, -2615)), 4, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0177 : BasePool := (.leaf ⟨((7735, -2464, -1552), (1760,
    7465, -3080),
    (2320, 2552, 7511)), 4, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0178 : BasePool := (.node gPool6p87_pool87Part0176
    gPool6p87_pool87Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0179 : BasePool := (.node gPool6p87_pool87Part0175
    gPool6p87_pool87Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0180 : BasePool := (.leaf ⟨((55, 3632, 7424), (-8240,
    599,
    -232), (-640, -7400, 3625)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0181 : BasePool := (.leaf ⟨((-3655, -2428, -7004), (5860,
    -5729,
    -1072), (-4540, -5440, 4255)), 2, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0182 : BasePool := (.node gPool6p87_pool87Part0180
    gPool6p87_pool87Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0183 : BasePool := (.leaf ⟨((4543, 4676, -5080), (-4924,
    6457, 1540), (4840, 2180, 6335)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0184 : BasePool := (.leaf ⟨((2335, -1180, -7840), (-7868,
    -1351,
    -2140), (-976, 8068, -1505)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0185 : BasePool := (.node gPool6p87_pool87Part0183
    gPool6p87_pool87Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0186 : BasePool := (.node gPool6p87_pool87Part0182
    gPool6p87_pool87Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0187 : BasePool := (.node gPool6p87_pool87Part0179
    gPool6p87_pool87Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0188 : BasePool := (.node gPool6p87_pool87Part0172
    gPool6p87_pool87Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0189 : BasePool := (.node gPool6p87_pool87Part0157
    gPool6p87_pool87Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0190 : BasePool := (.leaf ⟨((-6583, -4544, 2080), (1856,
    -5417, -5960), (4640, -4280, 5335)), 4, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0191 : BasePool := (.leaf ⟨((-809, -5312, 6280), (8000,
    -1975, -640), (1912, 6016, 5335)), 1, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0192 : BasePool := (.node gPool6p87_pool87Part0190
    gPool6p87_pool87Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0193 : BasePool := (.leaf ⟨((7361, 1700, -3352), (3548,
    -5575, 4964), (-1240, -5860, -5695)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0194 : BasePool := (.leaf ⟨((-1961, 5800, -5552), (-4952,
    3625, 5536), (6320, 4640, 2615)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0195 : BasePool := (.node gPool6p87_pool87Part0193
    gPool6p87_pool87Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0196 : BasePool := (.node gPool6p87_pool87Part0192
    gPool6p87_pool87Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0197 : BasePool := (.leaf ⟨((1823, -640, 8036), (-3280,
    -7585, 140), (7364, -3220, -1927)), 1, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0198 : BasePool := (.leaf ⟨((-1375, 3500, -7360), (308,
    7481, 3500), (8144, 308, -1375)), 1, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0199 : BasePool := (.node gPool6p87_pool87Part0197
    gPool6p87_pool87Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0200 : BasePool := (.leaf ⟨((5369, 1508, -6100), (2140,
    7105, 3640), (5908, -3944, 4225)), 1, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0201 : BasePool := (.leaf ⟨((-6713, -4820, 116), (-3500,
    4735, -5800), (3316, -4760, -5887)), 2, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0202 : BasePool := (.node gPool6p87_pool87Part0200
    gPool6p87_pool87Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0203 : BasePool := (.node gPool6p87_pool87Part0199
    gPool6p87_pool87Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0204 : BasePool := (.node gPool6p87_pool87Part0196
    gPool6p87_pool87Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0205 : BasePool := (.leaf ⟨((1601, 5432, -6020), (-1960,
    -5695, -5660), (-7868, 2524, 185)), 2, 4,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0206 : BasePool := (.leaf ⟨((-1025, 140, 8200), (-5684,
    5945, -812), (-5912, -5740, -641)), 3, 2, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0207 : BasePool := (.node gPool6p87_pool87Part0205
    gPool6p87_pool87Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0208 : BasePool := (.leaf ⟨((1799, -2300, 7732), (-7268,
    2975, 2576), (-3500, -7360, -1375)), 4, 2,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0209 : BasePool := (.leaf ⟨((-2345, 1160, -7840), (7816,
    -1015, -2488), (-1312, -8120, -809)), 4, 3, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0210 : BasePool := (.node gPool6p87_pool87Part0208
    gPool6p87_pool87Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0211 : BasePool := (.node gPool6p87_pool87Part0207
    gPool6p87_pool87Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0212 : BasePool := (.leaf ⟨((-8233, 344, 640), (344,
    -4567,
    6880), (640, 6880, 4535)), 2, 4,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0213 : BasePool := (.leaf ⟨((-1345, 8060, 1240), (-3844,
    -1735, 7108), (7192, 580, 4031)), 2, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0214 : BasePool := (.node gPool6p87_pool87Part0212
    gPool6p87_pool87Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0215 : BasePool := (.leaf ⟨((6457, 1540, 4924), (2180,
    6335,
    -4840), (-4676, 5080, 4543)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0216 : BasePool := (.leaf ⟨((-7423, -2764, 2360), (2164,
    -7673, -2180), (2920, -1340, 7615)), 1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0217 : BasePool := (.node gPool6p87_pool87Part0215
    gPool6p87_pool87Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0218 : BasePool := (.node gPool6p87_pool87Part0214
    gPool6p87_pool87Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0219 : BasePool := (.node gPool6p87_pool87Part0211
    gPool6p87_pool87Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0220 : BasePool := (.node gPool6p87_pool87Part0204
    gPool6p87_pool87Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0221 : BasePool := (.leaf ⟨((-4729, -1420, -6628),
    (-6028,
    -2815, 4904), (-3100,
    7640, 575)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0222 : BasePool := (.leaf ⟨((-6215, 1420, 5260), (-3788,
    4609, -5720), (-3916, -6712,
    -2815)), 1, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0223 : BasePool := (.node gPool6p87_pool87Part0221
    gPool6p87_pool87Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0224 : BasePool := (.leaf ⟨((2849, -640, 7732), (-1232,
    8095, 1124), (-7660,
    -1540, 2695)), 2, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0225 : BasePool := (.leaf ⟨((1495, -728, 8096), (6440,
    5129,
    -728), (-4960, 6440,
    1495)), 2, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0226 : BasePool := (.node gPool6p87_pool87Part0224
    gPool6p87_pool87Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0227 : BasePool := (.node gPool6p87_pool87Part0223
    gPool6p87_pool87Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0228 : BasePool := (.leaf ⟨((7223, 3520, -1936), (-3520,
    7465, 440), (1936,
    440, 8023)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0229 : BasePool := (.leaf ⟨((4225, -6100, 3640), (-2132,
    2951, 7420), (-6776, -4732,
    -65)), 3, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0230 : BasePool := (.node gPool6p87_pool87Part0228
    gPool6p87_pool87Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0231 : BasePool := (.leaf ⟨((-6185, 680, 5440), (5032,
    -2551, 6040), (2176, 7832,
    1495)), 3, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0232 : BasePool := (.leaf ⟨((-2495, -232, -7876), (6040,
    5249, -2068), (5060, -6380,
    -1415)), 4, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0233 : BasePool := (.node gPool6p87_pool87Part0231
    gPool6p87_pool87Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0234 : BasePool := (.node gPool6p87_pool87Part0230
    gPool6p87_pool87Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0235 : BasePool := (.node gPool6p87_pool87Part0227
    gPool6p87_pool87Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0236 : BasePool := (.leaf ⟨((4105, -3256, 6392), (-440,
    -7465,
    -3520), (7160, 1408, -3881)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0237 : BasePool := (.leaf ⟨((-3905, -904, -7228), (7160,
    -1985,
    -3620), (-1340, -7972, 1721)), 4, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0238 : BasePool := (.node gPool6p87_pool87Part0236
    gPool6p87_pool87Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0239 : BasePool := (.leaf ⟨((3655, -5860, 4540), (6044,
    -575, -5608), (4292, 5800, 4031)), 3, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0240 : BasePool := (.leaf ⟨((-4865, -4084, -5288), (4340,
    -6905, 1340), (-5080, -1988, 6209)), 3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0241 : BasePool := (.node gPool6p87_pool87Part0239
    gPool6p87_pool87Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0242 : BasePool := (.node gPool6p87_pool87Part0238
    gPool6p87_pool87Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0243 : BasePool := (.leaf ⟨((505, 5708, 5956),
    (4460, 4831, -5008), (-6940, 3520, -2785)), 3, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0244 : BasePool := (.leaf ⟨((1375, 8140, 400), (-596,
    505, -8228), (-8128, 1340, 671)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0245 : BasePool := (.node gPool6p87_pool87Part0243
    gPool6p87_pool87Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0246 : BasePool := (.leaf ⟨((4001, 7060, 1568), (6668,
    -4295, 2324), (2800, 140, -7775)), 3, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0247 : BasePool := (.leaf ⟨((-4865, 3512, 5684), (6520,
    959,
    4988), (1460, 7420, -3335)), 4, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0248 : BasePool := (.node gPool6p87_pool87Part0246
    gPool6p87_pool87Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0249 : BasePool := (.node gPool6p87_pool87Part0245
    gPool6p87_pool87Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0250 : BasePool := (.node gPool6p87_pool87Part0242
    gPool6p87_pool87Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0251 : BasePool := (.node gPool6p87_pool87Part0235
    gPool6p87_pool87Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0252 : BasePool := (.node gPool6p87_pool87Part0220
    gPool6p87_pool87Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0253 : BasePool := (.node gPool6p87_pool87Part0189
    gPool6p87_pool87Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0254 : BasePool := (.node gPool6p87_pool87Part0126
    gPool6p87_pool87Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0255 : BasePool := (.leaf ⟨((1865, -7120, -3760), (-3760,
    -4183, 6056), (-7120, 344, -4183)), 1, 5, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0256 : BasePool := (.leaf ⟨((6905, -2260, 3940), (2836,
    -3455, -6952), (3548, 7160, -2111)), 2, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0257 : BasePool := (.node gPool6p87_pool87Part0255
    gPool6p87_pool87Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0258 : BasePool := (.leaf ⟨((1289, -6952, -4280), (-7400,
    -2825, 2360), (-3448, 3464, -6665)), 2, 4, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0259 : BasePool := (.leaf ⟨((-2465, -3520, -7060), (7888,
    -991, -2260), (116, -7412, 3655)), 4, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0260 : BasePool := (.node gPool6p87_pool87Part0258
    gPool6p87_pool87Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0261 : BasePool := (.node gPool6p87_pool87Part0257
    gPool6p87_pool87Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0262 : BasePool := (.leaf ⟨((4105, -6440, -3160), (-3944,
    1015, -7192), (5992, 5080, -2569)), 2, 2,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0263 : BasePool := (.leaf ⟨((4777, -1040, -6664), (2800,
    7735, 800), (6136, -2720, 4823)), 2, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0264 : BasePool := (.node gPool6p87_pool87Part0262
    gPool6p87_pool87Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0265 : BasePool := (.leaf ⟨((377, -580, 8236), (7780,
    2785,
    -160), (-2764, 7760, 673)), 2, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0266 : BasePool := (.leaf ⟨((-3103, -7420, -1904), (4060,
    -3335, 6380), (-6496, 1460, 4897)), 2, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0267 : BasePool := (.node gPool6p87_pool87Part0265
    gPool6p87_pool87Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0268 : BasePool := (.node gPool6p87_pool87Part0264
    gPool6p87_pool87Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0269 : BasePool := (.node gPool6p87_pool87Part0261
    gPool6p87_pool87Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0270 : BasePool := (.leaf ⟨((-6905, -1340, 4340), (3364,
    -6815, 3248), (3052, 4480, 6239)),
    2, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0271 : BasePool := (.leaf ⟨((5161, -6440, -448), (4648,
    4105, -5464), (4480, 3160, 6185)), 2, 3,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0272 : BasePool := (.node gPool6p87_pool87Part0270
    gPool6p87_pool87Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0273 : BasePool := (.leaf ⟨((-6815, 2780, 3760), (4292,
    1081, 6980), (1856, 7708, -2335)), 3, 1,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0274 : BasePool := (.leaf ⟨((-7039, -3500, 2552), (2348,
    -7175, -3364), (3640, -2140, 7105)), 3, 3, 19,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0275 : BasePool := (.node gPool6p87_pool87Part0273
    gPool6p87_pool87Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0276 : BasePool := (.node gPool6p87_pool87Part0272
    gPool6p87_pool87Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0277 : BasePool := (.leaf ⟨((1111, 3752, -7280), (1960,
    -7255, -3440), (-7952, -1264,
    -1865)), 3, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0278 : BasePool := (.leaf ⟨((-2183, 1420, -7844), (2540,
    -7585, -2080), (-7556, -2960,
    1567)), 1, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0279 : BasePool := (.node gPool6p87_pool87Part0277
    gPool6p87_pool87Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0280 : BasePool := (.leaf ⟨((959, -388, 8200), (-4100,
    -7175, 140), (7112, -4084,
    -1025)), 2, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0281 : BasePool := (.leaf ⟨((2689, -4652, -6280), (-4820,
    -6215, 2540), (-6152, 2836,
    -4735)), 2, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0282 : BasePool := (.node gPool6p87_pool87Part0280
    gPool6p87_pool87Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0283 : BasePool := (.node gPool6p87_pool87Part0279
    gPool6p87_pool87Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0284 : BasePool := (.node gPool6p87_pool87Part0276
    gPool6p87_pool87Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0285 : BasePool := (.node gPool6p87_pool87Part0269
    gPool6p87_pool87Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0286 : BasePool := (.leaf ⟨((-6185, 448, -5464), (4480,
    5161, -4648), (3160, -6440, -4105)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0287 : BasePool := (.leaf ⟨((-343, 7760, 2824), (4720,
    -2135,
    6440), (6776, 1880, -4343)), 2, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0288 : BasePool := (.node gPool6p87_pool87Part0286
    gPool6p87_pool87Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0289 : BasePool := (.leaf ⟨((-1697, -8000, -1196), (5200,
    -2015, 6100), (-6196, 500, 5447)), 1, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0290 : BasePool := (.leaf ⟨((4865, 6668, -424), (-1780,
    1799,
    7868), (6440, -4540, 2495)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0291 : BasePool := (.node gPool6p87_pool87Part0289
    gPool6p87_pool87Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0292 : BasePool := (.node gPool6p87_pool87Part0288
    gPool6p87_pool87Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0293 : BasePool := (.leaf ⟨((-2233, 6380, 4756),
    (1780, 5215, -6160), (-7756, -640, -2783)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0294 : BasePool := (.leaf ⟨((-5663, -6020, -16), (220,
    -185, -8260), (6016, -5660, 287)), 2, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0295 : BasePool := (.node gPool6p87_pool87Part0293
    gPool6p87_pool87Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0296 : BasePool := (.leaf ⟨((4039, 3020, -6548),
    (-6452, 4865, -1736), (3220, 5960, 4735)), 3, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0297 : BasePool := (.leaf ⟨((55, -1408, -8144), (-640,
    8119, -1408), (8240, 640, -55)), 3, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0298 : BasePool := (.node gPool6p87_pool87Part0296
    gPool6p87_pool87Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0299 : BasePool := (.node gPool6p87_pool87Part0295
    gPool6p87_pool87Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0300 : BasePool := (.node gPool6p87_pool87Part0292
    gPool6p87_pool87Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0301 : BasePool := (.leaf ⟨((4105, 3256,
    -6392), (440, -7465, -3520), (-7160, 1408, -3881)), 1, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0302 : BasePool := (.leaf ⟨((-6623, -4736,
    -1420), (-1264, -673, 8140), (-4780, 6740, -185)), 2, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0303 : BasePool := (.node gPool6p87_pool87Part0301
    gPool6p87_pool87Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0304 : BasePool := (.leaf ⟨((479,
    -7840, 2572), (-7472, -1505, -3196), (3500, -2140, -7175)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0305 : BasePool := (.leaf ⟨((6215,
    2540, 4820), (2836, 4735, -6152), (-4652, 6280, 2689)), 1, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0306 : BasePool := (.node gPool6p87_pool87Part0304
    gPool6p87_pool87Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0307 : BasePool := (.node gPool6p87_pool87Part0303
    gPool6p87_pool87Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0308 : BasePool := (.leaf ⟨((-6313, 3760, -3784), (-4400,
    -6985, 400), (-3016, 2320, 7337)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0309 : BasePool := (.leaf ⟨((-4865, 4568, 4876), (-6680,
    -3199, -3668), (-140, -6100, 5575)), 3, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0310 : BasePool := (.node gPool6p87_pool87Part0308
    gPool6p87_pool87Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0311 : BasePool := (.leaf ⟨((5279, 3772, -5120), (1700,
    5575, 5860), (6128, -4796, 2785)), 4, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0312 : BasePool := (.leaf ⟨((4343, 2824, -6440), (6776,
    343,
    4720), (1880, -7760, -2135)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0313 : BasePool := (.node gPool6p87_pool87Part0311
    gPool6p87_pool87Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0314 : BasePool := (.node gPool6p87_pool87Part0310
    gPool6p87_pool87Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0315 : BasePool := (.node gPool6p87_pool87Part0307
    gPool6p87_pool87Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0316 : BasePool := (.node gPool6p87_pool87Part0300
    gPool6p87_pool87Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0317 : BasePool := (.node gPool6p87_pool87Part0285
    gPool6p87_pool87Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0318 : BasePool := (.leaf ⟨((5417, -4280, -4544), (-5960,
    -5335, -2080), (-1856,
    4640, -6583)), 4, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0319 : BasePool := (.leaf ⟨((6185, -3416, -4288), (1960,
    7415, -3080), (5120, 1288,
    6359)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0320 : BasePool := (.node gPool6p87_pool87Part0318
    gPool6p87_pool87Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0321 : BasePool := (.leaf ⟨((-4865, 5288, -4084), (5080,
    6209, 1988), (4340, -1340,
    -6905)), 4, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0322 : BasePool := (.leaf ⟨((6335, -5180, -1160), (3140,
    5113, -5684), (4280, 3916,
    5887)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0323 : BasePool := (.node gPool6p87_pool87Part0321
    gPool6p87_pool87Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0324 : BasePool := (.node gPool6p87_pool87Part0320
    gPool6p87_pool87Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0325 : BasePool := (.leaf ⟨((3415, -4232, 6224), (-6520,
    1751, 4768),
    (-3760, -6880, -2615)), 2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0326 : BasePool := (.leaf ⟨((-2681, 6092, -4900), (-7340,
    -3745, -640),
    (-2692, 4144, 6625)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0327 : BasePool := (.node gPool6p87_pool87Part0325
    gPool6p87_pool87Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0328 : BasePool := (.leaf ⟨((-2211, -5202, 6030), (-7902,
    2211,
    -990), (-990, -6030, -5565)), 0, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0329 : BasePool := (.leaf ⟨((-7295, 3160, 2260), (-3352,
    -2689,
    -7060), (-1964, -7148, 3655)), 1, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0330 : BasePool := (.node gPool6p87_pool87Part0328
    gPool6p87_pool87Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0331 : BasePool := (.node gPool6p87_pool87Part0327
    gPool6p87_pool87Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0332 : BasePool := (.node gPool6p87_pool87Part0324
    gPool6p87_pool87Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0333 : BasePool := (.leaf ⟨((6313, 3016,
    4400), (3784, -7337, -400), (3760, 2320, -6985)), 2, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0334 : BasePool := (.leaf ⟨((8063, 20, -1816),
    (-340, 8135, -1420), (1784, 1460, 7937)), 1, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0335 : BasePool := (.node gPool6p87_pool87Part0333
    gPool6p87_pool87Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0336 : BasePool := (.leaf ⟨((3079, -3860, 6628),
    (1172, 7295, 3704), (-7580, -440, 3265)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0337 : BasePool := (.leaf ⟨((-6815, 4060, 2320), (-4540,
    -6727, -1564), (1120, -2564, 7777)), 1, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0338 : BasePool := (.node gPool6p87_pool87Part0336
    gPool6p87_pool87Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0339 : BasePool := (.node gPool6p87_pool87Part0335
    gPool6p87_pool87Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0340 : BasePool := (.leaf ⟨((127, -3160,
    7636), (-680, -7615, -3140), (8236, -580, -377)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0341 : BasePool := (.leaf ⟨((-2335, 3940, -6880),
    (-5564, 4295, 4348), (5648, 5860, 1439)), 3, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0342 : BasePool := (.node gPool6p87_pool87Part0340
    gPool6p87_pool87Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0343 : BasePool := (.leaf ⟨((3937, 860, 7216),
    (5060, -6215, -2020), (5216, 5380, -3487)), 3, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0344 : BasePool := (.leaf ⟨((-2881, -3080, -7108),
    (7592, 385, -3244), (1540, -7660, 2695)), 3, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0345 : BasePool := (.node gPool6p87_pool87Part0343
    gPool6p87_pool87Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0346 : BasePool := (.node gPool6p87_pool87Part0342
    gPool6p87_pool87Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0347 : BasePool := (.node gPool6p87_pool87Part0339
    gPool6p87_pool87Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0348 : BasePool := (.node gPool6p87_pool87Part0332
    gPool6p87_pool87Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0349 : BasePool := (.leaf ⟨((2519, -3200, 7192), (7808,
    1975, -1856), (-1000, 7360, 3625)), 4, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0350 : BasePool := (.leaf ⟨((3809, 580, 7312), (-6812,
    3335,
    3284), (-2720, -7540, 2015)), 4, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0351 : BasePool := (.node gPool6p87_pool87Part0349
    gPool6p87_pool87Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0352 : BasePool := (.leaf ⟨((1537, -5800, 5684), (5800,
    -3265, -4900), (5684, 4900, 3463)), 4, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0353 : BasePool := (.leaf ⟨((-7127, 3520, -2264), (-640,
    -5335, -6280), (-4136, -5240, 4873)), 1, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0354 : BasePool := (.node gPool6p87_pool87Part0352
    gPool6p87_pool87Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0355 : BasePool := (.node gPool6p87_pool87Part0351
    gPool6p87_pool87Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0356 : BasePool := (.leaf ⟨((4105, -6392, 3256), (-7160,
    -3881, 1408), (440, -3520, -7465)), 1, 6, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0357 : BasePool := (.leaf ⟨((-4417, 1340, 6856), (6020,
    -3385, 4540), (3544, 7420, 833)), 2, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0358 : BasePool := (.node gPool6p87_pool87Part0356
    gPool6p87_pool87Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0359 : BasePool := (.leaf ⟨((4225, -2360, -6700), (-2696,
    -7745, 1028), (-6572, 1660, -4729)), 2, 3, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0360 : BasePool := (.leaf ⟨((-769, -8140, -1208), (692,
    1145, -8156), (8200, -860, 575)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0361 : BasePool := (.node gPool6p87_pool87Part0359
    gPool6p87_pool87Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0362 : BasePool := (.node gPool6p87_pool87Part0358
    gPool6p87_pool87Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0363 : BasePool := (.node gPool6p87_pool87Part0355
    gPool6p87_pool87Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0364 : BasePool := (.leaf ⟨((4705, -6752, 764), (3760,
    3361,
    6548), (-5660, -3380, 4985)),
    2, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0365 : BasePool := (.leaf ⟨((-6623, -4780, 1264), (1420,
    185, 8140), (-4736, 6740, 673)), 3, 3, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0366 : BasePool := (.node gPool6p87_pool87Part0364
    gPool6p87_pool87Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0367 : BasePool := (.leaf ⟨((-7241, -2720, 2912), (-2912,
    7735, -16), (-2720, -1040, -7735)), 2, 2,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0368 : BasePool := (.leaf ⟨((2519, -2080, -7592), (-5408,
    5335, -3256), (5720, 5960, 265)), 2, 3, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0369 : BasePool := (.node gPool6p87_pool87Part0367
    gPool6p87_pool87Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0370 : BasePool := (.node gPool6p87_pool87Part0366
    gPool6p87_pool87Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0371 : BasePool := (.leaf ⟨((-673, -8000, 1964), (-4400,
    2015, 6700), (-6964, -500, -4423)),
    3, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0372 : BasePool := (.leaf ⟨((449, 8168, -1180), (8200,
    -575,
    -860), (-932, -1124, -8135)), 1, 4,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0373 : BasePool := (.node gPool6p87_pool87Part0371
    gPool6p87_pool87Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0374 : BasePool := (.leaf ⟨((-2881, -3080, 7108), (7592,
    385, 3244), (-1540, 7660, 2695)), 4, 3,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0375 : BasePool := (.leaf ⟨((-4417, -3544, 6020), (-6856,
    833, -4540), (1340, -7420, -3385)), 1, 4, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0376 : BasePool := (.node gPool6p87_pool87Part0374
    gPool6p87_pool87Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0377 : BasePool := (.node gPool6p87_pool87Part0373
    gPool6p87_pool87Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0378 : BasePool := (.node gPool6p87_pool87Part0370
    gPool6p87_pool87Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0379 : BasePool := (.node gPool6p87_pool87Part0363
    gPool6p87_pool87Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0380 : BasePool := (.node gPool6p87_pool87Part0348
    gPool6p87_pool87Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0381 : BasePool := (.node gPool6p87_pool87Part0317
    gPool6p87_pool87Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0382 : BasePool := (.leaf ⟨((4193, 7024, -1180), (-5824,
    2593, -5260), (-4100, 3500, 6265)), 3, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0383 : BasePool := (.leaf ⟨((4193, -1180, 7024), (-4100,
    6265,
    3500), (-5824, -5260, 2593)), 2, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0384 : BasePool := (.node gPool6p87_pool87Part0382
    gPool6p87_pool87Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0385 : BasePool := (.leaf ⟨((6185, -2920, 4640), (-1688,
    5641, 5800), (-5216, -5288, 3625)), 1, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0386 : BasePool := (.leaf ⟨((-5641, -5800, 1688), (-5288,
    3625,
    -5216), (2920, -4640, -6185)), 1, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0387 : BasePool := (.node gPool6p87_pool87Part0385
    gPool6p87_pool87Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0388 : BasePool := (.node gPool6p87_pool87Part0384
    gPool6p87_pool87Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0389 : BasePool := (.leaf ⟨((6185, -5272, -1504),
    (-5480, -5879, -1928), (160, 2440, -7895)), 1, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0390 : BasePool := (.leaf ⟨((265, 4120, 7160), (8152,
    -1289, 440), (1336, 7048, -4105)), 2, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0391 : BasePool := (.node gPool6p87_pool87Part0389
    gPool6p87_pool87Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0392 : BasePool := (.leaf ⟨((7423, 2920, -2164), (2360,
    -7615, -2180), (-2764, 1340, -7673)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0393 : BasePool := (.leaf ⟨((-6623, 4736, 1420), (1264,
    -673,
    8140), (4780, 6740, -185)), 3, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0394 : BasePool := (.node gPool6p87_pool87Part0392
    gPool6p87_pool87Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0395 : BasePool := (.node gPool6p87_pool87Part0391
    gPool6p87_pool87Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0396 : BasePool := (.node gPool6p87_pool87Part0388
    gPool6p87_pool87Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0397 : BasePool := (.leaf ⟨((-4343, -2824,
    -6440), (-6776, -343, 4720), (-1880, 7760, -2135)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0398 : BasePool := (.leaf ⟨((-4735, -4820,
    4760), (4588, 1991, 6580), (-4984, 6412, 1535)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0399 : BasePool := (.node gPool6p87_pool87Part0397
    gPool6p87_pool87Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0400 : BasePool := (.leaf ⟨((3679, 4672,
    5740), (2320, -6815, 4060), (7028, -196, -4345)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0401 : BasePool := (.leaf ⟨((2057, 7976, -680),
    (6376, -2057, -4840), (-4840, 680, -6665)), 2, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0402 : BasePool := (.node gPool6p87_pool87Part0400
    gPool6p87_pool87Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0403 : BasePool := (.node gPool6p87_pool87Part0399
    gPool6p87_pool87Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0404 : BasePool := (.leaf ⟨((287, -16,
    8260), (6016, -5663, -220), (5660, 6020, -185)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0405 : BasePool := (.leaf ⟨((-3809, -2720, -6812),
    (7312, -2015, -3284), (-580, -7540, 3335)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0406 : BasePool := (.node gPool6p87_pool87Part0404
    gPool6p87_pool87Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0407 : BasePool := (.leaf ⟨((1975, -3200,
    7360), (-3968, 6199, 3760), (-6976, -4432, -55)), 1, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0408 : BasePool := (.leaf ⟨((-8071, -1172,
    -1340), (1780, -5215, -6160), (28, -6304, 5345)), 4, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0409 : BasePool := (.node gPool6p87_pool87Part0407
    gPool6p87_pool87Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0410 : BasePool := (.node gPool6p87_pool87Part0406
    gPool6p87_pool87Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0411 : BasePool := (.node gPool6p87_pool87Part0403
    gPool6p87_pool87Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0412 : BasePool := (.node gPool6p87_pool87Part0396
    gPool6p87_pool87Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0413 : BasePool := (.leaf ⟨((1145, -8156, -692), (860,
    -575,
    8200), (-8140, -1208, 769)), 4, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0414 : BasePool := (.leaf ⟨((-7175, -4084, -388), (-140,
    1025, -8200), (4100, -7112, -959)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0415 : BasePool := (.node gPool6p87_pool87Part0413
    gPool6p87_pool87Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0416 : BasePool := (.leaf ⟨((-3319, 2360, -7192), (-1592,
    -7895, -1856), (-7400, 640, 3625)), 1, 2, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0417 : BasePool := (.leaf ⟨((-4705, 3440, -5860), (-2272,
    5921, 5300), (6404, 4628, -2425)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0418 : BasePool := (.node gPool6p87_pool87Part0416
    gPool6p87_pool87Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0419 : BasePool := (.node gPool6p87_pool87Part0415
    gPool6p87_pool87Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0420 : BasePool := (.leaf ⟨((-505, 8140, -1340), (596,
    1375,
    8128), (8228, 400, -671)), 4, 2, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0421 : BasePool := (.leaf ⟨((7673, -2180, 2164), (-1340,
    -7615, -2920), (2764, 2360, -7423)), 4, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0422 : BasePool := (.node gPool6p87_pool87Part0420
    gPool6p87_pool87Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0423 : BasePool := (.leaf ⟨((-1247, -704, 8140), (-5104,
    6497, -220), (-6380, -5060, -1415)), 1, 4, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0424 : BasePool := (.leaf ⟨((3839, 7052, 1960), (6860,
    -2695, -3740), (-2552, 3364, -7105)), 2, 1, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0425 : BasePool := (.node gPool6p87_pool87Part0423
    gPool6p87_pool87Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0426 : BasePool := (.node gPool6p87_pool87Part0422
    gPool6p87_pool87Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0427 : BasePool := (.node gPool6p87_pool87Part0419
    gPool6p87_pool87Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0428 : BasePool := (.leaf ⟨((1633, 2044, -7840), (-3556,
    7367, 1180), (7280, 3140,
    2335)), 2, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0429 : BasePool := (.leaf ⟨((1735, 8060, 580), (-3844,
    1345,
    -7192), (-7108, 1240, 4031)),
    3, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0430 : BasePool := (.node gPool6p87_pool87Part0428
    gPool6p87_pool87Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0431 : BasePool := (.leaf ⟨((7295, -3860, -440), (1172,
    3079, -7580), (3704, 6628, 3265)),
    4, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0432 : BasePool := (.leaf ⟨((-3335, -580, -7540), (-5060,
    -5953, 2696), (-5620, 5704, 2047)), 4, 5,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0433 : BasePool := (.node gPool6p87_pool87Part0431
    gPool6p87_pool87Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0434 : BasePool := (.node gPool6p87_pool87Part0430
    gPool6p87_pool87Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0435 : BasePool := (.leaf ⟨((-6815, 3760, -2780), (1856,
    -2335, -7708), (-4292, -6980,
    1081)), 1, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0436 : BasePool := (.leaf ⟨((769, -1208, -8140), (-8200,
    575, -860), (692, 8156, -1145)),
    2, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0437 : BasePool := (.node gPool6p87_pool87Part0435
    gPool6p87_pool87Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0438 : BasePool := (.leaf ⟨((-7415, -3080, 1960), (-1288,
    6359, 5120), (-3416, 4288,
    -6185)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0439 : BasePool := (.leaf ⟨((-1207, -8176, -80), (2576,
    -457, 7840), (-7760, 1120,
    2615)), 2, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0440 : BasePool := (.node gPool6p87_pool87Part0438
    gPool6p87_pool87Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0441 : BasePool := (.node gPool6p87_pool87Part0437
    gPool6p87_pool87Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0442 : BasePool := (.node gPool6p87_pool87Part0434
    gPool6p87_pool87Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0443 : BasePool := (.node gPool6p87_pool87Part0427
    gPool6p87_pool87Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0444 : BasePool := (.node gPool6p87_pool87Part0412
    gPool6p87_pool87Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0445 : BasePool := (.leaf ⟨((7745, 2360, 1660),
    (-2696, 4225, 6572), (1028, -6700, 4729)), 2, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0446 : BasePool := (.leaf ⟨((1985, 7160, -3620), (-904,
    3905, 7228), (7972, -1340, 1721)), 2, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0447 : BasePool := (.node gPool6p87_pool87Part0445
    gPool6p87_pool87Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0448 : BasePool := (.leaf ⟨((-673, 8000, -1964), (4400,
    2015, 6700), (6964, -500, -4423)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0449 : BasePool := (.leaf ⟨((2849, -7732, 640), (7660,
    2695,
    -1540), (1232, 1124, 8095)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0450 : BasePool := (.node gPool6p87_pool87Part0448
    gPool6p87_pool87Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0451 : BasePool := (.node gPool6p87_pool87Part0447
    gPool6p87_pool87Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0452 : BasePool := (.leaf ⟨((-647, 4340, 7004),
    (-6220, -4865, 2440), (5404, -5080, 3647)), 4, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0453 : BasePool := (.leaf ⟨((4865, -6680, -140), (5960,
    4417, -3644), (3020, 2044, 7417)), 4, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0454 : BasePool := (.node gPool6p87_pool87Part0452
    gPool6p87_pool87Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0455 : BasePool := (.leaf ⟨((7225, 3884, -1012),
    (-3860, 7295, 440), (1100, 88, 8191)), 4, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0456 : BasePool := (.leaf ⟨((7097, 2780, -3196), (580,
    -6815,
    -4640), (-4196, 3760, -6047)), 1, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0457 : BasePool := (.node gPool6p87_pool87Part0455
    gPool6p87_pool87Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0458 : BasePool := (.node gPool6p87_pool87Part0454
    gPool6p87_pool87Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0459 : BasePool := (.node gPool6p87_pool87Part0451
    gPool6p87_pool87Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0460 : BasePool := (.leaf ⟨((1025, 5032,
    -6476), (1000, 6401, 5132), (8140, -1420, 185)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0461 : BasePool := (.leaf ⟨((4343, -2824, 6440),
    (-6776, 343, 4720), (-1880, -7760, -2135)), 1, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0462 : BasePool := (.node gPool6p87_pool87Part0460
    gPool6p87_pool87Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0463 : BasePool := (.leaf ⟨((1183, -2320,
    7844), (-4480, -6815, -1340), (6844, -4060, -2233)), 4, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0464 : BasePool := (.leaf ⟨((1145, -8140,
    860), (-692, 769, 8200), (-8156, -1208, -575)), 1, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0465 : BasePool := (.node gPool6p87_pool87Part0463
    gPool6p87_pool87Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0466 : BasePool := (.node gPool6p87_pool87Part0462
    gPool6p87_pool87Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0467 : BasePool := (.leaf ⟨((2465,
    -2320, 7540), (5632, 6049, 20), (-5524, 5132, 3385)), 2, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0468 : BasePool := (.leaf ⟨((7585, 2444,
    2192), (2540, -7865, -20), (2080, 692, -7969)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0469 : BasePool := (.node gPool6p87_pool87Part0467
    gPool6p87_pool87Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0470 : BasePool := (.leaf ⟨((7865, -2044,
    1508), (1540, -65, -8120), (2020, 8008, 319)), 1, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0471 : BasePool := (.leaf ⟨((6535, 4060, -3020),
    (-1540, -3103, -7504), (-4820, 6496, -1697)), 1, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0472 : BasePool := (.node gPool6p87_pool87Part0470
    gPool6p87_pool87Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0473 : BasePool := (.node gPool6p87_pool87Part0469
    gPool6p87_pool87Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0474 : BasePool := (.node gPool6p87_pool87Part0466
    gPool6p87_pool87Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0475 : BasePool := (.node gPool6p87_pool87Part0459
    gPool6p87_pool87Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0476 : BasePool := (.leaf ⟨((1505, -3196, 7472), (2140,
    -7175, -3500), (7840, 2572, -479)), 1, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0477 : BasePool := (.leaf ⟨((-4127, 7120, 764), (-3520,
    -2785, 6940), (6236, 3140, 4423)), 2, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0478 : BasePool := (.node gPool6p87_pool87Part0476
    gPool6p87_pool87Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0479 : BasePool := (.leaf ⟨((-343, -7760, -2824), (-4720,
    -2135, 6440), (-6776, 1880, -4343)), 3, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0480 : BasePool := (.leaf ⟨((2465, -4640, 6380), (1040,
    6817, 4556), (-7820, -556, 2617)), 3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0481 : BasePool := (.node gPool6p87_pool87Part0479
    gPool6p87_pool87Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0482 : BasePool := (.node gPool6p87_pool87Part0478
    gPool6p87_pool87Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0483 : BasePool := (.leaf ⟨((449, -932, 8200), (1180,
    8135,
    860), (-8168, 1124, 575)), 4, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0484 : BasePool := (.leaf ⟨((-2425, 1508, -7756), (-7900,
    -319, 2408), (140, 8120, 1535)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0485 : BasePool := (.node gPool6p87_pool87Part0483
    gPool6p87_pool87Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0486 : BasePool := (.leaf ⟨((-343, 1160, 8176), (-8200,
    -1015, -200), (976, -8120, 1193)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0487 : BasePool := (.leaf ⟨((-545, 8128, -1396), (-8240,
    -479, 428), (340, 1420, 8135)), 2, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0488 : BasePool := (.node gPool6p87_pool87Part0486
    gPool6p87_pool87Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0489 : BasePool := (.node gPool6p87_pool87Part0485
    gPool6p87_pool87Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0490 : BasePool := (.node gPool6p87_pool87Part0482
    gPool6p87_pool87Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0491 : BasePool := (.leaf ⟨((263, -3284, -7580), (8084,
    1663, -440), (1700, -7400, 3265)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0492 : BasePool := (.leaf ⟨((7105, -2552, 3364), (-1960,
    3839, 7052), (-3740, -6860, 2695)), 1, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0493 : BasePool := (.node gPool6p87_pool87Part0491
    gPool6p87_pool87Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0494 : BasePool := (.leaf ⟨((3079, 3860, -6628), (-1172,
    7295, 3704), (7580, -440, 3265)), 4, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0495 : BasePool := (.leaf ⟨((-3335, 4060, -6380), (-7556,
    -1505, 2992), (308, 7040, 4319)), 1, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0496 : BasePool := (.node gPool6p87_pool87Part0494
    gPool6p87_pool87Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0497 : BasePool := (.node gPool6p87_pool87Part0493
    gPool6p87_pool87Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0498 : BasePool := (.leaf ⟨((-4295, 7060, 140), (-364,
    -385,
    8248), (7052, 4280, 511)), 2, 2, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0499 : BasePool := (.leaf ⟨((5033, -4144, 5080), (3056,
    -4183, -6440), (5800, 5800, -1015)), 2, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0500 : BasePool := (.node gPool6p87_pool87Part0498
    gPool6p87_pool87Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0501 : BasePool := (.leaf ⟨((4225, -3640, 6100), (-6776,
    65,
    4732), (-2132, -7420, -2951)), 3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0502 : BasePool := (.leaf ⟨((-377, -2764, 7780), (8236,
    -673, 160), (580, 7760, 2785)), 3, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0503 : BasePool := (.node gPool6p87_pool87Part0501
    gPool6p87_pool87Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0504 : BasePool := (.node gPool6p87_pool87Part0500
    gPool6p87_pool87Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0505 : BasePool := (.node gPool6p87_pool87Part0497
    gPool6p87_pool87Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0506 : BasePool := (.node gPool6p87_pool87Part0490
    gPool6p87_pool87Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0507 : BasePool := (.node gPool6p87_pool87Part0475
    gPool6p87_pool87Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0508 : BasePool := (.node gPool6p87_pool87Part0444
    gPool6p87_pool87Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0509 : BasePool := (.node gPool6p87_pool87Part0381
    gPool6p87_pool87Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p87_pool87Part0510 : BasePool := (.node gPool6p87_pool87Part0254
    gPool6p87_pool87Part0509)

/-- Generated certificate root. -/
noncomputable def pool87 : BasePool := gPool6p87_pool87Part0510

theorem pool87_ok : poolValid 19 29 dirs19 dirs29 pool87 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
